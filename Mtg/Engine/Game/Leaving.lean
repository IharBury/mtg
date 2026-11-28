import Mtg.Engine.Game.Library

/-!
# Game end and leaving the game (CR 104 / 800.4)

Deciding a finished game, control-changing effects and their end
(CR 800.4a / 800.4c), objects and pending decisions of a player who
leaves a multiplayer game, and emptying mana pools (CR 500.5).
-/

namespace Mtg.Engine
namespace Game

/-- True when a permanent or command-zone object's static ability states `p`
can't win the game (CR 104.2b / 114.4). -/
def playerCantWin (g : Game) (p : PlayerId) : Bool :=
  g.objects.any fun o =>
    (o.isOnBattlefield || o.zone == .command) &&
      let srcCtrl := (g.controllerOf o).getD o.owner
      g.stillInGame srcCtrl &&
        let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
        (g.staticAbilities o).any fun ab =>
          ab.anyRule fun cond? r =>
            match r with
            | .player (.cantWinGame who) =>
              cond?.all (EvalExpr.evalCondition g env) &&
                EvalExpr.matchesPlayerFilter g env who p
            | _ => false

/-- If 0 living players remain or a single surviving player/team has no living
opponents left, set the game result (CR 104.2a / 810.8a,b). -/
def decideGameIfFinished (g : Game) : Option Game :=
  if g.over then none
  else
    let living := g.livingPlayers
    if living.size == 0 then
      some (g.record (GameEvent.gameEnded g.turnNumber .draw) |>.logMsg "The game is a draw")
    else if (living.size == 1 || living.size < g.players.size) &&
        living.all (fun pl => (g.livingOpponents pl.id).isEmpty) then
      let w := living[0]!
      if living.any (fun pl => g.playerCantWin pl.id) then none
      else
        let msg := g.formatWinMessage (living.map (·.id))
        some (g.record (GameEvent.gameEnded g.turnNumber (.won w.id)) |>.logMsg msg)
    else none

/-- True when this object is represented by a card (CR 114.4 / 800.4a).
Activated and triggered abilities, copies of spells, and typeless command-zone
emblems are not represented by cards. -/
def representedByCard (o : GameObject) : Bool :=
  o.abilityEffect.isNone && o.triggeredAbility.isNone && !o.isCopy &&
    (o.zone != .command || !o.printed.types.isEmpty)

/-- Change `o`'s controller unless that player has left (CR 800.4b). -/
def changeControl (g : Game) (o : GameObject) (p : PlayerId)
    (untilEot : Bool := false) (turnEndsLeft : Nat := 0)
    (untilSourceLeaves : Option ObjectId := none)
    (cause : Option EventCause := none) : Game :=
  if !g.stillInGame p then
    g.logMsg s!"{g.name o} does not change control (CR 800.4b)"
  else if g.controlledBy o p then
    if untilEot || turnEndsLeft > 0 || untilSourceLeaves.isSome then
      g.createEffect (.control o.id p untilEot turnEndsLeft untilSourceLeaves) (cause := cause)
    else g
  else
    let g :=
      match g.controllerOf o with
      | some oldCtrl =>
        if oldCtrl != p && (g.player oldCtrl).ringBearerId == some o.id then
          g.record (GameEvent.designation g.turnNumber
            { g.snapshot o with controller := some oldCtrl, ringBearer := true }
            .ringBearer false (cause := cause.getD (.gameRule .staticAbility)))
        else g
      | none => g
    g.createEffect (.control o.id p untilEot turnEndsLeft untilSourceLeaves) (cause := cause)
      |>.logMsg s!"{(g.player p).name} gains control of {g.name o}"

/-- Compute the transitive closure of `seedIds` under CR 800.4a / 800.4c control-loss
exile (including `.gameRule (.commandEmblem embId)` -> `.whileInZone embId .command` emblem
chains), so co-departing permanents suppress spurious copy/control-reversion and
unattach logs before they are exiled (CR 114.5 / 611.2a / 702.26b,d / 800.4a,c).
`includePhasedOut` defaults to `false` to match `reconcileControlAfterTransition`
(`!cur.isOnBattlefield`, CR 702.26b), which keeps phased-out permanents phased out
across `Movement.move`, `Attachments.ceaseToExist`, and `runEndControlExileLoop`;
callers that feed `endControlEffectsSimultaneously` (`isBattlefieldObject`,
CR 702.26d / 800.4c) pass `includePhasedOut := true`. -/
def coDepartingIds (g : Game) (seedIds : Array ObjectId)
    (endingCtrlEids : Array EffectId := #[])
    (endingCopyEids : Array EffectId := #[])
    (departingPlayer? : Option PlayerId := none)
    (includePhasedOut : Bool := false) : Array ObjectId := Id.run do
  let pushUnique (arr : Array ObjectId) (oid : ObjectId) : Array ObjectId :=
    if arr.contains oid then arr else arr.push oid
  let expandEmblemSources (effs : Array (EffectId × ContinuousEffectSpec))
      (srcs : Array ObjectId) : Array ObjectId := Id.run do
    let mut out := srcs
    for _ in [0:effs.size] do
      let prevSize := out.size
      for (_, e) in effs do
        if let .gameRule (.commandEmblem embId) d := e then
          let matchesSrc :=
            match d with
            | .whileSourceOnBattlefield src
            | .untilSourceLeaves src
            | .whileSourceHasCounter src _
            | .whileInZone src _ => out.contains src
            | _ => false
          if matchesSrc && !out.contains embId then
            out := out.push embId
      if out.size == prevSize then
        break
    return out
  let filterAfterSources (curG : Game) (srcs : Array ObjectId)
      (dropEids : Array EffectId := #[]) : Game × Array ObjectId :=
    let allSrcs := expandEmblemSources curG.activeEffects srcs
    let nextObjs := curG.objects.filter (fun o => !allSrcs.contains o.id)
    let nextEffs := curG.activeEffects.filter fun (eid, e) =>
      !dropEids.contains eid &&
        !(allSrcs.any (fun sid => effectObject? e == some sid)) &&
        match e with
        | .gameRule (.commandEmblem _) (.whileSourceOnBattlefield src)
        | .gameRule (.commandEmblem _) (.untilSourceLeaves src)
        | .gameRule (.commandEmblem _) (.whileSourceHasCounter src _)
        | .gameRule (.commandEmblem _) (.whileInZone src _)
        | .layered _ (.control _) (.whileSourceOnBattlefield src)
        | .layered _ (.control _) (.untilSourceLeaves src)
        | .layered _ (.control _) (.whileSourceHasCounter src _)
        | .layered _ (.control _) (.whileInZone src _)
        | .layered _ (.copy _) (.whileSourceOnBattlefield src)
        | .layered _ (.copy _) (.untilSourceLeaves src)
        | .layered _ (.copy _) (.whileSourceHasCounter src _)
        | .layered _ (.copy _) (.whileInZone src _) =>
          !allSrcs.contains src
        | .layered (.objects ids) (.control _) _
        | .layered (.objects ids) (.copy _) _ =>
          !(ids.any allSrcs.contains &&
            ids.all (fun id => allSrcs.contains id || !(nextObjs.any (·.id == id))))
        | _ => true
    ({ curG with objects := nextObjs, activeEffects := nextEffs }, allSrcs)
  let initSeeds := seedIds.foldl pushUnique #[]
  let nonBfZoneEmblems : Array ObjectId :=
    g.activeEffects.foldl (fun acc (_, e) =>
      match e with
      | .gameRule (.commandEmblem embId) (.whileInZone src dz) =>
        if initSeeds.contains src && (g.findObject? src).any (·.zone == dz) then
          pushUnique acc embId
        else acc
      | _ => acc) #[]
  let cmdInitSeeds :=
    expandEmblemSources g.activeEffects
      ((initSeeds.filter (fun sid =>
        (g.findObject? sid).any (fun o => o.isBattlefieldObject || o.zone == .command))) ++
        nonBfZoneEmblems)
  let simultaneousEndCtrlEids : Array EffectId :=
    g.activeEffects.filterMap fun (eid, e) =>
      if endingCtrlEids.contains eid then some eid
      else
        match e with
        | .layered _ (.control _) (.whileSourceOnBattlefield src)
        | .layered _ (.control _) (.untilSourceLeaves src)
        | .layered _ (.control _) (.whileSourceHasCounter src _) =>
          if cmdInitSeeds.contains src then some eid else none
        | .layered _ (.control _) (.whileInZone src dz) =>
          if cmdInitSeeds.contains src ||
              (initSeeds.contains src && (g.findObject? src).any (·.zone == dz)) then
            some eid
          else none
        | _ => none
  let simultaneousEndCopyEids : Array EffectId :=
    g.activeEffects.filterMap fun (eid, e) =>
      if endingCopyEids.contains eid then some eid
      else
        match e with
        | .layered _ (.copy _) (.whileSourceOnBattlefield src)
        | .layered _ (.copy _) (.untilSourceLeaves src)
        | .layered _ (.copy _) (.whileSourceHasCounter src _) =>
          if cmdInitSeeds.contains src then some eid else none
        | .layered _ (.copy _) (.whileInZone src dz) =>
          if cmdInitSeeds.contains src ||
              (initSeeds.contains src && (g.findObject? src).any (·.zone == dz)) then
            some eid
          else none
        | _ => none
  let gAfterInitSimul : Game :=
    { g with
      activeEffects := g.activeEffects.filter fun (eid, _) =>
        !simultaneousEndCtrlEids.contains eid && !simultaneousEndCopyEids.contains eid }
  let phasedOutExpiringSimultaneously (o : GameObject) : Bool :=
    includePhasedOut &&
      let applied := g.appliedControlEffectIds o
      !applied.isEmpty && (gAfterInitSimul.appliedControlEffectIds o).isEmpty
  let (cur0, expanded0) := filterAfterSources g initSeeds (endingCtrlEids ++ endingCopyEids)
  let mut cur := cur0
  let mut result := expanded0.foldl pushUnique initSeeds
  for _ in [0:cur.objects.size] do
    let departing := cur.objects.filter fun o =>
      let fallback := (o.defaultController.orElse (fun _ => o.controller)).getD o.owner
      match departingPlayer? with
      | some p =>
        cur.controlledBy o p ||
          ((o.isOnBattlefield || (o.isBattlefieldObject && (fallback == p || phasedOutExpiringSimultaneously o))) &&
            (cur.appliedControlEffectIds o).isEmpty &&
            (cur.player fallback).leftTheGame)
      | none =>
        (o.isOnBattlefield || (o.isBattlefieldObject && phasedOutExpiringSimultaneously o)) &&
          (cur.appliedControlEffectIds o).isEmpty &&
          (cur.player fallback).leftTheGame
    if departing.isEmpty then
      break
    let depIds := departing.map (·.id)
    let (nextCur, expandedDep) := filterAfterSources cur depIds
    for oid in depIds do
      result := pushUnique result oid
    for oid in expandedDep do
      result := pushUnique result oid
    cur := nextCur
  return result

@[export mtg_game_co_departing_ids]
def coDepartingIdsExport (g : Game) (seedIds : Array ObjectId) : Array ObjectId :=
  g.coDepartingIds seedIds

private def prePhaseOutLkiCtrl? (pre : Game) (preObj : GameObject)
    (fallback : PlayerId) : Option PlayerId :=
  (pre.controllerOf preObj).orElse fun _ =>
    let (prePoIdx, poSnapCtrl?) : Nat × Option PlayerId :=
      match pre.latestPhaseOutIdxOf? preObj with
      | some poIdx =>
        match pre.events[poIdx]? with
        | some ev =>
          match ev.change with
          | .engine (.materializeObject obj _) =>
            (poIdx + 1,
             (obj.defaultController.orElse (fun _ => obj.controller)).orElse
               (fun _ => some obj.owner))
          | .rules (.zone (.moved _ after ..)) =>
            (poIdx + 1, after.controller)
          | .rules (.zone (.created eo c)) =>
            (poIdx + 1, eo.controller.orElse (fun _ => some c))
          | .rules (.permanent (.phasedOut eo _)) =>
            (pre.phaseOutBatchStartIdx poIdx, eo.controller)
          | _ =>
            (pre.phaseOutBatchStartIdx poIdx, none)
        | none => (pre.phaseOutBatchStartIdx poIdx, none)
      | none => (0, none)
    let gAtPo := pre.mkHistoricalGameAt prePoIdx
    (gAtPo.findObject? preObj.id).bind gAtPo.controllerOf
      |>.orElse (fun _ => poSnapCtrl?)
      |>.orElse (fun _ => some fallback)

private def interpWaitEmitsPfe (idx : Nat) (w : InterpState) : Bool :=
  w.queue.isEmpty &&
    match w.stack.back? with
    | some (.afterMoveLoop _ _ _ _ _ (some fi))
    | some (.afterCounterOpLoop _ _ _ (some fi) _)
    | some (.afterImmediateFlickerExileLoop _ _ _ _ _ _ (some fi) false)
    | some (.afterImmediateFlickerReturnLoop _ _ _ _ _ _ _ (some fi) false)
    | some (.afterCopyAndCastExileLoop _ _ _ _ _ (some fi))
    | some (.afterRevealUntilExileLoop _ _ _ _ _ _ (some fi))
    | some (.afterDamagePermanentsLoop _ _ _ _ _ fi _)
    | some (.afterDividedDamageLoop _ _ _ fi _)
    | some (.afterMixedDamageLoop _ _ _ fi _ _ _ _) => fi ≤ idx
    | _ => false

/-- Returns `(emitsBeforeBoundary, hitBoundary)` for whether `pr` emits
`emitExpiredPlayFromExileLogs` covering `idx..` before any priority/reversal
boundary. -/
private def contEmitsPfeBeforeBoundary (idx : Nat) : PendingReplacement → Bool × Bool
  | .seq a b =>
    let (emA, hitA) := contEmitsPfeBeforeBoundary idx a
    if emA then (true, false)
    else if hitA then (false, true)
    else contEmitsPfeBeforeBoundary idx b
  | .leavePlayersWhoLost _ _ _ _ (some fi)
  | .finishConcede _ _ _ _ _ _ _ (some fi)
  | .concedePlayersLoop _ _ _ _ _ _ _ _ _ _ (some fi)
  | .payCostPickItems _ _ _ _ _ (some fi) _
  | .finishActivationExtraCosts _ _ _ _ _ _ _ _ _ _ _ (some fi)
  | .finishActivateManaAbilityPicks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (some fi) _
  | .finishPostStep (.resolveCascadeLoop _ _ _ _ _ (some fi))
  | .finishPostStep (.exileUntilInstantOrSorceryLoop _ _ _ _ _ _ (some fi) _)
  | .checkSBA (some fi) =>
    (fi ≤ idx, fi > idx)
  | .continueInterpreter w =>
    if interpWaitEmitsPfe idx w then (true, false)
    else (false, !w.isPureBatchLoopCont)
  | .dealFightDamage _ _ _ _ false (some fi)
  | .markDamageOn _ _ _ _ _ _ _ _ false _ (some fi)
  | .endControlExileLoop _ _ _ _ (some fi) false
  | .moveSimultaneousToGraveyard _ _ _ false (some fi)
  | .moveCardsToGraveyardLoop _ _ (some fi)
  | .sacrificePermanentsLoop _ _ _ _ _ (some fi)
  | .destroyPermanentsLoop _ _ _ _ _ _ _ (some fi)
  | .exilePermanentsLoop _ _ _ _ (some fi)
  | .flickerLoop _ _ _ _ _ _ _ _ _ _ (some fi) false
  | .untapStepPermanents _ (some fi)
  | .untapPermanentsLoop _ _ _ _ (some fi)
  | .millCardsLoop _ _ _ _ _ _ (some fi) false
  | .putToBattlefieldLoop _ _ _ _ _ _ _ _ _ _ _ (some fi)
  | .finishLinkedExileMove _ _ _ _ (some fi)
  | .returnLinkedExileLoop _ _ _ _ _ (some fi)
  | .commitEnteringAttackItems _ _ _ _ _ (some fi)
  | .finishEnteringAttackCards _ _ (some fi)
  | .dealAssignedCombatDamage _ (some fi)
  | .dealDamageToEachCreatureMatching _ _ _ _ _ _ _ (some fi) _
  | .placeSearchedBatch _ _ _ _ _ _ (some fi)
  | .placeSearchedGraveyardLoop _ _ _ (some fi)
  | .surveilMoveLoop _ _ _ (some fi)
  | .finishSurveilPostMove _ _ _ _ _ (some fi)
  | .finishPostStep (.finishSurveilHandMove _ _ _ _ _ (some fi))
  | .finishPostStep (.damageUpToOneAndPlayerLoop _ _ _ _ _ _ _ (some fi))
  | .finishPostStep (.exileZemoBoastCards _ _ _ (some fi))
  | .finishPostStep (.exileSearchedLinkedLoop _ _ _ _ _ (some fi))
  | .finishPostStep (.exileTopPlayIfYouControlSubtypeLoop _ _ _ _ _ (some fi))
  | .finishPostStep (.exileTopMayCastUpToLoop _ _ _ _ _ _ _ (some fi))
  | .finishPostStep (.moveIdsInOrderLoop _ _ _ _ _ _ (some fi))
  | .finishPostStep (.millOpponentsOnly _ _ _ (some fi))
  | .finishPostStep (.returnOwnedCreaturesLoop _ _ _ _ _ _ (some fi))
  | .finishPostStep (.placeSearchedHandLoop _ _ _ _ (some fi))
  | .finishPostStep (.applyRiddlesToHandLoop _ _ _ (some fi))
  | .finishPostStep (.exileCardsLoop _ _ (some fi))
  | .finishPostStep (.returnToHandLoop _ _ (some fi))
  | .finishPostStep (.discardCleanupIds _ _ _ (some fi))
  | .finishPostStep (.discardHandIdsLoop _ _ _ _ (some fi))
  | .finishPostStep (.discardMultiHandIdsLoop _ _ _ (some fi))
  | .finishPostStep (.chooseCardsToHandLoop _ _ _ _ (some fi))
  | .finishPostStep (.movePublicCardsToHandLoop _ _ _ _ _ _ _ (some fi))
  | .finishPostStep (.exileOpponentLibrariesLoop _ _ _ _ _ (some fi))
  | .finishPostStep (.revealPutCreaturesStep _ _ _ _ _ (some fi))
  | .finishPostStep (.exileTopForPlayLoop _ _ _ _ _ _ (some fi))
  | .finishPostStep (.emitExpiredPlayFromExileFrom fi) => (fi ≤ idx, false)
  | pr => (false, pr.startsWithPlayFromExileDeferBoundary)

/-- Whether an already-queued continuation that executes after the paused
`.endControlExileLoop` (without an intervening priority/reversal boundary) will
emit `emitExpiredPlayFromExileLogs` covering `idx..`. Synchronous callers that
emit on return do not qualify, so paused `.endControlExileLoop` clears
`deferPlayFromExileLogs := false` unless such a queued owner exists. -/
private def hasQueuedPfeEmitterAfter (g : Game) (afterHere? : Option PendingReplacement)
    (idx : Nat) : Bool := Id.run do
  if let some pr := afterHere? then
    let (em, hit) := contEmitsPfeBeforeBoundary idx pr
    if em then return true
    if hit then return false
  if g.continuations.isEmpty then return false
  for off in [0:g.continuations.size] do
    let fi := g.continuations.size - 1 - off
    let frame := g.continuations[fi]!
    -- On lower frames (`off > 0`), `drainPendingContinuations` halts on
    -- `afterRandom != .none` before inspecting `frame.pendingReplacement`.
    if off > 0 then
      if frame.afterRandom != .none then
        return false
      if let some pr := frame.pendingReplacement then
        let (em, hit) := contEmitsPfeBeforeBoundary idx pr
        if em then return true
        if hit then return false
    if frame.afterRandom != .none then
      return false
    let interpBlockedByDeferredExile :=
      g.proposedSpell.isNone &&
        (frame.pendingMayCastFromExile.isSome || frame.pendingFreeCopies.isSome)
    if let some w := frame.interpWait? then
      if !interpBlockedByDeferredExile then
        if interpWaitEmitsPfe idx w then
          return true
        return false
    for oOff in [0:frame.outerPendingReplacements.size] do
      let oi := frame.outerPendingReplacements.size - 1 - oOff
      let outer := frame.outerPendingReplacements[oi]!
      let (em, hit) := contEmitsPfeBeforeBoundary idx outer
      if em then return true
      if hit then return false
    if frame.resolutionFinish.isSome || frame.pendingMayCastFromExile.isSome ||
        frame.pendingFreeCopies.isSome || frame.interpWait?.isSome then
      return false
  return false

/-- Exile each `(oid, logLine, prevCtrl)` in `remaining` sequentially (CR 800.4a /
800.4c), pausing and chaining `.endControlExileLoop` if a CR 616.1 replacement
choice opens and emitting `logLine` only once the permanent has arrived in
`.exile` (CR 614.6). -/
def runEndControlExileLoop (g : Game)
    (remaining : Array (ObjectId × String × Option PlayerId))
    (cause : Option EventCause := none)
    (pendingLog : Option (ObjectId × String) := none)
    (extraSkipIds : Array ObjectId := #[])
    (suppressInteractive : Bool := false)
    (fromEventIdx? : Option Nat := none)
    (deferPlayFromExileLogs : Bool := false) : Game :=
  let quiet :=
    suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
  let loopFromIdx := fromEventIdx?.getD g.events.size
  if remaining.isEmpty && pendingLog.isNone && fromEventIdx?.isNone then g
  else if !quiet && g.sbaPaused then
    let pauseDefer := deferPlayFromExileLogs && hasQueuedPfeEmitterAfter g none loopFromIdx
    g.chainPendingReplacement
      (.endControlExileLoop remaining cause pendingLog extraSkipIds (some loopFromIdx) pauseDefer)
  else
    let gEntryLoop := g
    let mkPreLoop : Unit → Game := fun () =>
      match fromEventIdx? with
      | some idx => if idx < gEntryLoop.events.size then gEntryLoop.mkHistoricalGameAt idx else gEntryLoop
      | none => gEntryLoop
    let priorCont? := g.pendingReplacement
    let g := if priorCont?.isSome then g.change (.pendingReplacement none) else g
    let runLoop (g : Game) : Game := Id.run do
      let mut g := g
      if let some (fromId, logLine) := pendingLog then
        if (g.followMovedToZone? fromId (· == .exile)).isSome then
          g := g.logMsg logLine
      for i in [0:remaining.size] do
        let (oid, logLine, prevCtrl) := remaining[i]!
        if let some cur := g.findObject? oid then
          if cur.isBattlefieldObject || cur.zone == .stack || cur.zone == .command then
            let remExileIds := (remaining.extract i remaining.size).map (·.1)
            let skipIds := g.coDepartingIds (remExileIds ++ extraSkipIds)
            let (g', _) := g.move oid .exile none (cause := cause)
              (lkiController? := prevCtrl) (skipUnattachIds := skipIds)
              (suppressInteractive := suppressInteractive)
              (deferPlayFromExileLogs := true)
            g := g'
            let nowQuiet :=
              suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
            if !nowQuiet && g.sbaPaused then
              let rem := remaining.extract (i + 1) remaining.size
              let pauseDefer :=
                deferPlayFromExileLogs && hasQueuedPfeEmitterAfter g priorCont? loopFromIdx
              g := g.chainPendingReplacement
                (.endControlExileLoop rem cause (some (oid, logLine)) skipIds (some loopFromIdx) pauseDefer)
              return g
            if (g.followMovedToZone? oid (· == .exile)).isSome then
              g := g.logMsg logLine
      return g
    let g :=
      if remaining.size > 1 && g.currentBatch.isNone then
        (g.withBatchCore (cause.orElse (fun _ => some (.gameRule .playerLeftGame)))
          runLoop (suppressInteractive := suppressInteractive)).flushQueuedLinkedExile
          (suppressInteractive := suppressInteractive)
      else
        runLoop g
    let rec hasPendingEndControlLoop : PendingReplacement → Bool
      | .endControlExileLoop .. => true
      | .seq a b => hasPendingEndControlLoop a || hasPendingEndControlLoop b
      | _ => false
    let pausedSelf := g.pendingReplacement.any hasPendingEndControlLoop
    let g :=
      match priorCont? with
      | some prior => g.chainPendingReplacement prior
      | none => g
    if deferPlayFromExileLogs || pausedSelf then g
    else emitExpiredPlayFromExileLogsLazy mkPreLoop g loopFromIdx

private def inActiveEndControlExile (oid : ObjectId) : PendingReplacement → Bool
  | .endControlExileLoop remaining _ pendingLog _ _ _ =>
    pendingLog.any (·.1 == oid) || remaining.any (·.1 == oid)
  | .seq a b => inActiveEndControlExile oid a || inActiveEndControlExile oid b
  | _ => false

/-- End the Layer 2 control-changing effect recorded under `eid` across every
battlefield permanent it applies to (singleton `.objects #[id]`, multi-target
`.objects ids`, `.creaturesControlledBy`, `.permanentsOfSubtype`, or
`.creaturesWithout`). Any other control-changing effects still applying to a
permanent keep applying, and Layer 2 timestamp/dependency order decides its
controller (CR 613.1b / 613.7 / 613.8). When none remain on an affected
permanent and the player who would control it has left the game, the permanent
is exiled (CR 800.4a / 800.4c). -/
def endControlEffectById (g : Game) (eid : EffectId)
    (cause : Option EventCause := none) (preState? : Option Game := none)
    (extraSkipIds : Array ObjectId := #[])
    (suppressInteractive : Bool := false) : Game :=
  match g.activeEffect? eid with
  | none => g
  | some spec =>
    let alreadyQueuedForExile (acc : Game) (oid : ObjectId) : Bool :=
      acc.pendingReplacement.any (inActiveEndControlExile oid) ||
        acc.outerPendingReplacements.any (inActiveEndControlExile oid)
    let explicitIds : Array ObjectId :=
      match spec with
      | .layered (.objects ids) (.control _) _ => ids
      | _ => #[]
    let pre := preState?.getD g
    let coDepIds : Array ObjectId :=
      let base := pre.coDepartingIds #[] (endingCtrlEids := #[eid]) (includePhasedOut := true)
      extraSkipIds.foldl (fun acc x => if acc.contains x then acc else acc.push x) base
    let candidates : Array (ObjectId × Option PlayerId × Bool) :=
      pre.objects.filterMap fun o =>
        if !o.isBattlefieldObject then none
        else
          let applied := pre.appliedControlEffectIds o
          if applied.contains eid || explicitIds.contains o.id then
            some (o.id, pre.controllerOf o, applied.contains eid)
          else none
    let g := g.expireEffectById eid (cause := cause) (reconcileControl := false) (preState? := preState?)
    let g := removeFromCombatOnControlChange pre g (cause := cause)
    let (g, exileQueue) :=
      candidates.foldl (fun (acc, exiles) (oid, prevCtrl, hadControlChange) =>
        match acc.findObject? oid with
        | none => (acc, exiles)
        | some cur =>
          if !cur.isBattlefieldObject then (acc, exiles)
          else
            let othersRemain := !(acc.appliedControlEffectIds cur).isEmpty
            let curCtrl := acc.controllerOf cur
            let acc :=
              match prevCtrl with
              | some prev =>
                if curCtrl != prevCtrl && (acc.player prev).ringBearerId == some oid then
                  acc.record (GameEvent.designation acc.turnNumber
                    { acc.snapshot cur with controller := some prev, ringBearer := true }
                    .ringBearer false (cause := cause.getD (.gameRule .staticAbility)))
                else acc
              | none => acc
            if othersRemain then
              let acc :=
                if curCtrl != prevCtrl && !coDepIds.contains oid then
                  acc.logMsg s!"{acc.name cur} reverts to {(acc.player (curCtrl.getD cur.owner)).name}'s control"
                else acc
              (acc, exiles)
            else if !hadControlChange then (acc, exiles)
            else
              let dest := (cur.defaultController.orElse (fun _ => cur.controller)).getD cur.owner
              if (acc.player dest).leftTheGame && !alreadyQueuedForExile acc oid then
                let exileCtrl := prevCtrl.orElse (fun _ => prePhaseOutLkiCtrl? pre ((pre.findObject? oid).getD cur) dest)
                (acc, exiles.push (oid, s!"{acc.name cur} is exiled (CR 800.4c)", exileCtrl))
              else if !(acc.player dest).leftTheGame && curCtrl != prevCtrl && !coDepIds.contains oid then
                (acc.logMsg s!"{acc.name cur} reverts to {(acc.player dest).name}'s control", exiles)
              else (acc, exiles)) (g, #[])
    let skipIds := g.coDepartingIds (exileQueue.map (·.1) ++ coDepIds)
    g.runEndControlExileLoop exileQueue (cause := some (.gameRule .playerLeftGame))
      (extraSkipIds := skipIds) (suppressInteractive := suppressInteractive)

/-- Reconcile `.ringBearer` designation loss, CR 506.4 combat removal, and
CR 800.4c control-ending exile across `pre -> post` for battlefield permanents
(CR 506.4 / 613.1a–b / 800.4c). -/
@[export mtg_game_reconcile_control_after_transition]
def reconcileControlAfterTransition (pre post : Game)
    (cause : Option EventCause := none) (deferPlayFromExileLogs : Bool := false)
    (fromEventIdx? : Option Nat := none) : Game :=
  let alreadyQueuedForExile (g : Game) (oid : ObjectId) : Bool :=
    g.pendingReplacement.any (inActiveEndControlExile oid) ||
      g.outerPendingReplacements.any (inActiveEndControlExile oid)
  let g :=
    post.objects.foldl (fun acc o =>
      if !o.isOnBattlefield then acc
      else
        match pre.findObject? o.id, acc.findObject? o.id with
        | some preObj, some cur =>
          if !preObj.isBattlefieldObject || !cur.isOnBattlefield then acc
          else
            let prev? :=
              if preObj.isOnBattlefield then pre.controllerOf preObj
              else (acc.players.find? (fun pl => pl.ringBearerId == some cur.id)).map (·.id)
            match prev? with
            | some prev =>
              if acc.controllerOf cur != some prev && (acc.player prev).ringBearerId == some cur.id then
                acc.record (GameEvent.designation acc.turnNumber
                  { acc.snapshot cur with controller := some prev, ringBearer := true }
                  .ringBearer false (cause := cause.getD (.gameRule .staticAbility)))
              else acc
            | none => acc
        | _, _ => acc) post
  -- CR 702.62a / 611.2b: effects lasting "until you lose control" / "for as long as
  -- you control" end permanently once that player no longer controls the object.
  let g :=
    g.activeEffects.foldl (fun acc (eid, eff) =>
      match eff.duration with
      | .whileControlledBy src ctrl =>
        let stillControlled :=
          match acc.findObject? src with
          | none => false
          | some cur =>
            if cur.zone == .stack then cur.controller == some ctrl
            else if cur.isOnBattlefield then acc.controllerOf cur == some ctrl
            else false
        if !stillControlled then acc.expireEffectById eid (cause := cause) else acc
      | _ => acc) g
  let g := removeFromCombatOnControlChange pre g (cause := cause)
  let exileQueue : Array (ObjectId × String × Option PlayerId) :=
    g.objects.filterMap fun cur =>
      if !cur.isOnBattlefield then none
      else
        match pre.findObject? cur.id with
        | none => none
        | some preObj =>
          if preObj.isOnBattlefield then
            if !(pre.appliedControlEffectIds preObj).isEmpty &&
                (g.appliedControlEffectIds cur).isEmpty then
              let fallback := (cur.defaultController.orElse (fun _ => cur.controller)).getD cur.owner
              if (g.player fallback).leftTheGame && !alreadyQueuedForExile g cur.id then
                some (cur.id, s!"{g.name cur} is exiled (CR 800.4c)", pre.controllerOf preObj)
              else none
            else none
          else if preObj.isBattlefieldObject then
            if !(g.appliedControlEffectIds cur).isEmpty then none
            else
              let fallback := (cur.defaultController.orElse (fun _ => cur.controller)).getD cur.owner
              if !(g.player fallback).leftTheGame || alreadyQueuedForExile g cur.id then none
              else
                let (prePoIdx, poSnapCtrl?) : Nat × Option PlayerId :=
                  match pre.latestPhaseOutIdxOf? preObj with
                  | some poIdx =>
                    match pre.events[poIdx]? with
                    | some ev =>
                      match ev.change with
                      | .engine (.materializeObject obj _) =>
                        (poIdx + 1,
                         (obj.defaultController.orElse (fun _ => obj.controller)).orElse
                           (fun _ => some obj.owner))
                      | .rules (.zone (.moved _ after ..)) =>
                        (poIdx + 1, after.controller)
                      | .rules (.zone (.created eo c)) =>
                        (poIdx + 1, eo.controller.orElse (fun _ => some c))
                      | .rules (.permanent (.phasedOut eo _)) =>
                        (pre.phaseOutBatchStartIdx poIdx, eo.controller)
                      | _ =>
                        (pre.phaseOutBatchStartIdx poIdx, none)
                    | none => (pre.phaseOutBatchStartIdx poIdx, none)
                  | none => (0, none)
                let gAtPo :=
                  if !(pre.appliedControlEffectIds preObj).isEmpty then pre
                  else pre.mkHistoricalGameAt prePoIdx
                let hadPriorCtrl :=
                  !(pre.appliedControlEffectIds preObj).isEmpty ||
                    (gAtPo.findObject? cur.id).any (fun oPo => !(gAtPo.appliedControlEffectIds oPo).isEmpty) ||
                    (g.controllerOf cur).isNone
                if hadPriorCtrl then
                  let lkiCtrl :=
                    (pre.controllerOf preObj)
                      |>.orElse (fun _ => (gAtPo.findObject? cur.id).bind gAtPo.controllerOf)
                      |>.orElse (fun _ => poSnapCtrl?)
                      |>.orElse (fun _ => some fallback)
                  some (cur.id, s!"{g.name cur} is exiled (CR 800.4c)", lkiCtrl)
                else none
          else none
  if exileQueue.isEmpty then g
  else
    let skipIds := g.coDepartingIds (exileQueue.map (·.1))
    g.runEndControlExileLoop exileQueue (cause := some (.gameRule .playerLeftGame))
      (extraSkipIds := skipIds)
      (fromEventIdx? := fromEventIdx?.orElse (fun _ => some pre.events.size))
      (deferPlayFromExileLogs := deferPlayFromExileLogs)

/-- Expire a simultaneous group of `.copy` (`preExpire`, run with
`reconcileControl := false`) and `.control` (`eids`) continuous effects against
a single outer `pre := preState?.getD g` snapshot, then reconcile CR 506.4
combat removal, CR 701.54a `.ringBearer` designation loss, reversion logs, and
CR 800.4c exile once across `pre -> post` before running `runEndControlExileLoop`
(and flushing `queuedLinkedExile` when no enclosing batch was open on entry)
(CR 506.4 / 611.2a / 613.1a–b / 701.54a / 800.4c). -/
def endControlEffectsSimultaneously (g : Game) (eids : Array EffectId)
    (cause : Option EventCause := none)
    (preExpire : Game → Game := id)
    (preState? : Option Game := none)
    (extraSkipIds : Array ObjectId := #[])
    (suppressInteractive : Bool := false)
    (deferPlayFromExileLogs : Bool := false)
    (fromEventIdx? : Option Nat := none) : Game :=
  let hadOpenBatch := g.currentBatch.isSome
  let pre := preState?.getD g
  let alreadyQueuedForExile (g0 : Game) (oid : ObjectId) : Bool :=
    g0.pendingReplacement.any (inActiveEndControlExile oid) ||
      g0.outerPendingReplacements.any (inActiveEndControlExile oid)
  let g := preExpire g
  let preExpiredCtrlEids : Array EffectId :=
    pre.activeEffects.filterMap fun (eid, e) =>
      match e with
      | .layered _ (.control _) _ =>
        if (g.activeEffect? eid).isNone then some eid else none
      | _ => none
  let activeEids := eids.filter (fun eid => (g.activeEffect? eid).isSome)
  let allEndingEids :=
    preExpiredCtrlEids.foldl (fun acc eid =>
      if acc.contains eid then acc else acc.push eid) activeEids
  let explicitIds : Array ObjectId :=
    allEndingEids.foldl (fun acc eid =>
      match (g.activeEffect? eid).orElse (fun _ => pre.activeEffect? eid) with
      | some (.layered (.objects ids) (.control _) _) =>
        ids.foldl (fun a oid => if a.contains oid then a else a.push oid) acc
      | _ => acc) #[]
  let candidates : Array (ObjectId × Option PlayerId × Bool) :=
    pre.objects.filterMap fun o =>
      if !o.isBattlefieldObject then none
      else
        let applied := pre.appliedControlEffectIds o
        let anyApplied := allEndingEids.any (fun eid => applied.contains eid)
        let appliedChangedInPreExpire :=
          match g.findObject? o.id with
          | some postO =>
            postO.isBattlefieldObject && g.appliedControlEffectIds postO != applied
          | none => false
        let changedInPreExpire :=
          match g.findObject? o.id with
          | some postO =>
            postO.isBattlefieldObject &&
              (g.controllerOf postO != pre.controllerOf o || appliedChangedInPreExpire)
          | none => false
        if anyApplied || explicitIds.contains o.id || changedInPreExpire then
          some (o.id, pre.controllerOf o, anyApplied || (!applied.isEmpty && appliedChangedInPreExpire))
        else none
  let combatCause : Option EventCause :=
    if allEndingEids.isEmpty && candidates.isEmpty then cause
    else some (g.resolveOptionalCause cause (defaultCause := .gameRule .continuousEffect))
  let g :=
    activeEids.foldl (fun acc eid =>
      acc.expireEffectById eid (cause := cause) (reconcileControl := false)
        (preState? := some pre)) g
  let g := removeFromCombatOnControlChange pre g (cause := combatCause)
  let (g, candExileQueue) :=
    candidates.foldl (fun (acc, exiles) (oid, prevCtrl, hadControlChange) =>
      match acc.findObject? oid with
      | none => (acc, exiles)
      | some cur =>
        if !cur.isBattlefieldObject then (acc, exiles)
        else
          let othersRemain := !(acc.appliedControlEffectIds cur).isEmpty
          let curCtrl := acc.controllerOf cur
          let acc :=
            match prevCtrl with
            | some prev =>
              if curCtrl != prevCtrl && (acc.player prev).ringBearerId == some oid then
                acc.record (GameEvent.designation acc.turnNumber
                  { acc.snapshot cur with controller := some prev, ringBearer := true }
                  .ringBearer false (cause := cause.getD (.gameRule .staticAbility)))
              else acc
            | none => acc
          if othersRemain then
            let acc :=
              if curCtrl != prevCtrl && !extraSkipIds.contains oid then
                acc.logMsg s!"{acc.name cur} reverts to {(acc.player (curCtrl.getD cur.owner)).name}'s control"
              else acc
            (acc, exiles)
          else if !hadControlChange then (acc, exiles)
          else
            let dest := (cur.defaultController.orElse (fun _ => cur.controller)).getD cur.owner
            if (acc.player dest).leftTheGame then
              if alreadyQueuedForExile acc oid || exiles.any (·.1 == oid) then
                (acc, exiles)
              else
                let exileCtrl := prevCtrl.orElse (fun _ => prePhaseOutLkiCtrl? pre ((pre.findObject? oid).getD cur) dest)
                (acc, exiles.push (oid, s!"{acc.name cur} is exiled (CR 800.4c)", exileCtrl))
            else if curCtrl != prevCtrl && !extraSkipIds.contains oid then
              (acc.logMsg s!"{acc.name cur} reverts to {(acc.player dest).name}'s control", exiles)
            else (acc, exiles)) (g, #[])
  let g :=
    g.objects.foldl (fun acc o =>
      if !o.isBattlefieldObject then acc
      else
        match pre.findObject? o.id, acc.findObject? o.id with
        | some preObj, some cur =>
          if !preObj.isBattlefieldObject || !cur.isBattlefieldObject then acc
          else
            match pre.controllerOf preObj with
            | some prev =>
              if acc.controllerOf cur != some prev && (acc.player prev).ringBearerId == some cur.id then
                acc.record (GameEvent.designation acc.turnNumber
                  { acc.snapshot cur with controller := some prev, ringBearer := true }
                  .ringBearer false (cause := cause.getD (.gameRule .staticAbility)))
              else acc
            | none => acc
        | _, _ => acc) g
  let secondaryExileQueue : Array (ObjectId × String × Option PlayerId) :=
    g.objects.filterMap fun cur =>
      if !cur.isBattlefieldObject then none
      else if candExileQueue.any (·.1 == cur.id) || alreadyQueuedForExile g cur.id then none
      else
        match pre.findObject? cur.id with
        | none => none
        | some preObj =>
          if !preObj.isBattlefieldObject then none
          else if !(pre.appliedControlEffectIds preObj).isEmpty &&
              (g.appliedControlEffectIds cur).isEmpty then
            let fallback := (cur.defaultController.orElse (fun _ => cur.controller)).getD cur.owner
            if (g.player fallback).leftTheGame then
              some (cur.id, s!"{g.name cur} is exiled (CR 800.4c)", prePhaseOutLkiCtrl? pre preObj fallback)
            else none
          else none
  let exileQueue := candExileQueue ++ secondaryExileQueue
  let g :=
    if exileQueue.isEmpty then g
    else
      let skipIds := g.coDepartingIds (exileQueue.map (·.1) ++ extraSkipIds)
      g.runEndControlExileLoop exileQueue (cause := some (.gameRule .playerLeftGame))
        (extraSkipIds := skipIds) (suppressInteractive := suppressInteractive)
        (fromEventIdx? := fromEventIdx?.orElse (fun _ => some pre.events.size))
        (deferPlayFromExileLogs := deferPlayFromExileLogs)
  if !hadOpenBatch then
    g.flushQueuedLinkedExile (suppressInteractive := suppressInteractive)
  else g

/-- Reconcile game-over finality, departed Layer 2 `.control` effects, departed
CR 724 `.controlsPlayer` effects (ended under CR 800.4a), departed non-card
`.stack` / `.command` objects, and unqueued CR 800.4c orphan battlefield
permanents after checkpoint replay completes on either synchronous or resumed
paths (CR 104.2a / 506.4 / 701.54a / 724 / 800.4a,c). -/
@[export mtg_game_reconcile_post_replay_departures]
def reconcilePostReplayDepartures (g : Game) (suppressInteractive : Bool := false) : Game :=
  let g := (g.decideGameIfFinished).getD g
  if g.over then g
  else
    let leaveCause := some (EventCause.gameRule .playerLeftGame)
    let departedIds := g.players.filterMap (fun pl => if pl.leftTheGame then some pl.id else none)
    let ctrlEids :=
      g.activeEffects.filterMap fun (eid, e) =>
        match e with
        | .layered _ (.control c) _ =>
          if (g.player c).leftTheGame then some eid else none
        | _ => none
    let withoutDepartingCtrl (g0 : Game) : Game :=
      if ctrlEids.isEmpty then g0
      else { g0 with activeEffects := g0.activeEffects.filter (fun (eid, _) => !ctrlEids.contains eid) }
    let stackCmdCeaseObjs : Array (ObjectId × Zone) :=
      let postCtrlG := withoutDepartingCtrl g
      g.objects.filterMap fun o =>
        if !representedByCard o &&
            ((o.zone == .stack && departedIds.any (postCtrlG.controlledBy o ·)) ||
             (o.zone == .command &&
               departedIds.any (fun p => o.owner == p || postCtrlG.controlledBy o p))) then
          some (o.id, o.zone)
        else none
    let stackCmdCeaseIds : Array ObjectId := stackCmdCeaseObjs.map (·.1)
    let seedEmbIds : Array ObjectId :=
      g.activeEffects.foldl (fun acc (_, e) =>
        match e with
        | .gameRule (.commandEmblem embId) _ =>
          if !acc.contains embId &&
              stackCmdCeaseObjs.any (fun (lid, lz) =>
                g.effectExpiresWithLeavingObj lid lz stackCmdCeaseIds e) then
            acc.push embId
          else acc
        | _ => acc)
        (stackCmdCeaseObjs.filterMap fun (lid, lz) => if lz == .command then some lid else none)
    let allEmbs := g.expandTransitiveCommandEmblems seedEmbIds
    let allCoLeaving : Array ObjectId :=
      allEmbs.foldl (fun acc id => if acc.contains id then acc else acc.push id) stackCmdCeaseIds
    let expireDepartedControlsPlayers (g0 : Game) : Game :=
      g0.activeEffects.foldl (fun acc (eid, e) =>
        match e with
        | .playerRule you (.controlsPlayer them _) _ =>
          if departedIds.any (fun p =>
              you == p || them == p || (acc.areTeammates them p && !acc.stillInGame them)) then
            acc.expireEffectById eid (cause := leaveCause)
          else acc
        | _ => acc) g0
    let pre := g
    let skipPreIds :=
      g.coDepartingIds allCoLeaving (endingCtrlEids := ctrlEids) (includePhasedOut := true)
    let ceaseDepartedStackAndCommand (g0 : Game) : Game :=
      let g0 :=
        if stackCmdCeaseObjs.isEmpty && allEmbs.isEmpty then g0
        else
          g0.restoreCopiesWhere
            (fun acc eid _ _ =>
              match acc.activeEffect? eid with
              | some ce =>
                stackCmdCeaseObjs.any (fun (lid, lz) =>
                  acc.effectExpiresWithLeavingObj lid lz allCoLeaving ce) ||
                allEmbs.any (fun embId =>
                  acc.effectExpiresWithLeavingObj embId .command allCoLeaving ce)
              | none => false)
            (cause := leaveCause) (reconcileControl := false)
            (skipLogIds := skipPreIds) (preState? := some pre)
      let g1 :=
        g0.objects.foldl (fun acc o =>
          if o.zone == .stack && !representedByCard o &&
              departedIds.any ((withoutDepartingCtrl acc).controlledBy o ·) then
            acc.ceaseToExist o.id (cause := leaveCause) (reconcileControl := false)
              (suppressReturnLog := true) (preState? := some pre) (skipLogIds := skipPreIds)
              (deferPlayFromExileLogs := true) (coLeavingIds := allCoLeaving)
          else acc) g0
      g1.objects.foldl (fun acc o =>
        if o.zone == .command && !representedByCard o &&
            departedIds.any (fun p => o.owner == p || (withoutDepartingCtrl acc).controlledBy o p) then
          acc.ceaseToExist o.id (cause := leaveCause) (reconcileControl := false)
            (suppressReturnLog := true) (preState? := some pre) (skipLogIds := skipPreIds)
            (deferPlayFromExileLogs := true) (coLeavingIds := allCoLeaving)
        else acc) g1
    let g :=
      if ctrlEids.isEmpty && stackCmdCeaseIds.isEmpty then
        expireDepartedControlsPlayers g
      else
        g.endControlEffectsSimultaneously ctrlEids (cause := leaveCause)
          (preExpire := fun g0 => ceaseDepartedStackAndCommand (expireDepartedControlsPlayers g0))
          (preState? := some pre) (extraSkipIds := skipPreIds)
          (suppressInteractive := suppressInteractive)
          (deferPlayFromExileLogs := true)
          (fromEventIdx? := some pre.events.size)
    let alreadyQueued (oid : ObjectId) : Bool :=
      g.pendingReplacement.any (inActiveEndControlExile oid) ||
        g.outerPendingReplacements.any (inActiveEndControlExile oid)
    let orphanExiles : Array (ObjectId × String × Option PlayerId) :=
      g.objects.filterMap fun cur =>
        if !cur.isOnBattlefield || alreadyQueued cur.id then none
        else
          let noLiveCtrl :=
            match g.controllerOf cur with
            | none => true
            | some c => (g.player c).leftTheGame
          if noLiveCtrl then
            let fallback := (cur.defaultController.orElse (fun _ => cur.controller)).getD cur.owner
            let lkiCtrl := (g.controllerOf cur).orElse (fun _ => some fallback)
            some (cur.id, s!"{g.name cur} is exiled (no controller, CR 800.4c)", lkiCtrl)
          else none
    let g :=
      if orphanExiles.isEmpty then g
      else
        let skipIds := g.coDepartingIds (orphanExiles.map (·.1))
        let g := g.runEndControlExileLoop orphanExiles (cause := leaveCause)
          (extraSkipIds := skipIds) (suppressInteractive := suppressInteractive)
          (fromEventIdx? := some pre.events.size) (deferPlayFromExileLogs := true)
        if g.currentBatch.isNone then
          g.flushQueuedLinkedExile (suppressInteractive := suppressInteractive)
        else g
    emitExpiredPlayFromExileLogs pre g pre.events.size

/-- Record removing counters across one or more `(kind, n)` pairs on `id` via
`PermanentEvent.counters` first, then expire all `.whileSourceHasCounter`
effects whose counter count reached `0` simultaneously against a single outer
pre-removal snapshot `pre` (CR 122.1 / 611.2a / 704.5q / 800.4c). -/
def recordRemoveCountersMulti (g : Game) (id : ObjectId)
    (removals : Array (CounterKind × Nat))
    (byPlayer : Option PlayerId := none) (cause : Option EventCause := none)
    (noActor : Bool := false) (deferPlayFromExileLogs : Bool := false) : Game :=
  match g.findObject? id with
  | none => g
  | some o0 =>
    if !removals.any (fun (k, cnt) => min cnt (o0.status.counterCount k) > 0) then g
    else Id.run do
      let pre := g
      let mut g := g
      let mut removedKinds : Array CounterKind := #[]
      for (kind, n) in removals do
        if let some cur := g.findObject? id then
          let actual := min n (cur.status.counterCount kind)
          if actual > 0 then
            let actor :=
              if noActor then none
              else byPlayer.orElse (fun _ => g.counterPutter (g.controllerOf cur))
            let finalCause := g.resolveOptionalCause cause (fallbackCtrl := actor)
            g := g.record (GameEvent.counters g.turnNumber actor (g.snapshot cur) kind actual
              (removed := true) (cause := finalCause))
            if kind == .time then
              g := g.syncImpendingNotACreature id (cause := some finalCause)
            if !removedKinds.contains kind then
              removedKinds := removedKinds.push kind
      let zeroedKinds :=
        removedKinds.filter fun kind =>
          (g.findObject? id).all (fun cur => cur.status.counterCount kind == 0)
      if zeroedKinds.isEmpty then
        return g
      let expCause := some (EventCause.gameRule .continuousEffect)
      let hadWhileCounterCtrlOrCopy :=
        pre.activeEffects.any fun (_, e) =>
          match e with
          | .layered _ (.control _) (.whileSourceHasCounter src k)
          | .layered _ (.copy _) (.whileSourceHasCounter src k)
          | .gameRule (.commandEmblem _) (.whileSourceHasCounter src k) =>
            src == id && zeroedKinds.contains k
          | _ => false
      let ctrlEids := g.activeEffects.filterMap fun (eid, e) =>
        match e with
        | .layered _ (.control _) (.whileSourceHasCounter src k) =>
          if src == id && zeroedKinds.contains k then some eid else none
        | _ => none
      let endingEmbIds0 : Array ObjectId :=
        g.activeEffects.foldl (fun acc (_, e) =>
          match e with
          | .gameRule (.commandEmblem embId) (.whileSourceHasCounter src k) =>
            if src == id && zeroedKinds.contains k && !acc.contains embId then acc.push embId
            else acc
          | _ => acc) #[]
      let endingEmbIds := g.expandTransitiveCommandEmblems endingEmbIds0
      let copyEids := g.activeEffects.filterMap fun (eid, e) =>
        match e with
        | .layered _ (.copy _) (.whileSourceHasCounter src k) =>
          if src == id && zeroedKinds.contains k then some eid
          else if !endingEmbIds.isEmpty &&
              endingEmbIds.any (g.effectExpiresWithLeavingObj · .command endingEmbIds e) then
            some eid
          else none
        | .layered _ (.copy _) _ =>
          if !endingEmbIds.isEmpty &&
              endingEmbIds.any (g.effectExpiresWithLeavingObj · .command endingEmbIds e) then
            some eid
          else none
        | _ => none
      let skipIds :=
        pre.coDepartingIds endingEmbIds (endingCtrlEids := ctrlEids)
          (endingCopyEids := copyEids) (includePhasedOut := true)
      let fromIdx := g.events.size
      let preExpire (g0 : Game) : Game :=
        let g1 :=
          g0.restoreCopiesWhere
            (fun acc eid _ d =>
              (match d with
               | .whileSourceHasCounter src k => src == id && zeroedKinds.contains k
               | _ => false) ||
                (!endingEmbIds.isEmpty &&
                  match acc.activeEffect? eid with
                  | some ce =>
                    endingEmbIds.any (acc.effectExpiresWithLeavingObj · .command endingEmbIds ce)
                  | none => false))
            (cause := expCause) (reconcileControl := false) (skipLogIds := skipIds)
            (preState? := some pre)
        let g2 :=
          g1.ceaseEndingCommandEmblemsWhere
            (fun _ d =>
              match d with
              | .whileSourceHasCounter src k => src == id && zeroedKinds.contains k
              | _ => false)
            (cause := expCause) (reconcileControl := false) (preState? := some pre)
            (skipLogIds := skipIds) (deferPlayFromExileLogs := true)
        g2.expireMatching
          (fun s =>
            match s with
            | .layered _ (.control _) _ => false
            | _ =>
              match s.duration with
              | .whileSourceHasCounter src k => src == id && zeroedKinds.contains k
              | _ => false)
          (cause := expCause) (reconcileControl := false) (preState? := some pre)
          (deferPlayFromExileLogs := true)
      let gOut :=
        if !ctrlEids.isEmpty || hadWhileCounterCtrlOrCopy then
          g.endControlEffectsSimultaneously ctrlEids (cause := expCause)
            (preExpire := preExpire) (preState? := some pre) (extraSkipIds := skipIds)
            (deferPlayFromExileLogs := true) (fromEventIdx? := some fromIdx)
        else
          preExpire g
      if deferPlayFromExileLogs then return gOut
      else return emitExpiredPlayFromExileLogs pre gOut fromIdx

/-- Record removing up to `n` counters of `kind` from `id` via
`PermanentEvent.counters` (CR 122.1). Clamps to the current counter count,
does nothing when `0` counters are removed, and expires `.whileSourceHasCounter`
effects immediately when `kind` reaches `0` simultaneously against the pre-removal
snapshot (CR 611.2a / 800.4c). -/
def recordRemoveCounters (g : Game) (id : ObjectId) (kind : CounterKind) (n : Nat := 1)
    (byPlayer : Option PlayerId := none) (cause : Option EventCause := none)
    (noActor : Bool := false) (deferPlayFromExileLogs : Bool := false) : Game :=
  g.recordRemoveCountersMulti id #[(kind, n)] (byPlayer := byPlayer)
    (cause := cause) (noActor := noActor) (deferPlayFromExileLogs := deferPlayFromExileLogs)

/-- Remove all counters currently on `id`, emitting one `PermanentEvent.counters`
removal per non-zero counter kind in a single batch before expiring matching
`.whileSourceHasCounter` effects across one outer `pre` snapshot (CR 122.1). -/
def removeAllCountersFrom (g : Game) (id : ObjectId)
    (byPlayer : Option PlayerId := none) (cause : Option EventCause := none) : Game :=
  match g.findObject? id with
  | none => g
  | some o =>
    let bag := o.status.toCounterBag
    if bag.isEmpty then g
    else
      g.withBatch cause fun g =>
        g.recordRemoveCountersMulti id bag (byPlayer := byPlayer) (cause := cause)

/-- Put `n` +1/+1 counters on `o` (CR 122.1). When `entersWith` is true, the
counters have already been placed in `o`'s arrival `ZoneEvent.moved` via
`extraEntersWith` or `ZoneEvent.created` (CR 614.1c); `.youPutPlusOne`
triggers are evaluated from the recorded event batch in `matchTriggers`. -/
def addPlusOnePlusOneTo (g : Game) (o : GameObject) (n : Nat := 1)
    (entersWith := false) (byPlayer : Option PlayerId := none)
    (cause : Option EventCause := none) : Game :=
  if g.sbaPaused then
    g.chainPendingReplacement (.addPlusOnePlusOneTo o.id n entersWith byPlayer cause)
  else if n == 0 then g
  else
  let putter0 := byPlayer.orElse (fun _ => g.counterPutter (g.controllerOf o))
  let propCause := g.resolveOptionalCause cause (fallbackCtrl := putter0)
  let proposed :=
    GameEvent.counters g.turnNumber putter0 (g.snapshot o) .plusOnePlusOne n (cause := propCause)
  let (n', applied, cause', choice?, _) :=
    if proposed.watches .wouldPutCounter then
      g.replaceCountersPutChoice o .plusOnePlusOne n (putter := byPlayer)
        (entersWith := entersWith) (cause := cause)
    else
      (g.countersYouPut o n (putter := byPlayer) (entersWith := entersWith), #[], cause, none, #[])
  match choice? with
  | some (chooser, choices) =>
    g.promptChooseReplacement chooser choices
      (.addPlusOnePlusOneTo o.id n entersWith byPlayer cause)
  | none =>
    let g := g.consumeReplacementOrder applied
    if n' == 0 then g
    else
      let pre := g
      let wasZeroOnBf :=
        !entersWith &&
          (g.findObject? o.id).any (fun cur => cur.isOnBattlefield && cur.status.plusOnePlusOne == 0)
      let hasWhileCounterCtrlOrCopy :=
        wasZeroOnBf &&
          g.activeEffects.any (fun (_, e) =>
            match e with
            | .layered _ (.control _) (.whileSourceHasCounter s .plusOnePlusOne)
            | .layered _ (.copy _) (.whileSourceHasCounter s .plusOnePlusOne) => s == o.id
            | _ => false)
      let finalCause := g.resolveOptionalCause cause' (fallbackCtrl := putter0)
      let g :=
        if !entersWith then
          match g.findObject? o.id with
          | some curObj =>
            g.record (GameEvent.counters g.turnNumber putter0 (g.snapshot curObj) .plusOnePlusOne n'
              (cause := finalCause))
          | none => g
        else g
      let phrase :=
        if entersWith then s!"{g.name o} enters with {plusOnePlusOneCountersPhrase n'}"
        else s!"{g.name o} gets {plusOnePlusOneCountersPhrase n'}"
      let g :=
        if entersWith || (g.findObject? o.id).isSome then g.logMsg phrase else g
      if hasWhileCounterCtrlOrCopy then
        reconcileControlAfterTransition pre g (cause := some finalCause)
      else g

def withSourceOnBattlefield (g : Game) (sourceId : Option ObjectId)
    (f : Game → GameObject → Game)
    (missing := "The ability's source is no longer in play")
    (leftMsg : Option String := none) : Game :=
  match sourceId.bind g.findObject? with
  | some o =>
    if o.isOnBattlefield then f g o
    else g.logMsg (leftMsg.getD s!"{g.name o} is no longer on the battlefield")
  | none =>
    g.logMsg missing

/-- Mister Hyde's chosen mode. Mode 0 puts a +1/+1 counter on the source.
Mode 1 removes a counter from the chosen creature, then draws. -/
def applyHydeMode (g : Game) (controller : PlayerId) (sourceId : Option ObjectId)
    (mode : Nat) (targets : Array Target) : Game :=
  if mode == 0 then
    g.withSourceOnBattlefield sourceId (fun g o =>
      g.addPlusOnePlusOneTo o 1) "The source is no longer in play"
  else
    match targets[0]? with
    | some (Target.permanent id) =>
      match g.findObject? id with
      | some o =>
        if o.isOnBattlefield && g.isCreature o && g.controlledBy o controller && o.status.hasCounters then
          let kind? : Option CounterKind :=
            if o.status.plusOnePlusOne > 0 then some .plusOnePlusOne
            else if o.status.indestructibleCounters > 0 then some .indestructible
            else o.status.toCounterBag[0]?.map (·.1)
          match kind? with
          | some kind =>
            let nm := g.name o
            let before := o.status.counterCount kind
            let g := g.recordRemoveCounters o.id kind 1 (byPlayer := some controller)
              |>.logMsg s!"A counter is removed from {nm}"
            let removed : Bool :=
              match g.findObject? o.id with
              | some cur => decide (cur.status.counterCount kind < before)
              | none => true
            if removed then g.draw controller 1 else g
          | none => g
        else
          g.logMsg "You must remove a counter from a creature you control if you can"
      | none =>
        g.logMsg "You must remove a counter from a creature you control if you can"
    | _ =>
      if (g.permanentsOf controller).any (fun o =>
          g.isCreature o && o.status.hasCounters) then
        g.logMsg "You must remove a counter from a creature you control if you can"
      else g

/-- Creatures `p` may sacrifice to a “sacrifices a creature of their choice” effect. -/
def sacrificeCreatureChoices (g : Game) (p : PlayerId) : Array GameObject :=
  (g.creaturesControlledBy p).filter (fun o => !g.cantSacrificeObject p o)

/-- Whether `sac` is a legal creature for `p` to sacrifice to an edict. -/
def canSacrificeCreature (g : Game) (p : PlayerId) (sac : GameObject) : Bool :=
  (g.sacrificeCreatureChoices p).any (·.id == sac.id)

/-- Creatures `p` controls that are tied for least power. -/
def leastPowerCreatures (g : Game) (p : PlayerId) : Array GameObject :=
  let cs := g.sacrificeCreatureChoices p
  match cs[0]? with
  | none => #[]
  | some first =>
    let minP := cs.foldl (fun acc o => min acc (g.power o)) (g.power first)
    cs.filter (fun o => g.power o == minP)

/-- Sacrifice a least-power creature `p` controls. If several are tied and
`chosen` is none, the player still chooses (logged; no sacrifice yet). -/
def sacrificeLeastPowerCreature (g : Game) (p : PlayerId)
    (chosen : Option ObjectId := none) : Game :=
  if !g.stillInGame p then g
  else
    let tied := g.leastPowerCreatures p
    if tied.isEmpty then
      g.logMsg s!"{(g.player p).name} controls no creatures to sacrifice"
    else
      let pick :=
        match chosen with
        | some chosenId => tied.find? (fun (o : GameObject) => o.id == chosenId)
        | none => if tied.size == 1 then some tied[0]! else none
      match pick with
      | some o =>
        g.sacrificeToGraveyard o
          s!"{(g.player p).name} sacrifices {g.name o} (least power)"
      | none =>
        let ids : Array ObjectId := tied.map (fun (o : GameObject) => o.id)
        g.beginResolutionChoice p (.sacrificeLeastPower ids)
          s!"{(g.player p).name} chooses one of the creatures tied for least power to sacrifice"

/-- End every control-changing effect applying to `o`, each under its own
`EffectId` (CR 800.4a / 800.4c). -/
def endControlChangingEffect (g : Game) (o : GameObject)
    (cause : Option EventCause := none) : Game :=
  let applied := g.appliedControlEffectIds o
  let ids := g.activeEffects.filterMap (fun (eid, e) =>
    match e with
    | .layered (.objects oids) (.control _) _ =>
      if oids.contains o.id || applied.contains eid then some eid else none
    | .layered _ (.control _) _ =>
      if applied.contains eid then some eid else none
    | _ => none)
  let skipIds := g.coDepartingIds #[] (endingCtrlEids := ids) (includePhasedOut := true)
  g.endControlEffectsSimultaneously ids (cause := cause) (extraSkipIds := skipIds)

/-- Gain control of `o` until end of turn (CR 611.2a). -/
def giveControlUntilEot (g : Game) (o : GameObject) (p : PlayerId) : Game :=
  if !g.stillInGame p then
    g.logMsg s!"{g.name o} does not change control (CR 800.4b)"
  else
    g.changeControl o p (untilEot := true)

/-- Remove `o` from the game directly via `ceaseToExist` (without routing
through `move` to `.exile`), unattaching attachments, cleaning up prepared exile
copies, evaluating CR 603.10a leaves-the-battlefield look-back triggers for
remaining players, and returning CR 610.3 linked-exile cards (CR 800.4a).
Ante stays (CR 800.4n). -/
def objectLeavesTheGame (g : Game) (o : GameObject) (_leavingPlayer : PlayerId)
    (reconcileControl : Bool := true) (returnLinkedExile : Bool := true)
    (preState? : Option Game := none)
    (skipUnattachIds : Array ObjectId := #[])
    (deferPlayFromExileLogs : Bool := false) : Game :=
  let cause := some (EventCause.gameRule .playerLeftGame)
  if o.zone == .ante then g
  else
    let reconcileOnLeave (pre post : Game) : Game :=
      if (post.player _leavingPlayer).leftTheGame then
        let post :=
          post.objects.foldl (fun acc cur =>
            if !cur.isBattlefieldObject then acc
            else
              match pre.findObject? cur.id with
              | some preObj =>
                if !preObj.isBattlefieldObject then acc
                else
                  match pre.controllerOf preObj with
                  | some prev =>
                    if acc.controllerOf cur != some prev &&
                        (acc.player prev).ringBearerId == some cur.id then
                      acc.record (GameEvent.designation acc.turnNumber
                        { acc.snapshot cur with controller := some prev, ringBearer := true }
                        .ringBearer false (cause := .gameRule .playerLeftGame))
                    else acc
                  | none => acc
              | none => acc) post
        removeFromCombatOnControlChange pre post (cause := cause)
      else
        reconcileControlAfterTransition pre post (cause := cause)
          (deferPlayFromExileLogs := deferPlayFromExileLogs)
    let pre := preState?.getD g
    if o.zone == .battlefield then
      let g := g.withBatch cause fun g =>
        let g := g.unattachFrom o.id (skipIds := skipUnattachIds) (preState? := preState?)
        let g := g.removePreparedCopy o.id
        let g := g.ceaseToExist o.id (cause := cause) (reconcileControl := false)
          (suppressReturnLog := !reconcileControl) (preState? := preState?)
          (skipLogIds := skipUnattachIds) (deferPlayFromExileLogs := deferPlayFromExileLogs)
        if reconcileControl then reconcileOnLeave pre g else g
      if returnLinkedExile && !o.linkedExile.isEmpty then
        g.returnLinkedExileMoves o.linkedExile
      else g
    else
      let g := g.ceaseToExist o.id (cause := cause) (reconcileControl := false)
        (suppressReturnLog := !reconcileControl) (preState? := preState?)
        (skipLogIds := skipUnattachIds) (deferPlayFromExileLogs := deferPlayFromExileLogs)
      if reconcileControl then reconcileOnLeave pre g else g

private def findPausedCloseBatch? : PendingReplacement → Option (BatchId × Nat)
  | .closeBatch b s => some (b, s)
  | .seq a b => findPausedCloseBatch? a <|> findPausedCloseBatch? b
  | _ => none

private def findPausedCloseBatchFor? (target : BatchId) : PendingReplacement → Option Nat
  | .closeBatch b s => if b == target then some s else none
  | .seq a b => findPausedCloseBatchFor? target a <|> findPausedCloseBatchFor? target b
  | _ => none

/-- Split `pr` into `(throughClose, afterClose?)` right after `.closeBatch target _`
(including an immediately following `.finishLinkedExileMove _` if present), or
`none` if `pr` contains no `.closeBatch target _` (CR 616.1 / 734.1 / 800.4a). -/
def splitAfterCloseBatchFor? (target : BatchId) :
    PendingReplacement → Option (PendingReplacement × Option PendingReplacement)
  | .closeBatch b s =>
    if b == target then some (.closeBatch b s, none) else none
  | .seq a b =>
    match splitAfterCloseBatchFor? target a with
    | some (pre, some rem) =>
      some (pre, some (.seq rem b))
    | some (pre, none) =>
      match b with
      | fl@(.finishLinkedExileMove ..) =>
        some (.seq pre fl, none)
      | .phaseOutPermanentsLoop #[] c ps s true =>
        some (.seq pre (.phaseOutPermanentsLoop #[] c ps s true), none)
      | .phaseInControlledLoop #[] c s true allowDirectSingle =>
        some (.seq pre (.phaseInControlledLoop #[] c s true allowDirectSingle), none)
      | .seq (fl@(.finishLinkedExileMove ..)) rest =>
        some (.seq pre fl, some rest)
      | .seq (.phaseOutPermanentsLoop #[] c ps s true) rest =>
        some (.seq pre (.phaseOutPermanentsLoop #[] c ps s true), some rest)
      | .seq (.phaseInControlledLoop #[] c s true allowDirectSingle) rest =>
        some (.seq pre (.phaseInControlledLoop #[] c s true allowDirectSingle), some rest)
      | _ =>
        some (pre, some b)
    | none =>
      match splitAfterCloseBatchFor? target b with
      | some (pre, rem?) => some (.seq a pre, rem?)
      | none => none
  | _ => none

private def hasCloseBatchFor (g : Game) (target : BatchId) : Bool :=
  (g.pendingReplacement.bind (findPausedCloseBatchFor? target)).isSome ||
    (g.outerPendingReplacements.findSomeRev? (findPausedCloseBatchFor? target)).isSome

private def findEarliestBatchIdx (g : Game) (target : BatchId) : Nat := Id.run do
  for i in [0:g.events.size] do
    match g.events[i]! with
    | .engine _ (.pauseBatch bid ..) _ =>
      if bid == target then return i
    | e =>
      if e.batch == some target then return i
  return g.events.size

private def filterLivingAttackTargets (g : Game) (controller : PlayerId)
    (opts : Array AttackTarget) : Array AttackTarget :=
  opts.filter fun
    | .player pid => g.isLivingOpponentOf controller pid
    | .planeswalker oid | .battle oid =>
      (g.findObject? oid).any (fun o =>
        o.isOnBattlefield && (g.livingOpponents controller).any (fun pl => g.controlledBy o pl.id))

private def sanitizeEnteringAttackItem (g : Game) : EnteringAttackItem → Option EnteringAttackItem
  | .token c kind tapped opts tokenName =>
    if !g.stillInGame c then none
    else some (.token c kind tapped (filterLivingAttackTargets g c opts) tokenName)
  | .card cid c effCtrl tapped retArt extra mods logKind opts =>
    if !g.stillInGame c || (g.findObject? cid).isNone then none
    else some (.card cid c effCtrl tapped retArt extra mods logKind (filterLivingAttackTargets g c opts))

/-- Run `f` with the outer `g.pendingReplacement` stashed, re-chaining it after
whatever `f` leaves (including a fresh `Pending.chooseReplacement` continuation
from a graveyard / stack-leave replacement), so the outer continuation is not
clobbered when a player leaves the game (CR 616.1 / 800.4a,f–h). -/
private def withOuterContStashed (g : Game) (f : Game → Game) : Game :=
  let outerCont? := g.pendingReplacement
  let g := if outerCont?.isSome then g.change (.pendingReplacement none) else g
  let g := f g
  match outerCont? with
  | some outer => g.chainPendingReplacement outer
  | none => g

private partial def advanceSacDamagersAfterLeave (g : Game) (controller : PlayerId)
    (opponents : Array PlayerId) (chosen : Array (PlayerId × ObjectId)) : Game × Pending :=
  let living := opponents.filter g.stillInGame
  match living[0]? with
  | none =>
    let g := if g.pending != .none then g.change (.pending .none) else g
    if chosen.isEmpty then (g, .none)
    else
      let preBf := g.battlefield
      let g :=
        g.withOuterContStashed fun g =>
          g.withBatch none fun g =>
            g.sacrificePermanentsLoop chosen (preBattlefield := some preBf)
      (g, g.pending)
  | some r =>
    let rest := living.extract 1 living.size
    let ids :=
      ((g.creaturesControlledBy r).filter (fun o =>
        (g.combatDamageToPlayers o.id).contains controller)).map (·.id)
    if ids.isEmpty then
      let g := g.logMsg s!"{(g.player r).name} controls no creature that dealt combat damage this turn"
      advanceSacDamagersAfterLeave g controller rest chosen
    else if ids.size == 1 then
      advanceSacDamagersAfterLeave g controller rest (chosen.push (r, ids[0]!))
    else
      (g.logMsg s!"{(g.player r).name} chooses a creature that dealt combat damage to sacrifice",
       .resolutionChoice r (.sacrificeDamager ids rest controller chosen))

/-- True when departing player `p` is the proposer of `g.proposedSpell`, owns
the card being proposed as a spell / turned face up, or causes `prop.caster` to
lose `prop`'s source (including indirect Layer 2 control loss when `p`'s objects
or control effects leave) (CR 601.2 / 613.1b / 613.7–613.8 / 800.4a). -/
def isProposalAbortedByLeave (g : Game) (p : PlayerId) : Bool :=
  let gPreLoss : Game :=
    if p.idx < g.players.size && (g.player p).lost && !(g.player p).leftTheGame then
      { g with players := g.players.set! p.idx { g.players[p.idx]! with lost := false } }
    else g
  let gAfterLeave : Game := Id.run do
    let plsAfterP :=
      if p.idx < g.players.size then
        g.players.set! p.idx { g.players[p.idx]! with lost := true, leftTheGame := true }
      else g.players
    let objsAfterOwned := g.objects.filter (·.owner != p)
    let effsNoCtrlP := g.activeEffects.filter fun (_, e) =>
      match e with
      | .layered _ (.control c) _ => c != p
      | _ => true
    let mut cur : Game := {
      g with
      players := plsAfterP
      objects := objsAfterOwned
      activeEffects := effsNoCtrlP
    }
    for _ in [0:cur.objects.size] do
      let nextObjs := cur.objects.filter fun o =>
        let fallback := (o.defaultController.orElse (fun _ => o.controller)).getD o.owner
        !(cur.controlledBy o p ||
            ((o.isOnBattlefield || (o.isBattlefieldObject && fallback == p)) &&
              (cur.appliedControlEffectIds o).isEmpty &&
              (cur.player fallback).leftTheGame))
      if nextObjs.size == cur.objects.size then
        break
      cur := { cur with objects := nextObjs }
    return cur
  g.proposedSpell.any fun prop =>
    prop.caster == p ||
      (g.findObject? prop.spellId).any (fun o =>
        o.owner == p && (prop.kind != .activatedAbility || gPreLoss.controlledBy o p)) ||
      (prop.kind != .activatedAbility && prop.original.owner == p) ||
      (!g.sneakPaid prop.spellId &&
        prop.sneakAttacker.any fun aid =>
          !(gAfterLeave.canCastForSneak prop.caster &&
            (gAfterLeave.findObject? aid).any (fun a =>
              a.isOnBattlefield && gAfterLeave.isCreature a &&
                gAfterLeave.controlledBy a prop.caster &&
                a.status.attacking && !a.status.blocked))) ||
      prop.sourceId.any (fun sid =>
        (g.findObject? sid).any (fun src =>
          src.owner == p ||
            (src.isOnBattlefield && gPreLoss.controlledBy src p) ||
            (src.isOnBattlefield && gPreLoss.controlledBy src prop.caster &&
              (prop.kind != .turnFaceUp ||
                (gPreLoss.unmaskedCopiableValues src).morph.isSome ||
                (src.status.manifested &&
                  (gPreLoss.unmaskedCopiableValues src).types.contains .creature)) &&
              match gAfterLeave.findObject? src.id with
              | none => true
              | some srcAfter =>
                !srcAfter.isOnBattlefield ||
                  gAfterLeave.effectiveController? srcAfter != some prop.caster ||
                  (prop.kind == .turnFaceUp &&
                    !((gAfterLeave.unmaskedCopiableValues srcAfter).morph.isSome ||
                      (srcAfter.status.manifested &&
                        (gAfterLeave.unmaskedCopiableValues srcAfter).types.contains .creature))))))

def isProposalPromptFor (caster : PlayerId) : Pending → Bool
  | .chooseMode q | .chooseTargets q | .activateManaAbilities q | .chooseX q
  | .chooseAdditionalCost q | .chooseKicker q | .chooseRepeatableCost q _ | .chooseGift q
  | .chooseTeamwork q | .chooseTeamworkCreatures q _
  | .sacrificePermanent q _ | .discardForAdditionalCost q
  | .resolutionChoice q (.costPicks ..) | .resolutionChoice q (.crew ..)
  | .resolutionChoice q (.chooseCostCounterKinds _ _ _ _ _ _ _ none)
  | .resolutionChoice q (.zemoBoastExile ..) => q == caster
  | _ => false

private def isProposalBoundaryStep (caster : PlayerId) : PendingReplacement → Bool
  | .endProposalAction ..
  | .finishProposedSpellCosts ..
  | .completeActivation ..
  | .finishBecomeCast ..
  | .finishBecomeActivated ..
  | .finishPostLoyaltyActivated ..
  | .finishTurnFaceUp ..
  | .payCostPickItems ..
  | .finishActivationExtraCosts ..
  | .finishActivateManaAbilityPicks ..
  | .finishActivateManaAbilityPostSac ..
  | .runModalManaEffect ..
  | .finishManaAbilityMountainTrigger .. => true
  | .finishPostStep (.resumeProposalCostAfterLeave q _)
  | .finishPostStep (.resumeChooseModeAfterLeave q)
  | .finishPostStep (.resumeChooseTargetsAfterLeave q) => q == caster
  | .restorePending rp po log dep rw =>
    !po && rw.isNone && (dep.isEmpty || log.isSome) && isProposalPromptFor caster rp
  | _ => false

private def hasProposalBoundaryStep (caster : PlayerId) : PendingReplacement → Bool
  | .seq a b => hasProposalBoundaryStep caster a || hasProposalBoundaryStep caster b
  | step => isProposalBoundaryStep caster step

private def clearAbortedSavedInCont (caster : PlayerId) :
    PendingReplacement → PendingReplacement
  | .seq a b => .seq (clearAbortedSavedInCont caster a) (clearAbortedSavedInCont caster b)
  | .concedePlayersLoop rem wp mrb wip spp wacd (some sp) po dep rw fromIdx? =>
    if isProposalPromptFor caster sp then
      .concedePlayersLoop rem wp mrb wip spp wacd none po dep rw fromIdx?
    else
      .concedePlayersLoop rem wp mrb wip spp wacd (some sp) po dep rw fromIdx?
  | .finishConcede wip spp wacd (some sp) po dep rw fromIdx? =>
    if isProposalPromptFor caster sp then
      .finishConcede wip spp wacd none po dep rw fromIdx?
    else
      .finishConcede wip spp wacd (some sp) po dep rw fromIdx?
  | .leavePlayersWhoLost (some sp) po dep rw fromIdx? =>
    if isProposalPromptFor caster sp then
      .leavePlayersWhoLost none po dep rw fromIdx?
    else
      .leavePlayersWhoLost (some sp) po dep rw fromIdx?
  | .restorePending rp po log dep rw =>
    if isProposalPromptFor caster rp then
      .restorePending .none po none dep rw
    else
      .restorePending rp po log dep rw
  | step => step

private def stripAbortedProposalCont (caster : PlayerId) :
    PendingReplacement → Option PendingReplacement
  | .seq a b =>
    if hasProposalBoundaryStep caster b then
      if !hasProposalBoundaryStep caster a && (findPausedCloseBatch? a).isSome then
        match stripAbortedProposalCont caster b with
        | some b' => some (.seq (clearAbortedSavedInCont caster a) b')
        | none => some (clearAbortedSavedInCont caster a)
      else
        stripAbortedProposalCont caster b
    else if hasProposalBoundaryStep caster a then
      match stripAbortedProposalCont caster a with
      | some a' => some (.seq a' (clearAbortedSavedInCont caster b))
      | none => some (clearAbortedSavedInCont caster b)
    else
      some (.seq (clearAbortedSavedInCont caster a) (clearAbortedSavedInCont caster b))
  | step =>
    if isProposalBoundaryStep caster step then none else some (clearAbortedSavedInCont caster step)

private def revertGoneStagedTargets (g : Game) (e? : Option StackEntry)
    (staged : Array Target) : Array Target :=
  match e? with
  | none => staged
  | some e =>
    let gone : Target → Bool
      | .player pid => !g.stillInGame pid
      | .permanent oid => !(g.findObject? oid).any (·.isOnBattlefield)
      | .card oid => (g.findObject? oid).isNone
    staged.mapIdx fun i st =>
      match e.targets[i]? with
      | some orig => if st != orig && gone st then orig else st
      | none => st

@[extern "mtg_game_amass"]
private opaque amass (g : Game) (controller : PlayerId) (subtype : CardSubtype) (n : Nat)
    (attach : Option ObjectId := none) (cause : Option EventCause := none) : Game := g

@[extern "mtg_game_finish_amass_on"]
private opaque finishAmassOn (g : Game) (controller : PlayerId) (armyId : ObjectId)
    (subtype : CardSubtype) (n : Nat) (attach : Option ObjectId := none)
    (stage : AmassStage := .putCounters) (cause : Option EventCause := none) : Game := g

@[extern "mtg_game_legal_targets_for_spec"]
private opaque legalTargetsForSpec (g : Game) (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none) (stackSelfId : Option ObjectId := none) : Array Target := #[]

@[extern "mtg_game_finish_choose_cards"]
private opaque finishChooseCards (g : Game) (p : PlayerId) (chosen : Array ObjectId)
    (purpose : CardChoice) (cause : Option EventCause := none) : Game := g

@[extern "mtg_game_sequence_all_targets_illegal"]
private opaque sequenceAllTargetsIllegal (g : Game) (controller : PlayerId) (effect : Effect)
    (targets : Array Target) (sourceId : Option ObjectId := none) : Bool := false

@[extern "mtg_game_grant_widow_cast"]
private opaque grantWidowCast (g : Game) (controller : PlayerId) (exiled : Option ObjectId)
    (cause : Option EventCause := none) : Game := g

@[extern "mtg_game_auto_resolve_choose_object"]
private opaque autoResolveSingleChooseObject (g : Game) (id : ObjectId) : Game := g

/-- Whether `g.openBatchObjects` is an untouched pre-batch snapshot for an
open `Pending.chooseLegend` prompt on `g.currentBatch` (no cross-batch `.rules`
event since the batch opened, and no `.rules`, `.engine (.object ..)`, or
`.engine (.materializeObject ..)` event since the earliest
`.engine (.pending (.chooseLegend ..))` in that batch, aside from CR 800.4a
player-departure cleanup that does not remove a prompted legend or expire a
characteristic/control effect on one, CR 704.3 / 704.5j / 704.8 / 800.4a). -/
def preBatchLegendSnapshotValid (g : Game)
    (startIdxOverride? : Option Nat := none)
    (candidateIds : Array ObjectId := #[])
    (promptCtrl? : Option PlayerId := none) : Bool :=
  match g.currentBatch with
  | none => false
  | some (curBid, _) =>
    if g.openBatchObjects.isEmpty then false
    else Id.run do
      let earliestBatchIdx := findEarliestBatchIdx g curBid
      let startIdx :=
        match startIdxOverride? with
        | some s => min s earliestBatchIdx
        | none =>
          if g.discardBatch.map Prod.fst == some curBid then
            min ((g.discardBatch.map Prod.snd).getD earliestBatchIdx) earliestBatchIdx
          else
            let closeIdx? :=
              (g.pendingReplacement.bind (findPausedCloseBatchFor? curBid)).orElse
                (fun _ => g.outerPendingReplacements.findSomeRev? (findPausedCloseBatchFor? curBid))
            min (closeIdx?.getD earliestBatchIdx) earliestBatchIdx
      let targetIds : Array ObjectId := candidateIds
      let overlapsTarget (pIds : Array ObjectId) : Bool :=
        targetIds.isEmpty || pIds.any targetIds.contains
      let mut promptIds : Array ObjectId := #[]
      let mut effCtrls : Array PlayerId :=
        match promptCtrl? with
        | some q => #[q]
        | none => #[]
      let pushEffCtrl (arr : Array PlayerId) (q : PlayerId) : Array PlayerId :=
        if arr.contains q then arr else arr.push q
      if let .chooseLegend q _ pIds := g.pending then
        if overlapsTarget pIds then
          effCtrls := pushEffCtrl effCtrls q
      if let .chooseLegend q _ pIds := g.openBatchPending then
        if overlapsTarget pIds then
          effCtrls := pushEffCtrl effCtrls q
      for i in [startIdx : g.events.size] do
        if let .engine _ (.pending (.chooseLegend q _ pIds)) _ := g.events[i]! then
          if overlapsTarget pIds then
            effCtrls := pushEffCtrl effCtrls q
            for x in pIds do
              if !promptIds.contains x then
                promptIds := promptIds.push x
      if promptIds.isEmpty then
        let mut fromPending : Array ObjectId := #[]
        if let .chooseLegend q _ pIds := g.pending then
          if overlapsTarget pIds then
            effCtrls := pushEffCtrl effCtrls q
            for x in pIds do
              if !fromPending.contains x then
                fromPending := fromPending.push x
        if let .chooseLegend q _ pIds := g.openBatchPending then
          if overlapsTarget pIds then
            effCtrls := pushEffCtrl effCtrls q
            for x in pIds do
              if !fromPending.contains x then
                fromPending := fromPending.push x
        promptIds := if !fromPending.isEmpty then fromPending else candidateIds
      if promptIds.isEmpty then
        return false
      let survivingPromptIds : Array ObjectId :=
        promptIds.filter (fun pid => (g.findObject? pid).any (·.isOnBattlefield))
      let preG : Game :=
        { g with
          objects := g.openBatchObjects
          players := g.openBatchPlayers
          activeEffects := g.openBatchEffects
          stack := g.openBatchStack }
      let isPromptAttachment (tid : ObjectId) : Bool :=
        (preG.findObject? tid).any (fun att =>
          att.isOnBattlefield && !att.status.faceDown &&
            att.attachedTo.any survivingPromptIds.contains)
      let promptLegendChanged (curG : Game) : Bool :=
        survivingPromptIds.any fun pid =>
          match preG.findObject? pid, curG.findObject? pid with
          | some o1, some o2 =>
            preG.treatedAsLegendary o1 != curG.treatedAsLegendary o2 ||
              preG.name o1 != curG.name o2 ||
              preG.controllerOf o1 != curG.controllerOf o2
          | _, _ => false
      let mut curPreG : Game := preG
      let mut earliestPromptIdx? : Option Nat := none
      let mut depBid? : Option BatchId := none
      for i in [startIdx : g.events.size] do
        match g.events[i]! with
        | .rules _ r cause batch =>
          if let .player (.leftGame _) := r then
            depBid? := batch
          let isDepartureCleanup :=
            (depBid?.isSome && batch == depBid?) || cause == .gameRule .playerLeftGame
          if isDepartureCleanup then
            match r with
            | .player (.leftGame depP) =>
              curPreG := curPreG.applyPlayerEvent (.leftGame depP)
            | .zone (.ceasedToExist before) =>
              if let some tid := before.id then
                if !survivingPromptIds.contains tid then
                  curPreG := { curPreG with objects := curPreG.objects.filter (·.id != tid) }
            | .zone (.moved before _ _ to_ ..) =>
              if to_ != .battlefield then
                if let some tid := before.id then
                  if !survivingPromptIds.contains tid then
                    curPreG := { curPreG with objects := curPreG.objects.filter (·.id != tid) }
            | .permanent (.unattached att fromHost) =>
              curPreG := curPreG.applyPermanentEvent (.unattached att fromHost)
            | .continuousEffect (.expired eid spec?) =>
              curPreG := curPreG.applyContinuousEffectEvent (.expired eid spec?)
            | _ => pure ()
          let nonCharRules :=
            match r with
            | .player (.lost ..) | .player (.leftGame ..)
            | .triggerQueue _ | .delayedTrigger _ => true
            | .player (.manaEmptied ..) | .player (.becameMonarch ..)
            | .player (.gainedDesignation ..) => isDepartureCleanup
            | .zone (.ceasedToExist before) =>
              isDepartureCleanup &&
                match before.id with
                | none => false
                | some tid =>
                  !survivingPromptIds.contains tid && !promptLegendChanged curPreG
            | .zone (.moved before _ _ to_ ..) =>
              to_ != .battlefield && isDepartureCleanup &&
                match before.id with
                | none => false
                | some tid =>
                  !survivingPromptIds.contains tid && !promptLegendChanged curPreG
            | .permanent (.unattached _ fromHost) =>
              isDepartureCleanup &&
                !survivingPromptIds.contains fromHost && !promptLegendChanged curPreG
            | .permanent (.designation _ .ringBearer false)
            | .combat (.removedFromCombat _) => isDepartureCleanup
            | .continuousEffect (.expired eid spec?) =>
              isDepartureCleanup &&
                (spec?.orElse fun _ => (g.openBatchEffects.find? (·.1 == eid)).map Prod.snd).any fun spec =>
                  match spec with
                  | .permission .. | .replacement .. | .prevention .. | .gameRule .. =>
                    !promptLegendChanged curPreG
                  | .playerRule q r _ =>
                    (r != .legendRuleOff || !effCtrls.contains q) && !promptLegendChanged curPreG
                  | .layered scope eff _ =>
                    if promptLegendChanged curPreG then false
                    else
                      let scopeTouchesPromptAttachment : Bool :=
                        match scope with
                        | .objects tgtIds => tgtIds.any isPromptAttachment
                        | .creaturesControlledBy q =>
                          preG.objects.any (fun att =>
                            isPromptAttachment att.id && preG.controlledBy att q && preG.isCreature att)
                        | .permanentsOfSubtype q s =>
                          preG.objects.any (fun att =>
                            isPromptAttachment att.id && preG.controlledBy att q && preG.hasSubtype att s)
                        | .creaturesWithout _ =>
                          preG.objects.any (fun att =>
                            isPromptAttachment att.id && preG.isCreature att)
                      let safeLayer1To4Scope : Bool :=
                        match scope with
                        | .objects tgtIds =>
                          !tgtIds.any survivingPromptIds.contains && !tgtIds.any isPromptAttachment
                        | .creaturesControlledBy q | .permanentsOfSubtype q _ =>
                          !effCtrls.contains q &&
                            !survivingPromptIds.any (fun pid =>
                              (preG.findObject? pid).any (fun o => preG.controlledBy o q)) &&
                            !preG.objects.any (fun att =>
                              isPromptAttachment att.id && preG.controlledBy att q)
                        | .creaturesWithout _ => false
                      match eff with
                      | .colors .. | .ptCda _ | .ptSet .. | .ptModify .. | .ptSwitch => true
                      | .abilities add remove =>
                        if add.staticAbilities.isEmpty && remove != .all then
                          !scopeTouchesPromptAttachment
                        else
                          safeLayer1To4Scope
                      | _ => safeLayer1To4Scope
            | _ => false
          if !nonCharRules && (batch != some curBid || earliestPromptIdx?.isSome) then
            return false
        | .engine _ (.pauseBatch bid ..) _ =>
          if bid == curBid then
            depBid? := none
        | .engine _ (.object ..) _ | .engine _ (.materializeObject ..) _ =>
          if earliestPromptIdx?.isSome then
            return false
        | .engine _ (.pending (.chooseLegend q _ pIds)) _ =>
          depBid? := none
          if overlapsTarget pIds then
            effCtrls := pushEffCtrl effCtrls q
            if earliestPromptIdx?.isNone then
              earliestPromptIdx? := some i
            for x in pIds do
              if !promptIds.contains x then
                promptIds := promptIds.push x
        | _ => pure ()
      return !promptIds.isEmpty

/-- Candidate `ObjectId`s in `ids` that satisfied CR 704.5j for `p` and `name`
in `g.openBatchObjects` when `g.preBatchLegendSnapshotValid` holds
(CR 704.3 / 704.5j / 704.8). -/
def preBatchLegendChoiceIds (g : Game) (p : PlayerId) (name : String)
    (ids : Array ObjectId) (startIdxOverride? : Option Nat := none) : Array ObjectId :=
  if g.preBatchLegendSnapshotValid (startIdxOverride? := startIdxOverride?)
      (candidateIds := ids) (promptCtrl? := some p) then
    let preG : Game :=
      { g with
        objects := g.openBatchObjects
        players := g.openBatchPlayers
        activeEffects := g.openBatchEffects
        stack := g.openBatchStack }
    ids.filter fun oid =>
      (preG.findObject? oid).any fun preO =>
        preO.isOnBattlefield && preG.controlledBy preO p &&
          preG.treatedAsLegendary preO && preG.name preO == name
  else #[]

/-- Whether `o` remains a legal CR 704.5j legend-rule candidate for `p` and
`name`, given `preBatchLegendIds` from `preBatchLegendChoiceIds`. -/
def isMatchingLegendCandidate (g : Game) (p : PlayerId) (name : String)
    (preBatchLegendIds : Array ObjectId) (o : GameObject) : Bool :=
  o.isOnBattlefield && g.controlledBy o p &&
    ((g.treatedAsLegendary o && g.name o == name) || preBatchLegendIds.contains o.id)

/-- Candidate `ObjectId`s in `ids` that remain legal CR 704.5j legend-rule
choices for `p` and `name`, consulting `openBatchObjects` only when
`g.preBatchLegendSnapshotValid` holds (CR 704.3 / 704.5j / 704.8). -/
def validLegendChoiceIds (g : Game) (p : PlayerId) (name : String)
    (ids : Array ObjectId) (requireStillInGame : Bool := true)
    (startIdxOverride? : Option Nat := none) : Array ObjectId :=
  if requireStillInGame && !g.stillInGame p then #[]
  else
    let preBatchLegendIds :=
      g.preBatchLegendChoiceIds p name ids (startIdxOverride? := startIdxOverride?)
    ids.filter fun oid =>
      (g.findObject? oid).any (g.isMatchingLegendCandidate p name preBatchLegendIds)

/-- Whether `g.proposalCheckpoint` (`current`) is a nested mana-ability
checkpoint inside an enclosing spell/ability proposal
(`!g.outerProposalCheckpoints.isEmpty` and `g.events` after
`current.eventsSize` has an unclosed
`EngineChange.beginProposalAction (.manaAbility _)` with no
`EngineChange.proposedSpell (some _)`) (CR 601.2 / 602.2 / 605.3 / 734.1). -/
def isNestedManaProposalCheckpoint (g : Game) : Bool :=
  if g.outerProposalCheckpoints.isEmpty then false
  else
    match g.proposalCheckpoint with
    | none => false
    | some current => Id.run do
      let slice := g.events.extract (min current.eventsSize g.events.size) g.events.size
      let mut depth : Nat := 0
      let mut outerIsMana : Bool := false
      for ev in slice do
        match ev.change with
        | .engine (.proposedSpell (some _)) =>
          return false
        | .engine (.beginProposalAction kind) =>
          if depth == 0 then
            outerIsMana :=
              match kind with
              | .manaAbility _ => true
              | _ => false
          depth := depth + 1
        | .engine .endProposalAction =>
          if depth > 0 then
            depth := depth - 1
            if depth == 0 then
              outerIsMana := false
        | _ => pure ()
      return depth > 0 && outerIsMana

/-- Whether `g.proposalCheckpoint` is a standalone mana-ability checkpoint
with no enclosing spell/ability proposal (`g.outerProposalCheckpoints.isEmpty &&
g.proposalCheckpoint.isSome && g.proposedSpell.isNone`). -/
def isStandaloneManaProposalCheckpoint (g : Game) : Bool :=
  g.outerProposalCheckpoints.isEmpty && g.proposalCheckpoint.isSome && g.proposedSpell.isNone

/-- Whether `g.proposalCheckpoint` is an active mana-ability checkpoint
(either nested inside a spell/ability proposal or standalone). -/
def hasActiveManaProposalCheckpoint (g : Game) : Bool :=
  g.isNestedManaProposalCheckpoint || g.isStandaloneManaProposalCheckpoint

/-- If `g.proposalCheckpoint` is a nested mana-ability checkpoint inside an
enclosing spell/ability proposal, pop that nested mana checkpoint once via
`EngineChange.clearProposalCheckpoint` so the caller reads and reverses the
enclosing spell checkpoint (CR 601.2 / 602.2 / 605.3 / 734.1). -/
def popNestedManaProposalCheckpoint (g : Game) : Game :=
  if g.isNestedManaProposalCheckpoint then g.change .clearProposalCheckpoint else g

/-- The active spell/ability proposal checkpoint that an aborted proposal rewind
targets: when `g.isNestedManaProposalCheckpoint` holds, the outer spell/ability
checkpoint on `g.outerProposalCheckpoints.back?` (falling back to
`g.proposalCheckpoint`), and `g.proposalCheckpoint` otherwise (matching
`popNestedManaProposalCheckpoint` and `EngineChange.clearProposalCheckpoint`). -/
def targetProposalCheckpoint? (g : Game) : Option ProposalCheckpoint :=
  if g.isNestedManaProposalCheckpoint then
    g.outerProposalCheckpoints.back?.orElse (fun _ => g.proposalCheckpoint)
  else
    g.proposalCheckpoint

/-- Whether `g.currentBatch` is the pre-existing open batch recorded on
`g.targetProposalCheckpoint?` (`ckpt.currentBatch.map Prod.fst ==
g.currentBatch.map Prod.fst` for some open batch). -/
def isPreProposalCheckpointBatch (g : Game) : Bool :=
  match g.currentBatch, g.targetProposalCheckpoint? with
  | some (curBid, _), some ckpt => ckpt.currentBatch.map Prod.fst == some curBid
  | _, _ => false

/-- `EngineChange`s to clear an aborted no-rewind proposal (popping any active
nested mana checkpoint first before clearing `proposedSpell` and the promoted
spell/ability checkpoint, unless `alreadyClearedCkpt` indicates the aborted
proposal's checkpoints were already popped earlier in the same departure). -/
private def clearAbortedProposalChanges (g : Game) (alreadyClearedCkpt : Bool := false) :
    Array EngineChange :=
  if alreadyClearedCkpt then
    if g.proposedSpell.isSome then #[.proposedSpell none] else #[]
  else
    (if g.isNestedManaProposalCheckpoint then #[.clearProposalCheckpoint] else #[]) ++
      #[.proposedSpell none] ++
      (if g.proposalCheckpoint.isSome then #[.clearProposalCheckpoint] else #[])

/-- After `p` leaves, pending costs they would pay are not paid (CR 800.4f)
and other pending choices they would make are skipped or passed on
(CR 800.4g / 800.4h / 800.4j). Returns `(g, nextPending)` without journaling
`.pending` for the redirected prompt so `playerLeavesGameCore` can restore it
after the departure batch, control-loss exiles, and linked-exile returns.
Does not grant priority. -/
def redirectPendingAfterLeave (g : Game) (p : PlayerId)
    (abortedProposal : Bool := false) (pending : Pending := g.pending)
    (alreadyClearedProposalCkpt : Bool := false) : Game × Pending :=
  let abortedProp := abortedProposal || g.isProposalAbortedByLeave p
  let rewindAbortedProp :=
    abortedProp && g.proposalCheckpoint.isSome &&
      g.proposedSpell.any (fun prop => prop.caster != p && g.stillInGame prop.caster)
  let clearProp : Array EngineChange :=
    if abortedProp && !rewindAbortedProp then
      clearAbortedProposalChanges g alreadyClearedProposalCkpt
    else #[]
  let clearPending (g : Game) : Game :=
    if g.pending != .none then g.change (.pending .none) else g
  let clearPendingAnd (g : Game) (cs : Array EngineChange) : Game :=
    let all := (if g.pending != .none then #[EngineChange.pending .none] else #[]) ++ cs
    if all.isEmpty then g else g.changes all
  let hasDeclineBranch (st : InterpState) : Bool :=
    match st.stack.back? with
    | some (.branchOnChoice _ onNo) => match onNo with | .noop => false | _ => true
    | some (.afterOptionalCost _ _ _ onNo _ _) => match onNo with | .noop => false | _ => true
    | some (.unlessPays _ ifUnpaid) => match ifUnpaid with | .noop => false | _ => true
    | _ => false
  let declineInterpChoice (g : Game) : Game :=
    match g.currentInterpWait? with
    | some st =>
      if st.ctx.controller == p && !hasDeclineBranch st && st.queue.isEmpty && st.stack.size <= 1 then
        g.change (.interpWait? none)
      else
        g.change (.bindStepOutcome ⟨999⟩ { objects := #[], chosenNumber := -1, succeeded := false })
    | none => g
  let interpTargetsAllIllegal (g : Game) (st : InterpState) : Bool :=
    !st.ctx.targets.isEmpty &&
      g.sequenceAllTargetsIllegal st.ctx.controller
        { targets := st.ctx.targetSpec, body := .noop } st.ctx.targets st.ctx.sourceId
  match pending with
  | .none => (g, .none)
  | .declareAttackers =>
    if g.activePlayer == p then
      ((clearPending g).logMsg "no active player declares attackers (CR 800.4j)", .none)
    else (g, pending)
  | .declareBlockers =>
    let livingMate? :=
      g.livingPlayers.find? (fun m => g.areTeammates p m.id && g.defendingPlayers.contains m.id)
        |>.map (·.id)
    let filtered :=
      match livingMate? with
      | some mid =>
        if g.blockersQueue.contains mid then g.blockersQueue.filter (· != p)
        else g.blockersQueue.map (fun q => if q == p then mid else q)
      | none => g.blockersQueue.filter (· != p)
    if g.currentBlockersPlayer == p then
      if filtered.isEmpty then
        let g := clearPendingAnd g #[.blockersQueue #[]]
        let g := g.withBatch (some (.turnBased .declareBlockers)) fun g =>
          g.battlefield.foldl (fun acc o =>
            if o.status.attacking && !o.status.blocked then
              acc.record (GameEvent.remainedUnblocked acc.turnNumber (acc.snapshot o)
                (cause := some (.turnBased .declareBlockers)))
            else acc) g
        (g.logMsg "no active player remains to declare blockers (CR 800.4j)", .none)
      else
        (g.change (.blockersQueue filtered), .declareBlockers)
    else if filtered != g.blockersQueue then
      (g.change (.blockersQueue filtered), pending)
    else (g, pending)
  | .payOrLetCounter q _ spellId? =>
    if q == p then
      let g := clearPending g
      let g := g.logMsg s!"{(g.player p).name} does not pay (CR 800.4f)"
      match g.currentInterpWait? with
      | some st =>
        match st.stack.back? with
        | some (.unlessPays ..) =>
          (declineInterpChoice g, .none)
        | _ =>
          match spellId?.bind g.findObject? |>.filter (·.zone == .stack) with
          | none => (declineInterpChoice g, .none)
          | some o =>
            if g.controlledBy o p then (declineInterpChoice g, .none)
            else
              let g :=
                g.withOuterContStashed fun g =>
                  g.counterStackSpell o.id (controller := some st.ctx.controller)
              (g, g.pending)
      | none =>
        let caster := (g.currentResolvingContext?.bind Prod.snd).getD (g.opponent p)
        match spellId?.bind g.findObject? |>.filter (·.zone == .stack) with
        | none => (g, .none)
        | some o =>
          if g.controlledBy o p then (g, .none)
          else
            let g :=
              g.withOuterContStashed fun g =>
                g.counterStackSpell o.id (controller := some caster)
            (g, g.pending)
    else
      match spellId? with
      | some sid =>
        if !(g.findObject? sid).any (·.zone == .stack) then
          let g := clearPending g
          let g :=
            match g.currentInterpWait? with
            | some st =>
              if let some (.unlessPays ..) := st.stack.back? then
                g.change (.bindStepOutcome ⟨999⟩ { succeeded := true })
              else g
            | none => g
          (g, .none)
        else (g, pending)
      | none =>
        match g.currentInterpWait? with
        | some st =>
          if !g.stillInGame st.ctx.controller || interpTargetsAllIllegal g st then
            let g := clearPending g
            let g :=
              if let some (.unlessPays ..) := st.stack.back? then
                g.change (.bindStepOutcome ⟨999⟩ { succeeded := true })
              else g
            (g, .none)
          else (g, pending)
        | none => (g, pending)
  | .payWard q spellId cost chosen =>
    if q == p then
      let g := clearPending g
      let g := g.logMsg s!"{(g.player p).name} does not pay (CR 800.4f)"
      match (g.findObject? spellId).filter (·.zone == .stack) with
      | none => (g, .none)
      | some o =>
        if g.controlledBy o p then (g, .none)
        else
          let wardCtrl := ((g.resolvingAbility.bind g.findObject?).bind (·.controller)).getD (g.opponent p)
          let g :=
            g.withOuterContStashed fun g =>
              g.counterStackSpell spellId (controller := some wardCtrl)
          (g, g.pending)
    else if !(g.findObject? spellId).any (·.zone == .stack) then
      (clearPending g, .none)
    else
      match cost.items.toList with
      | [.sacrifice (.count (.const n)) (.filter pred)] =>
        let need := if n > 0 then n.toNat else 1
        let left := need - chosen.size
        let env : EvalEnv := { controller := q }
        let rem := (g.permanentsOf q).filter fun o =>
          !chosen.contains o.id && EvalExpr.evalObjectPred g env (.live o) pred
        if !chosen.isEmpty && rem.size < left then
          let g := (clearPending g).logMsg s!"{(g.player q).name} cannot finish paying ward"
          let wardCtrl := ((g.resolvingAbility.bind g.findObject?).bind (·.controller)).getD (g.opponent q)
          let g :=
            g.withOuterContStashed fun g =>
              g.counterStackSpell spellId (controller := some wardCtrl)
          (g, g.pending)
        else (g, pending)
      | _ => (g, pending)
  | .mayPayGeneric q _ =>
    if q == p then
      let g := declineInterpChoice (clearPending g)
      (g.logMsg s!"{(g.player p).name} does not pay (CR 800.4f)", .none)
    else (g, pending)
  | .chooseSacrificeCreature q chosen remaining =>
    let livingRem := remaining.filter g.stillInGame
    if q != p && !(g.creaturesControlledBy q).isEmpty then
      if livingRem != remaining then
        (g, .chooseSacrificeCreature q chosen livingRem)
      else (g, pending)
    else
      let g :=
        if q != p then
          g.logMsg s!"{(g.player q).name} has no creature to sacrifice"
        else g
      match g.nextActorWithCreatures livingRem with
      | none =>
        let skipped := livingRem.filter (fun r => (g.creaturesControlledBy r).isEmpty)
        let g := g.logForPlayers skipped (fun r =>
          s!"{(g.player r).name} has no creature to sacrifice")
        let g := clearPending g
        let g := g.withOuterContStashed fun g => g.finishChosenSacrifices chosen
        (g, g.pending)
      | some (np, rest) =>
        let prefixIdx := livingRem.findIdx? (· == np) |>.getD 0
        let skipped := (livingRem.extract 0 prefixIdx).filter (fun r => (g.creaturesControlledBy r).isEmpty)
        let g := g.logForPlayers skipped (fun r =>
          s!"{(g.player r).name} has no creature to sacrifice")
        (g.logMsg s!"{(g.player np).name} must sacrifice a creature",
         .chooseSacrificeCreature np chosen (rest.filter g.stillInGame))
  | .chooseDiscardCard q remaining =>
    let livingRem := remaining.filter g.stillInGame
    if q != p then
      if livingRem != remaining then
        (g, .chooseDiscardCard q livingRem)
      else (g, pending)
    else
      match g.nextActorWithHandCard livingRem with
      | none =>
        let skipped := livingRem.filter (fun r => (g.discardableHandIds r).isEmpty)
        let g := g.logForPlayers skipped (fun r =>
          s!"{(g.player r).name} has no card to discard")
        let g :=
          if g.conniveSource.isSome then
            (g.change (.conniveSource none)).logMsg
              "No card is discarded; the conniving creature does not receive a +1/+1 counter"
          else g
        let g := clearPendingAnd g #[
          .thirstDiscardsLeft 0,
          .pendingDiscardsLeft 0, .discardCountPerPlayer 0]
        let g :=
          match g.discardBatch with
          | some (dbBid, dbStartIdx) =>
            let g := g.change (.discardBatch none)
            if g.currentBatch.map Prod.fst == some dbBid then
              g.finishOpenBatchAndLinkedExile dbBid dbStartIdx
            else g
          | none => g
        (g, g.pending)
      | some (np, rest) =>
        let prefixIdx := livingRem.findIdx? (· == np) |>.getD 0
        let skipped := (livingRem.extract 0 prefixIdx).filter (fun r => (g.discardableHandIds r).isEmpty)
        let g := g.logForPlayers skipped (fun r =>
          s!"{(g.player r).name} has no card to discard")
        let nextLeft := if g.discardCountPerPlayer > 1 then g.discardCountPerPlayer else 0
        ((g.change (.pendingDiscardsLeft nextLeft)).logMsg s!"{(g.player np).name} must discard a card",
         .chooseDiscardCard np (rest.filter g.stillInGame))
  | .chooseTriggerToStack q =>
    if q == p then (clearPending g, .none) else (g, pending)
  | .chooseLegend q name ids =>
    if q == p then (clearPending g, .none)
    else
      let liveIds := g.validLegendChoiceIds q name ids
      if liveIds.size < 2 then (clearPending g, .none)
      else if liveIds != ids then (g, .chooseLegend q name liveIds)
      else (g, pending)
  | .chooseReplacement q _ =>
    let caster? := g.proposedSpell.map (·.caster)
    let hasPropBoundary :=
      caster?.any (fun c =>
        g.pendingReplacement.any (hasProposalBoundaryStep c) ||
          g.outerPendingReplacements.any (hasProposalBoundaryStep c))
    let nonPropBatchRepl :=
      !hasPropBoundary &&
        g.currentBatch.any (fun info => hasCloseBatchFor g info.1)
    if abortedProp && !nonPropBatchRepl then
      let remCont? :=
        match caster?, g.pendingReplacement with
        | some c, some pr =>
          if hasProposalBoundaryStep c pr then stripAbortedProposalCont c pr else some pr
        | _, _ => none
      let closeInfo? :=
        (g.pendingReplacement.bind findPausedCloseBatch?).orElse (fun _ =>
          g.outerPendingReplacements.findSomeRev? findPausedCloseBatch?)
      let g := clearPendingAnd g (#[.pendingReplacement remCont?] ++ clearProp)
      let g :=
        match closeInfo? with
        | some (batchId, startIdx) =>
          if g.currentBatch.map Prod.fst == some batchId && !hasCloseBatchFor g batchId then
            (g.finishOpenBatch batchId startIdx).flushQueuedLinkedExile
          else g
        | none => if g.currentBatch.isSome then g.change .clearPausedBatch else g
      (g, .none)
    else if q == p then
      -- CR 800.4h: keep `pendingReplacement` and any enclosing open batch intact so
      -- draining continuations transfers the replacement choice to the next living
      -- player (via `selectNextReplacementStep`) or finishes the event cleanly.
      (clearPendingAnd g clearProp, .none)
    else
      (if clearProp.isEmpty then g else g.changes clearProp, pending)
  | .assignCombatDamage q forAttackers =>
    let cleanAsgns := g.pendingBlockerAssignments.filter fun a =>
      (g.findObject? a.source).any (·.isOnBattlefield) &&
        a.toCreatures.all (fun (tid, _) => (g.findObject? tid).any (·.isOnBattlefield))
    let g :=
      if cleanAsgns != g.pendingBlockerAssignments then
        g.change (.pendingBlockerAssignments cleanAsgns)
      else g
    let already := cleanAsgns.map (·.source)
    let playerStillNeeds (r : PlayerId) : Bool :=
      (g.creaturesAssigningCombatDamage forAttackers).any fun o =>
        (if forAttackers then g.isOnActiveTeam r && (g.controllerOf o).any g.isOnActiveTeam
         else g.controlledBy o r) &&
          !already.contains o.id &&
          (g.legalCombatDamageRecipients o forAttackers).size ≥ 2 && g.combatDamageAmount o > 0
    if q == p then
      if forAttackers then
        let nextAtk? := (g.teamMembers p).find? (fun r =>
          r != p && g.stillInGame r && playerStillNeeds r)
        match nextAtk? with
        | some nextAtk =>
          (g.logMsg s!"{(g.player nextAtk).name} assigns combat damage (CR 800.4h)",
           .assignCombatDamage nextAtk true)
        | none =>
          ((clearPendingAnd g #[.pendingBlockerAssignments #[]]).logMsg
            "no active player assigns combat damage (CR 800.4j)", .none)
      else
        let nextP? := g.apnapPlayers.find? (fun r =>
          r != p && !g.isOnActiveTeam r && g.stillInGame r && playerStillNeeds r)
        match nextP? with
        | some nextP =>
          (g.logMsg s!"{(g.player nextP).name} assigns combat damage (CR 800.4h)",
           .assignCombatDamage nextP false)
        | none =>
          (clearPending g, .none)
    else if playerStillNeeds q then (g, pending)
    else if forAttackers then
      (clearPending g, .none)
    else
      let nextP? := g.apnapPlayers.find? (fun r =>
        r != q && r != p && !g.isOnActiveTeam r && g.stillInGame r && playerStillNeeds r)
      match nextP? with
      | some nextP =>
        (g.logMsg s!"{(g.player nextP).name} assigns combat damage (CR 800.4h)",
         .assignCombatDamage nextP false)
      | none =>
        (clearPending g, .none)
  | .chooseMode q =>
    if q == p || abortedProp then
      (clearPendingAnd g clearProp, .none)
    else
      let g :=
        g.withOuterContStashed fun g =>
          (clearPending g).chainPendingReplacement (.finishPostStep (.resumeChooseModeAfterLeave q))
      (g, .none)
  | .chooseTargets q =>
    if q == p || abortedProp then
      (clearPendingAnd g clearProp, .none)
    else
      let g :=
        g.withOuterContStashed fun g =>
          (clearPending g).chainPendingReplacement (.finishPostStep (.resumeChooseTargetsAfterLeave q))
      (g, .none)
  | .activateManaAbilities q | .chooseX q
  | .chooseAdditionalCost q | .chooseKicker q | .chooseRepeatableCost q _ | .chooseGift q
  | .chooseTeamwork q =>
    if q == p || abortedProp ||
        !g.proposedSpell.any (fun prop => prop.caster == q && (g.findObject? prop.spellId).isSome) then
      (clearPendingAnd g clearProp, .none)
    else (g, pending)
  | .chooseTeamworkCreatures q _
  | .sacrificePermanent q _ | .discardForAdditionalCost q =>
    if q == p || abortedProp then
      (clearPendingAnd g clearProp, .none)
    else
      let g :=
        g.withOuterContStashed fun g =>
          (clearPending g).chainPendingReplacement (.finishPostStep (.resumeProposalCostAfterLeave q pending))
      (g, .none)
  | .resolutionChoice q choice =>
    match choice with
    | .costPicks .. | .crew .. | .zemoBoastExile ..
    | .chooseCostCounterKinds _ _ _ _ _ _ _ none =>
      if q == p || abortedProp then
        (clearPendingAnd g clearProp, .none)
      else
        let g :=
          g.withOuterContStashed fun g =>
            (clearPending g).chainPendingReplacement (.finishPostStep (.resumeProposalCostAfterLeave q pending))
        (g, .none)
    | .chooseCostCounterKinds _ _ _ tid _ remIds chosen (some _) =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        let allIds := (chosen.map Prod.fst).push tid ++ remIds
        if !allIds.all (fun id => (g.findObject? id).isSome) then
          let g := declineInterpChoice (clearPending g)
          (g, .none)
        else (g, pending)
    | .mayCastUpToFromExile ids left =>
      if q == p then
        let g := g.changes (#[.pendingMayCastFromExile none] ++ clearProp)
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        let liveIds := ids.filter fun id =>
          (g.findObject? id).any (fun o => o.zone == .exile && !o.printed.isToken && !g.isLand o)
        if liveIds.isEmpty || left == 0 then
          let g := g.changes #[.pendingMayCastFromExile none]
          let g := declineInterpChoice (clearPending g)
          (g, .none)
        else if liveIds != ids then
          (g, .resolutionChoice q (.mayCastUpToFromExile liveIds left))
        else (g, pending)
    | .mayCastSuspended id =>
      if q == p then
        let g := g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        let alive := (g.findObject? id).any (fun o => o.zone == .exile && !o.printed.isToken && !g.isLand o)
        if !alive then
          let g := declineInterpChoice (clearPending g)
          (g, .none)
        else (g, pending)
    | .mayWheel n rest accepted =>
      let living := rest.filter g.stillInGame
      let acceptedLiving := accepted.filter g.stillInGame
      if q != p then
        if living != rest || acceptedLiving != accepted then
          (g, .resolutionChoice q (.mayWheel n living acceptedLiving))
        else (g, pending)
      else
        let g := if clearProp.isEmpty then g else g.changes clearProp
        match living[0]? with
        | none =>
          let g := clearPending g
          let g :=
            if acceptedLiving.isEmpty then g
            else
              g.withOuterContStashed fun g =>
                g.chainPendingReplacement (.finishPostStep (.wheelOfferNext n #[] acceptedLiving))
          (g, .none)
        | some next =>
          (g.logMsg s!"{(g.player next).name} may discard their hand and draw {n} cards",
           .resolutionChoice next (.mayWheel n (living.extract 1 living.size) acceptedLiving))
    | .sacrificeCreatureEach controller rest chosen =>
      let living := rest.filter (fun r => g.stillInGame r && !(g.creaturesControlledBy r).isEmpty)
      if q != p && !(g.creaturesControlledBy q).isEmpty then
        if living != rest then (g, .resolutionChoice q (.sacrificeCreatureEach controller living chosen)) else (g, pending)
      else
        let g := if q == p && !clearProp.isEmpty then g.changes clearProp else g
        match living[0]? with
        | some next =>
          (g.logMsg s!"{(g.player next).name} sacrifices a creature",
           .resolutionChoice next (.sacrificeCreatureEach controller (living.extract 1 living.size) chosen))
        | none =>
          let youSacrificed :=
            g.stillInGame controller &&
              chosen.any (fun id => (g.findObject? id).any (fun o => o.isOnBattlefield && g.controlledBy o controller))
          let pairs := chosen.filterMap (fun id =>
            match g.findObject? id with
            | some o => if o.isOnBattlefield then some ((g.controllerOf o).getD o.owner, id) else none
            | none => none)
          let preBf := g.battlefield
          let g := clearPending g
          let g :=
            g.withOuterContStashed fun g =>
              g.withBatch none fun g =>
                g.sacrificePermanentsLoop pairs (preBattlefield := some preBf)
                  (createBeastFor := if youSacrificed then some controller else none)
          (g, g.pending)
    | .sacrificeNontokenEach rest chosen =>
      let hasNontoken (r : PlayerId) :=
        g.stillInGame r && (g.permanentsOf r).any (fun o => g.isCreature o && !o.printed.isToken)
      let living := rest.filter hasNontoken
      if q != p && hasNontoken q then
        if living != rest then (g, .resolutionChoice q (.sacrificeNontokenEach living chosen)) else (g, pending)
      else
        let g := if q == p && !clearProp.isEmpty then g.changes clearProp else g
        match living[0]? with
        | some next =>
          (g.logMsg s!"{(g.player next).name} sacrifices a nontoken creature",
           .resolutionChoice next (.sacrificeNontokenEach (living.extract 1 living.size) chosen))
        | none =>
          let pairs := chosen.filterMap (fun id =>
            match g.findObject? id with
            | some o => if o.isOnBattlefield then some ((g.controllerOf o).getD o.owner, id) else none
            | none => none)
          let preBf := g.battlefield
          let g := clearPending g
          let g :=
            g.withOuterContStashed fun g =>
              g.withBatch none fun g =>
                g.sacrificePermanentsLoop pairs (preBattlefield := some preBf)
          (g, g.pending)
    | .sacrificeDamager ids rest controller chosen =>
      let living := rest.filter g.stillInGame
      let liveIds := ids.filter (fun id =>
        (g.findObject? id).any (fun o => o.isOnBattlefield && g.isCreature o && g.controlledBy o q))
      if q != p && liveIds.size > 1 then
        if liveIds == ids && living == rest then (g, pending)
        else (g, .resolutionChoice q (.sacrificeDamager liveIds living controller chosen))
      else
        let g := clearPendingAnd g (if q == p then clearProp else #[])
        let g :=
          if q != p && liveIds.isEmpty then
            g.logMsg s!"{(g.player q).name} controls no creature that dealt combat damage this turn"
          else g
        let chosen' :=
          if q != p && liveIds.size == 1 then chosen.push (q, liveIds[0]!)
          else chosen
        advanceSacDamagersAfterLeave g controller living chosen'
    | .discardTwo controller rest draws chosen =>
      let living := rest.filter g.stillInGame
      let chosenLiving := chosen.filter (fun (r, _) => g.stillInGame r)
      if q != p then
        if living != rest || chosenLiving != chosen then
          (g, .resolutionChoice q (.discardTwo controller living draws chosenLiving))
        else (g, pending)
      else
        let g := clearPendingAnd g clearProp
        match living[0]? with
        | some next =>
          if (g.discardableHandIds next).size > 2 then
            (g.logMsg s!"{(g.player next).name} discards two cards",
             .resolutionChoice next (.discardTwo controller (living.extract 1 living.size) draws chosenLiving))
          else
            let g :=
              g.withOuterContStashed fun g =>
                g.chainPendingReplacement (.finishPostStep (.continueDiscardTwo controller living draws chosenLiving))
            (g, .none)
        | none =>
          let g :=
            if (g.stillInGame controller && draws > 0) || !chosenLiving.isEmpty then
              g.withOuterContStashed fun g =>
                g.chainPendingReplacement (.finishPostStep (.continueDiscardTwo controller #[] draws chosenLiving))
            else g
          (g, .none)
    | .worldsPutCreatures _ =>
      if q != p then
        let g :=
          match g.currentInterpWait? with
          | some st =>
            match st.stack.back? with
            | some (.worldsCollectPlayers ev rest ch) =>
              let living := rest.filter g.stillInGame
              if living != rest then
                g.change (.interpWait? (some { st with stack := st.stack.pop.push (.worldsCollectPlayers ev living ch) }))
              else g
            | _ => g
          | none => g
        (g, pending)
      else
        let g := if clearProp.isEmpty then g else g.changes clearProp
        (declineInterpChoice (clearPending g), .none)
    | .chooseEnteringAttackTarget remaining chosen cause =>
      let stagedClean := g.stagedAttackTokenBatches.filter (fun b => g.stillInGame b.controller)
      let g :=
        if stagedClean != g.stagedAttackTokenBatches then
          g.change (.stagedAttackTokenBatches stagedClean)
        else g
      let chosenClean := chosen.filterMap fun (item, tgt?) =>
        match sanitizeEnteringAttackItem g item with
        | none => none
        | some item' =>
          let validTgt? := tgt?.filter (fun t => (filterLivingAttackTargets g item'.controller #[t]).size == 1)
          some (item', validTgt?.orElse (fun _ => item'.options[0]?))
      if q != p then
        let remClean := remaining.filterMap (sanitizeEnteringAttackItem g)
        let (restAfter, chosen') := advanceFixedEnteringAttackItems remClean chosenClean
        if restAfter.isEmpty then
          let g :=
            g.withOuterContStashed fun g =>
              (clearPending g).chainPendingReplacement
                (.commitEnteringAttackItems chosen' cause true)
          (g, .none)
        else if restAfter != remaining || chosen' != chosen then
          let nextCtrl := restAfter[0]!.controller
          (g, .resolutionChoice nextCtrl (.chooseEnteringAttackTarget restAfter chosen' cause))
        else (g, pending)
      else
        let remTail := (remaining.extract 1 remaining.size).filterMap (sanitizeEnteringAttackItem g)
        let (restAfter, chosen') := advanceFixedEnteringAttackItems remTail chosenClean
        let g := if clearProp.isEmpty then g else g.changes clearProp
        match restAfter[0]? with
        | some nextItem =>
          let nextCtrl := nextItem.controller
          let nextNm := g.enteringAttackItemName nextItem
          (g.logMsg s!"{(g.player nextCtrl).name} chooses what {nextNm} enters attacking",
           .resolutionChoice nextCtrl (.chooseEnteringAttackTarget restAfter chosen' cause))
        | none =>
          let g :=
            g.withOuterContStashed fun g =>
              (clearPending g).chainPendingReplacement
                (.commitEnteringAttackItems chosen' cause true)
          (g, .none)
    | .discardFromRevealedHand victim _ | .exileFromRevealedHand victim _ =>
      if p == victim || q == p then
        (clearPendingAnd g (if q == p then clearProp else #[]), .none)
      else (g, pending)
    | .extrapolatePick revealer ids =>
      if p == revealer then
        (clearPendingAnd g (if q == p then clearProp else #[]), .none)
      else if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        match (g.livingOpponents revealer)[0]? with
        | some opp =>
          (g.logMsg s!"{opp.name} chooses one of them (CR 800.4h)",
           .resolutionChoice opp.id (.extrapolatePick revealer ids))
        | none =>
          let g := clearPending g
          match ids.find? (fun id => (g.findObject? id).isSome) with
          | some id =>
            let name := g.name (g.object! id)
            let g :=
              g.withOuterContStashed fun g =>
                let (g, _) := g.move id (.hand revealer) none
                if let .chooseReplacement .. := g.pending then
                  g.chainPendingReplacement (.finishPostStep (.logPutsIntoHand revealer id name))
                else if (g.followMovedToZone? id (· == .hand revealer)).isSome then
                  g.logMsg s!"{(g.player revealer).name} puts {name} into their hand"
                else g
            (g, g.pending)
          | none => (g, .none)
      else (g, pending)
    | .riddlesChoosePile controller faceUp faceDown =>
      if p == controller then
        (clearPendingAnd g (if q == p then clearProp else #[]), .none)
      else if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        match (g.livingOpponents controller)[0]? with
        | some opp =>
          (g.logMsg s!"{opp.name} chooses a pile (CR 800.4h)",
           .resolutionChoice opp.id (.riddlesChoosePile controller faceUp faceDown))
        | none =>
          let outerCont? := g.pendingReplacement
          let g :=
            clearPendingAnd g (if outerCont?.isSome then #[.pendingReplacement none] else #[])
          let g := g.withBatch none fun g =>
            faceUp.foldl (fun acc id =>
              if (acc.findObject? id).isSome then (acc.move id (.hand controller) none).1 else acc) g
          let g := g.withBatch none fun g =>
            g.moveCardsToGraveyardLoop faceDown
          let g :=
            match outerCont? with
            | some outer => g.chainPendingReplacement outer
            | none => g
          (g, g.pending)
      else (g, pending)
    | .palantirMayDraw controller sourceId =>
      if p == controller then
        (clearPendingAnd g (if q == p then clearProp else #[]), .none)
      else if q == p then
        let g := clearPendingAnd g clearProp
        let g :=
          if g.stillInGame controller then
            g.withOuterContStashed fun g =>
              g.chainPendingReplacement (.finishPostStep (.millSourceInfluenceCount controller sourceId))
          else g
        (g, .none)
      else (g, pending)
    | .tricksterLibrary caster id connive sourceId =>
      if p == caster then
        (clearPendingAnd g (if q == p then clearProp else #[]), .none)
      else if q == p || !(g.findObject? id).any (fun o => o.isOnBattlefield && g.isCreature o) then
        let g := clearPendingAnd g (if q == p then clearProp else #[])
        let g :=
          if q != p && g.stillInGame caster then
            g.logMsg "The target is no longer legal"
          else g
        let g :=
          if g.stillInGame caster && connive.isSome then
            g.withOuterContStashed fun g =>
              g.chainPendingReplacement (.finishPostStep (.conniveTricksterTarget caster connive sourceId))
          else g
        (g, .none)
      else (g, pending)
    | .mayCastGrima cardId others victim =>
      if p == victim then
        (clearPendingAnd g (if q == p then clearProp else #[]), .none)
      else if q == p then
        let g := clearPendingAnd g clearProp
        if g.stillInGame victim then
          let live := (others.push cardId).filter (fun id => (g.findObject? id).any (·.zone == .exile))
          if live.isEmpty then (g, .none)
          else
            let log := s!"{(g.player victim).name} puts the exiled cards on the bottom of their library in a random order"
            let (g, cause) : Game × Option EventCause :=
              match g.lastMoveCauseOf? cardId with
              | some c => (g, some c)
              | none =>
                match g.currentResolvingContext? with
                | some (src, ctrl) =>
                  let (g, c) := g.allocDelayedCause ctrl src
                  (g, some c)
                | none => (g, none)
            if g.pending == .none && live.size > 1 then
              (g.logMsg log, .resolveRandom (.orderInto live (.library victim) cause))
            else
              let g :=
                g.withOuterContStashed fun g =>
                  g.requestOrderInto live (.library victim) log (cause := cause)
              (g, g.pending)
        else (g, .none)
      else (g, pending)
    | .mayBeginOnBattlefield cards =>
      let liveCards := cards.filter (fun id =>
        (g.findObject? id).any (fun o => g.stillInGame o.owner && o.zone == .hand o.owner))
      if liveCards.isEmpty then
        (clearPendingAnd g (if q == p then clearProp else #[]), .none)
      else
        let firstObj := g.object! liveCards[0]!
        let nextOwner := firstObj.owner
        if q == p then
          let g := (if clearProp.isEmpty then g else g.changes clearProp).logMsg
            s!"{(g.player nextOwner).name} may begin the game with {g.name firstObj} on the battlefield"
          (g, .resolutionChoice nextOwner (.mayBeginOnBattlefield liveCards))
        else if liveCards != cards then
          (g, .resolutionChoice nextOwner (.mayBeginOnBattlefield liveCards))
        else (g, pending)
    | .triggerModes objId remaining chosen =>
      if q == p then
        (clearPendingAnd g clearProp, .none)
      else
        let g :=
          g.withOuterContStashed fun g =>
            (clearPending g).chainPendingReplacement
              (.finishPostStep (.resumeTriggerModesAfterLeave q objId remaining chosen))
        (g, .none)
    | .upToTriggerModes objId remaining chosen =>
      if q == p then
        (clearPendingAnd g clearProp, .none)
      else
        let g :=
          g.withOuterContStashed fun g =>
            (clearPending g).chainPendingReplacement
              (.finishPostStep (.resumeUpToTriggerModesAfterLeave q objId remaining chosen))
        (g, .none)
    | .hawkeyeModes left chosen objId? =>
      if q == p then
        (clearPendingAnd g clearProp, .none)
      else
        match objId? with
        | none =>
          (clearPending g, .none)
        | some objId =>
          let g :=
            g.withOuterContStashed fun g =>
              (clearPending g).chainPendingReplacement
                (.finishPostStep (.resumeHawkeyeModesAfterLeave q objId left chosen))
          (g, .none)
    | .stackHydeMode objId | .stackTriggerUnusedMode objId _ _ _ =>
      if q == p then
        (clearPendingAnd g clearProp, .none)
      else if !(g.findObject? objId).any (·.zone == .stack) then
        (clearPending g, .none)
      else (g, pending)
    | .blackGatePlayer oid players =>
      let players' := players.filter g.stillInGame
      if q == p then
        (clearPendingAnd g clearProp, .none)
      else if !(g.findObject? oid).any (fun o => o.isOnBattlefield && g.isCreature o) then
        let g := (clearPending g).logMsg "The target is no longer legal"
        (g, .none)
      else if players'.isEmpty then
        (clearPending g, .none)
      else if players'.size == 1 then
        ((clearPending g).applyBlackGateUnblockable oid players'[0]!, .none)
      else if players' != players then
        (g, .resolutionChoice q (.blackGatePlayer oid players'))
      else (g, pending)
    | .mayCastCards ids withoutPaying exileInstead maxMv? =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        let ids' := ids.filter (fun id => (g.findObject? id).isSome)
        if ids'.isEmpty then
                    let g := declineInterpChoice (clearPending g)
          (g, .none)
        else if ids' != ids then
          (g, .resolutionChoice q (.mayCastCards ids' withoutPaying exileInstead maxMv?))
        else (g, pending)
    | .mayChangeSpellTarget spellId index staged =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else if !(g.findObject? spellId).any (fun o => o.zone == .stack) then
                let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        let staged' := g.revertGoneStagedTargets (g.stackEntry? spellId) staged
        if staged' != staged then
          (g, .resolutionChoice q (.mayChangeSpellTarget spellId index staged'))
        else (g, pending)
    | .newTargetsForCopies copies | .newTargetsForCopySlot copies _ _ =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        let live := copies.filter (fun cid => (g.findObject? cid).any (fun o => o.zone == .stack))
        if live.isEmpty then
                    let g := declineInterpChoice (clearPending g)
          (g, .none)
        else if live[0]? != copies[0]? then
          (g, .resolutionChoice q (.newTargetsForCopies live))
        else
          match choice with
          | .newTargetsForCopySlot _ s st =>
            let st' := g.revertGoneStagedTargets (copies[0]?.bind g.stackEntry?) st
            if live != copies || st' != st then
              (g, .resolutionChoice q (.newTargetsForCopySlot live s st'))
            else (g, pending)
          | _ =>
            if live != copies then
              (g, .resolutionChoice q (.newTargetsForCopies live))
            else (g, pending)
    | .chooseTokenCopyObject ids mods count tapped attacking attackingTarget extraCounters cause sourceId attackTargetOptions =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        let liveIds := ids.filter fun oid =>
          (g.findObject? oid).isSome || (g.lastKnownBefore? oid).isSome
        let liveOpts :=
          if attackTargetOptions.isEmpty then #[]
          else filterLivingAttackTargets g q attackTargetOptions
        let liveAttacking :=
          if !attackTargetOptions.isEmpty && liveOpts.isEmpty then false else attacking
        if liveIds.isEmpty then
          (clearPending g, .none)
        else if liveIds.size == 1 then
          if liveAttacking && attackingTarget.isNone then
            let g := g.withOuterContStashed fun g =>
              (clearPending g).chainPendingReplacement
                (.createAndMarkTokensAttacking q (.copyOf (.target 0) mods) count tapped true
                  sourceId cause { controller := q, targetSlots := #[#[.permanent liveIds[0]!]] }
                  extraCounters liveOpts)
            (g, .none)
          else
            let g := g.withOuterContStashed fun g =>
              let g := clearPending g
              match g.resolveCopyTokenForObject? liveIds[0]! mods with
              | none => g.logMsg "no token is created (CR 111.5 / 111.12)"
              | some printed =>
                let resolvedTarget := g.resolveEnteringAttackTarget? q liveAttacking attackingTarget
                let isAttacking := resolvedTarget.isSome
                (g.createToken q printed (tapped := tapped) (attacking := isAttacking)
                  (attackingTarget := resolvedTarget) (extraCounters := extraCounters)
                  (recordRecent := true) (cause := cause) (count := count)).1
            (g, g.pending)
        else if liveIds != ids || liveOpts != attackTargetOptions || liveAttacking != attacking then
          (g, .resolutionChoice q (.chooseTokenCopyObject liveIds mods count tapped liveAttacking attackingTarget extraCounters cause sourceId liveOpts))
        else (g, pending)
    | .sacrificeLeastPower ids =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        let liveTied := (g.leastPowerCreatures q).map (·.id)
        if liveTied.size ≤ 1 then
          let g := g.withOuterContStashed fun g =>
            (clearPending g).sacrificeLeastPowerCreature q
          (g, g.pending)
        else if liveTied != ids then
          (g, .resolutionChoice q (.sacrificeLeastPower liveTied))
        else (g, pending)
    | .hydeRemoveCounter ids =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        let live := (g.permanentsOf q).filter (fun o => g.isCreature o && o.status.hasCounters) |>.map (·.id)
        if live.size ≤ 1 then
          let targets := if live.isEmpty then #[] else #[Target.permanent live[0]!]
          let g := g.withOuterContStashed fun g =>
            (clearPending g).applyHydeMode q none 1 targets
          (g, g.pending)
        else if live != ids then
          (g, .resolutionChoice q (.hydeRemoveCounter live))
        else (g, pending)
    | .chooseCards ids max purpose =>
      if q == p then
        let g := g.changes (#[.stashedCause none] ++ clearProp)
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        match purpose with
        | .amassArmy subtype n attach =>
          let liveIds := ids.filter (fun id =>
            (g.findObject? id).any (fun o =>
              o.isOnBattlefield && g.controlledBy o q && g.hasSubtype o .army))
          if liveIds.isEmpty then
            let g := g.withOuterContStashed fun g =>
              let cause := g.stashedCause
              let g := (clearPending g).change (.stashedCause none)
              g.amass q subtype n attach (cause := cause)
            (g, g.pending)
          else if liveIds.size == 1 then
            let g := g.withOuterContStashed fun g =>
              let cause := g.stashedCause
              let g := (clearPending g).change (.stashedCause none)
              g.finishAmassOn q liveIds[0]! subtype n attach (cause := cause)
            (g, g.pending)
          else if liveIds != ids then
            (g, .resolutionChoice q (.chooseCards liveIds max purpose))
          else (g, pending)
        | .keepDestroyRest =>
          let liveIds := (g.battlefield.filter (g.isCreature ·)).map (·.id)
          if liveIds.size ≤ max then
            let g := g.withOuterContStashed fun g =>
              (clearPending g).finishChooseCards q liveIds .keepDestroyRest
            (g, g.pending)
          else if liveIds != ids then
            (g, .resolutionChoice q (.chooseCards liveIds max .keepDestroyRest))
          else (g, pending)
        | _ =>
          let liveIds := ids.filter (fun id => (g.findObject? id).isSome)
          if liveIds.isEmpty then
            let g := g.change (.stashedCause none)
            let g := declineInterpChoice (clearPending g)
            (g, .none)
          else if liveIds != ids then
            (g, .resolutionChoice q (.chooseCards liveIds max purpose))
          else (g, pending)
    | .attachAnyEquipment hostId eligible =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        let liveEligible := eligible.filter (fun id =>
          (g.findObject? id).any (fun o => o.isOnBattlefield && g.isEquipment o))
        if !(g.findObject? hostId).any (fun o =>
            o.isOnBattlefield && g.isCreature o && g.controlledBy o q) ||
            liveEligible.isEmpty then
                    let g := declineInterpChoice (clearPending g)
          (g, .none)
        else if liveEligible != eligible then
          (g, .resolutionChoice q (.attachAnyEquipment hostId liveEligible))
        else (g, pending)
    | .maySacrificeAnotherCreatureForPower sid =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else if !((g.creaturesControlledBy q).any (·.id != sid)) then
        let g := g.logMsg "No other creature to sacrifice"
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else (g, pending)
    | .maySacrificeAnotherForDrawTreasure sid =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else if !((g.permanentsOf q).any (fun o =>
          o.id != sid && (g.isCreature o || g.isArtifact o))) then
        let g := g.logMsg "Nothing to sacrifice"
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else (g, pending)
    | .maySacrificeThese n ids =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        let liveIds := ids.filter (fun id =>
          (g.findObject? id).any (fun o => o.isOnBattlefield && g.controlledBy o q))
        if liveIds.size < n then
          let g := g.logMsg "Nothing to sacrifice"
          let g := declineInterpChoice (clearPending g)
          (g, .none)
        else if liveIds != ids then
          (g, .resolutionChoice q (.maySacrificeThese n liveIds))
        else (g, pending)
    | .sheHulkMayDamage _ target sourceId =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else if !(g.legalTargetsForSpec q .anyTarget sourceId).contains target then
        let g := g.logMsg "The target is no longer legal"
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else (g, pending)
    | .widowMayCounter sourceId exiled =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else if !(sourceId.bind g.findObject?).any (·.isOnBattlefield) then
        let g := g.withOuterContStashed fun g =>
          (clearPending g).grantWidowCast q exiled
        (g, g.pending)
      else if exiled.any (fun id => (g.findObject? id).isNone) then
        (g, .resolutionChoice q (.widowMayCounter sourceId none))
      else (g, pending)
    | .topOrBottomDamage id _ _ =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else if !(g.findObject? id).any (·.isOnBattlefield) then
                let g := declineInterpChoice (clearPending g)
        (g, .none)
      else (g, pending)
    | .chooseKeyword objectId _ | .mayBecomeBasePT objectId _ _ =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else if !(g.findObject? objectId).any (·.isOnBattlefield) then
                let g := declineInterpChoice (clearPending g)
        (g, .none)
      else (g, pending)
    | .mayMovePlusOne sourceId =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else if !(g.findObject? sourceId).any (fun o =>
          o.isOnBattlefield && o.status.plusOnePlusOne > 0) then
                let g := declineInterpChoice (clearPending g)
        (g, .none)
      else (g, pending)
    | .mayMoveAllCounters fromId toId =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else if !(g.findObject? fromId).any (·.isOnBattlefield) ||
          !(g.findObject? toId).any (·.isOnBattlefield) then
                let g := declineInterpChoice (clearPending g)
        (g, .none)
      else (g, pending)
    | .mayTapSourceThen _ sourceId =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else if !(g.findObject? sourceId).any (fun o =>
          o.isOnBattlefield && !o.status.tapped) then
                let g := declineInterpChoice (clearPending g)
        (g, .none)
      else (g, pending)
    | .nickFuryMayTransform id rest =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else if !(g.findObject? id).any (fun o =>
          o.isOnBattlefield && (g.baseCard o).otherFace.isSome && !g.cantTransform o) then
        let g := g.withOuterContStashed fun g =>
          let cause := g.lastMoveCauseOf? id
                    let g := declineInterpChoice (clearPending g)
          g.putRestOnBottomRandom q rest (cause := cause)
        (g, g.pending)
      else (g, pending)
    | .orderLibraryBottom ids =>
      if q == p then
        let g := g.changes (#[.stashedCause none] ++ clearProp)
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        let liveIds := ids.filter (fun id => (g.findObject? id).any (·.zone == .library q))
        if liveIds.size ≤ 1 then
          let g := g.withOuterContStashed fun g =>
            let cause := g.stashedCause.orElse (fun _ => liveIds[0]?.bind g.lastMoveCauseOf?)
            let g := g.changes #[.stashedCause none]
            let g := declineInterpChoice (clearPending g)
            if !liveIds.isEmpty then
              g.moveIdsInOrder liveIds (.library q) (cause := cause)
                (log := s!"{(g.player q).name} puts the rest on the bottom of their library")
            else g
          (g, g.pending)
        else if liveIds != ids then
          (g, .resolutionChoice q (.orderLibraryBottom liveIds))
        else (g, pending)
    | .searchLibrary eligible count dest after kind
    | .maySearchLibrary eligible count dest after kind =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        let liveEligible := eligible.filter (fun id => (g.findObject? id).isSome)
        (g,
          if liveEligible != eligible then
            .resolutionChoice q (match choice with
              | .searchLibrary .. => .searchLibrary liveEligible count dest after kind
              | _ => .maySearchLibrary liveEligible count dest after kind)
          else pending)
    | .castCopiesFree ids budget castsLeft =>
      if q == p then
        let alive := ids.filter (fun id => (g.findObject? id).any (·.zone == .exile))
        let g :=
          if alive.isEmpty then g
          else
            g.withBatch (some (.stateBased .copyOutsideStackOrBf)) fun g =>
              alive.foldl (fun g id =>
                g.ceaseToExist id (cause := some (.stateBased .copyOutsideStackOrBf))) g
        let g := g.changes (#[.pendingFreeCopies none] ++ clearProp)
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        let alive := ids.filter (fun id => (g.findObject? id).any (·.zone == .exile))
        let castable := alive.filter (fun id =>
          (g.findObject? id).any (fun o => g.objectManaValue o ≤ budget))
        if castable.isEmpty || castsLeft == 0 then
          let g :=
            if alive.isEmpty then g
            else
              g.withBatch (some (.stateBased .copyOutsideStackOrBf)) fun g =>
                alive.foldl (fun g id =>
                  g.ceaseToExist id (cause := some (.stateBased .copyOutsideStackOrBf))) g
          let g := g.changes #[.pendingFreeCopies none]
          let g := declineInterpChoice (clearPending g)
          (g, .none)
        else if alive != ids then
          (g, .resolutionChoice q (.castCopiesFree alive budget castsLeft))
        else (g, pending)
    | .mayCastCopy copyId =>
      if q == p then
        let g : Game :=
          match g.findObject? copyId with
          | some (o : GameObject) =>
            if o.zone == Zone.exile && o.isCopy then
              let objName := g.name o
              (g.ceaseToExist o.id (cause := some (.stateBased .copyOutsideStackOrBf))).logMsg
                s!"The copy of {objName} ceases to exist"
            else g
          | none => g
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else if !(g.findObject? copyId).any (·.zone == .exile) then
                let g := declineInterpChoice (clearPending g)
        (g, .none)
      else (g, pending)
    | .mayCastCascade cardId others =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else
        let liveOthers := others.filter (fun id => (g.findObject? id).any (·.zone == .exile))
        if !(g.findObject? cardId).any (·.zone == .exile) then
          let g :=
            g.withOuterContStashed fun g =>
              let cause := g.lastMoveCauseOf? cardId
              let g := declineInterpChoice (clearPending g)
              if liveOthers.isEmpty then g
              else
                g.requestOrderInto liveOthers (.library q)
                  s!"{(g.player q).name} puts the exiled cards on the bottom of their library in a random order"
                  (cause := cause)
          (g, g.pending)
        else if liveOthers != others then
          (g, .resolutionChoice q (.mayCastCascade cardId liveOthers))
        else (g, pending)
    | _ =>
      if q == p then
        let g := if clearProp.isEmpty then g else g.changes clearProp
        let g := declineInterpChoice (clearPending g)
        (g, .none)
      else (g, pending)
  | .mayDiscardDraw q _ | .maySacArtifactOrDiscard q _ =>
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := declineInterpChoice (clearPending g)
      (g.logMsg s!"{(g.player p).name} declines (CR 800.4f)", .none)
    else (g, pending)
  | .scry q .. | .surveil q .. =>
    if q == p then
      let g := g.changes (#[.surveilReturnMvAtMost none] ++ clearProp)
      let g := declineInterpChoice (clearPending g)
      let g :=
        g.withOuterContStashed fun g =>
          g.chainPendingReplacement .finishLibraryLook
      (g, .none)
    else (g, pending)
  | .sacrificeCreature q =>
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := declineInterpChoice (clearPending g)
      (g, .none)
    else if (g.sacrificeCreatureChoices q).isEmpty then
      let g := g.logMsg
        s!"{(g.player q).name} has no creature to sacrifice"
      let g := declineInterpChoice (clearPending g)
      (g, .none)
    else (g, pending)
  | .mayAttachEquipment q hostId sourceId =>
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := declineInterpChoice (clearPending g)
      (g, .none)
    else if !(g.findObject? hostId).any (fun o => o.isOnBattlefield && g.isCreature o) ||
        (sourceId.isSome && !(g.legalTargetsForSpec q .permanent sourceId).contains (Target.permanent hostId)) ||
        !(g.permanentsOf q).any g.isEquipment then
            let g := declineInterpChoice (clearPending g)
      (g, .none)
    else (g, pending)
  | .maySacrificeAnotherBolg q bolgId =>
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := declineInterpChoice (clearPending g)
      (g, .none)
    else if !((g.creaturesControlledBy q).any (·.id != bolgId)) then
            let g := declineInterpChoice (clearPending g)
      (g, .none)
    else (g, pending)
  | .recruitDiscard q
  | .mayCastFromLooked q _ _ | .putOnBottom q _
  | .mayPutLandFromHand q
  | .mayHaveVillainConnive q _ _ | .declareMulligan q | .chooseProliferate q _ =>
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := declineInterpChoice (clearPending g)
      (g, .none)
    else (g, pending)
  | .mayCastExiledElseDamage q cardId n sid _ =>
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      let g := declineInterpChoice (clearPending g)
      let g := g.logMsg s!"{(g.player p).name} declines (CR 800.4f)"
      let g :=
        if n > 0 then
          g.withOuterContStashed fun g =>
            g.chainPendingReplacement
              (.finishPostStep (.dealDamageToEachOpponent p n sid (some (g.resolvingOrRuleCause p sid))))
        else g
      (g, .none)
    else if !(g.findObject? cardId).any (·.zone == .exile) then
            let g := declineInterpChoice (clearPending g)
      let g :=
        if n > 0 then
          g.withOuterContStashed fun g =>
            g.chainPendingReplacement
              (.finishPostStep (.dealDamageToEachOpponent q n sid (some (g.resolvingOrRuleCause q sid))))
        else g
      (g, .none)
    else (g, pending)
  | .chooseTriggerOr q =>
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      (declineInterpChoice (clearPending g), .none)
    else (g, pending)
  | .tapHumans q =>
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      (declineInterpChoice (clearPending g), .none)
    else (g, pending)
  | .mayPutArtifactFromHand q _ =>
    if q == p then
      let g := if clearProp.isEmpty then g else g.changes clearProp
      (declineInterpChoice (clearPending g), .none)
    else (g, pending)
  | .mayResolve q =>
    if q == p then
      let hasDeclineBranch : Bool :=
        match g.currentInterpWait? with
        | some st =>
          match st.stack.back? with
          | some (.branchOnChoice _ onNo) => match onNo with | .noop => false | _ => true
          | some (.afterOptionalCost _ _ _ onNo _ _) => match onNo with | .noop => false | _ => true
          | _ => false
        | none => false
      let g := declineInterpChoice (clearPending g)
      let g := if hasDeclineBranch then g.logMsg s!"{(g.player p).name} declines (CR 800.4f)" else g
      (g, .none)
    else
      match g.currentInterpWait? with
      | some st =>
        if interpTargetsAllIllegal g st then
          ((declineInterpChoice (clearPending g)).logMsg "The target is no longer legal", .none)
        else (g, pending)
      | none => (g, pending)
  | .chooseLibraryPlacement q id? =>
    if q == p then (declineInterpChoice (clearPending g), .none)
    else
      let isLibChoice :=
        id?.isSome ||
          match g.currentInterpWait? with
          | some st =>
            match st.stack.back? with
            | some (.chooseBranch _ isLib) => isLib
            | _ => false
          | none => false
      if isLibChoice && id?.any (fun id => !(g.findObject? id).any (·.isOnBattlefield)) then
        ((declineInterpChoice (clearPending g)).logMsg "The target is no longer legal", .none)
      else if !isLibChoice &&
          g.currentInterpWait?.any (interpTargetsAllIllegal g) then
        ((declineInterpChoice (clearPending g)).logMsg "The target is no longer legal", .none)
      else (g, pending)
  | .resolveRandom req =>
    match req with
    | .shuffleLibrary q =>
      if q == p then
        if g.pregameRandom != .none then
          (clearPending g, .none)
        else if g.afterRandom == .none ||
            g.afterRandom.player?.any (fun r => r == p || !g.stillInGame r) then
          (clearPendingAnd g (if g.afterRandom != .none then #[.afterRandom .none] else #[]), .none)
        else
          let after := g.afterRandom
          let g :=
            g.withOuterContStashed fun g =>
              (clearPendingAnd g #[.afterRandom .none]).chainPendingReplacement
                (.finishPostStep (.runAfterRandom after))
          (g, .none)
      else if g.afterRandom.player?.any (fun r => r == p || !g.stillInGame r) then
        (g.change (.afterRandom .none), pending)
      else (g, pending)
    | .orderInto ids dest cause =>
      let destGone :=
        match dest with
        | .library q | .hand q | .graveyard q | .outside q => q == p || !g.stillInGame q
        | _ => false
      let liveIds := ids.filter (fun id => (g.findObject? id).isSome)
      if destGone || liveIds.isEmpty then
        if g.afterRandom == .none ||
            g.afterRandom.player?.any (fun r => r == p || !g.stillInGame r) then
          (clearPendingAnd g (if g.afterRandom != .none then #[.afterRandom .none] else #[]), .none)
        else
          let after := g.afterRandom
          let g :=
            g.withOuterContStashed fun g =>
              (clearPendingAnd g #[.afterRandom .none]).chainPendingReplacement
                (.finishPostStep (.runAfterRandom after))
          (g, .none)
      else if liveIds.size == 1 then
        let g :=
          g.withOuterContStashed fun g =>
            let after := g.afterRandom
            let clearAfter : Array EngineChange :=
              if after != .none then #[.afterRandom .none] else #[]
            let g := (clearPendingAnd g clearAfter).moveIdsInOrder liveIds dest (cause := cause)
            if after != .none && !after.player?.any (fun r => r == p || !g.stillInGame r) then
              g.chainPendingReplacement (.finishPostStep (.runAfterRandom after))
            else g
        (g, g.pending)
      else if liveIds != ids then
        (g, .resolveRandom (.orderInto liveIds dest cause))
      else (g, pending)
    | .chooseObject ids =>
      let liveIds := ids.filter (fun id => (g.findObject? id).isSome)
      if g.afterRandom.player?.any (fun r => r == p || !g.stillInGame r) then
        (clearPendingAnd g #[.afterRandom .none, .stashedCause none], .none)
      else if liveIds.isEmpty then
        match g.afterRandom with
        | .revealRandomCreatureThenBottom ctrl revealed =>
          if ctrl != p && g.stillInGame ctrl then
            let g :=
              g.withOuterContStashed fun g =>
                let cause := g.stashedCause
                let g := clearPendingAnd g #[.afterRandom .none, .stashedCause none]
                g.putRestOnBottomRandom ctrl
                  (revealed.filter (fun id => (g.findObject? id).isSome))
                  (cause := cause)
            (g, g.pending)
          else
            (clearPendingAnd g #[.afterRandom .none, .stashedCause none], .none)
        | _ =>
          (clearPendingAnd g #[.afterRandom .none, .stashedCause none], .none)
      else if liveIds.size == 1 then
        let g :=
          g.withOuterContStashed fun g =>
            g.autoResolveSingleChooseObject liveIds[0]!
        (g, g.pending)
      else if liveIds != ids then
        (g, .resolveRandom (.chooseObject liveIds))
      else (g, pending)
    | .chooseIndex _ =>
      if g.pregameRandom == .none &&
          (g.afterRandom.player?.any (fun r => r == p || !g.stillInGame r) ||
            (g.currentResolvingContext?.bind Prod.snd) == some p) then
        (clearPendingAnd g #[.afterRandom .none], .none)
      else (g, pending)

/-- Re-pause a saved `currentBatch` snapshot once a departing player's leave /
linked-exile batch has closed, or finish `batchId` immediately when
`redirectPendingAfterLeave` ended the batch's awaiting prompt while the leave
batch owned `currentBatch` (CR 603.2c / 701.9b / 800.4a). -/
def restorePausedBatch (g : Game) (batchId : BatchId) (startIdx : Nat) (wasDiscard : Bool)
    (cause : Option EventCause) (objects : Array GameObject)
    (players : Array Player) (effects : Array (EffectId × ContinuousEffectSpec))
    (pending : Pending) (stack : Array StackEntry := #[])
    (closeIfOrphaned : Bool := true) (queuedLinkedExile : Array ObjectId := #[]) : Game :=
  let g := g.change (.pauseBatch batchId cause objects players effects pending stack)
  let g :=
    if queuedLinkedExile.isEmpty then g else g.change (.queueLinkedExile queuedLinkedExile)
  if !closeIfOrphaned then g
  else if (wasDiscard && g.discardBatch.isNone) || (!wasDiscard && !hasCloseBatchFor g batchId) then
    g.finishOpenBatchAndLinkedExile batchId startIdx
  else g

/-- Whether a saved `Pending.chooseReplacement q choices` prompt remains valid in
`g`: `q` is still in the game and every choice's referenced subject, grantor,
and kind-specific object IDs still exist (and any `.asEntersAttachAura` host is
still on the battlefield) (CR 616.1 / 800.4a). -/
def replacementChoiceValid (g : Game) (q : PlayerId) (choices : Array ReplacementId)
    (allowLost : Bool := false) : Bool :=
  (if allowLost then !(g.player q).leftTheGame else g.stillInGame q) &&
    choices.all fun c =>
      c.object.all (fun oid => (g.findObject? oid).isSome) &&
        c.grantor.all (fun gid => (g.findObject? gid).isSome) &&
        match c.kind with
        | .entersUntappedBehold boId _ => (g.findObject? boId).isSome
        | .entersUntappedRevealHand revId => (g.findObject? revId).isSome
        | .entersAsCopyCreatureUntilEot cid => (g.findObject? cid).isSome
        | .asEntersAttachAura hid => (g.findObject? hid).any (·.isOnBattlefield)
        | _ => true

/-- Whether `p` is a still-valid batch-pausing prompt (`.chooseReplacement` or
`.chooseLegend`) whose enclosing batch should stay paused (CR 616.1 / 704.5j). -/
def batchPausePromptValid (g : Game) : Pending → Bool
  | .chooseReplacement q ch => g.replacementChoiceValid q ch
  | .chooseLegend q name ids => (g.validLegendChoiceIds q name ids).size ≥ 2
  | _ => false

/-- Whether a saved pause prompt is gone (`.none`) or an invalidated
`.chooseReplacement` / `.chooseLegend` prompt, returning `false` for ordinary
live prompts so live cost/mana batches are not closed prematurely. -/
def batchPausePromptGoneOrInvalid (g : Game) : Pending → Bool
  | .none => true
  | p@(.chooseReplacement ..) | p@(.chooseLegend ..) => !g.batchPausePromptValid p
  | _ => false

/-- Whether `g.currentBatch` is a paused batch that was awaiting a batch-pausing
prompt (`.chooseReplacement` or `.chooseLegend`), rather than an open resolving
or discard batch whose prompt was a non-pause choice (CR 608.2 / 616.1 / 704.3 /
704.5j / 800.4a). -/
def openBatchAwaitedPausePrompt (g : Game) : Bool :=
  let isPausePrompt : Pending → Bool
    | .chooseReplacement .. | .chooseLegend .. => true
    | _ => false
  match g.currentBatch with
  | none => false
  | some (curBid, _) =>
    if isPausePrompt g.openBatchPending then true
    else Id.run do
      let earliestBatchIdx := findEarliestBatchIdx g curBid
      let startIdx :=
        if g.discardBatch.map Prod.fst == some curBid then
          min ((g.discardBatch.map Prod.snd).getD earliestBatchIdx) earliestBatchIdx
        else
          let closeIdx? :=
            (g.pendingReplacement.bind (findPausedCloseBatchFor? curBid)).orElse
              (fun _ => g.outerPendingReplacements.findSomeRev? (findPausedCloseBatchFor? curBid))
          min (closeIdx?.getD earliestBatchIdx) earliestBatchIdx
      let endIdx :=
        match g.targetProposalCheckpoint? with
        | some ckpt =>
          if ckpt.currentBatch.map Prod.fst == some curBid then
            min ckpt.eventsSize g.events.size
          else g.events.size
        | none => g.events.size
      let mut inCurBid := true
      let mut lastNonNone? : Option Pending := none
      for i in [startIdx : endIdx] do
        match g.events[i]! with
        | .engine _ .clearPausedBatch _ =>
          inCurBid := false
        | .engine _ (.pauseBatch bid ..) _ =>
          inCurBid := bid == curBid
        | .rules _ (.player (.leftGame _)) _ batch =>
          if batch != some curBid then
            inCurBid := false
        | .engine _ (.pending p) _ =>
          if inCurBid && p != .none then
            lastNonNone? := some p
        | _ => pure ()
      return lastNonNone?.any isPausePrompt

/-- Roll back an active proposal aborted by a player's departure using
`reverseToProposalCheckpoint?`, the reversal log, and `runPostCastCleanup`
without granting priority or resuming continuations early (CR 601.2 / 602.2 /
734.1 / 800.4a). -/
def rewindAbortedProposalOnLeave (g : Game)
    (departed : Array PlayerId := #[])
    (pushedOuterCont? : Option PendingReplacement := none)
    (clearCkptPendingReplacement : Bool := false) :
    Game × Option PendingReplacement :=
  match g.proposedSpell with
  | none => (g, pushedOuterCont?)
  | some prop =>
    let g := g.popNestedManaProposalCheckpoint
    let allDeparted : Array PlayerId :=
      match g.proposalCheckpoint with
      | some ckpt => g.playersDepartedSinceCheckpoint ckpt departed
      | none => departed
    let ckptPending : Pending := (g.proposalCheckpoint.map (·.pending)).getD .none
    let ckptOrigCont? : Option PendingReplacement :=
      g.proposalCheckpoint.bind fun ckpt =>
        (ckpt.continuations.back?.getD {}).pendingReplacement
    let ckptOuters : Array PendingReplacement :=
      g.proposalCheckpoint.map (fun ckpt =>
        (ckpt.continuations.back?.getD {}).outerPendingReplacements) |>.getD #[]
    let preRewindOuters : Array PendingReplacement :=
      if pushedOuterCont?.isSome && g.outerPendingReplacements.back? == pushedOuterCont? then
        g.outerPendingReplacements.pop
      else
        g.outerPendingReplacements
    let ckptMovedToOuter : Bool :=
      g.proposalCheckpoint.any fun ckpt =>
        ((ckpt.continuations.back?.getD {}).pendingReplacement).any fun ckptCont => Id.run do
          let slice := g.events.extract (min ckpt.eventsSize g.events.size) g.events.size
          for ev in slice do
            match ev with
            | .engine _ (.continuation (.pushOuterPendingReplacement pushed)) _ =>
              if pushed == ckptCont then return true
            | .engine _ (.beginProposalAction _) _
            | .engine _ (.proposedSpell (some _)) _
            | .engine _ (.continuation .popOuterPendingReplacement) _
            | .rules _ (.player (.lost ..)) _ _
            | .rules _ (.player (.leftGame ..)) _ _ =>
              return false
            | _ => pure ()
          return false
    let ckptUntouchedBeforeLeave : Bool :=
      g.proposalCheckpoint.any fun ckpt =>
        g.ckptPendingReplacementUntouchedBeforeLeave ckpt allDeparted
          (poppedOuter? := pushedOuterCont?)
    let startExtraIdx :=
      if ckptMovedToOuter && ckptOuters.size < preRewindOuters.size then
        ckptOuters.size + 1
      else
        ckptOuters.size
    let extraDepartureOuters : Array PendingReplacement :=
      if startExtraIdx < preRewindOuters.size then
        (preRewindOuters.extract startExtraIdx preRewindOuters.size).map
          (PendingReplacement.appendDepartedMany allDeparted)
      else #[]
    let wasSuppressed := g.suppressInteractiveReplay
    match g.reverseToProposalCheckpoint? with
    | .error _ => (g, pushedOuterCont?)
    | .ok g =>
      let g :=
        match ckptOrigCont?, g.pendingReplacement with
        | some origCont, some curCont =>
          let stripped? := PendingReplacement.dropTargetModDeparted origCont curCont
          if stripped? != some curCont then g.change (.pendingReplacement stripped?) else g
        | _, _ => g
      let name := (g.player prop.caster).name
      let reversed :=
        match prop.kind with
        | .spell => "the casting is reversed (CR 601.2 / 734.1)"
        | .activatedAbility => "the activation is reversed (CR 602.2 / 734.1)"
        | .turnFaceUp => "turning it face up is reversed (CR 116.2b / 702.37e / 734.1)"
      let g := g.logMsg s!"{name} cannot pay {prop.cost}; {reversed}"
      let g :=
        if g.over || wasSuppressed || g.suppressInteractiveReplay then g
        else g.runPostCastCleanupFwd
      let rawCkptRestoreTarget : Option PendingReplacement :=
        if !g.over && ckptPending != .none && (pushedOuterCont?.isSome || !allDeparted.isEmpty) then
          some (.restorePending ckptPending false)
        else none
      let (g, strippedDeferredCkptPending) : Game × Bool :=
        match rawCkptRestoreTarget, g.pendingReplacement with
        | some target, some curCont =>
          if PendingReplacement.containsModDeparted target curCont then
            let stripped? := PendingReplacement.dropTargetModDeparted target curCont
            (if stripped? != some curCont then g.change (.pendingReplacement stripped?) else g, true)
          else
            (g, false)
        | _, _ => (g, false)
      let g :=
        if !g.over && g.afterRandom.player?.any (fun r => allDeparted.contains r || !g.stillInGame r) then
          g.change (.afterRandom .none)
        else g
      let g :=
        if !allDeparted.isEmpty then g.appendDepartedManyToContinuations allDeparted else g
      let seqOpt (a? b? : Option PendingReplacement) : Option PendingReplacement :=
        match a?, b? with
        | some a, some b => some (.seq a b)
        | some a, none => some a
        | none, some b => some b
        | none, none => none
      let (depOnlyOuter?, strippedOrigFromOuter) : Option PendingReplacement × Bool :=
        match pushedOuterCont?, ckptOrigCont? with
        | some outer, some origCont =>
          if !g.over && (ckptMovedToOuter || ckptUntouchedBeforeLeave) &&
              PendingReplacement.containsModDeparted origCont outer then
            (PendingReplacement.dropTargetModDeparted origCont outer, true)
          else
            (some outer, false)
        | outer?, _ => (outer?, false)
      let keepOrigCont? : Option PendingReplacement :=
        if !g.over &&
            (ckptMovedToOuter || (strippedOrigFromOuter && ckptUntouchedBeforeLeave) ||
              (!clearCkptPendingReplacement && ckptUntouchedBeforeLeave)) then
          match (if ckptMovedToOuter && ckptOuters.size < preRewindOuters.size then
                   some preRewindOuters[ckptOuters.size]!
                 else ckptOrigCont?).map (·.appendDepartedMany allDeparted) with
          | some origDep =>
            if depOnlyOuter?.any (PendingReplacement.containsModDeparted origDep) ||
                extraDepartureOuters.any (PendingReplacement.containsModDeparted origDep) then
              none
            else
              some origDep
          | none => none
        else none
      let extraToPush : Array PendingReplacement :=
        if ckptMovedToOuter && !extraDepartureOuters.isEmpty then
          match keepOrigCont? with
          | some keepOrig =>
            extraDepartureOuters.set! 0 (.seq extraDepartureOuters[0]! keepOrig)
          | none => extraDepartureOuters
        else
          extraDepartureOuters
      let g :=
        if extraToPush.isEmpty then g
        else
          let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
          extraToPush.foldl (fun acc o => acc.change (.pushOuterPendingReplacement o)) g
      let tailOrig? : Option PendingReplacement :=
        if ckptMovedToOuter && !extraDepartureOuters.isEmpty then none else keepOrigCont?
      let (g, restoreCkptPending?) : Game × Option PendingReplacement :=
        if !g.over && !g.sbaPaused && ckptPending != .none && g.pending == ckptPending &&
            (pushedOuterCont?.isSome || !allDeparted.isEmpty) then
          (g.change (.pending .none),
            some (.restorePending ckptPending false none allDeparted none))
        else if !g.over && strippedDeferredCkptPending then
          (g, some (.restorePending ckptPending false none allDeparted none))
        else
          (g, none)
      let postOuterTail? : Option PendingReplacement :=
        seqOpt depOnlyOuter? (seqOpt restoreCkptPending? tailOrig?)
      let (g, outCont?) :=
        if !g.sbaPaused then
          let freshKeptCont? := g.pendingReplacement
          let combined := seqOpt freshKeptCont? postOuterTail?
          let g := if g.pendingReplacement.isSome then g.change (.pendingReplacement none) else g
          (g, combined)
        else
          (g, postOuterTail?)
      (g, outCont?)

/-- Chain an additional pending decision `extra?` behind `primary?`, prepending a
`.restorePending` continuation onto `pushedOuterCont?` when both are non-`.none`
so neither decision is dropped (CR 608.2 / 800.4a). -/
def chainSavedPending (primary? extra? : Option Pending)
    (pushedOuterCont? : Option PendingReplacement)
    (departed : Array PlayerId) :
    Option Pending × Option PendingReplacement :=
  match primary?, extra? with
  | some p1, some p2 =>
    if p1 == .none then (some p2, pushedOuterCont?)
    else if p2 == .none then (some p1, pushedOuterCont?)
    else
      let restoreExtra : PendingReplacement :=
        .restorePending p2 false (departed := departed)
      let combined :=
        match pushedOuterCont? with
        | some outer => some (.seq restoreExtra outer)
        | none => some restoreExtra
      (some p1, combined)
  | some p1, none => (some p1, pushedOuterCont?)
  | none, some p2 => (some p2, pushedOuterCont?)
  | none, none => (none, pushedOuterCont?)

/-- Place `restoreOld` after `curBid`'s `.closeBatch` prefix inside `popped?`
when `g.currentBatch` holds an open batch `curBid`, so `flushDismissedPausedBatch`
closes `curBid` before `restoreOld` opens and does not drop `saved?` (CR 616.1 /
800.4a). -/
def chainRestoreAfterOpenBatch (g : Game) (restoreOld : PendingReplacement)
    (popped? : Option PendingReplacement) : PendingReplacement :=
  match g.currentBatch, popped? with
  | some (curBid, _), some popped =>
    match splitAfterCloseBatchFor? curBid popped with
    | some (closePrefix, some after) => .seq closePrefix (.seq restoreOld after)
    | some (closePrefix, none) => .seq closePrefix restoreOld
    | none => .seq restoreOld popped
  | _, some popped => .seq restoreOld popped
  | _, none => restoreOld

/-- If `rewindAbortedProposalOnLeave` opened a non-replacement prompt (such as
`.resolveRandom (.orderInto …)` from `runPostCastCleanup`), capture it into
`saved?` and chain any prior saved prompt `oldP` at the front of
`pushedOuterCont?` so neither prompt is dropped (CR 608.2 / 800.4a). -/
def stashPostRewindPending (g : Game)
    (saved? : Option Pending)
    (pushedOuterCont? : Option PendingReplacement)
    (departed : Array PlayerId) :
    Game × Option Pending × Option PendingReplacement :=
  if !g.sbaPaused && g.pending != .none then
    let sp := g.pending
    let g := g.change (.pending .none)
    let (saved?, pushedOuterCont?) :=
      chainSavedPending (some sp) saved? pushedOuterCont? departed
    (g, saved?, pushedOuterCont?)
  else
    (g, saved?, pushedOuterCont?)

/-- Apply a deferred aborted-proposal rewind once a departure's replacement
pause finishes, preserving any outer continuation on `g.outerPendingReplacements`
and chaining any restored post-cast cleanup prompt with `saved?` (CR 734.1 / 800.4a). -/
def applyDeferredProposalRewind (g : Game)
    (saved? : Option Pending) (popOuter : Bool)
    (departed : Array PlayerId)
    (hadPreBodyCont : Bool) : Game × Option Pending × Bool :=
  let popped? : Option PendingReplacement :=
    if popOuter then g.outerPendingReplacements.back? else none
  let g := if popped?.isSome then g.change .popOuterPendingReplacement else g
  let (g, pushedOuterCont?) :=
    g.rewindAbortedProposalOnLeave departed popped? hadPreBodyCont
  let (g, saved?, pushedOuterCont?) :=
    g.stashPostRewindPending saved? pushedOuterCont? departed
  let g :=
    match pushedOuterCont? with
    | some outer =>
      let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
      g.change (.pushOuterPendingReplacement outer)
    | none => g
  (g, saved?, pushedOuterCont?.isSome)

/-- If `g.currentBatch` holds a restored paused batch `curBid` whose awaiting
pause prompt was already dismissed (`!g.sbaPaused && g.pending == .none` and
`saved?.all g.batchPausePromptGoneOrInvalid`), run the prefix of the continuation
through `.closeBatch curBid _` so `curBid` closes cleanly before any deferred
proposal rewind or post-departure SBA pass runs (CR 616.1 / 704.5j / 734.1 /
800.4a). -/
def flushDismissedPausedBatch (g : Game) (saved? : Option Pending) (popOuter : Bool)
    (hasDeferredRewind : Bool := false)
    (chainAfterOnRepause : Bool := true) :
    Game × Bool :=
  if g.over || g.sbaPaused || g.pending != .none then (g, popOuter)
  else if hasDeferredRewind && g.isPreProposalCheckpointBatch then (g, popOuter)
  else if !g.openBatchAwaitedPausePrompt then (g, popOuter)
  else if !saved?.all g.batchPausePromptGoneOrInvalid then
    (g, popOuter)
  else
    match g.currentBatch with
    | none => (g, popOuter)
    | some (curBid, _) =>
      match g.pendingReplacement.bind (splitAfterCloseBatchFor? curBid) with
      | some (closePrefix, afterClose?) =>
        let g := (g.change (.pendingReplacement none)).resumePendingReplacementFwd closePrefix
        let g :=
          if chainAfterOnRepause || !g.sbaPaused then
            match afterClose? with
            | some after => g.chainPendingReplacement after
            | none => g
          else g
        (g, popOuter)
      | none =>
        if !popOuter then (g, popOuter)
        else
          match g.outerPendingReplacements.back?.bind (splitAfterCloseBatchFor? curBid) with
          | none => (g, popOuter)
          | some (closePrefix, afterClose?) =>
            let g := g.change .popOuterPendingReplacement
            let (g, popOuter) :=
              match afterClose? with
              | some after =>
                let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
                (g.change (.pushOuterPendingReplacement after), true)
              | none =>
                (g, false)
            (g.resumePendingReplacementFwd closePrefix, popOuter)

/-- Restore a non-SBA pending decision saved across `playerLeavesGameCore`,
popping any pushed outer `pendingReplacement` when unpaused (CR 800.4a). -/
def restoreSavedPostLeave (g : Game) (saved? : Option Pending) (popOuter : Bool)
    (departed : Array PlayerId := #[]) (rewindProposal : Option Bool := none) : Game :=
  match saved? with
  | none =>
    if !popOuter && rewindProposal.isNone then g
    else if g.sbaPaused || g.pendingReplacement.isSome then
      g.chainPendingReplacement
        (.restorePending .none popOuter (departed := departed) (rewindProposal := rewindProposal))
    else
      g.resumePendingReplacementFwd
        (.restorePending .none popOuter (departed := departed) (rewindProposal := rewindProposal))
  | some saved =>
    if g.sbaPaused || g.pendingReplacement.isSome then
      g.chainPendingReplacement
        (.restorePending saved popOuter (departed := departed) (rewindProposal := rewindProposal))
    else
      g.resumePendingReplacementFwd
        (.restorePending saved popOuter (departed := departed) (rewindProposal := rewindProposal))

/-- Core implementation of `playerLeavesGame` (CR 800.4 / 800.4a). When
`deferRestore` is `true`, returns `(g, savedPreLeavePending?, popOuter, deferredRewind)`
instead of chaining `.restorePending` immediately so multi-player departure
loops (`leavePlayersWhoLost`, `concede`) can finish remaining departures and
post-departure SBAs before restoring `savedPreLeavePending?` / `popOuter`. -/
def playerLeavesGameCore (g : Game) (p : PlayerId)
    (deferRestore : Bool := false)
    (pendingIn : Option Pending := none)
    (departedIn : Array PlayerId := #[])
    (rewindProposalIn : Option Bool := none)
    (prePopCont? : Option (Option PendingReplacement) := none)
    (deferPlayFromExileLogs : Bool := false) :
    Game × Option Pending × Bool × Option Bool :=
  if (g.player p).leftTheGame then (g, none, false, rewindProposalIn)
  else
    let departed := if departedIn.contains p then departedIn else departedIn.push p
    let cause := some (EventCause.gameRule .playerLeftGame)
    let wasMonarch := (g.player p).isMonarch
    let owned := g.objects.filter (fun o =>
      o.owner == p && o.zone != .ante &&
        (o.zone != .stack || representedByCard o || g.controlledBy o p))
    let linkedExileIds := owned.foldl (fun acc o =>
      if o.zone == .battlefield then acc ++ o.linkedExile else acc) #[]
    let savedPausedBatch? :=
      match g.currentBatch with
      | some (origBid, origCause) =>
        let wasDiscard := g.discardBatch.map Prod.fst == some origBid
        let origStartIdx :=
          if wasDiscard then
            (g.discardBatch.map Prod.snd).getD 0
          else
            ((g.pendingReplacement.bind (findPausedCloseBatchFor? origBid)).orElse
              (fun _ => g.outerPendingReplacements.findSomeRev? (findPausedCloseBatchFor? origBid)))
              |>.getD (findEarliestBatchIdx g origBid)
        some (origBid, origStartIdx, wasDiscard, origCause, g.openBatchObjects,
          g.openBatchPlayers, g.openBatchEffects, g.openBatchPending, g.openBatchStack)
      | none => none
    let savedQueuedLinkedExile :=
      if savedPausedBatch?.isSome then g.queuedLinkedExile else #[]
    let g := if savedPausedBatch?.isSome then g.change .clearPausedBatch else g
    let g := if !savedQueuedLinkedExile.isEmpty then g.change .clearQueuedLinkedExile else g
    let wasAbortedProposal := g.isProposalAbortedByLeave p
    let rewindAbortedProposal :=
      wasAbortedProposal && g.proposalCheckpoint.isSome &&
        g.proposedSpell.any (fun prop => prop.caster != p && g.stillInGame prop.caster)
    let preLeave0 := g
    let (g, (savedPreLeavePending?, pushedOuterCont?, hadPreBodyCont)) := g.withBatchCoreReturn cause fun g =>
      let preBodyPending := pendingIn.getD g.pending
      let abortedCaster? := if wasAbortedProposal then g.proposedSpell.map (·.caster) else none
      let hasPropBoundaryInPending :=
        abortedCaster?.any (fun c => g.pendingReplacement.any (hasProposalBoundaryStep c))
      let nonProposalSavedBatchRepl :=
        !hasPropBoundaryInPending &&
          savedPausedBatch?.any (fun info =>
            (g.pendingReplacement.bind (findPausedCloseBatchFor? info.1)).isSome)
      let abortingReplacementProposal :=
        wasAbortedProposal &&
          (((match preBodyPending with | .chooseReplacement .. => true | _ => false) &&
              !nonProposalSavedBatchRepl) ||
            hasPropBoundaryInPending)
      let stripCont (pr? : Option PendingReplacement) : Option PendingReplacement :=
        match abortedCaster?, pr? with
        | some c, some pr =>
          if abortingReplacementProposal || hasProposalBoundaryStep c pr then
            stripAbortedProposalCont c pr
          else some (clearAbortedSavedInCont c pr)
        | _, pr? => if abortingReplacementProposal then none else pr?
      let preBodyCont? := (stripCont g.pendingReplacement).map (PendingReplacement.appendDepartedMany departed)
      let hadPreBodyCont :=
        rewindProposalIn.getD
          (match prePopCont? with
           | some prePop => (stripCont prePop).isSome
           | none => preBodyCont?.isSome)
      let g :=
        match abortedCaster?, g.outerPendingReplacements.back? with
        | some c, some back =>
          if hasProposalBoundaryStep c back then
            let replaced := (stripAbortedProposalCont c back).getD (.restorePending .none false (departed := departed))
            g.changes #[.popOuterPendingReplacement, .pushOuterPendingReplacement replaced]
          else
            let cleared := clearAbortedSavedInCont c back
            if cleared != back then
              g.changes #[.popOuterPendingReplacement, .pushOuterPendingReplacement cleared]
            else g
        | _, _ => g
      let clearingAtStart := abortingReplacementProposal && !rewindAbortedProposal
      let startClearChanges :=
        if clearingAtStart then clearAbortedProposalChanges g false else #[]
      let clearedAbortedCkpt0 :=
        clearingAtStart &&
          startClearChanges.any (fun c =>
            match c with | .clearProposalCheckpoint => true | _ => false)
      let g :=
        g.changes
          ((if g.pending != .none then #[EngineChange.pending .none] else #[]) ++
           (if g.pendingReplacement.isSome then #[EngineChange.pendingReplacement none] else #[]) ++
           startClearChanges)
      let g := g.appendDepartedManyToContinuations departed
      let preLeave := g
      let g := g.record (GameEvent.playerLeftGame g.turnNumber p (cause := cause))
      let g := g.logMsg s!"{(g.player p).name} leaves the game"
      let g :=
        if !(g.player p).manaPool.isEmpty then
          g.record (GameEvent.manaEmptied g.turnNumber p (g.player p).manaPool.toUnits false (cause := cause))
        else g
      let g :=
        if wasMonarch && !g.over && g.livingPlayers.size > 1 then
          let heir :=
            if g.stillInGame g.activePlayer && g.activePlayer != p then g.activePlayer
            else if !g.isSharedTurnFinalSeat then g.nextLiving g.activePlayer
            else g.nextLiving p
          (g.record (GameEvent.becameMonarch g.turnNumber heir (some p) (cause := cause))).logMsg
            s!"{(g.player heir).name} becomes the monarch (CR 726.4)"
        else g
      let ctrlEids :=
        g.activeEffects.filterMap fun (eid, e) =>
          match e with
          | .layered _ (.control c) _ => if c == p then some eid else none
          | _ => none
      let withoutDepartingCtrl (g0 : Game) : Game :=
        if ctrlEids.isEmpty then g0
        else { g0 with activeEffects := g0.activeEffects.filter (fun (eid, _) => !ctrlEids.contains eid) }
      let expireControlsPlayers (g0 : Game) : Game :=
        g0.activeEffects.foldl (fun acc (eid, e) =>
          match e with
          | .playerRule you (.controlsPlayer them _) _ =>
            if you == p || them == p || (acc.areTeammates them p && !acc.stillInGame them) then
              acc.expireEffectById eid (cause := cause)
            else acc
          | _ => acc) g0
      let ownedIds := owned.map (·.id)
      let stackCmdCeaseIds :=
        let postCtrlG := withoutDepartingCtrl g
        g.objects.filterMap fun o =>
          if !ownedIds.contains o.id && !representedByCard o &&
              ((o.zone == .stack && postCtrlG.controlledBy o p) ||
               (o.zone == .command && (o.owner == p || postCtrlG.controlledBy o p))) then
            some o.id
          else none
      let coDepartingIds : Array ObjectId :=
        g.coDepartingIds (ownedIds ++ stackCmdCeaseIds)
          (endingCtrlEids := ctrlEids) (departingPlayer? := some p)
          (includePhasedOut := true)
      let preExpireLeave (g0 : Game) : Game :=
        let stackCmdCeaseObjs :=
          g0.objects.filter (fun o => stackCmdCeaseIds.contains o.id)
        let allLeavingObjs := owned ++ stackCmdCeaseObjs
        let seedEmbs : Array ObjectId :=
          let fromObjs :=
            allLeavingObjs.filterMap (fun o => if o.zone == .command then some o.id else none)
          g0.activeEffects.foldl (fun acc (_, s) =>
            match s with
            | .gameRule (.commandEmblem embId) d =>
              let matchesAny :=
                allLeavingObjs.any fun o =>
                  (o.zone == .battlefield &&
                    match d with
                    | .whileSourceOnBattlefield src | .untilSourceLeaves src
                    | .whileSourceHasCounter src _ => src == o.id
                    | _ => false) ||
                  g0.effectExpiresWithLeavingObj o.id o.zone (ownedIds ++ stackCmdCeaseIds) s
              if matchesAny && !acc.contains embId then acc.push embId else acc
            | _ => acc) fromObjs
        let allEmbs := g0.expandTransitiveCommandEmblems seedEmbs
        let allCoLeaving :=
          allEmbs.foldl (fun acc id => if acc.contains id then acc else acc.push id)
            (ownedIds ++ stackCmdCeaseIds)
        let g0 :=
          g0.restoreCopiesWhere
            (fun acc eid _ d =>
              allLeavingObjs.any (fun o =>
                (o.zone == .battlefield &&
                  match d with
                  | .whileSourceOnBattlefield src | .untilSourceLeaves src
                  | .whileSourceHasCounter src _ => src == o.id
                  | _ => false) ||
                match acc.activeEffect? eid with
                | some ce => acc.effectExpiresWithLeavingObj o.id o.zone allCoLeaving ce
                | none => false) ||
              (!allEmbs.isEmpty &&
                match acc.activeEffect? eid with
                | some ce => allEmbs.any (acc.effectExpiresWithLeavingObj · .command allEmbs ce)
                | none => false))
            (cause := cause) (reconcileControl := false)
            (skipLogIds := coDepartingIds) (preState? := some preLeave)
        let g1 :=
          owned.foldl (fun acc o =>
            match acc.findObject? o.id with
            | none => acc
            | some o =>
              acc.objectLeavesTheGame o p (reconcileControl := false)
                (returnLinkedExile := false) (preState? := some preLeave)
                (skipUnattachIds := coDepartingIds)
                (deferPlayFromExileLogs := true)) g0
        let g2 := expireControlsPlayers g1
        let g3 :=
          g2.objects.foldl (fun acc o =>
            if o.zone == .stack && (withoutDepartingCtrl acc).controlledBy o p && !representedByCard o then
              acc.ceaseToExist o.id (cause := cause) (reconcileControl := false)
                (suppressReturnLog := true) (preState? := some preLeave)
                (skipLogIds := coDepartingIds) (coLeavingIds := allCoLeaving)
                (deferPlayFromExileLogs := true)
            else acc) g2
        g3.objects.foldl (fun acc o =>
          if o.zone == .command &&
              (o.owner == p || (withoutDepartingCtrl acc).controlledBy o p) &&
              !representedByCard o then
            acc.ceaseToExist o.id (cause := cause) (reconcileControl := false)
              (suppressReturnLog := true) (preState? := some preLeave)
              (skipLogIds := coDepartingIds) (coLeavingIds := allCoLeaving)
              (deferPlayFromExileLogs := true)
          else acc) g3
      let g :=
        g.endControlEffectsSimultaneously ctrlEids (cause := cause)
          (preExpire := preExpireLeave) (preState? := some preLeave)
          (extraSkipIds := coDepartingIds) (deferPlayFromExileLogs := true)
          (fromEventIdx? := some preLeave.events.size)
      let bodyExilePending? := if g.pending != .none then some g.pending else none
      let bodyExileCont? := g.pendingReplacement
      let g :=
        g.changes
          ((if bodyExilePending?.isSome then #[EngineChange.pending .none] else #[]) ++
           (if bodyExileCont?.isSome then #[EngineChange.pendingReplacement none] else #[]))
      let g :=
        g.objects.foldl (fun acc o =>
          if o.zone == .stack && acc.controlledBy o p && !representedByCard o then
            acc.ceaseToExist o.id (cause := cause) (reconcileControl := false)
              (preState? := some preLeave) (skipLogIds := coDepartingIds)
              (deferPlayFromExileLogs := true)
          else acc) g
      let g :=
        g.objects.foldl (fun acc o =>
          if o.zone == .command && (o.owner == p || acc.controlledBy o p) && !representedByCard o then
            acc.ceaseToExist o.id (cause := cause) (reconcileControl := false)
              (preState? := some preLeave) (skipLogIds := coDepartingIds)
              (deferPlayFromExileLogs := true)
          else acc) g
      let still := g.objects.filter (fun o =>
        let fallback := (o.defaultController.orElse (fun _ => o.controller)).getD o.owner
        !bodyExileCont?.any (inActiveEndControlExile o.id) &&
          !preBodyCont?.any (inActiveEndControlExile o.id) &&
          !g.pendingReplacement.any (inActiveEndControlExile o.id) &&
          !g.outerPendingReplacements.any (inActiveEndControlExile o.id) &&
          (g.controlledBy o p ||
            ((o.isOnBattlefield || (o.isBattlefieldObject && fallback == p)) &&
              (g.appliedControlEffectIds o).isEmpty &&
              (g.player fallback).leftTheGame)))
      let exileQueue := still.filterMap fun o =>
        (g.findObject? o.id).map fun cur =>
          let fallback := (cur.defaultController.orElse (fun _ => cur.controller)).getD cur.owner
          let prevCtrl := prePhaseOutLkiCtrl? preLeave ((preLeave.findObject? cur.id).getD cur) fallback
          (cur.id, s!"{g.name cur} is exiled (CR 800.4a)", prevCtrl)
      let g :=
        if g.mulliganToDeclare.contains p then
          g.change (.mulliganToDeclare (g.mulliganToDeclare.filter (· != p)))
        else g
      let g :=
        if g.willMulligan.contains p then
          g.change (.willMulligan (g.willMulligan.filter (· != p)))
        else g
      let g :=
        if g.mulliganToBottom.contains p then
          g.change (.mulliganToBottom (g.mulliganToBottom.filter (· != p)))
        else g
      let g :=
        if g.priority == p then g.change (.priority (g.nextLiving p)) else g
      let g :=
        if g.pendingPriority == some p then g.change (.pendingPriority (some (g.nextLiving p))) else g
      let runPostCastAndPropCleanup (g : Game) (curPending : Pending := g.pending)
          (alreadyClearedCkpt : Bool := false) : Game × Pending :=
        let clearPropInCleanup : Array EngineChange :=
          if !rewindAbortedProposal then
            clearAbortedProposalChanges g alreadyClearedCkpt
          else #[]
        let orderBottomInCleanup (g : Game) (ids : Array ObjectId) (dest : Zone)
            (log : String) (cause : Option EventCause := none) : Game × Pending :=
          let (g, cause) : Game × Option EventCause :=
            match cause with
            | some c => (g, some c)
            | none =>
              if ids.isEmpty then (g, none)
              else
                match g.currentResolvingContext? with
                | some (src, ctrl) =>
                  let (g, c) := g.allocDelayedCause ctrl src
                  (g, some c)
                | none => (g, none)
          if let .chooseReplacement .. := g.pending then
            let g := g.withOuterContStashed fun g => g.requestOrderInto ids dest log (cause := cause)
            (g, curPending)
          else if curPending != .none then
            let g := g.withOuterContStashed fun g => g.moveIdsInOrder ids dest (cause := cause) (log := log)
            (g, curPending)
          else if ids.size > 1 then
            (g.logMsg log, .resolveRandom (.orderInto ids dest cause))
          else
            let g := g.withOuterContStashed fun g => g.requestOrderInto ids dest log (cause := cause)
            (g, g.pending)
        let prePostCastEvCount := g.events.size
        let (g, curPending) :=
          match g.postCastCleanup with
          | some (.grimaBottom victim cardId others) =>
            if p == victim then
              (g.change (.postCastCleanup none), curPending)
            else if wasAbortedProposal && !rewindAbortedProposal then
              let g := g.changes (clearPropInCleanup ++ #[EngineChange.postCastCleanup none])
              if g.stillInGame victim then
                let landed := g.followMoved cardId
                let uncast :=
                  if (g.findObject? cardId).any (fun (o : GameObject) => o.zone == Zone.exile) then #[cardId]
                  else if (g.findObject? landed).any (fun (o : GameObject) => o.zone == Zone.exile) then #[landed]
                  else #[]
                let live := (others ++ uncast).filter (fun id =>
                  (g.findObject? id).any (fun (o : GameObject) => o.zone == Zone.exile))
                if live.isEmpty then (g, curPending)
                else
                  let c := g.lastMoveCauseOf? cardId
                  orderBottomInCleanup g live (.library victim)
                    s!"{(g.player victim).name} puts the exiled cards on the bottom of their library in a random order"
                    (cause := c)
              else (g, curPending)
            else (g, curPending)
          | some (.cascadeBottom caster cardId others) =>
            if p == caster then
              (g.change (.postCastCleanup none), curPending)
            else if wasAbortedProposal && !rewindAbortedProposal then
              let g := g.changes (clearPropInCleanup ++ #[EngineChange.postCastCleanup none])
              if g.stillInGame caster then
                let landed := g.followMoved cardId
                let uncast :=
                  if (g.findObject? cardId).any (fun (o : GameObject) => o.zone == Zone.exile) then #[cardId]
                  else if (g.findObject? landed).any (fun (o : GameObject) => o.zone == Zone.exile) then #[landed]
                  else #[]
                let live := (others ++ uncast).filter (fun id =>
                  (g.findObject? id).any (fun (o : GameObject) => o.zone == Zone.exile))
                if live.isEmpty then (g, curPending)
                else
                  let c := g.lastMoveCauseOf? cardId
                  orderBottomInCleanup g live (.library caster)
                    s!"{(g.player caster).name} puts the exiled cards on the bottom of their library in a random order"
                    (cause := c)
              else (g, curPending)
            else (g, curPending)
          | some (.copyCeaseToExist copyId) =>
            let landed := g.followMoved copyId
            if (wasAbortedProposal && !rewindAbortedProposal) ||
                ((g.findObject? copyId).isNone && (g.findObject? landed).isNone) then
              let g := g.changes (#[EngineChange.postCastCleanup none] ++
                (if wasAbortedProposal then clearPropInCleanup else #[]))
              let copyCause := some (EventCause.stateBased .copyOutsideStackOrBf)
              let g :=
                match g.findObject? copyId with
                | some o =>
                  if o.isCopy then (g.ceaseToExist o.id (cause := copyCause)).logMsg s!"The copy of {g.name o} ceases to exist"
                  else g
                | none =>
                  match g.findObject? landed with
                  | some o =>
                    if o.isCopy then (g.ceaseToExist o.id (cause := copyCause)).logMsg s!"The copy of {g.name o} ceases to exist"
                    else g
                  | none => g
              (g, curPending)
            else (g, curPending)
          | some (.lookedBottom caster _cardId allLooked) =>
            if p == caster then
              (g.change (.postCastCleanup none), curPending)
            else if wasAbortedProposal && !rewindAbortedProposal then
              let g := g.changes (clearPropInCleanup ++ #[EngineChange.postCastCleanup none])
              if g.stillInGame caster then
                let unchosen := allLooked.filter (fun id =>
                  (g.findObject? id).any (fun (o : GameObject) => o.zone == Zone.library caster))
                if unchosen.isEmpty then (g, curPending)
                else
                  orderBottomInCleanup g unchosen (.library caster)
                    s!"{(g.player caster).name} puts the rest on the bottom of their library in a random order"
              else (g, curPending)
            else (g, curPending)
          | none => (g, curPending)
        let postCastSlice := g.events.extract prePostCastEvCount g.events.size
        let postCastTouchedPending :=
          postCastSlice.any fun ev =>
            match ev with
            | .engine _ (.pending _) _ => true
            | _ => false
        let postCastClearedCkpt :=
          alreadyClearedCkpt ||
            postCastSlice.any fun ev =>
              match ev.change with
              | .engine .clearProposalCheckpoint => true
              | _ => false
        let curPending := if curPending == .none && postCastTouchedPending then g.pending else curPending
        let g :=
          if (!rewindAbortedProposal && wasAbortedProposal &&
                (g.proposedSpell.isSome || (!postCastClearedCkpt && g.proposalCheckpoint.isSome))) ||
              g.proposedSpell.any (fun (prop : ProposedSpell) => prop.caster == p) then
            let cs := clearAbortedProposalChanges g postCastClearedCkpt
            if cs.isEmpty then g else g.changes cs
          else g
        let (g, curPending) :=
          match g.pendingMayCastFromExile with
          | some (q, ids, left) =>
            let alive := ids.filter (fun id =>
              (g.findObject? id).any (fun (o : GameObject) => o.zone == Zone.exile && !o.printed.isToken && !g.isLand o))
            if q == p || !g.stillInGame q then
              (g.change (.pendingMayCastFromExile none), curPending)
            else if !(wasAbortedProposal && rewindAbortedProposal) then
              if alive.isEmpty || left == 0 then
                (g.change (.pendingMayCastFromExile none), curPending)
              else if wasAbortedProposal && curPending == Pending.none then
                let nextP := Pending.resolutionChoice q (.mayCastUpToFromExile alive left)
                let g :=
                  (g.change (.pendingMayCastFromExile none)).logMsg
                    s!"{(g.player q).name} may cast up to {left} more spells from among the exiled cards without paying their mana costs"
                (g, nextP)
              else if alive != ids then
                (g.change (.pendingMayCastFromExile (some (q, alive, left))), curPending)
              else (g, curPending)
            else (g, curPending)
          | none => (g, curPending)
        match g.pendingFreeCopies with
        | some (q, ids, budget, castsLeft) =>
          let alive := ids.filter (fun id =>
            (g.findObject? id).any (fun (o : GameObject) => o.zone == Zone.exile))
          if q == p || !g.stillInGame q then
            let g :=
              if alive.isEmpty then g
              else
                g.withBatch (some (.stateBased .copyOutsideStackOrBf)) fun g =>
                  alive.foldl (fun g id =>
                    g.ceaseToExist id (cause := some (.stateBased .copyOutsideStackOrBf))) g
            (g.change (.pendingFreeCopies none), curPending)
          else if wasAbortedProposal && !rewindAbortedProposal then
            let castable := alive.filter (fun id =>
              (g.findObject? id).any (fun o => g.objectManaValue o ≤ budget))
            if castable.isEmpty || castsLeft == 0 then
              let g :=
                if alive.isEmpty then g
                else
                  g.withBatch (some (.stateBased .copyOutsideStackOrBf)) fun g =>
                    alive.foldl (fun g id =>
                      g.ceaseToExist id (cause := some (.stateBased .copyOutsideStackOrBf))) g
              (g.change (.pendingFreeCopies none), curPending)
            else if curPending == Pending.none then
              let nextP := Pending.resolutionChoice q (.castCopiesFree alive budget castsLeft)
              let g := g.change (.pendingFreeCopies none)
              (g, nextP)
            else if alive != ids then
              (g.change (.pendingFreeCopies (some (q, alive, budget, castsLeft))), curPending)
            else (g, curPending)
          else if !wasAbortedProposal then
            if alive.isEmpty then
              (g.change (.pendingFreeCopies none), curPending)
            else if alive != ids then
              (g.change (.pendingFreeCopies (some (q, alive, budget, castsLeft))), curPending)
            else (g, curPending)
          else (g, curPending)
        | none => (g, curPending)
      let origBid? : Option BatchId := savedPausedBatch?.map (·.1)
      let deferPostCleanupAfterOrigBatch (preDismissed : Bool) (postPrompt : Pending)
          (saved? : Option Pending) (combined? : Option PendingReplacement) :
          Option Pending × Option PendingReplacement :=
        if preDismissed && postPrompt != .none &&
            (match postPrompt with | .chooseReplacement .. => false | _ => true) then
          match origBid?, combined? with
          | some origBid, some comb =>
            match splitAfterCloseBatchFor? origBid comb with
            | some (closePrefix, afterClose?) =>
              let restorePost : PendingReplacement :=
                .restorePending postPrompt false (departed := departed)
              let nextOuter : PendingReplacement :=
                match afterClose? with
                | some after => .seq closePrefix (.seq restorePost after)
                | none => .seq closePrefix restorePost
              (none, some nextOuter)
            | none => (saved?, combined?)
          | _, _ => (saved?, combined?)
        else
          (saved?, combined?)
      let ensureDeferredExileReopen (gCur : Game) (hasActivePrompt : Bool)
          (outer? : Option PendingReplacement) : Option PendingReplacement :=
        let canReopen :=
          (if wasAbortedProposal then !rewindAbortedProposal else gCur.proposedSpell.isNone) &&
            (gCur.pendingMayCastFromExile.isSome || gCur.pendingFreeCopies.isSome)
        if canReopen && (hasActivePrompt || preBodyPending != .none || outer?.isSome) then
          match outer? with
          | some outer =>
            if gCur.continuationSettlesControlFlowFwd outer then some outer
            else some (.seq outer .finishResolutionChoice)
          | none => some .finishResolutionChoice
        else
          outer?
      match preBodyPending with
      | .chooseReplacement q choices =>
        if q != p && !abortingReplacementProposal then
          let choicesStillValidPre := g.replacementChoiceValid q choices (allowLost := true)
          let (g, postCleanupPending) :=
            runPostCastAndPropCleanup g (if choicesStillValidPre then preBodyPending else .none)
              (alreadyClearedCkpt := clearedAbortedCkpt0)
          let g :=
            if g.pending != .none then g.change (.pending .none) else g
          let combinedOuter0? : Option PendingReplacement :=
            ensureDeferredExileReopen g
              (choicesStillValidPre || postCleanupPending != .none || bodyExilePending?.isSome)
              (match g.pendingReplacement, preBodyCont? with
               | some rCont, some preCont => some (.seq rCont preCont)
               | some rCont, none => some rCont
               | none, some preCont => some preCont
               | none, none => none)
          let g := if g.pendingReplacement.isSome then g.change (.pendingReplacement none) else g
          let postSaved0? : Option Pending :=
            if postCleanupPending != .none && postCleanupPending != preBodyPending then
              some postCleanupPending
            else none
          let (deferredPost?, combinedOuter?) :=
            deferPostCleanupAfterOrigBatch
              (!choicesStillValidPre && postCleanupPending != preBodyPending)
              postCleanupPending postSaved0? combinedOuter0?
          let g :=
            match combinedOuter? with
            | some outer => g.change (.pushOuterPendingReplacement outer)
            | none => g
          let g :=
            match bodyExilePending? with
            | some bp =>
              let g := g.change (.pending bp)
              match bodyExileCont? with
              | some bc => g.change (.pendingReplacement (some bc))
              | none => g
            | none => g
          let g := g.runEndControlExileLoop exileQueue (cause := cause) (extraSkipIds := coDepartingIds)
            (fromEventIdx? := some preLeave.events.size) (deferPlayFromExileLogs := true)
          let choicesStillValid := g.replacementChoiceValid q choices (allowLost := true)
          let savedPreLeavePending? : Option Pending :=
            if choicesStillValid then some preBodyPending else deferredPost?
          (g, (savedPreLeavePending?, combinedOuter?, hadPreBodyCont))
        else
          let (g, postCleanupPending) :=
            runPostCastAndPropCleanup g .none (alreadyClearedCkpt := clearedAbortedCkpt0)
          let openedNewReplacement :=
            match postCleanupPending with
            | .chooseReplacement .. => true
            | _ => false
          if openedNewReplacement then
            let preBodyContReopen? := ensureDeferredExileReopen g true preBodyCont?
            let g :=
              match preBodyContReopen? with
              | some outer => g.change (.pushOuterPendingReplacement outer)
              | none => g
            let g :=
              match bodyExilePending? with
              | some bp =>
                let redirP := postCleanupPending
                let redirC? := g.pendingReplacement
                let g := g.changes #[.pending bp, .pendingReplacement bodyExileCont?]
                let g := g.runEndControlExileLoop exileQueue (cause := cause) (extraSkipIds := coDepartingIds)
                  (fromEventIdx? := some preLeave.events.size) (deferPlayFromExileLogs := true)
                let g := g.chainPendingReplacement (.restorePending redirP false (departed := departed))
                match redirC? with
                | some rc => g.chainPendingReplacement rc
                | none => g
              | none =>
                g.runEndControlExileLoop exileQueue (cause := cause) (extraSkipIds := coDepartingIds)
                  (fromEventIdx? := some preLeave.events.size) (deferPlayFromExileLogs := true)
            (g, (none, preBodyContReopen?, hadPreBodyCont))
          else
            let savedPreLeavePending0? : Option Pending :=
              if postCleanupPending != .none then some postCleanupPending else none
            let g :=
              if g.pending != .none then g.change (.pending .none) else g
            let combinedOuter0? : Option PendingReplacement :=
              ensureDeferredExileReopen g (postCleanupPending != .none || bodyExilePending?.isSome)
                (match g.pendingReplacement, preBodyCont? with
                 | some rCont, some preCont => some (.seq rCont preCont)
                 | some rCont, none => some rCont
                 | none, some preCont => some preCont
                 | none, none => none)
            let g := if g.pendingReplacement.isSome then g.change (.pendingReplacement none) else g
            let (savedPreLeavePending?, combinedOuter?) :=
              deferPostCleanupAfterOrigBatch true postCleanupPending
                savedPreLeavePending0? combinedOuter0?
            let g :=
              match combinedOuter? with
              | some outer => g.change (.pushOuterPendingReplacement outer)
              | none => g
            let g :=
              match bodyExilePending? with
              | some bp =>
                let g := g.change (.pending bp)
                match bodyExileCont? with
                | some bc => g.change (.pendingReplacement (some bc))
                | none => g
              | none => g
            let g := g.runEndControlExileLoop exileQueue (cause := cause) (extraSkipIds := coDepartingIds)
              (fromEventIdx? := some preLeave.events.size) (deferPlayFromExileLogs := true)
            (g, (savedPreLeavePending?, combinedOuter?, hadPreBodyCont))
      | _ =>
        let preRedirEvSize := g.events.size
        let (g, redirPending) : Game × Pending :=
          match preBodyPending, savedPausedBatch? with
          | .chooseLegend q name ids,
              some (origBid, origStartIdx, _, origCause, origObjs, origPls, origEffs, origPend, origStk) =>
            if q == p then
              g.redirectPendingAfterLeave p (abortedProposal := wasAbortedProposal)
                (pending := preBodyPending) (alreadyClearedProposalCkpt := clearedAbortedCkpt0)
            else
              let gView : Game :=
                { g with
                  currentBatch := some (origBid, origCause)
                  openBatchObjects := origObjs
                  openBatchPlayers := origPls
                  openBatchEffects := origEffs
                  openBatchPending := origPend
                  openBatchStack := origStk }
              let liveIds :=
                gView.validLegendChoiceIds q name ids (startIdxOverride? := some origStartIdx)
              if liveIds.size < 2 then
                let gCleared := if g.pending != .none then g.change (.pending .none) else g
                (gCleared, .none)
              else if liveIds != ids then
                (g, .chooseLegend q name liveIds)
              else
                (g, preBodyPending)
          | _, _ =>
            g.redirectPendingAfterLeave p (abortedProposal := wasAbortedProposal)
              (pending := preBodyPending) (alreadyClearedProposalCkpt := clearedAbortedCkpt0)
        let redirClearedCkpt :=
          clearedAbortedCkpt0 ||
            (g.events.extract preRedirEvSize g.events.size).any fun ev =>
              match ev.change with
              | .engine .clearProposalCheckpoint => true
              | _ => false
        let (g, postRedirPending) :=
          runPostCastAndPropCleanup g redirPending (alreadyClearedCkpt := redirClearedCkpt)
        let openedNewReplacement :=
          match postRedirPending with
          | .chooseReplacement .. => true
          | _ => false
        if openedNewReplacement then
          let preBodyContReopen? := ensureDeferredExileReopen g true preBodyCont?
          let g :=
            match preBodyContReopen? with
            | some outer => g.change (.pushOuterPendingReplacement outer)
            | none => g
          let g :=
            match bodyExilePending? with
            | some bp =>
              let redirP := postRedirPending
              let redirC? := g.pendingReplacement
              let g := g.changes #[.pending bp, .pendingReplacement bodyExileCont?]
              let g := g.runEndControlExileLoop exileQueue (cause := cause) (extraSkipIds := coDepartingIds)
                (fromEventIdx? := some preLeave.events.size) (deferPlayFromExileLogs := true)
              let g := g.chainPendingReplacement (.restorePending redirP false (departed := departed))
              match redirC? with
              | some rc => g.chainPendingReplacement rc
              | none => g
            | none =>
              g.runEndControlExileLoop exileQueue (cause := cause) (extraSkipIds := coDepartingIds)
                (fromEventIdx? := some preLeave.events.size) (deferPlayFromExileLogs := true)
          (g, (none, preBodyContReopen?, hadPreBodyCont))
        else
          let savedPreLeavePending0? : Option Pending :=
            if postRedirPending != .none then some postRedirPending else none
          let g :=
            if g.pending != .none then g.change (.pending .none) else g
          let combinedOuter0? : Option PendingReplacement :=
            ensureDeferredExileReopen g (postRedirPending != .none || bodyExilePending?.isSome)
              (match g.pendingReplacement, preBodyCont? with
               | some rCont, some preCont => some (.seq rCont preCont)
               | some rCont, none => some rCont
               | none, some preCont => some preCont
               | none, none => none)
          let g := if g.pendingReplacement.isSome then g.change (.pendingReplacement none) else g
          let (savedPreLeavePending?, combinedOuter?) :=
            deferPostCleanupAfterOrigBatch
              (preBodyPending == .none || redirPending == .none)
              postRedirPending savedPreLeavePending0? combinedOuter0?
          let g :=
            match combinedOuter? with
            | some outer => g.change (.pushOuterPendingReplacement outer)
            | none => g
          let g :=
            match bodyExilePending? with
            | some bp =>
              let g := g.change (.pending bp)
              match bodyExileCont? with
              | some bc => g.change (.pendingReplacement (some bc))
              | none => g
            | none => g
          let g := g.runEndControlExileLoop exileQueue (cause := cause) (extraSkipIds := coDepartingIds)
            (fromEventIdx? := some preLeave.events.size) (deferPlayFromExileLogs := true)
          (g, (savedPreLeavePending?, combinedOuter?, hadPreBodyCont))
    let allLinked := linkedExileIds ++ g.queuedLinkedExile
    let g := if g.queuedLinkedExile.isEmpty then g else g.change .clearQueuedLinkedExile
    let g :=
      if allLinked.isEmpty then g
      else if g.sbaPaused || g.currentBatch.isSome then
        g.chainPendingReplacement (.finishLinkedExileMove allLinked)
      else
        g.returnLinkedExileMoves allLinked
    let shouldRewindProposal :=
      rewindAbortedProposal &&
        g.proposalCheckpoint.isSome &&
        g.proposedSpell.any (fun prop => g.stillInGame prop.caster)
    let depPaused0 := g.sbaPaused || g.currentBatch.isSome
    let keptPausedBatch? :=
      match savedPausedBatch? with
      | some (origBid, origStartIdx, wasDiscard, origCause, origObjs, origPls, origEffs, origPend, origStk) =>
        let hasQueuedClose :=
          (g.pendingReplacement.bind (findPausedCloseBatchFor? origBid)).isSome ||
            (pushedOuterCont?.bind (findPausedCloseBatchFor? origBid)).isSome ||
            (g.outerPendingReplacements.findSomeRev? (findPausedCloseBatchFor? origBid)).isSome
        if !shouldRewindProposal || hasQueuedClose then
          some (origBid, origStartIdx, wasDiscard, origCause, origObjs, origPls, origEffs, origPend, origStk)
        else none
      | none => none
    let g :=
      match keptPausedBatch? with
      | some (origBid, origStartIdx, wasDiscard, origCause, origObjs, origPls, origEffs, origPend, origStk) =>
        if depPaused0 then
          g.chainPendingReplacement
            (.restorePausedBatch origBid origStartIdx wasDiscard origCause origObjs origPls origEffs origPend origStk true savedQueuedLinkedExile)
        else
          g.restorePausedBatch origBid origStartIdx wasDiscard origCause origObjs origPls origEffs origPend origStk true savedQueuedLinkedExile
      | none => g
    let isPreCkptBatch :=
      keptPausedBatch?.any fun info =>
        g.targetProposalCheckpoint?.any fun ckpt =>
          ckpt.currentBatch.map Prod.fst == some info.1
    let depPaused := depPaused0 || g.sbaPaused || (g.currentBatch.isSome && !isPreCkptBatch)
    let (g, pushedOuterCont?) :=
      if pushedOuterCont?.isNone && depPaused && !g.over && !g.suppressInteractiveReplay &&
          (if wasAbortedProposal then !rewindAbortedProposal else g.proposedSpell.isNone) &&
          (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome) then
        let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
        (g.change (.pushOuterPendingReplacement .finishResolutionChoice), some .finishResolutionChoice)
      else (g, pushedOuterCont?)
    let (g, savedPreLeavePending?, pushedOuterCont?, deferredRewind) :=
      if shouldRewindProposal then
        if !depPaused then
          let g :=
            if pushedOuterCont?.isSome && g.outerPendingReplacements.back? == pushedOuterCont? then
              g.change .popOuterPendingReplacement
            else g
          let (g, pushedOuterCont?) :=
            g.rewindAbortedProposalOnLeave departed pushedOuterCont? hadPreBodyCont
          let (g, savedPreLeavePending?, pushedOuterCont?) :=
            g.stashPostRewindPending savedPreLeavePending? pushedOuterCont? departed
          let g :=
            match pushedOuterCont? with
            | some outer =>
              let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
              g.change (.pushOuterPendingReplacement outer)
            | none => g
          (g, savedPreLeavePending?, pushedOuterCont?, none)
        else
          (g, savedPreLeavePending?, pushedOuterCont?, some hadPreBodyCont)
      else
        (g, savedPreLeavePending?, pushedOuterCont?, none)
    let popOuter := pushedOuterCont?.isSome
    if deferRestore then
      let g :=
        if deferPlayFromExileLogs || g.over then g
        else emitExpiredPlayFromExileLogs preLeave0 g preLeave0.events.size
      (g, savedPreLeavePending?, popOuter, deferredRewind)
    else
      let g :=
        if deferPlayFromExileLogs || g.over then g
        else emitExpiredPlayFromExileLogs preLeave0 g preLeave0.events.size
      let g :=
        g.restoreSavedPostLeave savedPreLeavePending? popOuter
          (departed := departed) (rewindProposal := deferredRewind)
      (g, none, false, none)

/-- `p` loses and leaves the game (CR 800.4 / 800.4a). Owned objects leave
immediately (until-leaves one-shots return); control-changing effects that
gave them control end; their non-card stack objects cease; remaining objects
they control are exiled. This is not a state-based action. -/
def playerLeavesGame (g : Game) (p : PlayerId) : Game :=
  (g.playerLeavesGameCore p false).1

/-- Core of `leavePlayersWhoLost`: returns `(g, saved?, popOuter, departed, rewindProposal)`
without immediately restoring `saved?` / `popOuter`, so `checkSBACounted` can
thread them across the post-departure SBA pass and only restore after all SBAs
finish (CR 104.5 / 800.4a). -/
def leavePlayersWhoLostCore (g : Game)
    (savedIn : Option Pending := none) (popOuterIn : Bool := false)
    (departedIn : Array PlayerId := #[])
    (rewindProposalIn : Option Bool := none)
    (flushDismissed : Bool := true)
    (deferPlayFromExileLogs : Bool := false) :
    Game × Option Pending × Bool × Array PlayerId × Option Bool :=
  if g.over then (g, none, false, departedIn, none)
  else if g.sbaPaused then
    (g, savedIn, popOuterIn, departedIn, rewindProposalIn)
  else Id.run do
    let preLeaves := g
    let fromIdx := preLeaves.events.size
    let emitPfe (gCur : Game) : Game :=
      if deferPlayFromExileLogs || gCur.over then gCur
      else emitExpiredPlayFromExileLogs preLeaves gCur fromIdx
    let mut g := g
    let mut saved? := savedIn
    let mut popOuter := popOuterIn
    let mut departed := departedIn
    let mut rewindProposal := rewindProposalIn
    if flushDismissed then
      let (gf0, pof0) :=
        g.flushDismissedPausedBatch saved? popOuter (hasDeferredRewind := rewindProposal.isSome)
      g := gf0
      popOuter := pof0
    if g.over then
      return (g, none, false, departed, none)
    if g.sbaPaused then
      return (emitPfe g, saved?, popOuter, departed, rewindProposal)
    if let some hadPreBodyCont := rewindProposal then
      if !g.sbaPaused && (g.currentBatch.isNone || g.isPreProposalCheckpointBatch) then
        let (g', s', po') := g.applyDeferredProposalRewind saved? popOuter departed hadPreBodyCont
        g := g'
        saved? := s'
        popOuter := po'
        rewindProposal := none
        if g.sbaPaused then
          return (emitPfe g, saved?, popOuter, departed, none)
    for pl in g.players do
      if g.over then
        return (g, none, false, departed, none)
      if pl.lost && !(g.player pl.id).leftTheGame then
        if flushDismissed then
          let (gf, pof) :=
            g.flushDismissedPausedBatch saved? popOuter (hasDeferredRewind := rewindProposal.isSome)
          g := gf
          popOuter := pof
        if g.over then
          return (g, none, false, departed, none)
        if g.sbaPaused then
          return (emitPfe g, saved?, popOuter, departed, rewindProposal)
        if let some hadPreBodyCont := rewindProposal then
          if !g.sbaPaused && (g.currentBatch.isNone || g.isPreProposalCheckpointBatch) then
            let (g', s', po') := g.applyDeferredProposalRewind saved? popOuter departed hadPreBodyCont
            g := g'
            saved? := s'
            popOuter := po'
            rewindProposal := none
            if g.sbaPaused then
              return (emitPfe g, saved?, popOuter, departed, none)
        let prePopCont? : Option (Option PendingReplacement) :=
          if popOuter then some g.pendingReplacement else none
        if popOuter then
          if let some popped := g.outerPendingReplacements.back? then
            g := (g.change .popOuterPendingReplacement).chainPendingReplacement popped
          popOuter := false
        let pendingIn := if g.pending == .none then saved? else none
        if pendingIn.isSome then
          saved? := none
        else if g.isProposalAbortedByLeave pl.id then
          if let some prop := g.proposedSpell then
            if saved?.any (isProposalPromptFor prop.caster) then
              saved? := none
        let (g', newlySaved?, po, rw) :=
          g.playerLeavesGameCore pl.id (deferRestore := true) (pendingIn := pendingIn)
            (departedIn := departed) (rewindProposalIn := rewindProposal)
            (prePopCont? := prePopCont?) (deferPlayFromExileLogs := true)
        g := g'
        departed := if departed.contains pl.id then departed else departed.push pl.id
        popOuter := popOuter || po
        match saved?, newlySaved? with
        | none, s => saved? := s
        | some .none, s => saved? := s.orElse (fun _ => some .none)
        | some oldP, some newP =>
          if newP != .none then
            let popped? : Option PendingReplacement :=
              if popOuter then g.outerPendingReplacements.back? else none
            if popped?.isSome then
              g := g.change .popOuterPendingReplacement
            let restoreOld : PendingReplacement := .restorePending oldP false (departed := departed)
            let outer := g.chainRestoreAfterOpenBatch restoreOld popped?
            if g.continuations.isEmpty then
              g := g.change (.pushContinuationFrame {})
            g := g.change (.pushOuterPendingReplacement outer)
            popOuter := true
            saved? := some newP
        | some _, none => pure ()
        rewindProposal :=
          match rewindProposal, rw with
          | some a, some _ => some a
          | some a, none =>
            if g.proposedSpell.isSome && g.proposalCheckpoint.isSome then some a else none
          | none, some b => some b
          | none, none => none
        if g.sbaPaused then
          return (emitPfe g, saved?, popOuter, departed, rewindProposal)
    if flushDismissed then
      let (gfEnd, pofEnd) :=
        g.flushDismissedPausedBatch saved? popOuter (hasDeferredRewind := rewindProposal.isSome)
      g := gfEnd
      popOuter := pofEnd
    if g.over then
      return (g, none, false, departed, none)
    if g.sbaPaused then
      return (emitPfe g, saved?, popOuter, departed, rewindProposal)
    if let some hadPreBodyCont := rewindProposal then
      if !g.sbaPaused && (g.currentBatch.isNone || g.isPreProposalCheckpointBatch) then
        let (g', s', po') := g.applyDeferredProposalRewind saved? popOuter departed hadPreBodyCont
        g := g'
        saved? := s'
        popOuter := po'
        rewindProposal := none
        if g.sbaPaused then
          return (emitPfe g, saved?, popOuter, departed, none)
    if !g.sbaPaused && g.pending != .none then
      let (g', s', po') :=
        g.stashPostRewindPending saved?
          (if popOuter then g.outerPendingReplacements.back? else none) departed
      let g' := if popOuter && g'.outerPendingReplacements.back?.isSome then g'.change .popOuterPendingReplacement else g'
      g :=
        match po' with
        | some outer =>
          let g'' := if g'.continuations.isEmpty then g'.change (.pushContinuationFrame {}) else g'
          g''.change (.pushOuterPendingReplacement outer)
        | none => g'
      saved? := s'
      popOuter := po'.isSome
    return (emitPfe g, saved?, popOuter, departed, rewindProposal)

/-- Perform CR 800.4a for every player who has lost but has not yet left.
Skipped when the game has already ended (two-player games, CR 104.2a). If a
departing player's departure pauses on `Pending.chooseReplacement`, chains
`.leavePlayersWhoLost` for any remaining losers and deferred `savedPending`
(CR 104.5 / 800.4a). -/
def leavePlayersWhoLost (g : Game)
    (savedIn : Option Pending := none) (popOuterIn : Bool := false)
    (departedIn : Array PlayerId := #[])
    (rewindProposalIn : Option Bool := none)
    (fromEventIdx? : Option Nat := none) : Game :=
  let gEntry := g
  let mkPre : Unit → Game := fun () =>
    match fromEventIdx? with
    | some idx => gEntry.mkHistoricalGameAt idx
    | none => gEntry
  let fromIdx := fromEventIdx?.getD g.events.size
  let (g, saved?, popOuter, departed, rewindProposal) :=
    g.leavePlayersWhoLostCore savedIn popOuterIn departedIn rewindProposalIn
      (deferPlayFromExileLogs := true)
  if g.sbaPaused then
    if g.players.any (fun r => r.lost && !r.leftTheGame) || saved?.isSome || popOuter ||
        !departed.isEmpty || rewindProposal.isSome then
      g.chainPendingReplacement
        (.leavePlayersWhoLost saved? popOuter departed rewindProposal (some fromIdx))
    else if g.over then g
    else emitExpiredPlayFromExileLogsLazy mkPre g fromIdx
  else
    let g := if g.over then g else emitExpiredPlayFromExileLogsLazy mkPre g fromIdx
    g.restoreSavedPostLeave saved? popOuter (departed := departed) (rewindProposal := rewindProposal)

def emptyManaPools (g : Game) : Game :=
  if !g.players.any (fun pl => g.stillInGame pl.id && !pl.manaPool.isEmpty) then g
  else
    let cause := some (EventCause.turnBased .emptyManaPools)
    g.withBatch cause fun g =>
      Id.run do
        let mut g := g
        for pl in g.players do
          if g.stillInGame pl.id && !pl.manaPool.isEmpty then
            let colorless :=
              g.battlefield.any fun o =>
                let srcCtrl := (g.controllerOf o).getD o.owner
                g.stillInGame srcCtrl &&
                  let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
                  (g.staticAbilities o).any fun ab =>
                    ab.anyReplacement fun cond? sp =>
                      match sp with
                      | .unspentManaBecomesColorless who =>
                        cond?.all (EvalExpr.evalCondition g env) &&
                          EvalExpr.matchesPlayerFilter g env who pl.id
                      | _ => false
            let units :=
              if g.step == .cleanup then pl.manaPool.toUnits
              else pl.manaPool.toUnits.filter (fun u => !u.keepUntilEndOfTurn)
            if units.isEmpty then pure ()
            else if colorless then
              g := g.record (GameEvent.manaEmptied g.turnNumber pl.id units true (cause := cause))
              g := g.logMsg s!"{pl.name}'s unspent mana becomes colorless"
            else
              g := g.logMsg s!"{pl.name} empties mana pool ({pl.manaPool})"
              g := g.record (GameEvent.manaEmptied g.turnNumber pl.id units false (cause := cause))
        return g

end Game
end Mtg.Engine
