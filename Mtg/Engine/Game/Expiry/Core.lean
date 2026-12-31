import Mtg.Engine.Game.TriggerMatch.Batch

/-!
# Parameterized Continuous-Effect Expiry Core (`Game.Expiry.Core`)

Hook-parameterized (`MovementHooks`) continuous-effect lifecycle, expiry,
and CR 800.4c control-reconciliation primitives kept below `Allocation`,
`Attachments`, and `Movement` so `Movement` ties the `Expiry` ↔ `Movement`
mutual recursion purely in Lean with zero `@[extern]` forward hooks.
-/

namespace Mtg.Engine
namespace Game

/-- Pure callback bundle supplied by `Movement` to break the `Expiry` ↔ `Movement`
dependency cycle without `@[extern]` / `@[export]` forward declarations. -/
structure MovementHooks where
  runEndControlExileLoop :
    Game → Array (ObjectId × String × Option PlayerId) →
    Option EventCause → Option (ObjectId × String) → Array ObjectId → Bool → Game
  flushQueuedLinkedExile : Game → Bool → Game

/-- Last-known controller of `preObj` before a phasing/control transition,
falling back to `phasedOutController` and then `fallback` (CR 702.26 / 800.4c). -/
def prePhaseOutLkiCtrl? (pre : Game) (preObj : GameObject)
    (fallback : PlayerId) : Option PlayerId :=
  (pre.controllerOf preObj)
    |>.orElse (fun _ => preObj.status.phasedOutController)
    |>.orElse (fun _ => some fallback)

/-- Whether `oid` is already queued in an active `.endControlExileLoop` task frame. -/
def inActiveEndControlExile (oid : ObjectId) : TaskFrame → Bool
  | .work (.endControlExileLoop remaining _ pendingLog _) =>
    pendingLog.any (·.1 == oid) || remaining.any (·.1 == oid)
  | _ => false

/-- Compute the transitive closure of `seedIds` under CR 800.4a / 800.4c control-loss
exile (including `.gameRule (.commandEmblem embId)` -> `.whileInZone embId .command` emblem
chains), so co-departing permanents suppress spurious copy/control-reversion and
unattach logs before they are exiled (CR 114.5 / 611.2a / 702.26b,d / 800.4a,c).
`includePhasedOut` defaults to `false` to match `reconcileControlAfterTransition`
(`!cur.isOnBattlefield`, CR 702.26b), which keeps phased-out permanents phased out
across `Movement.move`, `Attachments.ceaseToExist`, and `runEndControlExileLoop`;
callers that feed simultaneous expiry (`isBattlefieldObject`, CR 702.26d / 800.4c)
pass `includePhasedOut := true`. -/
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
            | .whileTapped src
            | .whileAttached src _
            | .untilSourceLeaves src
            | .whileSourceHasCounter src _
            | .whileInZone src _ => out.contains src
            | .whileControlledBy src ctrl => out.contains src || departingPlayer? == some ctrl
            | .whilePlayerHasCounter q _ | .whilePlayerIsMonarch q => departingPlayer? == some q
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
    let nextEffs0 := curG.activeEffects.filter fun (eid, e) =>
      !dropEids.contains eid &&
        !(allSrcs.any (fun sid => effectObject? e == some sid)) &&
        match e with
        | .gameRule (.commandEmblem _) (.whileSourceOnBattlefield src)
        | .gameRule (.commandEmblem _) (.whileTapped src)
        | .gameRule (.commandEmblem _) (.whileAttached src _)
        | .gameRule (.commandEmblem _) (.untilSourceLeaves src)
        | .gameRule (.commandEmblem _) (.whileSourceHasCounter src _)
        | .gameRule (.commandEmblem _) (.whileInZone src _)
        | .layered _ (.control _) (.whileSourceOnBattlefield src)
        | .layered _ (.control _) (.whileTapped src)
        | .layered _ (.control _) (.whileAttached src _)
        | .layered _ (.control _) (.untilSourceLeaves src)
        | .layered _ (.control _) (.whileSourceHasCounter src _)
        | .layered _ (.control _) (.whileInZone src _)
        | .layered _ (.copy _) (.whileSourceOnBattlefield src)
        | .layered _ (.copy _) (.whileTapped src)
        | .layered _ (.copy _) (.whileAttached src _)
        | .layered _ (.copy _) (.untilSourceLeaves src)
        | .layered _ (.copy _) (.whileSourceHasCounter src _)
        | .layered _ (.copy _) (.whileInZone src _) =>
          !allSrcs.contains src
        | .gameRule (.commandEmblem _) (.whileControlledBy src ctrl)
        | .layered _ (.control _) (.whileControlledBy src ctrl)
        | .layered _ (.copy _) (.whileControlledBy src ctrl) =>
          !allSrcs.contains src && departingPlayer? != some ctrl
        | .gameRule (.commandEmblem _) (.whilePlayerHasCounter q _)
        | .layered _ (.control _) (.whilePlayerHasCounter q _)
        | .layered _ (.copy _) (.whilePlayerHasCounter q _)
        | .gameRule (.commandEmblem _) (.whilePlayerIsMonarch q)
        | .layered _ (.control _) (.whilePlayerIsMonarch q)
        | .layered _ (.copy _) (.whilePlayerIsMonarch q) =>
          departingPlayer? != some q
        | .layered (.objects ids) (.control _) _
        | .layered (.objects ids) (.copy _) _ =>
          !(ids.any allSrcs.contains &&
            ids.all (fun id => allSrcs.contains id || !(nextObjs.any (·.id == id))))
        | _ => true
    let (nextG, finalSrcs) := Id.run do
      let mut gCur := { curG.withObjects nextObjs with activeEffects := nextEffs0 }
      let mut sCur := allSrcs
      for _ in [0:gCur.activeEffects.size] do
        let prevEffs := gCur.activeEffects.size
        let prevSrcs := sCur.size
        let mut lostEmbs : Array ObjectId := #[]
        for (_, e) in gCur.activeEffects do
          if let .gameRule (.commandEmblem embId) (.whileControlledBy src ctrl) := e then
            if curG.durationActive (.whileControlledBy src ctrl) &&
                !gCur.durationActive (.whileControlledBy src ctrl) &&
                !lostEmbs.contains embId then
              lostEmbs := lostEmbs.push embId
        let kept := gCur.activeEffects.filter fun (_, e) =>
          match e with
          | .gameRule (.commandEmblem _) (.whileControlledBy src ctrl)
          | .layered _ (.control _) (.whileControlledBy src ctrl)
          | .layered _ (.copy _) (.whileControlledBy src ctrl) =>
            !(curG.durationActive (.whileControlledBy src ctrl) &&
                !gCur.durationActive (.whileControlledBy src ctrl))
          | _ => true
        if !lostEmbs.isEmpty then
          let sNext := expandEmblemSources kept (lostEmbs.foldl pushUnique sCur)
          let objsNext := gCur.objects.filter (fun o => !sNext.contains o.id)
          let effsNext := kept.filter fun (_, e) =>
            !(sNext.any (fun sid => effectObject? e == some sid)) &&
              match e with
              | .gameRule (.commandEmblem _) (.whileSourceOnBattlefield src)
              | .gameRule (.commandEmblem _) (.whileTapped src)
              | .gameRule (.commandEmblem _) (.whileAttached src _)
              | .gameRule (.commandEmblem _) (.untilSourceLeaves src)
              | .gameRule (.commandEmblem _) (.whileSourceHasCounter src _)
              | .gameRule (.commandEmblem _) (.whileInZone src _)
              | .gameRule (.commandEmblem _) (.whileControlledBy src _)
              | .layered _ (.control _) (.whileSourceOnBattlefield src)
              | .layered _ (.control _) (.whileTapped src)
              | .layered _ (.control _) (.whileAttached src _)
              | .layered _ (.control _) (.untilSourceLeaves src)
              | .layered _ (.control _) (.whileSourceHasCounter src _)
              | .layered _ (.control _) (.whileInZone src _)
              | .layered _ (.control _) (.whileControlledBy src _)
              | .layered _ (.copy _) (.whileSourceOnBattlefield src)
              | .layered _ (.copy _) (.whileTapped src)
              | .layered _ (.copy _) (.whileAttached src _)
              | .layered _ (.copy _) (.untilSourceLeaves src)
              | .layered _ (.copy _) (.whileSourceHasCounter src _)
              | .layered _ (.copy _) (.whileInZone src _)
              | .layered _ (.copy _) (.whileControlledBy src _) =>
                !sNext.contains src
              | _ => true
          gCur := { gCur.withObjects objsNext with activeEffects := effsNext }
          sCur := sNext
        else if kept.size < prevEffs then
          gCur := { gCur with activeEffects := kept }
        if gCur.activeEffects.size == prevEffs && sCur.size == prevSrcs then
          break
      return (gCur, sCur)
    (nextG, finalSrcs)
  let initSeeds := seedIds.foldl pushUnique #[]
  let nonBfZoneEmblems : Array ObjectId :=
    g.activeEffects.foldl (fun acc (_, e) =>
      match e with
      | .gameRule (.commandEmblem embId) (.whileInZone src dz) =>
        if initSeeds.contains src && (g.findObject? src).any (·.zone == dz) then
          pushUnique acc embId
        else acc
      | .gameRule (.commandEmblem embId) (.whileControlledBy src _) =>
        if initSeeds.contains src && (g.findObject? src).any (·.zone == .stack) then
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
        | .layered _ (.control _) (.whileTapped src)
        | .layered _ (.control _) (.whileAttached src _)
        | .layered _ (.control _) (.untilSourceLeaves src)
        | .layered _ (.control _) (.whileSourceHasCounter src _) =>
          if cmdInitSeeds.contains src then some eid else none
        | .layered _ (.control _) (.whileControlledBy src ctrl) =>
          if cmdInitSeeds.contains src || departingPlayer? == some ctrl ||
              (initSeeds.contains src && (g.findObject? src).any (·.zone == .stack)) then
            some eid
          else none
        | .layered _ (.control _) (.whilePlayerHasCounter q _)
        | .layered _ (.control _) (.whilePlayerIsMonarch q) =>
          if departingPlayer? == some q then some eid else none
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
        | .layered _ (.copy _) (.whileTapped src)
        | .layered _ (.copy _) (.whileAttached src _)
        | .layered _ (.copy _) (.untilSourceLeaves src)
        | .layered _ (.copy _) (.whileSourceHasCounter src _) =>
          if cmdInitSeeds.contains src then some eid else none
        | .layered _ (.copy _) (.whileControlledBy src ctrl) =>
          if cmdInitSeeds.contains src || departingPlayer? == some ctrl ||
              (initSeeds.contains src && (g.findObject? src).any (·.zone == .stack)) then
            some eid
          else none
        | .layered _ (.copy _) (.whilePlayerHasCounter q _)
        | .layered _ (.copy _) (.whilePlayerIsMonarch q) =>
          if departingPlayer? == some q then some eid else none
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
  let preForSimul : Game :=
    match departingPlayer? with
    | some p =>
      { g with players := g.players.modify p.idx (fun pl => { pl with lost := false, leftTheGame := false }) }
    | none => g
  let phasedOutExpiringSimultaneously (o : GameObject) : Bool :=
    includePhasedOut &&
      let applied := preForSimul.appliedControlEffectIds o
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
            (cur.findPlayer? fallback).any (·.leftTheGame))
      | none =>
        (o.isOnBattlefield || (o.isBattlefieldObject && phasedOutExpiringSimultaneously o)) &&
          (cur.appliedControlEffectIds o).isEmpty &&
          (cur.findPlayer? fallback).any (·.leftTheGame)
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

/-- Whether continuous effect `e` expires when object `oid` leaves zone `z`
(with `coLeavingIds` simultaneously leaving or ceasing to exist, CR 400.7 / 611). -/
def effectExpiresWithLeavingObj (g : Game) (oid : ObjectId) (z : Zone)
    (coLeavingIds : Array ObjectId := #[]) (e : ContinuousEffect) : Bool :=
  if e.duration == .perpetual then false
  else
  effectObject? e == some oid ||
    (match e.duration with
     | .whileInZone did dz => did == oid && (z == dz || !(g.findObject? did).any (·.zone == dz))
     | .untilLeaveHandOrNonUpkeep did =>
       did == oid && ((match z with | .hand _ => true | _ => false) ||
         !(g.findObject? did).any (fun o => o.zone == .hand o.owner))
     | .whileSourceOnBattlefield s | .whileTapped s | .whileAttached s _ | .untilSourceLeaves s | .whileSourceHasCounter s _ =>
       z == .command && s == oid
     | .whileControlledBy s _ =>
       (z == .command || z == .stack) && s == oid
     | _ => false) ||
    match e with
    | .layered (.objects ids) _ _ =>
      ids.contains oid &&
        ids.all (fun xid => xid == oid || coLeavingIds.contains xid || (g.findObject? xid).isNone)
    | _ => false

/-- Expand `seedIds` transitively across active `.gameRule (.commandEmblem childId)`
effects that expire when an emblem in the set ceases to exist in `.command` (CR 114.5 / 611.2a). -/
def expandTransitiveCommandEmblems (g : Game) (seedIds : Array ObjectId) : Array ObjectId := Id.run do
  let mut result : Array ObjectId := #[]
  for id in seedIds do
    if !result.contains id then
      result := result.push id
  let mut changed := true
  while changed do
    changed := false
    for (_, s) in g.activeEffects do
      match s with
      | .gameRule (.commandEmblem childId) _ =>
        if !result.contains childId &&
            result.any (fun pid => g.effectExpiresWithLeavingObj pid .command result s) then
          result := result.push childId
          changed := true
      | _ => pure ()
  return result

/-- Collect every battlefield target affected by an expiring `.control`
continuous effect (singleton `.objects #[id]`, multi-target `.objects ids`, or
any scoped `ObjectScope`) along with its `pre`-state `GameObject` snapshot. -/
private def collectControlTargets (pre g : Game) (eid : EffectId) (e : ContinuousEffect)
    (targets : Array (ObjectId × GameObject))
    (excludeId? : Option ObjectId := none) : Array (ObjectId × GameObject) :=
  match e with
  | .layered (.objects ids) (.control _) _ =>
    ids.foldl (fun acc tid =>
      if excludeId? == some tid || acc.any (·.1 == tid) then acc
      else
        match g.findObject? tid with
        | some o =>
          if o.zone == .battlefield then
            acc.push (tid, (pre.findObject? tid).getD o)
          else acc
        | none => acc) targets
  | .layered _ (.control _) _ =>
    g.objects.foldl (fun acc o =>
      if o.zone != .battlefield || excludeId? == some o.id || acc.any (·.1 == o.id) then acc
      else
        let preObj := (pre.findObject? o.id).getD o
        if (pre.appliedControlEffectIds preObj).contains eid then acc.push (o.id, preObj)
        else acc) targets
  | _ => targets

/-- How control-reversion messages are logged during `expireEffectSet`. -/
inductive ControlReturnLogStyle where
  | none
  | returnsTo
  | revertsTo
deriving DecidableEq, Inhabited

/-- Configuration for the unified transactional CR 611 / 613 / 800.4c effect-expiry
pipeline `Game.expireEffectSet`. -/
structure ExpireEffectSetOpts where
  cause : Option EventCause := none
  defaultCause : EventCause := .gameRule .continuousEffect
  /-- Optional outer pre-transition snapshot (defaults to `g` on entry). -/
  preState? : Option Game := none
  /-- Explicit seed object IDs (e.g., leaving object or source IDs) included in
  `coDepartingIds` computation. -/
  seedDepartingIds : Array ObjectId := #[]
  /-- Additional object IDs whose copy-end / control-reversion logs are suppressed. -/
  extraSkipIds : Array ObjectId := #[]
  /-- Exclude a specific object ID (e.g., the leaving object itself) from
  `.returnsTo` control-target collection. -/
  excludeReturnLogId? : Option ObjectId := none
  /-- Whether to compute `coDepartingIds` automatically on entry. -/
  computeCoDeparting : Bool := true
  /-- Whether to match phased-out permanents in `coDepartingIds` and
  `reconcileControlWithSnapshot` (`true` for simultaneous duration/control expiry
  per CR 702.26d / 800.4c; `false` for single-object leaving per CR 702.26b). -/
  includePhasedOut : Bool := true
  /-- Whether to open a `withBatchCore` batch when none is currently active. -/
  openBatch : Bool := true
  /-- Whether to run control reconciliation (CR 506.4 / 701.54a / 800.4c). -/
  reconcileControl : Bool := true
  /-- Whether to flush `queuedLinkedExile` when outermost (`!hadOpenBatch`). -/
  flushLinkedExile : Bool := true
  /-- Suppress interactive prompts during CR 800.4c exile reconciliation. -/
  suppressInteractive : Bool := false
  /-- Suppress `"{embName} ends"` logs when command emblems cease. -/
  suppressEmblemLog : Bool := false
  /-- Suppress `"{name} is no longer a copy of ..."` logs. -/
  suppressCopyLog : Bool := false
  /-- Control-reversion log style (`.none`, `.returnsTo`, or `.revertsTo`). -/
  controlLogStyle : ControlReturnLogStyle := .revertsTo
  /-- Extra pre-collected `.returnsTo` control targets (if any). -/
  extraReturnTargets : Array (ObjectId × GameObject) := #[]
  /-- Optional hook run before copy/emblem/control expiry (receives `g`, `pre`, `skipIds`). -/
  preExpireHook? : Option (Game → Game → Array ObjectId → Game) := none
  /-- Optional hook run after ending command emblems cease and before direct `.control`
  and remaining matching effects expire (receives `g`, `pre`, `skipIds`). -/
  afterEmblemsHook? : Option (Game → Game → Array ObjectId → Game) := none
  /-- Whether to run `reconcileControlWithSnapshot` even when no effect in `g`
  matched `pred` (e.g. when `preState?` or `preExpireHook?` already changed control state). -/
  reconcileIfEmpty : Bool := false
  /-- Whether `pred` also matches non-emblem/non-copy/non-control effects. -/
  expireRemaining : Bool := true
  /-- Whether to expire matching `.control` effects. -/
  expireControl : Bool := true
  /-- Whether to expire matching `.copy` effects. -/
  expireCopy : Bool := true
  /-- Whether to cease and expire matching `.commandEmblem` effects. -/
  expireEmblems : Bool := true

/-- True when continuous effect `eff` has a `.whileControlledBy src ctrl`
duration whose controller no longer controls `src` (CR 702.62a / 611.2b). -/
def reconcileWhileCtrlLost (acc : Game) (_ : EffectId) (eff : ContinuousEffect) : Bool :=
  match eff.duration with
  | .whileControlledBy src ctrl =>
    let stillControlled :=
      if (acc.players[ctrl.idx]?).any (·.leftTheGame) then false
      else
        match acc.findObject? src with
        | none => false
        | some cur =>
          if cur.zone == .stack then cur.controller == some ctrl
          else if cur.isOnBattlefield then acc.controllerOf cur == some ctrl
          else false
    !stillControlled
  | _ => false

/-- Core body of `reconcileControlWithSnapshotWith`, parameterized by the
`.whileControlledBy` expiry callback so non-expiring control transitions
reduce transparently in the Lean kernel. -/
def reconcileControlWithSnapshotCore (preCtrls : Array PreControlEntry) (post : Game)
    (hooks : MovementHooks) (runWhileCtrlLoop : Game → Game)
    (cause : Option EventCause := none)
    (includePhasedOut : Bool := false)
    (extraSkipIds : Array ObjectId := #[])
    (suppressInteractive : Bool := false)
    (combatCause? : Option EventCause := none) : Game :=
  let alreadyQueuedForExile (g : Game) (oid : ObjectId) : Bool :=
    g.tasks.any (inActiveEndControlExile oid)
  let matchesBf (o : GameObject) : Bool :=
    if includePhasedOut then o.isBattlefieldObject else o.isOnBattlefield
  let hasWhileCtrlLost (acc : Game) : Bool :=
    acc.activeEffects.any fun (eid, eff) => reconcileWhileCtrlLost acc eid eff
  let g :=
    if !hasWhileCtrlLost post then post
    else if post.currentBatch.isNone then
      post.withBatchCore cause runWhileCtrlLoop (suppressInteractive := suppressInteractive)
    else runWhileCtrlLoop post
  let g :=
    g.objects.foldl (fun acc o =>
      if !matchesBf o then acc
      else
        match preCtrls.find? (·.id == o.id), acc.findObject? o.id with
        | some entry, some cur =>
          if !matchesBf cur then acc
          else
            let prev? :=
              if entry.onBattlefield || includePhasedOut then entry.controller?
              else (acc.players.find? (fun pl => pl.ringBearerId == some cur.id)).map (·.id)
            match prev? with
            | some prev =>
              if acc.controllerOf cur != some prev && (acc.findPlayer? prev).any (·.ringBearerId == some cur.id) then
                acc.record (GameEvent.designation acc.turnNumber
                  { acc.snapshot cur with controller := some prev, ringBearer := true }
                  .ringBearer false (cause := cause.getD (.gameRule .staticAbility)))
              else acc
            | none => acc
        | _, _ => acc) g
  let g :=
    removeFromCombatOnControlChangeWithSnapshot preCtrls g
      (cause := combatCause?.orElse (fun _ => cause))
  let exileQueue : Array (ObjectId × String × Option PlayerId) :=
    g.objects.filterMap fun cur =>
      if !matchesBf cur then none
      else
        match preCtrls.find? (·.id == cur.id) with
        | none => none
        | some entry =>
          if entry.onBattlefield || includePhasedOut then
            if entry.hadControlEffect && (g.appliedControlEffectIds cur).isEmpty then
              let fallback := (cur.defaultController.orElse (fun _ => cur.controller)).getD cur.owner
              if (g.findPlayer? fallback).any (·.leftTheGame) && !alreadyQueuedForExile g cur.id then
                let lkiCtrl :=
                  if includePhasedOut then
                    entry.controller?
                      |>.orElse (fun _ => entry.phasedOutController?)
                      |>.orElse (fun _ => some fallback)
                  else
                    entry.controller?
                some (cur.id, s!"{g.name cur} is exiled (CR 800.4c)", lkiCtrl)
              else none
            else none
          else
            if !(g.appliedControlEffectIds cur).isEmpty then none
            else
              let fallback := (cur.defaultController.orElse (fun _ => cur.controller)).getD cur.owner
              if !(g.findPlayer? fallback).any (·.leftTheGame) || alreadyQueuedForExile g cur.id then none
              else
                let hadPriorCtrl :=
                  entry.hadControlEffect ||
                    entry.phasedOutController?.any (· != fallback) ||
                    (g.controllerOf cur).isNone
                if hadPriorCtrl then
                  let lkiCtrl :=
                    entry.controller?
                      |>.orElse (fun _ => entry.phasedOutController?)
                      |>.orElse (fun _ => some fallback)
                  some (cur.id, s!"{g.name cur} is exiled (CR 800.4c)", lkiCtrl)
                else none
  if exileQueue.isEmpty then g
  else
    let skipIds := g.coDepartingIds (exileQueue.map (·.1) ++ extraSkipIds)
    hooks.runEndControlExileLoop g exileQueue (some (.gameRule .playerLeftGame)) none skipIds suppressInteractive

mutual

/-- Expire any `.whileControlledBy` continuous effects whose controller lost
control, in bounded chaining iterations (CR 702.62a / 611.2b). -/
private partial def runWhileCtrlLoopWith (g0 : Game) (hooks : MovementHooks)
    (cause : Option EventCause := none)
    (includePhasedOut : Bool := false)
    (extraSkipIds : Array ObjectId := #[])
    (suppressInteractive : Bool := false)
    (preState? : Option Game := none) : Game := Id.run do
  let mut acc := g0
  for _ in [0:g0.activeEffects.size] do
    if !(acc.activeEffects.any fun (eid, eff) => reconcileWhileCtrlLost acc eid eff) then break
    let prevSz := acc.activeEffects.size
    acc := expireEffectSetWith acc hooks reconcileWhileCtrlLost {
      cause := cause
      preState? := preState?
      extraSkipIds := extraSkipIds
      computeCoDeparting := true
      includePhasedOut := includePhasedOut
      openBatch := false
      reconcileControl := false
      flushLinkedExile := false
      suppressInteractive := suppressInteractive
      controlLogStyle := .returnsTo
    }
    if acc.activeEffects.size >= prevSz then break
  return acc

/-- Reconcile `.whileControlledBy` expiry, `.ringBearer` designation loss,
CR 506.4 combat removal, and CR 800.4c control-ending exile from a lightweight
pre-transition `PreControlEntry` snapshot to `post` for battlefield permanents
(CR 506.4 / 611.2b / 613.1a–b / 701.54a / 702.26b,d,n / 800.4c). -/
partial def reconcileControlWithSnapshotWith (preCtrls : Array PreControlEntry) (post : Game) (hooks : MovementHooks)
    (cause : Option EventCause := none)
    (includePhasedOut : Bool := false)
    (extraSkipIds : Array ObjectId := #[])
    (suppressInteractive : Bool := false)
    (combatCause? : Option EventCause := none)
    (preState? : Option Game := none) : Game :=
  reconcileControlWithSnapshotCore preCtrls post hooks
    (fun g0 => runWhileCtrlLoopWith g0 hooks (cause := cause) (includePhasedOut := includePhasedOut)
      (extraSkipIds := extraSkipIds) (suppressInteractive := suppressInteractive) (preState? := preState?))
    (cause := cause) (includePhasedOut := includePhasedOut) (extraSkipIds := extraSkipIds)
    (suppressInteractive := suppressInteractive) (combatCause? := combatCause?)

/-- Record and apply the expiration of the active continuous effect recorded
under `eid` (CR 611), using the payload stored when it was created. An id that
is not active records nothing; Layers 1–7d derive remaining characteristics
purely from `g.activeEffects`. -/
partial def expireEffectByIdWith (g : Game) (hooks : MovementHooks) (eid : EffectId)
    (cause : Option EventCause := none) (reconcileControl : Bool := true)
    (preState? : Option Game := none) (suppressEmblemLog : Bool := false)
    (suppressReturnLog : Bool := false) (skipLogIds : Array ObjectId := #[]) : Game :=
  match g.activeEffect? eid with
  | none => g
  | some eff =>
    let pre := preState?.getD g
    let expCause :=
      g.resolveOptionalCause cause (defaultCause := .gameRule .continuousEffect)
    match eff with
    | .gameRule (.commandEmblem id) _ =>
      let run (g : Game) : Game :=
        match g.findObject? id with
        | some old =>
          if old.zone == .command then
            let allEmbIds := expandTransitiveCommandEmblems g #[old.id]
            let effSkipLogIds : Array ObjectId :=
              if reconcileControl then
                (pre.coDepartingIds allEmbIds).foldl
                  (fun acc cid => if acc.contains cid then acc else acc.push cid) skipLogIds
              else skipLogIds
            let childEmbNames : Array String :=
              (allEmbIds.filter (· != old.id)).filterMap fun cid =>
                match g.findObject? cid with
                | some co =>
                  if co.zone == .command then
                    some (pre.name ((pre.findObject? cid).getD co))
                  else none
                | none => none
            let embName := pre.name ((pre.findObject? id).getD old)
            let embCause := g.resolveOptionalCause cause (defaultCause := .gameRule .leavingZone)
            let snap :=
              { (pre.snapshot ((pre.findObject? id).getD old)) with
                id := some old.id
                zone := old.zone }
            let g := g.record (GameEvent.ceasedToExist g.turnNumber snap (cause := embCause))
            let leaving := g.activeEffects.filter (fun (_, e) =>
              effectExpiresWithLeavingObj g old.id .command allEmbIds e)
            let allLeaving := g.activeEffects.filter (fun (_, e) =>
              allEmbIds.any (fun embId => effectExpiresWithLeavingObj g embId .command allEmbIds e))
            let controlSingles : Array (ObjectId × GameObject) :=
              if suppressReturnLog then #[]
              else
                allLeaving.foldl (fun targets (cEid, e) =>
                  collectControlTargets pre g cEid e targets) #[]
            let g :=
              restoreCopiesWhereWith g hooks
                (fun acc cEid _ _ =>
                  match acc.activeEffect? cEid with
                  | some ce =>
                    allEmbIds.any (fun embId => effectExpiresWithLeavingObj acc embId .command allEmbIds ce)
                  | none => false)
                (cause := some embCause) (reconcileControl := false) (skipLogIds := effSkipLogIds)
                (preState? := some pre)
            let g := leaving.foldl (fun acc (mEid, _) =>
              let mCause := if mEid == eid then some expCause else some embCause
              expireEffectByIdWith acc hooks mEid (cause := mCause) (reconcileControl := false)
                (preState? := some pre) (suppressEmblemLog := true)
                (suppressReturnLog := true) (skipLogIds := effSkipLogIds)) g
            let g :=
              if (g.activeEffect? eid).isSome then
                g.record (GameEvent.effectExpired g.turnNumber eid eff (cause := expCause))
              else g
            let g :=
              if suppressEmblemLog then g
              else
                childEmbNames.foldl (fun acc cName => acc.logMsg s!"{cName} ends")
                  (g.logMsg s!"{embName} ends")
            let g :=
              if suppressReturnLog then g
              else
                controlSingles.foldl (fun acc (cid, o) =>
                  if effSkipLogIds.contains cid then acc
                  else
                    match acc.findObject? cid with
                    | none => acc
                    | some cur =>
                      let prevCtrl := pre.controllerOf ((pre.findObject? cid).getD o)
                      let curCtrl := acc.controllerOf cur
                      if curCtrl == prevCtrl then acc
                      else
                        let objName := acc.name cur
                        let p := (cur.defaultController.orElse (fun _ => cur.controller)).getD cur.owner
                        let othersRemain := !(acc.appliedControlEffectIds cur).isEmpty
                        if othersRemain then
                          match curCtrl with
                          | some q =>
                            if (acc.findPlayer? q).any (·.leftTheGame) then acc
                            else acc.logMsg s!"{objName} returns to {acc.playerName q}'s control"
                          | none => acc
                        else if (acc.findPlayer? p).any (·.leftTheGame) then acc
                        else acc.logMsg s!"{objName} returns to {acc.playerName p}'s control") g
            if reconcileControl then
              reconcileControlWithSnapshotWith pre.capturePreControlSnapshot g hooks
                (cause := some embCause) (preState? := some pre)
            else g
          else
            g.record (GameEvent.effectExpired g.turnNumber eid eff (cause := expCause))
        | none =>
          g.record (GameEvent.effectExpired g.turnNumber eid eff (cause := expCause))
      if g.currentBatch.isNone then g.withBatchCore (some expCause) run else run g
    | _ =>
      let g :=
        match eff with
        | .permission _ (.playFromExile oid perm) _ =>
          if perm.fromAdventure || perm.whileExiled || g.pendingPfeCheck.contains oid then g
          else
            let isPlayableOn (st : Game) : Bool :=
              match st.findObject? oid with
              | some o =>
                o.zone == Zone.exile &&
                  (!(st.activePlayPermissions o).isEmpty ||
                    st.livingPlayers.any (fun pl => st.mayCastExiledBySource pl.id o))
              | none => false
            let playablePreBatch : Bool :=
              if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
                isPlayableOn g.withOpenBatchSnapshot
              else false
            if isPlayableOn pre || isPlayableOn g || playablePreBatch then
              g.change (.queuePfeCheck oid)
            else g
        | _ => g
      let g := g.record (GameEvent.effectExpired g.turnNumber eid eff (cause := expCause))
      match eff with
      | .layered _ (.control _) _ | .layered _ (.copy _) _ =>
        if reconcileControl then
          reconcileControlWithSnapshotWith pre.capturePreControlSnapshot g hooks
            (cause := some expCause) (preState? := some pre)
        else g
      | _ => g

/-- End every active copy effect matching `sel`, each under its own `EffectId`,
restoring the original printed card on battlefield objects (CR 707).
Does not cause the permanent to enter or leave the battlefield. -/
partial def restoreCopiesWhereWith (g : Game) (hooks : MovementHooks)
    (sel : Game → EffectId → Option GameObject → EffectDuration → Bool)
    (cause : Option EventCause := none)
    (reconcileControl : Bool := true)
    (suppressLog : Bool := false)
    (skipLogIds : Array ObjectId := #[])
    (preState? : Option Game := none) : Game :=
  let preRef := preState?.getD g
  let expEids : Array EffectId :=
    g.activeEffects.foldl (fun acc (eid, e) =>
      match e with
      | .layered (.objects ids) (.copy _) d =>
        let bfObjs := ids.filterMap (fun id => (g.findObject? id).filter (fun o => o.zone == .battlefield))
        if bfObjs.any (fun o => sel g eid (some o) d) || sel g eid none d then
          acc.push eid
        else acc
      | .layered _ (.copy _) d =>
        if g.battlefield.any (fun o => sel g eid (some o) d) || sel g eid none d then
          acc.push eid
        else acc
      | _ => acc) #[]
  if expEids.isEmpty then g
  else
    let candLogs : Array (ObjectId × CardDef) :=
      if suppressLog then #[]
      else
        let objCandIds : Array ObjectId :=
          g.activeEffects.foldl (fun idsAcc (eid, e) =>
            if !expEids.contains eid then idsAcc
            else
              match e with
              | .layered (.objects ids) (.copy _) _ =>
                ids.foldl (fun a id =>
                  if a.contains id || skipLogIds.contains id then a
                  else if (g.findObject? id).any (fun o => o.zone == .battlefield) then a.push id
                  else a) idsAcc
              | _ => idsAcc) #[]
        let candIds : Array ObjectId :=
          g.objects.foldl (fun a o =>
            if o.zone != .battlefield || a.contains o.id || skipLogIds.contains o.id then a
            else a.push o.id) objCandIds
        let isCopyEff : ContinuousEffectSpec → Bool
          | .layered _ (.copy _) _ => true
          | _ => false
        let curCopyEids := g.activeEffects.filterMap fun (eid, e) =>
          if isCopyEff e then some eid else none
        let preCopyAndCtrl : Array (EffectId × ContinuousEffectSpec) :=
          let kept := preRef.activeEffects.filter fun (eid, e) =>
            !isCopyEff e || curCopyEids.contains eid
          let addedCopies := g.activeEffects.filter fun (eid, e) =>
            isCopyEff e && !preRef.activeEffects.any (·.1 == eid)
          kept ++ addedCopies
        let preLiveG : Game := { preRef with activeEffects := preCopyAndCtrl }
        let postLiveG : Game :=
          { preRef with activeEffects := preCopyAndCtrl.filter (fun (eid, _) => !expEids.contains eid) }
        candIds.filterMap fun oid =>
          let preObj? := (preRef.findObject? oid).orElse (fun _ => g.findObject? oid)
          match preObj? with
          | none => none
          | some preObj =>
            let preChain := preLiveG.activeLayer1CopyChain preObj
            match preChain.back? with
            | some (topEid, topCard) =>
              let postTopEid? := (postLiveG.activeLayer1CopyChain preObj).back?.map Prod.fst
              if postTopEid? != some topEid then some (oid, topCard) else none
            | none => none
    let acc :=
      expEids.foldl (fun acc2 eid =>
        expireEffectByIdWith acc2 hooks eid (cause := cause) (reconcileControl := false)
          (preState? := some preRef) (skipLogIds := skipLogIds)) g
    let effSkipLogIds : Array ObjectId :=
      if reconcileControl && acc.players.any (·.leftTheGame) then
        (acc.coDepartingIds #[]).foldl
          (fun a cid => if a.contains cid then a else a.push cid) skipLogIds
      else skipLogIds
    let acc :=
      candLogs.foldl (fun acc2 (oid, topCard) =>
        if effSkipLogIds.contains oid then acc2
        else
          match (acc2.findObject? oid).filter (fun cur => cur.zone == .battlefield) with
          | some cur =>
            let restName := acc2.name cur
            acc2.logMsg s!"{restName} is no longer a copy of {topCard.name}"
          | none => acc2) acc
    if reconcileControl then
      let expCause := acc.resolveOptionalCause cause (defaultCause := .gameRule .continuousEffect)
      reconcileControlWithSnapshotWith preRef.capturePreControlSnapshot acc hooks
        (cause := some expCause) (preState? := some preRef)
    else acc

/-- Unified transactional CR 611 / 613 / 800.4c continuous-effect expiry pipeline:
1. Snapshot lightweight pre-transition control state (`pre` / `preCtrls`).
2. Expand transitive ending command emblems (capturing display names from `pre`
   before copies expire) and compute `coDepartingIds`.
3. Run a single `pre -> post` `.copy` pass via `restoreCopiesWhere` across direct
   and emblem-tied copies so stacked copies collapse into one copy-end log.
4. Cease ending command emblems first (`ceasedToExist` before `.control` expiry),
   expire their leaving effects, and log `"{embName} ends"`.
5. Expire matching `.control` and remaining matching effects (queueing expired
   `.playFromExile` permissions onto `pendingPfeCheck`).
6. Log control-reversion messages once against `pre` (before CR 800.4c exile) and
   run `reconcileControlWithSnapshot` once across `pre -> post`.
7. Flush `queuedLinkedExile` when outermost (`!hadOpenBatch && opts.flushLinkedExile`). -/
partial def expireEffectSetWith (g : Game) (hooks : MovementHooks)
    (pred : Game → EffectId → ContinuousEffect → Bool)
    (opts : ExpireEffectSetOpts := {}) : Game :=
  let hadOpenBatch := g.currentBatch.isSome
  let hasHooks := opts.preExpireHook?.isSome || opts.afterEmblemsHook?.isSome
  let run (g : Game) : Game :=
    let pre := opts.preState?.getD g
    let preCtrls := pre.capturePreControlSnapshot
    let ctrlEids : Array EffectId :=
      if !opts.expireControl then #[]
      else
        g.activeEffects.filterMap fun (eid, e) =>
          match e with
          | .layered _ (.control _) _ => if pred g eid e then some eid else none
          | _ => none
    let copyEids : Array EffectId :=
      if !opts.expireCopy then #[]
      else
        g.activeEffects.filterMap fun (eid, e) =>
          match e with
          | .layered _ (.copy _) _ => if pred g eid e then some eid else none
          | _ => none
    let seedEmbIds : Array ObjectId :=
      if !opts.expireEmblems then #[]
      else
        g.activeEffects.foldl (fun acc (eid, e) =>
          match e with
          | .gameRule (.commandEmblem id) _ =>
            if pred g eid e && !acc.contains id then acc.push id else acc
          | _ => acc) #[]
    let endingEmbIds : Array ObjectId :=
      if seedEmbIds.isEmpty then #[]
      else g.expandTransitiveCommandEmblems seedEmbIds
    let embEntries : Array (GameObject × String) :=
      endingEmbIds.filterMap fun id =>
        match g.findObject? id with
        | some o =>
          if o.zone == .command then
            some (o, pre.name ((pre.findObject? id).getD o))
          else none
        | none => none
    let embCopyEids : Array EffectId :=
      if endingEmbIds.isEmpty then copyEids
      else
        g.activeEffects.foldl (fun acc (eid, e) =>
          match e with
          | .layered _ (.copy _) _ =>
            if !acc.contains eid &&
                endingEmbIds.any (g.effectExpiresWithLeavingObj · .command endingEmbIds e) then
              acc.push eid
            else acc
          | _ => acc) copyEids
    let effSkipIds : Array ObjectId :=
      let base :=
        if opts.computeCoDeparting then
          pre.coDepartingIds
            (opts.seedDepartingIds ++ endingEmbIds)
            (endingCtrlEids := ctrlEids)
            (endingCopyEids := embCopyEids)
            (includePhasedOut := opts.includePhasedOut)
        else #[]
      opts.extraSkipIds.foldl (fun acc id => if acc.contains id then acc else acc.push id) base
    let anyDirectMatch : Bool :=
      g.activeEffects.any fun (eid, e) =>
        pred g eid e &&
          match e with
          | .layered _ (.control _) _ => opts.expireControl
          | .layered _ (.copy _) _ => opts.expireCopy
          | .gameRule (.commandEmblem _) _ => opts.expireEmblems
          | _ => opts.expireRemaining
    if !anyDirectMatch && embEntries.isEmpty && !opts.reconcileIfEmpty &&
        opts.extraReturnTargets.isEmpty && !hasHooks then
      g
    else
      let returnTargets : Array (ObjectId × GameObject) :=
        match opts.controlLogStyle with
        | .returnsTo =>
          g.activeEffects.foldl (fun targets (eid, e) =>
            let matchesCtrl :=
              (opts.expireControl && pred g eid e) ||
                (!endingEmbIds.isEmpty &&
                  endingEmbIds.any (g.effectExpiresWithLeavingObj · .command endingEmbIds e))
            if !matchesCtrl then targets
            else collectControlTargets pre g eid e targets (excludeId? := opts.excludeReturnLogId?))
            opts.extraReturnTargets
        | _ => #[]
      let g :=
        match opts.preExpireHook? with
        | some hook => hook g pre effSkipIds
        | none => g
      let preCopyEvents := g.events.size
      let g :=
        if !opts.expireCopy && endingEmbIds.isEmpty then g
        else
          restoreCopiesWhereWith g hooks
            (fun acc eid _ _ =>
              match acc.activeEffect? eid with
              | some ce =>
                (opts.expireCopy && pred acc eid ce) ||
                  (!endingEmbIds.isEmpty &&
                    endingEmbIds.any (acc.effectExpiresWithLeavingObj · .command endingEmbIds ce))
              | none => false)
            (cause := opts.cause) (reconcileControl := false)
            (suppressLog := opts.suppressCopyLog)
            (skipLogIds := effSkipIds) (preState? := some pre)
      let expiredAnyCopy := g.events.size > preCopyEvents
      let embCause := opts.cause.orElse (fun _ => some (.gameRule .leavingZone))
      let g :=
        embEntries.foldl (fun acc (old, _) =>
          let effCause :=
            acc.resolveOptionalCause opts.cause (fallbackSrc := some old.id)
              (defaultCause := .gameRule .leavingZone)
          let snap :=
            { (pre.snapshot ((pre.findObject? old.id).getD old)) with
              id := some old.id
              zone := old.zone }
          acc.record (GameEvent.ceasedToExist acc.turnNumber snap (cause := effCause))) g
      let hadEmbControl : Bool :=
        !endingEmbIds.isEmpty &&
          g.activeEffects.any fun (_, e) =>
            match e with
            | .layered _ (.control _) _ =>
              endingEmbIds.any (g.effectExpiresWithLeavingObj · .command endingEmbIds e)
            | _ => false
      let g :=
        if endingEmbIds.isEmpty then g
        else
          let embLeaving := g.activeEffects.filter fun (_, e) =>
            endingEmbIds.any (g.effectExpiresWithLeavingObj · .command endingEmbIds e)
          embLeaving.foldl (fun acc (eid, _) =>
            expireEffectByIdWith acc hooks eid (cause := embCause) (reconcileControl := false)
              (preState? := some pre) (suppressEmblemLog := true)
              (suppressReturnLog := true) (skipLogIds := effSkipIds)) g
      let g :=
        if !opts.expireEmblems then g
        else
          let orphanEmbs := g.activeEffects.filter fun (eid, e) =>
            match e with
            | .gameRule (.commandEmblem _) _ => pred g eid e
            | _ => false
          orphanEmbs.foldl (fun acc (eid, _) =>
            expireEffectByIdWith acc hooks eid (cause := opts.cause) (reconcileControl := false)
              (preState? := some pre) (suppressEmblemLog := true)
              (suppressReturnLog := true) (skipLogIds := effSkipIds)) g
      let g :=
        if opts.suppressEmblemLog then g
        else embEntries.foldl (fun acc (_, embName) => acc.logMsg s!"{embName} ends") g
      let g :=
        match opts.afterEmblemsHook? with
        | some hook => hook g pre effSkipIds
        | none => g
      let activeCtrlEids := ctrlEids.filter (fun eid => (g.activeEffect? eid).isSome)
      let g :=
        activeCtrlEids.foldl (fun acc eid =>
          expireEffectByIdWith acc hooks eid (cause := opts.cause) (reconcileControl := false)
            (preState? := some pre) (suppressEmblemLog := true)
            (suppressReturnLog := true) (skipLogIds := effSkipIds)) g
      let g :=
        if !opts.expireRemaining then g
        else
          let rem := g.activeEffects.filter fun (eid, e) =>
            match e with
            | .layered _ (.copy _) _ | .layered _ (.control _) _ | .gameRule (.commandEmblem _) _ => false
            | _ => pred g eid e
          rem.foldl (fun acc (eid, _) =>
            expireEffectByIdWith acc hooks eid (cause := opts.cause) (reconcileControl := false)
              (preState? := some pre) (suppressEmblemLog := opts.suppressEmblemLog)
              (suppressReturnLog := true) (skipLogIds := effSkipIds)) g
      let g :=
        match opts.controlLogStyle with
        | .none => g
        | .returnsTo =>
          returnTargets.foldl (fun acc (tid, o) =>
            if effSkipIds.contains tid then acc
            else
              match acc.findObject? tid with
              | none => acc
              | some cur =>
                if !cur.isBattlefieldObject then acc
                else
                  let prevCtrl := pre.controllerOf ((pre.findObject? tid).getD o)
                  let curCtrl := acc.controllerOf cur
                  if curCtrl == prevCtrl then acc
                  else
                    let objName := acc.name cur
                    let p := (cur.defaultController.orElse (fun _ => cur.controller)).getD cur.owner
                    let othersRemain := !(acc.appliedControlEffectIds cur).isEmpty
                    if othersRemain then
                      match curCtrl with
                      | some q =>
                        if (acc.findPlayer? q).any (·.leftTheGame) then acc
                        else acc.logMsg s!"{objName} returns to {acc.playerName q}'s control"
                      | none => acc
                    else if (acc.findPlayer? p).any (·.leftTheGame) then acc
                    else acc.logMsg s!"{objName} returns to {acc.playerName p}'s control") g
        | .revertsTo =>
          preCtrls.foldl (fun acc entry =>
            if effSkipIds.contains entry.id then acc
            else
              match acc.findObject? entry.id with
              | none => acc
              | some cur =>
                if !cur.isBattlefieldObject then acc
                else
                  let curCtrl := acc.controllerOf cur
                  if curCtrl == entry.controller? then acc
                  else
                    let othersRemain := !(acc.appliedControlEffectIds cur).isEmpty
                    if othersRemain then
                      acc.logMsg
                        s!"{acc.name cur} reverts to {acc.playerName (curCtrl.getD cur.owner)}'s control"
                    else if !entry.hadControlEffect then acc
                    else
                      let dest := (cur.defaultController.orElse (fun _ => cur.controller)).getD cur.owner
                      if (acc.findPlayer? dest).any (·.leftTheGame) then acc
                      else acc.logMsg s!"{acc.name cur} reverts to {acc.playerName dest}'s control") g
      let shouldReconcile :=
        opts.reconcileControl &&
          (opts.reconcileIfEmpty || !ctrlEids.isEmpty || hadEmbControl ||
            !embEntries.isEmpty || expiredAnyCopy || !activeCtrlEids.isEmpty)
      if !shouldReconcile then g
      else
        let combatCause :=
          some (g.resolveOptionalCause opts.cause (defaultCause := opts.defaultCause))
        reconcileControlWithSnapshotWith preCtrls g hooks
          (cause := opts.cause)
          (includePhasedOut := opts.includePhasedOut)
          (extraSkipIds := effSkipIds)
          (suppressInteractive := opts.suppressInteractive)
          (combatCause? := combatCause)
          (preState? := some pre)
  let gOut :=
    if opts.openBatch && !hadOpenBatch then
      g.withBatchCore opts.cause run (suppressInteractive := opts.suppressInteractive)
    else run g
  if !hadOpenBatch && opts.flushLinkedExile then
    hooks.flushQueuedLinkedExile gOut opts.suppressInteractive
  else gOut

end

/-- Reconcile `.whileControlledBy` expiry, `.ringBearer` designation loss,
CR 506.4 combat removal, and CR 800.4c control-ending exile across `pre -> post`
for battlefield permanents (CR 506.4 / 611.2b / 613.1a–b / 800.4c). Defined
outside `mutual` over `reconcileControlWithSnapshotCore` so non-expiring
control transitions reduce transparently in the Lean kernel. -/
def reconcileControlAfterTransitionWith (pre post : Game) (hooks : MovementHooks)
    (cause : Option EventCause := none)
    (includePhasedOut : Bool := false)
    (extraSkipIds : Array ObjectId := #[])
    (suppressInteractive : Bool := false) : Game :=
  reconcileControlWithSnapshotCore pre.capturePreControlSnapshot post hooks
    (fun g0 => runWhileCtrlLoopWith g0 hooks (cause := cause) (includePhasedOut := includePhasedOut)
      (extraSkipIds := extraSkipIds) (suppressInteractive := suppressInteractive) (preState? := some pre))
    (cause := cause) (includePhasedOut := includePhasedOut) (extraSkipIds := extraSkipIds)
    (suppressInteractive := suppressInteractive)

/-- Record and apply the creation of a continuous effect (CR 611). Assigns a
fresh unique `EffectId` from `g.nextEffectId`; Layers 1–7d derive characteristics
purely from `g.activeEffects` without imperative mutations on creation. -/
def createEffectWith (g : Game) (hooks : MovementHooks) (eff : ContinuousEffect)
    (cause : Option EventCause := none) (reconcileControl : Bool := true) : Game :=
  let batchCause? := (g.currentBatch.map Prod.snd).join
  let (g, effCause) : Game × EventCause :=
    match cause with
    | some c =>
      match c with
      | .oneShotEffect (some cid) _ _ =>
        if g.nextEffectId ≤ cid.raw then
          (g.change (.nextEffectId (cid.raw + 1)), c)
        else (g, c)
      | .oneShotEffect none _ _ =>
        let (c', bumpId?, _) := g.resolveCauseInBatch batchCause? c
        match bumpId? with
        | some cid => (g.change (.nextEffectId (max g.nextEffectId (cid.raw + 1))), c')
        | none => (g, c')
      | _ => (g, c)
    | none =>
      match batchCause? with
      | some (.oneShotEffect (some bid) bsrc bctrl) =>
        (g, .oneShotEffect (some bid) bsrc bctrl)
      | some (.oneShotEffect none bsrc bctrl) =>
        let (c', bumpId?, _) := g.resolveCauseInBatch batchCause? (.oneShotEffect none bsrc bctrl)
        match bumpId? with
        | some cid => (g.change (.nextEffectId (max g.nextEffectId (cid.raw + 1))), c')
        | none => (g, c')
      | some bc =>
        (g, bc)
      | none =>
        match g.currentResolvingContext? with
        | some (src, ctrl) =>
          g.allocDelayedCause ctrl src
        | none => (g, .gameRule .continuousEffect)
  let pre := g
  let eid : EffectId := ⟨g.nextEffectId⟩
  let g := g.record (GameEvent.effectCreated g.turnNumber eid eff (cause := effCause))
  match eff with
  | .layered _ (.control _) _ | .layered _ (.copy _) _ =>
    if reconcileControl then
      reconcileControlAfterTransitionWith pre g hooks (cause := some effCause)
    else g
  | _ => g


/-- Create a continuous effect without CR 800.4c control reconciliation (used
by `Allocation` for non-control effects such as `.playPermission` below `Movement`). -/
def createEffectNoReconcile (g : Game) (eff : ContinuousEffect)
    (cause : Option EventCause := none) : Game :=
  g.createEffectWith
    { runEndControlExileLoop := fun st _ _ _ _ _ => st
      flushQueuedLinkedExile := fun st _ => st }
    eff (cause := cause) (reconcileControl := false)

theorem createEffectNoReconcile_hasObject_iff (g : Game) (eff : ContinuousEffect)
    (cause : Option EventCause) (id : ObjectId) :
    (g.createEffectNoReconcile eff cause).HasObject id ↔ g.HasObject id := by
  unfold createEffectNoReconcile createEffectWith
  dsimp only
  have hrec : ∀ (hooks : MovementHooks) (st : Game) (c : EventCause),
      (match eff with
       | .layered _ (.control _) _ | .layered _ (.copy _) _ =>
         if false then reconcileControlAfterTransitionWith st (st.record (GameEvent.effectCreated st.turnNumber ⟨st.nextEffectId⟩ eff (cause := c))) hooks (cause := some c)
         else st.record (GameEvent.effectCreated st.turnNumber ⟨st.nextEffectId⟩ eff (cause := c))
       | _ => st.record (GameEvent.effectCreated st.turnNumber ⟨st.nextEffectId⟩ eff (cause := c))).HasObject id ↔ st.HasObject id := by
    intro hooks st c
    cases eff with
    | layered _ le _ =>
      cases le <;> exact st.record_effectCreated_hasObject_iff _ _ _ _ id
    | _ => exact st.record_effectCreated_hasObject_iff _ _ _ _ id
  rw [hrec]
  have halloc : ∀ (ctrl : Option PlayerId) (src : Option ObjectId),
      (g.allocDelayedCause ctrl src).1.HasObject id ↔ g.HasObject id := by
    intro ctrl src
    unfold allocDelayedCause
    exact g.change_nextEffectId_hasObject_iff _ id
  cases cause with
  | some c =>
    cases c with
    | oneShotEffect eid? _ _ =>
      cases eid? with
      | some cid =>
        dsimp only; split
        · exact g.change_nextEffectId_hasObject_iff _ id
        · exact Iff.rfl
      | none =>
        dsimp only; split
        · exact g.change_nextEffectId_hasObject_iff _ id
        · exact Iff.rfl
    | _ => exact Iff.rfl
  | none =>
    cases (g.currentBatch.map Prod.snd).join with
    | some bc =>
      cases bc with
      | oneShotEffect eid? _ _ =>
        cases eid? with
        | some _ => exact Iff.rfl
        | none =>
          dsimp only; split
          · exact g.change_nextEffectId_hasObject_iff _ id
          · exact Iff.rfl
      | _ => exact Iff.rfl
    | none =>
      cases g.currentResolvingContext? with
      | some sc => exact halloc sc.2 sc.1
      | none => exact Iff.rfl

/-- Record and apply the expiration of every active continuous effect matching
`pred`, each under its own `EffectId` (CR 611). -/
def expireMatchingWith (g : Game) (hooks : MovementHooks) (pred : ContinuousEffect → Bool)
    (cause : Option EventCause := none) (reconcileControl : Bool := true)
    (preState? : Option Game := none) (suppressEmblemLog : Bool := false)
    (suppressReturnLog : Bool := false) (skipLogIds : Array ObjectId := #[]) : Game :=
  let pre := preState?.getD g
  let matching := g.activeEffects.filter (fun (_, e) => pred e)
  if matching.isEmpty then g
  else
    let run (g0 : Game) : Game :=
      matching.foldl (fun acc (eid, _) =>
        acc.expireEffectByIdWith hooks eid (cause := cause) (reconcileControl := reconcileControl)
          (preState? := some pre) (suppressEmblemLog := suppressEmblemLog)
          (suppressReturnLog := suppressReturnLog) (skipLogIds := skipLogIds)) g0
    if matching.size > 1 && g.currentBatch.isNone then
      g.withBatchCore cause run
    else
      run g

/-- Record and apply the expiration of every active continuous effect equal to
`eff`, e.g. when their shared duration ends (CR 611). -/
def expireAllWith (g : Game) (hooks : MovementHooks) (eff : ContinuousEffect)
    (cause : Option EventCause := none) : Game :=
  g.expireMatchingWith hooks (· == eff) (cause := cause)

/-- Synchronize an impending permanent's `.notACreature` continuous effect with
its time counters after an object or status change (CR 702.176, ruling 970c):
as long as a permanent cast for its impending cost has a time counter on it, it
isn't a creature; when it has no time counters, that effect ends, and if time
counters are later put or moved onto it, a new `.notACreature` effect is
created. -/
def syncImpendingNotACreatureWith (g : Game) (hooks : MovementHooks) (id : ObjectId)
    (cause : Option EventCause := none) : Game :=
  let effCause :=
    match cause with
    | some c => some c
    | none =>
      match g.currentResolvingContext? with
      | some (src, ctrl) => some (.oneShotEffect none src ctrl)
      | none => some (.gameRule .impending)
  match g.findObject? id with
  | none => g
  | some o =>
    if o.zone != .battlefield || !(g.baseCard o).impending.isSome then g
    else if o.status.time == 0 then
      if g.notACreature o || g.hasActiveEffect (.notACreature id) then
        g.expireAllWith hooks (.notACreature id) (cause := effCause)
      else g
    else if g.loggedCastForImpending id && !g.notACreature o then
      g.createEffectWith hooks (.notACreature id) (cause := effCause)
    else g

/-- Add and process an `ObjectChange` for `id`. -/
def changeObjectWith (g : Game) (hooks : MovementHooks) (id : ObjectId) (c : ObjectChange) : Game :=
  (g.change (.object id c)).syncImpendingNotACreatureWith hooks id


/-- Route `.whileInZone old.id old.zone` (and optionally `.whileSource* old.id`
when `includeWhileSource` is true, plus transitive command emblems and
multi-target/scoped `.control`) `.copy` and `.control` expirations through
`expireEffectSet` (CR 114.5 / 400.7 / 611.2 / 613.7 / 707.2). -/
def expireLeavingObjectEffectsWithLogsWith (g : Game) (hooks : MovementHooks) (old : GameObject)
    (cause : Option EventCause := some (.gameRule .leavingZone))
    (preState? : Option Game := none) (suppressEmblemLog : Bool := false)
    (suppressReturnLog : Bool := false) (skipLogIds : Array ObjectId := #[])
    (coLeavingIds : Array ObjectId := #[])
    (includeWhileSource : Bool := false) : Game :=
  let pre := preState?.getD g
  let matchesWhileSrc (d : EffectDuration) : Bool :=
    includeWhileSource && old.zone == .battlefield &&
      match d with
      | .whileSourceOnBattlefield src | .whileTapped src | .whileAttached src _ | .untilSourceLeaves src
      | .whileSourceHasCounter src _ | .whileControlledBy src _ =>
        src == old.id
      | _ => false
  let baseLeavingIds : Array ObjectId :=
    if coLeavingIds.isEmpty then #[old.id]
    else if coLeavingIds.contains old.id then coLeavingIds
    else coLeavingIds.push old.id
  let zoneOfLeaving (lid : ObjectId) : Zone :=
    if lid == old.id then old.zone
    else
      (pre.findObject? lid).map (·.zone)
        |>.orElse (fun _ => (g.findObject? lid).map (·.zone))
        |>.getD old.zone
  let pred (acc : Game) (_ : EffectId) (ce : ContinuousEffect) : Bool :=
    matchesWhileSrc ce.duration ||
      baseLeavingIds.any (fun lid =>
        acc.effectExpiresWithLeavingObj lid (zoneOfLeaving lid) baseLeavingIds ce)
  if !(g.activeEffects.any fun (eid, ce) => pred g eid ce) then
    if g.currentBatch.isSome then g
    else g.withBatchCore cause (fun st => st)
  else
  g.expireEffectSetWith hooks pred {
    cause := cause
    defaultCause := .gameRule .leavingZone
    preState? := preState?
    extraSkipIds := skipLogIds
    excludeReturnLogId? := some old.id
    computeCoDeparting := false
    includePhasedOut := false
    openBatch := true
    reconcileControl := false
    flushLinkedExile := false
    suppressEmblemLog := suppressEmblemLog
    controlLogStyle := if suppressReturnLog then .none else .returnsTo
  }


end Game
end Mtg.Engine
