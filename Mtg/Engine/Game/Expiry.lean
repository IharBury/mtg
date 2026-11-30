import Mtg.Engine.Game.Core

/-!
# Continuous-effect lifecycle, expiry, and control reconciliation (CR 611 / 613 / 800.4c)

Single transactional `expireEffectSet` pipeline for simultaneous continuous-effect
expiry, command-emblem cessation, copy-end logging, control-reversion logging,
co-departing permanent closure (`coDepartingIds`), and CR 506.4 / 701.54a / 800.4c
control reconciliation (`reconcileControlWithSnapshot` /
`reconcileControlAfterTransition`), together with continuous-effect creation and
counter-put helpers.
-/

namespace Mtg.Engine
namespace Game

/-- Forward reference to `Leaving.runEndControlExileLoop` (resolved at link time via `@[export]`). -/
@[extern "mtg_game_run_end_control_exile_loop"]
opaque runEndControlExileLoopFwd (g : Game)
    (remaining : Array (ObjectId × String × Option PlayerId))
    (cause : Option EventCause := none)
    (pendingLog : Option (ObjectId × String) := none)
    (extraSkipIds : Array ObjectId := #[])
    (suppressInteractive : Bool := false) : Game := g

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

/-- Whether continuous effect `e` expires when object `oid` leaves zone `z`
(with `coLeavingIds` simultaneously leaving or ceasing to exist, CR 400.7 / 611). -/
def effectExpiresWithLeavingObj (g : Game) (oid : ObjectId) (z : Zone)
    (coLeavingIds : Array ObjectId := #[]) (e : ContinuousEffect) : Bool :=
  effectObject? e == some oid ||
    (match e.duration with
     | .whileInZone did dz => did == oid && (z == dz || !(g.findObject? did).any (·.zone == dz))
     | .whileSourceOnBattlefield s | .whileTapped s | .untilSourceLeaves s | .whileSourceHasCounter s _ =>
       z == .command && s == oid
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

mutual

/-- Reconcile `.ringBearer` designation loss, `.whileControlledBy` expiry,
CR 506.4 combat removal, and CR 800.4c control-ending exile from a lightweight
pre-transition `PreControlEntry` snapshot to `post` for battlefield permanents
(CR 506.4 / 611.2b / 613.1a–b / 701.54a / 702.26b,d,n / 800.4c). -/
partial def reconcileControlWithSnapshot (preCtrls : Array PreControlEntry) (post : Game)
    (cause : Option EventCause := none)
    (includePhasedOut : Bool := false)
    (extraSkipIds : Array ObjectId := #[])
    (suppressInteractive : Bool := false)
    (combatCause? : Option EventCause := none) : Game :=
  let alreadyQueuedForExile (g : Game) (oid : ObjectId) : Bool :=
    g.tasks.any (inActiveEndControlExile oid)
  let matchesBf (o : GameObject) : Bool :=
    if includePhasedOut then o.isBattlefieldObject else o.isOnBattlefield
  let g :=
    post.objects.foldl (fun acc o =>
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
              if (g.player fallback).leftTheGame && !alreadyQueuedForExile g cur.id then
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
              if !(g.player fallback).leftTheGame || alreadyQueuedForExile g cur.id then none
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
    runEndControlExileLoopFwd g exileQueue (cause := some (.gameRule .playerLeftGame))
      (extraSkipIds := skipIds) (suppressInteractive := suppressInteractive)

/-- Reconcile `.ringBearer` designation loss, CR 506.4 combat removal, and
CR 800.4c control-ending exile across `pre -> post` for battlefield permanents
(CR 506.4 / 613.1a–b / 800.4c). -/
partial def reconcileControlAfterTransition (pre post : Game)
    (cause : Option EventCause := none)
    (includePhasedOut : Bool := false)
    (extraSkipIds : Array ObjectId := #[])
    (suppressInteractive : Bool := false) : Game :=
  reconcileControlWithSnapshot pre.capturePreControlSnapshot post (cause := cause)
    (includePhasedOut := includePhasedOut) (extraSkipIds := extraSkipIds)
    (suppressInteractive := suppressInteractive)

/-- Record and apply the expiration of the active continuous effect recorded
under `eid` (CR 611), using the payload stored when it was created. An id that
is not active records nothing; Layers 1–7d derive remaining characteristics
purely from `g.activeEffects`. -/
partial def expireEffectById (g : Game) (eid : EffectId)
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
              restoreCopiesWhere g
                (fun acc cEid _ _ =>
                  match acc.activeEffect? cEid with
                  | some ce =>
                    allEmbIds.any (fun embId => effectExpiresWithLeavingObj acc embId .command allEmbIds ce)
                  | none => false)
                (cause := some embCause) (reconcileControl := false) (skipLogIds := effSkipLogIds)
                (preState? := some pre)
            let g := leaving.foldl (fun acc (mEid, _) =>
              let mCause := if mEid == eid then some expCause else some embCause
              expireEffectById acc mEid (cause := mCause) (reconcileControl := false)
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
                            if (acc.player q).leftTheGame then acc
                            else acc.logMsg s!"{objName} returns to {(acc.player q).name}'s control"
                          | none => acc
                        else if (acc.player p).leftTheGame then acc
                        else acc.logMsg s!"{objName} returns to {(acc.player p).name}'s control") g
            if reconcileControl then
              reconcileControlAfterTransition pre g (cause := some embCause)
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
          reconcileControlAfterTransition pre g (cause := some expCause)
        else g
      | _ => g

/-- End every active copy effect matching `sel`, each under its own `EffectId`,
restoring the original printed card on battlefield objects (CR 707).
Does not cause the permanent to enter or leave the battlefield. -/
partial def restoreCopiesWhere (g : Game)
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
        let preLiveG : Game := { preRef with activeEffects := g.activeEffects }
        let postLiveG : Game :=
          { preRef with activeEffects := g.activeEffects.filter (fun (eid, _) => !expEids.contains eid) }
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
        expireEffectById acc2 eid (cause := cause) (reconcileControl := false)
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
      reconcileControlAfterTransition preRef acc (cause := some expCause)
    else acc

end

/-- Record and apply the creation of a continuous effect (CR 611). Assigns a
fresh unique `EffectId` from `g.nextEffectId`; Layers 1–7d derive characteristics
purely from `g.activeEffects` without imperative mutations on creation. -/
def createEffect (g : Game) (eff : ContinuousEffect)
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
      reconcileControlAfterTransition pre g (cause := some effCause)
    else g
  | _ => g

/-- The Black Gate: check most life as the ability resolves, then those
creatures (including later ones) cannot block the target this turn. -/
def applyBlackGateUnblockable (g : Game) (attackerId : ObjectId)
    (chosen : PlayerId) : Game :=
  if !(g.playersWithMostLife).contains chosen then
    g.logMsg "The chosen player does not have the most life. The ability does nothing."
  else
    match g.findObject? attackerId with
    | none => g.logMsg "The target is no longer legal"
    | some o =>
      if !o.isOnBattlefield then
        g.logMsg "The target is no longer legal"
      else
        let (g, effCause) : Game × EventCause :=
          match g.currentResolvingContext? with
          | some (src, ctrl) => g.allocDelayedCause ctrl src
          | none => (g, .gameRule .continuousEffect)
        let g := g.createEffect (.cantBeBlockedByPlayerUntilEot attackerId chosen) (cause := some effCause)
        g.logMsg
          s!"{g.name o} can't be blocked by creatures {(g.player chosen).name} controls this turn"

/-- Record and apply the creation of multiple continuous effects in order (CR 611),
reconciling control transitions once across the entire batch. -/
def createEffects (g : Game) (effs : Array ContinuousEffect)
    (cause : Option EventCause := none) : Game :=
  if effs.isEmpty then g
  else
    let batchCause? := (g.currentBatch.map Prod.snd).join
    let (g, cause) : Game × Option EventCause :=
      match cause, batchCause?, g.currentResolvingContext? with
      | none, some (.oneShotEffect (some bid) bsrc bctrl), _ =>
        (g, some (.oneShotEffect (some bid) bsrc bctrl))
      | none, some (.oneShotEffect none bsrc bctrl), _ =>
        let (c', bumpId?, _) := g.resolveCauseInBatch batchCause? (.oneShotEffect none bsrc bctrl)
        match bumpId? with
        | some cid => (g.change (.nextEffectId (max g.nextEffectId (cid.raw + 1))), some c')
        | none => (g, some c')
      | none, some bc, _ =>
        (g, some bc)
      | none, none, some (src, ctrl) =>
        let (g, c) := g.allocDelayedCause ctrl src
        (g, some c)
      | some (.oneShotEffect none src ctrl), _, _ =>
        let (c', bumpId?, _) := g.resolveCauseInBatch batchCause? (.oneShotEffect none src ctrl)
        match bumpId? with
        | some cid => (g.change (.nextEffectId (max g.nextEffectId (cid.raw + 1))), some c')
        | none => (g, some c')
      | _, _, _ => (g, cause)
    let needsReconcile := effs.any fun
      | .layered _ (.control _) _ | .layered _ (.copy _) _ => true
      | _ => false
    let applyAll (g : Game) : Game :=
      let pre := g
      let g := effs.foldl (fun acc e => acc.createEffect e (cause := cause) (reconcileControl := false)) g
      if needsReconcile then
        let recCause := cause.getD (.gameRule .continuousEffect)
        reconcileControlAfterTransition pre g (cause := some recCause)
      else g
    if effs.size > 1 then (g.withBatchCore cause applyAll).flushQueuedLinkedExileFwd
    else (applyAll g).flushQueuedLinkedExileFwd

/-- Record and apply the expiration of the earliest active continuous effect
equal to `eff` (CR 611). When no such effect is active, nothing is recorded
and nothing is rolled back. -/
def expireEffect (g : Game) (eff : ContinuousEffect)
    (cause : Option EventCause := none) : Game :=
  match g.activeEffects.find? (fun (_, e) => e == eff) with
  | some (eid, _) => g.expireEffectById eid (cause := cause)
  | none => g

/-- Record and apply the expiration of every active continuous effect matching
`pred`, each under its own `EffectId` (CR 611). -/
def expireMatching (g : Game) (pred : ContinuousEffect → Bool)
    (cause : Option EventCause := none) (reconcileControl : Bool := true)
    (preState? : Option Game := none) (suppressEmblemLog : Bool := false)
    (suppressReturnLog : Bool := false) (skipLogIds : Array ObjectId := #[]) : Game :=
  let pre := preState?.getD g
  let matching := g.activeEffects.filter (fun (_, e) => pred e)
  if matching.isEmpty then g
  else
    let run (g0 : Game) : Game :=
      matching.foldl (fun acc (eid, _) =>
        acc.expireEffectById eid (cause := cause) (reconcileControl := reconcileControl)
          (preState? := some pre) (suppressEmblemLog := suppressEmblemLog)
          (suppressReturnLog := suppressReturnLog) (skipLogIds := skipLogIds)) g0
    if matching.size > 1 && g.currentBatch.isNone then
      g.withBatchCore cause run
    else
      run g

/-- Record and apply the expiration of every active continuous effect equal to
`eff`, e.g. when their shared duration ends (CR 611). -/
def expireAll (g : Game) (eff : ContinuousEffect)
    (cause : Option EventCause := none) : Game :=
  g.expireMatching (· == eff) (cause := cause)

/-- Synchronize an impending permanent's `.notACreature` continuous effect with
its time counters after an object or status change (CR 702.176, ruling 970c):
as long as a permanent cast for its impending cost has a time counter on it, it
isn't a creature; when it has no time counters, that effect ends, and if time
counters are later put or moved onto it, a new `.notACreature` effect is
created. -/
def syncImpendingNotACreature (g : Game) (id : ObjectId)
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
        g.expireAll (.notACreature id) (cause := effCause)
      else g
    else if g.loggedCastForImpending id && !g.notACreature o then
      g.createEffect (.notACreature id) (cause := effCause)
    else g

/-- Add and process an `ObjectChange` for `id`. -/
def changeObject (g : Game) (id : ObjectId) (c : ObjectChange) : Game :=
  (g.change (.object id c)).syncImpendingNotACreature id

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
def expireEffectSet (g : Game)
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
          g.restoreCopiesWhere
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
            acc.expireEffectById eid (cause := embCause) (reconcileControl := false)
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
            acc.expireEffectById eid (cause := opts.cause) (reconcileControl := false)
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
          acc.expireEffectById eid (cause := opts.cause) (reconcileControl := false)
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
            acc.expireEffectById eid (cause := opts.cause) (reconcileControl := false)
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
                        if (acc.player q).leftTheGame then acc
                        else acc.logMsg s!"{objName} returns to {(acc.player q).name}'s control"
                      | none => acc
                    else if (acc.player p).leftTheGame then acc
                    else acc.logMsg s!"{objName} returns to {(acc.player p).name}'s control") g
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
                        s!"{acc.name cur} reverts to {(acc.player (curCtrl.getD cur.owner)).name}'s control"
                    else if !entry.hadControlEffect then acc
                    else
                      let dest := (cur.defaultController.orElse (fun _ => cur.controller)).getD cur.owner
                      if (acc.player dest).leftTheGame then acc
                      else acc.logMsg s!"{acc.name cur} reverts to {(acc.player dest).name}'s control") g
      let shouldReconcile :=
        opts.reconcileControl &&
          (opts.reconcileIfEmpty || !ctrlEids.isEmpty || hadEmbControl ||
            !embEntries.isEmpty || expiredAnyCopy || !activeCtrlEids.isEmpty)
      if !shouldReconcile then g
      else
        let combatCause :=
          some (g.resolveOptionalCause opts.cause (defaultCause := opts.defaultCause))
        reconcileControlWithSnapshot preCtrls g
          (cause := opts.cause)
          (includePhasedOut := opts.includePhasedOut)
          (extraSkipIds := effSkipIds)
          (suppressInteractive := opts.suppressInteractive)
          (combatCause? := combatCause)
  let gOut :=
    if opts.openBatch && !hadOpenBatch then
      g.withBatchCore opts.cause run (suppressInteractive := opts.suppressInteractive)
    else run g
  if !hadOpenBatch && opts.flushLinkedExile then
    gOut.flushQueuedLinkedExileFwd (suppressInteractive := opts.suppressInteractive)
  else gOut

/-- Expire every until-end-of-turn continuous effect on `o`, each under its
own `EffectId` (CR 514.2). -/
def expireObjectUntilEotEffects (g : Game) (o : GameObject) : Game :=
  g.expireMatching (fun e => effectEndsAtCleanup e && effectObject? e == some o.id)
    (cause := some (.turnBased .cleanupClear))

/-- Expire every active continuous effect on `o` when `o` leaves its zone or
ceases to exist (CR 400.7, CR 611), each under its own `EffectId`. -/
def expireEffectsOnLeavingObject (g : Game) (o : GameObject)
    (cause : Option EventCause := some (.gameRule .leavingZone))
    (reconcileControl : Bool := true)
    (preState? : Option Game := none) (suppressEmblemLog : Bool := false)
    (suppressReturnLog : Bool := false) (skipLogIds : Array ObjectId := #[])
    (coLeavingIds : Array ObjectId := #[]) : Game :=
  g.expireMatching (fun e => g.effectExpiresWithLeavingObj o.id o.zone coLeavingIds e)
    (cause := cause) (reconcileControl := reconcileControl)
    (preState? := preState?) (suppressEmblemLog := suppressEmblemLog)
    (suppressReturnLog := suppressReturnLog) (skipLogIds := skipLogIds)

/-- Route `.whileInZone old.id old.zone` (and optionally `.whileSource* old.id`
when `includeWhileSource` is true, plus transitive command emblems and
multi-target/scoped `.control`) `.copy` and `.control` expirations through
`expireEffectSet` (CR 114.5 / 400.7 / 611.2 / 613.7 / 707.2). -/
def expireLeavingObjectEffectsWithLogs (g : Game) (old : GameObject)
    (cause : Option EventCause := some (.gameRule .leavingZone))
    (preState? : Option Game := none) (suppressEmblemLog : Bool := false)
    (suppressReturnLog : Bool := false) (skipLogIds : Array ObjectId := #[])
    (coLeavingIds : Array ObjectId := #[])
    (includeWhileSource : Bool := false) : Game :=
  let pre := preState?.getD g
  let matchesWhileSrc (d : EffectDuration) : Bool :=
    includeWhileSource && old.zone == .battlefield &&
      match d with
      | .whileSourceOnBattlefield src | .whileTapped src | .untilSourceLeaves src | .whileSourceHasCounter src _ =>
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
  g.expireEffectSet pred {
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

/-- Restore copy effects that last until `p`'s next turn (or also
`.untilEndOfNextTurnOf p` — and any dead teammate `q` when `p`'s entire shared
team has left/lost — when `departed` is true under CR 800.4m / 805.2). -/
def restoreCopiesUntilNextTurn (g : Game) (p : PlayerId) (departed : Bool := false)
    (reconcileControl : Bool := true)
    (skipLogIds : Array ObjectId := #[]) : Game :=
  g.restoreCopiesWhere (fun acc _ _ d =>
    let deadTeamTeammate (q : PlayerId) : Bool :=
      departed && !(acc.teamMembers p).any acc.stillInGame && acc.areTeammates q p
    match d with
    | .untilNextTurnOf q =>
      q == p || (!departed && acc.areTeammates q p) || deadTeamTeammate q
    | .untilEndOfNextTurnOf q =>
      departed && (q == p || deadTeamTeammate q)
    | _ => false)
    (cause := some (.turnBased .expireAtStepBegin))
    (reconcileControl := reconcileControl)
    (skipLogIds := skipLogIds)

/-- End the control-changing effects that last until `srcId` leaves, each under
its own `EffectId` (Super Hero Civil War; MSH 143). Other control-changing
effects on the same permanent keep applying (CR 613.7). -/
def restoreControlUntilSourceLeaves (g : Game) (srcId : ObjectId)
    (cause : Option EventCause := some (.gameRule .leavingZone))
    (preState? : Option Game := none)
    (reconcileControl : Bool := true)
    (suppressReturnLog : Bool := false)
    (skipLogIds : Array ObjectId := #[])
    (extraSingleTargets : Array (ObjectId × GameObject) := #[])
    (forceReconcile : Bool := false) : Game :=
  let pred (_ : Game) (_ : EffectId) (e : ContinuousEffect) : Bool :=
    match e with
    | .layered _ (.control _) (.whileSourceOnBattlefield s)
    | .layered _ (.control _) (.whileTapped s)
    | .layered _ (.control _) (.untilSourceLeaves s)
    | .layered _ (.control _) (.whileSourceHasCounter s _) => s == srcId
    | _ => false
  g.expireEffectSet pred {
    cause := cause
    defaultCause := .gameRule .leavingZone
    preState? := preState?
    extraSkipIds := skipLogIds
    computeCoDeparting := reconcileControl
    includePhasedOut := false
    openBatch := false
    reconcileControl := reconcileControl
    reconcileIfEmpty := forceReconcile
    flushLinkedExile := false
    controlLogStyle := if suppressReturnLog then .none else .returnsTo
    extraReturnTargets := extraSingleTargets
    expireCopy := false
    expireEmblems := false
    expireRemaining := false
  }

/-- Expire continuous effects whose duration is `.whileTapped srcId` (when `srcId` untaps, CR 611.2b). -/
def expireWhileTappedEffects (g : Game) (srcId : ObjectId)
    (cause : Option EventCause := some (.gameRule .leavingZone)) : Game :=
  let matchingEids :=
    g.activeEffects.foldl (fun acc (eid, e) =>
      match e.duration with
      | .whileTapped s => if s == srcId then acc.push eid else acc
      | _ => acc) (#[] : Array EffectId)
  matchingEids.foldl (fun acc eid => acc.expireEffectById eid (cause := cause)) g

/-- Expire all continuous effects that last for as long as `srcId` remains on
the battlefield or until `srcId` leaves the battlefield (CR 611.2a / 611.2b),
each under its own `EffectId`. -/
def expireWhileSourceEffects (g : Game) (srcId : ObjectId)
    (cause : Option EventCause := some (.gameRule .leavingZone))
    (preState? : Option Game := none)
    (reconcileControl : Bool := true)
    (suppressReturnLog : Bool := false)
    (skipLogIds : Array ObjectId := #[])
    (suppressEmblemLog : Bool := false) : Game :=
  let pred (_ : Game) (_ : EffectId) (e : ContinuousEffect) : Bool :=
    match e.duration with
    | .whileSourceOnBattlefield src | .whileTapped src | .untilSourceLeaves src | .whileSourceHasCounter src _ =>
      src == srcId
    | _ => false
  g.expireEffectSet pred {
    cause := cause
    defaultCause := .gameRule .leavingZone
    preState? := preState?
    seedDepartingIds := #[srcId]
    extraSkipIds := skipLogIds
    computeCoDeparting := true
    includePhasedOut := false
    openBatch := true
    reconcileControl := reconcileControl
    flushLinkedExile := false
    suppressEmblemLog := suppressEmblemLog
    controlLogStyle := if suppressReturnLog then .none else .returnsTo
  }

/-- Cease every command-zone object referenced by an active `.gameRule (.commandEmblem id) d`
matching `pred eid d` (plus transitive child emblems), recording `ceasedToExist` for all
ending emblems before expiring their leaving effects simultaneously so stacked `.copy`
effects across sibling emblems collapse into a single copy-end log (CR 114.5 / 611.2a). -/
def ceaseEndingCommandEmblemsWhere (g : Game) (pred : EffectId → EffectDuration → Bool)
    (cause : Option EventCause := none) (reconcileControl : Bool := false)
    (preState? : Option Game := none)
    (skipLogIds : Array ObjectId := #[]) : Game :=
  g.expireEffectSet
    (fun _ eid e =>
      match e with
      | .gameRule (.commandEmblem _) d => pred eid d
      | _ => false)
    { cause := cause
      defaultCause := .gameRule .leavingZone
      preState? := preState?
      extraSkipIds := skipLogIds
      computeCoDeparting := true
      includePhasedOut := false
      openBatch := false
      reconcileControl := reconcileControl
      flushLinkedExile := false
      controlLogStyle := .none
      expireCopy := false
      expireControl := false
      expireRemaining := false }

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
    (suppressInteractive : Bool := false) : Game :=
  g.expireEffectSet (fun _ eid _ => eids.contains eid) {
    cause := cause
    preState? := preState?
    extraSkipIds := extraSkipIds
    computeCoDeparting := false
    includePhasedOut := true
    openBatch := false
    reconcileControl := true
    reconcileIfEmpty := true
    flushLinkedExile := true
    suppressInteractive := suppressInteractive
    controlLogStyle := .revertsTo
    preExpireHook? := some (fun g0 _ _ => preExpire g0)
    expireCopy := false
    expireEmblems := false
    expireRemaining := false
  }

/-- Last player-controlling effect wins (MSH 259). The controlled player
remains the active player on their turn (MSH 300) and still controls their
permanents (MSH 358). `onNextTurn` makes the control start on the controlled
player's next turn they actually take. -/
def setPlayerControl (g : Game) (you them : PlayerId) (onNextTurn : Bool := false) : Game :=
  if !g.stillInGame you || !g.stillInGame them then g
  else
    let g :=
      g.createEffect (.playerControl you them onNextTurn)
        |>.logMsg
          s!"{(g.player you).name} controls {(g.player them).name} during their next turn"
    match g.players.find? (fun pl => g.areTeammates them pl.id) with
    | some mate =>
      if mate.id == you then g
      else
        g.logMsg
          s!"{(g.player you).name} also controls {mate.name} (Two-Headed Giant team)"
    | none => g

/-- Format and append the post-replacement log message for putting `k` counters
of `kind` onto `o` (now at `after` total counters of `kind`). -/
def logPutCounters (g : Game) (o : GameObject) (kind : CounterKind)
    (k : Nat) (after : Nat) (logKind : PutCounterLog) : Game :=
  if k == 0 then g
  else
    let cName := kind.oracleName
    let oName := g.name o
    match logKind with
    | .isPutOn =>
      let art := if indefinite cName == "an" then "An" else "A"
      let phrase :=
        if k == 1 then s!"{art} {cName} counter is put"
        else s!"{k} {cName} counters are put"
      g.logMsg s!"{phrase} on {oName}"
    | .gets =>
      g.logMsg s!"{oName} gets {kind.countersPhrase k}"
    | .getsWithTotal =>
      g.logMsg s!"{oName} gets {kind.countersPhrase k} ({after})"
    | .getsCount =>
      g.logMsg s!"{oName} gets {k} {cName} counter(s)"
    | .countArePutOn =>
      g.logMsg s!"{k} {cName} counter(s) are put on {oName}"
    | .playerPutsOn player =>
      let pName := (g.player player).name
      g.logMsg s!"{pName} puts {kind.countersPhrase k} on {oName}"
    | .received =>
      g.logMsg s!"{oName} received {kind.countersPhrase k}"
    | .entersWith =>
      g.logMsg s!"{oName} enters with {kind.countersPhrase k}"

/-- Record putting `n'` counters of `kind` onto `o`, syncing impending
non-creature effects and reconciling while-source-has-counter control/copy
effects when transitioning from 0 counters. -/
def recordCounterPutAndReconcile (g : Game) (o : GameObject) (kind : CounterKind)
    (n' : Nat) (putter : Option PlayerId) (finalCause : EventCause) : Game :=
  let pre := g
  let wasZeroOnBf := o.isOnBattlefield && o.status.counterCount kind == 0
  let hasWhileCounterCtrlOrCopy :=
    wasZeroOnBf &&
      g.activeEffects.any (fun (_, e) =>
        match e with
        | .layered _ (.control _) (.whileSourceHasCounter s k)
        | .layered _ (.copy _) (.whileSourceHasCounter s k) => s == o.id && k == kind
        | _ => false)
  let g := g.record (GameEvent.counters g.turnNumber putter (g.snapshot o) kind n'
    (cause := finalCause))
  let g :=
    if kind == .time then g.syncImpendingNotACreature o.id (cause := some finalCause) else g
  if hasWhileCounterCtrlOrCopy then
    reconcileControlAfterTransition pre g (cause := some finalCause)
  else g

/-- Unified CR 122.1 / 616.1 counter-putting pipeline shared by `recordPutCounters`,
`putCountersDeferredLog`, `addPlusOnePlusOneTo`, `addCounters`, and `addLoreCounters`. -/
def putCountersCore (g : Game) (id : ObjectId) (kind : CounterKind) (n : Nat)
    (byPlayer : Option PlayerId := none) (cause : Option EventCause := none)
    (log? : Option PutCounterLog := none) (entersWith : Bool := false)
    (requireSaga : Bool := false) : Game :=
  if n == 0 then g
  else if g.sbaPaused then
    g.chainWork (.putCounters id kind n byPlayer cause log? entersWith requireSaga)
  else
    match g.findObject? id with
    | none => g
    | some o =>
      if requireSaga && (!o.isOnBattlefield || !g.hasSubtype o .saga || (g.controllerOf o).isNone) then g
      else
        let putter :=
          if requireSaga then g.controllerOf o
          else if entersWith then byPlayer.orElse (fun _ => g.controllerOf o)
          else byPlayer.orElse (fun _ => g.counterPutter (g.controllerOf o))
        let effCause :=
          if requireSaga then some (cause.getD (.turnBased .sagaLoreOnMain)) else cause
        let (n', applied, cause', choice?, _) :=
          if requireSaga && o.status.phasedOut then (0, #[], effCause, none, #[])
          else
            g.replaceCountersPutChoice o kind n (putter := putter)
              (entersWith := entersWith) (cause := effCause)
        match choice? with
        | some (chooser, choices) =>
          g.promptChooseReplacement chooser choices
            (.putCounters id kind n byPlayer cause log? entersWith requireSaga)
        | none =>
          let g := g.consumeReplacementOrder applied
          if n' == 0 then g
          else
            let finalCause := g.resolveOptionalCause cause' (fallbackCtrl := putter)
            let g :=
              if entersWith then g
              else g.recordCounterPutAndReconcile o kind n' putter finalCause
            match log? with
            | none => g
            | some logKind =>
              let postObj := (g.findObject? id).getD o
              let after :=
                match g.findObject? id with
                | some cur => cur.status.counterCount kind
                | none => o.status.counterCount kind + n'
              g.logPutCounters postObj kind n' after logKind

/-- Record putting `n` counters of `kind` on `id` via `PermanentEvent.counters`
(CR 122.1). Does nothing when `n == 0`. -/
def recordPutCounters (g : Game) (id : ObjectId) (kind : CounterKind) (n : Nat)
    (byPlayer : Option PlayerId := none) (cause : Option EventCause := none) : Game :=
  g.putCountersCore id kind n (byPlayer := byPlayer) (cause := cause)

/-- Put all non-+1/+1 counters from `«from»` (with `extra` added to each
non-zero counter kind) onto `id`, emitting one `PermanentEvent.counters` put
per non-zero counter kind in a single batch (CR 122.1). -/
def putCountersExceptPlusOne (g : Game) (id : ObjectId) («from» : Status)
    (extra : Nat := 0) (byPlayer : Option PlayerId := none)
    (cause : Option EventCause := none) : Game :=
  let bag := «from».toCounterBag.filter (fun (k, n) => k != .plusOnePlusOne && n > 0)
  if bag.isEmpty then g
  else
    (g.withBatchCore cause fun g =>
      bag.foldl (fun g (kind, cnt) =>
        g.recordPutCounters id kind (cnt + extra) (byPlayer := byPlayer) (cause := cause)) g
    ).flushQueuedLinkedExileFwd

end Game
end Mtg.Engine
