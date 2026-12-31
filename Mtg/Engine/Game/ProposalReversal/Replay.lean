import Mtg.Engine.Game.ProposalReversal.Remap
import Mtg.Engine.Game.ProposalReversal.ControlCleanup

/-!
# CR 734.1 Kept-Stream Replay (`Game.ProposalReversal.Replay`)

`deliverRandomObject`, `replayKeptStreamStepEvent`, and `replayKeptStreamCore`
replaying kept mana-ability and non-proposal events after illegal-proposal rewind.
-/

namespace Mtg.Engine
namespace Game

/-- Deliver a randomly chosen object `chosenId?` (`some id` when selected, `none` when all
candidates vanished) into a pending `AfterRandom.chooseRandomTriggerTarget` or the topmost
`TaskFrame.interp` waiting on `InterpCont.afterRandomObject`. -/
def deliverRandomObject (g : Game) (chosenId? : Option ObjectId) : Game :=
  match g.afterRandom with
  | .chooseRandomTriggerTarget p tid none =>
    g.change (.afterRandom (.chooseRandomTriggerTarget p tid chosenId?))
  | _ => Id.run do
    let mut i := g.tasks.size
    while i > 0 do
      i := i - 1
      if hi : i < g.tasks.size then
        if let .interp st := g.tasks[i]'hi then
          if let some (.afterRandomObject act _) := st.stack.back? then
            let st' := { st with stack := st.stack.pop.push (.afterRandomObject act chosenId?) }
            return g.change (.setTasks (g.tasks.set i (.interp st') hi))
    return g

private abbrev ReplayStepState :=
  Game × Array (ObjectId × ObjectId) × Array (EffectId × EffectId) × Array ObjectId

private def replayIsLibZone : Zone → Bool
  | .library _ => true
  | _ => false

private def replayInLibraryObjs (objs : Array GameObject) (cid : ObjectId) : Bool :=
  (objs.find? (·.id == cid)).any (fun o => replayIsLibZone o.zone)

private def replayEffObjId? : ContinuousEffectSpec → Option ObjectId
  | .layered (.objects #[id]) _ _ => some id
  | .permission _ (.playFromExile id _) _
  | .permission _ (.flashback id _) _
  | .permission _ (.harmonize id) _
  | .permission _ (.colorlessGrant id _) _ => some id
  | .gameRule (.cantUntap id _) _
  | .gameRule (.cantBeBlockedByPlayer id _) _
  | .gameRule (.cantBeBlockedExceptByHaste id) _
  | .gameRule (.cantBlock id) _
  | .gameRule (.cantAttack id) _
  | .gameRule (.detained id) _
  | .gameRule (.mergedPermanent id) _
  | .gameRule (.cantActivateAbilitiesOf id _) _
  | .gameRule (.uncounterable id) _
  | .gameRule (.commandEmblem id) _
  | .gameRule (.cardRevealedInHand id) _ => some id
  | .replacement r _ => r.id.object
  | .prevention p _ => p.id.object
  | _ => none

@[noinline] private def cleanupRemappedLeavingId (origId : ObjectId) (cause : EventCause)
    (g0 : Game) : Game :=
  let g0 := g0.objects.foldl (fun acc a =>
    if a.attachedTo == some origId then
      acc.record (GameEvent.unattached acc.turnNumber (acc.snapshot a) origId
        (cause := .gameRule .unattachOnHostLeave))
    else acc) g0
  let (g0, prepCopyId?) : Game × Option ObjectId :=
    match g0.preparedCopyOf? origId with
    | some c =>
      let g1 := g0.record (GameEvent.ceasedToExist g0.turnNumber (g0.snapshot c)
        (cause := .stateBased .copyOutsideStackOrBf))
      (g1, some c.id)
    | none => (g0, none)
  g0.activeEffects.foldl (fun acc (eid, eff) =>
    let tied :=
      replayEffObjId? eff == some origId ||
        (prepCopyId?.isSome && replayEffObjId? eff == prepCopyId?) ||
        (match eff.duration with
         | .whileInZone wid _
         | .untilLeaveHandOrNonUpkeep wid
         | .whileSourceOnBattlefield wid
         | .whileTapped wid
         | .whileAttached wid _
         | .untilSourceLeaves wid
         | .whileSourceHasCounter wid _
         | .whileControlledBy wid _ => wid == origId
         | _ => false) ||
        (match eff with
         | .gameRule (.cantUntap _ src) _ => src == origId
         | .permission _ (.playFromExile _ perm) _ => perm.prepareSource == some origId
         | .layered (.objects ids) _ _ =>
           ids.contains origId && ids.all (fun id => id == origId || (acc.findObject? id).isNone)
         | _ => false)
    if tied then acc.record (GameEvent.effectExpired acc.turnNumber eid eff (cause := cause))
    else acc) g0

private def replayRoWith (revMap lm : Array (ObjectId × ObjectId)) (g0 : Game)
    (oid : ObjectId) : ObjectId :=
  let r1 := resolveProposalRevId revMap oid
  let r2 := resolveProposalRevId lm r1
  if r1 != oid then
    let f := g0.followMoved r2
    if f != r2 && (g0.findObject? f).isSome then f else r2
  else r2

private def replayMintObjId (revMap : Array (ObjectId × ObjectId)) (gCur : Game)
    (lm : Array (ObjectId × ObjectId)) (oid : ObjectId) :
    ObjectId × Array (ObjectId × ObjectId) :=
  if oid.raw < gCur.nextObjectId || (gCur.findObjectIdx? oid).isSome then
    let freshId : ObjectId := ⟨gCur.nextObjectId⟩
    let r1 := resolveProposalRevId revMap oid
    (freshId, if freshId == oid then lm else lm.push (r1, freshId))
  else
    (oid, lm)

private def ensurePostCkptEffId (minPostCkptEffId : Nat) (g0 : Game)
    (effRev : Array (EffectId × EffectId)) (rawEid : EffectId) :
    EffectId × Array (EffectId × EffectId) :=
  if rawEid.raw < minPostCkptEffId then
    (resolveProposalEffId effRev rawEid, effRev)
  else
    match effRev.findSomeRev? (fun (src, dst) => if src == rawEid then some dst else none) with
    | some dst => (dst, effRev)
    | none =>
      let minFree := effRev.foldl (fun acc (_, dst) => max acc (dst.raw + 1)) g0.nextEffectId
      let actualEid : EffectId :=
        if rawEid.raw < minFree || g0.activeEffects.any (·.1 == rawEid) then
          ⟨minFree⟩
        else rawEid
      (actualEid, effRev.push (rawEid, actualEid))

private def ensureRulesCause (minPostCkptEffId : Nat) (ro : ObjectId → ObjectId) (g0 : Game)
    (effRev : Array (EffectId × EffectId)) :
    EventCause → EventCause × Array (EffectId × EffectId)
  | .costPayment k p fo => (.costPayment k p (fo.map ro), effRev)
  | .oneShotEffect (some rawEid) src ctrl =>
    let (actualEid, effRev1) := ensurePostCkptEffId minPostCkptEffId g0 effRev rawEid
    (.oneShotEffect (some actualEid) (src.map ro) ctrl, effRev1)
  | .oneShotEffect none src ctrl => (.oneShotEffect none (src.map ro) ctrl, effRev)
  | .replaced rep orig =>
    let (orig', effRev1) := ensureRulesCause minPostCkptEffId ro g0 effRev orig
    (.replaced (remapProposalRepId ro rep) orig', effRev1)
  | c => (c, effRev)

private def ensurePayloadCause (minPostCkptEffId : Nat) (ro : ObjectId → ObjectId) (g0 : Game)
    (effRev : Array (EffectId × EffectId)) :
    EventCause → Game × EventCause × Array (EffectId × EffectId)
  | .costPayment k p fo => (g0, .costPayment k p (fo.map ro), effRev)
  | .oneShotEffect (some rawEid) src ctrl =>
    let (actualEid, effRev1) := ensurePostCkptEffId minPostCkptEffId g0 effRev rawEid
    let g1 :=
      if actualEid.raw >= g0.nextEffectId then
        g0.record (.engine g0.turnNumber (.nextEffectId (actualEid.raw + 1)))
      else g0
    (g1, .oneShotEffect (some actualEid) (src.map ro) ctrl, effRev1)
  | .oneShotEffect none src ctrl => (g0, .oneShotEffect none (src.map ro) ctrl, effRev)
  | .replaced rep orig =>
    let (g1, orig', effRev1) := ensurePayloadCause minPostCkptEffId ro g0 effRev orig
    (g1, .replaced (remapProposalRepId ro rep) orig', effRev1)
  | c => (g0, c, effRev)

@[noinline] private def ensureStackEntry (minPostCkptEffId : Nat) (ro : ObjectId → ObjectId)
    (g0 : Game) (effRev : Array (EffectId × EffectId)) (se : StackEntry) :
    Game × StackEntry × Array (EffectId × EffectId) :=
  let (g1, dt', effRev1) :=
    match se.delayedTrigger with
    | some (k, c) =>
      let (g', c', e') := ensurePayloadCause minPostCkptEffId ro g0 effRev c
      (g', some (remapProposalDelayedKind ro k, c'), e')
    | none => (g0, none, effRev)
  (g1,
    { se with
      objectId := ro se.objectId
      targets := se.targets.map (remapProposalTarget ro)
      delayedTrigger := dt'
      delayedStepEnv := se.delayedStepEnv.map (fun (vid, o) => (vid, remapProposalStepOutcome ro o)) },
    effRev1)

@[noinline] private def ensureStackTriggerSpec (minPostCkptEffId : Nat) (ro : ObjectId → ObjectId)
    (g0 : Game) (effRev : Array (EffectId × EffectId)) (sp : StackTriggerSpec) :
    Game × StackTriggerSpec × Array (EffectId × EffectId) :=
  let (g1, dt', effRev1) :=
    match sp.delayedTrigger with
    | some (k, c) =>
      let (g', c', e') := ensurePayloadCause minPostCkptEffId ro g0 effRev c
      (g', some (remapProposalDelayedKind ro k, c'), e')
    | none => (g0, none, effRev)
  (g1,
    { sp with
      sourceId := sp.sourceId.map ro
      delayedTrigger := dt'
      delayedStepEnv := sp.delayedStepEnv.map (fun (vid, o) => (vid, remapProposalStepOutcome ro o))
      triggerCauseId := sp.triggerCauseId.map ro
      triggerCauseIds := sp.triggerCauseIds.map ro
      triggerCauseStatus := sp.triggerCauseStatus.map (remapProposalStatus ro) },
    effRev1)

@[noinline] private def ensureDelayedTrigger (minPostCkptEffId : Nat) (ro : ObjectId → ObjectId)
    (g0 : Game) (effRev : Array (EffectId × EffectId)) (dt : DelayedTrigger) :
    Game × DelayedTrigger × Array (EffectId × EffectId) :=
  let (g1, c', effRev1) := ensurePayloadCause minPostCkptEffId ro g0 effRev dt.cause
  (g1,
    { dt with
      source := dt.source.map (remapProposalGameObj ro)
      kind := remapProposalDelayedKind ro dt.kind
      cause := c'
      stepEnv := dt.stepEnv.map (fun (vid, o) => (vid, remapProposalStepOutcome ro o)) },
    effRev1)

@[noinline] private def ensureContinuationChange (minPostCkptEffId : Nat)
    (ro : ObjectId → ObjectId) (re : EffectId → EffectId)
    (g0 : Game) (effRev : Array (EffectId × EffectId)) :
    ContinuationChange → Game × ContinuationChange × Array (EffectId × EffectId)
  | .stagedAttackTokenBatches v => Id.run do
    let mut gCur := g0
    let mut eCur := effRev
    let mut out := #[]
    for b in v do
      let (g1, c', e1) :=
        match b.cause with
        | some c =>
          let (g', c1, e') := ensurePayloadCause minPostCkptEffId ro gCur eCur c
          (g', some c1, e')
        | none => (gCur, none, eCur)
      gCur := g1
      eCur := e1
      out := out.push
        { b with
          attackingTarget := b.attackingTarget.map (remapProposalAttackTarget ro)
          attachToHost := b.attachToHost.map ro
          cause := c' }
    return (gCur, .stagedAttackTokenBatches out, eCur)
  | .stashedCause (some c) =>
    let (g1, c', effRev1) := ensurePayloadCause minPostCkptEffId ro g0 effRev c
    (g1, .stashedCause (some c'), effRev1)
  | .resolutionFinish (some (.spell se snap fg)) =>
    let (g1, se', effRev1) := ensureStackEntry minPostCkptEffId ro g0 effRev se
    (g1, .resolutionFinish (some (.spell se' (remapProposalEventObj ro snap) fg)), effRev1)
  | .pendingResolvedEvent (some (eo, p, c)) =>
    let (g1, c', effRev1) := ensurePayloadCause minPostCkptEffId ro g0 effRev c
    (g1, .pendingResolvedEvent (some (remapProposalEventObj ro eo, p, c')), effRev1)
  | cc => (g0, remapProposalContinuationChange ro re cc, effRev)

@[noinline] private def queueUnreturnedLinked
    (fullKeptStream : Array (Bool × CheckpointReplayEvent))
    (revMap curLiveMap : Array (ObjectId × ObjectId)) (evBatch : Option BatchId)
    (before : EventObject) (fromZ toZ : Zone) (rawSourceOnBattlefield : Bool)
    (g0 : Game) : Game :=
  if fromZ != .battlefield || toZ == .battlefield then g0
  else
    match before.id.bind g0.findObject? with
    | none => g0
    | some old =>
      let roCur := replayRoWith revMap curLiveMap g0
      let unret :=
        old.linkedExile.filter fun lid =>
          (g0.findObject? lid).any (·.zone == .exile) &&
            !fullKeptStream.any fun (_, kev) =>
              match kev with
              | .rules _ (.zone (.moved lb _ .exile ..)) _ _ =>
                lb.id.map roCur == some lid
              | .rules _ (.zone (.ceasedToExist lo)) _ kb =>
                (kb == evBatch ||
                  (rawSourceOnBattlefield && lo.zone == .exile && lo.id == some lid)) &&
                  lo.id.map roCur == some lid
              | _ => false
      if unret.isEmpty then g0 else g0.change (.queueLinkedExile unret)

@[noinline] private def replayKeptEngineEvent
    (fullKeptStream : Array (Bool × CheckpointReplayEvent))
    (revMap : Array (ObjectId × ObjectId)) (minPostCkptEffId : Nat)
    (effectiveOrigNextEffs : Array Nat) (fullIdx : Nat) (fromAction : Bool)
    (st : ReplayStepState) (t : Nat) (ec : ReplayableEngineChange) (ev : CheckpointReplayEvent) :
    ReplayStepState :=
  let (gCur, liveMap, effRev, matIds) := st
  let ro := replayRoWith revMap liveMap gCur
  let re := resolveProposalEffId effRev
  match ec with
  | .materializeObject obj libPos isInitial =>
    let objDeparted :=
      obj.zone != .ante &&
        ((gCur.findPlayer? obj.owner).any (·.leftTheGame) ||
          ((obj.zone == .stack || obj.zone == .battlefield) &&
            obj.controller.any (fun c => (gCur.findPlayer? c).any (·.leftTheGame))))
    if objDeparted then st
    else
      let matIds' := if matIds.contains obj.id then matIds else matIds.push obj.id
      let objNoId := remapProposalGameObjNoId ro obj
      let (freshId, liveMap') := replayMintObjId revMap gCur liveMap obj.id
      let obj' := { objNoId with id := freshId }
      (gCur.record (.engine t (.materializeObject obj' libPos isInitial)), liveMap', effRev, matIds')
  | .queuePfeCheck oid =>
    let handledInStream :=
      fullKeptStream.any fun (_, kev) =>
        match kev with
        | .engine _ (.logPlayFromExileExpired loid _) _ => loid == oid
        | .engine _ (.clearPfeCheck oids) _ => oids.contains oid
        | _ => false
    if handledInStream then st
    else (gCur.record (.engine t (.queuePfeCheck (ro oid))), liveMap, effRev, matIds)
  | .clearPfeCheck oids =>
    let remapped := (oids.map ro).filter gCur.pendingPfeCheck.contains
    if remapped.isEmpty then st
    else (gCur.record (.engine t (.clearPfeCheck remapped)), liveMap, effRev, matIds)
  | .logPlayFromExileExpired oid name =>
    (gCur.record (.engine t (.logPlayFromExileExpired (ro oid) name)), liveMap, effRev, matIds)
  | .nextEffectId v =>
    let origNext := effectiveOrigNextEffs.getD fullIdx minPostCkptEffId
    if v > origNext then
      let rawEid : EffectId := ⟨v - 1⟩
      let (actualEid, effRev1) := ensurePostCkptEffId minPostCkptEffId gCur effRev rawEid
      let nextV := max gCur.nextEffectId (actualEid.raw + 1)
      (gCur.record (.engine t (.nextEffectId nextV)), liveMap, effRev1, matIds)
    else
      let nextRulesCid? : Option EffectId := Id.run do
        for j in [fullIdx + 1 : fullKeptStream.size] do
          if let some (_, .rules _ _ nextCause _) := fullKeptStream[j]? then
            return nextCause.oneShotEffectId?
        return none
      match nextRulesCid? with
      | some cid =>
        let (actualCid, effRev1) := ensurePostCkptEffId minPostCkptEffId gCur effRev cid
        let nextV := max gCur.nextEffectId (actualCid.raw + 1)
        (gCur.record (.engine t (.nextEffectId nextV)), liveMap, effRev1, matIds)
      | none =>
        (gCur.record (.engine t (.nextEffectId (max gCur.nextEffectId v))), liveMap, effRev, matIds)
  | .removeStackEntry oid =>
    let origId := ro oid
    let gNext :=
      if gCur.stack.any (·.objectId == origId) then
        gCur.record (.engine t (.removeStackEntry origId))
      else gCur
    (gNext, liveMap, effRev, matIds)
  | .pushStack se =>
    let objId' := ro se.objectId
    if !((gCur.findObject? objId').any (·.zone == .stack) &&
        !(gCur.findPlayer? se.controller).any (·.leftTheGame)) then
      st
    else
      let (gCur1, se', effRev1) := ensureStackEntry minPostCkptEffId ro gCur effRev se
      (gCur1.record (.engine t (.pushStack se')), liveMap, effRev1, matIds)
  | .stackEntry oid sc =>
    (gCur.record (.engine t (.stackEntry (ro oid) sc)), liveMap, effRev, matIds)
  | .retargetEffect eid spec =>
    (gCur.record (.engine t (.retargetEffect (re eid) (remapProposalEffSpec ro spec))),
      liveMap, effRev, matIds)
  | .object oid oc =>
    (gCur.record (.engine t (.object (ro oid) (remapProposalObjectChange ro oc))), liveMap, effRev, matIds)
  | .continuation cc =>
    let (gCur1, cc', effRev1) := ensureContinuationChange minPostCkptEffId ro re gCur effRev cc
    (gCur1.record (.engine t (.continuation cc')), liveMap, effRev1, matIds)
  | .pendingBlockerAssignments asgns =>
    let asgns' := asgns.map (fun a =>
      { a with
        source := ro a.source
        toCreatures := a.toCreatures.map (fun (cid, d) => (ro cid, d)) })
    (gCur.record (.engine t (.pendingBlockerAssignments asgns')), liveMap, effRev, matIds)
  | .priority nextP =>
    let gNext :=
      if fromAction || (gCur.findPlayer? gCur.priority).any (·.leftTheGame) then
        let nextP' :=
          if (gCur.findPlayer? nextP).any (·.leftTheGame) && !gCur.livingPlayers.isEmpty then
            gCur.nextLiving nextP
          else nextP
        gCur.record (.engine t (.priority nextP'))
      else gCur
    (gNext, liveMap, effRev, matIds)
  | _ =>
    (gCur.record ev.toGameEvent, liveMap, effRev, matIds)

@[noinline] private def replayKeptZoneMoved
    (fullKeptStream : Array (Bool × CheckpointReplayEvent))
    (revMap : Array (ObjectId × ObjectId)) (minPostCkptEffId : Nat)
    (fromAction : Bool) (st : ReplayStepState) (t : Nat)
    (before after : EventObject) (fromZ toZ : Zone) (verb : ZoneVerb)
    (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (meldSec : Bool) (cause : EventCause) (batch : Option BatchId) :
    ReplayStepState :=
  let (gCur, liveMap, effRev, matIds) := st
  let ro := replayRoWith revMap liveMap gCur
  let beforeBase := remapProposalEventObjNoId ro before
  let (b', remapped, hasLiveOrig) :=
    if meldSec then
      match beforeBase.id with
      | some bid =>
        let origId := ro bid
        (if origId == bid then beforeBase else { beforeBase with id := some origId },
          origId != bid, true)
      | none => (beforeBase, false, true)
    else
      match beforeBase.id with
      | some bid =>
        let origId := ro bid
        let followed := gCur.followMoved origId
        let resolvedObj? :=
          (if followed != origId then gCur.findObject? followed else none).orElse
            (fun _ => gCur.findObject? origId)
        match resolvedObj? with
        | some origObj =>
          let liveId := origObj.id
          let bRemap :=
            if liveId == bid && origObj.zone == beforeBase.zone then beforeBase
            else { beforeBase with id := some liveId, zone := origObj.zone }
          (bRemap, liveId != bid, true)
        | none =>
          (if origId == bid then beforeBase else { beforeBase with id := some origId },
            origId != bid, false)
      | none => (beforeBase, false, true)
  if !fromAction && before.id.isSome && !hasLiveOrig then
    st
  else
    let destDeparted : Bool :=
      match toZ with
      | .outside _ => false
      | .library p | .hand p | .graveyard p =>
        (gCur.findPlayer? p).any (·.leftTheGame) || (gCur.findPlayer? after.owner).any (·.leftTheGame)
      | .battlefield | .stack =>
        (gCur.findPlayer? after.owner).any (·.leftTheGame) ||
          after.controller.any (fun c => (gCur.findPlayer? c).any (·.leftTheGame))
      | .exile | .command | .ante =>
        (gCur.findPlayer? after.owner).any (·.leftTheGame)
    if destDeparted then
      st
    else
      let rawSourceOnBattlefield := fromZ == .battlefield
      let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
      let afterBase := remapProposalEventObjNoId ro after
      let (after', liveMap') :=
        if after.id == before.id then
          let lm1 :=
            match before.id, b'.id with
            | some bid, some liveId =>
              let r1 := resolveProposalRevId revMap bid
              if liveId != resolveProposalRevId liveMap r1 then
                liveMap.push (r1, liveId)
              else liveMap
            | _, _ => liveMap
          ({ afterBase with id := b'.id }, lm1)
        else
          match after.id with
          | some rawAfterId =>
            let (freshAfterId, lm1) := replayMintObjId revMap gCur liveMap rawAfterId
            ({ afterBase with id := some freshAfterId }, lm1)
          | none => (afterBase, liveMap)
      let fromZ' := if !meldSec && hasLiveOrig && before.id.isSome then b'.zone else fromZ
      let gCur :=
        if meldSec then gCur
        else queueUnreturnedLinked fullKeptStream revMap liveMap' batch b' fromZ' toZ rawSourceOnBattlefield gCur
      let gCur :=
        if meldSec then gCur
        else
          match b'.id with
          | some oid =>
            if remapped && hasLiveOrig && fromZ' != toZ then
              cleanupRemappedLeavingId oid cause' gCur
            else gCur
          | none => gCur
      let gNext :=
        gCur.record (.rules t (.zone (.moved b' after' fromZ' toZ verb actor entersWith libPos meldSec)) cause' batch)
      (gNext, liveMap', effRev1, matIds)

@[noinline] private def replayKeptZoneCreated
    (revMap : Array (ObjectId × ObjectId)) (minPostCkptEffId : Nat)
    (st : ReplayStepState) (t : Nat)
    (obj : EventObject) (ctrl : PlayerId) (cause : EventCause) (batch : Option BatchId) :
    ReplayStepState :=
  let (gCur, liveMap, effRev, matIds) := st
  let ro := replayRoWith revMap liveMap gCur
  if (gCur.findPlayer? obj.owner).any (·.leftTheGame) || (gCur.findPlayer? ctrl).any (·.leftTheGame) ||
      obj.controller.any (fun c => (gCur.findPlayer? c).any (·.leftTheGame)) then
    st
  else
    let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
    let objBase := remapProposalEventObjNoId ro obj
    let (obj', liveMap') :=
      match obj.id with
      | some rawId =>
        let (freshId, lm1) := replayMintObjId revMap gCur liveMap rawId
        ({ objBase with id := some freshId }, lm1)
      | none => (objBase, liveMap)
    (gCur.record (.rules t (.zone (.created obj' ctrl)) cause' batch), liveMap', effRev1, matIds)

@[noinline] private def replayKeptZoneCeased
    (fullKeptStream : Array (Bool × CheckpointReplayEvent))
    (revMap : Array (ObjectId × ObjectId)) (minPostCkptEffId : Nat)
    (fromAction : Bool) (st : ReplayStepState) (t : Nat)
    (obj : EventObject) (cause : EventCause) (batch : Option BatchId) :
    ReplayStepState :=
  let (gCur, liveMap, effRev, matIds) := st
  let ro := replayRoWith revMap liveMap gCur
  let objBase := remapProposalEventObjNoId ro obj
  match objBase.id with
  | none =>
    let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
    (gCur.record (.rules t (.zone (.ceasedToExist objBase)) cause' batch), liveMap, effRev1, matIds)
  | some oid =>
    let rawSourceOnBattlefield := obj.zone == .battlefield
    let origId := ro oid
    let followed := gCur.followMoved origId
    let resolvedObj? :=
      (if followed != origId then gCur.findObject? followed else none).orElse
        (fun _ => gCur.findObject? origId)
    match resolvedObj? with
    | none =>
      if fromAction then
        let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
        (gCur.record (.rules t (.zone (.ceasedToExist { objBase with id := some origId })) cause' batch),
          liveMap, effRev1, matIds)
      else st
    | some origObj =>
      let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
      let liveId := origObj.id
      let obj' :=
        if liveId == oid && origObj.zone == objBase.zone then objBase
        else { objBase with id := some liveId, zone := origObj.zone }
      let gCur := queueUnreturnedLinked fullKeptStream revMap liveMap batch obj' origObj.zone (.outside origObj.owner) rawSourceOnBattlefield gCur
      let gCur :=
        if liveId == oid then gCur
        else cleanupRemappedLeavingId liveId cause' gCur
      (gCur.record (.rules t (.zone (.ceasedToExist obj')) cause' batch), liveMap, effRev1, matIds)

@[noinline] private def replayKeptZoneEvent
    (fullKeptStream : Array (Bool × CheckpointReplayEvent))
    (revMap : Array (ObjectId × ObjectId)) (minPostCkptEffId : Nat)
    (fromAction : Bool) (st : ReplayStepState) (t : Nat)
    (ze : ZoneEvent) (cause : EventCause) (batch : Option BatchId) :
    ReplayStepState :=
  match ze with
  | .moved before after fromZ toZ verb actor entersWith libPos meldSec =>
    replayKeptZoneMoved fullKeptStream revMap minPostCkptEffId fromAction st t
      before after fromZ toZ verb actor entersWith libPos meldSec cause batch
  | .created obj ctrl =>
    replayKeptZoneCreated revMap minPostCkptEffId st t obj ctrl cause batch
  | .ceasedToExist obj =>
    replayKeptZoneCeased fullKeptStream revMap minPostCkptEffId fromAction st t obj cause batch

@[noinline] private def replayKeptPlayerEvent (revMap : Array (ObjectId × ObjectId))
    (minPostCkptEffId : Nat) (fromAction : Bool) (st : ReplayStepState) (t : Nat)
    (pe : PlayerEvent) (cause : EventCause) (batch : Option BatchId) :
    ReplayStepState :=
  let (gCur, liveMap, effRev, matIds) := st
  let ro := replayRoWith revMap liveMap gCur
  match pe with
  | .shuffled p newOrder =>
    let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
    let mappedOrder := newOrder.map ro
    let curLib := ((gCur.findPlayer? p).map (·.library)).getD #[]
    let kept := mappedOrder.filter curLib.contains
    let missing := curLib.filter (!kept.contains ·)
    (gCur.record (.rules t (.player (.shuffled p (kept ++ missing))) cause' batch), liveMap, effRev1, matIds)
  | .revealed p cardIds =>
    let mappedIds := cardIds.map ro
    let validIds :=
      if fromAction || cause == .gameRule .faceDownReveal ||
          cause == .gameRule .playerLeftGame || cause == .gameRule .gameEnded then
        mappedIds.filter (fun cid => (gCur.findObject? cid).isSome)
      else mappedIds.filter (replayInLibraryObjs gCur.objects ·)
    if validIds.isEmpty then st
    else
      let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
      (gCur.record (.rules t (.player (.revealed p validIds)) cause' batch), liveMap, effRev1, matIds)
  | .lookedAt p cardIds =>
    let mappedIds := cardIds.map ro
    let validIds :=
      if fromAction then mappedIds.filter (fun cid => (gCur.findObject? cid).isSome)
      else mappedIds.filter (replayInLibraryObjs gCur.objects ·)
    if validIds.isEmpty then st
    else
      let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
      (gCur.record (.rules t (.player (.lookedAt p validIds)) cause' batch), liveMap, effRev1, matIds)
  | .becameMonarch heir prev =>
    if (gCur.findPlayer? heir).any (·.leftTheGame) && gCur.livingPlayers.isEmpty then st
    else
      let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
      let gNext :=
        if (gCur.findPlayer? heir).any (·.leftTheGame) then
          let heir' :=
            if gCur.stillInGame gCur.activePlayer && gCur.activePlayer != heir then
              gCur.activePlayer
            else if !gCur.isSharedTurnFinalSeat then
              gCur.nextLiving gCur.activePlayer
            else
              gCur.nextLiving heir
          gCur.record (.rules t (.player (.becameMonarch heir' prev)) cause' batch)
        else
          gCur.record (.rules t (.player (.becameMonarch heir prev)) cause' batch)
      (gNext, liveMap, effRev1, matIds)
  | .manaAdded p units =>
    if (gCur.findPlayer? p).any (·.leftTheGame) then st
    else
      let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
      let pe' := PlayerEvent.manaAdded p (units.map (fun u => { u with source := u.source.map ro }))
      (gCur.record (.rules t (.player pe') cause' batch), liveMap, effRev1, matIds)
  | pe =>
    let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
    let pe' : PlayerEvent :=
      match pe with
      | .manaSpent p units fo =>
        .manaSpent p (units.map (fun u => { u with source := u.source.map ro })) (fo.map ro)
      | .manaEmptied p units kept =>
        .manaEmptied p (units.map (fun u => { u with source := u.source.map ro })) kept
      | .scried p top bottom l a => .scried p (top.map ro) (bottom.map ro) l a
      | .surveilled p top gy l a => .surveilled p (top.map ro) (gy.map ro) l a
      | .fatesealed p opp top bottom l a => .fatesealed p opp (top.map ro) (bottom.map ro) l a
      | .searched p lo found => .searched p lo (found.map ro)
      | .proliferated p perms pls => .proliferated p (perms.map ro) pls
      | .timeTraveled p added removed => .timeTraveled p (added.map ro) (removed.map ro)
      | .ringTempted p bearer stage => .ringTempted p (bearer.map ro) stage
      | .optionalOnceActed p src => .optionalOnceActed p (ro src)
      | .manifestedDread p mId gId => .manifestedDread p (mId.map ro) (gId.map ro)
      | .schemeSetInMotion p sid ongoing => .schemeSetInMotion p (ro sid) ongoing
      | .schemeAbandoned p sid => .schemeAbandoned p (ro sid)
      | other => other
    (gCur.record (.rules t (.player pe') cause' batch), liveMap, effRev1, matIds)

@[noinline] private def replayKeptPermDamageEvent (revMap : Array (ObjectId × ObjectId))
    (minPostCkptEffId : Nat) (st : ReplayStepState) (t : Nat)
    (r : RulesEvent) (cause : EventCause) (batch : Option BatchId) :
    ReplayStepState :=
  let (gCur, liveMap, effRev, matIds) := st
  let ro := replayRoWith revMap liveMap gCur
  match r with
  | .permanent (.unattached att fromHost) =>
    let att' := remapProposalEventObj ro att
    let fromHost' := ro fromHost
    if att'.id.isNone || (att'.id.bind gCur.findObject?).any (·.attachedTo == some fromHost') then
      let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
      (gCur.record (.rules t (.permanent (.unattached att' fromHost')) cause' batch), liveMap, effRev1, matIds)
    else st
  | .permanent pe =>
    let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
    let pe' : PermanentEvent :=
      match pe with
      | .tapped eo d a => .tapped (remapProposalEventObj ro eo) d a
      | .untapped eo => .untapped (remapProposalEventObj ro eo)
      | .phasedOut eo i => .phasedOut (remapProposalEventObj ro eo) i
      | .phasedIn eo i => .phasedIn (remapProposalEventObj ro eo) i
      | .transformed eo b => .transformed (remapProposalEventObj ro eo) b
      | .turnedFaceUp eo x => .turnedFaceUp (remapProposalEventObj ro eo) x
      | .turnedFaceDown eo => .turnedFaceDown (remapProposalEventObj ro eo)
      | .doorChanged eo rd u fu a => .doorChanged (remapProposalEventObj ro eo) rd u fu a
      | .counters (.object eo) k d a => .counters (.object (remapProposalEventObj ro eo)) k d a
      | .counters (.player p) k d a => .counters (.player p) k d a
      | .attached att host prev => .attached (remapProposalEventObj ro att) (ro host) (prev.map ro)
      | .attachedToPlayer att target prevObj prevPl => .attachedToPlayer (remapProposalEventObj ro att) target (prevObj.map ro) prevPl
      | .unattached att fh => .unattached (remapProposalEventObj ro att) (ro fh)
      | .unattachedFromPlayer att fp => .unattachedFromPlayer (remapProposalEventObj ro att) fp
      | .notedManaType eo m => .notedManaType (remapProposalEventObj ro eo) m
      | .designation eo d v => .designation (remapProposalEventObj ro eo) d v
      | .exerted eo a => .exerted (remapProposalEventObj ro eo) a
      | .exertCleared eo p => .exertCleared (remapProposalEventObj ro eo) p
      | .connived eo p => .connived (remapProposalEventObj ro eo) p
      | .evolved eo p => .evolved (remapProposalEventObj ro eo) p
      | .trained eo p => .trained (remapProposalEventObj ro eo) p
      | .mentored m1 m2 p => .mentored (remapProposalEventObj ro m1) (remapProposalEventObj ro m2) p
      | .mutated eo p => .mutated (remapProposalEventObj ro eo) p
      | .chosenCopyName eo name => .chosenCopyName (remapProposalEventObj ro eo) name
      | .regenerationShieldAdded eo => .regenerationShieldAdded (remapProposalEventObj ro eo)
      | .regenerationShieldConsumed eo => .regenerationShieldConsumed (remapProposalEventObj ro eo)
      | .regenerationShieldsCleared oids => .regenerationShieldsCleared (oids.map ro)
      | .paired a b ctrl => .paired (ro a) (ro b) ctrl
      | .unpaired a b => .unpaired (ro a) (ro b)
      | .exploited exp sac c => .exploited (remapProposalEventObj ro exp) (remapProposalEventObj ro sac) c
      | .protectorChanged b prot? => .protectorChanged (remapProposalEventObj ro b) prot?
      | .becamePlotted eo actor => .becamePlotted (remapProposalEventObj ro eo) actor
      | .explored eo p rev? => .explored (remapProposalEventObj ro eo) p (rev?.map (remapProposalEventObj ro))
      | .exiledWhileActivating eo fz ck p => .exiledWhileActivating (remapProposalEventObj ro eo) fz ck p
    (gCur.record (.rules t (.permanent pe') cause' batch), liveMap, effRev1, matIds)
  | .damage de =>
    let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
    let remapRecp : DamageRecipient → DamageRecipient
      | .permanent eo => .permanent (remapProposalEventObj ro eo)
      | .battle eo => .battle (remapProposalEventObj ro eo)
      | .player p => .player p
    let de' : DamageEvent :=
      match de with
      | .dealt pkts =>
        .dealt (pkts.map (fun pkt =>
          { pkt with
            source := remapProposalEventObj ro pkt.source
            recipient := remapRecp pkt.recipient }))
      | .marked oid amt => .marked (ro oid) amt
      | .markedCleared oids => .markedCleared (oids.map ro)
      | .markedRemoved oid amt => .markedRemoved (ro oid) amt
      | .prevented src recp amt =>
        .prevented (remapProposalEventObj ro src) (remapRecp recp) amt
    (gCur.record (.rules t (.damage de') cause' batch), liveMap, effRev1, matIds)
  | _ => st

@[noinline] private def replayKeptCastEvent (revMap : Array (ObjectId × ObjectId))
    (minPostCkptEffId : Nat) (st : ReplayStepState) (t : Nat)
    (ce : CastEvent) (cause : EventCause) (batch : Option BatchId) :
    ReplayStepState :=
  let (gCur, liveMap, effRev, matIds) := st
  let ro := replayRoWith revMap liveMap gCur
  match ce with
  | .abilityActivated ability source player kind =>
    if (gCur.findPlayer? player).any (·.leftTheGame) then st
    else
      let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
      let source' := remapProposalEventObj ro source
      let (ability', liveMap') :=
        match kind with
        | .nonMana .. =>
          if !matIds.contains ability then
            replayMintObjId revMap gCur liveMap ability
          else
            (ro ability, liveMap)
        | .mana .. => (ro ability, liveMap)
      (gCur.record (.rules t (.cast (.abilityActivated ability' source' player kind)) cause' batch),
        liveMap', effRev1, matIds)
  | .proposed obj p fz way =>
    let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
    (gCur.record (.rules t (.cast (.proposed (ro obj) p fz way)) cause' batch), liveMap, effRev1, matIds)
  | .announced obj modes x costs =>
    let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
    let costs' := costs.map fun
      | .teamwork ids => .teamwork (ids.map ro)
      | .behold id => .behold (ro id)
      | .sacrifice id => .sacrifice (ro id)
      | .discard id => .discard (ro id)
      | .sneak ret atk => .sneak (ro ret) (atk.map (remapProposalAttackTarget ro))
      | .beamMeUp id => .beamMeUp (ro id)
      | .offspring n (.staticSpellGrant srcId idx) =>
        .offspring n (.staticSpellGrant (ro srcId) idx)
      | .offspring n (.staticContinuousGrant srcId abIdx idx) =>
        .offspring n (.staticContinuousGrant (ro srcId) abIdx idx)
      | c => c
    (gCur.record (.rules t (.cast (.announced (ro obj) modes x costs')) cause' batch), liveMap, effRev1, matIds)
  | .targeted obj tgts div sk =>
    let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
    (gCur.record (.rules t (.cast (.targeted (ro obj) (tgts.map (remapProposalTarget ro)) div sk)) cause' batch),
      liveMap, effRev1, matIds)
  | .spellCast eo p fz =>
    let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
    (gCur.record (.rules t (.cast (.spellCast (remapProposalEventObj ro eo) p fz)) cause' batch),
      liveMap, effRev1, matIds)

@[noinline] private def replayKeptTriggerQueueOrStackEvent (revMap : Array (ObjectId × ObjectId))
    (minPostCkptEffId : Nat) (st : ReplayStepState) (t : Nat)
    (r : RulesEvent) (cause : EventCause) (batch : Option BatchId) :
    ReplayStepState :=
  let (gCur, liveMap, effRev, matIds) := st
  let ro := replayRoWith revMap liveMap gCur
  match r with
  | .triggerQueue tqe =>
    match tqe with
    | .putOnStack stackObj source ctrl spec =>
      if (gCur.findPlayer? ctrl).any (·.leftTheGame) then st
      else
        let source' := remapProposalEventObj ro source
        let (gCur1, spec', effRev1) := ensureStackTriggerSpec minPostCkptEffId ro gCur effRev spec
        let (cause', effRev2) := ensureRulesCause minPostCkptEffId ro gCur1 effRev1 cause
        let (freshStackObj, liveMap') := replayMintObjId revMap gCur1 liveMap stackObj
        (gCur1.record (.rules t (.triggerQueue (.putOnStack freshStackObj source' ctrl spec')) cause' batch),
          liveMap', effRev2, matIds)
    | .triggered src ctrl ab orig causedByAttack grantorId? =>
      let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
      (gCur.record (.rules t (.triggerQueue (.triggered (remapProposalEventObj ro src) ctrl ab orig causedByAttack (grantorId?.map ro))) cause' batch),
        liveMap, effRev1, matIds)
    | .modeChosen src mode lt =>
      let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
      (gCur.record (.rules t (.triggerQueue (.modeChosen (ro src) mode lt)) cause' batch),
        liveMap, effRev1, matIds)
  | .stackObject soe =>
    match soe with
    | .copied original copy ctrl =>
      if (gCur.findPlayer? ctrl).any (·.leftTheGame) then st
      else
        let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
        let original' := ro original
        let copyBase := remapProposalEventObjNoId ro copy
        let (copy', liveMap') :=
          match copy.id with
          | some rawCopyId =>
            let (freshCopyId, lm1) := replayMintObjId revMap gCur liveMap rawCopyId
            ({ copyBase with id := some freshCopyId }, lm1)
          | none => (copyBase, liveMap)
        (gCur.record (.rules t (.stackObject (.copied original' copy' ctrl)) cause' batch),
          liveMap', effRev1, matIds)
    | .resolved eo nth sid ab =>
      let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
      (gCur.record (.rules t (.stackObject (.resolved (remapProposalEventObj ro eo) nth (sid.map ro) ab)) cause' batch),
        liveMap, effRev1, matIds)
    | .removedOnResolution eo =>
      let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
      (gCur.record (.rules t (.stackObject (.removedOnResolution (remapProposalEventObj ro eo))) cause' batch),
        liveMap, effRev1, matIds)
  | _ => st

@[noinline] private def replayKeptCombatEffDelayedEvent (revMap : Array (ObjectId × ObjectId))
    (minPostCkptEffId : Nat) (st : ReplayStepState) (t : Nat)
    (r : RulesEvent) (cause : EventCause) (batch : Option BatchId) :
    ReplayStepState :=
  let (gCur, liveMap, effRev, matIds) := st
  let ro := replayRoWith revMap liveMap gCur
  match r with
  | .combat cbe =>
    let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
    let cbe' : CombatEvent :=
      match cbe with
      | .attackersDeclared p decls =>
        .attackersDeclared p (decls.map (fun (eo, atgt) =>
          (remapProposalEventObj ro eo, remapProposalAttackTarget ro atgt)))
      | .becameAttacking eo atgt =>
        .becameAttacking (remapProposalEventObj ro eo) (remapProposalAttackTarget ro atgt)
      | .blockersDeclared p decls =>
        .blockersDeclared p (decls.map (fun (eo, aid) => (remapProposalEventObj ro eo, ro aid)))
      | .becameBlocked eo blks blkSnaps =>
        .becameBlocked (remapProposalEventObj ro eo) (blks.map ro) (blkSnaps.map (remapProposalEventObj ro))
      | .addedBlockers eo blks prevCnt totCnt blkSnaps =>
        .addedBlockers (remapProposalEventObj ro eo) (blks.map ro) prevCnt totCnt (blkSnaps.map (remapProposalEventObj ro))
      | .remainedUnblocked eo => .remainedUnblocked (remapProposalEventObj ro eo)
      | .damageAssigned fs fa asgns =>
        .damageAssigned fs fa (asgns.map (fun a =>
          { a with
            source := ro a.source
            toCreatures := a.toCreatures.map (fun (cid, d) => (ro cid, d)) }))
      | .removedFromCombat eo => .removedFromCombat (remapProposalEventObj ro eo)
    (gCur.record (.rules t (.combat cbe') cause' batch), liveMap, effRev1, matIds)
  | .continuousEffect cee =>
    let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
    let re1 := resolveProposalEffId effRev1
    match cee with
    | .created eid spec =>
      let spec' := remapProposalEffSpec ro spec
      let (freshEid, effRev2) := ensurePostCkptEffId minPostCkptEffId gCur effRev1 eid
      (gCur.record (.rules t (.continuousEffect (.created freshEid spec')) cause' batch),
        liveMap, effRev2, matIds)
    | .expired eid spec? =>
      let spec?' := spec?.map (remapProposalEffSpec ro)
      (gCur.record (.rules t (.continuousEffect (.expired (re1 eid) spec?')) cause' batch),
        liveMap, effRev1, matIds)
  | .delayedTrigger dte =>
    match dte with
    | .created dt =>
      if (gCur.findPlayer? dt.controller).any (·.leftTheGame) then st
      else
        let (gCur1, dt', effRev1) := ensureDelayedTrigger minPostCkptEffId ro gCur effRev dt
        let (cause', effRev2) := ensureRulesCause minPostCkptEffId ro gCur1 effRev1 cause
        (gCur1.record (.rules t (.delayedTrigger (.created dt')) cause' batch),
          liveMap, effRev2, matIds)
    | .consumed dt =>
      let (gCur1, dt', effRev1) := ensureDelayedTrigger minPostCkptEffId ro gCur effRev dt
      let (cause', effRev2) := ensureRulesCause minPostCkptEffId ro gCur1 effRev1 cause
      (gCur1.record (.rules t (.delayedTrigger (.consumed dt')) cause' batch),
        liveMap, effRev2, matIds)
    | .expired dt =>
      let (gCur1, dt', effRev1) := ensureDelayedTrigger minPostCkptEffId ro gCur effRev dt
      let (cause', effRev2) := ensureRulesCause minPostCkptEffId ro gCur1 effRev1 cause
      (gCur1.record (.rules t (.delayedTrigger (.expired dt')) cause' batch),
        liveMap, effRev2, matIds)
  | other =>
    let (cause', effRev1) := ensureRulesCause minPostCkptEffId ro gCur effRev cause
    (gCur.record (.rules t other cause' batch), liveMap, effRev1, matIds)

@[noinline] private def replayKeptCastStackCombatEvent (revMap : Array (ObjectId × ObjectId))
    (minPostCkptEffId : Nat) (st : ReplayStepState) (t : Nat)
    (r : RulesEvent) (cause : EventCause) (batch : Option BatchId) :
    ReplayStepState :=
  match r with
  | .cast ce =>
    replayKeptCastEvent revMap minPostCkptEffId st t ce cause batch
  | .triggerQueue _ | .stackObject _ =>
    replayKeptTriggerQueueOrStackEvent revMap minPostCkptEffId st t r cause batch
  | _ =>
    replayKeptCombatEffDelayedEvent revMap minPostCkptEffId st t r cause batch

/-- Step one `CheckpointReplayEvent` inside `replayKeptStreamCore` (CR 734.1–734.2 /
800.4a). -/
@[noinline] private def replayKeptStreamStepEvent
    (fullKeptStream : Array (Bool × CheckpointReplayEvent))
    (revMap : Array (ObjectId × ObjectId))
    (minPostCkptEffId : Nat)
    (effectiveOrigNextEffs : Array Nat)
    (fullIdx : Nat) (fromAction : Bool)
    (st : ReplayStepState)
    (ev : CheckpointReplayEvent) : ReplayStepState :=
  match ev with
  | .engine t ec _ =>
    replayKeptEngineEvent fullKeptStream revMap minPostCkptEffId effectiveOrigNextEffs fullIdx fromAction st t ec ev
  | .rules t (.zone ze) cause batch =>
    replayKeptZoneEvent fullKeptStream revMap minPostCkptEffId fromAction st t ze cause batch
  | .rules t (.player pe) cause batch =>
    replayKeptPlayerEvent revMap minPostCkptEffId fromAction st t pe cause batch
  | .rules t r@(.permanent _) cause batch
  | .rules t r@(.damage _) cause batch =>
    replayKeptPermDamageEvent revMap minPostCkptEffId st t r cause batch
  | .rules t r cause batch =>
    replayKeptCastStackCombatEvent revMap minPostCkptEffId st t r cause batch

/-- Shared core for CR 734.1 / 734.2 kept-stream replay (`restoreProposalCheckpointWith`
and `WorkStep.continueCheckpointReplay`). Replays `st.fullKeptStream`
from `st.cursor`, draining local non-paused tasks immediately after each
`runBatch` and stopping only when `Pending.chooseReplacement` or
`Pending.chooseLegend` opens, chaining any remaining slice via
`WorkStep.continueCheckpointReplay` (CR 603.2c / 610.3 / 616.1 / 734.1–734.2 /
800.4a). -/
def replayKeptStreamCoreWith (g : Game) (drain : TrampolineDrain) (st : CheckpointReplayState)
    (runBatch : {α : Type} → Game → (Game → Game × α) → Game × α :=
      fun g0 f => g0.withBatchCoreReturn none f) : Game := Id.run do
  let fullKeptStream := st.fullKeptStream
  let revMap := st.revMap
  let minPostCkptEffId := st.minPostCkptEffId
  let suppressInteractive := st.suppressInteractive
  let stepOrigNextEff (cur : Nat) (ev : CheckpointReplayEvent) : Nat :=
    match ev with
    | .engine _ (.nextEffectId v) _ => v
    | .rules _ r cause _ =>
      let cur1 :=
        match r with
        | .continuousEffect (.created eid _)
        | .continuousEffect (.expired eid _) => max cur (eid.raw + 1)
        | _ => cur
      match cause.oneShotEffectId? with
      | some eid => max cur1 (eid.raw + 1)
      | none => cur1
    | _ => cur
  let effectiveOrigNextEffs : Array Nat :=
    if st.keptOrigNextEffs.size >= fullKeptStream.size then st.keptOrigNextEffs
    else Id.run do
      let mut arr : Array Nat := #[]
      let mut cur : Nat := minPostCkptEffId
      for (_, kev) in fullKeptStream do
        arr := arr.push cur
        cur := stepOrigNextEff cur kev
      return arr
  let stepEvent := replayKeptStreamStepEvent fullKeptStream revMap minPostCkptEffId effectiveOrigNextEffs
  let startCursor := min st.cursor fullKeptStream.size
  let mut materializedIds : Array ObjectId := Id.run do
    let mut ids : Array ObjectId := #[]
    for i in [0:startCursor] do
      if let some (_, .engine _ (.materializeObject obj _ _) _) := fullKeptStream[i]? then
        if !ids.contains obj.id then
          ids := ids.push obj.id
    return ids
  let mut mutLiveMap := st.liveObjMap
  let mut mutEffMap := st.effRevMap
  let mut gAcc := g
  let mut idx := startCursor
  while idx < fullKeptStream.size do
    if isProposalReplayPaused gAcc then
      break
    let fullIdx0 := idx
    let some (fromAct0, ev0) := fullKeptStream[idx]? | break
    match ev0 with
    | .engine .. =>
      let (gNext, l1, e1, m1) :=
        stepEvent fullIdx0 fromAct0 (gAcc, mutLiveMap, mutEffMap, materializedIds) ev0
      gAcc := gNext
      mutLiveMap := l1
      mutEffMap := e1
      materializedIds := m1
      idx := idx + 1
    | .rules _ _ _ none =>
      let l0 := mutLiveMap
      let e0 := mutEffMap
      let m0 := materializedIds
      let (gAcc1, stop, (l1, e1, m1)) := gAcc.withProtectedTaskPrefix fun g0 =>
        runBatch g0 fun g1 =>
          let (g2, l', e', m') := stepEvent fullIdx0 fromAct0 (g1, l0, e0, m0) ev0
          (g2, (l', e', m'))
      gAcc := gAcc1
      mutLiveMap := l1
      mutEffMap := e1
      materializedIds := m1
      if !(suppressInteractive || gAcc.over || gAcc.suppressInteractiveReplay) then
        gAcc := drain gAcc stop
      idx := idx + 1
    | .rules _ _ _ (some bid) =>
      let mut grp : Array (Nat × Bool × CheckpointReplayEvent) := #[(fullIdx0, fromAct0, ev0)]
      idx := idx + 1
      while idx < fullKeptStream.size do
        let fullIdxCur := idx
        let some (fa, nextEv) := fullKeptStream[idx]? | break
        match nextEv with
        | .rules _ _ _ (some bid2) =>
          if bid2 == bid then
            grp := grp.push (fullIdxCur, fa, nextEv)
            idx := idx + 1
          else break
        | .rules _ _ _ none => break
        | .engine .. =>
          -- Keep interleaved log/engine changes inside the batch if the next rules event has `some bid`.
          let nextRulesMatches : Bool := Id.run do
            let mut j := idx + 1
            while j < fullKeptStream.size do
              let some (_, evj) := fullKeptStream[j]? | break
              match evj with
              | .engine .. => j := j + 1
              | .rules _ _ _ (some bid2) => return bid2 == bid
              | .rules _ _ _ none => return false
            return false
          if nextRulesMatches then
            grp := grp.push (fullIdxCur, fa, nextEv)
            idx := idx + 1
          else break
      let l0 := mutLiveMap
      let e0 := mutEffMap
      let m0 := materializedIds
      let grpSnap := grp
      let (gAcc1, stop, (l1, e1, m1)) := gAcc.withProtectedTaskPrefix fun g0 =>
        runBatch g0 fun g1 =>
          let (g2, l', e', m') :=
            grpSnap.foldl (fun st (fi, fa, e) => stepEvent fi fa st e) (g1, l0, e0, m0)
          (g2, (l', e', m'))
      gAcc := gAcc1
      mutLiveMap := l1
      mutEffMap := e1
      materializedIds := m1
      if !(suppressInteractive || gAcc.over || gAcc.suppressInteractiveReplay) then
        gAcc := drain gAcc stop
  if isProposalReplayPaused gAcc &&
      (idx < fullKeptStream.size || gAcc.players.any (·.leftTheGame)) then
    gAcc := gAcc.chainWork
      (.continueCheckpointReplay {
        cursor := idx
        fullKeptStream := fullKeptStream
        revMap := revMap
        liveObjMap := mutLiveMap
        effRevMap := mutEffMap
        minPostCkptEffId := minPostCkptEffId
        suppressInteractive := suppressInteractive || gAcc.over || gAcc.suppressInteractiveReplay
        keptOrigNextEffs := effectiveOrigNextEffs })
  return gAcc

end Game
end Mtg.Engine
