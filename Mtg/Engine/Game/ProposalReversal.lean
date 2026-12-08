import Mtg.Engine.Game.ProposalReversal.Replay

/-!
# Proposal Checkpoint Reversal Entry Points (`Game.ProposalReversal`)

CR 734.1–734.2 illegal-proposal checkpoint reversal
(`reverseToProposalCheckpointCore?`, `reverseToProposalCheckpoint?`),
re-exporting `ProposalReversal.{Remap, ControlCleanup, Replay}`.
-/

namespace Mtg.Engine
namespace Game

private inductive ProposalSliceUnit where
  | action (idx : Nat) (kind : ProposalActionKind) (events : Array GameEvent)
  | standalone (idx : Nat) (event : GameEvent)

/-- Restore `g` to its active CR 734.1 `.proposalScope` checkpoint, then reapply
whole CR 734.1 irreversible mana abilities and cost actions from the undone
proposal slice (actions that moved cards to a library, moved cards from a library
to any zone other than `.stack`, shuffled a library, revealed cards from a library,
or reordered library cards via scry/surveil, plus upstream mana abilities whose
FIFO mana paid for an unreversed mana ability), as well as any unbracketed
irreversible library events (CR 734.1–734.2). -/
def reverseToProposalCheckpointCore?With (g : Game) (drain : TrampolineDrain)
    (runBatch : {α : Type} → Game → (Game → Game × α) → Game × α :=
      fun g0 f => g0.withBatchCoreReturn none f)
    (flushLinked : Game → Game := id) :
    Except String Game := do
  let some ckpt := g.currentProposalCheckpoint?
    | throw "No proposal checkpoint to reverse (CR 734.1)"
  pure <| Id.run do
  let slice := g.events.extract (min ckpt.eventsSize g.events.size) g.events.size
  let isLibZone : Zone → Bool
    | .library _ => true
    | _ => false
  let setInLib (ids : Array ObjectId) (oid : ObjectId) (inLib : Bool) : Array ObjectId :=
    if inLib then
      if ids.contains oid then ids else ids.push oid
    else
      ids.filter (· != oid)
  let resolveRevId := resolveProposalRevId
  -- 1. Partition `slice` into outermost bracketed proposal actions and standalone
  --    events, keeping mid-proposal player departures outside `depth > 0` `.action`
  --    brackets so a concession during a paused cost/mana replacement prompt stays
  --    irreversible without retaining the proposer's unfinished cost action
  --    (CR 104.3a / 610.3 / 734.1 / 800.4a).
  let firstDepIdx? : Option Nat := slice.findIdx? fun ev =>
    match ev with
    | .rules _ (.player (.lost ..)) _ _
    | .rules _ (.player (.leftGame ..)) _ _
    | .rules _ (.player (.gameEnded ..)) _ _ => true
    | _ => false
  let isProposalResumeEvent : GameEvent → Bool
    | .engine _ (.beginProposalAction _)
    | .engine _ .endProposalAction
    | .engine _ (.proposal _)
    | .engine _ (.proposalChanges _)
    | .engine _ (.proposedSpell (some _))
    | .engine _ (.stackEntry ..)
    | .rules _ (.cast _) _ _
    | .rules _ _ (.costPayment ..) _
    | .rules _ _ (.gameRule .abilityActivated) _
    | .rules _ (.player (.manaAdded ..)) _ _
    | .rules _ (.player (.manaSpent ..)) _ _ => true
    | _ => false
  let isProposalPromptPending : Pending → Bool
    | .none | .chooseReplacement .. | .chooseLegend ..
    | .resolveRandom (.orderInto ..) => false
    | _ => true
  let (units, depStIdxs) : Array ProposalSliceUnit × Array Nat := Id.run do
    let mut out : Array ProposalSliceUnit := #[]
    let mut depSt : Array Nat := #[]
    let mut depth : Nat := 0
    let mut curActIdx : Nat := 0
    let mut curKind : ProposalActionKind := .costAction
    let mut curEvs : Array GameEvent := #[]
    let mut nextStIdx : Nat := 0
    let depTriggerBatches : Array BatchId := Id.run do
      let mut bs : Array BatchId := #[]
      let mut curPaused : Option BatchId := ckpt.state.currentBatch.map Prod.fst
      for sEv in slice do
        match sEv with
        | .engine _ (.pauseBatch pb ..) _ =>
          curPaused := some pb
        | .engine _ .clearPausedBatch _ =>
          curPaused := none
        | .rules _ (.player (.leftGame ..)) _ (some b) =>
          if !bs.contains b then bs := bs.push b
        | .rules _ (.player (.lost _ reason)) _ (some b) =>
          if reason != .conceded && curPaused != some b && !bs.contains b then
            bs := bs.push b
        | .rules _ (.player (.gameEnded ..)) _ (some b) =>
          if curPaused != some b && !bs.contains b then
            bs := bs.push b
        | _ => pure ()
      return bs
    let mut nonDepBatches : Array BatchId :=
      match ckpt.state.currentBatch with
      | some (b, _) => if depTriggerBatches.contains b then #[] else #[b]
      | none => #[]
    let mut inDepSpan : Bool := false
    let mut pendingDepPlayers : Array PlayerId := #[]
    let mut gameEndedInDep : Bool := false
    let mut depReplacementPending : Bool := false
    let mut depPausedBatch? : Option BatchId := none
    for idx in [0:slice.size] do
      let some ev := slice[idx]? | continue
      if firstDepIdx?.any (idx ≥ ·) then
        match ev with
        | .rules _ (.player (.lost p ..)) _ _ =>
          inDepSpan := true
          if !pendingDepPlayers.contains p then
            pendingDepPlayers := pendingDepPlayers.push p
        | .rules _ (.player (.leftGame p)) _ _ =>
          inDepSpan := true
          pendingDepPlayers := pendingDepPlayers.filter (· != p)
        | .rules _ (.player (.gameEnded ..)) _ _ =>
          inDepSpan := true
          gameEndedInDep := true
          pendingDepPlayers := #[]
        | .engine _ (.removeStackEntry _) =>
          inDepSpan := true
        | _ => pure ()
        let blockedByDepRep :=
          depPausedBatch?.isSome ||
            (depReplacementPending &&
              match ev with
              | .rules _ _ (.costPayment ..) _ => true
              | _ => false)
        if inDepSpan && pendingDepPlayers.isEmpty && !gameEndedInDep &&
            !blockedByDepRep && isProposalResumeEvent ev then
          inDepSpan := false
          depReplacementPending := false
      if inDepSpan then
        if depth > 0 && !curEvs.isEmpty then
          out := out.push (.action curActIdx curKind curEvs)
          curEvs := #[]
        out := out.push (.standalone nextStIdx ev)
        depSt := depSt.push nextStIdx
        nextStIdx := nextStIdx + 1
        match ev with
        | .engine _ (.pauseBatch bid ..) =>
          if nonDepBatches.contains bid then
            if pendingDepPlayers.isEmpty && !gameEndedInDep && depPausedBatch?.isNone then
              inDepSpan := false
              depReplacementPending := false
          else
            depPausedBatch? := some bid
        | .engine _ .clearPausedBatch =>
          depPausedBatch? := none
        | .engine _ (.pending p) =>
          match p with
          | .chooseReplacement .. | .chooseLegend .. =>
            depReplacementPending := true
          | _ =>
            depReplacementPending := false
            if pendingDepPlayers.isEmpty && !gameEndedInDep &&
                depPausedBatch?.isNone && isProposalPromptPending p then
              inDepSpan := false
        | _ => pure ()
      else
        if let some b := ev.batch then
          if !depTriggerBatches.contains b && !nonDepBatches.contains b then
            nonDepBatches := nonDepBatches.push b
        match ev with
        | .engine _ (.pauseBatch b ..) =>
          if !depTriggerBatches.contains b && !nonDepBatches.contains b then
            nonDepBatches := nonDepBatches.push b
        | _ => pure ()
        match ev.change with
        | .engine (.beginProposalAction kind) =>
          if depth == 0 then
            curKind := kind
            curEvs := #[]
          depth := depth + 1
        | .engine .endProposalAction =>
          if depth > 0 then
            depth := depth - 1
            if depth == 0 then
              out := out.push (.action curActIdx curKind curEvs)
              curActIdx := curActIdx + 1
              curEvs := #[]
        | _ =>
          if depth > 0 then
            curEvs := curEvs.push ev
          else
            out := out.push (.standalone nextStIdx ev)
            nextStIdx := nextStIdx + 1
    if depth > 0 && !curEvs.isEmpty then
      out := out.push (.action curActIdx curKind curEvs)
    return (out, depSt)
  -- 2. Chronological simulation of `liveLibIds` and FIFO tagged mana pools to
  --    identify library-irreversible actions/events and upstream mana dependencies.
  let mut liveLibIds : Array ObjectId :=
    ckpt.state.objects.foldl (fun acc o =>
      if isLibZone o.zone then acc.push o.id else acc) #[]
  let mut pools : Array (Array (ManaUnit × Option Nat)) :=
    ckpt.state.players.map (fun pl => pl.manaPool.units.map (·, none))
  let mut actionKinds : Array (Nat × ProposalActionKind) := #[]
  let mut irrevActs : Array Nat := #[]
  let mut irrevStIdxs : Array Nat := depStIdxs
  let mut deps : Array (Nat × Nat) := #[]
  let markIrrev (act? : Option Nat) (stIdx? : Option Nat)
      (ia : Array Nat) (ist : Array Nat) : Array Nat × Array Nat :=
    match act?, stIdx? with
    | some a, _ => (if ia.contains a then ia else ia.push a, ist)
    | none, some s => (ia, if ist.contains s then ist else ist.push s)
    | none, none => (ia, ist)
  for u in units do
    let (act?, st?, evs) : Option Nat × Option Nat × Array GameEvent :=
      match u with
      | .action idx _ es => (some idx, none, es)
      | .standalone idx ev => (none, some idx, #[ev])
    if let .action idx kind _ := u then
      if !actionKinds.any (·.1 == idx) then
        actionKinds := actionKinds.push (idx, kind)
    for ev in evs do
      match ev with
      | .rules _ (.zone (.moved before after _ (.library _) ..)) _ _ =>
        if let some bid := before.id then
          liveLibIds := setInLib liveLibIds bid false
        if let some aid := after.id.orElse (fun _ => before.id) then
          liveLibIds := setInLib liveLibIds aid true
        let (ia, ist) := markIrrev act? st? irrevActs irrevStIdxs
        irrevActs := ia; irrevStIdxs := ist
      | .rules _ (.zone (.moved before after (.library _) toZone ..)) _ _ =>
        if let some bid := before.id then
          liveLibIds := setInLib liveLibIds bid false
        if let some aid := after.id then
          liveLibIds := setInLib liveLibIds aid false
        if toZone != .stack then
          let (ia, ist) := markIrrev act? st? irrevActs irrevStIdxs
          irrevActs := ia; irrevStIdxs := ist
      | .rules _ (.zone (.moved before after ..)) _ _ =>
        if let some bid := before.id then
          liveLibIds := setInLib liveLibIds bid false
        if let some aid := after.id then
          liveLibIds := setInLib liveLibIds aid false
      | .rules _ (.zone (.created obj _)) _ _ =>
        if let some oid := obj.id then
          liveLibIds := setInLib liveLibIds oid false
      | .rules _ (.zone (.ceasedToExist obj)) cause _ =>
        if let some oid := obj.id then
          liveLibIds := setInLib liveLibIds oid false
        if act?.isNone &&
            (cause == .gameRule .triggeredAbility || cause == .gameRule .noLegalMode) &&
            !obj.id.any (fun oid => g.proposedSpell.any (·.spellId == oid)) then
          let (ia, ist) := markIrrev act? st? irrevActs irrevStIdxs
          irrevActs := ia; irrevStIdxs := ist
      | .engine _ (.materializeObject obj _ _) =>
        liveLibIds := setInLib liveLibIds obj.id (isLibZone obj.zone)
      | .rules _ (.cast (.targeted oid ..)) _ _
      | .rules _ (.cast (.announced oid ..)) _ _
      | .engine _ (.stackEntry oid _)
      | .engine _ (.object oid (.abilityEffect _)) =>
        if act?.isNone && !g.proposedSpell.any (·.spellId == oid) then
          let (ia, ist) := markIrrev act? st? irrevActs irrevStIdxs
          irrevActs := ia; irrevStIdxs := ist
      | .rules _ (.triggerQueue (.modeChosen ..)) _ _ =>
        if act?.isNone then
          let (ia, ist) := markIrrev act? st? irrevActs irrevStIdxs
          irrevActs := ia; irrevStIdxs := ist
      | .rules _ (.player (.shuffled ..)) _ _ =>
        let (ia, ist) := markIrrev act? st? irrevActs irrevStIdxs
        irrevActs := ia; irrevStIdxs := ist
      | .rules _ (.player (.scried _ top bottom ..)) _ _ =>
        if !top.isEmpty || !bottom.isEmpty then
          let (ia, ist) := markIrrev act? st? irrevActs irrevStIdxs
          irrevActs := ia; irrevStIdxs := ist
      | .rules _ (.player (.surveilled _ top gy ..)) _ _ =>
        if !top.isEmpty || !gy.isEmpty then
          let (ia, ist) := markIrrev act? st? irrevActs irrevStIdxs
          irrevActs := ia; irrevStIdxs := ist
      | .rules _ (.player (.revealed _ cardIds)) _ _ =>
        if !(cardIds.filter liveLibIds.contains).isEmpty then
          let (ia, ist) := markIrrev act? st? irrevActs irrevStIdxs
          irrevActs := ia; irrevStIdxs := ist
      | .rules _ (.player (.lookedAt _ cardIds)) _ _ =>
        if !(cardIds.filter liveLibIds.contains).isEmpty then
          let (ia, ist) := markIrrev act? st? irrevActs irrevStIdxs
          irrevActs := ia; irrevStIdxs := ist
      | .rules _ (.player (.searched ..)) _ _
      | .rules _ (.player (.drawFromEmptyAttempted _)) _ _ =>
        let (ia, ist) := markIrrev act? st? irrevActs irrevStIdxs
        irrevActs := ia; irrevStIdxs := ist
      | .rules _ (.player (.manaAdded p added)) _ _ =>
        let curPools := pools
        if h : p.idx < curPools.size then
          let curPool := curPools[p.idx]'h
          pools := curPools.set p.idx (curPool ++ added.map (·, act?)) h
      | .rules _ (.player (.manaSpent p spent _)) _ _ =>
        let curPools := pools
        if h : p.idx < curPools.size then
          let mut curPool := curPools[p.idx]'h
          for mu in spent do
            let snap := curPool
            match hkFind : snap.findIdx? (fun (u', _) => u' == mu) with
            | some k =>
              have hk : k < snap.size := (Array.findIdx?_eq_some_iff_getElem.mp hkFind).1
              let (_, prodAct?) := snap[k]'hk
              curPool := snap.eraseIdx k hk
              match act?, prodAct? with
              | some cAct, some pAct =>
                if cAct != pAct && !deps.contains (cAct, pAct) then
                  deps := deps.push (cAct, pAct)
              | _, _ => pure ()
            | none =>
              match act?, mu.source with
              | some cAct, some srcId =>
                for (pAct, pKind) in actionKinds do
                  if pAct < cAct && pKind == .manaAbility (some srcId) && !deps.contains (cAct, pAct) then
                    deps := deps.push (cAct, pAct)
              | _, _ => pure ()
          pools := curPools.set p.idx curPool h
      | .rules _ (.player (.manaEmptied p _ keptColorless)) _ _ =>
        let curPools := pools
        if h : p.idx < curPools.size then
          let curPool := curPools[p.idx]'h
          let nextPool :=
            if keptColorless then
              curPool.map (fun (u', tag) => ({ u' with mana := .colorless }, tag))
            else #[]
          pools := curPools.set p.idx nextPool h
      | _ => pure ()
  -- Transitively close `irrevActs` over upstream mana dependencies.
  let mut changed := true
  while changed do
    changed := false
    for (cAct, pAct) in deps do
      if irrevActs.contains cAct && !irrevActs.contains pAct then
        irrevActs := irrevActs.push pAct
        changed := true
  -- 3. Build `revIdMap` from `ZoneEvent.moved` in REVERSED units only so any
  --    kept move or departure referencing a post-proposal `ObjectId` remaps cleanly.
  let stepOrigNextEff (cur : Nat) (ev : GameEvent) : Nat :=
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
  let mut revIdMap : Array (ObjectId × ObjectId) := #[]
  let mut keptStream : Array (Bool × CheckpointReplayEvent) := #[]
  let mut keptOrigNextEffs : Array Nat := #[]
  let mut origNextEff : Nat := ckpt.state.nextEffectId
  for u in units do
    let isKept :=
      match u with
      | .action idx _ _ => irrevActs.contains idx
      | .standalone idx _ => irrevStIdxs.contains idx
    let evs := match u with | .action _ _ es => es | .standalone _ ev => #[ev]
    let fromAct := match u with | .action .. => true | .standalone .. => false
    for ev in evs do
      if isKept then
        if let some cre := ev.toCheckpointReplayEvent? then
          keptStream := keptStream.push (fromAct, cre)
          keptOrigNextEffs := keptOrigNextEffs.push origNextEff
      else
        match ev with
        | .rules _ (.zone (.moved before after ..)) _ _ =>
          match before.id, after.id with
          | some bid, some aid => revIdMap := revIdMap.push (aid, resolveRevId revIdMap bid)
          | _, _ => pure ()
        | _ => pure ()
      origNextEff := stepOrigNextEff origNextEff ev
  let finalRevMap := revIdMap
  let finalKeptStream := keptStream
  let finalKeptOrigNextEffs := keptOrigNextEffs
  let wasGameOver := g.over
  let wasSuppressed := g.suppressInteractiveReplay
  let quietReplay := wasGameOver || wasSuppressed
  let preStopDepths := g.taskStopDepths
  let preTasks0 := g.tasks
  let mut gAcc := g.restoreProposalCheckpoint ckpt
  let preScopeTasks? : Option (Array TaskFrame) :=
    match g.tasks.findIdx? (fun f => f.proposalScopeEventsSize? == some ckpt.eventsSize) with
    | some scopeIdx =>
      let pre := g.tasks.extract 0 scopeIdx
      if pre != gAcc.tasks then some pre else none
    | none => none
  if let some preTasks := preScopeTasks? then
    gAcc := gAcc.change (.setTasks preTasks)
  if !preStopDepths.isEmpty then
    gAcc := { gAcc with taskStopDepths := preStopDepths.map (remapTaskDepth preTasks0 gAcc.tasks) }
  let needsIsolation :=
    !keptStream.isEmpty ||
      (!quietReplay && !gAcc.over && !gAcc.suppressInteractiveReplay && gAcc.postCastCleanup.isSome &&
        (gAcc.pending != .none || gAcc.currentBatch.isSome || !gAcc.tasks.isEmpty))
  if !needsIsolation then
    return gAcc
  let findEarliestIdx (g0 : Game) (target : BatchId) : Nat := Id.run do
    for i in [0:g0.events.size] do
      let some ev := g0.events[i]? | continue
      match ev with
      | .engine _ (.pauseBatch bid ..) _ =>
        if bid == target then return i
      | e =>
        if e.batch == some target then return i
    return g0.events.size
  let ckptPausedBatch? :=
    match gAcc.currentBatch with
    | some (origBid, origCause) =>
      let wasDiscard := gAcc.discardBatch.map Prod.fst == some origBid
      let origStartIdx :=
        if wasDiscard then
          (gAcc.discardBatch.map Prod.snd).getD 0
        else
          (gAcc.tasks.findSomeRev? fun
            | .work (.closeBatch b s) => if b == origBid then some s else none
            | _ => none).getD (findEarliestIdx gAcc origBid)
      some (origBid, origStartIdx, wasDiscard, origCause, gAcc.openBatch)
    | none => none
  let ckptQueuedLinkedExile := gAcc.queuedLinkedExile
  let ckptPending := gAcc.pending
  if ckptPausedBatch?.isSome then
    gAcc := gAcc.change .clearPausedBatch
  if !ckptQueuedLinkedExile.isEmpty then
    gAcc := gAcc.change .clearQueuedLinkedExile
  if ckptPending != .none then
    gAcc := gAcc.change (.pending .none)
  return (gAcc.withFreshTaskScope fun gAcc => Id.run do
    let mut gAcc := gAcc
    if !keptStream.isEmpty then
      gAcc := gAcc.replayKeptStreamCoreWith drain
        { cursor := 0
          fullKeptStream := finalKeptStream
          revMap := finalRevMap
          minPostCkptEffId := ckpt.state.nextEffectId
          suppressInteractive := quietReplay
          keptOrigNextEffs := finalKeptOrigNextEffs }
        (runBatch := if quietReplay then
          (fun g0 f =>
            let (g1, res) := g0.withBatchCoreReturn none f (suppressInteractive := true)
            (g1.flushQueuedLinkedExile (suppressInteractive := true), res))
        else runBatch)
      if !wasGameOver && !isProposalReplayPaused gAcc && gAcc.players.any (·.leftTheGame) then
        gAcc := gAcc.reconcilePostReplayDepartures (suppressInteractive := quietReplay)
    if wasGameOver || gAcc.over then
      if !isProposalReplayPaused gAcc && ckptPausedBatch?.isNone && !ckptQueuedLinkedExile.isEmpty then
        gAcc := gAcc.change (.queueLinkedExile ckptQueuedLinkedExile)
      return (gAcc, ())
    let preReplayDeparted := g.playersDepartedSinceCheckpoint ckpt
    let ckptDeparted := gAcc.playersDepartedSinceCheckpoint ckpt preReplayDeparted
    let nowSuppressed := wasSuppressed || gAcc.suppressInteractiveReplay
    if isProposalReplayPaused gAcc then
      let deferredCleanup? := if gAcc.over || nowSuppressed then none else gAcc.postCastCleanup
      if deferredCleanup?.isSome then
        gAcc := gAcc.change (.postCastCleanup none)
      if let some cleanup := deferredCleanup? then
        gAcc := gAcc.chainWork (.runPostCastCleanup cleanup)
      match ckptPausedBatch? with
      | some (origBid, origStartIdx, wasDiscard, origCause, origSnap) =>
        gAcc := gAcc.chainWork
          (.restorePausedBatch origBid origStartIdx wasDiscard origCause origSnap false ckptQueuedLinkedExile)
      | none =>
        if !ckptQueuedLinkedExile.isEmpty then
          gAcc := gAcc.chainWork (.finishLinkedExileMove ckptQueuedLinkedExile none)
      if !gAcc.over && ckptPending != .none then
        gAcc := gAcc.chainWork (.restorePending ckptPending none ckptDeparted)
      return (gAcc, ())
    if ckptPausedBatch?.isNone && !ckptQueuedLinkedExile.isEmpty then
      gAcc := gAcc.change (.queueLinkedExile ckptQueuedLinkedExile)
      if nowSuppressed then
        gAcc := gAcc.flushQueuedLinkedExile (suppressInteractive := true)
      else
        let (gAcc1, stop, _) := gAcc.withProtectedTaskPrefix fun g0 => (flushLinked g0, ())
        gAcc := drain gAcc1 stop
    if gAcc.over then
      return (gAcc, ())
    let ckptDeparted := gAcc.playersDepartedSinceCheckpoint ckpt ckptDeparted
    let nowSuppressed := nowSuppressed || gAcc.suppressInteractiveReplay
    if isProposalReplayPaused gAcc then
      let deferredCleanup? := if gAcc.over || nowSuppressed then none else gAcc.postCastCleanup
      if deferredCleanup?.isSome then
        gAcc := gAcc.change (.postCastCleanup none)
      if let some cleanup := deferredCleanup? then
        gAcc := gAcc.chainWork (.runPostCastCleanup cleanup)
      if !gAcc.over && ckptPending != .none then
        gAcc := gAcc.chainWork (.restorePending ckptPending none ckptDeparted)
      return (gAcc, ())
    if !nowSuppressed && !gAcc.over then
      let (gAcc1, stop, _) := gAcc.withProtectedTaskPrefix fun g0 => (g0.runPostCastCleanup, ())
      gAcc := drain gAcc1 stop
    if gAcc.over then
      return (gAcc, ())
    let ckptDeparted := gAcc.playersDepartedSinceCheckpoint ckpt ckptDeparted
    if gAcc.pending != .none || gAcc.afterRandom != .none || isProposalReplayPaused gAcc then
      match ckptPausedBatch? with
      | some (origBid, origStartIdx, wasDiscard, origCause, origSnap) =>
        gAcc := gAcc.chainWork
          (.restorePausedBatch origBid origStartIdx wasDiscard origCause origSnap false ckptQueuedLinkedExile)
      | none => pure ()
      if !gAcc.over && ckptPending != .none then
        gAcc := gAcc.chainWork (.restorePending ckptPending none ckptDeparted)
      return (gAcc, ())
    match ckptPausedBatch? with
    | some (origBid, _, _, origCause, origSnap) =>
      gAcc := gAcc.pauseBatchWithSnapshot origBid origCause origSnap
      if !ckptQueuedLinkedExile.isEmpty then
        gAcc := gAcc.change (.queueLinkedExile ckptQueuedLinkedExile)
    | none => pure ()
    if !gAcc.over && ckptPending != .none then
      if !ckptDeparted.isEmpty then
        gAcc := gAcc.chainWork (.restorePending ckptPending none ckptDeparted)
      else
        gAcc := gAcc.change (.pending ckptPending)
    return (gAcc, ())).1

/-- Reverse to the saved CR 734.1–734.2 proposal checkpoint, re-running batches
and flushing any CR 610.3 `linkedExile` returns from kept irreversible moves. -/
def reverseToProposalCheckpoint?With (g : Game) (drain : TrampolineDrain) : Except String Game :=
  let wasOver := g.over || g.suppressInteractiveReplay
  (g.reverseToProposalCheckpointCore?With drain
    (runBatch := fun g0 f => g0.withBatchReturn none f)
    (flushLinked := fun g0 => g0.flushQueuedLinkedExile (suppressInteractive := wasOver))).map
    (fun g0 => g0.flushQueuedLinkedExile (suppressInteractive := wasOver))

end Game
end Mtg.Engine
