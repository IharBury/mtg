import Mtg.Engine.Game.Movement

/-!
# Attachments in play and phasing (CR 702.26)

Attachment queries, removing a creature from combat (CR 506.4), and
phasing out and in, including phasing attachments with their host.
-/

namespace Mtg.Engine
namespace Game

def sbaPausedOnPhasing (g : Game) : Bool :=
  match g.pending with
  | .chooseReplacement .. | .chooseLegend .. => true
  | _ => false

/-- Run a phasing batch body inside `withBatchCore`, reconciling control changes
and flushing queued CR 610.3 linked-exile returns once the outermost batch
closes, or deferring reconciliation via `onPaused` if a CR 616.1 / 800.4c
replacement or legend choice paused the batch (CR 702.26g–h). -/
private def withPhasingBatch (g : Game) (batchCause : Option EventCause)
    (reconcile : Bool) (preCtrls : Array PreControlEntry)
    (shouldReconcile : Game → Bool)
    (flushWhenNoReconcile : Bool)
    (onPaused : Game → OpenBatchSnapshot → Game)
    (reconcileCause : Game → Option EventCause)
    (runBody : Bool → OpenBatchSnapshot → Game → Game)
    (preStateSnap? : Option OpenBatchSnapshot := none) : Game :=
  let hadOpenBatch := g.currentBatch.isSome
  let preSnap := preStateSnap?.getD g.captureOpenBatchSnapshot
  if !reconcile then
    g.withBatchCore batchCause (runBody false preSnap)
  else if hadOpenBatch then
    (g.withBatchCore batchCause (runBody true preSnap)).flushQueuedLinkedExile
  else
    let preStateG : Game :=
      match preStateSnap? with
      | some snap => g.withOpenBatchSnapshot snap snap.startIdx?
      | none => g
    let gPost := g.withBatchCore batchCause (runBody false preSnap)
    if sbaPausedOnPhasing gPost then
      onPaused gPost preSnap
    else if shouldReconcile gPost then
      (reconcileControlWithSnapshot preCtrls gPost
        (cause := reconcileCause gPost) (preState? := some preStateG)).flushQueuedLinkedExile
    else if flushWhenNoReconcile then
      gPost.flushQueuedLinkedExile
    else
      gPost

/-- Collect phased-in permanents attached to `rootId` (and transitively attached
to those attachments) in breadth-first host-before-attachment order so indirect
phasing preserves each attachment's host (CR 702.26g). -/
private def indirectPhaseOutPairs (g : Game) (rootId : ObjectId) :
    Array (ObjectId × ObjectId) := Id.run do
  let mut res : Array (ObjectId × ObjectId) := #[]
  let mut queue : Array ObjectId := #[rootId]
  let mut seen : Array ObjectId := #[rootId]
  let mut qIdx := 0
  while true do
    let some hostId := queue[qIdx]? | break
    qIdx := qIdx + 1
    for att in g.attachmentsOfId hostId do
      if att.isOnBattlefield && !seen.contains att.id then
        seen := seen.push att.id
        res := res.push (att.id, hostId)
        queue := queue.push att.id
  return res

/-- Attachment depth of `o` on `g`'s battlefield (`0` for unattached permanents,
`1 + depth(host)` for attached permanents, bounded by `g.objects.size`), so hosts
are processed before co-phasing attachments (CR 702.26g–h). -/
def attachmentDepth (g : Game) (o : GameObject) : Nat :=
  let rec go (fuel : Nat) (cur : GameObject) : Nat :=
    match fuel, cur.attachedTo.bind g.findObject? with
    | 0, _ | _, none => 0
    | fuel + 1, some host =>
      if host.zone == .battlefield then 1 + go fuel host else 0
  go g.objects.size o

/-- Earliest event index in `g.events` belonging to the batch recorded at `idx`
(scanning forward for the earliest event carrying the same `some bid` batch tag,
even across unbatched replacement prompts inside a paused batch, CR 702.26b,g–h / 800.4c). -/
def phaseOutBatchStartIdx (g : Game) (idx : Nat) : Nat :=
  match g.events[idx]? with
  | none => g.events.size
  | some ev =>
    match ev.batch with
    | none => idx
    | some bid => Id.run do
      for k in [0 : idx + 1] do
        let some e := g.events[k]? | continue
        if e.batch == some bid then
          return k
      return idx

/-- Phase `o` out, along with Auras, Equipment, and Fortifications attached to it.
Does not trigger leaves-the-battlefield abilities (CR 702.26b / 702.26d / 702.26g). -/
def phaseOut (g : Game) (o : GameObject) (cause : Option EventCause := none)
    (preSnaps : Array (ObjectId × EventObject) := #[])
    (reconcile : Bool := true) : Game :=
  match g.findObject? o.id with
  | none => g
  | some live =>
    if !live.isOnBattlefield then g
    else if sbaPausedOnPhasing g then
      g.chainWork (.phaseOutPermanentsLoop #[live.id] cause preSnaps none reconcile)
    else
      let openBatchPre? : Option Game :=
        if preSnaps.isEmpty && g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
          some { g.withObjects g.openBatch.objects with
            players := g.openBatch.players
            activeEffects := g.openBatch.effects }
        else none
      let preSnapOf? (oid : ObjectId) : Option EventObject :=
        preSnaps.findSome? (fun (sid, s) => if sid == oid then some s else none)
      let snapWithStatus (g0 : Game) (cur : GameObject) : EventObject :=
        match preSnapOf? cur.id with
        | some ps =>
          { ps with
            zone := cur.zone
            tapped := cur.status.tapped
            attacking := cur.status.attacking
            attackingTarget := cur.status.attackingTarget
            blocked := cur.status.attacking && cur.status.blocked
            blocking := !cur.status.blocking.isEmpty
            blockingIds := cur.status.blocking
            phasedOut := cur.status.phasedOut
            faceDown := cur.status.faceDown
            transformed := cur.status.transformed
            attachedTo := cur.attachedTo
            counters := cur.status.toCounterBag }
        | none =>
          let snap := g0.snapshot cur
          match openBatchPre?.bind (fun gPre => (gPre.findObject? cur.id).bind gPre.controllerOf) with
          | some preCtrl => { snap with controller := some preCtrl }
          | none => snap
      let fallbackCtrl :=
        (preSnapOf? live.id).bind (·.controller)
          |>.orElse (fun _ => openBatchPre?.bind (fun gPre => (gPre.findObject? live.id).bind gPre.controllerOf))
          |>.orElse (fun _ => g.controllerOf live)
      let batchCause :=
        g.resolveOptionalCause cause (fallbackCtrl := fallbackCtrl)
          (defaultCause := .turnBased .phaseInOut)
      let preCtrls := if reconcile then g.capturePreControlSnapshot else #[]
      g.withPhasingBatch (some batchCause) reconcile preCtrls (fun _ => true) false
        (fun gPost preSnap =>
          gPost.chainWork (.phaseOutPermanentsLoop #[] cause preSnaps (some preCtrls) true (some preSnap)))
        (fun _ => some batchCause)
        fun inOpenBatch _ g =>
          let pre := g
          let stepCause (g : Game) : EventCause :=
            g.resolveOptionalCause cause (fallbackCtrl := fallbackCtrl)
              (defaultCause := .turnBased .phaseInOut)
          let pairs := g.indirectPhaseOutPairs live.id
          let oSnap := snapWithStatus g live
          let oName := (preSnapOf? live.id).map (·.name) |>.getD (g.name live)
          -- CR 702.26g: Capture indirect attachments' pre-phase-out snapshots and host
          -- names before phasing out the host so host static abilities and
          -- `.whileSourceOnBattlefield host.id` effects remain reflected in `attSnap`.
          let preIndirect : Array (ObjectId × EventObject × String × String) :=
            pairs.filterMap fun (attId, hostId) =>
              match g.findObject? attId with
              | some att =>
                if !att.isOnBattlefield then none
                else
                  let hostName :=
                    (preSnapOf? hostId).map (·.name) |>.getD
                      ((g.findObject? hostId).map g.name |>.getD oName)
                  let attSnap := snapWithStatus g att
                  let attName := (preSnapOf? att.id).map (·.name) |>.getD (g.name att)
                  some (attId, attSnap, attName, hostName)
              | none => none
          let g := g.removeFromCombat live (cause := some (stepCause g))
          let g := g.record (GameEvent.phasedOut g.turnNumber oSnap false (cause := stepCause g))
          let g := g.logMsg s!"{oName} phases out"
          let g :=
            preIndirect.foldl (fun acc (attId, attSnap, attName, hostName) =>
              match acc.findObject? attId with
              | none => acc
              | some att =>
                if !att.isOnBattlefield then acc
                else
                  let acc := acc.removeFromCombat att (cause := some (stepCause acc))
                  acc.record (GameEvent.phasedOut acc.turnNumber attSnap true (cause := stepCause acc))
                    |>.logMsg s!"{attName} phases out attached to {hostName}") g
          if inOpenBatch then
            reconcileControlAfterTransition pre g (cause := some (stepCause g))
          else g

/-- Whether a phased-out permanent `o` may phase in directly rather than waiting
for a host permanent (CR 702.26g–h): either `o` phased out directly (`phasedWith == none`),
or its host left the battlefield / `o` became unattached while phased out (`CR 702.26h`). -/
def canPhaseInDirectly (g : Game) (o : GameObject) : Bool :=
  match o.status.phasedWith with
  | none => true
  | some hostId =>
    o.attachedTo != some hostId || !(g.findObject? hostId).any (·.isBattlefieldObject)

/-- Continue phasing out `remainingIds` sequentially inside the enclosing
simultaneous phase-out batch, pausing and chaining `.phaseOutPermanentsLoop` if
a CR 616.1 / 800.4c replacement or legend choice opens (CR 702.26g–h). -/
partial def phaseOutPermanentsLoop (g : Game) (remainingIds : Array ObjectId)
    (cause : Option EventCause := none)
    (preSnaps : Array (ObjectId × EventObject) := #[])
    (preCtrls : Option (Array PreControlEntry) := none)
    (reconcile : Bool := true)
    (preStateSnap : Option OpenBatchSnapshot := none) : Game := Id.run do
  if sbaPausedOnPhasing g then
    if remainingIds.isEmpty && !reconcile then return g
    else return g.chainWork (.phaseOutPermanentsLoop remainingIds cause preSnaps preCtrls reconcile preStateSnap)
  let entryEvLen := g.events.size
  let liveObjs :=
    if remainingIds.isEmpty then #[]
    else remainingIds.filterMap (fun id => (g.findObject? id).filter (·.isOnBattlefield))
  if !remainingIds.isEmpty && g.currentBatch.isNone then
    if liveObjs.isEmpty then
      if !reconcile || preCtrls.isNone then return g
    else
      let preSnaps :=
        if preSnaps.isEmpty && preCtrls.isNone then
          g.battlefield.map (fun obj => (obj.id, g.snapshot obj))
        else preSnaps
      let ordered :=
        if preCtrls.isNone then
          let withDepth := liveObjs.mapIdx (fun idx o => (g.attachmentDepth o, idx, o))
          (withDepth.qsort (fun (d1, i1, _) (d2, i2, _) =>
            d1 < d2 || (d1 == d2 && i1 < i2))).map (fun (_, _, o) => o)
        else liveObjs
      let orderedIds := ordered.map (·.id)
      let snapCtrls := preCtrls.getD g.capturePreControlSnapshot
      let batchCause :=
        g.resolveOptionalCause cause (fallbackCtrl := ordered[0]?.bind g.controllerOf)
          (defaultCause := .turnBased .phaseInOut)
      return g.withPhasingBatch (some batchCause) reconcile snapCtrls
        (fun gPost => preCtrls.isSome || entryEvLen < gPost.events.size) false
        (fun gPost preSnap =>
          gPost.chainWork (.phaseOutPermanentsLoop #[] cause preSnaps (some snapCtrls) true (some preSnap)))
        (fun _ => some batchCause)
        (fun _ preSnap g =>
          g.phaseOutPermanentsLoop orderedIds (cause := cause) (preSnaps := preSnaps)
            (preCtrls := some snapCtrls) (reconcile := false) (preStateSnap := some preSnap))
        (preStateSnap? := preStateSnap)
  let (remainingIds, preSnaps) :=
    if preCtrls.isNone && !liveObjs.isEmpty then
      let ps :=
        if preSnaps.isEmpty then g.battlefield.map (fun obj => (obj.id, g.snapshot obj))
        else preSnaps
      let withDepth := liveObjs.mapIdx (fun idx o => (g.attachmentDepth o, idx, o))
      let sorted := (withDepth.qsort (fun (d1, i1, _) (d2, i2, _) =>
        d1 < d2 || (d1 == d2 && i1 < i2))).map (fun (_, _, o) => o.id)
      (sorted, ps)
    else (remainingIds, preSnaps)
  let snapCtrls := preCtrls.getD g.capturePreControlSnapshot
  let snapState := preStateSnap.getD g.captureOpenBatchSnapshot
  let preLoopGame := g
  let mut g := g
  for i in [0:remainingIds.size] do
    let some id := remainingIds[i]? | continue
    if let some o := g.findObject? id then
      if o.isOnBattlefield then
        g := g.phaseOut o (cause := cause) (preSnaps := preSnaps) (reconcile := false)
        if sbaPausedOnPhasing g then
          let rem := remainingIds.extract (i + 1) remainingIds.size
          g := g.chainWork (.phaseOutPermanentsLoop rem cause preSnaps (some snapCtrls) reconcile (some snapState))
          return g
  if reconcile && (preCtrls.isSome || entryEvLen < g.events.size) then
    let stepCause := g.resolveOptionalCause cause (defaultCause := .turnBased .phaseInOut)
    let preStateG : Game :=
      match preStateSnap with
      | some snap => g.withOpenBatchSnapshot snap snap.startIdx?
      | none => preLoopGame
    g := reconcileControlWithSnapshot snapCtrls g (cause := some stepCause) (preState? := some preStateG)
    if g.currentBatch.isNone then
      g := g.flushQueuedLinkedExile
  return g

/-- Phase out all currently phased-in battlefield permanents in `targets`
simultaneously as one batch, snapshotting the target set up front and processing
hosts before co-phasing attachments so an attachment that would simultaneously
phase out directly and indirectly just phases out indirectly (CR 702.26g–h). -/
def phaseOutPermanents (g : Game) (targets : Array GameObject)
    (cause : Option EventCause := none) : Game :=
  let live := targets.filter (·.isOnBattlefield)
  if live.isEmpty then g
  else if sbaPausedOnPhasing g then
    g.chainWork (.phaseOutPermanentsLoop (live.map (·.id)) cause #[] none true)
  else
    let preSnaps : Array (ObjectId × EventObject) :=
      g.battlefield.map (fun obj => (obj.id, g.snapshot obj))
    let withDepth := live.mapIdx (fun idx o => (g.attachmentDepth o, idx, o))
    let sorted := (withDepth.qsort (fun (d1, i1, _) (d2, i2, _) =>
      d1 < d2 || (d1 == d2 && i1 < i2))).map (fun (_, _, o) => o)
    let sortedIds := sorted.map (·.id)
    let batchCause :=
      g.resolveOptionalCause cause (fallbackCtrl := sorted[0]?.bind g.controllerOf)
        (defaultCause := .turnBased .phaseInOut)
    let startIdx := g.events.size
    let preCtrls := g.capturePreControlSnapshot
    g.withPhasingBatch (some batchCause) true preCtrls
      (fun gPost => startIdx < gPost.events.size) false
      (fun gPost preSnap =>
        gPost.chainWork (.phaseOutPermanentsLoop #[] cause preSnaps (some preCtrls) true (some preSnap)))
      (fun _ => some batchCause)
      fun inOpenBatch preSnap g =>
        g.phaseOutPermanentsLoop sortedIds (cause := cause) (preSnaps := preSnaps)
          (preCtrls := some preCtrls) (reconcile := inOpenBatch) (preStateSnap := some preSnap)

/-- Phase `o` in, along with anything that phased out attached to it.
Counters and “as this enters” choices are kept. Does not trigger enters (CR 702.26c / 702.26d / 702.26g). -/
def phaseIn (g : Game) (o : GameObject) (cause : Option EventCause := none)
    (reconcile : Bool := true) (ignoreCantPhaseIn : Bool := false) : Game :=
  match g.findObject? o.id with
  | none => g
  | some live =>
    if !live.status.phasedOut || live.zone != .battlefield then g
    else if !ignoreCantPhaseIn && g.cantPhaseInByRule live then g
    else if sbaPausedOnPhasing g then
      g.chainWork
        (.phaseInControlledLoop #[live.id] cause none reconcile (allowDirectSingle := true))
    else
      let resolvedCause :=
        g.resolveOptionalCause cause (fallbackCtrl := g.controllerOf live)
          (defaultCause := .turnBased .phaseInOut)
      let preCtrls := if reconcile then g.capturePreControlSnapshot else #[]
      g.withPhasingBatch (some resolvedCause) reconcile preCtrls (fun _ => true) false
        (fun gPost preSnap =>
          gPost.chainWork (.phaseInControlledLoop #[] cause (some preCtrls) true false (some preSnap)))
        (fun _ => some resolvedCause)
        fun inOpenBatch _ g =>
          let pre := g
          let g := g.record (GameEvent.phasedIn g.turnNumber (g.snapshot live) false (cause := resolvedCause))
          let oName := (g.findObject? live.id).map g.name |>.getD (g.name live)
          let g := g.logMsg s!"{oName} phases in"
          let g := Id.run do
            let mut acc := g
            let mut queue : Array ObjectId := #[live.id]
            let mut qIdx := 0
            while true do
              let some hostId := queue[qIdx]? | break
              qIdx := qIdx + 1
              let hostName := (acc.findObject? hostId).map acc.name |>.getD oName
              for att in acc.objects do
                if att.zone == .battlefield && att.status.phasedOut &&
                    att.status.phasedWith == some hostId && att.attachedTo == some hostId then
                  acc := acc.record (GameEvent.phasedIn acc.turnNumber (acc.snapshot att) true (cause := resolvedCause))
                  let attName := (acc.findObject? att.id).map acc.name |>.getD (acc.name att)
                  acc := acc.logMsg s!"{attName} phases in still attached to {hostName}"
                  queue := queue.push att.id
            return acc
          if inOpenBatch then
            reconcileControlAfterTransition pre g (cause := some resolvedCause)
          else g

/-- Continue phasing in `remainingIds` sequentially inside the enclosing
simultaneous phase-in batch, pausing and chaining `.phaseInControlledLoop` if
a CR 616.1 / 800.4c replacement or legend choice opens (CR 502.1 / 703.4a). -/
partial def phaseInControlledLoop (g : Game) (remainingIds : Array ObjectId)
    (cause : Option EventCause := none)
    (preCtrls : Option (Array PreControlEntry) := none)
    (reconcile : Bool := true)
    (allowDirectSingle : Bool := false)
    (preStateSnap : Option OpenBatchSnapshot := none) : Game := Id.run do
  if sbaPausedOnPhasing g then
    if remainingIds.isEmpty && !reconcile then return g
    else
      return g.chainWork
        (.phaseInControlledLoop remainingIds cause preCtrls reconcile allowDirectSingle preStateSnap)
  let singleDirectPhaseIn :=
    allowDirectSingle && remainingIds.size == 1 &&
      (remainingIds[0]?.bind g.findObject?).any (fun o => o.zone == .battlefield && o.status.phasedOut)
  let entryEvLen := g.events.size
  if !remainingIds.isEmpty && g.currentBatch.isNone then
    let liveObjs := remainingIds.filterMap fun id =>
      (g.findObject? id).filter (fun o =>
        o.zone == .battlefield && o.status.phasedOut && (singleDirectPhaseIn || g.canPhaseInDirectly o))
    if liveObjs.isEmpty then
      if !reconcile || preCtrls.isNone then return g
    else
      let snapCtrls := preCtrls.getD g.capturePreControlSnapshot
      let batchCause :=
        g.resolveOptionalCause cause (fallbackCtrl := liveObjs[0]?.bind g.controllerOf)
          (defaultCause := .turnBased .phaseInOut)
      return g.withPhasingBatch (some batchCause) reconcile snapCtrls
        (fun gPost => preCtrls.isSome || entryEvLen < gPost.events.size) true
        (fun gPost preSnap =>
          gPost.chainWork (.phaseInControlledLoop #[] cause (some snapCtrls) true false (some preSnap)))
        (fun gPost => some (gPost.resolveOptionalCause cause (defaultCause := .turnBased .phaseInOut)))
        (fun _ preSnap g =>
          g.phaseInControlledLoop remainingIds (cause := cause)
            (preCtrls := some snapCtrls) (reconcile := false)
            (allowDirectSingle := singleDirectPhaseIn) (preStateSnap := some preSnap))
        (preStateSnap? := preStateSnap)
  let snapCtrls := preCtrls.getD g.capturePreControlSnapshot
  let snapState := preStateSnap.getD g.captureOpenBatchSnapshot
  let preLoopGame := g
  let mut g := g
  for i in [0:remainingIds.size] do
    let some id := remainingIds[i]? | continue
    if let some o := g.findObject? id then
      if o.zone == .battlefield && o.status.phasedOut && (singleDirectPhaseIn || g.canPhaseInDirectly o) then
        g := g.phaseIn o (cause := cause) (reconcile := false) (ignoreCantPhaseIn := !singleDirectPhaseIn)
        if sbaPausedOnPhasing g then
          let rem := remainingIds.extract (i + 1) remainingIds.size
          g := g.chainWork (.phaseInControlledLoop rem cause (some snapCtrls) reconcile false (some snapState))
          return g
  if reconcile && (preCtrls.isSome || entryEvLen < g.events.size) then
    let stepCause := g.resolveOptionalCause cause (defaultCause := .turnBased .phaseInOut)
    let preStateG : Game :=
      match preStateSnap with
      | some snap => g.withOpenBatchSnapshot snap snap.startIdx?
      | none => preLoopGame
    g := reconcileControlWithSnapshot snapCtrls g (cause := some stepCause) (preState? := some preStateG)
    if g.currentBatch.isNone then
      g := g.flushQueuedLinkedExile
  return g

/-- Whether departed player `dep`'s next turn would have begun in `g.events`
strictly after event index `sinceIdx?` (`none` when phased out prior to `g.events[0]`),
detected directly from `TurnEvent.departedTurnSkipped` events (CR 500.7 / 702.26m,n / 800.4). -/
private def departedNextTurnWouldHaveBegunSince (g : Game) (dep : PlayerId)
    (sinceIdx? : Option Nat) : Bool := Id.run do
  let start := match sinceIdx? with | some idx => idx + 1 | none => 0
  for i in [start : g.events.size] do
    let some ev := g.events[i]? | continue
    match ev.change with
    | .rules (.turn (.departedTurnSkipped p)) =>
      if p == dep || g.areTeammates p dep then return true
    | _ => pure ()
  return false

/-- Stable host-before-attachment ordering of `objs` returning their `ObjectId`s
(total `List.mergeSort` by `attachmentDepth`), so hosts always precede attached
permanents during simultaneous phase-out and phase-in (CR 702.26g–i). -/
def sortByAttachmentDepthIds (g : Game) (objs : Array GameObject) : Array ObjectId :=
  ((objs.toList.mergeSort fun a b => g.attachmentDepth a ≤ g.attachmentDepth b).map (·.id)).toArray

/-- Phased-in permanents currently controlled by `p` (or `p`'s teammates when
`includeTeammates` is true) that have the Phasing keyword ability in Layer 6,
sorted in host-before-attachment order so any permanent that would simultaneously
phase out directly and indirectly phases out indirectly (CR 502.1 / 702.26a,g–h,p /
703.4a / 805.4a–b / 810.2). -/
def untapPhaseOutTargetIds (g : Game) (p : PlayerId) (includeTeammates : Bool := false) :
    Array ObjectId :=
  let raw := g.battlefield.filter fun o =>
    (g.controllerOf o).any (fun c => c == p || (includeTeammates && g.areTeammates c p)) &&
      g.hasPhasing o
  g.sortByAttachmentDepthIds raw

/-- Phased-out permanents eligible to phase in during `p`'s untap step: permanents
that phased out under `p`'s control (or a teammate's when `includeTeammates` is
true), plus permanents whose phase-out controller left the game and whose next
turn would have begun since phase-out (or since an indirectly phased-out
attachment became orphaned), sorted in host-before-attachment order so directly
phased-out attachments see simultaneously phasing-in hosts (CR 502.1 /
702.26a,g–i,n / 703.4a / 805.4a–b / 810.2). -/
def untapPhaseInTargetIds (g : Game) (p : PlayerId) (includeTeammates : Bool := false) :
    Array ObjectId :=
  let phaseOutControllerOf (o : GameObject) : Option PlayerId × Option Nat :=
    let ctrl? :=
      o.status.phasedOutController
        |>.orElse (fun _ => g.controllerOf o)
        |>.orElse (fun _ => some ((o.defaultController.orElse (fun _ => o.controller)).getD o.owner))
    (ctrl?, o.status.phasedOutEventIdx.filter (· < g.events.size))
  let raw :=
    g.objects.filter fun o =>
      if o.zone == .battlefield && o.status.phasedOut && g.canPhaseInDirectly o && !g.cantPhaseIn o then
        let (ctrl?, rawSinceIdx?) := phaseOutControllerOf o
        let sinceIdx? : Option Nat :=
          match o.status.phasedWith with
          | some hostId =>
            -- CR 702.26h: Indirectly phased-out attachments phase in on their controller's
            -- next untap step *after* becoming unattached or their host leaving the battlefield.
            let startAt := match rawSinceIdx? with | some poIdx => poIdx + 1 | none => 0
            Id.run do
              let mut orphanIdx? : Option Nat := none
              for i in [startAt:g.events.size] do
                let some ev := g.events[i]? | continue
                match ev.change with
                | .rules (.permanent (.attached att newHost _)) =>
                  if att.id == some o.id then
                    if newHost == hostId then orphanIdx? := none
                    else if orphanIdx?.isNone then orphanIdx? := some i
                | .rules (.permanent (.unattached att fromHost)) =>
                  if att.id == some o.id && fromHost == hostId && orphanIdx?.isNone then
                    orphanIdx? := some i
                | .rules (.zone (.moved before _ .battlefield toZ ..)) =>
                  if toZ != .battlefield && before.id == some hostId && orphanIdx?.isNone then
                    orphanIdx? := some i
                | .rules (.zone (.ceasedToExist eo)) =>
                  if eo.id == some hostId && orphanIdx?.isNone then
                    orphanIdx? := some i
                | _ => pure ()
              return orphanIdx?.orElse fun _ => rawSinceIdx?
          | none => rawSinceIdx?
        ctrl?.any (fun c => c == p || (includeTeammates && g.areTeammates c p)) ||
          match ctrl? with
          | some dep => !(g.teamMembers dep).any g.stillInGame && departedNextTurnWouldHaveBegunSince g dep sinceIdx?
          | none => false
      else false
  g.sortByAttachmentDepthIds raw

/-- Phase in every phased-out permanent `p` controlled when it phased out, plus
any phased-out permanent whose phase-out controller has left the game and whose
next turn would have begun since it phased out (or since an indirectly
phased-out attachment became orphaned, CR 502.1 / 702.26g–h,m,n / 703.4a). -/
def phaseInControlled (g : Game) (p : PlayerId) (includeTeammates : Bool := false) : Game :=
  if sbaPausedOnPhasing g then
    g.chainWork (.phaseInControlled p includeTeammates)
  else
    let cause := some (EventCause.turnBased .phaseInOut)
    let targetIds := g.untapPhaseInTargetIds p (includeTeammates := includeTeammates)
    let startIdx := g.events.size
    let preCtrls := g.capturePreControlSnapshot
    g.withPhasingBatch cause true preCtrls
      (fun gPost => startIdx < gPost.events.size) true
      (fun gPost preSnap =>
        gPost.chainWork (.phaseInControlledLoop #[] cause (some preCtrls) true false (some preSnap)))
      (fun gPost => some (gPost.resolveOptionalCause cause (defaultCause := .turnBased .phaseInOut)))
      fun inOpenBatch preSnap g =>
        g.phaseInControlledLoop targetIds (cause := cause)
          (preCtrls := some preCtrls) (reconcile := inOpenBatch) (preStateSnap := some preSnap)

/-- Continue executing the simultaneous untap-step phase-out and phase-in batch
(`phaseOutIds` followed by `phaseInIds`, both computed against the pre-phasing
game state so neither set triggers or blocks the other, CR 502.1 / 702.26a,g–i /
703.4a). Pauses and chains `.untapStepPhasingLoop` if a CR 616.1 / 800.4c
replacement or legend choice opens. -/
partial def untapStepPhasingLoop (g : Game) (phaseOutIds phaseInIds : Array ObjectId)
    (cause : Option EventCause := none)
    (preSnaps : Array (ObjectId × EventObject) := #[])
    (preCtrls : Option (Array PreControlEntry) := none)
    (reconcile : Bool := true)
    (preStateSnap : Option OpenBatchSnapshot := none) : Game := Id.run do
  if sbaPausedOnPhasing g then
    if phaseOutIds.isEmpty && phaseInIds.isEmpty && !reconcile then return g
    else
      return g.chainWork
        (.untapStepPhasingLoop phaseOutIds phaseInIds cause preSnaps preCtrls reconcile preStateSnap)
  let entryEvLen := g.events.size
  if (!phaseOutIds.isEmpty || !phaseInIds.isEmpty) && g.currentBatch.isNone then
    let liveOut := phaseOutIds.filterMap fun id =>
      (g.findObject? id).filter (·.isOnBattlefield)
    let liveIn := phaseInIds.filterMap fun id =>
      (g.findObject? id).filter (fun o =>
        o.zone == .battlefield && o.status.phasedOut && g.canPhaseInDirectly o)
    if liveOut.isEmpty && liveIn.isEmpty then
      if !reconcile || preCtrls.isNone then return g
    else
      let snapCtrls := preCtrls.getD g.capturePreControlSnapshot
      let batchCause :=
        g.resolveOptionalCause cause
          (fallbackCtrl := (liveOut[0]?.orElse (fun _ => liveIn[0]?)).bind g.controllerOf)
          (defaultCause := .turnBased .phaseInOut)
      return g.withPhasingBatch (some batchCause) reconcile snapCtrls
        (fun gPost => preCtrls.isSome || entryEvLen < gPost.events.size) true
        (fun gPost preSnap =>
          gPost.chainWork (.untapStepPhasingLoop #[] #[] cause preSnaps (some snapCtrls) true (some preSnap)))
        (fun gPost => some (gPost.resolveOptionalCause cause (defaultCause := .turnBased .phaseInOut)))
        (fun _ preSnap g =>
          g.untapStepPhasingLoop phaseOutIds phaseInIds (cause := cause) (preSnaps := preSnaps)
            (preCtrls := some snapCtrls) (reconcile := false) (preStateSnap := some preSnap))
        (preStateSnap? := preStateSnap)
  let snapCtrls := preCtrls.getD g.capturePreControlSnapshot
  let snapState := preStateSnap.getD g.captureOpenBatchSnapshot
  let preLoopGame := g
  let mut g := g
  for i in [0:phaseOutIds.size] do
    let some id := phaseOutIds[i]? | continue
    if let some o := g.findObject? id then
      if o.isOnBattlefield then
        g := g.phaseOut o (cause := cause) (preSnaps := preSnaps) (reconcile := false)
        if sbaPausedOnPhasing g then
          let remOut := phaseOutIds.extract (i + 1) phaseOutIds.size
          g := g.chainWork (.untapStepPhasingLoop remOut phaseInIds cause preSnaps (some snapCtrls) reconcile (some snapState))
          return g
  for i in [0:phaseInIds.size] do
    let some id := phaseInIds[i]? | continue
    if let some o := g.findObject? id then
      if o.zone == .battlefield && o.status.phasedOut && g.canPhaseInDirectly o then
        g := g.phaseIn o (cause := cause) (reconcile := false) (ignoreCantPhaseIn := true)
        if sbaPausedOnPhasing g then
          let remIn := phaseInIds.extract (i + 1) phaseInIds.size
          g := g.chainWork (.untapStepPhasingLoop #[] remIn cause preSnaps (some snapCtrls) reconcile (some snapState))
          return g
  if reconcile && (preCtrls.isSome || entryEvLen < g.events.size) then
    let stepCause := g.resolveOptionalCause cause (defaultCause := .turnBased .phaseInOut)
    let preStateG : Game :=
      match preStateSnap with
      | some snap => g.withOpenBatchSnapshot snap snap.startIdx?
      | none => preLoopGame
    g := reconcileControlWithSnapshot snapCtrls g (cause := some stepCause) (preState? := some preStateG)
    if g.currentBatch.isNone then
      g := g.flushQueuedLinkedExile
  return g

/-- CR 502.1 / 702.26a,g–i,n,p / 703.4a / 805.4a–b / 810.2: Untap-step phasing
turn-based action. Simultaneously phases out all phased-in permanents with
phasing controlled by `p` (or `p`'s team when `includeTeammates` is true) and
phases in all phased-out permanents that had phased out under their control
(plus orphaned/departed-controller permanents per CR 702.26n) in one atomic
`TurnBasedAction.phaseInOut` batch before untapping. -/
def untapStepPhasing (g : Game) (p : PlayerId) (includeTeammates : Bool := false) : Game :=
  if sbaPausedOnPhasing g then
    g.chainWork (.untapStepPhasing p includeTeammates)
  else
    let phaseOutIds := g.untapPhaseOutTargetIds p (includeTeammates := includeTeammates)
    let phaseInIds := g.untapPhaseInTargetIds p (includeTeammates := includeTeammates)
    if phaseOutIds.isEmpty && phaseInIds.isEmpty then g
    else
      let cause := some (EventCause.turnBased .phaseInOut)
      let preSnaps : Array (ObjectId × EventObject) :=
        if phaseOutIds.isEmpty then #[]
        else g.battlefield.map (fun obj => (obj.id, g.snapshot obj))
      let startIdx := g.events.size
      let preCtrls := g.capturePreControlSnapshot
      g.withPhasingBatch cause true preCtrls
        (fun gPost => startIdx < gPost.events.size) true
        (fun gPost preSnap =>
          gPost.chainWork (.untapStepPhasingLoop #[] #[] cause preSnaps (some preCtrls) true (some preSnap)))
        (fun gPost => some (gPost.resolveOptionalCause cause (defaultCause := .turnBased .phaseInOut)))
        fun inOpenBatch preSnap g =>
          g.untapStepPhasingLoop phaseOutIds phaseInIds (cause := cause) (preSnaps := preSnaps)
            (preCtrls := some preCtrls) (reconcile := inOpenBatch) (preStateSnap := some preSnap)

end Game
end Mtg.Engine
