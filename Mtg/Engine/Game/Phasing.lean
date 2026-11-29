import Mtg.Engine.Game.Core

/-!
# Attachments in play and phasing (CR 702.26)

Attachment queries, removing a creature from combat (CR 506.4), and
phasing out and in, including phasing attachments with their host.
-/

namespace Mtg.Engine
namespace Game

private def sbaPausedOnPhasing (g : Game) : Bool :=
  match g.pending with
  | .chooseReplacement .. | .chooseLegend .. => true
  | _ => false

/-- Collect phased-in permanents attached to `rootId` (and transitively attached
to those attachments) in breadth-first host-before-attachment order so indirect
phasing preserves each attachment's host (CR 702.26g). -/
private def indirectPhaseOutPairs (g : Game) (rootId : ObjectId) :
    Array (ObjectId × ObjectId) := Id.run do
  let mut res : Array (ObjectId × ObjectId) := #[]
  let mut queue : Array ObjectId := #[rootId]
  let mut seen : Array ObjectId := #[rootId]
  let mut qIdx := 0
  while qIdx < queue.size do
    let hostId := queue[qIdx]!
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
private def attachmentDepth (g : Game) (o : GameObject) : Nat :=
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
  if idx ≥ g.events.size then g.events.size
  else
    match g.events[idx]!.batch with
    | none => idx
    | some bid => Id.run do
      for k in [0 : idx + 1] do
        if g.events[k]!.batch == some bid then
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
      g.chainPendingReplacement (.phaseOutPermanentsLoop #[live.id] cause preSnaps none reconcile)
    else
      let openBatchPre? : Option Game :=
        if preSnaps.isEmpty && g.currentBatch.isSome && !g.openBatchObjects.isEmpty then
          some { g with
            objects := g.openBatchObjects
            players := g.openBatchPlayers
            activeEffects := g.openBatchEffects }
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
      let hadOpenBatch := g.currentBatch.isSome
      let preCtrls := if reconcile then g.capturePreControlSnapshot else #[]
      let runBody (g : Game) : Game :=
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
        if reconcile && hadOpenBatch then
          reconcileControlAfterTransitionFwd pre g (cause := some (stepCause g))
        else g
      if !reconcile then
        g.withBatchCore (some batchCause) runBody
      else if hadOpenBatch then
        (g.withBatchCore (some batchCause) runBody).flushQueuedLinkedExileFwd
      else
        let gPost := g.withBatchCore (some batchCause) runBody
        if sbaPausedOnPhasing gPost then
          gPost.chainPendingReplacement (.phaseOutPermanentsLoop #[] cause preSnaps (some preCtrls) true)
        else
          (reconcileControlWithSnapshotFwd preCtrls gPost (cause := some batchCause)).flushQueuedLinkedExileFwd

/-- Whether a phased-out permanent `o` may phase in directly rather than waiting
for a host permanent (CR 702.26g–h): either `o` phased out directly (`phasedWith == none`),
or its host left the battlefield / `o` became unattached while phased out (`CR 702.26h`). -/
private def canPhaseInDirectly (g : Game) (o : GameObject) : Bool :=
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
    (reconcile : Bool := true) : Game := Id.run do
  if sbaPausedOnPhasing g then
    if remainingIds.isEmpty && !reconcile then return g
    else return g.chainPendingReplacement (.phaseOutPermanentsLoop remainingIds cause preSnaps preCtrls reconcile)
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
        g.resolveOptionalCause cause (fallbackCtrl := g.controllerOf ordered[0]!)
          (defaultCause := .turnBased .phaseInOut)
      if !reconcile then
        return g.withBatchCore (some batchCause) fun g =>
          g.phaseOutPermanentsLoop orderedIds (cause := cause) (preSnaps := preSnaps)
            (preCtrls := some snapCtrls) (reconcile := false)
      else
        let gPost :=
          g.withBatchCore (some batchCause) fun g =>
            g.phaseOutPermanentsLoop orderedIds (cause := cause) (preSnaps := preSnaps)
              (preCtrls := some snapCtrls) (reconcile := false)
        if sbaPausedOnPhasing gPost then
          return gPost.chainPendingReplacement (.phaseOutPermanentsLoop #[] cause preSnaps (some snapCtrls) true)
        else if preCtrls.isSome || entryEvLen < gPost.events.size then
          return (reconcileControlWithSnapshotFwd snapCtrls gPost (cause := some batchCause)).flushQueuedLinkedExileFwd
        else
          return gPost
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
  let mut g := g
  for i in [0:remainingIds.size] do
    let id := remainingIds[i]!
    if let some o := g.findObject? id then
      if o.isOnBattlefield then
        g := g.phaseOut o (cause := cause) (preSnaps := preSnaps) (reconcile := false)
        if sbaPausedOnPhasing g then
          let rem := remainingIds.extract (i + 1) remainingIds.size
          g := g.chainPendingReplacement (.phaseOutPermanentsLoop rem cause preSnaps (some snapCtrls) reconcile)
          return g
  if reconcile && (preCtrls.isSome || entryEvLen < g.events.size) then
    let stepCause := g.resolveOptionalCause cause (defaultCause := .turnBased .phaseInOut)
    g := reconcileControlWithSnapshotFwd snapCtrls g (cause := some stepCause)
    if g.currentBatch.isNone then
      g := g.flushQueuedLinkedExileFwd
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
    g.chainPendingReplacement (.phaseOutPermanentsLoop (live.map (·.id)) cause #[] none true)
  else
    let preSnaps : Array (ObjectId × EventObject) :=
      g.battlefield.map (fun obj => (obj.id, g.snapshot obj))
    let withDepth := live.mapIdx (fun idx o => (g.attachmentDepth o, idx, o))
    let sorted := (withDepth.qsort (fun (d1, i1, _) (d2, i2, _) =>
      d1 < d2 || (d1 == d2 && i1 < i2))).map (fun (_, _, o) => o)
    let sortedIds := sorted.map (·.id)
    let batchCause :=
      g.resolveOptionalCause cause (fallbackCtrl := g.controllerOf sorted[0]!)
        (defaultCause := .turnBased .phaseInOut)
    let hadOpenBatch := g.currentBatch.isSome
    let startIdx := g.events.size
    let preCtrls := g.capturePreControlSnapshot
    if hadOpenBatch then
      (g.withBatchCore (some batchCause) fun g =>
        g.phaseOutPermanentsLoop sortedIds (cause := cause) (preSnaps := preSnaps)
          (preCtrls := some preCtrls) (reconcile := true)).flushQueuedLinkedExileFwd
    else
      let gPost :=
        g.withBatchCore (some batchCause) fun g =>
          g.phaseOutPermanentsLoop sortedIds (cause := cause) (preSnaps := preSnaps)
            (preCtrls := some preCtrls) (reconcile := false)
      if sbaPausedOnPhasing gPost then
        gPost.chainPendingReplacement (.phaseOutPermanentsLoop #[] cause preSnaps (some preCtrls) true)
      else if startIdx < gPost.events.size then
        (reconcileControlWithSnapshotFwd preCtrls gPost (cause := some batchCause)).flushQueuedLinkedExileFwd
      else
        gPost

/-- Phase `o` in, along with anything that phased out attached to it.
Counters and “as this enters” choices are kept. Does not trigger enters (CR 702.26c / 702.26d / 702.26g). -/
def phaseIn (g : Game) (o : GameObject) (cause : Option EventCause := none)
    (reconcile : Bool := true) : Game :=
  match g.findObject? o.id with
  | none => g
  | some live =>
    if !live.status.phasedOut || live.zone != .battlefield then g
    else if sbaPausedOnPhasing g then
      g.chainPendingReplacement
        (.phaseInControlledLoop #[live.id] cause none reconcile (allowDirectSingle := true))
    else
      let resolvedCause :=
        g.resolveOptionalCause cause (fallbackCtrl := g.controllerOf live)
          (defaultCause := .turnBased .phaseInOut)
      let hadOpenBatch := g.currentBatch.isSome
      let preCtrls := if reconcile then g.capturePreControlSnapshot else #[]
      let runBody (g : Game) : Game :=
        let pre := g
        let g := g.record (GameEvent.phasedIn g.turnNumber (g.snapshot live) false (cause := resolvedCause))
        let oName := g.name (g.object! live.id)
        let g := g.logMsg s!"{oName} phases in"
        let g := Id.run do
          let mut acc := g
          let mut queue : Array ObjectId := #[live.id]
          let mut qIdx := 0
          while qIdx < queue.size do
            let hostId := queue[qIdx]!
            qIdx := qIdx + 1
            let hostName := (acc.findObject? hostId).map acc.name |>.getD oName
            for att in acc.objects do
              if att.zone == .battlefield && att.status.phasedOut &&
                  att.status.phasedWith == some hostId && att.attachedTo == some hostId then
                acc := acc.record (GameEvent.phasedIn acc.turnNumber (acc.snapshot att) true (cause := resolvedCause))
                acc := acc.logMsg s!"{acc.name (acc.object! att.id)} phases in still attached to {hostName}"
                queue := queue.push att.id
          return acc
        if reconcile && hadOpenBatch then
          reconcileControlAfterTransitionFwd pre g (cause := some resolvedCause)
        else g
      if !reconcile then
        g.withBatchCore (some resolvedCause) runBody
      else if hadOpenBatch then
        (g.withBatchCore (some resolvedCause) runBody).flushQueuedLinkedExileFwd
      else
        let gPost := g.withBatchCore (some resolvedCause) runBody
        if sbaPausedOnPhasing gPost then
          gPost.chainPendingReplacement (.phaseInControlledLoop #[] cause (some preCtrls) true)
        else
          (reconcileControlWithSnapshotFwd preCtrls gPost (cause := some resolvedCause)).flushQueuedLinkedExileFwd

/-- Continue phasing in `remainingIds` sequentially inside the enclosing
simultaneous phase-in batch, pausing and chaining `.phaseInControlledLoop` if
a CR 616.1 / 800.4c replacement or legend choice opens (CR 502.1 / 703.4a). -/
partial def phaseInControlledLoop (g : Game) (remainingIds : Array ObjectId)
    (cause : Option EventCause := none)
    (preCtrls : Option (Array PreControlEntry) := none)
    (reconcile : Bool := true)
    (allowDirectSingle : Bool := false) : Game := Id.run do
  if sbaPausedOnPhasing g then
    if remainingIds.isEmpty && !reconcile then return g
    else
      return g.chainPendingReplacement
        (.phaseInControlledLoop remainingIds cause preCtrls reconcile allowDirectSingle)
  let singleDirectPhaseIn :=
    allowDirectSingle && remainingIds.size == 1 &&
      (g.findObject? remainingIds[0]!).any (fun o => o.zone == .battlefield && o.status.phasedOut)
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
        g.resolveOptionalCause cause (fallbackCtrl := g.controllerOf liveObjs[0]!)
          (defaultCause := .turnBased .phaseInOut)
      if !reconcile then
        return g.withBatchCore (some batchCause) fun g =>
          g.phaseInControlledLoop remainingIds (cause := cause)
            (preCtrls := some snapCtrls) (reconcile := false)
            (allowDirectSingle := singleDirectPhaseIn)
      else
        let gPost :=
          g.withBatchCore (some batchCause) fun g =>
            g.phaseInControlledLoop remainingIds (cause := cause)
              (preCtrls := some snapCtrls) (reconcile := false)
              (allowDirectSingle := singleDirectPhaseIn)
        if sbaPausedOnPhasing gPost then
          return gPost.chainPendingReplacement (.phaseInControlledLoop #[] cause (some snapCtrls) true)
        else if preCtrls.isSome || entryEvLen < gPost.events.size then
          let stepCause := gPost.resolveOptionalCause cause (defaultCause := .turnBased .phaseInOut)
          return (reconcileControlWithSnapshotFwd snapCtrls gPost (cause := some stepCause)).flushQueuedLinkedExileFwd
        else
          return gPost.flushQueuedLinkedExileFwd
  let snapCtrls := preCtrls.getD g.capturePreControlSnapshot
  let mut g := g
  for i in [0:remainingIds.size] do
    let id := remainingIds[i]!
    if let some o := g.findObject? id then
      if o.zone == .battlefield && o.status.phasedOut && (singleDirectPhaseIn || g.canPhaseInDirectly o) then
        g := g.phaseIn o (cause := cause) (reconcile := false)
        if sbaPausedOnPhasing g then
          let rem := remainingIds.extract (i + 1) remainingIds.size
          g := g.chainPendingReplacement (.phaseInControlledLoop rem cause (some snapCtrls) reconcile)
          return g
  if reconcile && (preCtrls.isSome || entryEvLen < g.events.size) then
    let stepCause := g.resolveOptionalCause cause (defaultCause := .turnBased .phaseInOut)
    g := reconcileControlWithSnapshotFwd snapCtrls g (cause := some stepCause)
    if g.currentBatch.isNone then
      g := g.flushQueuedLinkedExileFwd
  return g

/-- Whether departed player `dep`'s next turn would have begun in `g.events`
strictly after event index `sinceIdx?` (`none` when phased out prior to `g.events[0]`),
detected directly from `TurnEvent.departedTurnSkipped` events (CR 500.7 / 702.26m,n / 800.4). -/
private def departedNextTurnWouldHaveBegunSince (g : Game) (dep : PlayerId)
    (sinceIdx? : Option Nat) : Bool := Id.run do
  let start := match sinceIdx? with | some idx => idx + 1 | none => 0
  for i in [start : g.events.size] do
    match g.events[i]!.change with
    | .rules (.turn (.departedTurnSkipped p)) =>
      if p == dep || g.areTeammates p dep then return true
    | _ => pure ()
  return false

/-- Phase in every phased-out permanent `p` controlled when it phased out, plus
any phased-out permanent whose phase-out controller has left the game and whose
next turn would have begun since it phased out (or since an indirectly
phased-out attachment became orphaned, CR 502.1 / 702.26g–h,m,n / 703.4a). -/
def phaseInControlled (g : Game) (p : PlayerId) (includeTeammates : Bool := false) : Game :=
  if sbaPausedOnPhasing g then
    g.chainPendingReplacement (.phaseInControlled p includeTeammates)
  else
    let cause := some (EventCause.turnBased .phaseInOut)
    let phaseOutControllerOf (o : GameObject) : Option PlayerId × Option Nat :=
      let ctrl? :=
        o.status.phasedOutController
          |>.orElse (fun _ => g.controllerOf o)
          |>.orElse (fun _ => some ((o.defaultController.orElse (fun _ => o.controller)).getD o.owner))
      (ctrl?, o.status.phasedOutEventIdx.filter (· < g.events.size))
    let targetIds :=
      g.objects.filterMap fun o =>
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
                  match g.events[i]!.change with
                  | .rules (.permanent (.attached att newHost _)) =>
                    if att.id == some o.id then
                      if newHost == hostId then orphanIdx? := none
                      else if orphanIdx?.isNone then orphanIdx? := some i
                  | .rules (.permanent (.unattached att fromHost)) =>
                    if att.id == some o.id && fromHost == hostId && orphanIdx?.isNone then
                      orphanIdx? := some i
                  | .rules (.zone (.moved before _ .battlefield toZ _ _ _ _)) =>
                    if toZ != .battlefield && before.id == some hostId && orphanIdx?.isNone then
                      orphanIdx? := some i
                  | .rules (.zone (.ceasedToExist eo)) =>
                    if eo.id == some hostId && orphanIdx?.isNone then
                      orphanIdx? := some i
                  | _ => pure ()
                return orphanIdx?.orElse fun _ => rawSinceIdx?
            | none => rawSinceIdx?
          let shouldPhaseIn :=
            ctrl?.any (fun c => c == p || (includeTeammates && g.areTeammates c p)) ||
              match ctrl? with
              | some dep => !(g.teamMembers dep).any g.stillInGame && departedNextTurnWouldHaveBegunSince g dep sinceIdx?
              | none => false
          if shouldPhaseIn then some o.id else none
        else none
    let hadOpenBatch := g.currentBatch.isSome
    let startIdx := g.events.size
    let preCtrls := g.capturePreControlSnapshot
    if hadOpenBatch then
      (g.withBatchCore cause fun g =>
        g.phaseInControlledLoop targetIds (cause := cause)
          (preCtrls := some preCtrls) (reconcile := true)).flushQueuedLinkedExileFwd
    else
      let gPost :=
        g.withBatchCore cause fun g =>
          g.phaseInControlledLoop targetIds (cause := cause)
            (preCtrls := some preCtrls) (reconcile := false)
      if sbaPausedOnPhasing gPost then
        gPost.chainPendingReplacement (.phaseInControlledLoop #[] cause (some preCtrls) true)
      else if startIdx < gPost.events.size then
        let stepCause := gPost.resolveOptionalCause cause (defaultCause := .turnBased .phaseInOut)
        (reconcileControlWithSnapshotFwd preCtrls gPost (cause := some stepCause)).flushQueuedLinkedExileFwd
      else
        gPost.flushQueuedLinkedExileFwd

end Game
end Mtg.Engine
