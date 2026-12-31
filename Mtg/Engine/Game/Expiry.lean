import Mtg.Engine.Game.Movement

/-!
# Continuous-effect lifecycle, expiry, and counter helpers (`Game.Expiry`)

Higher-level continuous-effect creation, duration-specific expiry, copy/control
restoration, and counter-put helpers built directly on `Movement` (which ties
the `Expiry.Core` ↔ `Movement` knot with zero `@[extern]` forward hooks).
-/

namespace Mtg.Engine
namespace Game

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
          s!"{g.name o} can't be blocked by creatures {g.playerName chosen} controls this turn"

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
    if effs.size > 1 then (g.withBatchCore cause applyAll).flushQueuedLinkedExile
    else (applyAll g).flushQueuedLinkedExile

/-- Record and apply the expiration of the earliest active continuous effect
equal to `eff` (CR 611). When no such effect is active, nothing is recorded
and nothing is rolled back. -/
def expireEffect (g : Game) (eff : ContinuousEffect)
    (cause : Option EventCause := none) : Game :=
  match g.activeEffects.find? (fun (_, e) => e == eff) with
  | some (eid, _) => g.expireEffectById eid (cause := cause)
  | none => g


/-- Expire every until-end-of-turn continuous effect on `o`, each under its
own `EffectId` (CR 514.2). -/
def expireObjectUntilEotEffects (g : Game) (o : GameObject) : Game :=
  g.expireMatching (fun e => effectEndsAtCleanup e && effectObject? e == some o.id)
    (cause := some (.turnBased .cleanupClear))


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
    | .untilEndOfNextTurnOf q | .untilEndOfStepOnNextTurnOf q _ | .untilNextStepOf q _ | .duringNextTurnOf q _ =>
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
    | .layered _ (.control _) (.whileSourceHasCounter s _)
    | .layered _ (.control _) (.whileControlledBy s _)
    | .layered _ (.control _) (.whileAttached s _) => s == srcId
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

/-- Expire every active continuous effect whose duration satisfies `pred`,
routing `.copy`, `.commandEmblem`, `.control`, and remaining effects through
`expireEffectSet` (CR 611.2a). -/
def expireEffectsByDuration (g : Game) (pred : EffectId → EffectDuration → Bool)
    (cause : Option EventCause) : Game :=
  g.expireEffectSet
    (fun _ eid e =>
      pred eid e.duration &&
        match e with
        | .permission _ (.playFromExile _ perm) _ => !perm.fromAdventure && !perm.whileExiled
        | _ => true)
    { cause := cause
      includePhasedOut := true
      openBatch := true
      reconcileControl := true
      flushLinkedExile := true
      controlLogStyle := .revertsTo }

/-- Expire continuous effects whose duration is `.whileTapped srcId` (when `srcId`
untaps, CR 611.2b), routing copies, emblems, control changes, and CR 800.4c
reconciliation simultaneously through `expireEffectSet`. Callers that record the
untap event first pass the pre-untap state via `preState?` so copy-end logs,
control-reversion logs, and CR 800.4c reconciliation observe `.whileTapped`
effects as active before the untap transition. -/
def expireWhileTappedEffects (g : Game) (srcId : ObjectId)
    (cause : Option EventCause := some (.gameRule .leavingZone))
    (preState? : Option Game := none) : Game :=
  let pred (_ : Game) (_ : EffectId) (e : ContinuousEffect) : Bool :=
    match e.duration with
    | .whileTapped s => s == srcId
    | _ => false
  g.expireEffectSet pred {
    cause := cause
    defaultCause := .gameRule .leavingZone
    preState? := preState?
    includePhasedOut := false
    openBatch := true
    reconcileControl := true
    flushLinkedExile := true
    controlLogStyle := .returnsTo
  }

/-- Expire continuous effects whose duration is `.whileAttached attId oldHost` when
`attId` becomes unattached (`currentHost? = none`) or reattaches to a different host
(`currentHost? = some newHost` with `newHost != oldHost`) (CR 611.2b; Eriette,
Assimilation Aegis). -/
def expireWhileAttachedEffects (g : Game) (attId : ObjectId)
    (currentHost? : Option ObjectId := none)
    (cause : Option EventCause := some (.gameRule .leavingZone))
    (preState? : Option Game := none) : Game :=
  let pred (_ : Game) (_ : EffectId) (e : ContinuousEffect) : Bool :=
    match e.duration with
    | .whileAttached a h => a == attId && currentHost? != some h
    | _ => false
  g.expireEffectSet pred {
    cause := cause
    defaultCause := .gameRule .leavingZone
    preState? := preState?
    includePhasedOut := false
    openBatch := true
    reconcileControl := true
    flushLinkedExile := true
    controlLogStyle := .returnsTo
  }

/-- Attach `src` to `host` via `attachSourceTo`, immediately expiring any
`.whileAttached src.id oldHost` effects if `src` moved off a different host. -/
def attachSourceToWithExpiry (g : Game) (src host : GameObject)
    (cause : Option EventCause := none) : Game :=
  let pre := g
  let prevHost? := (g.findObject? src.id).bind (·.attachedTo)
  let g := g.attachSourceTo src host (cause := cause)
  if prevHost?.isSome && prevHost? != some host.id then
    g.expireWhileAttachedEffects src.id (currentHost? := some host.id)
      (cause := cause) (preState? := some pre)
  else g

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
    | .whileSourceOnBattlefield src | .whileTapped src | .untilSourceLeaves src
    | .whileSourceHasCounter src _ | .whileControlledBy src _
    | .whileAttached src _ =>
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
def setPlayerControl (g : Game) (you them : PlayerId) (onNextTurn : Bool := false)
    (combatOnly : Bool := false) (extraTurnAfter : Bool := false) : Game :=
  if !g.stillInGame you || !g.stillInGame them then g
  else
    let windowStr := if combatOnly then "during their next combat phase" else "during their next turn"
    let g :=
      g.createEffect (.playerControl you them onNextTurn combatOnly extraTurnAfter)
        |>.logMsg
          s!"{g.playerName you} controls {g.playerName them} {windowStr}"
    match g.players.find? (fun pl => g.areTeammates them pl.id) with
    | some mate =>
      if mate.id == you then g
      else
        g.logMsg
          s!"{g.playerName you} also controls {mate.name} (Two-Headed Giant team)"
    | none => g

/-- Format and append the post-replacement log message for putting `k` counters
of `kind` onto `o` (now at `after` total counters of `kind`). -/
def logPutCounters (g : Game) (o : GameObject) (kind : CounterKind)
    (k : Nat) (after : Nat) (logKind : PutCounterLog) : Game :=
  if k == 0 then g
  else
    let cName := kind.oracleName
    let oName :=
      if o.zone == .exile && o.status.faceDown then "a face-down exiled card"
      else g.name o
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
      let pName := (g.playerName player)
      g.logMsg s!"{pName} puts {kind.countersPhrase k} on {oName}"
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
    ).flushQueuedLinkedExile


end Game
end Mtg.Engine
