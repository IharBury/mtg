import Mtg.Engine.Game.Combat
import Mtg.Engine.Game.Phasing
import Mtg.Engine.Game.Pumps

/-!
# Turn structure (CR 500 / 514)

End-of-turn and cleanup clearing (CR 514.2), discarding to maximum hand
size, expiring play permissions and until-next-turn effects, starting
the next turn, `beginStep`, and step advancement.
-/

namespace Mtg.Engine
namespace Game

/-- Expire effects lasting until the end of `st` (CR 500.5). -/
def expireAtStepEnd (g : Game) (st : Step) : Game :=
  g.expireEffectsByDuration
    (fun eid d =>
      d == .untilEndOfStepOrPhase (.step st) ||
        match d with
        | .untilEndOfStepOnNextTurnOf q (.step s) =>
          s == st && (g.activePlayer == q || g.areTeammates g.activePlayer q) &&
            g.hasTurnBegunSince eid q
        | _ => false)
    (some (.turnBased .expireAtStepEnd))

/-- Expire effects lasting until the end of `ph` or (for `.combat`) until end of combat
(CR 500.5 / 500.5a / 511.2). -/
def expireAtPhaseEnd (g : Game) (ph : Phase) : Game :=
  let g := g.expireEffectsByDuration
    (fun eid d =>
      d == .untilEndOfStepOrPhase (.phase ph) ||
        (match d with
         | .untilEndOfStepOnNextTurnOf q (.phase p2) =>
           p2 == ph && (g.activePlayer == q || g.areTeammates g.activePlayer q) &&
             g.hasTurnBegunSince eid q
         | _ => false) ||
        (ph == .combat &&
          (d == .untilEndOfCombat ||
            match d with
            | .duringNextCombat t targetC => g.turnNumber == t && g.combatPhasesBegunThisTurn t >= targetC
            | _ => false)))
    (some (.turnBased .expireAtStepEnd))
  if ph != .combat then g
  else
    let cause := some (EventCause.turnBased .expireAtStepEnd)
    let expiredCtrl := g.activeEffects.filter fun (eid, e) =>
      match e with
      | .playerRule _ (.controlsPlayer them true true _) _ => g.hasCombatEndedSince eid them
      | _ => false
    expiredCtrl.foldl (fun acc (eid, _) => acc.expireEffectById eid (cause := cause)) g

/-- Expire effects lasting until `ph` begins (CR 500.4 / 702.57b). -/
def expireAtPhaseBegin (g : Game) (ph : Phase) : Game :=
  g.expireEffectsByDuration
    (fun _ d =>
      match d with
      | .untilStepOrPhase (.phase p) => p == ph
      | .untilLeaveHandOrNonUpkeep _ => ph != .beginning
      | _ => false)
    (some (.turnBased .expireAtStepBegin))

/-- Expire effects lasting until `st` begins (CR 500.4 / 702.57b). -/
def expireAtStepBegin (g : Game) (st : Step) : Game :=
  g.expireEffectsByDuration
    (fun _ d =>
      match d with
      | .untilStepOrPhase (.step s) => s == st
      | .untilNextStepOf p s => s == st && (g.activePlayer == p || g.areTeammates g.activePlayer p)
      | .untilLeaveHandOrNonUpkeep _ => st != .upkeep
      | _ => false)
    (some (.turnBased .expireAtStepBegin))

/-- Record `TurnEvent.stepEnded st` and expire effects ending with `st` (CR 500.5). -/
def recordStepEnded (g : Game) (st : Step) : Game :=
  g.withBatch none fun g =>
    let g :=
      if st == .upkeep then
        -- CR 702.30a: Clear echoUnpaid on permanents that were already under the active team's
        -- control at the beginning of this upkeep (covering countered echo triggers), while
        -- exempting permanents that entered or came under the active team's control during this upkeep.
        let upkeepStartIdx : Nat := Id.run do
          let mut i := g.events.size
          while i > 0 do
            i := i - 1
            if let some ev := g.events[i]? then
              if ev.turn == g.turnNumber then
                match ev.change with
                | .rules (.turn (.stepBegan .upkeep _)) => return i
                | _ => pure ()
          return g.events.size
        let gainedControlDuringUpkeep (o : GameObject) : Bool :=
          o.status.echoControlEventIdx.any (· ≥ upkeepStartIdx) ||
          (g.events.extract upkeepStartIdx g.events.size).any fun ev =>
            match ev.change with
            | .rules (.zone (.moved _ after _ .battlefield ..)) => after.id == some o.id
            | .rules (.zone (.created eo _)) => eo.zone == .battlefield && eo.id == some o.id
            | _ => false
        (g.battlefield.filter fun o =>
          o.status.echoUnpaid && (g.controllerOf o).any g.isOnActiveTeam &&
            !gainedControlDuringUpkeep o).foldl (fun g o =>
              g.record (GameEvent.designation g.turnNumber (g.snapshot o) .echoUnpaid false
                (cause := .turnBased .cleanupClear))) g
      else g
    (g.record (GameEvent.stepEnded g.turnNumber st
      (cause := some (.gameRule .stepAdvance)))).expireAtStepEnd st

/-- Record `TurnEvent.phaseEnded ph` and expire effects ending with `ph` (CR 500.5 / 511.2). -/
def recordPhaseEnded (g : Game) (ph : Phase) : Game :=
  g.withBatch none fun g =>
    (g.record (GameEvent.phaseEnded g.turnNumber ph
      (cause := some (.gameRule .stepAdvance)))).expireAtPhaseEnd ph

/-- Record `TurnEvent.phaseBegan ph` and expire effects lasting until `ph` begins (CR 500.4 / 702.57b). -/
def recordPhaseBegan (g : Game) (ph : Phase) : Game :=
  let hasExpiry := g.activeEffects.any fun (_, e) =>
    match e.duration with
    | .untilStepOrPhase (.phase p) => p == ph
    | .untilLeaveHandOrNonUpkeep _ => ph != .beginning
    | _ => false
  let body (g : Game) : Game :=
    (g.record (GameEvent.phaseBegan g.turnNumber ph
      (cause := some (.gameRule .stepAdvance)))).expireAtPhaseBegin ph
  if hasExpiry then g.withBatch none body else body g

/-- Record `TurnEvent.stepBegan st` and expire effects lasting until `st` begins (CR 500.4 / 702.57b). -/
def recordStepBegan (g : Game) (st : Step) : Game :=
  let hasExpiry := g.activeEffects.any fun (_, e) =>
    match e.duration with
    | .untilStepOrPhase (.step s) => s == st
    | .untilNextStepOf p s => s == st && (g.activePlayer == p || g.areTeammates g.activePlayer p)
    | .untilLeaveHandOrNonUpkeep _ => st != .upkeep
    | _ => false
  let body (g : Game) : Game :=
    (g.record (GameEvent.stepped g.turnNumber st g.activePlayer)).expireAtStepBegin st
  if hasExpiry then g.withBatch none body else body g

/-- Expire play-from-exile permissions as `endingPlayer`'s turn ends (CR 611.2 /
800.4i / 805.4 / 810.2). -/
def expirePlayPermissions (g : Game) (endingPlayer : PlayerId)
    (cause : Option EventCause := some (.turnBased .cleanupClear))
    (preState? : Option Game := none) : Game :=
  let pre := preState?.getD g
  let departed := cause == some (.turnBased .expireAtStepBegin)
  let run (g : Game) : Game :=
    g.activeEffects.foldl (fun g (eid, e) =>
      match e with
      | .permission p (.playFromExile _ perm) d =>
        if perm.fromAdventure || perm.whileExiled then g
        else
          let grantee := p.getD perm.player
          let expires :=
            match d with
            | .untilEndOfTurn =>
              (departed && grantee == endingPlayer) ||
                (!departed && g.isSharedTurnFinalSeat &&
                  (grantee == endingPlayer || g.areTeammates grantee endingPlayer))
            | .untilEndOfNextTurnOf q =>
              if departed then
                !(g.teamMembers endingPlayer).any g.stillInGame &&
                  (q == endingPlayer || g.areTeammates q endingPlayer)
              else
                (q == endingPlayer || g.areTeammates q endingPlayer) &&
                  g.isSharedTurnFinalSeat && g.hasTurnBegunSince eid q
            | .untilEndOfStepOnNextTurnOf q _ =>
              departed && !(g.teamMembers endingPlayer).any g.stillInGame &&
                (q == endingPlayer || g.areTeammates q endingPlayer)
            | _ => false
          if expires then g.expireEffectById eid (cause := cause) (preState? := some pre)
          else g
      | _ => g) g
  if g.currentBatch.isNone then g.withBatchCore cause run else run g

/-- Expire play-from-exile permissions ending at cleanup for both `endingPlayer`
(including `.untilEndOfNextTurnOf` where their turn has begun) and every other
player still in the game whose cleanup-ending play-from-exile permissions expire
as the turn ends (CR 514.2 / 800.4i). -/
private def expireTurnEndPlayPermissions (g : Game) (endingPlayer : PlayerId)
    (cause : Option EventCause) (preState? : Option Game := none) : Game :=
  let pre := preState?.getD g
  let g := g.expirePlayPermissions endingPlayer (cause := cause) (preState? := some pre)
  g.players.foldl (fun g pl =>
    if pl.id != endingPlayer && g.stillInGame pl.id then
      g.activeEffects.foldl (fun g (eid, e) =>
        match e with
        | .permission p (.playFromExile _ perm) d =>
          if !d.endsAtCleanup || perm.fromAdventure || perm.whileExiled || p.getD perm.player != pl.id then g
          else g.expireEffectById eid (cause := cause) (preState? := some pre)
        | _ => g) g
    else g) g

/-- Clear “once each turn” activation counts and `"this turn"` / `"until end of turn"`
player rules, permissions, and delayed triggers as a turn ends (CR 514.2 / 805.4 / 810.2). -/
def clearTurnActivations (g : Game) : Game :=
  if !g.isSharedTurnFinalSeat then g
  else
    let cause := some (EventCause.turnBased .cleanupClear)
    Id.run do
      let mut g := g
      g := g.expireAll .powerUpsForbiddenThisTurn (cause := cause)
      g := g.expireMatching (fun | .playerRule _ .pendingFreeRGCreature .untilEndOfTurn => true | _ => false) (cause := cause)
      -- Stingcaster Mage: flashback granted until end of turn ends.
      g := g.expireMatching (fun
        | .permission _ (.flashback _ _) .untilEndOfTurn => true
        | .permission _ (.harmonize _) .untilEndOfTurn => true
        | _ => false) (cause := cause)
      -- Keep departed players' last-known this-turn rules until their skipped turn (CR 800.4i).
      g := g.expireMatching (fun
        | .playerRule _ (.controlsPlayer _ true _ _) _ => false
        | .playerRule p _ d => d.endsAtCleanup && g.stillInGame p
        | _ => false) (cause := cause)
      let expiredDt := g.delayedTriggers.filter (fun dt =>
        g.stillInGame dt.controller &&
        (match dt.kind with
         | .onAttackThisTurn _
         | .copyNextInstantSorceryThisTurn _
         | .generic _ _ _ _ _ .untilEndOfTurn _ _ => true
         | .generic _ _ _ _ _ (.whilePlayerHasCounter p k) _ _ =>
           !(g.findPlayer? p).any (fun pl => pl.counterCount k > 0) || !g.stillInGame p
         | .generic _ _ _ _ _ (.whilePlayerIsMonarch p) _ _ =>
           !(g.findPlayer? p).any (·.isMonarch) || !g.stillInGame p
         | _ => false))
      for dt in expiredDt do
        g := g.record (GameEvent.delayedTriggerExpired g.turnNumber dt (.turnBased .cleanupClear))
      return g

def clearEOT (g : Game) : Game :=
  if !g.isSharedTurnFinalSeat then g
  else
    g.withBatch none fun g =>
      let cause := some (EventCause.turnBased .cleanupClear)
      Id.run do
        let mut g := g
        g := g.expireAll .creaturesWithoutFlyingCantBlockUntilEot (cause := cause)
        g := g.expireAll .powerUpsForbiddenThisTurn (cause := cause)
        g := g.expireMatching (fun | .playerRule _ .assignCombatDamageEqualToughness .untilEndOfTurn => true | _ => false)
          (cause := cause)
        g := g.expireMatching (fun
          | .replacement _ .untilEndOfTurn | .prevention _ .untilEndOfTurn => true
          | _ => false) (cause := cause)
        -- Each control-changing, copy, and command-emblem effect ending at EOT
        -- shares one outer pre-expiry snapshot (CR 514.2 / 613.7 / 800.4c).
        let pre := g
        let endsAtEot (eid : EffectId) (d : EffectDuration) : Bool :=
          d.endsAtCleanup ||
            match d with
            | .untilEndOfNextTurnOf q =>
              (q == pre.activePlayer || pre.areTeammates q pre.activePlayer) &&
                pre.isSharedTurnFinalSeat && pre.hasTurnBegunSince eid q
            | .duringNextTurnOf q createdTurn =>
              pre.turnNumber > createdTurn &&
                (q == pre.activePlayer || pre.areTeammates q pre.activePlayer) &&
                pre.isSharedTurnFinalSeat
            | _ => false
        g := g.expireEffectSet (fun _ eid e => endsAtEot eid (e.duration)) {
          cause := cause
          preState? := some pre
          includePhasedOut := true
          openBatch := false
          reconcileControl := true
          reconcileIfEmpty := true
          flushLinkedExile := false
          controlLogStyle := .revertsTo
          expireRemaining := false
        }
        g := g.expireTurnEndPlayPermissions g.activePlayer (cause := cause) (preState? := some pre)
        g := g.clearTurnActivations
        for o in g.battlefield do
          -- Ending a control effect can exile the permanent (CR 800.4c).
          match g.findObject? o.id with
          | none => pure ()
          | some cur =>
            g := g.expireObjectUntilEotEffects cur
        g := g.activeEffects.foldl (fun acc (eid, e) =>
          match e with
          | .layered _ (.copy ..) _ | .layered _ (.control _) _
          | .permission _ (.playFromExile ..) _ => acc
          | _ =>
            match e.duration with
            | .untilEndOfNextTurnOf q =>
              if (q == acc.activePlayer || acc.areTeammates q acc.activePlayer) &&
                  acc.isSharedTurnFinalSeat && acc.hasTurnBegunSince eid q then
                acc.expireEffectById eid (cause := cause)
              else acc
            | .duringNextTurnOf q createdTurn =>
              if acc.turnNumber > createdTurn &&
                  (q == acc.activePlayer || acc.areTeammates q acc.activePlayer) &&
                  acc.isSharedTurnFinalSeat then
                acc.expireEffectById eid (cause := cause)
              else acc
            | _ => acc) g
        g := g.expireMatching (fun
          | .layered _ (.copy ..) _ | .layered _ (.control _) _ => false
          | .layered _ _ d | .gameRule _ d => d.endsAtCleanup
          | _ => false) (cause := cause)
        -- CR 514.2 / 702.26d: remove marked damage from all permanents, including phased-out ones,
        -- except phased-in permanents protected by a `damageNotRemovedDuringCleanup` static
        -- (Ancient Adamantoise; phased-out permanents still lose marked damage per FIN ruling).
        let keepsCleanupDamage (o : GameObject) : Bool :=
          !o.status.phasedOut &&
            g.anyBattlefieldStaticRule fun src srcCtrl outerScope? r =>
              match r with
              | .game (.damageNotRemovedDuringCleanup subj) =>
                g.ruleScopeMatches src srcCtrl o outerScope? subj
              | _ => false
        let damagedIds :=
          (g.objects.filter (fun o =>
            o.zone == .battlefield && o.status.damage != 0 && !keepsCleanupDamage o)).map (·.id)
        if !damagedIds.isEmpty then
          g := g.record (GameEvent.damageMarkedCleared g.turnNumber damagedIds
            (cause := .turnBased .cleanupClear))
        -- CR 514.2 / 702.171b: clear saddled designation on all battlefield permanents at cleanup.
        for o in g.objects.filter (fun o => o.zone == .battlefield && o.status.saddled) do
          g := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .saddled false
            (cause := .turnBased .cleanupClear))
        -- CR 514.2 / 701.19a: clear all unused regeneration shields at cleanup.
        let regenIds :=
          (g.objects.filter (fun o => o.zone == .battlefield && o.status.regenerationShields > 0)).map (·.id)
        if !regenIds.isEmpty then
          g := g.record (GameEvent.regenerationShieldsCleared g.turnNumber regenIds
            (cause := .turnBased .cleanupClear))
        return g

/-- Discard `ids` during cleanup (CR 514.1), pausing and chaining
`.finishPostStep .discardCleanupIds` if a discard replacement opens
`Pending.chooseReplacement`. -/
def discardCleanupIds (g : Game) (p : PlayerId) (ids : Array ObjectId) : Game := Id.run do
  if g.sbaPaused then
    return g.chainWork (.finishPostStep (.discardCleanupIds p ids none))
  let mut g := g
  for h : i in [0:ids.size] do
    let id := ids[i]'h.upper
    if let some pl := g.findPlayer? p then
      if pl.hand.contains id then
        match g.findObject? id with
        | some card =>
          if isDiscardableCard card then
            let name := g.name card
            let owner := card.owner
            let (g', _) := g.move id (.graveyard owner) none (verb := some .discard) (actor := some p)
              (cause := some (.turnBased .cleanupDiscard))
            g := g'
            if g.sbaPaused then
              let rem := ids.extract (i + 1) ids.size
              g := g.chainWork
                (.finishPostStep (.discardCleanupIds p rem (some (id, owner))))
              return g
            if (g.followMovedToZone? id (· == .graveyard owner)).isSome then
              g := g.logMsg s!"{pl.name} discards {name} (cleanup)"
        | none => pure ()
  return g

/-- Discard down to maximum hand size (CR 514.1). This turn-based action does
not use the stack; the engine discards from the back of the hand array. -/
def discardToMaxHandSize (g : Game) : Game :=
  let handIds := g.discardableHandIds g.activePlayer
  let extra :=
    match g.effectiveMaxHandSize g.activePlayer with
    | some maxHandSize => handIds.size - maxHandSize
    | none => 0
  if extra == 0 then g
  else
    let ids := (handIds.extract (handIds.size - extra) handIds.size).reverse
    g.withBatch (some (.turnBased .cleanupDiscard)) fun g =>
      g.discardCleanupIds g.activePlayer ids

/-- End goad designations placed by `p` (or `p`'s teammate when `includeTeammates`
is true, CR 805.4 / 810.2) as `p`'s next turn begins (CR 701.15a). -/
def expireGoadedFor (g : Game) (p : PlayerId) (includeTeammates : Bool := false) : Game :=
  g.battlefield.foldl (fun g o =>
    let matching := o.status.goadedUntilNextTurnOf.filter fun q =>
      q == p || (includeTeammates && g.areTeammates q p)
    matching.foldl (fun acc q =>
      let cur := (acc.findObject? o.id).getD o
      acc.record (GameEvent.designation acc.turnNumber (acc.snapshot cur) (.goaded q) false
        (cause := .turnBased .expireAtStepBegin))) g) g

/-- Expire active effects whose duration is `.untilNextTurnOf` `p` (or teammates
when `includeTeammates`): command emblems, control-change effects (unless
`skipControl`), non-adventure play-from-exile permissions, and remaining
`.untilNextTurnOf` effects, skipping copies, `.protectionFromEverything`,
self-`.protectionFrom`, and `.lifeCantChange` (CR 611.2a / 805.4 / 810.2). -/
def expireUntilTurnCommandEffects (g : Game) (p : PlayerId) (includeTeammates : Bool := false)
    (skipControl : Bool := false) (skipLogIds : Array ObjectId := #[])
    (preState? : Option Game := none) : Game :=
  let matchesTurnOf (q : PlayerId) : Bool :=
    q == p || (includeTeammates && g.areTeammates q p)
  let cause := some (EventCause.turnBased .expireAtStepBegin)
  let pred (_ : Game) (_ : EffectId) (e : ContinuousEffect) : Bool :=
    match e with
    | .layered _ (.copy ..) _ => false
    | .layered _ (.control _) (.untilNextTurnOf q) => !skipControl && matchesTurnOf q
    | .layered _ (.control _) _ => false
    | .playerRule q .lifeCantChange (.untilNextTurnOf q')
    | .playerRule q .protectionFromEverything (.untilNextTurnOf q')
    | .playerRule q (.protectionFrom _ _ _) (.untilNextTurnOf q')
    | .playerRule q (.hexproof _ _ _) (.untilNextTurnOf q') =>
      q != q' && matchesTurnOf q'
    | .playerRule _ .lifeCantChange _ => false
    | .permission _ (.playFromExile _ perm) (.untilNextTurnOf q) =>
      !perm.fromAdventure && !perm.whileExiled && matchesTurnOf q
    | e =>
      match e.duration with
      | .untilNextTurnOf q => matchesTurnOf q
      | _ => false
  let g := g.expireEffectSet pred {
    cause := cause
    preState? := preState?
    extraSkipIds := skipLogIds
    computeCoDeparting := !skipControl
    includePhasedOut := true
    openBatch := true
    reconcileControl := !skipControl
    reconcileIfEmpty := !skipControl
    flushLinkedExile := !skipControl
    controlLogStyle := if skipControl then .none else .revertsTo
    expireCopy := false
    expireControl := !skipControl
    expireEmblems := true
    expireRemaining := true
  }
  let expiredDt := g.delayedTriggers.filter (fun dt =>
    match dt.kind with
    | .generic _ _ _ _ _ (.untilNextTurnOf q) _ _ => matchesTurnOf q
    | _ => false)
  expiredDt.foldl (fun acc dt =>
    acc.record (GameEvent.delayedTriggerExpired acc.turnNumber dt (.turnBased .expireAtStepBegin))) g

/-- Expire effects that last until `p`'s next turn (CR 800.4m) and clear
that player's last-turn information (CR 800.4i). -/
def expireUntilNextTurnEffects (g : Game) (p : PlayerId) : Game :=
  if g.over then g
  else
  g.withBatch none fun g =>
    let cause := some (EventCause.turnBased .expireAtStepBegin)
    let teamHasLiving := g.players.any (fun m => g.stillInGame m.id && g.areTeammates p m.id)
    let matchesDeparted (q : PlayerId) : Bool :=
      q == p || (!teamHasLiving && g.areTeammates q p)
    let targets : Array PlayerId :=
      if teamHasLiving then #[p] else g.teamMembers p
    let g :=
      if teamHasLiving then g
      else targets.foldl (fun acc t => acc.expireGoadedFor t) g
    let pre := g
    let g :=
      if teamHasLiving then g
      else
        let pred (_ : Game) (_ : EffectId) (e : ContinuousEffect) : Bool :=
          match e with
          | .layered _ (.copy _) d | .layered _ (.control _) d | .gameRule (.commandEmblem _) d =>
            match d with
            | .untilNextTurnOf q | .untilNextStepOf q _ | .untilEndOfNextTurnOf q
            | .untilEndOfStepOnNextTurnOf q _ | .duringNextTurnOf q _ => matchesDeparted q
            | _ => false
          | .playerRule q .lifeCantChange (.untilNextTurnOf q')
          | .playerRule q .protectionFromEverything (.untilNextTurnOf q')
          | .playerRule q (.protectionFrom _ _ _) (.untilNextTurnOf q')
          | .playerRule q (.hexproof _ _ _) (.untilNextTurnOf q') =>
            q != q' && matchesDeparted q'
          | .playerRule _ .lifeCantChange _ => false
          | .permission _ (.playFromExile _ perm) (.untilNextTurnOf q) =>
            !perm.fromAdventure && !perm.whileExiled && matchesDeparted q
          | .permission _ (.playFromExile ..) _ => false
          | e =>
            match e.duration with
            | .untilNextTurnOf q | .untilNextStepOf q _ | .untilEndOfNextTurnOf q
            | .untilEndOfStepOnNextTurnOf q _ | .duringNextTurnOf q _ => matchesDeparted q
            | _ => false
        let expireSelfProtAndLife (g0 : Game) (_ : Game) (_ : Array ObjectId) : Game :=
          targets.foldl (fun acc t =>
            let isSelfProt (s : ContinuousEffectSpec) : Bool :=
              match s with
              | .playerRule r (.protectionFrom _ _ _) (.untilNextTurnOf r') => r == t && r' == t
              | _ => false
            let isSelfHex (s : ContinuousEffectSpec) : Bool :=
              match s with
              | .playerRule r (.hexproof _ _ _) (.untilNextTurnOf r') => r == t && r' == t
              | _ => false
            let acc :=
              if acc.hasActiveEffect (.protectionFromEverything t) then
                acc.expireMatching (· == .protectionFromEverything t) (cause := cause)
                  (reconcileControl := false) (preState? := some pre)
                  |>.logMsg
                    s!"{acc.playerName t}'s protection from everything ends (CR 800.4m)"
              else acc
            let acc :=
              if acc.activeEffects.any (fun (_, s) => isSelfProt s) then
                acc.expireMatching isSelfProt (cause := cause)
                  (reconcileControl := false) (preState? := some pre)
                  |>.logMsg
                    s!"{acc.playerName t}'s protection ends (CR 800.4m)"
              else acc
            let acc :=
              if acc.activeEffects.any (fun (_, s) => isSelfHex s) then
                acc.expireMatching isSelfHex (cause := cause)
                  (reconcileControl := false) (preState? := some pre)
              else acc
            acc.expireMatching (· == .lifeCantChange t) (cause := cause)
              (reconcileControl := false) (preState? := some pre)) g0
        g.expireEffectSet pred {
          cause := cause
          preState? := some pre
          includePhasedOut := true
          openBatch := false
          reconcileControl := true
          reconcileIfEmpty := true
          flushLinkedExile := false
          controlLogStyle := .revertsTo
          afterEmblemsHook? := some expireSelfProtAndLife
        }
    let g := targets.foldl (fun acc t =>
      acc.expirePlayPermissions t (cause := cause) (preState? := some pre)) g
    let g := g.expireMatching (fun
      | .playerRule q (.controlsPlayer them false _ _) d =>
        d.endsAtCleanup &&
          (matchesDeparted q || ((them == p || g.areTeammates them p) && !teamHasLiving))
      | .playerRule q (.controlsPlayer them true _ _) _ =>
        matchesDeparted q || ((them == p || g.areTeammates them p) && !teamHasLiving)
      | .playerRule q _ d => d.endsAtCleanup && matchesDeparted q
      | _ => false) (cause := cause)
    let expiredDt := g.delayedTriggers.filter (fun dt =>
      match dt.kind with
      | .onAttackThisTurn _
      | .copyNextInstantSorceryThisTurn _
      | .generic _ _ _ _ _ .untilEndOfTurn _ _ => matchesDeparted dt.controller
      | .generic _ _ _ _ _ (.untilNextTurnOf q) _ _ => matchesDeparted q
      | _ => false)
    expiredDt.foldl (fun g dt =>
      g.record (GameEvent.delayedTriggerExpired g.turnNumber dt (.turnBased .expireAtStepBegin))) g

/-- Whether `st` is the first step of its phase (CR 500.1). -/
def isPhaseStartStep : Step → Bool
  | .untap | .precombatMain | .beginningOfCombat | .postcombatMain | .end => true
  | _ => false

/-- Clear every remaining CR 734.1 `.proposalScope` frame from `g.tasks` using
a total `fuel`-bounded loop (each `.clearProposalScope` strictly decreases
`g.tasks.size`, so `g.tasks.size` iterations always suffice). -/
def clearProposalScopesFuel (g : Game) : Nat → Game
  | 0 => g
  | fuel + 1 =>
    if g.tasks.any TaskFrame.isProposalScope then
      clearProposalScopesFuel (g.change .clearProposalScope) fuel
    else g

/-- Collect all CR 616.1 replacement effects applicable to untapping `o` during the active
player's untap step: stun counters (CR 122.1d) and each separate instance of
`.untapStepRemoveCounterInstead .self k` (*Bewitching Leechcraft*, CR 614.1a) when `isOwn`. -/
def untapStepReplacementSpecs (g : Game) (o : GameObject) (isOwn : Bool) : Array ReplacementSpec := Id.run do
  let ap := g.activePlayer
  let ctrl := g.controllerOf o
  let affected := ctrl.getD o.owner
  let mut s : Array ReplacementSpec := #[]
  if o.status.stun > 0 then
    s := s.push {
      id := { kind := .stunCounterUntap, object := some o.id }
      source := some o.id
      controller := ctrl
      affectedPlayer := affected
      kind := .stunCounterUntap o.id
    }
    for (_, eff) in g.activeEffects do
      match eff with
      | .replacement spec d =>
        if g.durationActive d then
          match spec.kind with
          | .stunCounterUntap tid =>
            if tid == o.id then
              s := s.push { spec with affectedPlayer := affected }
          | _ => pure ()
      | _ => pure ()
  if isOwn then
    for (ab, abTs) in g.staticAbilitiesWithTs o do
      match ab with
      | .replacement cond? sp =>
        if cond?.all (fun c => g.evalStaticCondFull o ap c) then
          for r in sp.flatten do
            match r with
            | .untapStepRemoveCounterInstead .self k =>
              let occ := s.foldl (fun n prev =>
                match prev.kind with
                | .untapStepRemoveCounterInstead _ ts' _ k' =>
                  if ts' == abTs && k' == k then n + 1 else n
                | _ => n) 0
              s := s.push {
                id := { kind := .untapStepRemoveCounterInstead abTs occ k, object := some o.id }
                source := some o.id
                controller := ctrl
                affectedPlayer := affected
                kind := .untapStepRemoveCounterInstead o.id abTs occ k
              }
            | _ => pure ()
      | _ => pure ()
  return s

/-- Run the CR 616.1 untap-step replacement loop for a single permanent `targetId`
(handling competing stun-counter and *Bewitching Leechcraft* replacements and preserving
`applied` instance IDs across `Pending.chooseReplacement` and `sbaPaused` pauses).
Returns `(g', true)` when processing `targetId` is complete so the caller should proceed
to `restIds`, or `(g', false)` when paused (resume work has already been chained). -/
def untapStepContinueObjectStep (g : Game) (targetId : ObjectId)
    (applied : Array ReplacementId) (cause : EventCause) (restIds : Array ObjectId) :
    Nat → Game × Bool
  | 0 =>
    -- Never drop the remaining untap / replacements on fuel exhaustion: resume on the
    -- trampoline with `applied` preserved and a freshly computed candidate-derived bound.
    (g.chainWork (.untapStepContinueObject targetId applied cause restIds), false)
  | fuel + 1 =>
    if g.sbaPaused then
      (g.chainWork (.untapStepContinueObject targetId applied cause restIds), false)
    else
      let ap := g.activePlayer
      match g.findObject? targetId with
      | none => (g, true)
      | some o =>
        if !o.isOnBattlefield || !o.status.tapped || g.hostCantBecomeUntapped o then
          (g, true)
        else
          let untapEv := GameEvent.untapped g.turnNumber (g.snapshot o) (cause := cause)
          if !untapEv.watches .wouldUntap then
            (g, true)
          else
            let isOwn := g.controlledBy o ap
            let ctrl := g.controllerOf o
            let specs := g.untapStepReplacementSpecs o isOwn
            let pairs := specs.map fun s => ((ReplacementOrPrevention.replacement s).toCandidate, s)
            let res :=
              g.runReplacementLoopPure (none, cause)
                (fun _ => pairs)
                (fun _ chosen spec =>
                  (some spec,
                    (g.wrapReplacedCause chosen.id (some cause) ctrl
                      (defaultCause := .turnBased .untapAll)).getD cause))
                (applied := applied)
                (maxSteps := 1)
            match res.choice? with
            | some (chooser, choices) =>
              (g.promptChooseReplacement chooser choices
                (.untapStepContinueObject targetId applied cause restIds), false)
            | none =>
              let newApplied := res.applied.extract applied.size res.applied.size
              let g := g.consumeReplacementOrder newApplied
              match res.state.1 with
              | some chosenSpec =>
                let cause' := res.state.2
                match chosenSpec.kind with
                | .stunCounterUntap _ =>
                  let oName := g.name o
                  if g.cantRemoveCounterFrom o .stun then
                    (g.logMsg s!"{oName}'s stun counter can't be removed; it remains tapped", true)
                  else
                    let g := g.logMsg s!"A stun counter is removed from {oName} instead of untapping it"
                    let g := g.recordRemoveCounters o.id .stun 1 (byPlayer := some ap)
                      (cause := some cause')
                    if g.sbaPaused then
                      (g.chainWork (.untapStepPermanents restIds), false)
                    else
                      (g, true)
                | .untapStepRemoveCounterInstead _ _ _ rk =>
                  if o.status.counterCount rk > 0 && !g.cantRemoveCounterFrom o rk then
                    let g := g.logMsg s!"A {rk.oracleName} counter is removed from {g.name o} during untap step"
                    let g := g.recordRemoveCounters o.id rk 1 (byPlayer := some ap)
                      (cause := some cause')
                    -- CR 614.1a / 614.5: "If you do, untap it" produces a modified untap event
                    -- that remaining unapplied untap replacements (e.g. a second Bewitching
                    -- Leechcraft or a stun counter) can still replace, while `res.applied`
                    -- prevents this instance from applying again.
                    if g.sbaPaused then
                      (g.chainWork (.untapStepContinueObject targetId res.applied cause' restIds), false)
                    else
                      untapStepContinueObjectStep g targetId res.applied cause' restIds fuel
                  else
                    -- No removable counter: the untap event is replaced with nothing and ceases
                    -- to exist, so any remaining stun counter or second Leechcraft has no untap
                    -- event left to replace.
                    (g.logMsg s!"{g.name o} has no removable {rk.oracleName} counter and does not untap", true)
                | _ => (g, true)
              | none =>
                let ctrlName := g.playerName ((g.controllerOf o).getD ap)
                let g := g.logMsg s!"{ctrlName} untaps {g.name o}"
                let preUntap := g
                let g := g.record untapEv
                let g := g.expireWhileTappedEffects o.id (cause := some cause) (preState? := some preUntap)
                if g.sbaPaused then
                  (g.chainWork (.untapStepPermanents restIds), false)
                else
                  (g, true)

/-- Untap each remaining permanent in `ids` during the active player's untap step
(CR 502.3), pausing on `Pending.chooseReplacement` (`WorkStep.untapStepContinueObject`)
when competing untap-step replacement effects (stun counters, *Bewitching Leechcraft*)
tie (CR 122.1d / 614.1a / 616.1) or when removing a counter opens a CR 800.4c pause. -/
def untapStepPermanents (g : Game) (ids : Array ObjectId) : Game :=
  if g.sbaPaused then
    g.chainWork (.untapStepPermanents ids)
  else
  let ap := g.activePlayer
  let baseCause := EventCause.turnBased .untapAll
  Id.run do
    let mut g := g
    for h : i in [0:ids.size] do
      let oid := ids[i]'h.upper
      match g.findObject? oid with
      | none => pure ()
      | some o =>
        -- CR 502.3: the active player untaps their permanents. Logging each
        -- previously tapped permanent makes the battlefield status change
        -- visible in the demo before the zone reprint.
        let isOwn := g.controlledBy o ap
        let isOtherClock := !isOwn && g.untapsDuringOtherUntapStep o ap
        let exertedForAp := o.status.exertedUntilNextUntapOf.contains ap
        let skipUntap :=
          !o.isOnBattlefield || (!isOwn && !isOtherClock) ||
          (isOwn && g.hostSkipsUntapStep o) ||
          exertedForAp ||
          g.hostCantBecomeUntapped o
        if o.status.tapped && !skipUntap then
          let specs := g.untapStepReplacementSpecs o isOwn
          if !specs.isEmpty then
            let rest := ids.extract (i + 1) ids.size
            let (g', done) := untapStepContinueObjectStep g o.id #[] baseCause rest (specs.size + 1)
            g := g'
            if !done then return g
          else
            let untapCur := GameEvent.untapped g.turnNumber (g.snapshot o) (cause := baseCause)
            let ctrlName := g.playerName ((g.controllerOf o).getD ap)
            g := g.logMsg s!"{ctrlName} untaps {g.name o}"
            if untapCur.watches .wouldUntap then
              let preUntap := g
              g := g.record untapCur
              g := g.expireWhileTappedEffects o.id (cause := some baseCause) (preState? := some preUntap)
              if g.sbaPaused then
                let rest := ids.extract (i + 1) ids.size
                g := g.chainWork (.untapStepPermanents rest)
                return g
    -- CR 701.43a / 702.26d: exert's skip-next-untap effect for `ap` expires during `ap`'s untap step
    -- (even for permanents that were already untapped, changed controllers, or are phased out).
    for o in g.zoneObjects .battlefield do
      if o.status.exertedUntilNextUntapOf.contains ap then
        g := g.record (GameEvent.exertCleared g.turnNumber (g.snapshot o) ap (cause := baseCause))
    -- CR 611.2a (Lorthos / Tangle): expire `untilControllersNextUntap` effects on permanents `ap` currently controls.
    g := g.expireEffectsByDuration (fun _ d =>
      match d with
      | .untilControllersNextUntap oid =>
        (g.findObject? oid).any (fun o => o.isOnBattlefield && g.controlledBy o ap)
      | _ => false) (some baseCause)
    return g

/-- Resume the CR 616.1 untap-step replacement loop for `targetId` (e.g. after a
`Pending.chooseReplacement` choice or an `sbaPaused` pause during counter removal),
preserving `applied` instance IDs and continuing `untapStepPermanents restIds`. -/
def untapStepContinueObject (g : Game) (targetId : ObjectId)
    (applied : Array ReplacementId) (cause : EventCause) (restIds : Array ObjectId) : Game :=
  let fuel :=
    match g.findObject? targetId with
    | some o => (g.untapStepReplacementSpecs o (g.controlledBy o g.activePlayer)).size + 1
    | none => 1
  let (g', done) := untapStepContinueObjectStep g targetId applied cause restIds fuel
  if done then g'.untapStepPermanents restIds else g'

def expireFinishedNextTurnPlayerControl (g : Game) : Game :=
  let cause := some (EventCause.turnBased .expireAtStepBegin)
  let expiredCtrl := g.activeEffects.filter fun (eid, e) =>
    match e with
    | .playerRule _ (.controlsPlayer them true false _) _ => g.hasTurnAfterBegunSince eid them
    | _ => false
  if expiredCtrl.isEmpty then g
  else
    g.withBatch none fun g =>
      expiredCtrl.foldl (fun acc (eid, _) => acc.expireEffectById eid (cause := cause)) g

/-- Count of queued extra-turn seats belonging to the currently active shared extra turn
(CR 805.8). -/
private def sharedTurnInProgressExtraSeats (g : Game) (seats : Array PlayerId)
    (seatsExtra : Bool) : Nat :=
  g.countInProgressSharedExtraSeats seats seatsExtra g.extraTurnPlayers

/-- Shared pure helper for CR 500.4 / 800.4k,m / 805.8: scan leading departed
extra-turn seats (recording any unexpired ones not part of an ending shared extra
turn) and find the first living extra turn, if any. -/
private def scanExtraTurnQueue (g : Game) (midRegularShared seatsExtra sameShared : Bool)
    (inProgressExtraSeats : Nat) (alreadyExpired : Array PlayerId) :
    Option QueuedExtraTurn × Array PlayerId := Id.run do
  if midRegularShared then
    return (none, #[])
  let mut skipIdx := 0
  let mut departed : Array PlayerId := #[]
  for h : i in [0:g.extraTurns.size] do
    let d := (g.extraTurns[i]'h.upper).player
    if g.stillInGame d then
      break
    let extraSeatEnding :=
      seatsExtra && !sameShared && i < inProgressExtraSeats
    if !extraSeatEnding && !alreadyExpired.contains d && !departed.contains d then
      departed := departed.push d
    skipIdx := i + 1
  return (g.extraTurns[skipIdx]?, departed)

/-- Shared pure helper: append any departed teammates of `q` not yet in `alreadyExpired`
or `base` when starting a new shared turn (CR 800.4k,m / 805.8). -/
private def appendDepartedTeammates (g : Game) (sameShared : Bool)
    (alreadyExpired base : Array PlayerId) (q : PlayerId) : Array PlayerId :=
  if !sameShared && g.stillInGame q then
    (g.teamMembers q).foldl (fun acc tm =>
      if !g.stillInGame tm && !alreadyExpired.contains tm && !acc.contains tm then
        acc.push tm
      else acc) base
  else base

/-- Advance `offset` seats from `base` in current turn order (reversed when
`g.turnOrderReversed` is active, CR 901 / Temple of Atropos). -/
@[inline] private def stepTurnIdx (g : Game) (base offset n : Nat) : Nat :=
  if n == 0 then 0
  else if g.turnOrderReversed then (base + n - (offset % n)) % n
  else (base + offset) % n

/-- Shared pure helper: compute `(targetP, targetExtra, sameShared)` for the next
turn seat given `seats`, `seatsExtra`, `midRegularShared`, `regEnd`, and optional
fallback regular scan starting point. -/
private def nextTurnTarget (g : Game) (seats : Array PlayerId)
    (seatsExtra midRegularShared : Bool) (startIdx : Nat) (startOffset : Nat)
    (fallbackP : PlayerId) (keepIfLiving : Bool := false) :
    PlayerId × Bool × Bool :=
  let (targetP, targetExtra) : PlayerId × Bool := Id.run do
    if !midRegularShared then
      if let some entry := g.extraTurns.find? (fun et => g.stillInGame et.player) then
        return (entry.player, true)
    if keepIfLiving && g.stillInGame fallbackP then
      return (fallbackP, false)
    let n := g.players.size
    for k in [0:n] do
      let q : PlayerId := ⟨stepTurnIdx g startIdx (startOffset + k) n⟩
      if g.stillInGame q then
        return (q, false)
    return (fallbackP, false)
  let sameShared :=
    g.stillInGame targetP && targetExtra == seatsExtra &&
      seats[0]?.any (fun s0 => g.areTeammates s0 targetP && !seats.contains targetP)
  (targetP, targetExtra, sameShared)

/-- Run `startNextTurn`'s pre-`continueStartNextTurn` setup: expire final-seat EOT
play-from-exile permissions, record `turnEnded`, and compute `(nextP, departed)`
(CR 500.4 / 800.4k,m / 805.8). -/
def prepareStartNextTurn (g : Game) : Game × PlayerId × Array PlayerId :=
  let ending := g.activePlayer
  let (seats, seatsExtra) := g.currentSharedTurnState
  let finalSeat := g.isSharedTurnFinalSeat
  let midRegularShared := !seatsExtra && !finalSeat
  let g :=
    if finalSeat then
      g.withBatch none fun g =>
        let cause := some (EventCause.turnBased .cleanupClear)
        let pre := g
        let g := g.expireTurnEndPlayPermissions ending (cause := cause) (preState? := some pre)
        g.clearTurnActivations
    else g
  let extraAfterCtrl := if finalSeat then g.endingControlledExtraTurnEffects ending else #[]
  let g :=
    if extraAfterCtrl.isEmpty then g
    else
      extraAfterCtrl.foldl (fun acc (eid, controlled) =>
        let acc := acc.expireEffectById eid (cause := some (.turnBased .cleanupClear))
        if acc.stillInGame controlled then
          let acc := acc.record (GameEvent.extraTurnAdded acc.turnNumber controlled
            (cause := .gameRule .continuousEffect))
          acc.logMsg s!"{acc.playerName controlled} takes an extra turn after this one (CR 500.7)"
        else acc) g
  let g := g.record (GameEvent.turnEnded g.turnNumber ending)
  let lastReg := g.lastRegularTurnSeat
  let regEnd := (g.teamMembers lastReg).back? |>.getD lastReg
  let regAnchor := if seatsExtra then regEnd else ending
  let inProgressExtraSeats := sharedTurnInProgressExtraSeats g seats seatsExtra
  let (_, _, sameShared) :=
    nextTurnTarget g seats seatsExtra midRegularShared regAnchor.idx 1 ending
  let endingCurrentRegularShared (q : PlayerId) : Bool :=
    !seatsExtra && !sameShared && seats.any (fun s => s == q || g.areTeammates s q)
  let (nextExtra?, extraDeparted) :=
    scanExtraTurnQueue g midRegularShared seatsExtra sameShared inProgressExtraSeats #[]
  let (nextP, departed0) :=
    match nextExtra? with
    | some qt => (qt.player, extraDeparted)
    | none => Id.run do
      let mut departed := extraDeparted
      let n := g.players.size
      for k in [1:n+1] do
        let q : PlayerId := ⟨stepTurnIdx g regAnchor.idx k n⟩
        if !g.stillInGame q then
          if !endingCurrentRegularShared q && !departed.contains q then
            departed := departed.push q
        else
          return (q, departed)
      return (ending, departed)
  let departed := appendDepartedTeammates g sameShared #[] departed0 nextP
  (g, nextP, departed)

/-- Expire `.protectionFromEverything` and `.lifeCantChange` for `p`'s team at
the start of their shared turn (CR 500.4 / 611.2a / 805.4). -/
def expireTurnStartProtectionAndLife (g : Game) (p : PlayerId) : Game :=
  let cause := some (EventCause.turnBased .expireAtStepBegin)
  let teamSeats := g.teamMembers p
  teamSeats.foldl (fun g q =>
    let hadLife := g.activeEffects.any (fun (_, s) => s == .lifeCantChange q)
    let hadProtAll := g.activeEffects.any (fun (_, s) => s == .protectionFromEverything q)
    let isSelfProt (s : ContinuousEffectSpec) : Bool :=
      match s with
      | .playerRule r (.protectionFrom _ _ _) (.untilNextTurnOf r') => r == q && r' == q
      | _ => false
    let isSelfHex (s : ContinuousEffectSpec) : Bool :=
      match s with
      | .playerRule r (.hexproof _ _ _) (.untilNextTurnOf r') => r == q && r' == q
      | _ => false
    let hadProtOther := g.activeEffects.any (fun (_, s) => isSelfProt s)
    let hadHex := g.activeEffects.any (fun (_, s) => isSelfHex s)
    let hadProt := hadProtAll || hadProtOther
    let g := if hadHex then g.expireMatching isSelfHex (cause := cause) else g
    if hadProt || hadLife then
      let g := if hadProtAll then g.expireAll (.protectionFromEverything q) (cause := cause) else g
      let g := if hadProtOther then g.expireMatching isSelfProt (cause := cause) else g
      let g := if hadLife then g.expireAll (.lifeCantChange q) (cause := cause) else g
      g.logMsg
        (if hadProt && hadLife then s!"{g.playerName q}'s protection and life lock end"
         else if hadProtAll then s!"{g.playerName q}'s protection from everything ends"
         else if hadProtOther then s!"{g.playerName q}'s protection ends"
         else s!"{g.playerName q}'s life total can change again")
    else g) g

/-- Run `beginTurn`'s CR 500.4 turn-start expiry prefix (before chaining
`TurnMachineState.beginTurnAfterStartExpiry`). -/
def beginTurnStartExpiryPrefix (g : Game) : Game :=
  if g.over then g
  else
    let p := g.activePlayer
    let cause := some (EventCause.turnBased .expireAtStepBegin)
    -- CR 500.4 / 611.2a / 805.4 / 810.2: effects lasting until `p`'s team's next
    -- turn expire as the first living seat of that shared turn begins, before
    -- `TurnEvent.phaseBegan .beginning` / `TurnEvent.stepBegan .untap`.
    if !g.isSharedTurnFirstSeat then g
    else
      g.withBatch none fun g =>
        let startTasks := g.tasks.size
        let expiredCtrl := g.activeEffects.filter fun (eid, e) =>
          match e with
          | .playerRule _ (.controlsPlayer them true false _) _ => g.hasTurnAfterBegunSince eid them
          | _ => false
        let g := expiredCtrl.foldl (fun acc (eid, _) => acc.expireEffectById eid (cause := cause)) g
        let g := g.expireGoadedFor p (includeTeammates := true)
        let preTurnExp := g
        let matchesTurn (q : PlayerId) : Bool := q == p || preTurnExp.areTeammates q p
        let pred (_ : Game) (_ : EffectId) (e : ContinuousEffect) : Bool :=
          match e with
          | .playerRule q .lifeCantChange (.untilNextTurnOf q')
          | .playerRule q .protectionFromEverything (.untilNextTurnOf q')
          | .playerRule q (.protectionFrom _ _ _) (.untilNextTurnOf q')
          | .playerRule q (.hexproof _ _ _) (.untilNextTurnOf q') =>
            q != q' && matchesTurn q'
          | .playerRule _ .lifeCantChange _ => false
          | .permission _ (.playFromExile _ perm) (.untilNextTurnOf q) =>
            !perm.fromAdventure && !perm.whileExiled && matchesTurn q
          | e =>
            match e.duration with
            | .untilNextTurnOf q => matchesTurn q
            | _ => false
        let g := g.expireEffectSet pred {
          cause := cause
          preState? := some preTurnExp
          includePhasedOut := true
          openBatch := false
          reconcileControl := true
          reconcileIfEmpty := true
          flushLinkedExile := false
          controlLogStyle := .revertsTo
        }
        let paused := g.sbaPaused || g.tasks.size > startTasks
        if paused || g.over then g
        else g.expireTurnStartProtectionAndLife p

/-- Single-step executor for `TurnMachineState.continueStartNextTurn`
(CR 800.4k / 800.4m / 805.8). -/
private def stepContinueStartNextTurn (g : Game) (nextP : PlayerId)
    (remainingDeparted : Array PlayerId) (runBeginTurn : Bool)
    (alreadyExpired : Array PlayerId) : Game := Id.run do
  if g.over then
    return g
  let mut g := g
  let mut alreadyExpired := alreadyExpired
  for h : i in [0:remainingDeparted.size] do
    let dep := remainingDeparted[i]'h.upper
    if !alreadyExpired.contains dep then
      let teamDead := !(g.teamMembers dep).any g.stillInGame
      if teamDead then
        for m in g.teamMembers dep do
          if !alreadyExpired.contains m then
            alreadyExpired := alreadyExpired.push m
        g := g.record (GameEvent.departedTurnSkipped g.turnNumber dep)
      else
        alreadyExpired := alreadyExpired.push dep
      let tasksBefore := g.tasks.size
      g := g.expireUntilNextTurnEffects dep
      if g.over then
        return g
      if g.sbaPaused || g.pending != .none || g.afterRandom != .none || g.tasks.size > tasksBefore then
        let rem := remainingDeparted.extract (i + 1) remainingDeparted.size
        return g.chainTask (.driver (.turnStep (.continueStartNextTurn nextP rem runBeginTurn alreadyExpired)))
  let (seats, seatsExtra) := g.currentSharedTurnState
  let midRegularShared := !seatsExtra && !g.isSharedTurnFinalSeat
  let inProgressExtraSeats := sharedTurnInProgressExtraSeats g seats seatsExtra
  let lastReg := g.lastRegularTurnSeat
  let regEnd := (g.teamMembers lastReg).back? |>.getD lastReg
  let fromExtra := !midRegularShared && g.extraTurnPlayers.contains nextP
  let (targetP, _, sameShared) :=
    nextTurnTarget g seats seatsExtra midRegularShared
      (if fromExtra then regEnd.idx else nextP.idx)
      (if fromExtra then 1 else 0)
      nextP (keepIfLiving := !fromExtra)
  let endingCurrentRegularShared (q : PlayerId) : Bool :=
    !seatsExtra && !sameShared && seats.any (fun s => s == q || g.areTeammates s q)
  let endingCurrentExtraShared (q : PlayerId) : Bool :=
    seatsExtra && !sameShared && seats.any (fun s => s == q || g.areTeammates s q)
  let (nextExtra?, extraUnexpired) :=
    scanExtraTurnQueue g midRegularShared seatsExtra sameShared inProgressExtraSeats alreadyExpired
  let unexpiredExtra := appendDepartedTeammates g sameShared alreadyExpired extraUnexpired targetP
  if (!g.stillInGame nextP || !unexpiredExtra.isEmpty) && !g.over &&
      g.players.any (fun pl => g.stillInGame pl.id) then
    match nextExtra? with
    | some entry =>
      if entry.player != nextP || !unexpiredExtra.isEmpty then
        return g.chainTask (.driver (.turnStep (.continueStartNextTurn entry.player unexpiredExtra runBeginTurn alreadyExpired)))
    | none =>
      let n := g.players.size
      let (nextP', newlyDeparted) := Id.run do
        let mut newly := unexpiredExtra
        if fromExtra then
          if !endingCurrentExtraShared nextP && !alreadyExpired.contains nextP &&
              !newly.contains nextP then
            newly := newly.push nextP
          for k in [1:n+1] do
            let q : PlayerId := ⟨stepTurnIdx g regEnd.idx k n⟩
            if !g.stillInGame q then
              if !endingCurrentRegularShared q && !alreadyExpired.contains q && !newly.contains q then
                newly := newly.push q
            else
              return (q, appendDepartedTeammates g sameShared alreadyExpired newly q)
          return (regEnd, newly)
        else
          for k in [0:n] do
            let q : PlayerId := ⟨stepTurnIdx g nextP.idx k n⟩
            if !g.stillInGame q then
              if !endingCurrentRegularShared q && !alreadyExpired.contains q && !newly.contains q then
                newly := newly.push q
            else
              return (q, appendDepartedTeammates g sameShared alreadyExpired newly q)
          return (nextP, newly)
      if g.stillInGame nextP' && (nextP' != nextP || !newlyDeparted.isEmpty) then
        return g.chainTask (.driver (.turnStep (.continueStartNextTurn nextP' newlyDeparted runBeginTurn alreadyExpired)))
  -- CR 614.10a: if the player who is about to take the next turn (extra or regular)
  -- has a pending skip-turn replacement effect, skip that turn and advance to whoever
  -- would take the turn after it.
  match nextExtra? with
  | some { player := q, .. } =>
    let skipsExtraByStatic (src : GameObject) : Bool :=
      let srcCtrl := (g.controllerOf src).getD src.owner
      (g.staticAbilities src).any fun ab =>
        match ab with
        | .replacement cond? spec =>
          cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
            spec.flatten.any fun
              | .skipExtraTurn who => g.matchStaticPlayerFilterFull src srcCtrl who q
              | _ => false
        | _ => false
    let staticSkipExtra : Bool :=
      g.battlefield.any skipsExtraByStatic || (g.zoneObjects .command).any skipsExtraByStatic
    let sk := (g.findPlayer? q).map (·.skippedTurns) |>.getD 0
    if staticSkipExtra || sk > 0 then
      if !staticSkipExtra then
        g := g.change (.player q (.skippedTurns (sk - 1)))
      g := g.change .dropFirstExtraTurn
      g := g.logMsg s!"{g.playerName q} skips their extra turn (CR 614.10a)"
      let n := g.players.size
      let afterP : PlayerId :=
        if n == 0 then q
        else
          match g.extraTurns.find? (fun e => g.stillInGame e.player) with
          | some e => e.player
          | none => ⟨stepTurnIdx g regEnd.idx 1 n⟩
      return g.chainTask (.driver (.turnStep (.continueStartNextTurn afterP #[] runBeginTurn alreadyExpired)))
  | none =>
    if g.stillInGame nextP then
      let sk := (g.findPlayer? nextP).map (·.skippedTurns) |>.getD 0
      if sk > 0 then
        g := g.change (.player nextP (.skippedTurns (sk - 1)))
        g := g.logMsg s!"{g.playerName nextP} skips their turn (CR 614.10a)"
        let n := g.players.size
        let afterP : PlayerId := if n == 0 then nextP else ⟨stepTurnIdx g nextP.idx 1 n⟩
        return g.chainTask (.driver (.turnStep (.continueStartNextTurn afterP #[] runBeginTurn alreadyExpired)))
  let (gNext, didBeginTurn) : Game × Bool :=
    match nextExtra? with
    | some { player := q, cause := extraCause, rule? := extraRule? } =>
      let sameShared :=
        seatsExtra && seats[0]?.any (fun s0 => g.areTeammates s0 q && !seats.contains q)
      let nextTurnNum := if sameShared then g.turnNumber else g.turnNumber + 1
      let g := g.record (GameEvent.turnBegan nextTurnNum q (extra := true))
      let g := g.expireFinishedNextTurnPlayerControl
      let g := g.change (.cleanupGivesPriority false)
      let g :=
        match extraRule? with
        | some (.player (.forbidAbilityActivation _ .powerUp)) =>
          if !g.powerUpsForbidden then
            g.createEffect .powerUpsForbiddenThisTurn (cause := some extraCause)
          else g
        | some (.player (.skipStep _ st)) =>
          g.createEffect (.playerRule q (.skipStep st) .untilEndOfTurn) (cause := some extraCause)
        | some (.player (.loseAtEndOfTurn _)) =>
          if !sameShared then
            let loseEff : Effect := { targets := .none, body := .player (.setStatus .you .loseGame) }
            let src := extraCause.oneShotSourceId?.bind g.damageSourceById?
            g.registerDelayedTrigger {
              controller := q
              source := src
              kind := .generic (.stepBegins .end (.player .you)) .perOccurrence none loseEff true .untilEndOfTurn #[] #[]
              cause := extraCause
              instruction? := some loseEff.body
              minTriggerTurn := some nextTurnNum
              maxTriggerTurn := some nextTurnNum
            }
          else g
        | some (.all rs) =>
          rs.foldl (fun g (r : RuleModification) =>
            match r with
            | .player (.forbidAbilityActivation _ .powerUp) =>
              if !g.powerUpsForbidden then g.createEffect .powerUpsForbiddenThisTurn (cause := some extraCause)
              else g
            | .player (.skipStep _ st) =>
              g.createEffect (.playerRule q (.skipStep st) .untilEndOfTurn) (cause := some extraCause)
            | .player (.loseAtEndOfTurn _) =>
              if !sameShared then
                let loseEff : Effect := { targets := .none, body := .player (.setStatus .you .loseGame) }
                let src := extraCause.oneShotSourceId?.bind g.damageSourceById?
                g.registerDelayedTrigger {
                  controller := q
                  source := src
                  kind := .generic (.stepBegins .end (.player .you)) .perOccurrence none loseEff true .untilEndOfTurn #[] #[]
                  cause := extraCause
                  instruction? := some loseEff.body
                  minTriggerTurn := some nextTurnNum
                  maxTriggerTurn := some nextTurnNum
                }
              else g
            | _ => g) g
        | _ => g
      (g.logMsg s!"It is now {g.playerName q}'s extra turn {g.turnNumber}", true)
    | none =>
      if g.stillInGame nextP then
        let sameShared :=
          !seatsExtra &&
            seats[0]?.any (fun s0 => g.areTeammates s0 nextP && !seats.contains nextP)
        let nextTurnNum := if sameShared then g.turnNumber else g.turnNumber + 1
        let g := g.record (GameEvent.turnBegan nextTurnNum nextP (extra := false))
        let g := g.expireFinishedNextTurnPlayerControl
        let g := g.change (.cleanupGivesPriority false)
        (g.logMsg s!"It is now {g.playerName nextP}'s turn {g.turnNumber}", true)
      else (g, false)
  if runBeginTurn && didBeginTurn && !gNext.over && gNext.stillInGame gNext.activePlayer then
    return gNext.chainTask (.driver (.turnStep .beginTurn))
  else return gNext

/-- Whether the active player (or a teammate on their shared turn) must skip all
combat phases this turn (CR 614.10, e.g. Empty City Ruse). -/
def skipsAllCombatThisTurn (g : Game) : Bool :=
  (g.teamMembers g.activePlayer).any fun q =>
    (g.findPlayer? q).any (·.skipAllCombatThisTurn)

/-- Whether `ev` marks the start or end of a combat phase on `turn` (CR 508.8 / 500.8). -/
def isCombatPhaseBoundaryEvent (turn : Nat) (ev : GameEvent) : Bool :=
  ev.turn == turn &&
    match ev.change with
    | .rules (.turn (.phaseBegan .combat))
    | .rules (.turn (.phaseEnded .combat)) => true
    | _ => false

/-- Whether `ev` marks the beginning of a declare attackers step on `turn` (CR 508.8). -/
def isDeclareAttackersStepBeganEvent (turn : Nat) (ev : GameEvent) : Bool :=
  ev.turn == turn &&
    match ev.change with
    | .rules (.turn (.stepBegan .declareAttackers _)) => true
    | _ => false

/-- Whether `ev` records a creature being declared as an attacker (non-empty
`attackersDeclared`) or put onto the battlefield attacking (`becameAttacking`)
(CR 508.8 / 508.1 / 508.4). -/
def isAttackerEnteredCombatEvent (ev : GameEvent) : Bool :=
  match ev.change with
  | .rules (.combat (.attackersDeclared _ decls)) => !decls.isEmpty
  | .rules (.combat (.becameAttacking ..)) => true
  | _ => false

/-- Scan `evs[0..n)` backwards for the highest index satisfying `pred`,
avoiding `(List.range evs.size).reverse` list allocation on long event logs. -/
def findLastEventIdx (evs : Array GameEvent) (pred : GameEvent → Bool) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
    if h : n < evs.size then
      if pred evs[n] then some n else findLastEventIdx evs pred n
    else findLastEventIdx evs pred n

theorem findLastEventIdx_eq_range_reverse_find? (evs : Array GameEvent)
    (pred : GameEvent → Bool) (n : Nat) :
    findLastEventIdx evs pred n =
      (List.range n).reverse.find? (fun idx => (evs[idx]?).any pred) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [findLastEventIdx, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.find?_cons]
    by_cases hm : m < evs.size
    · simp only [hm, ↓reduceDIte, Array.getElem?_eq_getElem hm, Option.any_some]
      cases pred evs[m] <;> simp [ih]
    · simp only [hm, ↓reduceDIte, Array.getElem?_eq_none (Nat.le_of_not_lt hm),
        Option.any_none, ih]

/-- Slice of `g.events` scoped to the current combat phase (CR 508.8): all events
strictly after the latest combat-phase boundary (`phaseBegan .combat` /
`phaseEnded .combat`) on `g.turnNumber`, falling back to events strictly after
the latest `stepBegan .declareAttackers` on `g.turnNumber`, or all events on
`g.turnNumber`. -/
def currentCombatEventSlice (g : Game) : Array GameEvent :=
  match findLastEventIdx g.events (isCombatPhaseBoundaryEvent g.turnNumber) g.events.size with
  | some boundIdx => g.events.extract (boundIdx + 1) g.events.size
  | none =>
    match findLastEventIdx g.events (isDeclareAttackersStepBeganEvent g.turnNumber) g.events.size with
    | some startIdx => g.events.extract (startIdx + 1) g.events.size
    | none => g.events.filter (·.turn == g.turnNumber)

/-- CR 508.8: Whether any creature was declared as an attacker or put onto the
battlefield attacking during the current combat phase (returns `true` outside
`.declareAttackers` so non-declare-attackers steps never take the CR 508.8 skip). -/
def hadAttackersThisCombat (g : Game) : Bool :=
  if g.step != .declareAttackers then true
  else
    let attackers := g.battlefield.filter (·.status.attacking)
    !attackers.isEmpty || g.currentCombatEventSlice.any isAttackerEnteredCombatEvent

/-- Single-step executor for the explicit CR 500 / 502 / 514 turn state machine
(`TaskFrame.driver (.turnStep st)`). Each stage executes synchronously and chains
its next `TurnMachineState`, `.sbaFixpoint`, or `.receivePriority` onto `g.tasks`
so every replacement, legend-rule, or player-choice pause suspends uniformly. -/
def stepTurnMachineWith (g : Game) (drain : TrampolineDrain) (st : TurnMachineState) : Game :=
  if g.over then g
  else
    match st with
    | .beginTurn =>
      let g := g.beginTurnStartExpiryPrefix
      if g.over then g
      else g.chainTask (.driver (.turnStep .beginTurnAfterStartExpiry))
    | .beginTurnAfterStartExpiry =>
      let p := g.activePlayer
      let needDeferred :=
        g.isSharedTurnFirstSeat &&
          (g.teamMembers p).any (fun q =>
            g.activeEffects.any (fun (_, s) =>
              s == .lifeCantChange q || s == .protectionFromEverything q ||
                (match s with
                 | .playerRule r (.protectionFrom _ _ _) (.untilNextTurnOf r')
                 | .playerRule r (.hexproof _ _ _) (.untilNextTurnOf r') => r == q && r' == q
                 | _ => false)))
      let g :=
        if needDeferred then
          g.withBatch none (fun g => g.expireTurnStartProtectionAndLife p)
        else g
      if g.over then g
      else
        -- No player receives priority during untap (CR 502.4); chain `.untap`
        -- followed by `.upkeep` in FIFO order on the current task scope.
        let g := g.chainTask (.driver (.turnStep (.beginStep .untap)))
        g.chainTask (.driver (.turnStep (.beginStepCont .upkeep)))
    | .beginStep step =>
      let g := g.clearProposalScopesFuel g.tasks.size
      let g := g.changes #[
        .pending .none,
        .consecutivePasses 0,
        .cleanupGivesPriority false,
        .proposedSpell none ]
      if step == .beginningOfCombat && g.skipsAllCombatThisTurn then
        -- CR 614.10: to skip a combat phase is to proceed past it as though it
        -- didn't exist — no phase-began/step-began triggers fire and no priority
        -- is granted during it.
        let g := g.change .consumeSkippedCombatPhase
        let g := g.logMsg s!"{g.playerName g.activePlayer} skips their combat phase (CR 614.10)"
        if g.over then g
        else g.chainTask (.driver (.turnStep (.beginStepCont .postcombatMain)))
      else if step == .untap && g.skipsStepByRule .untap then
        -- CR 500.11 / 614.10 / 702.26m: skipping the untap step proceeds directly
        -- past it as though it didn't exist — the beginning phase still begins for
        -- upkeep/draw, but no untap step begins, no phasing occurs, and no
        -- permanents untap.
        let g := g.recordPhaseBegan .beginning
        if g.over then g
        else g.logMsg s!"{g.playerName g.activePlayer} skips their untap step (CR 614.10 / 702.26m)"
      else
      let skipsDraw := step == .draw && (g.skipsFirstDraw || g.skipsStepByRule .draw)
      let g :=
        if skipsDraw then g
        else if isPhaseStartStep step then
          g.recordPhaseBegan step.phase
        else if step == .upkeep && g.pendingAfterPhaseStack.back? == some .upkeepOnlyBeginning then
          g.recordPhaseBegan .beginning
        else g
      if g.over then g
      else g.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan step)))
    | .beginStepCont step =>
      let g :=
        if g.step == .endOfCombat && step == .beginningOfCombat && !g.skipsAllCombatThisTurn then
          g.clearCombat.logMsg "An additional combat phase begins"
        else if g.step == .endOfCombat && step != .endOfCombat then
          g.clearCombat
        else g
      if g.over then g
      else g.chainTask (.driver (.turnStep (.beginStep step)))
    | .beginStepAfterPhaseBegan step =>
      let skipsDraw := step == .draw && (g.skipsFirstDraw || g.skipsStepByRule .draw)
      let g := if skipsDraw then g else g.recordStepBegan step
      if g.over then g
      else g.chainTask (.driver (.turnStep (.beginStepBody step)))
    | .beginStepBody step =>
      let g := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {step} —"
      match step with
      | .untap =>
        let ap := g.activePlayer
        -- CR 502.1 / 702.26a / 703.4a / 805.4a–b / 810.2: phased-in permanents with
        -- phasing controlled by the active player (or their team on the shared turn's
        -- first seat) phase out simultaneously as phased-out permanents phase in.
        let g := if g.isSharedTurnFirstSeat then g.untapStepPhasing ap (includeTeammates := true) else g
        if g.over then g
        else g.chainTask (.driver (.turnStep .untapStepAfterPhaseIn))
      | .draw =>
        if g.skipsFirstDraw || g.skipsStepByRule .draw then
          -- CR 103.8a–b / 500.11 / 614.10 / 810.6: to skip a step is to proceed
          -- past it as though it didn't exist. Nothing happens during it — no
          -- turn-based draw, and no player receives priority.
          let msg :=
            if g.skipsFirstDraw then
              let crRef := if (g.teamMembers g.activePlayer).size > 1 then "CR 103.8b / 810.6" else "CR 103.8a"
              s!"{g.playerName g.activePlayer} skips their first draw step ({crRef})"
            else
              s!"{g.playerName g.activePlayer} skips their draw step (CR 614.10)"
          let g := g.logMsg msg
          let wasExtraBeg := g.inExtraBeginningPhase
          let g := g.recordPhaseEnded .beginning
          if g.over then g
          else if wasExtraBeg then
            if g.pendingExtraBeginningPhases > 0 then
              let g := g.logMsg "An additional beginning phase begins"
              let g := g.chainTask (.driver (.turnStep (.beginStep .untap)))
              g.chainTask (.driver (.turnStep (.beginStepCont .upkeep)))
            else
              g.chainTask (.driver (.turnStep (.beginStepCont .end)))
          else g.chainTask (.driver (.turnStep (.beginStepCont .precombatMain)))
        else
          -- The turn-based draw happens before triggers (ruling 770).
          let g := g.draw g.activePlayer 1 (cause := some (.turnBased .drawStepDraw))
          if g.over then g
          else g.chainTask (.driver (.receivePriority g.activePlayer))
      | .declareAttackers =>
        if !g.stillInGame g.activePlayer then
          g.chainTask (.driver (.receivePriority g.activePlayer))
        else
          g.change (.pending .declareAttackers)
      | .declareBlockers =>
        let attackers := g.battlefield.filter (·.status.attacking)
        if attackers.isEmpty then
          -- CR 509.1 / 508.8: declare blockers step began because creatures attacked
          -- earlier this combat even though none remain attacking; skip blocker
          -- declaration and grant priority.
          (g.change (.blockersQueue #[])).chainTask (.driver (.receivePriority g.activePlayer))
        else
          let ps := g.defendingPlayers
          let teamQueue := ps.foldl (fun (acc : Array PlayerId) pid =>
            if acc.any (fun q => q == pid || g.areTeammates q pid) then acc
            else acc.push pid) #[]
          if teamQueue.isEmpty then
            let opp := g.defendingPlayer
            if attackers.any (·.status.attackingTarget.isNone) &&
                (g.livingOpponents g.activePlayer).any (fun pl => pl.id == opp) then
              g.changes #[.pending .declareBlockers, .blockersQueue #[opp]]
            else
              -- CR 509.1 / 509.1h / 509.3g / 800.4: attackers remain (CR 506.4c),
              -- but every attacked player has left the game (or no living opponent
              -- remains); no blockers are declared, so unblocked attackers still
              -- become unblocked (CR 509.1h) before priority is granted.
              let g := g.change (.blockersQueue #[])
              let g :=
                if g.over then g
                else
                  g.withBatch (some (.turnBased .declareBlockers)) fun g =>
                    g.battlefield.foldl (fun acc o =>
                      if o.status.attacking && !o.status.blocked then
                        acc.record (GameEvent.remainedUnblocked acc.turnNumber (acc.snapshot o)
                          (cause := some (.turnBased .declareBlockers)))
                      else acc) g
              if g.over then g
              else g.chainTask (.driver (.receivePriority g.activePlayer))
          else
            g.changes #[.pending .declareBlockers, .blockersQueue teamQueue]
      | .combatDamage =>
        g.beginCombatDamageAssignmentWith drain
      | .upkeep =>
        g.chainTask (.driver (.receivePriority g.activePlayer))
      | .beginningOfCombat =>
        let ap := g.activePlayer
        let g :=
          if g.extraCombatUntapAllControlled then
            -- Moraug, Fury of Akoum: untap all creatures you control at beginning of that combat.
            let ctrlIds : Array ObjectId :=
              g.battlefield.filterMap fun o =>
                if g.isCreature o && o.status.tapped && g.controlledBy o ap then
                  some o.id
                else none
            if ctrlIds.isEmpty then g
            else g.untapPermanentsLoop ctrlIds (cause := some (.gameRule .spellCast)) (logged := true)
          else if g.extraCombatUntapAttacked then
            -- CR 508.4 / World at War ruling 1693: only creatures declared as attackers
            -- this turn "attacked"; creatures put onto the battlefield attacking did not.
            let attackedIds : Array ObjectId :=
              g.battlefield.filterMap fun o =>
                if g.isCreature o && o.status.tapped && g.declaredAsAttackerThisTurn o.id then
                  some o.id
                else none
            if attackedIds.isEmpty then g
            else g.untapPermanentsLoop attackedIds (cause := some (.gameRule .spellCast)) (logged := true)
          else g
        if g.over then g
        else g.chainTask (.driver (.receivePriority ap))
      | .end =>
        g.chainTask (.driver (.receivePriority g.activePlayer))
      | .cleanup =>
        -- CR 514.1–514.3.
        let g := g.discardToMaxHandSize
        if g.over then g
        else g.chainTask (.driver (.turnStep .cleanupAfterDiscard))
      | .precombatMain =>
        let ap := g.activePlayer
        let g := g.addLoreAfterDrawStep
        if g.over then g
        else g.chainTask (.driver (.receivePriority ap))
      | _ =>
        g.chainTask (.driver (.receivePriority g.activePlayer))
    | .untapStepAfterPhaseIn =>
      let ap := g.activePlayer
      let ownIds := (g.permanentsOf ap).map (·.id)
      let otherIds :=
        (g.battlefield.filter (fun o => g.untapsDuringOtherUntapStep o ap && !ownIds.contains o.id)).map (·.id)
      let ids := ownIds ++ otherIds
      let g := g.withBatch (some (.turnBased .untapAll)) fun g =>
        g.untapStepPermanents ids
      if g.over then g
      else g.chainTask (.driver (.turnStep .recordUntapStepEnded))
    | .recordUntapStepEnded =>
      -- No priority (CR 502.4). Any enclosing `.beginStepCont .upkeep` runs next.
      g.recordStepEnded .untap
    | .cleanupAfterDiscard =>
      let g := g.clearEOT
      if g.over then g
      else g.chainTask (.driver (.turnStep .cleanupAfterClearEot))
    | .cleanupAfterClearEot =>
      -- CR 514.3 / 704.3: run cleanup SBAs via `.sbaFixpoint { forCleanup := true }`,
      -- which schedules `.postSbaCleanup stOut.didSba` at fixpoint.
      g.chainTask (.sbaFixpoint { forCleanup := true })
    | .postSbaCleanup sba =>
      if sba || g.hasWaitingTriggers then
        let g := g.change (.cleanupGivesPriority true)
        let g := g.logMsg "Players receive priority during cleanup (CR 514.3a)"
        g.chainTask (.driver (.receivePriority g.activePlayer))
      else
        -- The cleanup step ends (CR 500.3) and the turn ends.
        let g := g.emptyManaPools
        let g := g.recordStepEnded .cleanup
        if g.over then g
        else g.chainTask (.driver (.turnStep .endTurnAfterCleanupStepEnded))
    | .endTurnAfterCleanupStepEnded =>
      let g := g.recordPhaseEnded .ending
      if g.over then g
      else g.chainTask (.driver (.turnStep (.startNextTurn true)))
    | .startNextTurn runBeginTurn =>
      let (g, nextP, departed) := g.prepareStartNextTurn
      if g.over then g
      else g.chainTask (.driver (.turnStep (.continueStartNextTurn nextP departed runBeginTurn #[])))
    | .continueStartNextTurn nextP remainingDeparted runBeginTurn alreadyExpired =>
      g.stepContinueStartNextTurn nextP remainingDeparted runBeginTurn alreadyExpired
    | .advanceStep =>
      let g := g.emptyManaPools
      match g.step.next? with
      | some st =>
        -- CR 508.8: skip declare blockers and combat damage only if no creature was
        -- declared as an attacker or put onto the battlefield attacking this combat.
        if g.step == .declareAttackers && !g.hadAttackersThisCombat then
          let g := g.recordStepEnded g.step
          if g.over then g
          else g.chainTask (.driver (.turnStep (.beginStepCont .endOfCombat)))
        else if g.step == .combatDamage && g.pendingRegularCombatDamage then
          let g := g.recordStepEnded .combatDamage
          if g.over then g
          else g.chainTask (.driver (.turnStep (.beginStepCont .combatDamage)))
        else if g.step == .upkeep && g.inUpkeepOnlyBeginningPhase then
          -- CR 500.8 / Obeka: an upkeep-only additional beginning phase skips the draw step.
          let g := g.recordStepEnded .upkeep
          if g.over then g
          else g.chainTask (.driver (.turnStep .advanceAfterStepEnded))
        else if let some extraSt := g.pendingExtraSteps.back? then
          let curStep := g.step
          let g := g.recordStepEnded curStep
          if g.over then g
          else if curStep.phase != extraSt.phase then
            g.chainTask (.driver (.turnStep .advanceAfterStepEnded))
          else
            g.chainTask (.driver (.turnStep (.beginStepCont extraSt)))
        else if g.nextStepIsExtraCombat || (g.step == .endOfCombat && !g.pendingAfterPhaseStack.isEmpty) then
          let curStep := g.step
          let g := g.recordStepEnded curStep
          if g.over then g
          else g.chainTask (.driver (.turnStep .advanceAfterStepEnded))
        else
          let curStep := g.step
          let g := g.recordStepEnded curStep
          if g.over then g
          else if curStep.phase != st.phase then
            g.chainTask (.driver (.turnStep .advanceAfterStepEnded))
          else
            g.chainTask (.driver (.turnStep (.beginStepCont st)))
      | none =>
        -- Leaving cleanup. If CR 514.3a granted priority this step, another
        -- cleanup step begins; otherwise the turn ends (CR 514.3 / 500.3).
        let g := g.recordStepEnded .cleanup
        if g.over then g
        else if g.cleanupGivesPriority then
          g.chainTask (.driver (.turnStep (.beginStepCont .cleanup)))
        else
          g.chainTask (.driver (.turnStep .endTurnAfterCleanupStepEnded))
    | .advanceAfterStepEnded =>
      if let some extraSt := g.pendingExtraSteps.back? then
        let g := g.recordPhaseEnded g.step.phase
        if g.over then g
        else g.chainTask (.driver (.turnStep (.beginStepCont extraSt)))
      else if (g.step == .endOfCombat || (g.step == .upkeep && g.inUpkeepOnlyBeginningPhase) || (g.step == .draw && g.inCombatExtraBeginningPhase)) &&
          g.pendingAfterPhaseStack.back? == some .combat then
        let g := g.recordPhaseEnded g.step.phase
        if g.over then g
        else g.chainTask (.driver (.turnStep (.beginStepCont .beginningOfCombat)))
      else if (g.step == .endOfCombat || (g.step == .upkeep && g.inUpkeepOnlyBeginningPhase) || (g.step == .draw && g.inCombatExtraBeginningPhase)) &&
          g.pendingAfterPhaseStack.back? == some .upkeepOnlyBeginning then
        let g := g.recordPhaseEnded g.step.phase
        if g.over then g
        else
          let g := g.logMsg "An additional beginning phase (upkeep step only) begins (CR 500.8)"
          g.chainTask (.driver (.turnStep (.beginStepCont .upkeep)))
      else if (g.step == .endOfCombat || (g.step == .upkeep && g.inUpkeepOnlyBeginningPhase) || (g.step == .draw && g.inCombatExtraBeginningPhase)) &&
          g.pendingAfterPhaseStack.back? == some .fullBeginning then
        let g := g.recordPhaseEnded g.step.phase
        if g.over then g
        else
          let g := if g.step == .endOfCombat then g.clearCombat else g
          let g := g.logMsg "An additional beginning phase begins (CR 500.8)"
          let g := g.chainTask (.driver (.turnStep (.beginStep .untap)))
          g.chainTask (.driver (.turnStep (.beginStepCont .upkeep)))
      else if g.step == .upkeep && g.inUpkeepOnlyBeginningPhase then
        let g := g.recordPhaseEnded .beginning
        if g.over then g
        else if g.pendingExtraMainAfterCombat == 0 && g.firstPostcombatMainEnded then
          g.chainTask (.driver (.turnStep (.beginStepCont .end)))
        else
          g.chainTask (.driver (.turnStep (.beginStepCont .postcombatMain)))
      else if g.step == .draw && g.inCombatExtraBeginningPhase then
        let g := g.recordPhaseEnded .beginning
        if g.over then g
        else if g.pendingExtraMainAfterCombat == 0 && g.firstPostcombatMainEnded then
          g.chainTask (.driver (.turnStep (.beginStepCont .end)))
        else
          g.chainTask (.driver (.turnStep (.beginStepCont .postcombatMain)))
      else if g.nextStepIsExtraCombat then
        let g := g.recordPhaseEnded g.step.phase
        if g.over then g
        else g.chainTask (.driver (.turnStep (.beginStepCont .beginningOfCombat)))
      else if g.step == .endOfCombat && g.pendingExtraMainAfterCombat == 0 && g.firstPostcombatMainEnded then
        -- CR 500.8 / Moraug ruling: extra combat(s) after postcombat main proceed directly to the end step.
        let g := g.recordPhaseEnded g.step.phase
        if g.over then g
        else g.chainTask (.driver (.turnStep (.beginStepCont .end)))
      else if g.step == .postcombatMain && g.pendingExtraBeginningPhases > 0 then
        -- CR 500.8 / Shadow of the Second Sun: an additional beginning phase occurs after postcombat main.
        let g := g.recordPhaseEnded g.step.phase
        if g.over then g
        else
          let g := g.logMsg "An additional beginning phase begins"
          let g := g.chainTask (.driver (.turnStep (.beginStep .untap)))
          g.chainTask (.driver (.turnStep (.beginStepCont .upkeep)))
      else if g.step == .draw && g.inExtraBeginningPhase then
        let g := g.recordPhaseEnded g.step.phase
        if g.over then g
        else if g.pendingExtraBeginningPhases > 0 then
          let g := g.logMsg "An additional beginning phase begins"
          let g := g.chainTask (.driver (.turnStep (.beginStep .untap)))
          g.chainTask (.driver (.turnStep (.beginStepCont .upkeep)))
        else
          g.chainTask (.driver (.turnStep (.beginStepCont .end)))
      else
        match g.step.next? with
        | some st =>
          let g := g.recordPhaseEnded g.step.phase
          if g.over then g
          else g.chainTask (.driver (.turnStep (.beginStepCont st)))
        | none => g

/-- Step `st` synchronously inside a fresh task scope and drive the trampoline
until idle, a prompt opens, or `g.tasks` returns to its prior depth. -/
def runTurnStepWith (g : Game) (drain : TrampolineDrain) (st : TurnMachineState) : Game :=
  let (g1, stop, _) := g.withProtectedTaskPrefix fun g =>
    g.withFreshTaskScope fun g => (g.stepTurnMachineWith drain st, ())
  drain g1 stop

/-- Begin the active player's turn (CR 500.4 / 502). -/
def beginTurnWith (g : Game) (drain : TrampolineDrain) : Game :=
  g.runTurnStepWith drain .beginTurn

end Game
end Mtg.Engine
