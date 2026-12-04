import Mtg.Engine.Game.Library

/-!
# Game-End Finality, Control-Effect Expiry & Departure Reconciliation (`Game.ProposalReversal.ControlCleanup`)

`playerCantWin`, `decideGameIfFinished`, `changeControl`,
`reconcilePostReplayDepartures`, and `isProposalReplayPaused`.
-/

namespace Mtg.Engine
namespace Game

/-- True when a permanent or command-zone object's static ability states `p`
can't win the game (CR 104.2b / 114.4). -/
def playerCantWin (g : Game) (p : PlayerId) : Bool :=
  let check (o : GameObject) : Bool :=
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
  g.battlefield.any check || (g.zoneObjects .command).any check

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

/-- Exile each `(oid, logLine, prevCtrl)` in `remaining` sequentially (CR 800.4a /
800.4c), pausing and chaining `.endControlExileLoop` if a CR 616.1 replacement
choice opens and emitting `logLine` only once the permanent has arrived in
`.exile` (CR 614.6). -/
@[export mtg_game_run_end_control_exile_loop]
def runEndControlExileLoop (g : Game)
    (remaining : Array (ObjectId × String × Option PlayerId))
    (cause : Option EventCause := none)
    (pendingLog : Option (ObjectId × String) := none)
    (extraSkipIds : Array ObjectId := #[])
    (suppressInteractive : Bool := false) : Game :=
  let quiet :=
    suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
  if remaining.isEmpty && pendingLog.isNone then g
  else if !quiet && g.sbaPaused then
    g.chainWork
      (.endControlExileLoop remaining cause pendingLog extraSkipIds)
  else
    (g.withFreshTaskScope fun g =>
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
              g := g'
              let nowQuiet :=
                suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
              if !nowQuiet && g.sbaPaused then
                let rem := remaining.extract (i + 1) remaining.size
                g := g.chainWork
                  (.endControlExileLoop rem cause (some (oid, logLine)) skipIds)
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
      (g, ())).1

/-- Reconcile game-over finality, departed Layer 2 `.control` effects, departed
CR 724 `.controlsPlayer` effects (ended under CR 800.4a), departed non-card
`.stack` / `.command` objects, and unqueued CR 800.4c orphan battlefield
permanents after checkpoint replay completes on either synchronous or resumed
paths (CR 104.2a / 506.4 / 701.54a / 724 / 800.4a,c). -/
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
          g0.expireEffectSet
            (fun acc _ ce =>
              stackCmdCeaseObjs.any (fun (lid, lz) =>
                acc.effectExpiresWithLeavingObj lid lz allCoLeaving ce) ||
              allEmbs.any (fun embId =>
                acc.effectExpiresWithLeavingObj embId .command allCoLeaving ce))
            { cause := leaveCause
              preState? := some pre
              extraSkipIds := skipPreIds
              computeCoDeparting := false
              openBatch := false
              reconcileControl := false
              flushLinkedExile := false
              controlLogStyle := .none
              expireControl := false
              expireEmblems := false
              expireRemaining := false }
      let g1 :=
        g0.objects.foldl (fun acc o =>
          if o.zone == .stack && !representedByCard o &&
              departedIds.any ((withoutDepartingCtrl acc).controlledBy o ·) then
            acc.ceaseToExist o.id (cause := leaveCause) (reconcileControl := false)
              (suppressReturnLog := true) (preState? := some pre) (skipLogIds := skipPreIds)
              (coLeavingIds := allCoLeaving)
          else acc) g0
      g1.objects.foldl (fun acc o =>
        if o.zone == .command && !representedByCard o &&
            departedIds.any (fun p => o.owner == p || (withoutDepartingCtrl acc).controlledBy o p) then
          acc.ceaseToExist o.id (cause := leaveCause) (reconcileControl := false)
            (suppressReturnLog := true) (preState? := some pre) (skipLogIds := skipPreIds)
            (coLeavingIds := allCoLeaving)
        else acc) g1
    let g :=
      if ctrlEids.isEmpty && stackCmdCeaseIds.isEmpty then
        expireDepartedControlsPlayers g
      else
        g.endControlEffectsSimultaneously ctrlEids (cause := leaveCause)
          (preExpire := fun g0 => ceaseDepartedStackAndCommand (expireDepartedControlsPlayers g0))
          (preState? := some pre) (extraSkipIds := skipPreIds)
          (suppressInteractive := suppressInteractive)
    let alreadyQueued (oid : ObjectId) : Bool :=
      g.tasks.any (inActiveEndControlExile oid)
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
        if g.currentBatch.isNone then
          g.flushQueuedLinkedExile (suppressInteractive := suppressInteractive)
        else g
    g.flushPendingPfeCheck (keepStillPlayable := g.hasPendingPfeWork)

def isProposalReplayPaused (g : Game) : Bool :=
  match g.pending with
  | .chooseReplacement .. | .chooseLegend .. => true
  | _ => false

end Game
end Mtg.Engine
