import Mtg.Engine.Game.Library

/-!
# Proposal Checkpoint Reversal & Post-Replay Departure Reconciliation (CR 734.1 / 800.4)

Game-end finality checks, control-effect end/exile loops, post-replay departure
reconciliation (`reconcilePostReplayDepartures`), and CR 734.1–734.2 illegal-
proposal checkpoint reversal (`replayKeptStreamCore`,
`reverseToProposalCheckpointCore?`, `reverseToProposalCheckpoint?`).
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
      acc.tasks.any (inActiveEndControlExile oid)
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

private def resolveProposalRevId (m : Array (ObjectId × ObjectId)) (oid : ObjectId) : ObjectId :=
  match m.findSomeRev? (fun (afterId, origId) =>
      if afterId == oid then some origId else none) with
  | some origId => origId
  | none => oid

private def resolveProposalEffId (m : Array (EffectId × EffectId)) (eid : EffectId) : EffectId :=
  match m.findSomeRev? (fun (rawEid, actualEid) =>
      if rawEid == eid then some actualEid else none) with
  | some actualEid => actualEid
  | none => eid

private def remapProposalAttackTarget (ro : ObjectId → ObjectId) : AttackTarget → AttackTarget
  | .player p => .player p
  | .planeswalker pw => .planeswalker (ro pw)
  | .battle b => .battle (ro b)

private def remapProposalTarget (ro : ObjectId → ObjectId) : Target → Target
  | .player p => .player p
  | .permanent id => .permanent (ro id)
  | .card id => .card (ro id)

private def remapProposalStatus (ro : ObjectId → ObjectId) (s : Status) : Status :=
  { s with
    attackingTarget := s.attackingTarget.map (remapProposalAttackTarget ro)
    blocking := s.blocking.map ro
    phasedWith := s.phasedWith.map ro }

private def remapProposalPlayPerm (ro : ObjectId → ObjectId) (p : PlayPermission) : PlayPermission :=
  { p with
    prepareSource := p.prepareSource.map ro
    requireCondition? := p.requireCondition?.map fun (c, sid?) => (c, sid?.map ro) }

private def remapProposalGameObjNoId (ro : ObjectId → ObjectId) (o : GameObject) : GameObject :=
  { o with
    status := remapProposalStatus ro o.status
    sourceId := o.sourceId.map ro
    attachedTo := o.attachedTo.map ro
    attachedEventIdx := o.attachedEventIdx.map (fun (hid, idx) => (ro hid, idx))
    linkedExile := o.linkedExile.map ro
    leaveTriggerExile := o.leaveTriggerExile.map ro
    triggerCauseId := o.triggerCauseId.map ro
    triggerCauseStatus := o.triggerCauseStatus.map (remapProposalStatus ro)
    triggerCauseIds := o.triggerCauseIds.map ro
    exiledBy := o.exiledBy.map ro
    exilePlayPermissions := o.exilePlayPermissions.map (·.map (remapProposalPlayPerm ro)) }

private def remapProposalGameObj (ro : ObjectId → ObjectId) (o : GameObject) : GameObject :=
  { remapProposalGameObjNoId ro o with id := ro o.id }

private def remapProposalEventObjNoId (ro : ObjectId → ObjectId) (eo : EventObject) : EventObject :=
  { eo with
    blockingIds := eo.blockingIds.map ro
    attachedTo := eo.attachedTo.map ro
    attackingTarget := eo.attackingTarget.map (remapProposalAttackTarget ro) }

private def remapProposalEventObj (ro : ObjectId → ObjectId) (eo : EventObject) : EventObject :=
  { remapProposalEventObjNoId ro eo with id := eo.id.map ro }

private def remapProposalRepEffKind (ro : ObjectId → ObjectId) :
    ReplacementEffectKind → ReplacementEffectKind
  | .entersUntappedBehold bid sub => .entersUntappedBehold (ro bid) sub
  | .entersUntappedRevealHand rid => .entersUntappedRevealHand (ro rid)
  | .entersTappedAndAttacking tgt? => .entersTappedAndAttacking (tgt?.map (remapProposalAttackTarget ro))
  | .entersAsCopyCreatureUntilEot tid => .entersAsCopyCreatureUntilEot (ro tid)
  | .asEntersAttachAura hid => .asEntersAttachAura (ro hid)
  | k => k

private def remapProposalRepId (ro : ObjectId → ObjectId) (r : ReplacementId) : ReplacementId :=
  { r with
    kind := remapProposalRepEffKind ro r.kind
    object := r.object.map ro
    grantor := r.grantor.map ro }

private def remapProposalRepKind (ro : ObjectId → ObjectId) : ReplacementKind → ReplacementKind
  | .entersTappedSelf oid => .entersTappedSelf (ro oid)
  | .entersUntappedPayLife oid l => .entersUntappedPayLife (ro oid) l
  | .entersTappedDeclinePayLife oid => .entersTappedDeclinePayLife (ro oid)
  | .entersUntappedBehold oid bid s => .entersUntappedBehold (ro oid) (ro bid) s
  | .entersTappedDeclineBehold oid => .entersTappedDeclineBehold (ro oid)
  | .entersUntappedRevealHand oid rid => .entersUntappedRevealHand (ro oid) (ro rid)
  | .entersTappedDeclineRevealHand oid => .entersTappedDeclineRevealHand (ro oid)
  | .asEntersChooseColor oid c => .asEntersChooseColor (ro oid) c
  | .asEntersChooseCreatureType oid s => .asEntersChooseCreatureType (ro oid) s
  | .asEntersChooseOdd oid o => .asEntersChooseOdd (ro oid) o
  | .asEntersChooseCardName oid n => .asEntersChooseCardName (ro oid) n
  | .asEntersChooseCardType oid t => .asEntersChooseCardType (ro oid) t
  | .asEntersChooseAnchor oid a => .asEntersChooseAnchor (ro oid) a
  | .asEntersChooseNumber oid n => .asEntersChooseNumber (ro oid) n
  | .entersUntapped oid => .entersUntapped (oid.map ro)
  | .entersTappedAndAttacking oid tgt? =>
    .entersTappedAndAttacking (oid.map ro) (tgt?.map (remapProposalAttackTarget ro))
  | .saveFromDestroyRemoveCounters oid k => .saveFromDestroyRemoveCounters (ro oid) k
  | .entersWithCountersSelf oid k a => .entersWithCountersSelf (ro oid) k a
  | .entersUnderControl oid c => .entersUnderControl (oid.map ro) c
  | .entersAsCopy oid t => .entersAsCopy (oid.map ro) t
  | .entersAsCopyCreatureUntilEot oid tid => .entersAsCopyCreatureUntilEot (ro oid) (ro tid)
  | .declineEntersAsCopy oid => .declineEntersAsCopy (ro oid)
  | .entersBackFaceUp oid => .entersBackFaceUp (oid.map ro)
  | .asEntersAttachAura oid hid => .asEntersAttachAura (ro oid) (ro hid)
  | .entersWithExtraCounters oid k a => .entersWithExtraCounters (oid.map ro) k a
  | .modifyCountersPut oid k a m sc? bp? => .modifyCountersPut (oid.map ro) k a m sc? bp?
  | .exileInsteadOfStackLeave oid => .exileInsteadOfStackLeave (oid.map ro)
  | .reboundExile oid p => .reboundExile (ro oid) p
  | .exileInsteadOfGraveyard oid w => .exileInsteadOfGraveyard (oid.map ro) w
  | .shieldCounterDestroy oid => .shieldCounterDestroy (ro oid)
  | .addNoncombatDamage src b => .addNoncombatDamage (src.map ro) b
  | .multiplyDamage src f => .multiplyDamage (src.map ro) f
  | .stunCounterUntap oid => .stunCounterUntap (ro oid)
  | k => k

private def remapProposalPrevKind (ro : ObjectId → ObjectId) : PreventionKind → PreventionKind
  | .preventAllDamageToPermanent tid => .preventAllDamageToPermanent (ro tid)
  | .preventAllDamageFromSource sid => .preventAllDamageFromSource (ro sid)
  | .protectionPreventDamage pid sid => .protectionPreventDamage (ro pid) (ro sid)
  | .shieldCounterPreventDamage oid => .shieldCounterPreventDamage (ro oid)
  | .preventNextDamageToPermanent tid n => .preventNextDamageToPermanent (ro tid) n
  | k => k

private def remapProposalDuration (ro : ObjectId → ObjectId) : EffectDuration → EffectDuration
  | .whileSourceOnBattlefield s => .whileSourceOnBattlefield (ro s)
  | .whileTapped s => .whileTapped (ro s)
  | .untilSourceLeaves s => .untilSourceLeaves (ro s)
  | .whileSourceHasCounter s k => .whileSourceHasCounter (ro s) k
  | .whileControlledBy s p => .whileControlledBy (ro s) p
  | .whileInZone o z => .whileInZone (ro o) z
  | d => d

private def remapProposalScope (ro : ObjectId → ObjectId) : ObjectScope → ObjectScope
  | .objects ids => .objects (ids.map ro)
  | s => s

private def remapProposalGameRule (ro : ObjectId → ObjectId) : GameRule → GameRule
  | .cantUntap o s => .cantUntap (ro o) (ro s)
  | .cantBeBlockedByPlayer o p => .cantBeBlockedByPlayer (ro o) p
  | .cantBeBlockedExceptByHaste o => .cantBeBlockedExceptByHaste (ro o)
  | .cantBlock o => .cantBlock (ro o)
  | .goaded o g => .goaded (ro o) g
  | .cantAttackPlayer o p pw incl pwPred? => .cantAttackPlayer (ro o) p pw incl pwPred?
  | .uncounterable o => .uncounterable (ro o)
  | .commandEmblem o => .commandEmblem (ro o)
  | .extraTrigger o n => .extraTrigger (ro o) n
  | r => r

private def remapProposalPlayPermSpec (ro : ObjectId → ObjectId) :
    PlayPermissionSpec → PlayPermissionSpec
  | .playFromExile o perm => .playFromExile (ro o) (remapProposalPlayPerm ro perm)
  | .flashback o => .flashback (ro o)
  | .colorlessGrant o c => .colorlessGrant (ro o) (ro c)

private def remapProposalEffSpec (ro : ObjectId → ObjectId) :
    ContinuousEffectSpec → ContinuousEffectSpec
  | .layered sc e d => .layered (remapProposalScope ro sc) e (remapProposalDuration ro d)
  | .playerRule p (.protectionFrom q srcId? ctrl?) d =>
    .playerRule p (.protectionFrom q (srcId?.map ro) ctrl?) (remapProposalDuration ro d)
  | .playerRule p (.hexproof from? srcId? ctrl?) d =>
    .playerRule p (.hexproof from? (srcId?.map ro) ctrl?) (remapProposalDuration ro d)
  | .playerRule p r d => .playerRule p r (remapProposalDuration ro d)
  | .gameRule r d => .gameRule (remapProposalGameRule ro r) (remapProposalDuration ro d)
  | .replacement r d =>
    .replacement
      { r with
        id := remapProposalRepId ro r.id
        source := r.source.map ro
        kind := remapProposalRepKind ro r.kind }
      (remapProposalDuration ro d)
  | .prevention r d =>
    .prevention
      { r with
        id := remapProposalRepId ro r.id
        source := r.source.map ro
        kind := remapProposalPrevKind ro r.kind }
      (remapProposalDuration ro d)
  | .permission p r d => .permission p (remapProposalPlayPermSpec ro r) (remapProposalDuration ro d)

private def remapProposalCause (ro : ObjectId → ObjectId) (re : EffectId → EffectId) :
    EventCause → EventCause
  | .costPayment k p fo => .costPayment k p (fo.map ro)
  | .oneShotEffect eid src ctrl => .oneShotEffect (eid.map re) (src.map ro) ctrl
  | .replaced rep orig => .replaced (remapProposalRepId ro rep) (remapProposalCause ro re orig)
  | c => c

private def remapProposalStepOutcome (ro : ObjectId → ObjectId) (o : StepOutcome) : StepOutcome :=
  { o with objects := o.objects.map ro }

private def remapProposalResolutionCastSpec (ro : ObjectId → ObjectId)
    (spec : ResolutionCastSpec) : ResolutionCastSpec :=
  { spec with
    eligible := spec.eligible.map ro
    cleanup :=
      match spec.cleanup with
      | .bottomExiledRandom o others => .bottomExiledRandom o (others.map ro)
      | .bottomLookedRandom ids => .bottomLookedRandom (ids.map ro)
      | c => c }

private def remapProposalDelayedKind (ro : ObjectId → ObjectId) :
    DelayedTriggerKind → DelayedTriggerKind
  | .endStepReturn oid => .endStepReturn (ro oid)
  | .endStepExile oid => .endStepExile (ro oid)
  | .endStepSacrifice oid => .endStepSacrifice (ro oid)
  | .endStepSacrificeUnless oid cond => .endStepSacrificeUnless (ro oid) cond
  | .endOfCombatExile oid => .endOfCombatExile (ro oid)
  | .endOfCombatSacrifice oid => .endOfCombatSacrifice (ro oid)
  | .endStepGraveReturn oid c => .endStepGraveReturn (ro oid) c
  | .copyNextInstantSorceryThisTurn (some (sid, fp)) =>
    .copyNextInstantSorceryThisTurn (some (sid.map ro, fp))
  | .generic pat grp intIf? eff oneShot expiry capTgts capSlots =>
    .generic pat grp intIf? eff oneShot expiry
      (capTgts.map (remapProposalTarget ro))
      (capSlots.map (·.map (remapProposalTarget ro)))
  | k => k

private def remapProposalStackEntry (ro : ObjectId → ObjectId) (re : EffectId → EffectId)
    (se : StackEntry) : StackEntry :=
  { se with
    objectId := ro se.objectId
    targets := se.targets.map (remapProposalTarget ro)
    delayedTrigger := se.delayedTrigger.map (fun (k, c) =>
      (remapProposalDelayedKind ro k, remapProposalCause ro re c))
    delayedStepEnv := se.delayedStepEnv.map (fun (vid, o) => (vid, remapProposalStepOutcome ro o)) }

private def remapProposalObjectChange (ro : ObjectId → ObjectId) : ObjectChange → ObjectChange
  | .linkedExile v => .linkedExile (v.map ro)
  | .pushLinkedExile id => .pushLinkedExile (ro id)
  | .leaveTriggerExile v => .leaveTriggerExile (v.map ro)
  | .pushLeaveTriggerExile id => .pushLeaveTriggerExile (ro id)
  | .exiledBy v => .exiledBy (v.map ro)
  | oc => oc

private def remapProposalContinuationChange (ro : ObjectId → ObjectId) (re : EffectId → EffectId) :
    ContinuationChange → ContinuationChange
  | .recentTokenIds v => .recentTokenIds (v.map ro)
  | .pendingFreeCopies v => .pendingFreeCopies (v.map (fun (p, ids, a, b) => (p, ids.map ro, a, b)))
  | .pendingMayCastFromExile v spec? =>
    .pendingMayCastFromExile
      (v.map (fun (p, ids, n) => (p, ids.map ro, n)))
      (spec?.map (remapProposalResolutionCastSpec ro))
  | .postCastCleanup v => .postCastCleanup (v.map fun
      | .cascadeBottom c id os => .cascadeBottom c (ro id) (os.map ro)
      | .grimaBottom vic id os => .grimaBottom vic (ro id) (os.map ro)
      | .copyCeaseToExist cid => .copyCeaseToExist (ro cid)
      | .lookedBottom c id os => .lookedBottom c (ro id) (os.map ro))
  | .conniveSource v => .conniveSource (v.map ro)
  | .stagedAttackTokenBatches v => .stagedAttackTokenBatches (v.map (fun b =>
      { b with
        attackingTarget := b.attackingTarget.map (remapProposalAttackTarget ro)
        cause := b.cause.map (remapProposalCause ro re) }))
  | .stashedCause v => .stashedCause (v.map (remapProposalCause ro re))
  | .resolvingSpell v => .resolvingSpell (v.map ro)
  | .resolvingAbility v => .resolvingAbility (v.map ro)
  | .afterRandom v => .afterRandom (match v with
      | .putOnTop p ids => .putOnTop p (ids.map ro)
      | ar => ar)
  | .resolutionFinish v => .resolutionFinish (v.map fun
      | .ability oid snap ctrl sid sc =>
        .ability (ro oid) (remapProposalEventObj ro snap) ctrl (sid.map ro) sc
      | .spell se snap fg =>
        .spell (remapProposalStackEntry ro re se) (remapProposalEventObj ro snap) fg)
  | .pendingResolvedEvent v => .pendingResolvedEvent (v.map (fun (eo, p, c) =>
      (remapProposalEventObj ro eo, p, remapProposalCause ro re c)))
  | .stepEnv v => .stepEnv (v.map (fun (vid, o) => (vid, remapProposalStepOutcome ro o)))
  | .bindStepOutcome vid o => .bindStepOutcome vid (remapProposalStepOutcome ro o)
  | cc => cc

/-- Deliver a randomly chosen object `chosenId?` (`some id` when selected, `none` when all
candidates vanished) into the topmost `TaskFrame.interp` waiting on `InterpCont.afterRandomObject`. -/
def deliverRandomObject (g : Game) (chosenId? : Option ObjectId) : Game := Id.run do
  let mut i := g.tasks.size
  while i > 0 do
    i := i - 1
    if let .interp st := g.tasks[i]! then
      if let some (.afterRandomObject act _) := st.stack.back? then
        let st' := { st with stack := st.stack.pop.push (.afterRandomObject act chosenId?) }
        return g.change (.setTasks (g.tasks.set! i (.interp st')))
  return g

/-- Step one `CheckpointReplayEvent` inside `replayKeptStreamCore` (CR 734.1–734.2 /
800.4a). -/
@[noinline] private def replayKeptStreamStepEvent
    (fullKeptStream : Array (Bool × CheckpointReplayEvent))
    (revMap : Array (ObjectId × ObjectId))
    (minPostCkptEffId : Nat)
    (effectiveOrigNextEffs : Array Nat)
    (fullIdx : Nat) (fromAction : Bool)
    (st : Game × Array (ObjectId × ObjectId) × Array (EffectId × EffectId) × Array ObjectId)
    (ev : CheckpointReplayEvent) :
    Game × Array (ObjectId × ObjectId) × Array (EffectId × EffectId) × Array ObjectId :=
  let isLibZone : Zone → Bool
    | .library _ => true
    | _ => false
  let inLibraryObjs (objs : Array GameObject) (cid : ObjectId) : Bool :=
    (objs.find? (·.id == cid)).any (fun o => isLibZone o.zone)
  let effObjId? : ContinuousEffectSpec → Option ObjectId
    | .layered (.objects #[id]) _ _ => some id
    | .permission _ (.playFromExile id _) _
    | .permission _ (.flashback id) _
    | .permission _ (.colorlessGrant id _) _ => some id
    | .gameRule (.cantUntap id _) _
    | .gameRule (.cantBeBlockedByPlayer id _) _
    | .gameRule (.cantBeBlockedExceptByHaste id) _
    | .gameRule (.cantBlock id) _
    | .gameRule (.uncounterable id) _
    | .gameRule (.commandEmblem id) _ => some id
    | .replacement r _ => r.id.object
    | .prevention p _ => p.id.object
    | _ => none
  let cleanupRemappedLeavingId (origId : ObjectId) (cause : EventCause) (g0 : Game) : Game :=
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
        effObjId? eff == some origId ||
          (prepCopyId?.isSome && effObjId? eff == prepCopyId?) ||
          (match eff.duration with
           | .whileInZone wid _
           | .whileSourceOnBattlefield wid
           | .whileTapped wid
           | .untilSourceLeaves wid
           | .whileSourceHasCounter wid _ => wid == origId
           | _ => false) ||
          (match eff with
           | .gameRule (.cantUntap _ src) _ => src == origId
           | .permission _ (.playFromExile _ perm) _ => perm.prepareSource == some origId
           | .layered (.objects ids) _ _ =>
             ids.contains origId && ids.all (fun id => id == origId || (acc.findObject? id).isNone)
           | _ => false)
      if tied then acc.record (GameEvent.effectExpired acc.turnNumber eid eff (cause := cause))
      else acc) g0
  let roWith (lm : Array (ObjectId × ObjectId)) (g0 : Game) (oid : ObjectId) : ObjectId :=
    let r1 := resolveProposalRevId revMap oid
    let r2 := resolveProposalRevId lm r1
    if r1 != oid then
      let f := g0.followMoved r2
      if f != r2 && (g0.findObject? f).isSome then f else r2
    else r2
  let mintObjId (gCur : Game) (lm : Array (ObjectId × ObjectId)) (oid : ObjectId) :
      ObjectId × Array (ObjectId × ObjectId) :=
    if oid.raw < gCur.nextObjectId || (gCur.findObjectIdx? oid).isSome then
      let freshId : ObjectId := ⟨gCur.nextObjectId⟩
      let r1 := resolveProposalRevId revMap oid
      (freshId, if freshId == oid then lm else lm.push (r1, freshId))
    else
      (oid, lm)
  let ensurePostCkptEffId (g0 : Game) (effRev : Array (EffectId × EffectId)) (rawEid : EffectId) :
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
  let rec ensureRulesCause (ro : ObjectId → ObjectId) (g0 : Game)
      (effRev : Array (EffectId × EffectId)) :
      EventCause → EventCause × Array (EffectId × EffectId)
    | .costPayment k p fo => (.costPayment k p (fo.map ro), effRev)
    | .oneShotEffect (some rawEid) src ctrl =>
      let (actualEid, effRev1) := ensurePostCkptEffId g0 effRev rawEid
      (.oneShotEffect (some actualEid) (src.map ro) ctrl, effRev1)
    | .oneShotEffect none src ctrl => (.oneShotEffect none (src.map ro) ctrl, effRev)
    | .replaced rep orig =>
      let (orig', effRev1) := ensureRulesCause ro g0 effRev orig
      (.replaced (remapProposalRepId ro rep) orig', effRev1)
    | c => (c, effRev)
  let rec ensurePayloadCause (ro : ObjectId → ObjectId) (g0 : Game)
      (effRev : Array (EffectId × EffectId)) :
      EventCause → Game × EventCause × Array (EffectId × EffectId)
    | .costPayment k p fo => (g0, .costPayment k p (fo.map ro), effRev)
    | .oneShotEffect (some rawEid) src ctrl =>
      let (actualEid, effRev1) := ensurePostCkptEffId g0 effRev rawEid
      let g1 :=
        if actualEid.raw >= g0.nextEffectId then
          g0.record (.engine g0.turnNumber (.nextEffectId (actualEid.raw + 1)))
        else g0
      (g1, .oneShotEffect (some actualEid) (src.map ro) ctrl, effRev1)
    | .oneShotEffect none src ctrl => (g0, .oneShotEffect none (src.map ro) ctrl, effRev)
    | .replaced rep orig =>
      let (g1, orig', effRev1) := ensurePayloadCause ro g0 effRev orig
      (g1, .replaced (remapProposalRepId ro rep) orig', effRev1)
    | c => (g0, c, effRev)
  let ensureStackEntry (ro : ObjectId → ObjectId) (g0 : Game)
      (effRev : Array (EffectId × EffectId)) (se : StackEntry) :
      Game × StackEntry × Array (EffectId × EffectId) :=
    let (g1, dt', effRev1) :=
      match se.delayedTrigger with
      | some (k, c) =>
        let (g', c', e') := ensurePayloadCause ro g0 effRev c
        (g', some (remapProposalDelayedKind ro k, c'), e')
      | none => (g0, none, effRev)
    (g1,
      { se with
        objectId := ro se.objectId
        targets := se.targets.map (remapProposalTarget ro)
        delayedTrigger := dt'
        delayedStepEnv := se.delayedStepEnv.map (fun (vid, o) => (vid, remapProposalStepOutcome ro o)) },
      effRev1)
  let ensureStackTriggerSpec (ro : ObjectId → ObjectId) (g0 : Game)
      (effRev : Array (EffectId × EffectId)) (sp : StackTriggerSpec) :
      Game × StackTriggerSpec × Array (EffectId × EffectId) :=
    let (g1, dt', effRev1) :=
      match sp.delayedTrigger with
      | some (k, c) =>
        let (g', c', e') := ensurePayloadCause ro g0 effRev c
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
  let ensureDelayedTrigger (ro : ObjectId → ObjectId) (g0 : Game)
      (effRev : Array (EffectId × EffectId)) (dt : DelayedTrigger) :
      Game × DelayedTrigger × Array (EffectId × EffectId) :=
    let (g1, c', effRev1) := ensurePayloadCause ro g0 effRev dt.cause
    (g1,
      { dt with
        source := dt.source.map (remapProposalGameObj ro)
        kind := remapProposalDelayedKind ro dt.kind
        cause := c'
        stepEnv := dt.stepEnv.map (fun (vid, o) => (vid, remapProposalStepOutcome ro o)) },
      effRev1)
  let ensureContinuationChange (ro : ObjectId → ObjectId) (re : EffectId → EffectId)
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
            let (g', c1, e') := ensurePayloadCause ro gCur eCur c
            (g', some c1, e')
          | none => (gCur, none, eCur)
        gCur := g1
        eCur := e1
        out := out.push
          { b with
            attackingTarget := b.attackingTarget.map (remapProposalAttackTarget ro)
            cause := c' }
      return (gCur, .stagedAttackTokenBatches out, eCur)
    | .stashedCause (some c) =>
      let (g1, c', effRev1) := ensurePayloadCause ro g0 effRev c
      (g1, .stashedCause (some c'), effRev1)
    | .resolutionFinish (some (.spell se snap fg)) =>
      let (g1, se', effRev1) := ensureStackEntry ro g0 effRev se
      (g1, .resolutionFinish (some (.spell se' (remapProposalEventObj ro snap) fg)), effRev1)
    | .pendingResolvedEvent (some (eo, p, c)) =>
      let (g1, c', effRev1) := ensurePayloadCause ro g0 effRev c
      (g1, .pendingResolvedEvent (some (remapProposalEventObj ro eo, p, c')), effRev1)
    | cc => (g0, remapProposalContinuationChange ro re cc, effRev)
  let (gCur, liveMap, effRev, matIds) := st
  let evBatch : Option BatchId :=
    match ev with | .rules _ _ _ b | .engine _ _ b => b
  let res : Game × Array (ObjectId × ObjectId) × Array (EffectId × EffectId) × Array ObjectId :=
      let ro := roWith liveMap gCur
      let re := resolveProposalEffId effRev
      let queueUnreturnedLinked (curLiveMap : Array (ObjectId × ObjectId))
          (before : EventObject) (fromZ toZ : Zone) (rawSourceOnBattlefield : Bool)
          (g0 : Game) : Game :=
        if fromZ != .battlefield || toZ == .battlefield then g0
        else
          match before.id.bind g0.findObject? with
          | none => g0
          | some old =>
            let roCur := roWith curLiveMap g0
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
      match ev with
      | .engine t (.materializeObject obj libPos isInitial) _ =>
        let objDeparted :=
          obj.zone != .ante &&
            ((gCur.player obj.owner).leftTheGame ||
              ((obj.zone == .stack || obj.zone == .battlefield) &&
                obj.controller.any (fun c => (gCur.player c).leftTheGame)))
        if objDeparted then st
        else
          let matIds' := if matIds.contains obj.id then matIds else matIds.push obj.id
          let objNoId := remapProposalGameObjNoId ro obj
          let (freshId, liveMap') := mintObjId gCur liveMap obj.id
          let obj' := { objNoId with id := freshId }
          (gCur.record (.engine t (.materializeObject obj' libPos isInitial)), liveMap', effRev, matIds')
      | .engine t (.queuePfeCheck oid) _ =>
        let handledInStream :=
          fullKeptStream.any fun (_, kev) =>
            match kev with
            | .engine _ (.logPlayFromExileExpired loid _) _ => loid == oid
            | .engine _ (.clearPfeCheck oids) _ => oids.contains oid
            | _ => false
        if handledInStream then st
        else (gCur.record (.engine t (.queuePfeCheck (ro oid))), liveMap, effRev, matIds)
      | .engine t (.clearPfeCheck oids) _ =>
        let remapped := (oids.map ro).filter gCur.pendingPfeCheck.contains
        if remapped.isEmpty then st
        else (gCur.record (.engine t (.clearPfeCheck remapped)), liveMap, effRev, matIds)
      | .engine t (.logPlayFromExileExpired oid name) _ =>
        (gCur.record (.engine t (.logPlayFromExileExpired (ro oid) name)), liveMap, effRev, matIds)
      | .engine t (.nextEffectId v) _ =>
        let origNext := effectiveOrigNextEffs.getD fullIdx minPostCkptEffId
        if v > origNext then
          let rawEid : EffectId := ⟨v - 1⟩
          let (actualEid, effRev1) := ensurePostCkptEffId gCur effRev rawEid
          let nextV := max gCur.nextEffectId (actualEid.raw + 1)
          (gCur.record (.engine t (.nextEffectId nextV)), liveMap, effRev1, matIds)
        else
          let nextRulesCid? : Option EffectId := Id.run do
            for j in [fullIdx + 1 : fullKeptStream.size] do
              match fullKeptStream[j]!.2 with
              | .rules _ _ nextCause _ => return nextCause.oneShotEffectId?
              | _ => pure ()
            return none
          match nextRulesCid? with
          | some cid =>
            let (actualCid, effRev1) := ensurePostCkptEffId gCur effRev cid
            let nextV := max gCur.nextEffectId (actualCid.raw + 1)
            (gCur.record (.engine t (.nextEffectId nextV)), liveMap, effRev1, matIds)
          | none =>
            (gCur.record (.engine t (.nextEffectId (max gCur.nextEffectId v))), liveMap, effRev, matIds)
      | .engine t (.removeStackEntry oid) _ =>
        let origId := ro oid
        let gNext :=
          if gCur.stack.any (·.objectId == origId) then
            gCur.record (.engine t (.removeStackEntry origId))
          else gCur
        (gNext, liveMap, effRev, matIds)
      | .engine t (.pushStack se) _ =>
        let objId' := ro se.objectId
        if !((gCur.findObject? objId').any (·.zone == .stack) &&
            !(gCur.player se.controller).leftTheGame) then
          st
        else
          let (gCur1, se', effRev1) := ensureStackEntry ro gCur effRev se
          (gCur1.record (.engine t (.pushStack se')), liveMap, effRev1, matIds)
      | .engine t (.stackEntry oid sc) _ =>
        (gCur.record (.engine t (.stackEntry (ro oid) sc)), liveMap, effRev, matIds)
      | .engine t (.object oid oc) _ =>
        (gCur.record (.engine t (.object (ro oid) (remapProposalObjectChange ro oc))), liveMap, effRev, matIds)
      | .engine t (.continuation cc) _ =>
        let (gCur1, cc', effRev1) := ensureContinuationChange ro re gCur effRev cc
        (gCur1.record (.engine t (.continuation cc')), liveMap, effRev1, matIds)
      | .engine t (.pendingBlockerAssignments asgns) _ =>
        let asgns' := asgns.map (fun a =>
          { a with
            source := ro a.source
            toCreatures := a.toCreatures.map (fun (cid, d) => (ro cid, d)) })
        (gCur.record (.engine t (.pendingBlockerAssignments asgns')), liveMap, effRev, matIds)
      | .engine t (.priority nextP) _ =>
        let gNext :=
          if fromAction || (gCur.player gCur.priority).leftTheGame then
            let nextP' :=
              if (gCur.player nextP).leftTheGame && !gCur.livingPlayers.isEmpty then
                gCur.nextLiving nextP
              else nextP
            gCur.record (.engine t (.priority nextP'))
          else gCur
        (gNext, liveMap, effRev, matIds)
      | .rules t (.zone (.moved before after fromZ toZ verb actor entersWith libPos)) cause batch =>
        let beforeBase := remapProposalEventObjNoId ro before
        let (b', remapped, hasLiveOrig) :=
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
              (gCur.player p).leftTheGame || (gCur.player after.owner).leftTheGame
            | .battlefield | .stack =>
              (gCur.player after.owner).leftTheGame ||
                after.controller.any (fun c => (gCur.player c).leftTheGame)
            | .exile | .command | .ante =>
              (gCur.player after.owner).leftTheGame
          if destDeparted then
            st
          else
            let rawSourceOnBattlefield := fromZ == .battlefield
            let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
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
                  let (freshAfterId, lm1) := mintObjId gCur liveMap rawAfterId
                  ({ afterBase with id := some freshAfterId }, lm1)
                | none => (afterBase, liveMap)
            let fromZ' := if hasLiveOrig && before.id.isSome then b'.zone else fromZ
            let gCur := queueUnreturnedLinked liveMap' b' fromZ' toZ rawSourceOnBattlefield gCur
            let gCur :=
              match b'.id with
              | some oid =>
                if remapped && hasLiveOrig && fromZ' != toZ then
                  cleanupRemappedLeavingId oid cause' gCur
                else gCur
              | none => gCur
            let gNext :=
              gCur.record (.rules t (.zone (.moved b' after' fromZ' toZ verb actor entersWith libPos)) cause' batch)
            (gNext, liveMap', effRev1, matIds)
      | .rules t (.zone (.created obj ctrl)) cause batch =>
        if (gCur.player obj.owner).leftTheGame || (gCur.player ctrl).leftTheGame ||
            obj.controller.any (fun c => (gCur.player c).leftTheGame) then
          st
        else
          let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
          let objBase := remapProposalEventObjNoId ro obj
          let (obj', liveMap') :=
            match obj.id with
            | some rawId =>
              let (freshId, lm1) := mintObjId gCur liveMap rawId
              ({ objBase with id := some freshId }, lm1)
            | none => (objBase, liveMap)
          (gCur.record (.rules t (.zone (.created obj' ctrl)) cause' batch), liveMap', effRev1, matIds)
      | .rules t (.zone (.ceasedToExist obj)) cause batch =>
        let objBase := remapProposalEventObjNoId ro obj
        match objBase.id with
        | none =>
          let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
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
              let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
              (gCur.record (.rules t (.zone (.ceasedToExist { objBase with id := some origId })) cause' batch),
                liveMap, effRev1, matIds)
            else st
          | some origObj =>
            let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
            let liveId := origObj.id
            let obj' :=
              if liveId == oid && origObj.zone == objBase.zone then objBase
              else { objBase with id := some liveId, zone := origObj.zone }
            let gCur := queueUnreturnedLinked liveMap obj' origObj.zone (.outside origObj.owner) rawSourceOnBattlefield gCur
            let gCur :=
              if liveId == oid then gCur
              else cleanupRemappedLeavingId liveId cause' gCur
            (gCur.record (.rules t (.zone (.ceasedToExist obj')) cause' batch), liveMap, effRev1, matIds)
      | .rules t (.player (.shuffled p newOrder)) cause batch =>
        let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
        let mappedOrder := newOrder.map ro
        let curLib := (gCur.player p).library
        let kept := mappedOrder.filter curLib.contains
        let missing := curLib.filter (!kept.contains ·)
        (gCur.record (.rules t (.player (.shuffled p (kept ++ missing))) cause' batch), liveMap, effRev1, matIds)
      | .rules t (.player (.revealed p cardIds)) cause batch =>
        let mappedIds := cardIds.map ro
        let validIds :=
          if fromAction then mappedIds.filter (fun cid => (gCur.findObject? cid).isSome)
          else mappedIds.filter (inLibraryObjs gCur.objects ·)
        if validIds.isEmpty then st
        else
          let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
          (gCur.record (.rules t (.player (.revealed p validIds)) cause' batch), liveMap, effRev1, matIds)
      | .rules t (.player (.lookedAt p cardIds)) cause batch =>
        let mappedIds := cardIds.map ro
        let validIds :=
          if fromAction then mappedIds.filter (fun cid => (gCur.findObject? cid).isSome)
          else mappedIds.filter (inLibraryObjs gCur.objects ·)
        if validIds.isEmpty then st
        else
          let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
          (gCur.record (.rules t (.player (.lookedAt p validIds)) cause' batch), liveMap, effRev1, matIds)
      | .rules t (.player (.becameMonarch heir prev)) cause batch =>
        if (gCur.player heir).leftTheGame && gCur.livingPlayers.isEmpty then st
        else
          let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
          let gNext :=
            if (gCur.player heir).leftTheGame then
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
      | .rules t (.player pe) cause batch =>
        let skipManaAdded :=
          match pe with
          | .manaAdded p _ => (gCur.player p).leftTheGame
          | _ => false
        if skipManaAdded then st
        else
          let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
          let pe' : PlayerEvent :=
            match pe with
            | .manaAdded p units =>
              .manaAdded p (units.map (fun u => { u with source := u.source.map ro }))
            | .manaSpent p units fo =>
              .manaSpent p (units.map (fun u => { u with source := u.source.map ro })) (fo.map ro)
            | .manaEmptied p units kept =>
              .manaEmptied p (units.map (fun u => { u with source := u.source.map ro })) kept
            | .scried p top bottom l a => .scried p (top.map ro) (bottom.map ro) l a
            | .surveilled p top gy l a => .surveilled p (top.map ro) (gy.map ro) l a
            | .searched p lo found => .searched p lo (found.map ro)
            | .proliferated p perms pls => .proliferated p (perms.map ro) pls
            | .ringTempted p bearer stage => .ringTempted p (bearer.map ro) stage
            | .optionalOnceActed p src => .optionalOnceActed p (ro src)
            | other => other
          (gCur.record (.rules t (.player pe') cause' batch), liveMap, effRev1, matIds)
      | .rules t (.permanent (.unattached att fromHost)) cause batch =>
        let att' := remapProposalEventObj ro att
        let fromHost' := ro fromHost
        if att'.id.isNone || (att'.id.bind gCur.findObject?).any (·.attachedTo == some fromHost') then
          let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
          (gCur.record (.rules t (.permanent (.unattached att' fromHost')) cause' batch), liveMap, effRev1, matIds)
        else st
      | .rules t (.permanent pe) cause batch =>
        let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
        let pe' : PermanentEvent :=
          match pe with
          | .tapped eo d => .tapped (remapProposalEventObj ro eo) d
          | .untapped eo => .untapped (remapProposalEventObj ro eo)
          | .phasedOut eo i => .phasedOut (remapProposalEventObj ro eo) i
          | .phasedIn eo i => .phasedIn (remapProposalEventObj ro eo) i
          | .transformed eo b => .transformed (remapProposalEventObj ro eo) b
          | .turnedFaceUp eo => .turnedFaceUp (remapProposalEventObj ro eo)
          | .turnedFaceDown eo => .turnedFaceDown (remapProposalEventObj ro eo)
          | .counters (.object eo) k d a => .counters (.object (remapProposalEventObj ro eo)) k d a
          | .counters (.player p) k d a => .counters (.player p) k d a
          | .attached att host prev => .attached (remapProposalEventObj ro att) (ro host) (prev.map ro)
          | .unattached att fh => .unattached (remapProposalEventObj ro att) (ro fh)
          | .designation eo d v => .designation (remapProposalEventObj ro eo) d v
          | .exerted eo a => .exerted (remapProposalEventObj ro eo) a
          | .exertCleared eo p => .exertCleared (remapProposalEventObj ro eo) p
        (gCur.record (.rules t (.permanent pe') cause' batch), liveMap, effRev1, matIds)
      | .rules t (.damage de) cause batch =>
        let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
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
          | .prevented src recp amt =>
            .prevented (remapProposalEventObj ro src) (remapRecp recp) amt
        (gCur.record (.rules t (.damage de') cause' batch), liveMap, effRev1, matIds)
      | .rules t (.cast ce) cause batch =>
        match ce with
        | .abilityActivated ability source player kind =>
          if (gCur.player player).leftTheGame then st
          else
            let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
            let source' := remapProposalEventObj ro source
            let (ability', liveMap') :=
              match kind with
              | .nonMana .. =>
                if !matIds.contains ability then
                  mintObjId gCur liveMap ability
                else
                  (ro ability, liveMap)
              | .mana .. => (ro ability, liveMap)
            (gCur.record (.rules t (.cast (.abilityActivated ability' source' player kind)) cause' batch),
              liveMap', effRev1, matIds)
        | .proposed obj p fz way =>
          let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
          (gCur.record (.rules t (.cast (.proposed (ro obj) p fz way)) cause' batch), liveMap, effRev1, matIds)
        | .announced obj modes x costs =>
          let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
          let costs' := costs.map fun
            | .teamwork ids => .teamwork (ids.map ro)
            | .behold id => .behold (ro id)
            | .sacrifice id => .sacrifice (ro id)
            | .discard id => .discard (ro id)
            | .sneak ret atk => .sneak (ro ret) (atk.map (remapProposalAttackTarget ro))
            | .beamMeUp id => .beamMeUp (ro id)
            | c => c
          (gCur.record (.rules t (.cast (.announced (ro obj) modes x costs')) cause' batch), liveMap, effRev1, matIds)
        | .targeted obj tgts div sk =>
          let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
          (gCur.record (.rules t (.cast (.targeted (ro obj) (tgts.map (remapProposalTarget ro)) div sk)) cause' batch),
            liveMap, effRev1, matIds)
        | .spellCast eo p fz =>
          let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
          (gCur.record (.rules t (.cast (.spellCast (remapProposalEventObj ro eo) p fz)) cause' batch),
            liveMap, effRev1, matIds)
      | .rules t (.triggerQueue tqe) cause batch =>
        match tqe with
        | .putOnStack stackObj source ctrl spec =>
          if (gCur.player ctrl).leftTheGame then st
          else
            let source' := remapProposalEventObj ro source
            let (gCur1, spec', effRev1) := ensureStackTriggerSpec ro gCur effRev spec
            let (cause', effRev2) := ensureRulesCause ro gCur1 effRev1 cause
            let (freshStackObj, liveMap') := mintObjId gCur1 liveMap stackObj
            (gCur1.record (.rules t (.triggerQueue (.putOnStack freshStackObj source' ctrl spec')) cause' batch),
              liveMap', effRev2, matIds)
        | .triggered src ctrl ab orig =>
          let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
          (gCur.record (.rules t (.triggerQueue (.triggered (remapProposalEventObj ro src) ctrl ab orig)) cause' batch),
            liveMap, effRev1, matIds)
        | .modeChosen src mode lt =>
          let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
          (gCur.record (.rules t (.triggerQueue (.modeChosen (ro src) mode lt)) cause' batch),
            liveMap, effRev1, matIds)
      | .rules t (.stackObject soe) cause batch =>
        match soe with
        | .copied original copy ctrl =>
          if (gCur.player ctrl).leftTheGame then st
          else
            let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
            let original' := ro original
            let copyBase := remapProposalEventObjNoId ro copy
            let (copy', liveMap') :=
              match copy.id with
              | some rawCopyId =>
                let (freshCopyId, lm1) := mintObjId gCur liveMap rawCopyId
                ({ copyBase with id := some freshCopyId }, lm1)
              | none => (copyBase, liveMap)
            (gCur.record (.rules t (.stackObject (.copied original' copy' ctrl)) cause' batch),
              liveMap', effRev1, matIds)
        | .resolved eo nth sid ab =>
          let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
          (gCur.record (.rules t (.stackObject (.resolved (remapProposalEventObj ro eo) nth (sid.map ro) ab)) cause' batch),
            liveMap, effRev1, matIds)
        | .removedOnResolution eo =>
          let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
          (gCur.record (.rules t (.stackObject (.removedOnResolution (remapProposalEventObj ro eo))) cause' batch),
            liveMap, effRev1, matIds)
      | .rules t (.combat cbe) cause batch =>
        let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
        let cbe' : CombatEvent :=
          match cbe with
          | .attackersDeclared p decls =>
            .attackersDeclared p (decls.map (fun (eo, atgt) =>
              (remapProposalEventObj ro eo, remapProposalAttackTarget ro atgt)))
          | .becameAttacking eo atgt =>
            .becameAttacking (remapProposalEventObj ro eo) (remapProposalAttackTarget ro atgt)
          | .blockersDeclared p decls =>
            .blockersDeclared p (decls.map (fun (eo, aid) => (remapProposalEventObj ro eo, ro aid)))
          | .becameBlocked eo blks =>
            .becameBlocked (remapProposalEventObj ro eo) (blks.map ro)
          | .remainedUnblocked eo => .remainedUnblocked (remapProposalEventObj ro eo)
          | .damageAssigned fs fa asgns =>
            .damageAssigned fs fa (asgns.map (fun a =>
              { a with
                source := ro a.source
                toCreatures := a.toCreatures.map (fun (cid, d) => (ro cid, d)) }))
          | .removedFromCombat eo => .removedFromCombat (remapProposalEventObj ro eo)
        (gCur.record (.rules t (.combat cbe') cause' batch), liveMap, effRev1, matIds)
      | .rules t (.continuousEffect cee) cause batch =>
        let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
        let re1 := resolveProposalEffId effRev1
        match cee with
        | .created eid spec =>
          let spec' := remapProposalEffSpec ro spec
          let (freshEid, effRev2) := ensurePostCkptEffId gCur effRev1 eid
          (gCur.record (.rules t (.continuousEffect (.created freshEid spec')) cause' batch),
            liveMap, effRev2, matIds)
        | .expired eid spec? =>
          let spec?' := spec?.map (remapProposalEffSpec ro)
          (gCur.record (.rules t (.continuousEffect (.expired (re1 eid) spec?')) cause' batch),
            liveMap, effRev1, matIds)
      | .rules t (.delayedTrigger dte) cause batch =>
        match dte with
        | .created dt =>
          if (gCur.player dt.controller).leftTheGame then st
          else
            let (gCur1, dt', effRev1) := ensureDelayedTrigger ro gCur effRev dt
            let (cause', effRev2) := ensureRulesCause ro gCur1 effRev1 cause
            (gCur1.record (.rules t (.delayedTrigger (.created dt')) cause' batch),
              liveMap, effRev2, matIds)
        | .consumed dt =>
          let (gCur1, dt', effRev1) := ensureDelayedTrigger ro gCur effRev dt
          let (cause', effRev2) := ensureRulesCause ro gCur1 effRev1 cause
          (gCur1.record (.rules t (.delayedTrigger (.consumed dt')) cause' batch),
            liveMap, effRev2, matIds)
        | .expired dt =>
          let (gCur1, dt', effRev1) := ensureDelayedTrigger ro gCur effRev dt
          let (cause', effRev2) := ensureRulesCause ro gCur1 effRev1 cause
          (gCur1.record (.rules t (.delayedTrigger (.expired dt')) cause' batch),
            liveMap, effRev2, matIds)
      | .rules t r cause batch =>
        let (cause', effRev1) := ensureRulesCause ro gCur effRev cause
        (gCur.record (.rules t r cause' batch), liveMap, effRev1, matIds)
      | _ =>
        (gCur.record ev.toGameEvent, liveMap, effRev, matIds)
  res

/-- Shared core for CR 734.1 / 734.2 kept-stream replay (`restoreProposalCheckpointWith`
and `WorkStep.continueCheckpointReplay`). Replays `st.fullKeptStream`
from `st.cursor`, draining local non-paused tasks immediately after each
`runBatch` and stopping only when `Pending.chooseReplacement` or
`Pending.chooseLegend` opens, chaining any remaining slice via
`WorkStep.continueCheckpointReplay` (CR 603.2c / 610.3 / 616.1 / 734.1–734.2 /
800.4a). -/
def replayKeptStreamCore (g : Game) (st : CheckpointReplayState)
    (runBatch : Game → (Game → Game) → Game := fun g0 f => g0.withBatchCore none f) : Game := Id.run do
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
      if let (_, .engine _ (.materializeObject obj _ _) _) := fullKeptStream[i]! then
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
    let (fromAct0, ev0) := fullKeptStream[idx]!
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
      let (l1, e1, m1) :=
        (gAcc.withBatchCoreReturn none
          (fun g0 =>
            let (g1, l', e', m') := stepEvent fullIdx0 fromAct0 (g0, l0, e0, m0) ev0
            (g1, (l', e', m')))
          (suppressInteractive := true)).2
      let (gAcc1, stop, _) := gAcc.withProtectedTaskPrefix fun g0 =>
        (runBatch g0 (fun g1 => (stepEvent fullIdx0 fromAct0 (g1, l0, e0, m0) ev0).1), ())
      gAcc := gAcc1
      mutLiveMap := l1
      mutEffMap := e1
      materializedIds := m1
      if !(suppressInteractive || gAcc.over || gAcc.suppressInteractiveReplay) then
        gAcc := gAcc.runUntilIdleOrPromptFwd stop
      idx := idx + 1
    | .rules _ _ _ (some bid) =>
      let mut grp : Array (Nat × Bool × CheckpointReplayEvent) := #[(fullIdx0, fromAct0, ev0)]
      idx := idx + 1
      while idx < fullKeptStream.size do
        let fullIdxCur := idx
        let (fa, nextEv) := fullKeptStream[idx]!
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
              match fullKeptStream[j]!.2 with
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
      let (l1, e1, m1) :=
        (gAcc.withBatchCoreReturn none
          (fun g0 =>
            let (g1, l', e', m') :=
              grpSnap.foldl (fun st (fi, fa, e) => stepEvent fi fa st e) (g0, l0, e0, m0)
            (g1, (l', e', m')))
          (suppressInteractive := true)).2
      let (gAcc1, stop, _) := gAcc.withProtectedTaskPrefix fun g0 =>
        (runBatch g0 (fun g1 =>
          (grpSnap.foldl (fun st (fi, fa, e) => stepEvent fi fa st e) (g1, l0, e0, m0)).1), ())
      gAcc := gAcc1
      mutLiveMap := l1
      mutEffMap := e1
      materializedIds := m1
      if !(suppressInteractive || gAcc.over || gAcc.suppressInteractiveReplay) then
        gAcc := gAcc.runUntilIdleOrPromptFwd stop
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
def reverseToProposalCheckpointCore? (g : Game)
    (runBatch : Game → (Game → Game) → Game := fun g0 f => g0.withBatchCore none f)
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
      let ev := slice[idx]!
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
        if h : p.idx < pools.size then
          let curPool := pools[p.idx]
          pools := pools.set! p.idx (curPool ++ added.map (·, act?))
      | .rules _ (.player (.manaSpent p spent _)) _ _ =>
        if h : p.idx < pools.size then
          let mut curPool := pools[p.idx]
          for mu in spent do
            match curPool.findIdx? (fun (u', _) => u' == mu) with
            | some k =>
              let (_, prodAct?) := curPool[k]!
              curPool := curPool.eraseIdx! k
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
          pools := pools.set! p.idx curPool
      | .rules _ (.player (.manaEmptied p _ keptColorless)) _ _ =>
        if h : p.idx < pools.size then
          let curPool := pools[p.idx]
          let nextPool :=
            if keptColorless then
              curPool.map (fun (u', tag) => ({ u' with mana := .colorless }, tag))
            else #[]
          pools := pools.set! p.idx nextPool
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
      match g0.events[i]! with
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
      gAcc := gAcc.replayKeptStreamCore
        { cursor := 0
          fullKeptStream := finalKeptStream
          revMap := finalRevMap
          minPostCkptEffId := ckpt.state.nextEffectId
          suppressInteractive := quietReplay
          keptOrigNextEffs := finalKeptOrigNextEffs }
        (runBatch := if quietReplay then
          (fun g0 f =>
            (g0.withBatchCore none f (suppressInteractive := true)).flushQueuedLinkedExileFwd
              (suppressInteractive := true))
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
        gAcc := gAcc.flushQueuedLinkedExileFwd (suppressInteractive := true)
      else
        let (gAcc1, stop, _) := gAcc.withProtectedTaskPrefix fun g0 => (flushLinked g0, ())
        gAcc := gAcc1.runUntilIdleOrPromptFwd stop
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
      gAcc := gAcc1.runUntilIdleOrPromptFwd stop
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
def reverseToProposalCheckpoint? (g : Game) : Except String Game :=
  let wasOver := g.over || g.suppressInteractiveReplay
  (g.reverseToProposalCheckpointCore?
    (runBatch := fun g0 f => g0.withBatch none f)
    (flushLinked := fun g0 => g0.flushQueuedLinkedExile (suppressInteractive := wasOver))).map
    (fun g0 => g0.flushQueuedLinkedExile (suppressInteractive := wasOver))

end Game
end Mtg.Engine
