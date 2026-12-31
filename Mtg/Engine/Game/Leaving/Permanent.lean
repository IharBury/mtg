import Mtg.Engine.Game.Expiry

/-!
# Permanent LTB, Counter Removal & Leave-Classification Helpers (`Game.Leaving.Permanent`)

`recordRemoveCountersMulti`, `objectLeavesTheGame`, legend/proposal-abort
helpers, `PendingLeavePolicy` / `classifyPendingLeave`, and exiled-copy
reopening helpers.
-/

namespace Mtg.Engine

/-- Rewrite the one-shot controller on an `EventCause` (recursing through `.replaced` wrappers)
for passive CR 701.69a `"is healed"` attribution to the damaged permanent's controller. -/
def EventCause.withOneShotController : EventCause → PlayerId → EventCause
  | .oneShotEffect eid src _, ctrl => .oneShotEffect eid src (some ctrl)
  | .replaced rid inner, ctrl => .replaced rid (withOneShotController inner ctrl)
  | other, _ => other

namespace Game

/-- CR 701.69a: Resolve the `EventCause` for healing damage marked on permanent `o`.
When `passive = true` (`"is healed"`), CR 701.69a specifies that `o`'s controller removes
the marked damage; otherwise the resolving effect's `cause` is preserved. -/
def healDamageCause (g : Game) (o : GameObject) (cause : EventCause) (passive : Bool) :
    EventCause :=
  if !passive then cause
  else
    match g.controllerOf o with
    | some ctrl => EventCause.withOneShotController cause ctrl
    | none => cause

/-- Record removing counters across one or more `(kind, n)` pairs on `id` via
`PermanentEvent.counters` first, then expire all `.whileSourceHasCounter`
effects whose counter count reached `0` simultaneously against a single outer
pre-removal snapshot `pre` (CR 122.1 / 611.2a / 704.5q / 800.4c). -/
def recordRemoveCountersMulti (g : Game) (id : ObjectId)
    (removals : Array (CounterKind × Nat))
    (byPlayer : Option PlayerId := none) (cause : Option EventCause := none)
    (noActor : Bool := false) : Game :=
  match g.findObject? id with
  | none => g
  | some o0 =>
    let removals := removals.filter (fun (k, _) => !g.cantRemoveCounterFrom o0 k)
    if !removals.any (fun (k, cnt) => min cnt (o0.status.counterCount k) > 0) then g
    else
      let run (g : Game) : Game := Id.run do
        let pre := g
        let mut g := g
        let mut removedKinds : Array CounterKind := #[]
        for (kind, n) in removals do
          if let some cur := g.findObject? id then
            let actual := min n (cur.status.counterCount kind)
            if actual > 0 then
              let actor :=
                if noActor then none
                else byPlayer.orElse (fun _ => g.counterPutter (g.controllerOf cur))
              let finalCause := g.resolveOptionalCause cause (fallbackCtrl := actor)
              g := g.record (GameEvent.counters g.turnNumber actor (g.snapshot cur) kind actual
                (removed := true) (cause := finalCause))
              if kind == .time then
                g := g.syncImpendingNotACreature id (cause := some finalCause)
              if !removedKinds.contains kind then
                removedKinds := removedKinds.push kind
        let zeroedKinds :=
          removedKinds.filter fun kind =>
            (g.findObject? id).all (fun cur => cur.status.counterCount kind == 0)
        if zeroedKinds.isEmpty then
          return g
        let expCause := some (EventCause.gameRule .continuousEffect)
        let hadWhileCounterCtrlOrCopy :=
          pre.activeEffects.any fun (_, e) =>
            match e with
            | .layered _ (.control _) (.whileSourceHasCounter src k)
            | .layered _ (.copy _) (.whileSourceHasCounter src k)
            | .gameRule (.commandEmblem _) (.whileSourceHasCounter src k) =>
              src == id && zeroedKinds.contains k
            | _ => false
        let matchesZeroed (_ : Game) (_ : EffectId) (e : ContinuousEffect) : Bool :=
          match e.duration with
          | .whileSourceHasCounter src k => src == id && zeroedKinds.contains k
          | _ => false
        return g.expireEffectSet matchesZeroed {
          cause := expCause
          preState? := some pre
          includePhasedOut := true
          openBatch := false
          reconcileControl := true
          reconcileIfEmpty := hadWhileCounterCtrlOrCopy
          flushLinkedExile := true
          controlLogStyle := .revertsTo
        }
      if removals.size > 1 && g.currentBatch.isNone then
        g.withBatch cause run
      else
        run g

/-- Record removing up to `n` counters of `kind` from `id` via
`PermanentEvent.counters` (CR 122.1). Clamps to the current counter count,
does nothing when `0` counters are removed, and expires `.whileSourceHasCounter`
effects immediately when `kind` reaches `0` simultaneously against the pre-removal
snapshot (CR 611.2a / 800.4c). -/
def recordRemoveCounters (g : Game) (id : ObjectId) (kind : CounterKind) (n : Nat := 1)
    (byPlayer : Option PlayerId := none) (cause : Option EventCause := none)
    (noActor : Bool := false) : Game :=
  g.recordRemoveCountersMulti id #[(kind, n)] (byPlayer := byPlayer)
    (cause := cause) (noActor := noActor)

/-- Put `n` +1/+1 counters on `o` (CR 122.1). When `entersWith` is true, the
counters have already been placed in `o`'s arrival `ZoneEvent.moved` via
`extraEntersWith` or `ZoneEvent.created` (CR 614.1c); `.youPutPlusOne`
triggers are evaluated from the recorded event batch in `matchTriggers`. -/
def addPlusOnePlusOneTo (g : Game) (o : GameObject) (n : Nat := 1)
    (entersWith := false) (byPlayer : Option PlayerId := none)
    (cause : Option EventCause := none) : Game :=
  g.putCountersCore o.id .plusOnePlusOne n (byPlayer := byPlayer) (cause := cause)
    (log? := some (if entersWith then .entersWith else .gets)) (entersWith := entersWith)

def withSourceOnBattlefield (g : Game) (sourceId : Option ObjectId)
    (f : Game → GameObject → Game)
    (missing := "The ability's source is no longer in play")
    (leftMsg : Option String := none) : Game :=
  match sourceId.bind g.findObject? with
  | some o =>
    if o.isOnBattlefield then f g o
    else g.logMsg (leftMsg.getD s!"{g.name o} is no longer on the battlefield")
  | none =>
    g.logMsg missing

/-- True when `o` is an unrevealed card outside the game that the current
decision-maker for `p` cannot choose under CR 724.5b (MSH 349). Already-revealed
prompts (`extrapolatePick`, `finishSearchOppHand`, `finishSearchOppDest`) are
exempt because the cards are already revealed rather than chosen from outside
the game. -/
def isControlledOutsideForbidden (g : Game) (p : PlayerId) (spec : ObjectChoiceSpec)
    (o : GameObject) : Bool :=
  match o.zone with
  | .outside owner =>
    match spec.action with
    | .extrapolatePick _ | .finishSearchOppHand .. | .finishSearchOppDest .. => false
    | _ => !g.canChooseOutsideGame ((g.controllingPlayerOf? p).getD p) owner
  | _ => false

/-- Live subset of `spec.candidates` respecting `spec.liveZone?`,
`spec.requireUntapped`, and CR 724.5b outside-the-game control restrictions
(shared by `ResolutionChoices`, `Leaving`, and `Demo.Render`). -/
def liveObjectCandidates (g : Game) (p : PlayerId) (spec : ObjectChoiceSpec) :
    Array ObjectId :=
  match spec.liveZone? with
  | none =>
    spec.candidates.filter fun id =>
      (g.findObject? id).any fun o => !g.isControlledOutsideForbidden p spec o
  | some .battlefield =>
    spec.candidates.filter fun id =>
      (g.findObject? id).any fun o => o.isOnBattlefield && (!spec.requireUntapped || !o.status.tapped)
  | some .hand =>
    spec.candidates.filter fun id =>
      (g.findObject? id).any (fun o => o.zone == .hand p && isDiscardableCard o)
  | some .outside =>
    spec.candidates.filter fun id =>
      (g.findObject? id).any fun o => o.zone == .outside p && !g.isControlledOutsideForbidden p spec o
  | some zk =>
    spec.candidates.filter fun id => (g.findObject? id).any (·.zone.kind == zk)

/-- Legal attack targets (living opponent players, planeswalkers, and battles)
for reselecting what attacking creature `o` is attacking (CR 506.4 / 508.1b). -/
def legalReselectAttackTargets (g : Game) (o : GameObject) : Array AttackTarget :=
  let attCtrl := (g.controllerOf o).getD o.owner
  let opps := g.livingOpponents attCtrl
  let players := opps.map (fun pl => AttackTarget.player pl.id)
  let perms := g.battlefield.filterMap fun perm =>
    if g.isPlaneswalker perm then
      if opps.any (fun pl => g.controlledBy perm pl.id) then some (.planeswalker perm.id) else none
    else if g.hasType perm .battle then
      let defP := perm.status.protector.orElse (fun _ => g.controllerOf perm)
      if opps.any (fun pl => defP == some pl.id) then some (.battle perm.id) else none
    else none
  players ++ perms

/-- Creatures `p` may sacrifice to a “sacrifices a creature of their choice” effect. -/
def sacrificeCreatureChoices (g : Game) (p : PlayerId) : Array GameObject :=
  (g.creaturesControlledBy p).filter (fun o => !g.cantSacrificeObject p o)

/-- Creatures `p` controls that are tied for least power. -/
def leastPowerCreatures (g : Game) (p : PlayerId) : Array GameObject :=
  let cs := g.sacrificeCreatureChoices p
  match cs[0]? with
  | none => #[]
  | some first =>
    let minP := cs.foldl (fun acc o => min acc (g.power o)) (g.power first)
    cs.filter (fun o => g.power o == minP)

/-- Sacrifice a least-power creature `p` controls. If several are tied and
`chosen` is none, the player still chooses (logged; no sacrifice yet). -/
def sacrificeLeastPowerCreature (g : Game) (p : PlayerId)
    (chosen : Option ObjectId := none) : Game :=
  if !g.stillInGame p then g
  else
    let tied := g.leastPowerCreatures p
    if tied.isEmpty then
      g.logMsg s!"{g.playerName p} controls no creatures to sacrifice"
    else
      let pick :=
        match chosen with
        | some chosenId => tied.find? (fun (o : GameObject) => o.id == chosenId)
        | none => if h1 : tied.size = 1 then some (tied[0]'(by omega)) else none
      match pick with
      | some o =>
        g.sacrificeToGraveyard o
          s!"{g.playerName p} sacrifices {g.name o} (least power)"
      | none =>
        let ids : Array ObjectId := tied.map (fun (o : GameObject) => o.id)
        g.beginResolutionChoice p
          (.chooseObjects {
            candidates := ids
            prompt := "choose a least-power creature to sacrifice"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .sacrificeOne " (least power)"
            acceptSacrificeAlias := true
            liveZone? := some .battlefield
            autoResolveOnSingle := true
          })
          s!"{g.playerName p} chooses one of the creatures tied for least power to sacrifice"

/-- Remove `o` from the game directly via `ceaseToExist` (without routing
through `move` to `.exile`), unattaching attachments, cleaning up prepared exile
copies, evaluating CR 603.10a leaves-the-battlefield look-back triggers for
remaining players, and returning CR 610.3 linked-exile cards (CR 800.4a).
Ante stays (CR 800.4n). -/
def objectLeavesTheGame (g : Game) (o : GameObject) (_leavingPlayer : PlayerId)
    (reconcileControl : Bool := true) (returnLinkedExile : Bool := true)
    (preState? : Option Game := none)
    (skipUnattachIds : Array ObjectId := #[]) : Game :=
  let cause := some (EventCause.gameRule .playerLeftGame)
  if o.zone == .ante then g
  else
    let reconcileOnLeave (pre post : Game) : Game :=
      if (post.findPlayer? _leavingPlayer).any (·.leftTheGame) then
        let post :=
          post.objects.foldl (fun acc cur =>
            if !cur.isBattlefieldObject then acc
            else
              match pre.findObject? cur.id with
              | some preObj =>
                if !preObj.isBattlefieldObject then acc
                else
                  match pre.controllerOf preObj with
                  | some prev =>
                    if acc.controllerOf cur != some prev &&
                        (acc.findPlayer? prev).any (·.ringBearerId == some cur.id) then
                      acc.record (GameEvent.designation acc.turnNumber
                        { acc.snapshot cur with controller := some prev, ringBearer := true }
                        .ringBearer false (cause := .gameRule .playerLeftGame))
                    else acc
                  | none => acc
              | none => acc) post
        removeFromCombatOnControlChange pre post (cause := cause)
      else
        reconcileControlAfterTransition pre post (cause := cause)
    let pre := preState?.getD g
    if o.zone == .battlefield then
      let g := g.withBatch cause fun g =>
        let g :=
          match o.status.pairedWith with
          | some pid =>
            g.record (GameEvent.unpaired g.turnNumber o.id pid (cause := .gameRule .playerLeftGame))
          | none => g
        let g := g.unattachFrom o.id (skipIds := skipUnattachIds) (preState? := preState?)
        let g := g.removePreparedCopy o.id
        let g := g.ceaseToExist o.id (cause := cause) (reconcileControl := false)
          (suppressReturnLog := !reconcileControl) (preState? := preState?)
          (skipLogIds := skipUnattachIds)
        if reconcileControl then reconcileOnLeave pre g else g
      let g :=
        if returnLinkedExile && !o.linkedExile.isEmpty then
          g.returnLinkedExileMoves o.linkedExile
        else g
      let toPhaseIn := g.objects.filter fun po =>
        po.zone == .battlefield && po.status.phasedOut &&
          po.status.phasedOutUntilSourceLeaves == some o.id
      if toPhaseIn.isEmpty then g
      else
        toPhaseIn.foldl (fun acc po =>
          match acc.findObject? po.id with
          | some livePo =>
            if livePo.zone == .battlefield && livePo.status.phasedOut then
              if acc.cantPhaseInByRule livePo then
                -- Disciple of Caelus Nin ruling: if an "until [event]" phase-in is prevented by
                -- "permanents can't phase in", the permanent stays phased out indefinitely.
                acc.changes #[
                  .object livePo.id (.phasedOutUntilSourceLeaves none),
                  .object livePo.id (.phasedOutPermanently true)]
              else
                acc.record (GameEvent.phasedIn acc.turnNumber (acc.snapshot livePo)
                  (cause := EventCause.gameRule .continuousEffect))
            else acc
          | none => acc) g
    else
      let g := g.ceaseToExist o.id (cause := cause) (reconcileControl := false)
        (suppressReturnLog := !reconcileControl) (preState? := preState?)
        (skipLogIds := skipUnattachIds)
      if reconcileControl then reconcileOnLeave pre g else g

/-- Find the `startIdx` of a queued `.work (.closeBatch target startIdx)` on `g.tasks`. -/
def findPausedCloseBatchStartIdx? (g : Game) (target : BatchId) : Option Nat :=
  g.tasks.findSomeRev? fun
    | .work (.closeBatch b s) => if b == target then some s else none
    | _ => none

/-- Find the topmost `(batchId, startIdx)` of any `.work (.closeBatch ..)` on `g.tasks`. -/
def findTopPausedCloseBatch? (g : Game) : Option (BatchId × Nat) :=
  g.tasks.findSomeRev? fun
    | .work (.closeBatch b s) => some (b, s)
    | _ => none

/-- Index on `g.tasks` immediately below `.work (.closeBatch target _)` (including
an immediately following post-close tail such as `.finishLinkedExileMove` or an
empty `phaseOutPermanentsLoop`/`phaseInControlledLoop`/`untapStepPhasingLoop`), so
inserting a frame at this index runs it right after batch `target` closes
(CR 616.1 / 734.1 / 800.4a). -/
def indexBelowCloseBatch? (g : Game) (target : BatchId) : Option Nat := Id.run do
  let mut i := g.tasks.size
  while i > 0 do
    i := i - 1
    if let some (.work (.closeBatch b _)) := g.tasks[i]? then
      if b == target then
        let isPostCloseTail : TaskFrame → Bool
          | .work (.finishLinkedExileMove ..) => true
          | .work (.phaseOutPermanentsLoop #[] _ _ _ true _) => true
          | .work (.phaseInControlledLoop #[] _ _ true _ _) => true
          | .work (.untapStepPhasingLoop #[] #[] _ _ _ true _) => true
          | _ => false
        if i > 0 && (g.tasks[i - 1]?).any isPostCloseTail then
          return some (i - 1)
        else
          return some i
  return none

/-- Whether `g.tasks` contains `.work (.closeBatch target _)`. -/
def hasCloseBatchFor (g : Game) (target : BatchId) : Bool :=
  (g.findPausedCloseBatchStartIdx? target).isSome

def findEarliestBatchIdx (g : Game) (target : BatchId) : Nat := Id.run do
  for i in [0:g.events.size] do
    let some ev := g.events[i]? | continue
    match ev with
    | .engine _ (.pauseBatch bid ..) _ =>
      if bid == target then return i
    | e =>
      if e.batch == some target then return i
  return g.events.size

def filterLivingAttackTargets (g : Game) (controller : PlayerId)
    (opts : Array AttackTarget) : Array AttackTarget :=
  opts.filter fun
    | .player pid => g.isLivingOpponentOf controller pid
    | .planeswalker oid =>
      (g.findObject? oid).any (fun o =>
        o.isOnBattlefield && g.isPlaneswalker o &&
          (g.livingOpponents controller).any (fun pl => g.controlledBy o pl.id))
    | .battle oid =>
      (g.findObject? oid).any (fun o =>
        let defP := o.status.protector.orElse (fun _ => g.controllerOf o)
        o.isOnBattlefield && g.isBattle o &&
          (g.livingOpponents controller).any (fun pl => defP == some pl.id))

def sanitizeEnteringAttackItem (g : Game) : EnteringAttackItem → Option EnteringAttackItem
  | .token c printed tapped opts =>
    if !g.stillInGame c then none
    else some (.token c printed tapped (filterLivingAttackTargets g c opts))
  | .card cid c effCtrl tapped retArt extra mods logKind opts nightBack overridePrinted meldCards? =>
    if !g.stillInGame c || (g.findObject? cid).isNone then none
    else some (.card cid c effCtrl tapped retArt extra mods logKind (filterLivingAttackTargets g c opts) nightBack overridePrinted meldCards?)

/-- Run `f` inside a fresh synchronous task scope above existing `g.tasks`
frames so any work chained by `f` runs before outer tasks (CR 616.1 / 800.4a). -/
def withFreshScope (g : Game) (f : Game → Game) : Game :=
  (g.withFreshTaskScope fun g => (f g, ())).1

/-- True when departing player `p` is the proposer of `g.proposedSpell`, owns
the card being proposed as a spell / turned face up, or causes `prop.caster` to
lose `prop`'s source (including indirect Layer 2 control loss when `p`'s objects
or control effects leave) (CR 601.2 / 613.1b / 613.7–613.8 / 800.4a). -/
def isProposalAbortedByLeave (g : Game) (p : PlayerId) : Bool :=
  let gPreLoss : Game :=
    if hp : p.idx < g.players.size then
      let pl := g.players[p.idx]'hp
      if pl.lost && !pl.leftTheGame then
        { g with players := g.players.set p.idx { pl with lost := false } hp }
      else g
    else g
  let gAfterLeave : Game := Id.run do
    let plsAfterP :=
      if hp : p.idx < g.players.size then
        g.players.set p.idx { g.players[p.idx]'hp with lost := true, leftTheGame := true } hp
      else g.players
    let objsAfterOwned := g.objects.filter (·.owner != p)
    let effsNoCtrlP := g.activeEffects.filter fun (_, e) =>
      match e with
      | .layered _ (.control c) _ => c != p
      | _ => true
    let mut cur : Game := {
      g with
      players := plsAfterP
      activeEffects := effsNoCtrlP
    }.withObjects objsAfterOwned
    for _ in [0:cur.objects.size] do
      let nextObjs := cur.objects.filter fun o =>
        let fallback := (o.defaultController.orElse (fun _ => o.controller)).getD o.owner
        !(cur.controlledBy o p ||
            ((o.isOnBattlefield || (o.isBattlefieldObject && fallback == p)) &&
              (cur.appliedControlEffectIds o).isEmpty &&
              (cur.findPlayer? fallback).any (·.leftTheGame)))
      if nextObjs.size == cur.objects.size then
        break
      cur := cur.withObjects nextObjs
    return cur
  g.proposedSpell.any fun prop =>
    prop.caster == p ||
      (g.findObject? prop.spellId).any (fun o =>
        o.owner == p && (prop.kind != .activatedAbility || gPreLoss.controlledBy o p)) ||
      (prop.kind != .activatedAbility && prop.original.owner == p) ||
      (!g.sneakPaid prop.spellId &&
        prop.sneakAttacker.any fun aid =>
          !(gAfterLeave.canCastForSneak prop.caster &&
            (gAfterLeave.findObject? aid).any (fun a =>
              a.isOnBattlefield && gAfterLeave.isCreature a &&
                gAfterLeave.controlledBy a prop.caster &&
                a.status.attacking && !a.status.blocked))) ||
      prop.sourceId.any (fun sid =>
        (g.findObject? sid).any (fun src =>
          src.owner == p ||
            (src.isOnBattlefield && gPreLoss.controlledBy src p) ||
            (src.isOnBattlefield && gPreLoss.controlledBy src prop.caster &&
              (match prop.kind with
               | .turnFaceUp =>
                 (gPreLoss.unmaskedCopiableValues src).morphCost?.isSome ||
                   (src.status.manifested && !src.printed.isToken && src.printed.types.contains .creature)
               | .unlockDoor rightDoor =>
                 !src.status.faceDown && (gPreLoss.copiableValues src).isRoomCard &&
                   !(if rightDoor then src.status.rightDoorUnlocked else src.status.leftDoorUnlocked)
               | _ => true) &&
              match gAfterLeave.findObject? src.id with
              | none => true
              | some srcAfter =>
                !srcAfter.isOnBattlefield ||
                  gAfterLeave.effectiveController? srcAfter != some prop.caster ||
                  (match prop.kind with
                   | .turnFaceUp =>
                     !((gAfterLeave.unmaskedCopiableValues srcAfter).morphCost?.isSome ||
                       (srcAfter.status.manifested && !srcAfter.printed.isToken &&
                         srcAfter.printed.types.contains .creature))
                   | .unlockDoor rightDoor =>
                     srcAfter.status.faceDown || !(gAfterLeave.copiableValues srcAfter).isRoomCard ||
                       (if rightDoor then srcAfter.status.rightDoorUnlocked else srcAfter.status.leftDoorUnlocked)
                   | _ => false))))

def isProposalPromptFor (caster : PlayerId) : Pending → Bool
  | .chooseMode q | .chooseTargets q | .activateManaAbilities q | .chooseX q
  | .chooseAdditionalCost q | .chooseAlternativeCast q _ | .chooseKicker q
  | .chooseRepeatableCost q _ | .chooseGift q | .chooseTeamwork q
  | .resolutionChoice q (.payProposalCost ..)
  | .resolutionChoice q (.chooseBool _ _ _ _ (.phyrexian _) _ _)
  | .resolutionChoice q (.chooseBool _ _ _ _ (.phyrexianHybrid _ _) _ _)
  | .resolutionChoice q (.chooseBool _ _ _ _ .phyrexianColorless _ _)
  | .resolutionChoice q (.chooseObjects { action := .chooseAdditionalSacrifice _, .. })
  | .resolutionChoice q (.chooseObjects { action := .chooseCasualtySacrifice _ _, .. })
  | .resolutionChoice q (.chooseObjects { action := .chooseEscalateTap _, .. })
  | .resolutionChoice q (.chooseObjects { action := .chooseEscalateDiscard _, .. })
  | .resolutionChoice q (.chooseObjects { action := .chooseEmergeSacrifice _ _, .. })
  | .resolutionChoice q (.chooseObjects { action := .chooseOfferingSacrifice .., .. })
  | .resolutionChoice q (.chooseObjects { action := .chooseSpellCostObject .., .. })
  | .resolutionChoice q (.chooseObjects { action := .choosePreUnattach _, .. })
  | .resolutionChoice q (.chooseOption (.flashbackCost _))
  | .resolutionChoice q (.chooseOption (.harmonizeCost _))
  | .resolutionChoice q (.chooseOption (.sneakCost _))
  | .resolutionChoice q (.chooseOption (.warpCost _))
  | .resolutionChoice q (.chooseOption (.staticAltCost _))
  | .resolutionChoice q (.chooseOption (.blitzCost _))
  | .resolutionChoice q (.chooseOption (.dashCost _))
  | .resolutionChoice q (.chooseOption (.moreThanMeetsTheEyeCost _))
  | .resolutionChoice q (.chooseOption (.spectacleCost _))
  | .resolutionChoice q (.chooseOption (.freerunningCost _))
  | .resolutionChoice q (.chooseOption (.surgeCost _))
  | .resolutionChoice q (.chooseOption (.prowlCost _))
  | .resolutionChoice q (.chooseOption (.emergeCost _))
  | .resolutionChoice q (.chooseOption (.mutateCost _))
  | .resolutionChoice q (.chooseOption (.equipFreeAlt ..))
  | .resolutionChoice q (.chooseOption (.spliceCards _ _))
  | .resolutionChoice q (.chooseOption (.graveyardCastPermission _))
  | .resolutionChoice q (.chooseOption (.optionalBehold _))
  | .resolutionChoice q (.chooseOption (.optionalCollectEvidence _))
  | .resolutionChoice q (.chooseOption (.entwine _))
  | .resolutionChoice q (.chooseOption (.offspring _ _ _))
  | .resolutionChoice q (.chooseOption (.targetChooser _))
  | .resolutionChoice q (.chooseOption (.assistPlayer _)) => q == caster
  | .resolutionChoice _ (.chooseOption .assistManaWindow)
  | .resolutionChoice _ (.chooseOption (.assistPay _)) => true
  | .resolutionChoice _ (.chooseOption (.payBlockTax declarer ..)) => declarer == caster
  | _ => false

/-- Clear any saved pending prompt belonging to an aborted proposal of `caster`
on a surviving `.restorePending`, `.sbaFixpoint`, or `.concedeTail` task frame. -/
def clearAbortedProposalPromptInFrame (caster : PlayerId) : TaskFrame → TaskFrame
  | .work (.restorePending rp log dep rw) =>
    if isProposalPromptFor caster rp then .work (.restorePending .none none dep rw)
    else .work (.restorePending rp log dep rw)
  | .sbaFixpoint st =>
    match st.savedPending with
    | some sp =>
      if isProposalPromptFor caster sp then .sbaFixpoint { st with savedPending := none }
      else .sbaFixpoint st
    | none => .sbaFixpoint st
  | .driver (.concedeTail st) =>
    match st.savedPending with
    | some sp =>
      if isProposalPromptFor caster sp then .driver (.concedeTail { st with savedPending := none })
      else .driver (.concedeTail st)
    | none => .driver (.concedeTail st)
  | f => f

def isProposalBoundaryFrame (caster : PlayerId) : TaskFrame → Bool
  | .work (.endProposalAction ..)
  | .work (.finishProposedSpellCosts ..)
  | .work (.completeActivation ..)
  | .work (.finishBecomeCast ..)
  | .work (.finishBecomeActivated ..)
  | .work (.finishPostLoyaltyActivated ..)
  | .work (.finishTurnFaceUp ..)
  | .work (.finishUnlockDoor ..)
  | .work (.payCostPickItems ..)
  | .work (.finishActivationExtraCosts ..)
  | .work (.finishActivateManaAbilityPicks ..)
  | .work (.finishActivateManaAbilityPostSac ..)
  | .work (.runModalManaEffect ..)
  | .work (.finishManaAbilityMountainTrigger ..) => true
  | .work (.finishPostStep (.resumeProposalCostAfterLeave q _))
  | .work (.finishPostStep (.resumeAdditionalSacrificeAfterLeave q))
  | .work (.finishPostStep (.resumeAssistPlayerAfterLeave q))
  | .work (.finishPostStep (.resumeAssistPayAfterLeave q))
  | .work (.finishPostStep (.reverseProposalAfterLeave q _))
  | .work (.finishPostStep (.resumeChooseModeAfterLeave q))
  | .work (.finishPostStep (.resumeChooseTargetsAfterLeave q)) => q == caster
  | .work (.restorePending rp log dep rw) =>
    !rw && (dep.isEmpty || log.isSome) && isProposalPromptFor caster rp
  | _ => false

/-- Whether the paused batch `bid` (whose `.work (.closeBatch bid _)` sits on
`g.tasks`) belongs outside the active target `.proposalScope` — either sitting
strictly below the scope (pre-proposal open batch) or belonging to an unrelated
/ post-departure replacement layer with no proposal-boundary frames for
`caster?` (CR 616.1 / 800.4a). -/
def isNonProposalPausedBatch (g : Game) (caster? : Option PlayerId)
    (bid : BatchId) : Bool := Id.run do
  let mut cbIdx? : Option Nat := none
  for i in [0:g.tasks.size] do
    if let some (.work (.closeBatch b _)) := g.tasks[i]? then
      if b == bid then cbIdx? := some i
  let some cbIdx := cbIdx? | return false
  match g.targetProposalScope? with
  | none => return true
  | some (scopeEvSz, _, _) =>
    let mut scopeIdx? : Option Nat := none
    for i in [0:g.tasks.size] do
      let some f := g.tasks[i]? | continue
      if f.proposalScopeEventsSize? == some scopeEvSz then
        scopeIdx? := some i
    let some scopeIdx := scopeIdx? | return true
    if cbIdx < scopeIdx then return true
    let mut layerStart := scopeIdx + 1
    let mut i := cbIdx
    while i > scopeIdx + 1 do
      i := i - 1
      match g.tasks[i]? with
      | some (.sbaFixpoint _) | some (.driver (.concedeTail _)) | some (.work (.restorePausedBatch ..)) =>
        layerStart := i + 1
        break
      | _ => pure ()
    return !(caster?.any fun c =>
      (g.tasks.extract layerStart g.tasks.size).any (isProposalBoundaryFrame c))

/-- Strip an aborted non-rewound proposal's `.proposalScope` (including any
nested mana-ability scope) and proposal-internal frames above it on `g.tasks`,
preserving outer tasks below the scope and any active `.sbaFixpoint`,
`.concedeTail`, or non-proposal paused batch frames above it (CR 800.4a). -/
def stripAbortedProposalTasks (g : Game) (caster : PlayerId)
    (clearScopes : Bool := true) : Game := Id.run do
  let targetEvSz? := g.targetProposalScope?.map (·.1)
  match targetEvSz? with
  | none =>
    let nextTasks := g.tasks.map (clearAbortedProposalPromptInFrame caster)
    if nextTasks == g.tasks then return g
    else return g.change (.setTasks nextTasks)
  | some targetEvSz =>
    let mut scopeIdx? : Option Nat := none
    for i in [0:g.tasks.size] do
      let some f := g.tasks[i]? | continue
      if f.proposalScopeEventsSize? == some targetEvSz then
        scopeIdx? := some i
    match scopeIdx? with
    | none =>
      let nextTasks := g.tasks.map (clearAbortedProposalPromptInFrame caster)
      if nextTasks == g.tasks then return g
      else return g.change (.setTasks nextTasks)
    | some scopeIdx =>
      let isPostProposalBoundary (gCur : Game) : TaskFrame → Bool
        | .sbaFixpoint _ | .driver (.concedeTail _) | .work (.restorePausedBatch ..) => true
        | .work (.closeBatch bid _) => isNonProposalPausedBatch gCur (some caster) bid
        | _ => false
      let mut scopeCount : Nat := 0
      let mut inProp := true
      for i in [scopeIdx : g.tasks.size] do
        let some f := g.tasks[i]? | continue
        if inProp then
          if isPostProposalBoundary g f then
            inProp := false
          else if f.isProposalScope then
            scopeCount := scopeCount + 1
      let mut g := g
      let scopesToClear := if clearScopes then scopeCount else scopeCount - 1
      for _ in [0:scopesToClear] do
        g := g.change .clearProposalScope
      -- Now rebuild `g.tasks` without the dropped proposal-internal frames.
      let mut out : Array TaskFrame := #[]
      let keepEnd := if clearScopes then scopeIdx else scopeIdx + 1
      for i in [0:min keepEnd g.tasks.size] do
        let some f := g.tasks[i]? | continue
        out := out.push (clearAbortedProposalPromptInFrame caster f)
      let mut inProp2 := true
      for i in [min keepEnd g.tasks.size : g.tasks.size] do
        let some f := g.tasks[i]? | continue
        if inProp2 then
          if isPostProposalBoundary g f then
            inProp2 := false
            out := out.push (clearAbortedProposalPromptInFrame caster f)
        else
          out := out.push (clearAbortedProposalPromptInFrame caster f)
      if out == g.tasks then return g
      else return g.change (.setTasks out)

def revertGoneStagedTargets (g : Game) (e? : Option StackEntry)
    (staged : Array Target) : Array Target :=
  match e? with
  | none => staged
  | some e =>
    let gone : Target → Bool
      | .player pid => !g.stillInGame pid
      | .permanent oid => !(g.findObject? oid).any (·.isOnBattlefield)
      | .card oid => (g.findObject? oid).isNone
    staged.mapIdx fun i st =>
      match e.targets[i]? with
      | some orig => if st != orig && gone st then orig else st
      | none => st

/-- Whether `g.openBatchObjects` is an untouched pre-batch snapshot for an
open `Pending.chooseLegend` prompt on `g.currentBatch` (no cross-batch `.rules`
event since the batch opened, and no `.rules`, `.engine (.object ..)`, or
`.engine (.materializeObject ..)` event since the earliest
`.engine (.pending (.chooseLegend ..))` in that batch, aside from CR 800.4a
player-departure cleanup that does not remove a prompted legend or expire a
characteristic/control effect on one, CR 704.3 / 704.5j / 704.8 / 800.4a). -/
def preBatchLegendSnapshotValid (g : Game)
    (startIdxOverride? : Option Nat := none)
    (candidateIds : Array ObjectId := #[])
    (promptCtrl? : Option PlayerId := none) : Bool :=
  match g.currentBatch with
  | none => false
  | some (curBid, _) =>
    if g.openBatch.objects.isEmpty then false
    else Id.run do
      let earliestBatchIdx := findEarliestBatchIdx g curBid
      let startIdx :=
        match startIdxOverride? with
        | some s => min s earliestBatchIdx
        | none =>
          if g.discardBatch.map Prod.fst == some curBid then
            min ((g.discardBatch.map Prod.snd).getD earliestBatchIdx) earliestBatchIdx
          else
            let closeIdx? := g.findPausedCloseBatchStartIdx? curBid
            min (closeIdx?.getD earliestBatchIdx) earliestBatchIdx
      let targetIds : Array ObjectId := candidateIds
      let overlapsTarget (pIds : Array ObjectId) : Bool :=
        targetIds.isEmpty || pIds.any targetIds.contains
      let mut promptIds : Array ObjectId := #[]
      let mut effCtrls : Array PlayerId :=
        match promptCtrl? with
        | some q => #[q]
        | none => #[]
      let pushEffCtrl (arr : Array PlayerId) (q : PlayerId) : Array PlayerId :=
        if arr.contains q then arr else arr.push q
      if let .chooseLegend q _ pIds := g.pending then
        if overlapsTarget pIds then
          effCtrls := pushEffCtrl effCtrls q
      if let .chooseLegend q _ pIds := g.openBatch.pending then
        if overlapsTarget pIds then
          effCtrls := pushEffCtrl effCtrls q
      for i in [startIdx : g.events.size] do
        if let some (.engine _ (.pending (.chooseLegend q _ pIds)) _) := g.events[i]? then
          if overlapsTarget pIds then
            effCtrls := pushEffCtrl effCtrls q
            for x in pIds do
              if !promptIds.contains x then
                promptIds := promptIds.push x
      if promptIds.isEmpty then
        let mut fromPending : Array ObjectId := #[]
        if let .chooseLegend q _ pIds := g.pending then
          if overlapsTarget pIds then
            effCtrls := pushEffCtrl effCtrls q
            for x in pIds do
              if !fromPending.contains x then
                fromPending := fromPending.push x
        if let .chooseLegend q _ pIds := g.openBatch.pending then
          if overlapsTarget pIds then
            effCtrls := pushEffCtrl effCtrls q
            for x in pIds do
              if !fromPending.contains x then
                fromPending := fromPending.push x
        promptIds := if !fromPending.isEmpty then fromPending else candidateIds
      if promptIds.isEmpty then
        return false
      let survivingPromptIds : Array ObjectId :=
        promptIds.filter (fun pid => (g.findObject? pid).any (·.isOnBattlefield))
      let preG : Game := g.withOpenBatchSnapshot
      let isPromptAttachment (tid : ObjectId) : Bool :=
        (preG.findObject? tid).any (fun att =>
          att.isOnBattlefield && !att.status.faceDown &&
            att.attachedTo.any survivingPromptIds.contains)
      let promptLegendChanged (curG : Game) : Bool :=
        survivingPromptIds.any fun pid =>
          match preG.findObject? pid, curG.findObject? pid with
          | some o1, some o2 =>
            preG.treatedAsLegendary o1 != curG.treatedAsLegendary o2 ||
              preG.name o1 != curG.name o2 ||
              preG.controllerOf o1 != curG.controllerOf o2
          | _, _ => false
      let mut curPreG : Game := preG
      let mut earliestPromptIdx? : Option Nat := none
      let mut depBid? : Option BatchId := none
      for i in [startIdx : g.events.size] do
        let some ev := g.events[i]? | continue
        match ev with
        | .rules _ r cause batch =>
          if let .player (.leftGame _) := r then
            depBid? := batch
          let isDepartureCleanup :=
            (depBid?.isSome && batch == depBid?) || cause == .gameRule .playerLeftGame
          if isDepartureCleanup then
            match r with
            | .player (.leftGame depP) =>
              curPreG := curPreG.applyPlayerEvent (.leftGame depP)
            | .zone (.ceasedToExist before) =>
              if let some tid := before.id then
                if !survivingPromptIds.contains tid then
                  curPreG := curPreG.removeObjectById tid
            | .zone (.moved before _ _ to_ ..) =>
              if to_ != .battlefield then
                if let some tid := before.id then
                  if !survivingPromptIds.contains tid then
                    curPreG := curPreG.removeObjectById tid
            | .permanent (.unattached att fromHost) =>
              curPreG := curPreG.applyPermanentEvent (.unattached att fromHost)
            | .continuousEffect (.expired eid spec?) =>
              curPreG := curPreG.applyContinuousEffectEvent (.expired eid spec?)
            | _ => pure ()
          let nonCharRules :=
            match r with
            | .player (.lost ..) | .player (.leftGame ..)
            | .triggerQueue _ | .delayedTrigger _ => true
            | .player (.manaEmptied ..) | .player (.becameMonarch ..)
            | .player (.gainedDesignation ..) => isDepartureCleanup
            | .player (.revealed ..) => isDepartureCleanup || cause == .gameRule .faceDownReveal
            | .zone (.ceasedToExist before) =>
              isDepartureCleanup &&
                match before.id with
                | none => false
                | some tid =>
                  !survivingPromptIds.contains tid && !promptLegendChanged curPreG
            | .zone (.moved before _ _ to_ ..) =>
              to_ != .battlefield && isDepartureCleanup &&
                match before.id with
                | none => false
                | some tid =>
                  !survivingPromptIds.contains tid && !promptLegendChanged curPreG
            | .permanent (.unattached _ fromHost) =>
              isDepartureCleanup &&
                !survivingPromptIds.contains fromHost && !promptLegendChanged curPreG
            | .permanent (.designation _ .ringBearer false)
            | .combat (.removedFromCombat _) => isDepartureCleanup
            | .continuousEffect (.expired eid spec?) =>
              isDepartureCleanup &&
                (spec?.orElse fun _ => (g.openBatch.effects.find? (·.1 == eid)).map Prod.snd).any fun spec =>
                  match spec with
                  | .permission .. | .replacement .. | .prevention .. | .gameRule .. =>
                    !promptLegendChanged curPreG
                  | .playerRule q r _ =>
                    (r != .legendRuleOff || !effCtrls.contains q) && !promptLegendChanged curPreG
                  | .layered scope eff _ =>
                    if promptLegendChanged curPreG then false
                    else
                      let scopeTouchesPromptAttachment : Bool :=
                        match scope with
                        | .objects tgtIds => tgtIds.any isPromptAttachment
                        | .creaturesControlledBy q =>
                          preG.battlefield.any (fun att =>
                            isPromptAttachment att.id && preG.controlledBy att q && preG.isCreature att)
                        | .permanentsOfSubtype q s =>
                          preG.battlefield.any (fun att =>
                            isPromptAttachment att.id && preG.controlledBy att q && preG.hasSubtype att s)
                        | .creaturesWithout _ =>
                          preG.battlefield.any (fun att =>
                            isPromptAttachment att.id && preG.isCreature att)
                        | .chooseColorCommander _ => false
                      let safeLayer1To4Scope : Bool :=
                        match scope with
                        | .objects tgtIds =>
                          !tgtIds.any survivingPromptIds.contains && !tgtIds.any isPromptAttachment
                        | .creaturesControlledBy q | .permanentsOfSubtype q _ =>
                          !effCtrls.contains q &&
                            !survivingPromptIds.any (fun pid =>
                              (preG.findObject? pid).any (fun o => preG.controlledBy o q)) &&
                            !preG.battlefield.any (fun att =>
                              isPromptAttachment att.id && preG.controlledBy att q)
                        | .creaturesWithout _ => false
                        | .chooseColorCommander _ => true
                      match eff with
                      | .colors .. | .ptCda _ | .ptSet .. | .toughnessSet _ | .ptModify .. | .ptSwitch => true
                      | .abilities add remove =>
                        if add.staticAbilities.isEmpty && remove != .all then
                          !scopeTouchesPromptAttachment
                        else
                          safeLayer1To4Scope
                      | _ => safeLayer1To4Scope
            | _ => false
          if !nonCharRules && (batch != some curBid || earliestPromptIdx?.isSome) then
            return false
        | .engine _ (.pauseBatch bid ..) _ =>
          if bid == curBid then
            depBid? := none
        | .engine _ (.object ..) _ | .engine _ (.materializeObject ..) _ =>
          if earliestPromptIdx?.isSome then
            return false
        | .engine _ (.pending (.chooseLegend q _ pIds)) _ =>
          depBid? := none
          if overlapsTarget pIds then
            effCtrls := pushEffCtrl effCtrls q
            if earliestPromptIdx?.isNone then
              earliestPromptIdx? := some i
            for x in pIds do
              if !promptIds.contains x then
                promptIds := promptIds.push x
        | _ => pure ()
      return !promptIds.isEmpty

/-- Candidate `ObjectId`s in `ids` that satisfied CR 704.5j for `p` and `name`
in `g.openBatch.objects` when `g.preBatchLegendSnapshotValid` holds
(CR 704.3 / 704.5j / 704.8). -/
def preBatchLegendChoiceIds (g : Game) (p : PlayerId) (name : String)
    (ids : Array ObjectId) (startIdxOverride? : Option Nat := none) : Array ObjectId :=
  if g.preBatchLegendSnapshotValid (startIdxOverride? := startIdxOverride?)
      (candidateIds := ids) (promptCtrl? := some p) then
    let preG : Game := g.withOpenBatchSnapshot
    ids.filter fun oid =>
      (preG.findObject? oid).any fun preO =>
        preO.isOnBattlefield && preG.controlledBy preO p &&
          preG.treatedAsLegendary preO && preG.hasName preO name
  else #[]

/-- Whether `o` remains a legal CR 704.5j legend-rule candidate for `p` and
`name`, given `preBatchLegendIds` from `preBatchLegendChoiceIds`. -/
def isMatchingLegendCandidate (g : Game) (p : PlayerId) (name : String)
    (preBatchLegendIds : Array ObjectId) (o : GameObject) : Bool :=
  o.isOnBattlefield && g.controlledBy o p &&
    ((g.treatedAsLegendary o && g.hasName o name) || preBatchLegendIds.contains o.id)

/-- Candidate `ObjectId`s in `ids` that remain legal CR 704.5j legend-rule
choices for `p` and `name`, consulting `openBatchObjects` only when
`g.preBatchLegendSnapshotValid` holds (CR 704.3 / 704.5j / 704.8). -/
def validLegendChoiceIds (g : Game) (p : PlayerId) (name : String)
    (ids : Array ObjectId) (requireStillInGame : Bool := true)
    (startIdxOverride? : Option Nat := none) : Array ObjectId :=
  if requireStillInGame && !g.stillInGame p then #[]
  else
    let preBatchLegendIds :=
      g.preBatchLegendChoiceIds p name ids (startIdxOverride? := startIdxOverride?)
    ids.filter fun oid =>
      (g.findObject? oid).any (g.isMatchingLegendCandidate p name preBatchLegendIds)

/-- `EngineChange`s to clear an aborted no-rewind proposal (popping any active
nested mana scope first before clearing `proposedSpell` and the promoted
spell/ability scope, unless `alreadyClearedCkpt` indicates the aborted
proposal's scopes were already popped earlier in the same departure). -/
def clearAbortedProposalChanges (g : Game) (alreadyClearedCkpt : Bool := false) :
    Array EngineChange :=
  if alreadyClearedCkpt then
    if g.proposedSpell.isSome then #[.proposedSpell none] else #[]
  else
    (if g.isNestedManaProposalScope then #[.clearProposalScope] else #[]) ++
      (if g.proposedSpell.isSome then #[.proposedSpell none] else #[]) ++
      (if g.hasProposalScope then #[.clearProposalScope] else #[])

/-- Declarative CR 800.4 classification for core `Pending` prompts when a player leaves. -/
inductive PendingLeavePolicy where
  | noop
  /-- Proposal prompt owned by `owner`; cleared when `owner` leaves or proposal aborts,
  with optional revalidation task when another player leaves. -/
  | proposalStage (owner : PlayerId) (revalidateOnOther? : Option PostStep := none)
  /-- Prompt owned solely by `owner`; cleared (with optional teardown) when `owner` leaves. -/
  | simpleOwner (owner : PlayerId) (onOwnerLeave? : Option (Game → Game) := none)
  /-- Prompt requiring specialized CR 800.4 redirection, object pruning, or transfer. -/
  | custom

def classifyPendingLeave : Pending → PendingLeavePolicy
  | .none => .noop
  | .chooseMode q => .proposalStage q (some (.resumeChooseModeAfterLeave q))
  | .chooseTargets q => .proposalStage q (some (.resumeChooseTargetsAfterLeave q))
  | .activateManaAbilities q | .chooseX q | .chooseAdditionalCost q
  | .chooseAlternativeCast q _ | .chooseKicker q | .chooseRepeatableCost q _
  | .chooseGift q | .chooseTeamwork q =>
    .proposalStage q none
  | .chooseTriggerToStack q | .declareMulligan q | .putOnBottom q _ | .chooseProliferate q _ =>
    .simpleOwner q none
  | .scry q .. | .surveil q .. =>
    .simpleOwner q (some fun g =>
      (g.change (.surveilReturnMvAtMost none)).withFreshScope fun g =>
        g.chainWork .finishLibraryLook)
  | .declareAttackers | .declareBlockers | .assignCombatDamage ..
  | .chooseLegend .. | .chooseReplacement .. | .payWard ..
  | .fateseal .. | .chooseTimeTravel ..
  | .resolutionChoice .. | .resolveRandom .. =>
    .custom

/-- Remove any remaining card copies in `ids` outside the stack/battlefield (CR 704.5e / 707.12). -/
def ceaseExiledCopies (g : Game) (ids : Array ObjectId) (logEach : Bool := false) : Game :=
  let alive := ids.filter fun id =>
    (g.findObject? id).any fun o => o.isCopy && o.zone != .stack && o.zone != .battlefield
  if alive.isEmpty then g
  else
    g.withBatch (some (.stateBased .copyOutsideStackOrBf)) fun g =>
      alive.foldl (fun g id =>
        let nm := (g.findObject? id).map g.name |>.getD ""
        let g := g.ceaseToExist id (cause := some (.stateBased .copyOutsideStackOrBf))
        if logEach then g.logMsg s!"The copy of {nm} ceases to exist" else g) g

/-- Whether `o` has at least one castable face (front nonland, face-down morph/disguise
when paid, Adventure, Omen, modal spell back face, or prototype) allowed by `spec?` with
mana value ≤ `budget` (CR 712.8 / 715.3 / 718.3 / 721.3). -/
def hasCastableFaceWithinBudget (g : Game) (o : GameObject) (budget : Nat)
    (spec? : Option ResolutionCastSpec := none) : Bool :=
  let allows (fk : CastFaceKind) : Bool :=
    match spec? with
    | some spec => spec.allowsFace o.id fk
    | none => true
  let isFreeOrPayLife : Bool :=
    match spec? with
    | some spec => spec.withoutPaying || spec.payLifeInsteadOfMana
    | none => true
  let evalO := unmaskExiledForPlay o
  let bc := g.playBaseCard o
  let canFaceDown : Bool :=
    allows .faceDown && !isFreeOrPayLife &&
      ({ bc with keywords := g.currentKeywords evalO }).morphCost?.isSome
  let frontBudgetOk : Bool :=
    allows .front &&
      if bc.isSplitCard then
        let lf := bc.leftSplitCardDef
        !lf.isLand && lf.manaCost.manaValue ≤ budget
      else !g.isLand evalO && g.objectManaValue evalO ≤ budget
  let splitRightBudgetOk : Bool :=
    allows .splitRight &&
      bc.rightSplitCardDef?.any (fun rf => !rf.isLand && rf.manaCost.manaValue ≤ budget)
  frontBudgetOk || splitRightBudgetOk ||
    canFaceDown ||
    (allows .adventure &&
      bc.adventure.any (fun a => !a.toCardDef.isLand && a.toCardDef.manaCost.manaValue ≤ budget)) ||
    (allows .omen &&
      bc.omenFace.any (fun om => !om.toCardDef.isLand && om.toCardDef.manaCost.manaValue ≤ budget)) ||
    (allows .backFace &&
      bc.otherFace.any (fun back =>
        !back.isLand && !back.manaCost.symbols.isEmpty && back.manaCost.manaValue ≤ budget)) ||
    (allows .prototyped &&
      (bc.prototypeSpec?.map fun (mc, pw, tw) => bc.prototypedCardDef mc pw tw).any
        (fun pf => !pf.isLand && pf.manaCost.manaValue ≤ budget))

/-- Filter `ids` to objects still live and eligible under `spec` (`filter`, `landsAllowed`,
`allowedFaces`, and `maxManaValue?`). -/
def filterLiveResolutionCastIds (g : Game) (spec : ResolutionCastSpec)
    (ids : Array ObjectId := spec.eligible) : Array ObjectId :=
  ids.filter fun id =>
    match g.findObject? id with
    | none => false
    | some o =>
      let evalO := unmaskExiledForPlay o
      let bc := g.playBaseCard o
      let altFaces : Array (CastFaceKind × CardDef) := Id.run do
        let mut fs : Array (CastFaceKind × CardDef) := #[]
        if let some rf := bc.rightSplitCardDef? then
          fs := fs.push (.splitRight, rf)
        if let some adv := bc.adventure then
          fs := fs.push (.adventure, adv.toCardDef)
        if let some om := bc.omenFace then
          fs := fs.push (.omen, om.toCardDef)
        if let some back := bc.otherFace then
          if !back.isLand && !back.manaCost.symbols.isEmpty then
            fs := fs.push (.backFace, back)
          else if spec.landsAllowed && bc.isModalDfc && back.isLand then
            fs := fs.push (.backFace, back)
        if let some (mc, pw, tw) := bc.prototypeSpec? then
          fs := fs.push (.prototyped, bc.prototypedCardDef mc pw tw)
        return fs
      let faceMvOk (face? : Option CardDef) (isLand : Bool) : Bool :=
        match spec.maxManaValue? with
        | none => true
        | some mx =>
          if isLand && spec.landsAllowed then true
          else
            let mv := match face? with
              | some f => f.manaCost.manaValue
              | none => g.objectManaValue evalO
            Int.ofNat mv ≤ mx
      let frontTypeOk : Bool :=
        spec.allowsFace id .front &&
          if bc.isSplitCard then
            let lf := bc.leftSplitCardDef
            (match spec.filter with
             | .fromExileNonland => isCastableObject o && (!lf.isLand || spec.landsAllowed)
             | .fromLibrary _ => true
             | .fromHandInstantOrSorcery _ => lf.isInstant || lf.isSorcery
             | .fromGraveyardArtifactInstantOrSorcery => lf.isArtifact || lf.isInstant || lf.isSorcery
             | .any => !o.printed.isToken && (!lf.isLand || spec.landsAllowed)) &&
            faceMvOk (some lf) lf.isLand
          else
            (match spec.filter with
             | .fromExileNonland => isCastableObject o && (!g.isLand evalO || spec.landsAllowed)
             | .fromLibrary _ => true
             | .fromHandInstantOrSorcery _ => g.isInstantOrSorcery evalO
             | .fromGraveyardArtifactInstantOrSorcery => g.isArtifact evalO || g.isInstantOrSorcery evalO
             | .any => !o.printed.isToken && (!g.isLand evalO || spec.landsAllowed)) &&
            faceMvOk none (g.isLand evalO)
      let faceDownOk : Bool :=
        spec.allowsFace id .faceDown &&
          !spec.withoutPaying && !spec.payLifeInsteadOfMana &&
          ({ bc with keywords := g.currentKeywords evalO }).morphCost?.isSome &&
          (match spec.filter with
           | .fromExileNonland => isCastableObject o
           | .fromLibrary _ => true
           | .fromHandInstantOrSorcery _ | .fromGraveyardArtifactInstantOrSorcery => false
           | .any => !o.printed.isToken) &&
          spec.maxManaValue?.all (0 ≤ ·)
      let altFaceOk : Bool :=
        altFaces.any fun (fk, f) =>
          spec.allowsFace id fk &&
            (match spec.filter with
             | .fromExileNonland => isCastableObject o && (!f.isLand || spec.landsAllowed)
             | .fromLibrary _ => true
             | .fromHandInstantOrSorcery _ => f.isInstant || f.isSorcery
             | .fromGraveyardArtifactInstantOrSorcery => f.isArtifact || f.isInstant || f.isSorcery
             | .any => !o.printed.isToken && (!f.isLand || spec.landsAllowed)) &&
            faceMvOk (some f) f.isLand
      let zoneOk : Bool :=
        match spec.filter with
        | .fromExileNonland => o.zone == .exile
        | .fromLibrary owner => o.zone == .library owner
        | .fromHandInstantOrSorcery owner => o.zone == .hand owner
        | .fromGraveyardArtifactInstantOrSorcery =>
          match o.zone with | .graveyard _ => true | _ => false
        | .any => true
      zoneOk && (frontTypeOk || faceDownOk || altFaceOk)

/-- Build the next `.multiExile` `ResolutionCastSpec` from an optional saved `baseSpec?`
(preserving payment modifiers, `landsAllowed`, `filter`, `maxManaValue?`,
`allowedFaces`, and `ceaseCopiesOnFinish` across casts). -/
def nextMultiExileSpec (baseSpec? : Option ResolutionCastSpec)
    (ids : Array ObjectId) (left : Nat) : ResolutionCastSpec :=
  match baseSpec? with
  | some base =>
    let isStandardExileCasts : Bool :=
      base.withoutPaying && !base.exileInstantSorceryInstead && base.maxManaValue?.isNone &&
        !base.onlyExplicitPerm && !base.grantHasteWhileControlled && !base.acceptSingle &&
        !base.defaultTryCast && base.agentTryCast && base.filter == .fromExileNonland &&
        !base.landsAllowed && !base.payLifeInsteadOfMana && !base.anyMana &&
        base.extraGenericCost == 0 && !base.ceaseCopiesOnFinish && base.allowedFaces.isNone
    if isStandardExileCasts then
      .exileCasts ids left
    else
      let payDesc := if base.withoutPaying then " without paying their mana costs" else ""
      let verb := if base.landsAllowed then "play" else "cast"
      { base with
        eligible := ids
        allowedFaces := base.allowedFaces.map (·.filter fun (oid, _) => ids.contains oid)
        cleanup := .multiExile left
        prompt := s!"may {verb} up to {left} of {ids.size} cards{payDesc}: choose <id>, or decline" }
  | none => .exileCasts ids left

/-- Reopen a deferred `pendingMayCastFromExile` stash (preserving any saved
`pendingMayCastSpec`), optionally restricted to `restrictToPlayer?`, and cease
uncast copies when `ceaseCopiesOnFinish` is set and no eligible casts remain. -/
def reopenPendingMayCastFromExile (g : Game)
    (restrictToPlayer? : Option PlayerId := none) : Game :=
  match g.pendingMayCastFromExile with
  | none => g
  | some (q, ids, left) =>
    if g.pending != .none || restrictToPlayer?.any (· != q) then g
    else
      let baseSpec? := g.pendingMayCastSpec
      let spec0 := nextMultiExileSpec baseSpec? ids left
      let alive := g.filterLiveResolutionCastIds spec0 ids
      let g := g.change (.pendingMayCastFromExile none)
      if !g.stillInGame q || alive.isEmpty || left == 0 then
        if spec0.ceaseCopiesOnFinish then g.ceaseExiledCopies ids else g
      else
        let spec := nextMultiExileSpec baseSpec? alive left
        let msg :=
          match baseSpec? with
          | none =>
            s!"{g.playerName q} may cast up to {left} more spells from among the exiled cards without paying their mana costs"
          | some _ =>
            let payDesc := if spec.withoutPaying then " without paying their mana costs" else ""
            let verb := if spec.landsAllowed then "play" else "cast"
            s!"{g.playerName q} may {verb} up to {left} more cards{payDesc}"
        g.beginResolutionChoice q (.castDuringResolution spec) msg

/-- Build the next `.multiFreeCopies` `ResolutionCastSpec` from an optional saved
`baseSpec?` (preserving `allowedFaces`, payment modifiers, and replacement/haste
flags across copy casts). -/
def nextFreeCopiesSpec (baseSpec? : Option ResolutionCastSpec)
    (ids : Array ObjectId) (budget castsLeft : Nat) : ResolutionCastSpec :=
  let fresh := ResolutionCastSpec.freeCopies ids budget castsLeft
  match baseSpec? with
  | some base =>
    { base with
      eligible := ids
      allowedFaces := base.allowedFaces.map (·.filter fun (oid, _) => ids.contains oid)
      maxManaValue? := some (Int.ofNat budget)
      cleanup := .multiFreeCopies budget castsLeft
      prompt := fresh.prompt }
  | none => fresh

/-- Reopen a deferred `pendingFreeCopies` stash on `topFrame` (preserving any saved
`pendingFreeCopiesSpec`), optionally restricted to `restrictToPlayer?`, ceasing any
uncast exiled copies once no eligible casts remain (CR 704.5e / 707.10a / 800.4a). -/
def reopenPendingFreeCopies (g : Game)
    (restrictToPlayer? : Option PlayerId := none) : Game :=
  match g.pendingFreeCopies with
  | none => g
  | some (q, ids, budget, castsLeft) =>
    if g.pending != .none || restrictToPlayer?.any (· != q) then g
    else
      let baseSpec? := g.pendingFreeCopiesSpec
      let alive := ids.filter (fun id => (g.findObject? id).any (·.zone == .exile))
      let spec := nextFreeCopiesSpec baseSpec? alive budget castsLeft
      let castable := alive.filter (fun id =>
        (g.findObject? id).any (fun o => g.hasCastableFaceWithinBudget o budget (some spec)))
      if !g.stillInGame q || castable.isEmpty || castsLeft == 0 then
        let g :=
          if alive.isEmpty then g
          else
            g.withBatch (some (.stateBased .copyOutsideStackOrBf)) fun g =>
              alive.foldl (fun g id =>
                g.ceaseToExist id (cause := some (.stateBased .copyOutsideStackOrBf))) g
        g.change (.pendingFreeCopies none)
      else
        (g.change (.pendingFreeCopies none)).beginResolutionChoice q
          (.castDuringResolution spec)

/-- Alias of `apnapPlayers` (CR 101.4). -/
def apnapOrder (g : Game) : Array PlayerId :=
  g.apnapPlayers

/-- Insert `frame` into the pre-leave layer — below `.work (.closeBatch curBid _)`
when `g.currentBatch` holds an open batch in `g.tasks`, and below the current
scope's `taskInsertBase` so any subsequent `.sbaFixpoint` runs before `frame`
(CR 616.1 / 800.4a). -/
def insertRestoreAfterOpenBatch (g : Game) (frame : TaskFrame) : Game :=
  let base := g.taskInsertBase.getD g.tasks.size
  let idx : Nat :=
    match g.currentBatch with
    | some (curBid, _) =>
      match g.indexBelowCloseBatch? curBid with
      | some cbIdx => min cbIdx base
      | none => base
    | none => base
  let g' := g.change (.insertTask idx frame)
  match g.taskInsertBase with
  | some b =>
    if idx == b then { g' with taskInsertBase := some (b + 1) } else g'
  | none => g'

/-- Reconstruct the pre-batch board state when `o.id` already existed on the
battlefield at the start of an enclosing simultaneous batch (CR 608.2c / 701.8b). -/
private def preBatchDestroyCheck (g : Game) (o : GameObject) : Game × GameObject :=
  if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
    let preG : Game :=
      { g.withObjects g.openBatch.objects with
        players := g.openBatch.players
        activeEffects := g.openBatch.effects
        stack := g.openBatch.stack }
    match preG.findObject? o.id with
    | some preO =>
      if preO.isOnBattlefield then (preG, preO) else (g, o)
    | none => (g, o)
  else (g, o)

/-- True when battlefield permanent `a` has an active explicit CR 702.89a
`.replacement cond? .umbraArmor` static ability (evaluated under `a`'s controller
and Layer 6 static abilities). -/
def hasActiveUmbraArmorStatic (g : Game) (a : GameObject) : Bool :=
  let ctrl := (g.controllerOf a).getD a.owner
  let env : EvalEnv := { controller := ctrl, sourceId := some a.id }
  (g.staticAbilities a).any fun ab =>
    match ab with
    | .replacement cond? spec =>
      cond?.all (EvalExpr.evalCondition g env) &&
        spec.flatten.any (fun | .umbraArmor => true | _ => false)
    | _ => false

/-- True when `a` is an Aura on the battlefield enchanting permanent `hostId` with Umbra armor
(either via `Keyword.umbraArmor` in Layer 6 or an active explicit CR 702.89a static
replacement ability, CR 702.89a / 613.1d,f). -/
def isUmbraArmorAuraFor (g : Game) (hostId : ObjectId) (a : GameObject) : Bool :=
  a.isOnBattlefield && g.isAura a && a.attachedTo == some hostId &&
    (g.hasUmbraArmor a || g.hasActiveUmbraArmorStatic a)

/-- All phased-in battlefield Auras enchanting `hostId` that currently have Umbra armor
(CR 702.89a / 702.26b). -/
def umbraArmorAurasFor (g : Game) (hostId : ObjectId) : Array GameObject :=
  g.battlefield.filter (g.isUmbraArmorAuraFor hostId)

/-- True when `cause` wraps a CR 702.89a `.umbraArmorDestroy` replacement for `auraId`. -/
def eventCauseHasUmbraAura (auraId : ObjectId) : EventCause → Bool
  | .replaced rid inner =>
    (rid.kind == .umbraArmorDestroy && rid.object == some auraId) ||
      eventCauseHasUmbraAura auraId inner
  | _ => false

/-- True when `auraId` was already subjected to destruction via a CR 702.89a Umbra armor
replacement during the currently open simultaneous event batch (`g.openBatch.startIdx?`),
so a simultaneous mass-destroy effect (e.g. Planar Cleansing) does not destroy `auraId`
a second time (CR 701.8a / 702.89a / 614.6). -/
def auraDestroyedByUmbraInOpenBatch (g : Game) (auraId : ObjectId) : Bool :=
  match g.currentBatch, g.openBatch.startIdx? with
  | some _, some startIdx =>
    (g.events.extract startIdx g.events.size).any fun ev =>
      ev.cause?.any (eventCauseHasUmbraAura auraId)
  | _, _ => false

/-- Collect all CR 616.1 destruction replacement specs applicable to destroying `o`
(regeneration shields, shield counters, counter-removal save replacements, CR 702.89a
Umbra armor Auras enchanting `o`, and active effect replacements). -/
def destroyReplacementSpecs (g checkG : Game) (checkO o : GameObject)
    (ctrl : Option PlayerId) (affected : PlayerId) (cantBeRegenerated : Bool) :
    Array ReplacementSpec := Id.run do
  let noRegen := cantBeRegenerated || checkG.cantBeRegenerated checkO
  let mut s : Array ReplacementSpec := #[]
  if !noRegen && o.status.regenerationShields > 0 then
    s := s.push {
      id := { kind := .regenerateDestroy, object := some o.id }
      source := some o.id
      controller := ctrl
      affectedPlayer := affected
      kind := .regenerateDestroy o.id
    }
  if o.status.shield > 0 then
    s := s.push {
      id := { kind := .shieldCounterDestroy, object := some o.id }
      source := some o.id
      controller := ctrl
      affectedPlayer := affected
      kind := .shieldCounterDestroy o.id
    }
  if let some k := g.saveFromDestroyCounterKind? o then
    s := s.push {
      id := { kind := .saveFromDestroyRemoveCounters k, object := some o.id }
      source := some o.id
      controller := ctrl
      affectedPlayer := affected
      kind := .saveFromDestroyRemoveCounters o.id k
    }
  for aura in checkG.umbraArmorAurasFor o.id do
    s := s.push {
      id := { kind := .umbraArmorDestroy, object := some aura.id }
      source := some aura.id
      controller := checkG.controllerOf aura
      affectedPlayer := affected
      kind := .umbraArmorDestroy o.id aura.id
    }
  for (_, eff) in g.activeEffects do
    match eff with
    | .replacement spec d =>
      if g.durationActive d then
        match spec.kind with
        | .shieldCounterDestroy tid =>
          if tid == o.id && o.status.shield > 0 then
            s := s.push { spec with affectedPlayer := affected }
        | .saveFromDestroyRemoveCounters tid k =>
          if tid == o.id && o.status.counterCount k > 0 then
            s := s.push { spec with affectedPlayer := affected }
        | _ => pure ()
    | _ => pure ()
  return s

/-- Fuel-bounded destruction replacement and execution core shared by `destroyPermanent`
and nested CR 702.89a Umbra armor Aura destruction (bounding pathological Aura chains). -/
def destroyPermanentReplace (fuel : Nat) (g checkG : Game) (checkO o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false)
    (simultaneousIds : Array ObjectId := #[])
    (simultaneousCantBeRegenerated : Bool := false) : Game :=
  let ctrl := g.controllerOf o
  let affected := ctrl.getD o.owner
  let mutSpecs := g.destroyReplacementSpecs checkG checkO o ctrl affected cantBeRegenerated
  let pairs := mutSpecs.map fun s => ((ReplacementOrPrevention.replacement s).toCandidate, ())
  let res :=
    g.runReplacementLoopPure (none : Option ReplacementId)
      (fun _ => pairs)
      (fun _ chosen _ => some chosen.id)
      (maxSteps := 1)
  match res.choice?, res.state with
  | some (chooser, choices), _ =>
    g.promptChooseReplacement chooser choices
      (.destroyPermanent o.id cause preBattlefield reason cantBeRegenerated)
  | none, some chosenId =>
    let g := g.consumeReplacementOrder #[chosenId]
    let auraCtrl? :=
      if chosenId.kind == .umbraArmorDestroy then
        chosenId.object.bind (fun aid => (checkG.findObject? aid).bind checkG.controllerOf)
      else none
    let cause' := g.wrapReplacedCause chosenId cause (auraCtrl?.orElse (fun _ => ctrl))
    let finalCause := g.resolveOptionalCause cause' (fallbackCtrl := ctrl)
    let oName := g.name o
    match chosenId.kind with
    | .regenerateDestroy =>
      let g := g.record (GameEvent.regenerationShieldConsumed g.turnNumber (g.snapshot o) (cause := finalCause))
      let g :=
        if o.status.damage != 0 then
          g.record (GameEvent.damageMarkedCleared g.turnNumber #[o.id] (cause := finalCause))
        else g
      let o := (g.findObject? o.id).getD o
      let g :=
        if !o.status.tapped then
          g.record (GameEvent.tapped g.turnNumber (g.snapshot o) true (g.controlledBy o g.activePlayer) (cause := finalCause))
        else g
      let o := (g.findObject? o.id).getD o
      let g := g.removeFromCombat o (cause := some finalCause)
      g.logMsg s!"{oName} regenerates"
    | .umbraArmorDestroy =>
      let curO := (g.findObject? o.id).getD o
      let g :=
        if curO.status.damage != 0 then
          g.record (GameEvent.damageMarkedCleared g.turnNumber #[o.id] (cause := finalCause))
        else g
      match chosenId.object with
      | some auraId =>
        match g.findObject? auraId with
        | some aura =>
          if aura.isOnBattlefield then
            let auraName := g.name aura
            let g := g.logMsg s!"Umbra armor saves {oName}; destroying {auraName} instead"
            let auraNoRegen :=
              (simultaneousIds.contains auraId && simultaneousCantBeRegenerated) ||
              g.tasks.any (fun
                | .work (.destroyPermanentsLoop rem _ _ _ true) => rem.contains auraId
                | _ => false)
            match fuel with
            | 0 => g
            | fuel' + 1 =>
              if g.sbaPaused then
                g.chainWork (.destroyPermanent aura.id (some finalCause) preBattlefield
                  (some s!"{auraName} is destroyed by umbra armor") auraNoRegen)
              else
                let (checkG', checkAura) := g.preBatchDestroyCheck aura
                if checkG'.hasIndestructible checkAura then
                  g.logMsg s!"{g.name aura} is indestructible and isn't destroyed"
                else
                  g.destroyPermanentReplace fuel' checkG' checkAura aura
                    (cause := some finalCause)
                    (preBattlefield := preBattlefield)
                    (reason := some s!"{auraName} is destroyed by umbra armor")
                    (cantBeRegenerated := auraNoRegen)
                    (simultaneousIds := simultaneousIds)
                    (simultaneousCantBeRegenerated := simultaneousCantBeRegenerated)
          else
            g.logMsg s!"Umbra armor saves {oName}"
        | none =>
          g.logMsg s!"Umbra armor saves {oName}"
      | none => g
    | _ =>
      let (remKind, remAll, healDmg, remMsg) : CounterKind × Bool × Bool × String :=
        match chosenId.kind with
        | .saveFromDestroyRemoveCounters k =>
          (k, true, true, s!"All {k.oracleName} counters are removed from {oName} and all damage is healed instead of destroying it")
        | _ =>
          (.shield, false, false, s!"A shield counter is removed from {oName} instead of destroying it")
      let remAmt := if remAll then o.status.counterCount remKind else 1
      let g := g.recordRemoveCounters o.id remKind remAmt (byPlayer := ctrl) (noActor := ctrl.isNone)
        (cause := some finalCause)
      let curO := (g.findObject? o.id).getD o
      let g :=
        if healDmg && curO.status.damage > 0 then
          let healCause := g.healDamageCause curO finalCause true
          g.record (GameEvent.damageMarkedCleared g.turnNumber #[o.id] (cause := healCause))
        else g
      g.logMsg remMsg
  | none, none =>
    g.moveToOwnerGraveyard o (reason.getD s!"{g.name o} is destroyed") (verb := some .destroy)
      (preBattlefield := preBattlefield) (cause := cause)

/-- Destroy a permanent (CR 701.8). Indestructible permanents aren't destroyed
(CR 702.12b). Regeneration shields (CR 701.19a), shield counters (CR 122.1c),
counter-removal saves, and Umbra armor Auras enchanting `o` (CR 702.89a) replace
destruction via the CR 616.1 replacement loop (CR 614.6). If it would die this
turn under an exile replacement, `move` sends it to exile instead of the
graveyard (CR 614.1). -/
def destroyPermanent (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false) : Game :=
  if g.sbaPaused then
    g.chainWork (.destroyPermanent o.id cause preBattlefield reason cantBeRegenerated)
  else
  let (checkG, checkO) := g.preBatchDestroyCheck o
  if checkG.hasIndestructible checkO then
    g.logMsg s!"{g.name o} is indestructible and isn't destroyed"
  else
    g.destroyPermanentReplace (g.battlefield.size + 1) checkG checkO o
      cause preBattlefield reason cantBeRegenerated

/-- Simultaneous-batch variant of `destroyPermanent` carrying the full batch IDs so
CR 702.89a Umbra armor Auras also being destroyed in the same batch inherit the
batch's `cantBeRegenerated` flag (CR 701.8a / 701.19b / 702.89a). -/
def destroyPermanentInBatch (g : Game) (o : GameObject)
    (simultaneousIds : Array ObjectId)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none)
    (cantBeRegenerated : Bool := false) : Game :=
  if g.sbaPaused then
    g.chainWork (.destroyPermanent o.id cause preBattlefield reason cantBeRegenerated)
  else
  let (checkG, checkO) := g.preBatchDestroyCheck o
  if checkG.hasIndestructible checkO then
    g.logMsg s!"{g.name o} is indestructible and isn't destroyed"
  else
    g.destroyPermanentReplace (g.battlefield.size + 1) checkG checkO o
      cause preBattlefield reason cantBeRegenerated
      (simultaneousIds := simultaneousIds)
      (simultaneousCantBeRegenerated := cantBeRegenerated)

/-- Empty unspent mana from every living player's mana pool at step/phase end (CR 106.4 / 500.4).
Pass `endingCombat := true` when a combat phase or turn ends early (CR 725.1 / 725.2) so
firebending combat-retained mana also empties. -/
def emptyManaPools (g : Game) (endingCombat : Bool := false) : Game :=
  if !g.players.any (fun pl => g.stillInGame pl.id && !pl.manaPool.isEmpty) then g
  else
    let inCombatBeforeEnd : Bool :=
      !endingCombat &&
        (g.step == .beginningOfCombat || g.step == .declareAttackers ||
         g.step == .declareBlockers || g.step == .combatDamage)
    let survives (u : ManaUnit) : Bool :=
      (u.keepUntilEndOfTurn && g.step != .cleanup) ||
      (u.keepUntilEndOfCombat && inCombatBeforeEnd)
    let cause := some (EventCause.turnBased .emptyManaPools)
    g.withBatch cause fun g =>
      Id.run do
        let mut g := g
        for pl in g.players do
          if g.stillInGame pl.id && !pl.manaPool.isEmpty then
            let keptByRule (m : ManaType) : Bool :=
              g.activeEffects.any fun (_, s) =>
                match s with
                | .playerRule q (.dontLoseUnspentMana col?) d =>
                  q == pl.id && g.durationActive d &&
                    match col? with
                    | none => true
                    | some c => m == .colored c
                | _ => false
            let keptByStatic (m : ManaType) : Bool :=
              g.battlefield.any fun o =>
                let srcCtrl := (g.controllerOf o).getD o.owner
                g.stillInGame srcCtrl &&
                  let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
                  (g.staticAbilities o).any fun ab =>
                    ab.anyRule fun cond? r =>
                      cond?.all (EvalExpr.evalCondition g env) &&
                        match r with
                        | .player (.dontLoseUnspentMana who col?) =>
                          EvalExpr.matchesPlayerFilter g env who pl.id &&
                            match col? with
                            | none => true
                            | some c => m == .colored c
                        | _ => false
            let mut convertColor? : Option Color := none
            let mut colorless : Bool := false
            for o in g.battlefield do
              let srcCtrl := (g.controllerOf o).getD o.owner
              if g.stillInGame srcCtrl then
                let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
                for ab in g.staticAbilities o do
                  if let .replacement cond? spec := ab then
                    if cond?.all (EvalExpr.evalCondition g env) then
                      for sp in spec.flatten do
                        match sp with
                        | .unspentManaBecomesColorless who col? =>
                          if EvalExpr.matchesPlayerFilter g env who pl.id then
                            match col? with
                            | some c => convertColor? := some c
                            | none => colorless := true
                        | _ => pure ()
            let units := pl.manaPool.toUnits.filter (fun u => !survives u && !keptByRule u.mana && !keptByStatic u.mana)
            if units.isEmpty then pure ()
            else if let some col := convertColor? then
              g := g.record (GameEvent.manaEmptied g.turnNumber pl.id units false (cause := cause) (keptColor? := some col))
              g := g.logMsg s!"{pl.name}'s unspent mana becomes {col.englishName.toLower}"
            else if colorless then
              g := g.record (GameEvent.manaEmptied g.turnNumber pl.id units true (cause := cause))
              g := g.logMsg s!"{pl.name}'s unspent mana becomes colorless"
            else
              g := g.logMsg s!"{pl.name} empties mana pool ({pl.manaPool})"
              g := g.record (GameEvent.manaEmptied g.turnNumber pl.id units false (cause := cause))
        return g

/-- Run one CR 616.1 replacement step for untapping `o` (CR 122.1d: "If a
permanent with a stun counter on it would become untapped, instead remove a
stun counter from it"). When multiple `.stunCounterUntap` effects apply, returns
`choice? = some (chooser, choices)` so the controller/affected player chooses. -/
def replaceUntap (g : Game) (o : GameObject)
    (cause : Option EventCause := none) :
    Bool × Array ReplacementId × Option EventCause × Option (PlayerId × Array ReplacementId) :=
  let untap := GameEvent.untapped g.turnNumber (g.snapshot o)
    (cause := g.resolveOptionalCause cause (fallbackCtrl := g.controllerOf o)
      (defaultCause := .turnBased .untapAll))
  if !o.status.tapped || !untap.watches .wouldUntap then
    (false, #[], cause, none)
  else
    let ctrl := g.controllerOf o
    let affected := ctrl.getD o.owner
    let specs : Array ReplacementSpec := Id.run do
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
              if tid == o.id && o.status.stun > 0 then
                s := s.push { spec with affectedPlayer := affected }
            | _ => pure ()
        | _ => pure ()
      return s
    let pairs := specs.map fun s => ((ReplacementOrPrevention.replacement s).toCandidate, ())
    let res :=
      g.runReplacementLoopPure (false, cause)
        (fun _ => pairs)
        (fun _ chosen _ =>
          (true, g.wrapReplacedCause chosen.id cause ctrl (defaultCause := .turnBased .untapAll)))
        (maxSteps := 1)
    (res.state.1, res.applied, res.state.2, res.choice?)

/-- Untap `o` on the battlefield, running `replaceUntap` and pausing on
`Pending.chooseReplacement` (`WorkStep.untapPermanent`) if multiple
CR 616.1 untap replacements compete (CR 122.1d / 616.1). -/
def untapPermanent (g : Game) (o : GameObject)
    (duringUntapStep : Bool := false) (logUntap : Bool := true)
    (cause : Option EventCause := none) : Game :=
  if g.sbaPaused then
    g.chainWork (.untapPermanent o.id duringUntapStep logUntap cause)
  else if !o.isOnBattlefield || !o.status.tapped || g.hostCantBecomeUntapped o then g
  else
    let defaultCause : EventCause :=
      if duringUntapStep then cause.getD (.turnBased .untapAll)
      else g.resolveOptionalCause cause (fallbackCtrl := g.controllerOf o)
        (defaultCause := .turnBased .untapAll)
    let untap := GameEvent.untapped g.turnNumber (g.snapshot o)
      (cause := defaultCause)
    if !untap.watches .wouldUntap then g
    else
      let (stunned, applied, cause', choice?) := g.replaceUntap o (cause := some defaultCause)
      match choice? with
      | some (chooser, choices) =>
        g.promptChooseReplacement chooser choices
          (.untapPermanent o.id duringUntapStep logUntap (some defaultCause))
      | none =>
        let g := g.consumeReplacementOrder applied
        if stunned then
          let oName := g.name o
          if g.cantRemoveCounterFrom o .stun then
            g.logMsg s!"{oName}'s stun counter can't be removed; it remains tapped"
          else
            let ctrl := g.controllerOf o
            let g := g.recordRemoveCounters o.id .stun 1 (byPlayer := ctrl) (noActor := ctrl.isNone)
              (cause := some (cause'.getD defaultCause))
            g.logMsg s!"A stun counter is removed from {oName} instead of untapping it (CR 122.1d)"
        else
          let preUntap := g
          let g := g.record untap
          let g := g.expireWhileTappedEffects o.id (cause := some defaultCause) (preState? := some preUntap)
          if logUntap then g.logMsg s!"{g.name o} untaps" else g

/-- Untap each permanent in `ids` sequentially inside an open or standalone
batch, pausing on `Pending.chooseReplacement` or `sbaPaused` when stun-counter
replacements tie or remove a counter-dependent effect. -/
def untapPermanentsLoop (g : Game) (ids : Array ObjectId)
    (cause : Option EventCause := none)
    (logged : Bool := false) (sourceId : Option ObjectId := none) : Game := Id.run do
  if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
    return g.chainWork
      (.untapPermanentsLoop ids cause logged sourceId)
  let mut g := g
  for h : i in [0:ids.size] do
    let id := ids[i]'h.upper
    match g.findObject? id with
    | some o =>
      if o.isOnBattlefield then
        if logged then
          if g.hostCantBecomeUntapped o then
            g := g.logMsg s!"{g.name o} can't become untapped"
          else if !o.status.tapped then
            g := g.logMsg s!"{g.name o} is already untapped"
          else
            let baseCause :=
              cause.getD (g.resolveOptionalCause none (fallbackSrc := sourceId)
                (fallbackCtrl := g.controllerOf o) (defaultCause := .turnBased .untapAll))
            g := g.untapPermanent o (cause := some baseCause)
        else
          g := g.untapPermanent o (cause := cause)
        if g.sbaPaused then
          let rem := ids.extract (i + 1) ids.size
          g := g.chainWork
            (.untapPermanentsLoop rem cause logged sourceId)
          return g
    | none => pure ()
  return g

end Game
end Mtg.Engine
