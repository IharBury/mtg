import Mtg.Engine.Game.Layers.Full

/-!
# Trigger Matching, Batch Lifecycle, Event Recording, and Replay (CR 603 / 610)

Pattern-driven two-pass trigger matching (`matchTriggers`), atomic batch
management (`withBatchCore`, `closeBatch`), event recording and deterministic
replay (`record`, `change`, `replayEvents`), and combat/continuation helpers.
-/

namespace Mtg.Engine
namespace Game

/-- Extra times a trigger of `source` fires from Bifur / Chief / Wizard's Staff /
Dr. Beverly Crusher statics (CR 603.2d). Each such ability adds its extra count; they stack. -/
def extraTriggerCopies (g : Game) (controller : PlayerId) (source : GameObject)
    (causeEv? : Option GameEvent := none) : Nat :=
  if !source.isOnBattlefield then 0
  else
  let story :=
    (g.player controller).enduringStory ||
      (g.controlsStoried controller && g.storiedPermanentCount controller >= 3)
  (g.permanentsOf controller).foldl (fun acc o =>
    (g.staticAbilities o).foldl (fun acc ab =>
      match ab with
      | .ruleModifying cond? rule =>
        let condOk :=
          match cond? with
          | none => true
          | some c =>
            if c == StaticAbility.condEnduringStory then story
            else g.evalStaticCondFull o controller c
        if condOk then
          rule.flatten.foldl (fun a r =>
            match r with
            | .trigger (.extraTrigger sc extra evPat?) =>
              let evOk :=
                match evPat?, causeEv? with
                | none, _ => true
                | some _, none => false
                | some pat, some ev =>
                  match pat, ev.change with
                  | .gainedLife minAmt, .rules (.life (.gained _ amt)) => amt ≥ minAmt
                  | .lostLife minAmt, .rules (.life (.lost _ amt _ _)) => amt ≥ minAmt
                  | .permanentEntered pred, .rules (.zone (.moved _ after fromZ .battlefield ..)) =>
                    fromZ != .battlefield && !after.phasedOut &&
                      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject after) pred
                  | .permanentEntered pred, .rules (.zone (.created obj _)) =>
                    obj.zone == .battlefield && !obj.phasedOut &&
                      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject obj) pred
                  | .permanentDied pred _, .rules (.zone (.moved before _ .battlefield (.graveyard _) ..)) =>
                    !before.phasedOut &&
                      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject before) pred
                  | .permanentLeftBattlefield pred, .rules (.zone (.moved before _ .battlefield toZ ..)) =>
                    toZ != .battlefield && !before.phasedOut &&
                      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject before) pred
                  | .permanentReturnedToHand pred, .rules (.zone (.moved before _ .battlefield (.hand _) ..)) =>
                    !before.phasedOut &&
                      g.evalStaticPredFull o controller (lkiEventObjectAsGameObject before) pred
                  | .castSpell pred, .rules (.cast (.spellCast eo _ _)) =>
                    g.evalStaticPredFull o controller (lkiEventObjectAsGameObject eo) pred
                  | .drewCard _, .rules (.zone (.moved _ _ (.library _) (.hand _) (.draw _) ..)) => true
                  | .discardedCard pred, .rules (.zone (.moved before _ (.hand _) _ .discard ..)) =>
                    g.evalStaticPredFull o controller (lkiEventObjectAsGameObject before) pred
                  | .milledCard _, .rules (.zone (.moved _ _ (.library _) _ .mill ..)) => true
                  | .proliferated, .rules (.player (.proliferated ..)) => true
                  | .facedDilemma _, .rules (.player (.facedDilemma _)) => true
                  | .attackedWith pred _, .rules (.combat (.attackersDeclared _ decls)) =>
                    decls.any (fun (eo, _) => g.evalStaticPredFull o controller (lkiEventObjectAsGameObject eo) pred)
                  | .dealtDamage combatOnly noncombatOnly, .rules (.damage (.dealt pkts)) =>
                    pkts.any (fun pkt => pkt.amount > 0 && (!combatOnly || pkt.combat) && (!noncombatOnly || !pkt.combat))
                  | _, _ => false
              if evOk && g.matchesStaticScopeFull o controller source sc then a + extra else a
            | _ => a) acc
        else acc
      | _ => acc) acc) 0
  + g.activeEffects.foldl (fun acc (_, eff) =>
      match eff with
      | .gameRule (.extraTrigger oid extra) d =>
        if oid == source.id && g.durationActive d then acc + extra else acc
      | _ => acc) 0

/-- Append waiting-trigger snapshots, skipping any controller who has already
lost or left the game (CR 800.4d). -/
def enqueueWaitingTriggers (g : Game) (wts : Array WaitingTrigger) : Game :=
  let wts := wts.filter (fun wt => g.stillInGame wt.controller)
  if wts.isEmpty then g
  else
    let e := GameEvent.engine g.turnNumber (.enqueueWaitingTriggers wts)
    (g.pushEvent e).applyEngineChange (.enqueueWaitingTriggers wts)

/-- Karn, Argent Defender: an artifact or creature entering doesn't cause
abilities to trigger (CR 603.2 / 101.2; rulings 891–893). -/
def eventSuppressedByKarn (g : Game) (e : GameEvent) : Bool :=
  let enteringObj? : Option EventObject :=
    match e.change with
    | .rules (.zone (.moved _ after fromZone .battlefield ..)) =>
      if fromZone != .battlefield && !after.phasedOut then some after else none
    | .rules (.zone (.created obj _)) =>
      if obj.zone == .battlefield && !obj.phasedOut then some obj else none
    | _ => none
  match enteringObj? with
  | none => false
  | some eo =>
    let eoObj := damageSourceObjectFromLki eo
    g.battlefield.any fun src =>
      let srcCtrl := g.controllerOf src |>.getD src.owner
      (g.staticAbilities src).any fun ab =>
        ab.anyRule fun cond? r =>
          cond?.all (fun c => g.evalStaticCondFull src srcCtrl c) &&
            match r with
            | .trigger (.suppressEnteringTriggers sc) =>
              g.evalStaticPredFull src srcCtrl eoObj sc.pred
            | _ => false

/-- True when any CR 603.4 intervening `"if"` clause (and optional-once-per-turn
guard) holds for `ab` given `controller`, `source`, and `cause`. -/
def triggerConditionHolds (g : Game) (controller : PlayerId) (ab : TriggeredAbility)
    (cause : Option GameObject := none) (source : Option GameObject := none) : Bool :=
  let optOnceOk :=
    !ab.optionalOnceEachTurn ||
      match source with
      | some s => !g.optionalOnceUsedThisTurn s.id
      | none => true
  let whenOk :=
    ab.pattern.outerWhenConds.all (g.evalTriggerCond controller source cause ·)
  optOnceOk && whenOk &&
    ab.interveningIf?.all (g.evalTriggerCond controller source cause ·)

/-- Cheap event-family bitmask over a committed `batch` so `matchTriggers` skips
non-matching `TriggerPattern`s in O(1) without running predicate evaluators. -/
private structure BatchEventMask where
  hasZoneEnter : Bool := false
  hasZoneLeave : Bool := false
  hasZoneMove : Bool := false
  hasCreate : Bool := false
  hasSacrifice : Bool := false
  hasDraw : Bool := false
  hasDiscard : Bool := false
  hasCountered : Bool := false
  hasTap : Bool := false
  hasUntap : Bool := false
  hasExert : Bool := false
  hasPhaseOut : Bool := false
  hasUnattach : Bool := false
  hasCounters : Bool := false
  hasControlLost : Bool := false
  hasAttack : Bool := false
  hasBlock : Bool := false
  hasBecameBlocked : Bool := false
  hasDamage : Bool := false
  hasLifeGain : Bool := false
  hasLifeLoss : Bool := false
  hasCast : Bool := false
  hasActivate : Bool := false
  hasTarget : Bool := false
  hasPlayerAction : Bool := false
  hasPlayerLost : Bool := false
  hasStep : Bool := false
  hasStackResolve : Bool := false
  hasTriggered : Bool := false

private def BatchEventMask.ofBatch (batch : Array GameEvent) (hasControlLost : Bool) :
    BatchEventMask :=
  batch.foldl (fun m e =>
    let m := if !e.countersPutInEvent.isEmpty then { m with hasCounters := true } else m
    match e.change with
    | .engine _ => m
    | .rules r =>
      match r with
      | .zone (.created obj _) =>
        if obj.zone == .battlefield && !obj.phasedOut then
          { m with hasZoneEnter := true, hasCreate := true, hasZoneMove := true }
        else m
      | .zone (.moved before _ fromZ toZ verb _ _ _) =>
        let isEnter := fromZ != .battlefield && toZ == .battlefield
        let isLeave := fromZ == .battlefield && toZ != .battlefield && !before.phasedOut
        let isSac := isLeave && verb == .sacrifice
        let isDraw := match fromZ, toZ, verb with | .library _, .hand _, .draw _ _ => true | _, _, _ => false
        let isDisc := match fromZ, verb with | .hand p, .discard => toZ != .hand p | _, _ => false
        let isCtr := fromZ == .stack && verb == .counter
        { m with
          hasZoneMove := true
          hasZoneEnter := m.hasZoneEnter || isEnter
          hasZoneLeave := m.hasZoneLeave || isLeave
          hasSacrifice := m.hasSacrifice || isSac
          hasDraw := m.hasDraw || isDraw
          hasDiscard := m.hasDiscard || isDisc
          hasCountered := m.hasCountered || isCtr }
      | .zone (.ceasedToExist snap) =>
        if snap.zone == .battlefield && !snap.phasedOut then
          { m with hasZoneLeave := true, hasZoneMove := true }
        else m
      | .permanent (.tapped _ _) => { m with hasTap := true }
      | .permanent (.untapped _) => { m with hasUntap := true }
      | .permanent (.exerted _ _) => { m with hasExert := true }
      | .permanent (.phasedOut _ _) => { m with hasPhaseOut := true }
      | .permanent (.unattached _ _) => { m with hasUnattach := true }
      | .permanent (.counters ..) => { m with hasCounters := true }
      | .permanent _ => m
      | .combat (.attackersDeclared _ _) => { m with hasAttack := true }
      | .combat (.blockersDeclared _ _) => { m with hasBlock := true }
      | .combat (.becameBlocked _ _) => { m with hasBecameBlocked := true }
      | .combat _ => m
      | .damage (.dealt _) => { m with hasDamage := true }
      | .damage _ => m
      | .life (.gained _ _) => { m with hasLifeGain := true }
      | .life (.lost _ _ _ _) => { m with hasLifeLoss := true }
      | .cast (.spellCast _ _ _) => { m with hasCast := true, hasTarget := true }
      | .cast (.abilityActivated _ _ _ _) => { m with hasActivate := true, hasTarget := true }
      | .cast (.targeted _ _ _ _) => { m with hasTarget := true }
      | .cast _ => m
      | .player (.lost _ _) => { m with hasPlayerLost := true, hasPlayerAction := true }
      | .player (.scried ..) | .player (.surveilled ..) | .player (.proliferated ..)
      | .player (.ringTempted ..) | .player (.manaAdded ..) | .player (.facedDilemma ..) => { m with hasPlayerAction := true }
      | .player _ => m
      | .turn (.stepBegan _ _) => { m with hasStep := true }
      | .turn _ => m
      | .stackObject (.resolved ..) => { m with hasStackResolve := true }
      | .stackObject _ => m
      | .triggerQueue (.triggered ..) => { m with hasTriggered := true }
      | .triggerQueue _ => m
      | .continuousEffect _ | .delayedTrigger _ => m)
    { hasControlLost := hasControlLost }

private def patternCouldMatchMask (m : BatchEventMask) : TriggerPattern → Bool
  | .zoneChange _ fromZ toZ _ _ =>
    if !fromZ.isBattlefieldOnly && toZ.isBattlefieldOnly then m.hasZoneEnter
    else if fromZ.isBattlefieldOnly && !toZ.isBattlefieldOnly then m.hasZoneLeave
    else m.hasZoneMove
  | .createTokens .. => m.hasCreate
  | .sacrifice .. => m.hasSacrifice
  | .drawCard .. => m.hasDraw
  | .discard .. => m.hasDiscard
  | .becomesTapped .. => m.hasTap
  | .becomesUntapped .. => m.hasUntap
  | .exerts .. => m.hasExert
  | .phasesOut .. => m.hasPhaseOut
  | .becomesUnattached .. => m.hasUnattach
  | .controlLost .. => m.hasControlLost
  | .putCounters .. => m.hasCounters
  | .attacks .. => m.hasAttack
  | .blocks .. => m.hasBlock
  | .becomesBlocked .. => m.hasBecameBlocked
  | .damageDealt .. => m.hasDamage
  | .gainLife .. => m.hasLifeGain
  | .loseLife .. => m.hasLifeLoss
  | .castSpell .. => m.hasCast
  | .activateAbility .. => m.hasActivate
  | .becomesTarget .. => m.hasTarget
  | .spellCountered .. => m.hasCountered
  | .playerAction _ .losesGame => m.hasPlayerLost
  | .playerAction .. => m.hasPlayerAction
  | .stepBegins .. => m.hasStep
  | .stackObjectResolves .. => m.hasStackResolve
  | .abilityTriggers .. => m.hasTriggered
  | .whenCond inner _ => patternCouldMatchMask m inner
  | .or a b => patternCouldMatchMask m a || patternCouldMatchMask m b

/-- Matched trigger occurrence payload before `BatchGrouping` aggregation. -/
private structure TriggerMatchPayload where
  eventIdx : Nat := 0
  cause : Option GameObject := none
  causeIds : Array ObjectId := #[]
  causeController : Option PlayerId := none
  lastKnownPower : Option Int := none
  lastKnownToughness : Option Int := none
  eventCause : Option EventCause := none
  overrideAbility : Option TriggeredAbility := none
  groupPlayer? : Option PlayerId := none
  groupSourceId? : Option ObjectId := none
deriving Inhabited

private def isFullEventSnapshot (eo : EventObject) : Bool :=
  !eo.types.isEmpty || eo.printed.isSome || eo.copiable.isSome || !eo.name.isEmpty

private def findTriggerEventObj (board : Game) (eo : EventObject) : GameObject :=
  match eo.id.bind board.findObject? with
  | some o =>
    if isFullEventSnapshot eo &&
        ((!eo.phasedOut && o.zone == .battlefield && o.status.phasedOut) ||
          (eo.zone == .battlefield && !eo.phasedOut && !o.isOnBattlefield)) then
      damageSourceObjectFromLki eo
    else o
  | none => damageSourceObjectFromLki eo

private def resolveTriggerDamageSrc (pre : GameSnapshot) (post : Game) (eo : EventObject) : GameObject :=
  let filterLive (o : GameObject) : Bool :=
    !(o.zone == .battlefield && o.status.phasedOut && !eo.phasedOut)
  let postSrc? := (eo.id.bind post.findObject?).filter filterLive
  let preSrc? := (eo.id.bind pre.findObject?).filter filterLive
  match postSrc? with
  | some so =>
    if eo.zone == Zone.battlefield && !eo.phasedOut &&
        !so.isOnBattlefield && isFullEventSnapshot eo then
      damageSourceObjectFromLki eo
    else so
  | none =>
    if isFullEventSnapshot eo && eo.id.isSome then
      damageSourceObjectFromLki eo
    else preSrc?.getD (findTriggerEventObj post eo)

private def zoneEndpointMatches (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (spec : ZoneEndpointSpec) (z : Zone) (matchCtx? : Option TriggerMatchCtx := none) : Bool :=
  let (zk, owner?) : ZoneKind × Option PlayerId :=
    match z with
    | .library p => (.library, some p)
    | .hand p => (.hand, some p)
    | .battlefield => (.battlefield, none)
    | .graveyard p => (.graveyard, some p)
    | .stack => (.stack, none)
    | .exile => (.exile, none)
    | .command => (.command, none)
    | .ante => (.ante, none)
    | .outside p => (.outside, some p)
  match spec with
  | .any => true
  | .notIn forbidden => zk != forbidden
  | .inZones zs =>
    zs.zones.contains zk &&
      match zs.owner with
      | .any => true
      | .matching pf => owner?.any (board.matchTriggerPlayerFilter src srcCtrl pf · (matchCtx? := matchCtx?))
      | .ofPlayer pe =>
        let ps := board.evalTriggerPlayerExpr src srcCtrl pe (matchCtx? := matchCtx?)
        owner?.any ps.contains

private def uniquePermTargetsOn (board : Game) (targets : Array Target) : Array GameObject :=
  Id.run do
    let mut seen : Array ObjectId := #[]
    let mut out : Array GameObject := #[]
    for t in targets do
      match t with
      | .permanent id =>
        if !seen.contains id then
          seen := seen.push id
          match board.findObject? id with
          | some o => if o.isOnBattlefield then out := out.push o
          | none => pure ()
      | _ => pure ()
    return out

private def targetMatchesRecipient (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (t : Target) (rf : RecipientFilter) (matchCtx? : Option TriggerMatchCtx := none) : Bool :=
  match rf with
  | .any =>
    match t with
    | .player p => board.stillInGame p
    | .permanent id => (board.findObject? id).any (·.isOnBattlefield)
    | .card _ => false
  | .player pf =>
    match t with
    | .player p => board.stillInGame p && board.matchTriggerPlayerFilter src srcCtrl pf p (matchCtx? := matchCtx?)
    | _ => false
  | .object f =>
    match t with
    | .permanent id =>
      (board.findObject? id).any fun o =>
        o.isOnBattlefield && board.evalTriggerPred src srcCtrl o f.pred (matchCtx? := matchCtx?)
    | _ => false
  | .playerOrObject pf f =>
    match t with
    | .player p => board.stillInGame p && board.matchTriggerPlayerFilter src srcCtrl pf p (matchCtx? := matchCtx?)
    | .permanent id =>
      (board.findObject? id).any fun o =>
        o.isOnBattlefield && board.evalTriggerPred src srcCtrl o f.pred (matchCtx? := matchCtx?)
    | _ => false

/-- Collapse raw per-occurrence `TriggerMatchPayload`s according to CR 603.2c / 700.1
`BatchGrouping` semantics. -/
private def applyBatchGrouping (grouping : BatchGrouping) (hits : Array TriggerMatchPayload) :
    Array TriggerMatchPayload :=
  if hits.isEmpty then #[]
  else
    let mergeIds (xs : Array TriggerMatchPayload) : Array ObjectId :=
      xs.foldl (fun acc p =>
        let acc := match p.cause with
          | some o => if acc.contains o.id then acc else acc.push o.id
          | none => acc
        p.causeIds.foldl (fun a id => if a.contains id then a else a.push id) acc) #[]
    match grouping with
    | .perOccurrence | .counterThreshold .. => hits
    | .oncePerBatch =>
      let first := hits[0]!
      #[{ first with causeIds := if first.causeIds.isEmpty then #[] else mergeIds hits }]
    | .perPlayerInBatch =>
      Id.run do
        let mut seen : Array PlayerId := #[]
        let mut out : Array TriggerMatchPayload := #[]
        for h in hits do
          match h.groupPlayer?.orElse (fun _ => h.causeController) with
          | some pid =>
            if !seen.contains pid then
              seen := seen.push pid
              let group := hits.filter (fun x => x.groupPlayer?.orElse (fun _ => x.causeController) == some pid)
              let merged := if h.causeIds.isEmpty then #[] else mergeIds group
              out := out.push { h with causeIds := merged }
          | none =>
            out := out.push h
        return out
    | .perSourceInBatch =>
      Id.run do
        let mut seen : Array ObjectId := #[]
        let mut out : Array TriggerMatchPayload := #[]
        for h in hits do
          match h.groupSourceId?.orElse (fun _ => h.cause.map (·.id)) with
          | some sid =>
            if !seen.contains sid then
              seen := seen.push sid
              out := out.push h
          | none =>
            out := out.push h
        return out

/-- Pattern family 1: zone changes, token creation, sacrifice, draw, discard/cycle,
and spell countered (CR 603.6a/c / 603.10a,e / 701.6 / 701.9 / 701.21 / 702.29a). -/
@[noinline] private def matchZoneAndResourcePattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (pat : TriggerPattern) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx := none) :
    Array TriggerMatchPayload := Id.run do
  let mut hits : Array TriggerMatchPayload := #[]
  for eIdx in [0:batch.size] do
    let e := batch[eIdx]!
    match pat, e.change with
    | .zoneChange subj fromZ toZ verb? actor?, .rules (.zone (.created obj ctrl)) =>
      if obj.zone == .battlefield && !obj.phasedOut && !post.eventSuppressedByKarn e then
        let enterCtrl := obj.controller.getD ctrl
        let zOk :=
          zoneEndpointMatches board src srcCtrl fromZ (.outside ctrl) matchCtx? &&
            zoneEndpointMatches board src srcCtrl toZ .battlefield matchCtx?
        let verbOk := verb?.isNone
        let actorOk := actor?.all (board.matchTriggerPlayerFilter src srcCtrl · ctrl (matchCtx? := matchCtx?))
        if zOk && verbOk && actorOk then
          let entered := findTriggerEventObj board { obj with controller := some enterCtrl }
          if board.evalTriggerPred src srcCtrl entered subj (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some entered, causeController := some enterCtrl,
              groupPlayer? := some enterCtrl, groupSourceId? := some entered.id }
    | .zoneChange subj fromZ toZ verb? actor?,
        .rules (.zone (.moved before after evFrom evTo evVerb evActor _ _)) =>
      let isEnter := evFrom != .battlefield && evTo == .battlefield
      let isLeaveBf := evFrom == .battlefield && evTo != .battlefield
      let suppressed := isEnter && (after.phasedOut || post.eventSuppressedByKarn e)
      let phasedLeave := isLeaveBf && before.phasedOut
      if !suppressed && !phasedLeave then
        let zOk :=
          zoneEndpointMatches board src srcCtrl fromZ evFrom matchCtx? &&
            zoneEndpointMatches board src srcCtrl toZ evTo matchCtx?
        let verbOk := verb?.all (· == evVerb)
        let actorOk := actor?.all (fun pf => evActor.any (board.matchTriggerPlayerFilter src srcCtrl pf · (matchCtx? := matchCtx?)))
        if zOk && verbOk && actorOk then
          let subjObj :=
            if pat.usesLookBack then findTriggerEventObj pre before
            else if isEnter then findTriggerEventObj post after
            else findTriggerEventObj board after
          let subjCtrl :=
            if pat.usesLookBack then
              (before.controller.orElse (fun _ => pre.controllerOf subjObj)).getD before.owner
            else
              (after.controller.orElse (fun _ => board.controllerOf subjObj)).getD after.owner
          if board.evalTriggerPred src srcCtrl subjObj subj (matchCtx? := matchCtx?) then
            let lkp := if isLeaveBf then some (pre.snapshotPower subjObj) else none
            hits := hits.push {
              eventIdx := eIdx, cause := some subjObj, causeController := some subjCtrl,
              lastKnownPower := lkp, groupPlayer? := some subjCtrl,
              groupSourceId? := some subjObj.id }
    | .zoneChange subj fromZ toZ none none, .rules (.zone (.ceasedToExist snap)) =>
      if snap.zone == .battlefield && !snap.phasedOut then
        let zOk :=
          zoneEndpointMatches board src srcCtrl fromZ .battlefield matchCtx? &&
            zoneEndpointMatches board src srcCtrl toZ (.outside snap.owner) matchCtx?
        if zOk then
          let beforeObj := findTriggerEventObj pre snap
          let ctrl := (snap.controller.orElse (fun _ => pre.controllerOf beforeObj)).getD snap.owner
          if board.evalTriggerPred src srcCtrl beforeObj subj (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some beforeObj, causeController := some ctrl,
              lastKnownPower := some (pre.snapshotPower beforeObj),
              groupPlayer? := some ctrl, groupSourceId? := some beforeObj.id }
    | .createTokens who tokenPred, .rules (.zone (.created obj ctrl)) =>
      if obj.zone == .battlefield && !obj.phasedOut && obj.token then
        let enterCtrl := obj.controller.getD ctrl
        let entered := findTriggerEventObj post { obj with controller := some enterCtrl }
        -- CR 111.2 / 701.7a: `who` is the player who created the token (`ctrl`),
        -- even if the token enters under another player's control (`enterCtrl`).
        if post.matchTriggerPlayerFilter src srcCtrl who ctrl (matchCtx? := matchCtx?) &&
            post.evalTriggerPred src srcCtrl entered tokenPred (matchCtx? := matchCtx?) then
          hits := hits.push {
            eventIdx := eIdx, cause := some entered, causeController := some ctrl,
            groupPlayer? := some ctrl, groupSourceId? := some entered.id }
    | .sacrifice who subj,
        .rules (.zone (.moved before _ .battlefield toZ .sacrifice actor _ _)) =>
      if toZ != .battlefield && !before.phasedOut then
        let beforeObj := findTriggerEventObj pre before
        let sacPlayer := actor.getD ((before.controller.orElse (fun _ => pre.controllerOf beforeObj)).getD before.owner)
        if pre.matchTriggerPlayerFilter src srcCtrl who sacPlayer (matchCtx? := matchCtx?) &&
            pre.evalTriggerPred src srcCtrl beforeObj subj (matchCtx? := matchCtx?) then
          hits := hits.push {
            eventIdx := eIdx, cause := some beforeObj, causeController := some sacPlayer,
            lastKnownPower := some (pre.snapshotPower beforeObj),
            groupPlayer? := some sacPlayer, groupSourceId? := some beforeObj.id }
    | .drawCard who exceptFirstDrawStep,
        .rules (.zone (.moved _ _ (.library libP) (.hand handP) (.draw drawIdx inDrawStep) _ _ _)) =>
      if libP == handP && (post.player handP).keptOpeningHand &&
          post.matchTriggerPlayerFilter src srcCtrl who handP (matchCtx? := matchCtx?) &&
          (!exceptFirstDrawStep || !(inDrawStep && drawIdx == 1)) then
        let nthOk :=
          match limit with
          | .nthEachTurn n => drawIdx == n
          | _ => true
        if nthOk then
          hits := hits.push {
            eventIdx := eIdx, causeController := some handP, groupPlayer? := some handP }
    | .discard who cardPred mustBeCycle,
        .rules (.zone (.moved _ after (.hand handP) toZ .discard _ _ _)) =>
      if toZ != .hand handP && post.matchTriggerPlayerFilter src srcCtrl who handP (matchCtx? := matchCtx?) then
        let cycleOk :=
          !mustBeCycle ||
            (match e.cause? with | some (.costPayment .cycle _ _) => true | _ => false)
        if cycleOk then
          let afterObj := findTriggerEventObj post after
          if post.evalTriggerPred src srcCtrl afterObj cardPred (matchCtx? := matchCtx?) then
            let lkp :=
              if mustBeCycle then
                ((post.proposedSpell.bind (fun prop => post.chosenXOf? prop.spellId)).orElse
                  (fun _ => post.chosenXOf? afterObj.id)).map Int.ofNat
              else none
            let isBatchDiscard :=
              !mustBeCycle && (grouping == .perPlayerInBatch || grouping == .oncePerBatch)
            hits := hits.push {
              eventIdx := eIdx,
              cause := if isBatchDiscard then none else some afterObj,
              causeController := if isBatchDiscard then none else some handP,
              lastKnownPower := lkp, groupPlayer? := some handP,
              groupSourceId? := some afterObj.id }
    | .spellCountered spellPred,
        .rules (.zone (.moved before _ .stack toZ .counter _ _ _)) =>
      if toZ != .stack then
        let beforeObj := findTriggerEventObj pre before
        if pre.evalTriggerPred src srcCtrl beforeObj spellPred (matchCtx? := matchCtx?) then
          hits := hits.push {
            eventIdx := eIdx, cause := some beforeObj,
            causeController := before.controller.orElse (fun _ => pre.controllerOf beforeObj),
            groupSourceId? := some beforeObj.id }
    | _, _ => pure ()
  return hits

/-- Pattern family 2: permanent state changes — tap/untap, phase-out, unattach,
control-lost, and counter placement including Saga chapters and plan thresholds
(CR 122.6 / 603.2e / 603.10b–d / 715.2b). -/
@[noinline] private def matchPermanentStatePattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (pat : TriggerPattern)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) : Array TriggerMatchPayload := Id.run do
  let mut hits : Array TriggerMatchPayload := #[]
  match pat with
  | .controlLost subj formerCtrl =>
    for (o, oldCtrl) in controlLostList do
      if pre.matchTriggerPlayerFilter src srcCtrl formerCtrl oldCtrl (matchCtx? := matchCtx?) &&
          pre.evalTriggerPred src srcCtrl o subj (matchCtx? := matchCtx?) then
        hits := hits.push {
          -- Non-colliding synthetic occurrence id above all real batch indices `[0..batch.size-1]`
          -- so `.or` disjuncts never collide with batch event 0 while two `.controlLost`
          -- disjuncts matching the same permanent still deduplicate under CR 603.2c.
          eventIdx := batch.size + o.id.raw, cause := some o, causeController := some oldCtrl,
          groupPlayer? := some oldCtrl, groupSourceId? := some o.id }
    return hits
  | _ => pure ()
  let mut tappedBeforeThisIdx : Array ObjectId := #[]
  for eIdx in [0:batch.size] do
    let e := batch[eIdx]!
    match pat with
    | .putCounters putter? kind? subj =>
      let isZoneArrival : Bool :=
        match e.change with
        | .rules (.zone (.moved _ after fromZone .battlefield ..)) =>
          fromZone != .battlefield && !after.phasedOut
        | .rules (.zone (.created obj _)) => obj.zone == .battlefield && !obj.phasedOut
        | _ => false
      for (eo, kind, n, actor?) in e.countersPutInEvent do
        if n > 0 then
          match ab.grouping with
          | .counterThreshold targetKind chapters =>
            if kind == targetKind && !src.status.faceDown then
              let counterObj? : Option GameObject :=
                match (eo.id.bind post.findObject?).filter (·.isOnBattlefield) with
                | some postObj => if !postObj.status.faceDown then some postObj else none
                | none =>
                  if eo.zone == .battlefield && !eo.phasedOut && !eo.faceDown && isFullEventSnapshot eo then
                    some (damageSourceObjectFromLki eo)
                  else none
              match counterObj? with
              | some postObj =>
                if post.evalTriggerPred src srcCtrl postObj subj (matchCtx? := matchCtx?) then
                  let prevCnt := if isZoneArrival then 0 else eo.counters.count targetKind
                  let newCnt := prevCnt + n
                  for ch in chapters do
                    if prevCnt < ch && ch ≤ newCnt then
                      let abForCh : TriggeredAbility :=
                        if targetKind == .lore then
                          { ab with grouping := .counterThreshold .lore #[ch] }
                        else ab
                      hits := hits.push {
                        eventIdx := eIdx, cause := some postObj,
                        overrideAbility := some abForCh,
                        groupSourceId? := some postObj.id }
              | none => pure ()
          | _ =>
            let kindOk := kind?.all (· == kind)
            let putterOk :=
              putter?.all fun pf =>
                actor?.any (post.matchTriggerPlayerFilter src srcCtrl pf · (matchCtx? := matchCtx?))
            if kindOk && putterOk then
              let targetObj :=
                match (eo.id.bind post.findObject?).filter (·.isOnBattlefield) with
                | some live => live
                | none => damageSourceObjectFromLki eo
              if post.evalTriggerPred src srcCtrl targetObj subj (matchCtx? := matchCtx?) then
                hits := hits.push {
                  eventIdx := eIdx, cause := some targetObj,
                  causeController := actor?.orElse (fun _ => eo.controller),
                  groupPlayer? := actor?, groupSourceId? := some targetObj.id }
    | _ =>
      match pat, e.change with
      | .becomesTapped subj onlyYourTurn firstTime costKind?, .rules (.permanent (.tapped obj _)) =>
        if !obj.phasedOut then
          let tObj := findTriggerEventObj post obj
          let priorTapped := pre.becameTappedThisTurn tObj.id || tappedBeforeThisIdx.contains tObj.id
          tappedBeforeThisIdx := tappedBeforeThisIdx.push tObj.id
          let turnOk := !onlyYourTurn || board.isOnActiveTeam srcCtrl
          let firstOk := !firstTime || !priorTapped
          let costOk :=
            costKind?.all fun ck =>
              match e.cause? with
              | some (.costPayment k _ _) => k == ck
              | _ => false
          if turnOk && firstOk && costOk && board.evalTriggerPred src srcCtrl tObj subj (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some tObj,
              causeController := (board.controllerOf tObj).orElse (fun _ => obj.controller),
              groupSourceId? := some tObj.id }
      | .becomesUntapped subj, .rules (.permanent (.untapped obj)) =>
        if !obj.phasedOut then
          let uObj := findTriggerEventObj post obj
          if post.evalTriggerPred src srcCtrl uObj subj (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some uObj,
              causeController := (post.controllerOf uObj).orElse (fun _ => obj.controller),
              groupSourceId? := some uObj.id }
      | .exerts subj, .rules (.permanent (.exerted obj actor)) =>
        if !obj.phasedOut && actor == srcCtrl then
          let exObj := findTriggerEventObj post obj
          if post.evalTriggerPred src srcCtrl exObj subj (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some exObj,
              causeController := some actor,
              groupSourceId? := some exObj.id }
      | .phasesOut subj, .rules (.permanent (.phasedOut before _)) =>
        if !before.phasedOut then
          let bObj := findTriggerEventObj pre before
          if pre.evalTriggerPred src srcCtrl bObj subj (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some bObj,
              causeController := (pre.controllerOf bObj).orElse (fun _ => before.controller),
              groupSourceId? := some bObj.id }
      | .becomesUnattached attPred hostPred, .rules (.permanent (.unattached attSnap fromHost)) =>
        let attObj := findTriggerEventObj pre attSnap
        let hostOk :=
          hostPred == .anyObject ||
            (pre.findObject? fromHost).any (pre.evalTriggerPred src srcCtrl · hostPred (matchCtx? := matchCtx?))
        if hostOk && pre.evalTriggerPred src srcCtrl attObj attPred (matchCtx? := matchCtx?) then
          hits := hits.push {
            eventIdx := eIdx, cause := some attObj,
            causeController := (pre.controllerOf attObj).orElse (fun _ => attSnap.controller),
            groupSourceId? := some attObj.id }
      | _, _ => pure ()
  return hits

/-- Whether a triggered ability's intervening-if clause or effect (excluding nested triggered,
delayed, and activated abilities) reads `ValueExpr.eventAmount` (e.g. `"each player mills that
many cards"` on a batched attack trigger), gating whether batch attacker counts populate
`lastKnownPower` instead of overwriting a departed source's last-known power. -/
private def triggerUsesEventAmount (ab : TriggeredAbility) : Bool :=
  let fold : AstFold Bool := {
    expr := {
      shortCircuit := id
      onValueExpr := fun v acc =>
        match v with
        | .eventAmount => true
        | _ => acc
    }
    skipActivated := fun _ => true
    skipTriggered := fun _ => true
    skipDelayed := fun _ => true
  }
  fold.foldOption fold.expr.foldCondition false ab.interveningIf? ||
    fold.foldEffect false ab.effect

/-- Pattern family 3: combat declaration triggers — attacks, blocks, becomes blocked
(CR 508.3 / 509.1 / 509.3c / 603.2c). -/
@[noinline] private def matchCombatPattern (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (grouping : BatchGrouping)
    (pat : TriggerPattern) (countIntoLk : Bool := false)
    (matchCtx? : Option TriggerMatchCtx := none) : Array TriggerMatchPayload := Id.run do
  let mut hits : Array TriggerMatchPayload := #[]
  let attackTargetMatches (tgt : AttackTarget) (tf : AttackTargetFilter) : Bool :=
    match tf, tgt with
    | .any, _ => true
    | .player pf, .player d => post.matchTriggerPlayerFilter src srcCtrl pf d (matchCtx? := matchCtx?)
    | .playerOrPlaneswalker pf, .player d => post.matchTriggerPlayerFilter src srcCtrl pf d (matchCtx? := matchCtx?)
    | .playerOrPlaneswalker pf, .planeswalker pwId =>
      (post.damageSourceById? pwId).any fun pw =>
        (post.controllerOf pw).any (post.matchTriggerPlayerFilter src srcCtrl pf · (matchCtx? := matchCtx?))
    | _, _ => false
  for eIdx in [0:batch.size] do
    let e := batch[eIdx]!
    match pat, e.change with
    | .attacks attPred tgtFilter alone minAtk minTotalPow?,
        .rules (.combat (.attackersDeclared _ decls)) =>
      let allAttacking := post.battlefield.filter (fun o => post.isCreature o && o.status.attacking)
      let matched : Array (GameObject × AttackTarget) :=
        decls.filterMap fun (eo, tgt) =>
          let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
          if post.evalTriggerPred src srcCtrl aObj attPred (matchCtx? := matchCtx?) && attackTargetMatches tgt tgtFilter then
            let aloneOk :=
              if !alone then true
              else
                match tgtFilter, tgt with
                | .player _, .player d =>
                  !decls.any (fun (eo', tgt') => eo'.id != eo.id && tgt' == .player d)
                | .any, _ => decls.size == 1 && allAttacking.size == 1
                | _, _ => false
            if aloneOk then some (aObj, tgt) else none
          else none
      if !matched.isEmpty then
        let totalPowOk :=
          match minTotalPow? with
          | none => true
          | some need =>
            let tot : Int := matched.foldl (fun (acc : Int) (p : GameObject × AttackTarget) =>
              acc + post.snapshotPower p.1) 0
            tot ≥ need
        if totalPowOk then
          if grouping == .perPlayerInBatch then
            let players := matched.foldl (fun (acc : Array PlayerId) (_, tgt) =>
              match tgt with
              | .player d => if acc.contains d then acc else acc.push d
              | _ => acc) #[]
            for d in players do
              let grp := matched.filter (fun (_, tgt) => tgt == .player d)
              if grp.size ≥ minAtk then
                let grpIds := grp.map (·.1.id)
                hits := hits.push {
                  eventIdx := eIdx, cause := grp[0]?.map Prod.fst,
                  causeIds := grpIds, causeController := some d,
                  lastKnownPower := if countIntoLk then some (Int.ofNat grp.size) else none,
                  groupPlayer? := some d }
          else if matched.size ≥ minAtk then
            if grouping == .oncePerBatch then
              let grpIds := matched.map (·.1.id)
              hits := hits.push {
                eventIdx := eIdx, cause := matched[0]?.map Prod.fst, causeIds := grpIds,
                lastKnownPower := if countIntoLk then some (Int.ofNat matched.size) else none }
            else
              for (aObj, tgt) in matched do
                let lkp := if aObj.id == src.id then some (post.snapshotPower aObj) else none
                let lkt := if aObj.id == src.id then some (post.snapshotToughness aObj) else none
                let defP? := match tgt with | .player d => some d | _ => none
                hits := hits.push {
                  eventIdx := eIdx, cause := some aObj, causeController := defP?,
                  lastKnownPower := lkp, lastKnownToughness := lkt,
                  groupSourceId? := some aObj.id }
    | .blocks blockerPred, .rules (.combat (.blockersDeclared _ decls)) =>
      let mut seenBlockers : Array ObjectId := #[]
      for (blockerSnap, _) in decls do
        let b := findTriggerEventObj post blockerSnap
        if !seenBlockers.contains b.id then
          seenBlockers := seenBlockers.push b.id
          if post.evalTriggerPred src srcCtrl b blockerPred (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some b,
              causeController := (post.controllerOf b).orElse (fun _ => blockerSnap.controller),
              groupSourceId? := some b.id }
    | .becomesBlocked attPred, .rules (.combat (.becameBlocked attackerSnap _)) =>
      let a := findTriggerEventObj post attackerSnap
      if post.evalTriggerPred src srcCtrl a attPred (matchCtx? := matchCtx?) then
        hits := hits.push {
          eventIdx := eIdx, cause := some a,
          causeController := (post.controllerOf a).orElse (fun _ => attackerSnap.controller),
          groupSourceId? := some a.id }
    | _, _ => pure ()
  return hits

/-- Pattern family 4: damage dealt and life gain/loss triggers (CR 119 / 120 / 510.2). -/
@[noinline] private def matchDamageAndLifePattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (grouping : BatchGrouping) (pat : TriggerPattern)
    (matchCtx? : Option TriggerMatchCtx := none) : Array TriggerMatchPayload := Id.run do
  match pat with
  | .damageDealt srcPred recFilter combatOnly noncombatOnly duringYourTurn =>
    if duringYourTurn && !post.isOnActiveTeam srcCtrl then return #[]
    let mut matched : Array (Nat × GameObject × Option GameObject × Option PlayerId × Nat) := #[]
    for eIdx in [0:batch.size] do
      match batch[eIdx]!.change with
      | .rules (.damage (.dealt pkts)) =>
        for pkt in pkts do
          if pkt.amount > 0 && (!combatOnly || pkt.combat) && (!noncombatOnly || !pkt.combat) then
            let dmgSrc := resolveTriggerDamageSrc pre post pkt.source
            let srcOk := srcPred == .anyObject || post.evalTriggerPred src srcCtrl dmgSrc srcPred (matchCtx? := matchCtx?)
            if srcOk then
              let (recOk, recObj?, recPl?) : Bool × Option GameObject × Option PlayerId :=
                match recFilter, pkt.recipient with
                | .any, .player d => (post.stillInGame d, none, some d)
                | .any, .permanent eo | .any, .battle eo =>
                  (true, some (findTriggerEventObj post eo), none)
                | .player pf, .player d =>
                  (post.stillInGame d && post.matchTriggerPlayerFilter src srcCtrl pf d (matchCtx? := matchCtx?), none, some d)
                | .object f, .permanent eo | .object f, .battle eo =>
                  let ro := findTriggerEventObj post eo
                  (post.evalTriggerPred src srcCtrl ro f.pred (matchCtx? := matchCtx?), some ro, none)
                | .playerOrObject pf _, .player d =>
                  (post.stillInGame d && post.matchTriggerPlayerFilter src srcCtrl pf d (matchCtx? := matchCtx?), none, some d)
                | .playerOrObject _ f, .permanent eo | .playerOrObject _ f, .battle eo =>
                  let ro := findTriggerEventObj post eo
                  (post.evalTriggerPred src srcCtrl ro f.pred (matchCtx? := matchCtx?), some ro, none)
                | _, _ => (false, none, none)
              if recOk then
                matched := matched.push (eIdx, dmgSrc, recObj?, recPl?, pkt.amount)
      | _ => pure ()
    if matched.isEmpty then return #[]
    match grouping with
    | .oncePerBatch =>
      let mut total : Nat := 0
      let mut srcObjs : Array GameObject := #[]
      for (_, ds, _, _, amt) in matched do
        total := total + amt
        if !srcObjs.any (·.id == ds.id) then srcObjs := srcObjs.push ds
      let (eIdx0, _, _, pl0?, _) := matched[0]!
      return #[{
        eventIdx := eIdx0
        cause := srcObjs[0]?
        causeIds := srcObjs.map (·.id)
        causeController := pl0?
        lastKnownPower := some (Int.ofNat total) }]
    | .perPlayerInBatch =>
      let mut players : Array PlayerId := #[]
      let mut out : Array TriggerMatchPayload := #[]
      for (_, _, _, pl?, _) in matched do
        if let some d := pl? then
          if !players.contains d then
            players := players.push d
            let grp := matched.filter (fun (_, _, _, p?, _) => p? == some d)
            let tot := grp.foldl (fun a (_, _, _, _, amt) => a + amt) 0
            let (eIdx0, ds0, _, _, _) := grp[0]!
            out := out.push {
              eventIdx := eIdx0, cause := some ds0, causeController := some d,
              lastKnownPower := some (Int.ofNat tot), groupPlayer? := some d }
      return out
    | .perSourceInBatch =>
      -- When source is wildcard (`creatureYouControlDealtDamage`, She-Hulk), group by
      -- damaged permanent; otherwise group by damage source.
      let byRecipient := srcPred == .anyObject
      let mut seen : Array ObjectId := #[]
      let mut out : Array TriggerMatchPayload := #[]
      for (eIdx, ds, ro?, pl?, _) in matched do
        let keyObj := if byRecipient then ro?.getD ds else ds
        if !seen.contains keyObj.id then
          seen := seen.push keyObj.id
          let tot := matched.foldl (fun a (_, ds', ro'?, _, amt) =>
            let k' := if byRecipient then (ro'?.getD ds').id else ds'.id
            if k' == keyObj.id then a + amt else a) 0
          out := out.push {
            eventIdx := eIdx,
            cause := if byRecipient then none else some keyObj,
            causeController := pl?,
            lastKnownPower := some (Int.ofNat tot), groupSourceId? := some keyObj.id }
      return out
    | _ =>
      return matched.map fun (eIdx, ds, _, pl?, amt) =>
        { eventIdx := eIdx, cause := some ds, causeController := pl?,
          lastKnownPower := some (Int.ofNat amt), groupSourceId? := some ds.id }
  | .gainLife who =>
    let mut hits : Array TriggerMatchPayload := #[]
    for eIdx in [0:batch.size] do
      match batch[eIdx]!.change with
      | .rules (.life (.gained p amount)) =>
        if amount > 0 && post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) then
          hits := hits.push {
            eventIdx := eIdx, causeController := some p,
            lastKnownPower := some (Int.ofNat amount), groupPlayer? := some p }
      | _ => pure ()
    return hits
  | .loseLife who =>
    let mut hits : Array TriggerMatchPayload := #[]
    for eIdx in [0:batch.size] do
      match batch[eIdx]!.change with
      | .rules (.life (.lost p amount _ _)) =>
        if amount > 0 && post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) then
          hits := hits.push {
            eventIdx := eIdx, causeController := some p,
            lastKnownPower := some (Int.ofNat amount), groupPlayer? := some p }
      | _ => pure ()
    return hits
  | _ => return #[]

/-- Extract `(actor, causeObj?, isAbility, activeTargets, permTargets)` from a
targeting event in `batch` (CR 601.2i / 602.2b / 603.3d / 707.10c). -/
private def extractTargetingInfo (pre : GameSnapshot) (post : Game) (e : GameEvent) :
    Option (PlayerId × Option GameObject × Bool × Array Target × Array GameObject) :=
  match e.change with
  | .rules (.cast (.spellCast spellSnap caster _)) =>
    if spellSnap.name.isEmpty && !spellSnap.faceDown then none
    else
      let castObj := findTriggerEventObj post spellSnap
      let targets := ((post.stackEntry? castObj.id).map (·.targets)).getD #[]
      some (caster, some castObj, false, targets, uniquePermTargetsOn post targets)
  | .rules (.cast (.abilityActivated abilityId _ ctrl (.nonMana ..))) =>
    let targets := ((post.stackEntry? abilityId).map (·.targets)).getD #[]
    some (ctrl, post.findObject? abilityId, true, targets, uniquePermTargetsOn post targets)
  | .rules (.cast (.targeted objId rawTargets ..)) =>
    if post.proposedSpell.any (·.spellId == objId) || rawTargets.isEmpty then none
    else
      match post.findObject? objId, post.stackEntry? objId with
      | some obj, some se =>
        let ctrl := se.controller
        let prevEntry? := pre.stackEntry? objId
        let prevTargets := (prevEntry?.map (·.targets)).getD #[]
        let isAbility := obj.abilityEffect.isSome || obj.triggeredAbility.isSome
        if obj.isCopy then
          let newTgts := se.targets.filter (!prevTargets.contains ·)
          let prevPermIds := (uniquePermTargetsOn post prevTargets).map (·.id)
          let newlyTargeted := (uniquePermTargetsOn post se.targets).filter (fun o => !prevPermIds.contains o.id)
          some (ctrl, some obj, isAbility, newTgts, newlyTargeted)
        else if isAbility then
          let spec :=
            ((obj.abilityEffect.map (·.targets)).orElse (fun _ =>
              obj.triggeredAbility.map (·.targetSpec))).getD .none
          let totalSlots :=
            if spec.isMultiSlot then spec.totalPositions else 0
          let prevDone :=
            prevEntry?.any fun pe =>
              pe.targetsAnnounced && !pe.targets.isEmpty &&
                pe.targets.size + pe.skippedOptionalSlots.size ≥ totalSlots
          if !prevDone && se.targets.size + se.skippedOptionalSlots.size ≥ totalSlots then
            some (ctrl, some obj, true, se.targets, uniquePermTargetsOn post se.targets)
          else if prevDone then
            let newTgts := se.targets.filter (!prevTargets.contains ·)
            let prevPermIds := (uniquePermTargetsOn post prevTargets).map (·.id)
            let newlyTargeted := (uniquePermTargetsOn post se.targets).filter (fun o => !prevPermIds.contains o.id)
            some (ctrl, some obj, true, newTgts, newlyTargeted)
          else none
        else if post.wasCast objId || !prevTargets.isEmpty then
          let newTgts := se.targets.filter (!prevTargets.contains ·)
          let prevPermIds := (uniquePermTargetsOn post prevTargets).map (·.id)
          let newlyTargeted := (uniquePermTargetsOn post se.targets).filter (fun o => !prevPermIds.contains o.id)
          some (ctrl, some obj, false, newTgts, newlyTargeted)
        else none
      | _, _ => none
  | _ => none

/-- Pattern family 5: cast spell, activate ability, and becomes-target triggers
(CR 601.2i / 602 / 603.2 / 605.1b). -/
@[noinline] private def matchCastAndTargetPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (pat : TriggerPattern) (limit : TriggerLimit)
    (matchCtx? : Option TriggerMatchCtx := none) : Array TriggerMatchPayload := Id.run do
  let mut hits : Array TriggerMatchPayload := #[]
  for eIdx in [0:batch.size] do
    let e := batch[eIdx]!
    match pat with
    | .castSpell caster spellPred fromZ? manaSpent? mustBePrepared nthFilter? targets? manaSymbolColor? =>
      match e.change with
      | .rules (.cast (.spellCast spellSnap casterP evFrom)) =>
        if !(spellSnap.name.isEmpty && !spellSnap.faceDown) &&
            post.matchTriggerPlayerFilter src srcCtrl caster casterP (matchCtx? := matchCtx?) then
          let castObj := findTriggerEventObj post spellSnap
          if !GameEvent.isUncastStackCopy post.events castObj.id &&
              post.evalTriggerPred src srcCtrl castObj spellPred (matchCtx? := matchCtx?) then
            let fromOk :=
              fromZ?.all fun zk =>
                evFrom.kind == zk || (zk == .hand && post.castFromHand castObj.id)
            let manaOk :=
              manaSpent?.all fun mp =>
                match mp with
                | .fromTreasure =>
                  let sid := GameEvent.stackSpellIdOf post.events castObj.id
                  !GameEvent.isUncastStackCopy post.events sid && GameEvent.treasureManaSpentOn post.events sid
                | _ =>
                  post.evalStaticCastPred src (.manaSpentMatches mp .triggerSubject) (some castObj)
            let prepOk := !mustBePrepared || post.isPreparedSpell castObj.id
            let effNth? :=
              nthFilter?.orElse fun _ =>
                match limit with | .nthEachTurn n => some n | _ => none
            let nthOk :=
              match effNth? with
              | none => true
              | some n =>
                if spellPred == .anyObject then post.loggedSpellsCast casterP == n
                else if spellPred == .not (.hasType .creature) then
                  post.loggedNoncreatureSpells casterP == n
                else
                  let cnt := post.events.foldl (fun acc ev =>
                    if ev.turn != post.turnNumber then acc
                    else match ev.change with
                      | .rules (.cast (.spellCast eo q _)) =>
                        if q == casterP &&
                            post.evalTriggerPred src srcCtrl (lkiEventObjectAsGameObject eo) spellPred (matchCtx? := matchCtx?) then
                          acc + 1
                        else acc
                      | _ => acc) 0
                  cnt == n
            let tgtOk :=
              targets?.all fun rf =>
                let tgts := ((post.stackEntry? castObj.id).map (·.targets)).getD #[]
                tgts.any (targetMatchesRecipient post src srcCtrl · rf matchCtx?)
            let symCount? : Option Nat :=
              manaSymbolColor?.map fun c =>
                (EvalExpr.viewManaCost post (.live castObj)).symbolsIncludingColor c
            let symOk := symCount?.all (· > 0)
            if fromOk && manaOk && prepOk && nthOk && tgtOk && symOk then
              let lkp : Option Int :=
                match symCount? with
                | some n => some (Int.ofNat n)
                | none => if post.isCreature castObj then some (Int.ofNat spellSnap.manaValue) else none
              hits := hits.push {
                eventIdx := eIdx, cause := some castObj, causeController := some casterP,
                lastKnownPower := lkp, groupPlayer? := some casterP,
                groupSourceId? := some castObj.id }
      | _ => pure ()
    | .activateAbility activator sourcePred kind =>
      match e.change with
      | .rules (.cast (.abilityActivated _ sourceSnap ctrl actKind)) =>
        if post.matchTriggerPlayerFilter src srcCtrl activator ctrl (matchCtx? := matchCtx?) then
          let actSrc := (sourceSnap.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki sourceSnap)
          let (kindOk, lkp) : Bool × Option Int :=
            match kind, actKind with
            | .any, _ => (true, none)
            | .manaAbility, .mana .. => (true, none)
            | .tappedForMana mType?, .mana .. =>
              let wasTapped := batch.any fun ev =>
                match ev.change with
                | .rules (.permanent (.tapped toObj _)) => toObj.id == sourceSnap.id
                | _ => false
              let producedOk :=
                match mType? with
                | none => true
                | some mt =>
                  batch.any fun ev =>
                    match ev.change with
                    | .rules (.player (.manaAdded mp units)) =>
                      mp == ctrl && units.any (fun u => u.mana == mt && u.source == sourceSnap.id)
                    | _ => false
              (wasTapped && producedOk, none)
            | .nonMana, .nonMana .. => (true, none)
            | .loyalty minRem, .nonMana (some k) .. =>
              let removed := if k < 0 then (-k).toNat else 0
              (removed ≥ minRem, if minRem > 0 then some (Int.ofNat removed) else none)
            | _, _ => (false, none)
          if kindOk && post.evalTriggerPred src srcCtrl actSrc sourcePred (matchCtx? := matchCtx?) then
            hits := hits.push {
              eventIdx := eIdx, cause := some actSrc, causeController := some ctrl,
              lastKnownPower := lkp, groupPlayer? := some ctrl,
              groupSourceId? := some actSrc.id }
      | _ => pure ()
    | .becomesTarget subjFilter byCtrl srcKind =>
      match extractTargetingInfo pre post e with
      | some (actor, causeObj?, isAbility, activeTgts, permTgts) =>
        let kindOk :=
          match srcKind with
          | .spellOrAbility => true
          | .spell => !isAbility
          | .ability => isAbility
        if kindOk && post.matchTriggerPlayerFilter src srcCtrl byCtrl actor (matchCtx? := matchCtx?) then
          match subjFilter with
          | .playerOrPermanent =>
            let isPlayerOrPerm (t : Target) : Bool :=
              match t with
              | .player pid => post.stillInGame pid
              | .permanent oid => (post.findObject? oid).any (·.isOnBattlefield)
              | _ => false
            if activeTgts.any isPlayerOrPerm then
              hits := hits.push {
                eventIdx := eIdx, cause := causeObj?, causeController := some actor,
                groupPlayer? := some actor }
          | .object pred =>
            for o in permTgts do
              if post.evalTriggerPred src srcCtrl o pred (matchCtx? := matchCtx?) then
                hits := hits.push {
                  eventIdx := eIdx, cause := causeObj?, causeController := some actor,
                  groupSourceId? := some o.id }
      | none => pure ()
    | _ => pure ()
  return hits

/-- Pattern family 6: player actions, step beginnings, stack-object resolutions,
and ability-triggers-ability (CR 500 / 603.1 / 603.3b / 603.10f). -/
@[noinline] private def matchStepAndMiscPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (pat : TriggerPattern) (matchCtx? : Option TriggerMatchCtx := none) :
    Array TriggerMatchPayload := Id.run do
  let mut hits : Array TriggerMatchPayload := #[]
  for eIdx in [0:batch.size] do
    let e := batch[eIdx]!
    match pat, e.change with
    | .playerAction who .scry, .rules (.player (.scried p _ _ lookedAt _)) =>
      if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) then
        hits := hits.push {
          eventIdx := eIdx, causeController := some p,
          lastKnownPower := some (Int.ofNat lookedAt), groupPlayer? := some p }
    | .playerAction who .surveil, .rules (.player (.surveilled p _ _ _ _)) =>
      if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) then
        hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
    | .playerAction who .proliferate, .rules (.player (.proliferated p _ _)) =>
      if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) then
        hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
    | .playerAction who .ringTempts, .rules (.player (.ringTempted p _ _)) =>
      if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) then
        hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
    | .playerAction who .chooseRingBearer, .rules (.player (.ringTempted p (some _) _)) =>
      if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) then
        hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
    | .playerAction who .manaAdded, .rules (.player (.manaAdded p units)) =>
      if !units.isEmpty && post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) then
        hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
    | .playerAction who .faceDilemma, .rules (.player (.facedDilemma p)) =>
      if post.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) then
        hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
    | .playerAction who .losesGame, .rules (.player (.lost p _)) =>
      -- CR 603.10f: look-back on `pre` where the losing player is still in the game.
      if pre.matchTriggerPlayerFilter src srcCtrl who p (matchCtx? := matchCtx?) then
        hits := hits.push { eventIdx := eIdx, causeController := some p, groupPlayer? := some p }
    | .stepBegins step whoseTurn, .rules (.turn (.stepBegan evStep ap)) =>
      if evStep == step then
        let seatOk : Bool :=
          match step with
          | .upkeep | .draw | .precombatMain => post.isSharedTurnFirstSeat
          | .beginningOfCombat =>
            let isExtraCombat :=
              (post.events.reverse.findSome? fun ev =>
                match ev.change with
                | .rules (.turn (.phaseEnded .combat)) => some true
                | .rules (.turn (.turnBegan _ _)) => some false
                | _ => none).getD false
            post.isSharedTurnFirstSeat || isExtraCombat
          | .end => post.isSharedTurnFinalSeat
          | _ => true
        if seatOk then
          let ownerOk : Bool :=
            match whoseTurn with
            | .player pf =>
              (post.teamMembers ap).any fun m =>
                post.stillInGame m && post.matchTriggerPlayerFilter src srcCtrl pf m (matchCtx? := matchCtx?)
            | .controllerOf oe =>
              let objs := post.evalStaticObjsFull src srcCtrl oe (matchCtx? := matchCtx?)
              objs.any fun host =>
                (post.teamMembers ap).any fun m => post.stillInGame m && post.controlledBy host m
          if ownerOk then
            hits := hits.push { eventIdx := eIdx, causeController := some ap, groupPlayer? := some ap }
    | .stackObjectResolves pred, .rules (.stackObject (.resolved obj nth _ _)) =>
      if nth == 0 && obj.types.isEmpty && obj.hasSubtype .saga &&
          post.evalTriggerPred src srcCtrl (lkiEventObjectAsGameObject obj) pred (matchCtx? := matchCtx?) then
        hits := hits.push {
          eventIdx := eIdx, cause := some (lkiEventObjectAsGameObject obj),
          causeController := obj.controller, groupSourceId? := obj.id }
    | .abilityTriggers sourcePred, .rules (.triggerQueue (.triggered srcSnap _ _ _)) =>
      let tSrc := findTriggerEventObj post srcSnap
      if post.evalTriggerPred src srcCtrl tSrc sourcePred (matchCtx? := matchCtx?) then
        hits := hits.push {
          eventIdx := eIdx, cause := some tSrc, causeController := srcSnap.controller,
          groupSourceId? := some tSrc.id }
    | _, _ => pure ()
  return hits

/-- Dispatch one atomic (non-`.or`, non-`.whenCond`) `TriggerPattern` over `batch`,
applying `ab.grouping` for families that do not self-aggregate. -/
@[noinline] private def matchAtomicPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (pat : TriggerPattern)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) : Array TriggerMatchPayload :=
  match pat with
  | .zoneChange .. | .createTokens .. | .sacrifice ..
  | .drawCard .. | .discard .. | .spellCountered .. =>
    applyBatchGrouping ab.grouping
      (matchZoneAndResourcePattern pre post batch board src srcCtrl ab.grouping pat ab.limit matchCtx?)
  | .becomesTapped .. | .becomesUntapped .. | .exerts .. | .phasesOut ..
  | .becomesUnattached .. | .controlLost .. | .putCounters .. =>
    applyBatchGrouping ab.grouping
      (matchPermanentStatePattern pre post batch board src srcCtrl ab pat controlLostList matchCtx?)
  | .attacks .. | .blocks .. | .becomesBlocked .. =>
    -- `.attacks` already implements `.perPlayerInBatch` / `.oncePerBatch` / `.perOccurrence`.
    match pat with
    | .attacks .. =>
      matchCombatPattern post batch src srcCtrl ab.grouping pat
        (countIntoLk := triggerUsesEventAmount ab) (matchCtx? := matchCtx?)
    | _ => applyBatchGrouping ab.grouping (matchCombatPattern post batch src srcCtrl ab.grouping pat (matchCtx? := matchCtx?))
  | .damageDealt .. | .gainLife .. | .loseLife .. =>
    -- `.damageDealt` already implements `.oncePerBatch` / `.perPlayerInBatch` / `.perSourceInBatch` with summed amounts.
    match pat with
    | .damageDealt .. => matchDamageAndLifePattern pre post batch src srcCtrl ab.grouping pat matchCtx?
    | _ => applyBatchGrouping ab.grouping (matchDamageAndLifePattern pre post batch src srcCtrl ab.grouping pat matchCtx?)
  | .castSpell .. | .activateAbility .. | .becomesTarget .. =>
    applyBatchGrouping ab.grouping
      (matchCastAndTargetPattern pre post batch src srcCtrl pat ab.limit matchCtx?)
  | .playerAction .. | .stepBegins .. | .stackObjectResolves .. | .abilityTriggers .. =>
    applyBatchGrouping ab.grouping
      (matchStepAndMiscPattern pre post batch src srcCtrl pat matchCtx?)
  | .whenCond .. | .or .. => #[]

/-- Queue one matched trigger onto `(waiting, firedSources)`, checking CR 800.4d,
CR 603.2 `whenCond?`, CR 603.4 `interveningIf?`, CR 603.2h per-turn caps,
CR 603.2d `extraTriggerCopies`, and Windcrag Siege Mardu attack doubling. -/
@[noinline] private def queueTriggerAb (post : Game) (board : Game) (controller : PlayerId)
    (source : GameObject) (ab : TriggeredAbility) (matchedPat : TriggerPattern)
    (whenConds : Array Condition := #[])
    (lastKnownPower : Option Int := none) (lastKnownToughness : Option Int := none)
    (cause : Option GameObject := none) (causeController : Option PlayerId := none)
    (eventCause : Option EventCause := none) (causeIds : Array ObjectId := #[])
    (causeEv? : Option GameEvent := none)
    (w : Array WaitingTrigger) (fs : Array (ObjectId × TriggeredAbility)) :
    Array WaitingTrigger × Array (ObjectId × TriggeredAbility) :=
  if !post.stillInGame controller then (w, fs)
  else if ab.isManaAbility && (match matchedPat with | .activateAbility _ _ (.tappedForMana _) => true | _ => false) then (w, fs)
  else if !whenConds.all (board.evalTriggerCond controller (some source) cause ·) then (w, fs)
  else if !board.triggerConditionHolds controller ab cause (some source) then (w, fs)
  else if ab.onceEachTurn &&
      (post.loggedTriggeredThisTurn source.id ab ||
        fs.any (fun (sid, a) => sid == source.id && a == ab)) then (w, fs)
  else if ab.optionalOnceEachTurn && post.optionalOnceUsedThisTurn source.id then (w, fs)
  else
    let fs := if ab.onceEachTurn then fs.push (source.id, ab) else fs
    let mardu :=
      if matchedPat.isAttackTrigger && source.isOnBattlefield &&
          (board.permanentsOf controller).any (fun o =>
            (board.staticAbilities o).any (fun sa =>
              sa.anyReplacement fun _ sp =>
                match sp with
                | .asEntersChoose (.namedAnchors opts) => opts.contains "Mardu"
                | _ => false) &&
              o.status.chosenAnchor == some "Mardu") then 1 else 0
    let curSource :=
      if source.isLkiSnapshot || board.findObject? source.id == some source then source
      else
        ((post.findObject? source.id).filter fun o =>
          !(o.zone == .battlefield && o.status.phasedOut && !source.status.phasedOut)).getD source
    let copies := board.extraTriggerCopies controller source (causeEv? := causeEv?) + 1 + mardu
    let wt : WaitingTrigger :=
      { controller, source := curSource, ability := ab, pattern := matchedPat,
        lastKnownPower, lastKnownToughness,
        causeId := cause.map (·.id), causeIds, cause, causeController,
        checked := true, eventCause }
    (w ++ Array.replicate copies wt, fs)

/-- Built-in keyword, rule, reflexive, and delayed triggers that are not printed
entries in `CardDef.triggeredAbilities` (Monarch CR 726, Ward CR 702.21,
Cascade CR 702.85, Extort CR 702.101, Photon Blast Barrage copy-self, Bolg
reflexive sacrifice CR 603.12, and `post.delayedTriggers` CR 603.7). -/
@[noinline] private def matchBuiltinAndDelayedTriggers (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (mask : BatchEventMask)
    (controlLostList : Array (GameObject × PlayerId))
    (w : Array WaitingTrigger) (fs : Array (ObjectId × TriggeredAbility)) :
    Array WaitingTrigger × Array (ObjectId × TriggeredAbility) := Id.run do
  let mut waiting := w
  let mut firedSources := fs
  let queueWardsFor (actor : PlayerId) (stackObj : GameObject) (perms : Array GameObject)
      (w : Array WaitingTrigger) (fs : Array (ObjectId × TriggeredAbility)) :
      Array WaitingTrigger × Array (ObjectId × TriggeredAbility) :=
    perms.foldl (fun (w, fs) o =>
      match post.controllerOf o with
      | some c =>
        if o.isOnBattlefield && c != actor && !post.areTeammates c actor then
          (post.wardCostsOn o).foldl (fun (w, fs) cost =>
            let ab := TriggeredAbility.onWard cost
            queueTriggerAb post post c o ab ab.pattern
              (cause := some stackObj) (causeController := some actor) (w := w) (fs := fs)) (w, fs)
        else (w, fs)
      | none => (w, fs)) (w, fs)
  -- Inherent monarch combat-damage trigger (CR 726.2–3 / 113.8 / 800.4a,d).
  if mask.hasDamage then
    if let some monarchPl := post.players.find? (fun pl => pl.isMonarch && post.stillInGame pl.id) then
      let attackers : Array (Option GameObject × Option ObjectId × PlayerId) :=
        batch.foldl (fun acc e =>
          match e.change with
          | .rules (.damage (.dealt pkts)) =>
            pkts.foldl (fun acc pkt =>
              if pkt.combat && pkt.amount > 0 && pkt.recipient == .player monarchPl.id then
                let srcPost? := pkt.source.id.bind post.findObject?
                let srcPre? := pkt.source.id.bind pre.findObject?
                let srcObj? : Option GameObject :=
                  match srcPost? with
                  | some so => if so.isOnBattlefield then some so else srcPre?.orElse (fun _ => some so)
                  | none => srcPre?
                let wasCreature :=
                  pkt.source.creature ||
                    (pkt.source.types.isEmpty &&
                      match srcPost?, srcPre? with
                      | some so, _ =>
                        if so.isOnBattlefield then post.isCreature so else srcPre?.any pre.isCreature
                      | none, some so => pre.isCreature so
                      | none, none => false)
                let ctrl? : Option PlayerId :=
                  pkt.source.controller.orElse fun _ =>
                    match srcPost? with
                    | some so =>
                      if so.isOnBattlefield then post.controllerOf so else srcPre?.bind pre.controllerOf
                    | none => srcPre?.bind pre.controllerOf
                match wasCreature, ctrl? with
                | true, some attCtrl =>
                  let sid? := (srcObj?.map (·.id)).orElse (fun _ => pkt.source.id)
                  if sid?.isSome && acc.any (fun (_, prevSid?, _) => prevSid? == sid?) then acc
                  else acc.push (srcObj?, sid?, attCtrl)
                | _, _ => acc
              else acc) acc
          | _ => acc) #[]
      if !attackers.isEmpty then
        let src : GameObject :=
          { printed := { name := "The monarch", types := #[] }
            id := noSourceSentinelId, owner := monarchPl.id,
            controller := some monarchPl.id, zone := .command }
        let ab : TriggeredAbility :=
          TriggeredAbility.ofPattern .combatDamageToYou
            (.player (.setStatus (.triggerPlayer .controllerOfSubject) .monarch))
        for (srcObj?, sid?, attCtrl) in attackers do
          waiting := waiting.push
            { controller := monarchPl.id, source := src, ability := ab,
              pattern := .combatDamageToYou,
              causeId := sid?, cause := srcObj?, causeController := some attCtrl,
              checked := true }
  for e in batch do
    match e.change with
    | .rules (.permanent (.counters (.object eo) .time (.removed n) _)) =>
      if n > 0 then
        match eo.id.bind post.findObject? with
        | some o =>
          let hadTime :=
            (eo.id.bind pre.findObject?).any (·.status.time > 0) || eo.counters.count .time > 0
          if o.zone == .exile && !o.status.faceDown && o.status.time == 0 && hadTime &&
              (post.baseCard o).keywords.any (fun | .suspend _ _ => true | _ => false) &&
              post.stillInGame o.owner then
            let suspendPat : TriggerPattern :=
              .whenCond (.stepBegins .upkeep (.player .you))
                (.cmp .eq (.counterCount (some .time) .this) (.const 0))
            let ab : TriggeredAbility := TriggeredAbility.mkTrigger suspendPat { body := .noop }
            waiting := waiting.push
              { controller := o.owner, source := o, ability := ab,
                pattern := suspendPat,
                eventCause := e.cause?,
                delayedTrigger := some (.suspendCast o.id, e.cause?.getD (.gameRule .spellCast)),
                checked := true }
        | none => pure ()
    | .rules (.turn (.stepBegan step _)) =>
      match step with
      | .upkeep =>
        if post.isSharedTurnFirstSeat then
          for dt in post.delayedTriggers do
            if post.stillInGame dt.controller then
              match dt.kind with
              | .atNextStep .upkeep eff =>
                let src := dt.source.getD
                  { printed := { name := "Delayed Trigger", types := #[] }
                    id := noSourceSentinelId, owner := dt.controller,
                    controller := some dt.controller, zone := .command }
                let ab : TriggeredAbility := TriggeredAbility.mkTrigger .stepEachUpkeep eff
                waiting := waiting.push
                  { controller := dt.controller, source := src, ability := ab,
                    pattern := .stepEachUpkeep, eventCause := some dt.cause,
                    delayedTrigger := some (dt.kind, dt.cause),
                    delayedStepEnv := dt.stepEnv, checked := true }
              | .reboundCast oid =>
                if post.isOnActiveTeam dt.controller then
                  let src := (post.findObject? oid).orElse (fun _ => dt.source) |>.getD
                    { printed := { name := "Rebound", types := #[.sorcery] }
                      id := noSourceSentinelId, owner := dt.controller,
                      controller := some dt.controller, zone := .exile }
                  let pat : TriggerPattern := .stepBegins .upkeep (.player .you)
                  let ab : TriggeredAbility := TriggeredAbility.mkTrigger pat { body := .noop }
                  waiting := waiting.push
                    { controller := dt.controller, source := src, ability := ab,
                      pattern := pat, eventCause := some dt.cause,
                      delayedTrigger := some (dt.kind, dt.cause), checked := true }
              | _ => pure ()
      | .end =>
        if post.isSharedTurnFinalSeat then
          -- Inherent monarch end-step draw trigger (CR 726.2 / 113.8 / 805.4).
          if let some monarchPl := post.players.find? (fun pl => pl.isMonarch && post.stillInGame pl.id) then
            if post.isOnActiveTeam monarchPl.id then
              let src : GameObject :=
                { printed := { name := "The monarch", types := #[] }
                  id := noSourceSentinelId, owner := monarchPl.id,
                  controller := some monarchPl.id, zone := .command }
              let ab : TriggeredAbility :=
                TriggeredAbility.ofPattern .stepYourEndStep
                  (Instruction.drawFixed 1 .you)
              waiting := waiting.push
                { controller := monarchPl.id, source := src, ability := ab,
                  pattern := .stepYourEndStep, checked := true }
          for dt in post.delayedTriggers do
            if post.stillInGame dt.controller then
              match dt.kind with
              | .endStepReturn _ | .endStepExile _ | .endStepSacrifice _
              | .endStepSacrificeUnless _ _
              | .endStepGraveReturn _ _ | .atNextStep .end _ =>
                let obj? : Option GameObject :=
                  match dt.kind with
                  | .endStepReturn oid | .endStepExile oid | .endStepSacrifice oid
                  | .endStepSacrificeUnless oid _
                  | .endStepGraveReturn oid _ => post.findObject? oid
                  | _ => none
                let src := (dt.source.orElse (fun _ => obj?)).getD
                  { printed := { name := "Delayed Trigger", types := #[] }
                    id := noSourceSentinelId, owner := dt.controller,
                    controller := some dt.controller, zone := .exile }
                let eff : Effect :=
                  match dt.kind with
                  | .atNextStep .end e => e
                  | _ => { body := .noop }
                let ab : TriggeredAbility :=
                  TriggeredAbility.mkTrigger .stepEachEndStep eff
                waiting := waiting.push
                  { controller := dt.controller, source := src, ability := ab,
                    pattern := .stepEachEndStep, eventCause := some dt.cause,
                    delayedTrigger := some (dt.kind, dt.cause),
                    delayedStepEnv := dt.stepEnv, checked := true }
              | _ => pure ()
      | .endOfCombat =>
        for dt in post.delayedTriggers do
          if post.stillInGame dt.controller then
            match dt.kind with
            | .endOfCombatExile oid | .endOfCombatSacrifice oid =>
              let obj? := post.findObject? oid
              let src := (dt.source.orElse (fun _ => obj?)).getD
                { printed := { name := "Delayed Trigger", types := #[] }
                  id := noSourceSentinelId, owner := dt.controller,
                  controller := some dt.controller, zone := .exile }
              let pat : TriggerPattern := .stepBegins .endOfCombat (.player .any)
              let ab : TriggeredAbility := TriggeredAbility.mkTrigger pat { body := .noop }
              waiting := waiting.push
                { controller := dt.controller, source := src, ability := ab,
                  pattern := pat, eventCause := some dt.cause,
                  delayedTrigger := some (dt.kind, dt.cause), checked := true }
            | .atNextStep .endOfCombat eff =>
              let src := dt.source.getD
                { printed := { name := "Delayed Trigger", types := #[] }
                  id := noSourceSentinelId, owner := dt.controller,
                  controller := some dt.controller, zone := .command }
              let pat : TriggerPattern := .stepBegins .endOfCombat (.player .any)
              let ab : TriggeredAbility := TriggeredAbility.mkTrigger pat eff
              waiting := waiting.push
                { controller := dt.controller, source := src, ability := ab,
                  pattern := pat, eventCause := some dt.cause,
                  delayedTrigger := some (dt.kind, dt.cause),
                  delayedStepEnv := dt.stepEnv, checked := true }
            | _ => pure ()
      | otherStep =>
        for dt in post.delayedTriggers do
          if post.stillInGame dt.controller then
            if let .atNextStep targetStep eff := dt.kind then
              if targetStep == otherStep then
                let src := dt.source.getD
                  { printed := { name := "Delayed Trigger", types := #[] }
                    id := noSourceSentinelId, owner := dt.controller,
                    controller := some dt.controller, zone := .command }
                let pat : TriggerPattern := .stepBegins otherStep (.player .any)
                let ab : TriggeredAbility := TriggeredAbility.mkTrigger pat eff
                waiting := waiting.push
                  { controller := dt.controller, source := src, ability := ab,
                    pattern := pat, eventCause := some dt.cause,
                    delayedTrigger := some (dt.kind, dt.cause),
                    delayedStepEnv := dt.stepEnv, checked := true }
    | .rules (.combat (.attackersDeclared activePlayer decls)) =>
      let attackers := (decls.filterMap (·.1.id)).filterMap post.findObject?
      if !attackers.isEmpty then
        for m in post.teamMembers activePlayer do
          if post.stillInGame m && attackers.any (post.controlledBy · m) then
            for dt in post.delayedTriggers do
              if let .onAttackThisTurn eff := dt.kind then
                if dt.controller == m && post.stillInGame dt.controller then
                  let src := dt.source.getD
                    { printed := { name := "Delayed Trigger", types := #[] }
                      id := noSourceSentinelId, owner := m, controller := some m, zone := .command }
                  let ab : TriggeredAbility :=
                    TriggeredAbility.mkTrigger .youAttack eff (grouping := .oncePerBatch)
                  waiting := waiting.push
                    { controller := m, source := src,
                      ability := ab, pattern := .youAttack,
                      eventCause := some dt.cause,
                      delayedTrigger := some (dt.kind, dt.cause),
                      delayedStepEnv := dt.stepEnv, checked := true }
    | .rules (.cast (.spellCast spellSnap caster _)) =>
      if !(spellSnap.name.isEmpty && !spellSnap.faceDown) then
        let castObj := findTriggerEventObj post spellSnap
        let targets := ((post.stackEntry? castObj.id).map (·.targets)).getD #[]
        let uniquePerm := uniquePermTargetsOn post targets
        -- Cascade (CR 702.85a–b)
        for _ in [0:KeywordAbility.cascadeCount (post.currentKeywords castObj)] do
          let (w, fs) :=
            queueTriggerAb post post caster castObj .onCastCascade .thisCast
              (w := waiting) (fs := firedSources)
          waiting := w; firedSources := fs
        -- Granted spell-keyword cast triggers (e.g. Hugh granting replicate {2}{U}, CR 702.56a)
        let grantedKws := post.staticSpellKeywordGrants caster castObj ++ post.matchingNextSpellKeywords caster castObj
        for kw in grantedKws do
          for ab in (KeywordAbility.expand kw).triggeredAbilities do
            if ab.activeZones.contains .stack &&
                ab.interveningIf?.all (fun c => post.evalStaticCondFull castObj caster c) then
              let (w, fs) :=
                queueTriggerAb post post caster castObj ab ab.pattern
                  (w := waiting) (fs := firedSources)
              waiting := w; firedSources := fs
        -- Ward (CR 702.21a)
        let (w, fs) := queueWardsFor caster castObj uniquePerm waiting firedSources
        waiting := w; firedSources := fs
        -- Delayed spell-copy triggers (CR 603.7)
        let isUncastCopy := GameEvent.isUncastStackCopy post.events castObj.id
        let mvCast := spellSnap.manaValue
        if !isUncastCopy && post.isInstantOrSorcery castObj then
          for dt in post.delayedTriggers do
            if dt.controller == caster && post.stillInGame dt.controller then
              match dt.kind with
              | .copyNextInstantSorceryThisTurn maxMvSource? =>
                let mvOk : Bool :=
                  match maxMvSource? with
                  | none => true
                  | some (srcId?, fallbackPw) =>
                    let maxPw : Int :=
                      match srcId? with
                      | some lid =>
                        match post.findObject? lid with
                        | some o =>
                          if o.isOnBattlefield then post.power o
                          else ((post.lastKnownBefore? lid).bind (·.power)).getD fallbackPw
                        | none => ((post.lastKnownBefore? lid).bind (·.power)).getD fallbackPw
                      | none => fallbackPw
                    (mvCast : Int) ≤ maxPw
                if mvOk then
                  let srcId? := maxMvSource?.bind Prod.fst
                  let src := (srcId?.bind post.findObject?).orElse (fun _ => dt.source) |>.getD
                    { printed := { name := "Delayed Trigger", types := #[] }
                      id := srcId?.getD noSourceSentinelId, owner := dt.controller,
                      controller := some dt.controller, zone := .exile }
                  let ab : TriggeredAbility :=
                    TriggeredAbility.mkTrigger .youCastInstantOrSorcery
                      { body := .stack (.copyStackObject .triggerSubject (.const 1) true) }
                  waiting := waiting.push
                    { controller := dt.controller, source := src, ability := ab,
                      pattern := .youCastInstantOrSorcery,
                      cause := some castObj, causeId := some castObj.id,
                      eventCause := some dt.cause,
                      delayedTrigger := some (dt.kind, dt.cause),
                      delayedStepEnv := dt.stepEnv, checked := true }
              | _ => pure ()
        -- Extort (CR 702.101a–b)
        for o in post.permanentsOf caster do
          let extortCnt := KeywordAbility.countSimple (post.currentKeywords o) .extort
          if extortCnt > 0 then
            let extortAbs := (KeywordAbility.expand (.simple .extort)).triggeredAbilities
            for _ in [0:extortCnt] do
              for extortAb in extortAbs do
                let (w, fs) :=
                  queueTriggerAb post post caster o extortAb .youCastSpell
                    (w := waiting) (fs := firedSources)
                waiting := w; firedSources := fs
    | .rules (.cast (.abilityActivated abilityId _ ctrl (.nonMana ..))) =>
      let targets := ((post.stackEntry? abilityId).map (·.targets)).getD #[]
      if let some abObj := post.findObject? abilityId then
        let (w, fs) := queueWardsFor ctrl abObj (uniquePermTargetsOn post targets) waiting firedSources
        waiting := w; firedSources := fs
    | .rules (.cast (.targeted ..)) =>
      if let some (actor, some obj, _, _, permTgts) := extractTargetingInfo pre post e then
        let (w, fs) := queueWardsFor actor obj permTgts waiting firedSources
        waiting := w; firedSources := fs
    | _ => pure ()
  -- General pattern-driven CR 603.7 delayed triggered abilities (`.generic`).
  for dt in post.delayedTriggers do
    if post.stillInGame dt.controller then
      if let .generic pat grp intIf? eff oneShot _ capTgts capSlots := dt.kind then
        let mc : TriggerMatchCtx :=
          { targets := capTgts, targetSlots := capSlots, stepEnv := dt.stepEnv }
        let defaultSrc : GameObject :=
          { printed := { name := "Delayed Trigger", types := #[] }
            id := noSourceSentinelId, owner := dt.controller,
            controller := some dt.controller, zone := .command }
        let ab : TriggeredAbility :=
          TriggeredAbility.mkTrigger pat eff (grouping := grp) (interveningIf? := intIf?)
        let disjuncts := pat.flattenDisjuncts
        let isMultiDisj := disjuncts.size > 1
        let mut matchedEventIdxs : Array Nat := #[]
        let mut firedOnce : Bool := false
        let mut firedPlayers : Array PlayerId := #[]
        let mut firedSrcIds : Array ObjectId := #[]
        for (atomicPat, whenConds) in disjuncts do
          if (!oneShot || !firedOnce) && patternCouldMatchMask mask atomicPat then
            let board : Game := if atomicPat.usesLookBack then pre else post
            let src : GameObject :=
              (dt.source.bind fun o =>
                (board.findLiveSourceObject? o.id).orElse (fun _ => some o)).getD defaultSrc
            let hits :=
              matchAtomicPattern pre post batch board src dt.controller ab atomicPat
                controlLostList (matchCtx? := some mc)
            for h in hits do
              if !oneShot || !firedOnce then
                let hitPlayer? := h.groupPlayer?.orElse (fun _ => h.causeController)
                let hitSource? := h.groupSourceId?.orElse (fun _ => h.cause.map (·.id))
                let dupForOr :=
                  if !isMultiDisj then false
                  else
                    match grp with
                    | .oncePerBatch => firedOnce
                    | .perPlayerInBatch =>
                      match hitPlayer? with
                      | some pid => firedPlayers.contains pid
                      | none => matchedEventIdxs.contains h.eventIdx && h.overrideAbility.isNone
                    | .perSourceInBatch =>
                      match hitSource? with
                      | some sid => firedSrcIds.contains sid
                      | none => matchedEventIdxs.contains h.eventIdx && h.overrideAbility.isNone
                    | .perOccurrence | .counterThreshold .. =>
                      matchedEventIdxs.contains h.eventIdx && h.overrideAbility.isNone
                if !dupForOr then
                  let whenOk := whenConds.all (board.evalTriggerCond dt.controller (some src) h.cause · (matchCtx? := some mc))
                  let intIfOk := intIf?.all (board.evalTriggerCond dt.controller (some src) h.cause · (matchCtx? := some mc))
                  if whenOk && intIfOk then
                    waiting := waiting.push
                      { controller := dt.controller
                        source := src
                        ability := h.overrideAbility.getD ab
                        pattern := atomicPat
                        lastKnownPower := h.lastKnownPower
                        lastKnownToughness := h.lastKnownToughness
                        causeId := h.cause.map (·.id)
                        causeIds := h.causeIds
                        cause := h.cause
                        causeController := h.causeController
                        eventCause := some dt.cause
                        delayedTrigger := some (dt.kind, dt.cause)
                        delayedStepEnv := dt.stepEnv
                        checked := true }
                    firedOnce := true
                    if !matchedEventIdxs.contains h.eventIdx then
                      matchedEventIdxs := matchedEventIdxs.push h.eventIdx
                    if let some pid := hitPlayer? then
                      if !firedPlayers.contains pid then
                        firedPlayers := firedPlayers.push pid
                    if let some sid := hitSource? then
                      if !firedSrcIds.contains sid then
                        firedSrcIds := firedSrcIds.push sid
  return (waiting, firedSources)

/-- Collect candidate `(source, controller, boardForSrc, wasDiscardedFromHand)` tuples
for one pass (`lookBackPass = true` on `pre`, `false` on `post`). -/
@[noinline] private def collectTriggerCandidates (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (lookBackPass : Bool) :
    Array (GameObject × PlayerId × Game × Bool) := Id.run do
  let board : Game := if lookBackPass then pre else post
  let mut out : Array (GameObject × PlayerId × Game × Bool) := #[]
  let mut seen : Array ObjectId := #[]
  let addCand (o : GameObject) (ctrl : PlayerId) (b : Game) (fromDisc : Bool := false)
      (acc : Array (GameObject × PlayerId × Game × Bool)) (s : Array ObjectId) :=
    if !post.stillInGame ctrl || s.contains o.id then (acc, s)
    else (acc.push (o, ctrl, b, fromDisc), s.push o.id)
  -- 1. Live battlefield permanents + emblems/commanders + active non-battlefield zones
  for o in board.objects do
    match o.zone with
    | .battlefield =>
      if !o.status.phasedOut then
        if let some ctrl := board.controllerOf o then
          let (o', s') := addCand o ctrl board false out seen
          out := o'; seen := s'
    | .command =>
      let isEmblem := (board.baseCard o).types.isEmpty
      if isEmblem then
        if let some ctrl := board.controllerOf o then
          let (o', s') := addCand o ctrl board false out seen
          out := o'; seen := s'
      else if (board.triggeredAbilities o).any (·.activeZones.contains .command) then
        let (o', s') := addCand o o.owner board false out seen
        out := o'; seen := s'
    | .stack =>
      if (board.triggeredAbilities o).any (·.activeZones.contains .stack) then
        let ctrl := ((board.stackEntry? o.id).map (·.controller)).orElse (fun _ => o.controller) |>.getD o.owner
        let (o', s') := addCand o ctrl board false out seen
        out := o'; seen := s'
    | .graveyard p =>
      if (board.triggeredAbilities o).any (·.activeZones.contains .graveyard) then
        let (o', s') := addCand o p board false out seen
        out := o'; seen := s'
    | .exile =>
      if (board.triggeredAbilities o).any (·.activeZones.contains .exile) then
        let ctrl := o.controller.getD o.owner
        let (o', s') := addCand o ctrl board false out seen
        out := o'; seen := s'
    | .hand p =>
      if (board.triggeredAbilities o).any (·.activeZones.contains .hand) then
        let (o', s') := addCand o p board false out seen
        out := o'; seen := s'
    | .library _ | .ante | .outside _ => pure ()
  -- 2. Ephemeral batch snapshots for objects that changed zones during `batch`
  if lookBackPass then
    for e in batch do
      match e.change with
      | .rules (.zone (.moved before _ .battlefield toZ ..)) =>
        if toZ != .battlefield && !before.phasedOut then
          let bObj := findTriggerEventObj pre before
          let ctrl := (before.controller.orElse (fun _ => pre.controllerOf bObj)).getD before.owner
          let (o', s') := addCand bObj ctrl pre false out seen
          out := o'; seen := s'
      | .rules (.zone (.moved before _ .stack toZ .counter _ _ _)) =>
        if toZ != .stack then
          let bObj := findTriggerEventObj pre before
          let ctrl :=
            (before.controller.orElse (fun _ =>
              (pre.stackEntry? bObj.id).map (·.controller))).orElse
              (fun _ => pre.controllerOf bObj) |>.getD before.owner
          if (pre.triggeredAbilities bObj).any (·.activeZones.contains .stack) then
            let (o', s') := addCand bObj ctrl pre false out seen
            out := o'; seen := s'
      | .rules (.zone (.ceasedToExist snap)) =>
        if snap.zone == .battlefield && !snap.phasedOut then
          let bObj := findTriggerEventObj pre snap
          let ctrl := (snap.controller.orElse (fun _ => pre.controllerOf bObj)).getD snap.owner
          let (o', s') := addCand bObj ctrl pre false out seen
          out := o'; seen := s'
      | _ => pure ()
  else
    for eIdx in [0:batch.size] do
      let e := batch[eIdx]!
      for (eo, _, n, _) in e.countersPutInEvent do
        if n > 0 && eo.zone == .battlefield && !eo.phasedOut && !eo.faceDown && isFullEventSnapshot eo then
          let obj := damageSourceObjectFromLki eo
          let ctrl := eo.controller.getD eo.owner
          let (o', s') := addCand obj ctrl post false out seen
          out := o'; seen := s'
      match e.change with
      | .rules (.zone (.created obj ctrl)) =>
        if obj.zone == .battlefield && !obj.phasedOut then
          let enterCtrl := obj.controller.getD ctrl
          let entered := findTriggerEventObj post { obj with controller := some enterCtrl }
          let (o', s') := addCand entered enterCtrl post false out seen
          out := o'; seen := s'
      | .rules (.zone (.moved _ after fromZ toZ verb _ _ _)) =>
        if fromZ != .battlefield && toZ == .battlefield && !after.phasedOut then
          let entered := findTriggerEventObj post after
          let p := (after.controller.orElse (fun _ => post.controllerOf entered)).getD entered.owner
          let (o', s') := addCand entered p post false out seen
          out := o'; seen := s'
        match fromZ with
        | .hand handP =>
          if toZ != .hand handP && verb == .discard then
            let afterObj := findTriggerEventObj post after
            if (post.triggeredAbilities afterObj).any (·.activeZones.contains .hand) then
              -- Allow discarded-from-hand card even if already seen in graveyard (with `fromDisc := true`)
              out := out.push (afterObj, handP, post, true)
        | _ => pure ()
      | .rules (.damage (.dealt pkts)) =>
        for pkt in pkts do
          if pkt.amount > 0 then
            let ds := resolveTriggerDamageSrc pre post pkt.source
            let dsCtrl := pkt.source.controller.orElse (fun _ => post.controllerOf ds) |>.getD ds.owner
            let dsBoard := if (post.findObject? ds.id).any (·.isOnBattlefield) then post else pre
            let (o', s') := addCand ds dsCtrl dsBoard false out seen
            out := o'; seen := s'
            match pkt.recipient with
            | .permanent recSnap =>
              let ro := findTriggerEventObj post recSnap
              let roCtrl := (post.controllerOf ro).orElse (fun _ => recSnap.controller) |>.getD ro.owner
              let (o', s') := addCand ro roCtrl post false out seen
              out := o'; seen := s'
            | _ => pure ()
      | .rules (.permanent (.tapped obj _)) =>
        if !obj.phasedOut then
          let tObj := findTriggerEventObj post obj
          -- CR 603.2e / 400.7: `becomesTapped` is NOT a look-back trigger; if the tapped permanent
          -- also left the battlefield in the same batch (taking a new ObjectId so `post.findObject?`
          -- is `none` while `pre.findObject?` was `some`), its own trigger is absent on `post`.
          let stillLiveOrSynthetic :=
            match obj.id with
            | none => true
            | some oid =>
              match post.findObject? oid with
              | some live => live.isOnBattlefield
              | none => (pre.findObject? oid).isNone
          if stillLiveOrSynthetic then
            if let some p := (post.controllerOf tObj).orElse (fun _ => obj.controller) then
              let (o', s') := addCand tObj p post false out seen
              out := o'; seen := s'
          -- Equipment attached to `tObj` on `pre` that unattached/left AFTER the tap in `batch`
          let postLiveEqs := (post.attachmentsOf tObj).filter (·.isOnBattlefield)
          let detachedBeforeTap (eqId : ObjectId) : Bool :=
            (batch.extract 0 eIdx).any fun prevEv =>
              match prevEv.change with
              | .rules (.permanent (.unattached att _)) => att.id == some eqId
              | .rules (.permanent (.attached att newHost _)) =>
                att.id == some eqId && newHost != tObj.id
              | .rules (.permanent (.phasedOut b _)) => b.id == some eqId
              | .rules (.zone (.moved b _ .battlefield toZ ..)) =>
                b.id == some eqId && toZ != .battlefield
              | .rules (.zone (.ceasedToExist b)) => b.id == some eqId
              | _ => false
          for eq in (pre.attachmentsOf tObj).filter (·.isOnBattlefield) do
            if !postLiveEqs.any (·.id == eq.id) && !detachedBeforeTap eq.id && pre.isEquipment eq then
              if let some eqCtrl := pre.controllerOf eq then
                let (o', s') := addCand eq eqCtrl pre false out seen
                out := o'; seen := s'
      | _ => pure ()
  return out

/-- Per-`(source, occurrenceIndex, ability)` deduplication state shared across
both the CR 603.10a–f look-back pass (`pre`) and the non-look-back pass (`post`)
so `.or` disjunctions whose branches disagree on `usesLookBack` still honor
CR 603.2c single-event deduplication and CR 700.1 `BatchGrouping` (`oncePerBatch`,
`perPlayerInBatch`, `perSourceInBatch`). -/
private structure TriggerDedupState where
  matchedEventIdxs : Array Nat := #[]
  firedOnce : Bool := false
  firedPlayers : Array PlayerId := #[]
  firedSources : Array ObjectId := #[]
deriving Inhabited

/-- Match all triggered abilities over a committed batch of simultaneous rules
events (CR 603.2 / 603.2c / 603.10 / 603.10a–f / 700.1 / 715.2b). Look-back
disjuncts (`TriggerPattern.usesLookBack`) consult `pre`; all other disjuncts
consult `post` (CR 603.10). -/
def matchTriggers (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) : Array WaitingTrigger :=
  if batch.isEmpty then #[]
  else Id.run do
    -- Detect CR 603.10d control losses once across `pre.battlefield`.
    let controlLostList : Array (GameObject × PlayerId) :=
      pre.battlefield.filterMap fun o =>
        match pre.controllerOf o with
        | some oldCtrl =>
          match post.findObject? o.id with
          | some cur =>
            if cur.isOnBattlefield && post.controllerOf cur != some oldCtrl then
              some (o, oldCtrl)
            else none
          | none => none
        | none => none
    let mask := BatchEventMask.ofBatch batch (!controlLostList.isEmpty)
    let mut waiting : Array WaitingTrigger := #[]
    let mut firedSources : Array (ObjectId × TriggeredAbility) := #[]
    let mut dedupStates : Array ((ObjectId × Nat × TriggeredAbility) × TriggerDedupState) := #[]
    let runPass (lookBackPass : Bool)
        (w0 : Array WaitingTrigger)
        (fs0 : Array (ObjectId × TriggeredAbility))
        (ds0 : Array ((ObjectId × Nat × TriggeredAbility) × TriggerDedupState)) :
        Array WaitingTrigger × Array (ObjectId × TriggeredAbility) ×
          Array ((ObjectId × Nat × TriggeredAbility) × TriggerDedupState) := Id.run do
      let mut w := w0
      let mut fs := fs0
      let mut ds := ds0
      let cands := collectTriggerCandidates pre post batch lookBackPass
      for (src, ctrl, srcBoard, fromDisc) in cands do
        let baseAbs := srcBoard.triggeredAbilities src
        let abs :=
          if !lookBackPass && mask.hasCast && src.isOnBattlefield then
            baseAbs ++ srcBoard.prowessTriggers src
          else baseAbs
        if !abs.isEmpty then
          let isEmblem := src.zone == .command && (srcBoard.baseCard src).types.isEmpty
          let srcZoneKind : ZoneKind := if isEmblem then .battlefield else src.zone.kind
          let mut seenAbCounts : Array (TriggeredAbility × Nat) := #[]
          for ab in abs do
            let mut occIdx : Nat := 0
            match seenAbCounts.findIdx? (fun (a, _) => a == ab) with
            | some idx =>
              let (_, c) := seenAbCounts[idx]!
              seenAbCounts := seenAbCounts.set! idx (ab, c + 1)
              occIdx := c
            | none =>
              seenAbCounts := seenAbCounts.push (ab, 1)
            -- Path of Ancestry's mana-spent cast trigger is evaluated by `Casting.lean`
            -- via `ancestryManaSpentOn` (CR 106.6 / 608.2h).
            if !ab.isManaSpentCastScry then
              let zoneOk :=
                if fromDisc then ab.activeZones.contains .hand
                else ab.activeZones.contains srcZoneKind
              if zoneOk then
                let disjuncts := ab.pattern.flattenDisjuncts
                let isMultiDisj := disjuncts.size > 1
                let key : ObjectId × Nat × TriggeredAbility := (src.id, occIdx, ab)
                let mut st : TriggerDedupState :=
                  if !isMultiDisj then {}
                  else
                    match ds.find? (fun (k, _) => k == key) with
                    | some (_, s) => s
                    | none => {}
                let mut stDirty := false
                for (atomicPat, whenConds) in disjuncts do
                  if atomicPat.usesLookBack == lookBackPass && patternCouldMatchMask mask atomicPat then
                    let hits :=
                      matchAtomicPattern pre post batch srcBoard src ctrl ab atomicPat controlLostList
                    let mut disjMatchedIdxs : Array Nat := #[]
                    let mut disjPlayers : Array PlayerId := #[]
                    let mut disjSources : Array ObjectId := #[]
                    let mut disjFired := false
                    for h in hits do
                      let hitPlayer? := h.groupPlayer?.orElse (fun _ => h.causeController)
                      let hitSource? := h.groupSourceId?.orElse (fun _ => h.cause.map (·.id))
                      let dupForOr :=
                        if !isMultiDisj then false
                        else
                          match ab.grouping with
                          | .oncePerBatch => st.firedOnce
                          | .perPlayerInBatch =>
                            match hitPlayer? with
                            | some pid => st.firedPlayers.contains pid
                            | none => st.matchedEventIdxs.contains h.eventIdx && h.overrideAbility.isNone
                          | .perSourceInBatch =>
                            match hitSource? with
                            | some sid => st.firedSources.contains sid
                            | none => st.matchedEventIdxs.contains h.eventIdx && h.overrideAbility.isNone
                          | .perOccurrence | .counterThreshold .. =>
                            st.matchedEventIdxs.contains h.eventIdx && h.overrideAbility.isNone
                      if !dupForOr then
                        let abToQueue := h.overrideAbility.getD ab
                        let prevLen := w.size
                        let (w', fs') :=
                          queueTriggerAb post srcBoard ctrl src abToQueue atomicPat whenConds
                            (lastKnownPower := h.lastKnownPower)
                            (lastKnownToughness := h.lastKnownToughness)
                            (cause := h.cause)
                            (causeController := h.causeController)
                            (eventCause := h.eventCause)
                            (causeIds := h.causeIds)
                            (causeEv? := batch[h.eventIdx]?)
                            (w := w) (fs := fs)
                        w := w'; fs := fs'
                        if w.size > prevLen then
                          if !disjMatchedIdxs.contains h.eventIdx then
                            disjMatchedIdxs := disjMatchedIdxs.push h.eventIdx
                          if let some pid := hitPlayer? then
                            if !disjPlayers.contains pid then
                              disjPlayers := disjPlayers.push pid
                          if let some sid := hitSource? then
                            if !disjSources.contains sid then
                              disjSources := disjSources.push sid
                          disjFired := true
                    if disjFired && isMultiDisj then
                      let mut idxs := st.matchedEventIdxs
                      for idx in disjMatchedIdxs do
                        if !idxs.contains idx then idxs := idxs.push idx
                      let mut pls := st.firedPlayers
                      for pid in disjPlayers do
                        if !pls.contains pid then pls := pls.push pid
                      let mut srcs := st.firedSources
                      for sid in disjSources do
                        if !srcs.contains sid then srcs := srcs.push sid
                      st := {
                        matchedEventIdxs := idxs
                        firedOnce := true
                        firedPlayers := pls
                        firedSources := srcs
                      }
                      stDirty := true
                if stDirty && isMultiDisj then
                  match ds.findIdx? (fun (k, _) => k == key) with
                  | some idx => ds := ds.set! idx (key, st)
                  | none => ds := ds.push (key, st)
      return (w, fs, ds)
    -- Pass A: CR 603.10a–f look-back disjuncts evaluated against `pre`.
    let (wA, fsA, dsA) := runPass true waiting firedSources dedupStates
    waiting := wA; firedSources := fsA; dedupStates := dsA
    -- Pass B: Non-look-back disjuncts evaluated against `post`.
    let (wB, fsB, _) := runPass false waiting firedSources dedupStates
    waiting := wB; firedSources := fsB
    -- Built-in keyword, rule, reflexive, and delayed triggers.
    let (wC, _) := matchBuiltinAndDelayedTriggers pre post batch mask controlLostList waiting firedSources
    return wC

/-- Record a `TriggerQueueEvent.triggered` rules event stamped with `origin` as
both its payload `origin` and envelope `batch` without re-entering `closeBatch`,
advancing `nextBatchId` past `origin` so `BatchId`s are never reused (CR 603.2). -/
def recordTriggeredWithOrigin (g : Game) (source : EventObject) (controller : PlayerId)
    (ability : TriggeredAbility) (origin : BatchId) : Game :=
  let ev := (GameEvent.triggered g.turnNumber source controller ability origin).withBatch origin
  let evIdx := g.events.size
  let g := g.pushEvent ev
  let g := { g with nextBatchId := max g.nextBatchId (origin.raw + 1) }
  g.applyChange ev.change (some evIdx)

/-- Close an outermost rules-event batch: evaluate `matchTriggers pre g batchEvents`,
record `TriggerQueueEvent.triggered` for each triggered ability, and enqueue the
resulting `WaitingTrigger`s (CR 603.2 / 603.2c / 603.3 / 603.10). -/
def closeBatch (g : Game) (pre : GameSnapshot) (batchId : BatchId)
    (batchEvents : Array GameEvent) : Game :=
  if batchEvents.isEmpty then g
  else
    let pushInBatch (g : Game) (ev : GameEvent) : Game :=
      let (ev, nextBatch) :=
        match ev with
        | .rules .. => (ev.withBatch batchId, max g.nextBatchId (batchId.raw + 1))
        | .engine .. => (ev, g.nextBatchId)
      let evIdx := g.events.size
      let g := g.pushEvent ev
      ({ g with nextBatchId := nextBatch }).applyChange ev.change (some evIdx)
    let g :=
      g.players.foldl (fun g pl =>
        let p := pl.id
        let g :=
          if !g.hasEnduringStory p && g.controlsStoried p && g.storiedPermanentCount p ≥ 3 then
            let g := pushInBatch g (GameEvent.gainedDesignation g.turnNumber p .enduringStory
              (cause := some (.gameRule .staticAbility)))
            pushInBatch g (GameEvent.engine g.turnNumber
              (.logMsg s!"{(g.player p).name} has an enduring story"))
          else g
        if !g.hasCitysBlessing p && g.controlsAscend p && g.permanentCount p ≥ 10 then
          let g := pushInBatch g (GameEvent.gainedDesignation g.turnNumber p .citysBlessing
            (cause := some (.gameRule .staticAbility)))
          pushInBatch g (GameEvent.engine g.turnNumber
            (.logMsg s!"{(g.player p).name} has the city's blessing"))
        else g) g
    let g :=
      g.players.foldl (fun g pl =>
        match pl.ringBearerId with
        | none => g
        | some rid =>
          match g.findObject? rid with
          | none =>
            let snap := { (g.lastKnownBefore? rid).getD { id := some rid } with
              controller := some pl.id, ringBearer := true }
            pushInBatch g (GameEvent.designation g.turnNumber snap .ringBearer false
              (cause := .gameRule .staticAbility))
          | some o =>
            if o.isBattlefieldObject && g.controlledBy o pl.id then g
            else
              pushInBatch g (GameEvent.designation g.turnNumber
                { g.snapshot o with controller := some pl.id, ringBearer := true }
                .ringBearer false (cause := .gameRule .staticAbility))) g
    let wts :=
      (matchTriggers pre g batchEvents).filter (fun wt =>
        g.stillInGame wt.controller)
    if wts.isEmpty then g
    else
      let firedDelayed := wts.filterMap (fun wt =>
        match wt.delayedTrigger with
        | some (k, c) => if k.isOneShot then some (wt.controller, k, c) else none
        | none => none)
      let g :=
        firedDelayed.foldl (fun acc (ctrl, k, c) =>
          match acc.delayedTriggers.find? (fun dt =>
              dt.controller == ctrl && dt.kind == k && dt.cause == c) with
          | some dt => pushInBatch acc (GameEvent.delayedTriggerConsumed acc.turnNumber dt)
          | none => acc) g
      let preWaiting := g.waitingTriggers
      let (g, toEnqueue, _) := wts.foldl
        (fun (acc, q, coalesced) wt =>
          let key := (wt.source.id, wt.ability)
          let isSelfDealtDamage (t : WaitingTrigger) : Bool :=
            (t.pattern == .thisDealtDamage || t.pattern == .thisDealtNoncombatDamage) &&
              t.ability.grouping == .oncePerBatch
          let alreadyInPre :=
            isSelfDealtDamage wt &&
              preWaiting.any (fun t =>
                t.source.id == wt.source.id && t.ability == wt.ability &&
                  isSelfDealtDamage t)
          if alreadyInPre then
            if coalesced.contains key then
              (acc, q, coalesced)
            else
              let amt := wt.lastKnownPower.getD 0
              let wt' := acc.waitingTriggers.map (fun t =>
                if t.source.id == wt.source.id && t.ability == wt.ability &&
                    isSelfDealtDamage t then
                  { t with lastKnownPower := some (t.lastKnownPower.getD 0 + amt) }
                else t)
              let acc := pushInBatch acc (GameEvent.engine acc.turnNumber (.waitingTriggers wt'))
              (acc, q, coalesced.push key)
          else
            let srcSnap : EventObject :=
              if wt.source.id == noSourceSentinelId then
                { (acc.snapshot wt.source) with
                  id := none
                  controller := wt.source.controller.orElse (fun _ => some wt.controller) }
              else
                match acc.findLiveSourceObject? wt.source.id with
                | some cur => acc.snapshot cur
                | none => (acc.lastKnownBefore? wt.source.id).getD (acc.snapshot wt.source)
            let acc :=
              acc.recordTriggeredWithOrigin srcSnap wt.controller wt.ability batchId
            (acc, q.push wt, coalesced))
        (g, #[], (#[] : Array (ObjectId × TriggeredAbility)))
      if toEnqueue.isEmpty then g else g.enqueueWaitingTriggers toEnqueue

/-- Record a reflexive triggered ability when its embedded action occurs during
resolution (CR 603.12 / 603.3c–d): allocates a fresh `origin : BatchId`, records
`TriggerQueueEvent.triggered`, and enqueues `wt` onto `g.waitingTriggers`.
Skipped if `wt.controller` has already lost or left the game (CR 800.4d). -/
def recordReflexiveTrigger (g : Game) (wt : WaitingTrigger) : Game :=
  if !g.stillInGame wt.controller then g
  else
    let origin : BatchId :=
      match g.currentBatch with
      | some (bid, _) => bid
      | none => ⟨g.nextBatchId⟩
    let srcSnap : EventObject :=
      if wt.source.id == noSourceSentinelId then
        { (g.snapshot wt.source) with
          id := none
          controller := wt.source.controller.orElse (fun _ => some wt.controller) }
      else
        match g.findLiveSourceObject? wt.source.id with
        | some cur => g.snapshot cur
        | none => (g.lastKnownBefore? wt.source.id).getD (g.snapshot wt.source)
    let g := g.recordTriggeredWithOrigin srcSnap wt.controller wt.ability origin
    g.enqueueWaitingTriggers #[wt]

/-- Resolve `cause` within an active batch `batchCause?`, sharing the batch's
minted `EffectId` across all one-shot events in the batch (CR 610). -/
def resolveCauseInBatch (g : Game) (batchCause? : Option EventCause) :
    EventCause → EventCause × Option EffectId × Option EventCause
  | .oneShotEffect none src ctrl =>
    match batchCause? with
    | some (.oneShotEffect (some bid) bsrc bctrl) =>
      let c' := EventCause.oneShotEffect (some bid) (src.orElse (fun _ => bsrc)) (ctrl.orElse (fun _ => bctrl))
      (c', some bid, batchCause?)
    | some (.oneShotEffect none bsrc bctrl) =>
      let (c', bumpId?) :=
        g.resolveOneShotCause (.oneShotEffect none (src.orElse (fun _ => bsrc)) (ctrl.orElse (fun _ => bctrl)))
      (c', bumpId?, some c')
    | _ =>
      let (c', bumpId?) := g.resolveOneShotCause (.oneShotEffect none src ctrl)
      (c', bumpId?, batchCause?.orElse (fun _ => some c'))
  | .oneShotEffect (some bid) src ctrl =>
    let (c', bumpId?) := g.resolveOneShotCause (.oneShotEffect (some bid) src ctrl)
    let nextBatchCause? :=
      match batchCause? with
      | some (.oneShotEffect none _ _) | none => some c'
      | some bc => some bc
    (c', bumpId?, nextBatchCause?)
  | .replaced rep orig =>
    let (orig', bumpId?, nextBatchCause?) := g.resolveCauseInBatch batchCause? orig
    (.replaced rep orig', bumpId?, nextBatchCause?)
  | c =>
    let (c', bumpId?) := g.resolveOneShotCause c
    (c', bumpId?, batchCause?)

/-- Apply a single `.rules` `GameEvent` under `batchId`, updating `g.currentBatch`
if a fresh one-shot cause is minted. -/
def applySingleRulesEventInBatch (g : Game) (batchId : BatchId) (e : GameEvent) :
    Game × GameEvent :=
  let batchCause? := (g.currentBatch.map Prod.snd).join
  match e with
  | .engine .. =>
    let evIdx := g.events.size
    let g := g.pushEvent e
    (g.applyChange e.change (some evIdx), e)
  | .rules t r rawCause _ =>
    let (cause', bumpId?, nextBatchCause?) := g.resolveCauseInBatch batchCause? rawCause
    let r' : RulesEvent :=
      match r with
      | .zone (.moved before after fromZone toZone verb actor entersWith libPos) =>
        if after.id.isNone then
          let newId : ObjectId := ⟨g.nextObjectId⟩
          .zone (.moved before { after with id := some newId } fromZone toZone verb actor entersWith libPos)
        else r
      | .zone (.created object controller) =>
        if object.id.isNone then
          let newId : ObjectId := ⟨g.nextObjectId⟩
          .zone (.created { object with id := some newId } controller)
        else r
      | .stackObject (.copied original copy controller) =>
        if copy.id.isNone then
          let newId : ObjectId := ⟨g.nextObjectId⟩
          .stackObject (.copied original { copy with id := some newId } controller)
        else r
      | _ => r
    let e' : GameEvent := .rules t r' cause' (some batchId)
    let evIdx := g.events.size
    let g := g.pushEvent e'
    let g : Game :=
      { g with
        nextBatchId := max g.nextBatchId (batchId.raw + 1)
        currentBatch := g.currentBatch.map (fun (bid, _) => (bid, nextBatchCause?)) }
    let g := g.applyChange e'.change (some evIdx)
    let g :=
      match bumpId? with
      | some actualId => { g with nextEffectId := max g.nextEffectId (actualId.raw + 1) }
      | none => g
    (g, e')

/-- True while a CR 704.3 state-based action sweep is paused awaiting a
replacement or legend-rule choice. -/
def sbaPaused (g : Game) : Bool :=
  match g.pending with
  | .chooseReplacement .. | .chooseLegend .. => true
  | _ => false

/-- True while an open task, prompt, simultaneous player departure, or
`afterRandom` step remains in flight and may still remove another play-from-exile
permission or `mayCastExiledBySource` source before the transition completes. -/
def hasPendingPfeWork (g : Game) : Bool :=
  !g.tasks.isEmpty ||
    g.pending != .none ||
    g.players.any (fun pl => pl.lost && !pl.leftTheGame) ||
    g.continuations.any (fun f => f.afterRandom != .none)

/-- Flush `g.pendingPfeCheck` once outside any open batch and not paused on a
CR 616.1 / legend-rule choice: for each tracked exiled card `oid` that is still
live in `.exile` with neither an active play permission nor a living
`mayCastExiledBySource`, emit `EngineChange.logPlayFromExileExpired oid name`;
otherwise keep `oid` if `keepStillPlayable` and still live in `.exile`, or clear
it via `EngineChange.clearPfeCheck` (CR 611.2 / 701.18). -/
def flushPendingPfeCheck (g : Game) (keepStillPlayable : Bool := false) : Game :=
  if g.pendingPfeCheck.isEmpty || g.currentBatch.isSome || g.sbaPaused ||
      g.suppressInteractiveReplay then
    g
  else
    let recordEng (acc : Game) (c : EngineChange) : Game :=
      let ev := GameEvent.engine acc.turnNumber c
      let evIdx := acc.events.size
      (acc.pushEvent ev).applyChange ev.change (some evIdx)
    let ids := g.pendingPfeCheck
    let (g1, toClear) :=
      ids.foldl (fun (acc, clearAcc) oid =>
        match acc.findObject? oid with
        | some o =>
          if o.zone == .exile then
            if (acc.activePlayPermissions o).isEmpty &&
                !acc.livingPlayers.any (fun pl => acc.mayCastExiledBySource pl.id o) then
              (recordEng acc (.logPlayFromExileExpired oid (acc.name o)), clearAcc)
            else if keepStillPlayable then
              (acc, clearAcc)
            else
              (acc, clearAcc.push oid)
          else
            (acc, clearAcc.push oid)
        | none =>
          (acc, clearAcc.push oid)) (g, #[])
    if toClear.isEmpty then g1 else recordEng g1 (.clearPfeCheck toClear)

/-- Process one `GameEvent`, appending it to `g.events` and applying its
`GameChange`. When called outside an active batch, a `.rules` event forms its
own one-event batch and evaluates triggers immediately (CR 603.2c / 610). -/
def applyEvent (g : Game) (e : GameEvent) : Game :=
  match e with
  | .engine t (.materializeObject obj libPos isInitial) b =>
    let isInit := isInitial && (g.findObject? obj.id).isNone
    let e' : GameEvent := .engine t (.materializeObject obj libPos isInit) b
    let evIdx := g.events.size
    let g := g.pushEvent e'
    g.applyChange e'.change (some evIdx)
  | .engine .. =>
    let evIdx := g.events.size
    let g := g.pushEvent e
    g.applyChange e.change (some evIdx)
  | .rules .. =>
    match g.currentBatch with
    | some (batchId, _) =>
      (g.applySingleRulesEventInBatch batchId e).1
    | none =>
      let batchId : BatchId := ⟨g.nextBatchId⟩
      let pre : GameSnapshot := g
      let g0 := { g with currentBatch := some (batchId, none) }
      let (g1, e') := g0.applySingleRulesEventInBatch batchId e
      let g2 := { g1 with currentBatch := none }
      let g3 := g2.closeBatch pre batchId #[e']
      if g3.suppressInteractiveReplay then g3
      else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork)

/-- Record a change that happened. Replacements consult an event before
this, and do not record a change they replace (CR 614.6). -/
def record (g : Game) (e : GameEvent) : Game :=
  g.applyEvent e

/-- Add and process an `EngineChange` on the current turn. -/
def change (g : Game) (c : EngineChange) : Game :=
  g.record (GameEvent.engine g.turnNumber c)

/-- Replace the topmost `.interp` frame on `g.tasks` with `st'`. -/
def updateTopInterp (g : Game) (st' : InterpState) : Game := Id.run do
  let mut i := g.tasks.size
  while i > 0 do
    i := i - 1
    if let .interp _ := g.tasks[i]! then
      return g.change (.setTasks (g.tasks.set! i (.interp st')))
  return g

/-- Drop the topmost `.interp` frame from `g.tasks`. -/
def dropTopInterp (g : Game) : Game := Id.run do
  let mut i := g.tasks.size
  while i > 0 do
    i := i - 1
    if let .interp _ := g.tasks[i]! then
      return g.change (.setTasks (g.tasks.eraseIdxIfInBounds i))
  return g

/-- Transform the topmost `InterpCont` of the topmost `.interp` frame on `g.tasks`. -/
def modifyTopInterpCont (g : Game) (f : InterpCont → Option InterpCont) : Game :=
  match g.topInterp? with
  | none => g
  | some st =>
    match st.stack.back?.bind f with
    | none => g
    | some c' => g.updateTopInterp { st with stack := st.stack.pop.push c' }

/-- Deliver a boolean answer (and optional repetition count) to the topmost `TaskFrame.interp`. -/
def deliverBoolChoice (g : Game) (ans : Bool) (times : Nat := 1) : Game :=
  g.modifyTopInterpCont fun
    | .onBoolChoice onYes onNo _ _ thenIf? => some (.onBoolChoice onYes onNo (some ans) times thenIf?)
    | .afterOptionalCost who cost onYes onNo sIdx maxEx _ _ =>
      some (.afterOptionalCost who cost onYes onNo sIdx maxEx (some ans) times)
    | .unlessPays payer ifUnpaid _ => some (.unlessPays payer ifUnpaid (some ans))
    | .afterSplitPilePick p1 p2 d1 d2 cause _ =>
      some (.afterSplitPilePick p1 p2 d1 d2 cause (some ans))
    | .afterMayTransform oid cause _ =>
      some (.afterMayTransform oid cause (some ans))
    | .collectPlayersChoice mode cur rest ch dObj _ =>
      some (.collectPlayersChoice mode cur rest ch dObj (some ans))
    | _ => none

/-- Deliver chosen object IDs to the topmost `TaskFrame.interp`. -/
def deliverObjectsChoice (g : Game) (ids : Array ObjectId) : Game :=
  g.modifyTopInterpCont fun
    | .onObjectsChoice act _ => some (.onObjectsChoice act (some ids))
    | .collectPlayersChoice mode cur rest ch _ dBool =>
      some (.collectPlayersChoice mode cur rest ch (some ids) dBool)
    | _ => none

/-- Deliver a chosen branch index to the topmost `TaskFrame.interp`. -/
def deliverModeChoice (g : Game) (idx : Nat) : Game :=
  g.modifyTopInterpCont fun
    | .chooseBranch branches isLib _ recUnused =>
      some (.chooseBranch branches isLib (some idx) recUnused)
    | .afterLibraryTopBottom oid whose topPos verb mods cause _ =>
      some (.afterLibraryTopBottom oid whose topPos verb mods cause (some idx))
    | _ => none

/-- Merge a new `StepOutcome` override into an existing `bindClose` override so
distinct fields (e.g. tracked `excessDamage` and a later color/subtype/parity/player
choice within the same bound step) preserve each other. -/
def mergeStepOutcomeOverride (prev? : Option StepOutcome) (ov : StepOutcome) : StepOutcome :=
  match prev? with
  | none => ov
  | some prev =>
    { objects := if ov.objects.isEmpty then prev.objects else ov.objects
      players := if ov.players.isEmpty then prev.players else ov.players
      movedCount := if ov.movedCount == 0 then prev.movedCount else ov.movedCount
      createdCount := if ov.createdCount == 0 then prev.createdCount else ov.createdCount
      damageDealt := if ov.damageDealt == 0 then prev.damageDealt else ov.damageDealt
      excessDamage := max prev.excessDamage ov.excessDamage
      lifeChanged := if ov.lifeChanged == 0 then prev.lifeChanged else ov.lifeChanged
      countersChanged := if ov.countersChanged == 0 then prev.countersChanged else ov.countersChanged
      sumPower := if ov.sumPower == 0 then prev.sumPower else ov.sumPower
      chosenNumber := if ov.chosenNumber == 0 then prev.chosenNumber else ov.chosenNumber
      chosenSubtype? := ov.chosenSubtype? <|> prev.chosenSubtype?
      chosenColor? := ov.chosenColor? <|> prev.chosenColor?
      chosenParity? := ov.chosenParity? <|> prev.chosenParity?
      chosenKeywords := if ov.chosenKeywords.isEmpty then prev.chosenKeywords else ov.chosenKeywords
      succeeded := prev.succeeded || ov.succeeded }

/-- Deliver an explicit `StepOutcome` override into the nearest enclosing
`InterpCont.bindClose` frame (or topmost pending `.afterChoosePileSplitter` frame)
across suspended `TaskFrame.interp` frames on `g.tasks`, merging with any existing
override and returning `some g'` when updated. -/
def deliverStepOutcomeToInterp? (g : Game) (ov : StepOutcome) : Option Game := Id.run do
  let mut ti := g.tasks.size
  while ti > 0 do
    ti := ti - 1
    if let .interp st := g.tasks[ti]! then
      if let some (.afterChoosePileSplitter pc looked d1 d2 cause none) := st.stack.back? then
        if let some sp := ov.players[0]? then
          let st' := { st with stack := st.stack.pop.push (.afterChoosePileSplitter pc looked d1 d2 cause (some sp)) }
          return some (g.change (.setTasks (g.tasks.set! ti (.interp st'))))
      let mut si := st.stack.size
      while si > 0 do
        si := si - 1
        if let .bindClose v sIdx eid body prev? := st.stack[si]! then
          let merged := mergeStepOutcomeOverride prev? ov
          let st' := { st with stack := st.stack.set! si (.bindClose v sIdx eid body (some merged)) }
          return some (g.change (.setTasks (g.tasks.set! ti (.interp st'))))
  return none

/-- Deliver a decline/empty answer to the topmost `TaskFrame.interp`, dropping the
frame if `departingPlayer?` is its controller and no decline work, multi-player
choice continuation, or outer frames remain. -/
def deliverInterpDecline (g : Game) (departingPlayer? : Option PlayerId := none) : Game :=
  match g.topInterp? with
  | none => g
  | some st =>
    let hasRemainingWork : Bool :=
      match st.stack.back? with
      | some (.onBoolChoice _ onNo _ _ _) => onNo != .noop
      | some (.afterOptionalCost _ _ _ onNo _ _ _ _) => onNo != .noop
      | some (.unlessPays _ ifUnpaid _) => ifUnpaid != .noop
      | some (.collectPlayersChoice ..) => true
      | some (.afterAddManaLoop rem ..) =>
        rem.any fun pid => departingPlayer? != some pid && g.stillInGame pid
      | some (.afterExploreLoop rem _) =>
        rem.any fun oid =>
          (g.findObject? oid).any fun o =>
            let ctrl := (g.controllerOf o).getD o.owner
            departingPlayer? != some ctrl && g.stillInGame ctrl
      | _ => false
    if departingPlayer? == some st.ctx.controller && !hasRemainingWork &&
        st.isQueueEmpty && st.stack.size <= 1 then
      g.dropTopInterp
    else
      match st.stack.back? with
      | some (.onBoolChoice onYes onNo _ _ thenIf?) =>
        g.updateTopInterp { st with stack := st.stack.pop.push (.onBoolChoice onYes onNo (some false) 0 thenIf?) }
      | some (.chooseBranch ..) =>
        g.updateTopInterp { st with stack := st.stack.pop }
      | some (.afterChoosePileSplitter ..) =>
        g.updateTopInterp { st with stack := st.stack.pop }
      | some (.afterOptionalCost who cost onYes onNo sIdx maxEx _ _) =>
        g.updateTopInterp { st with stack := st.stack.pop.push (.afterOptionalCost who cost onYes onNo sIdx maxEx (some false) 0) }
      | some (.unlessPays payer ifUnpaid _) =>
        g.updateTopInterp { st with stack := st.stack.pop.push (.unlessPays payer ifUnpaid (some false)) }
      | some (.afterSplitPilePick p1 p2 d1 d2 cause _) =>
        g.updateTopInterp { st with stack := st.stack.pop.push (.afterSplitPilePick p1 p2 d1 d2 cause (some false)) }
      | some (.afterMayTransform oid cause _) =>
        g.updateTopInterp { st with stack := st.stack.pop.push (.afterMayTransform oid cause (some false)) }
      | some (.afterLibraryTopBottom oid whose topPos verb mods cause _) =>
        g.updateTopInterp { st with stack := st.stack.pop.push (.afterLibraryTopBottom oid whose topPos verb mods cause (some 0)) }
      | some (.onObjectsChoice act _) =>
        g.updateTopInterp { st with stack := st.stack.pop.push (.onObjectsChoice act (some #[])) }
      | some (.collectPlayersChoice mode cur rest ch _ _) =>
        let cur' := if departingPlayer?.isSome && cur == departingPlayer? then none else cur
        let livingRest := rest.filter fun pid => departingPlayer? != some pid && g.stillInGame pid
        let livingCh := ch.filter fun (pid, _) => departingPlayer? != some pid && g.stillInGame pid
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.collectPlayersChoice mode cur' livingRest livingCh (some #[]) (some false)) }
      | _ => g

/-- Record `EngineChange.pauseBatch` for `batchId` while keeping `snap` in
`Game.openBatch` without embedding board arrays in `Game.events` when
`snap.startIdx?` records the pre-batch event index. -/
def pauseBatchWithSnapshot (g : Game) (batchId : BatchId) (cause : Option EventCause)
    (snap : OpenBatchSnapshot) : Game :=
  match snap.startIdx? with
  | some sIdx =>
    ({ g with openBatch := snap }).change (.pauseBatch batchId cause (some sIdx) none)
  | none =>
    g.change (.pauseBatch batchId cause none (some snap))

/-- Push `frame` onto the top of the LIFO `g.tasks` stack. -/
def pushTask (g : Game) (frame : TaskFrame) : Game :=
  g.change (.pushTask frame)

/-- Push `frames` onto `g.tasks` so `frames[0]` runs first (LIFO order). -/
def pushTasks (g : Game) (frames : Array TaskFrame) : Game :=
  frames.foldr (fun f acc => acc.pushTask f) g

/-- Chain `frame` to run AFTER any tasks already queued inside the current
synchronous pause chain (`g.taskInsertBase` when inside a trampoline step or
player action; otherwise right above the topmost non-`.work` boundary so direct
helper calls unwind in FIFO order while executing LIFO from the back). -/
def chainTask (g : Game) (frame : TaskFrame) : Game :=
  let base : Nat :=
    match g.taskInsertBase with
    | some b => min b g.tasks.size
    | none =>
      Id.run do
        let mut i := g.tasks.size
        while i > 0 do
          match g.tasks[i - 1]! with
          | .work _ => i := i - 1
          | _ => break
        return i
  if base < g.tasks.size then g.change (.insertTask base frame)
  else g.change (.pushTask frame)

/-- Chain a `WorkStep` onto `g.tasks`. -/
def chainWork (g : Game) (step : WorkStep) : Game :=
  g.chainTask (.work step)

/-- Current active protected-prefix depth on `g.tasks` (`0` when no enclosing
trampoline or protected scope is active). -/
@[inline] def activeStopDepth (g : Game) : Nat :=
  g.taskStopDepths.back?.getD 0

/-- Push a protected-prefix depth onto `g.taskStopDepths`, clamped at or above
any enclosing `activeStopDepth` so nested drains can never lower an outer
trampoline's boundary. -/
def pushStopDepth (g : Game) (depth : Nat) : Game :=
  let eff := max g.activeStopDepth (min depth g.tasks.size)
  { g with taskStopDepths := g.taskStopDepths.push eff }

/-- Pop the topmost protected-prefix depth from `g.taskStopDepths`. -/
@[inline] def popStopDepth (g : Game) : Game :=
  { g with taskStopDepths := g.taskStopDepths.pop }

/-- Run `f` while tracking `g.tasks.size` live in `g.taskStopDepths`, returning
the updated game (with the pushed stop depth popped), the adjusted protected
prefix depth `stop`, and `f`'s result. -/
def withProtectedTaskPrefix {α : Type} (g : Game) (f : Game → Game × α) :
    Game × Nat × α :=
  let (g1, res) := f (g.pushStopDepth g.tasks.size)
  let stop := g1.activeStopDepth
  (g1.popStopDepth, stop, res)

/-- Monadic `Except` variant of `withProtectedTaskPrefix`. -/
def withProtectedTaskPrefixM {ε α : Type} (g : Game) (f : Game → Except ε (Game × α)) :
    Except ε (Game × Nat × α) := do
  let (g1, res) ← f (g.pushStopDepth g.tasks.size)
  let stop := g1.activeStopDepth
  return (g1.popStopDepth, stop, res)

/-- Insert a bottom-most `ControlDriver` at index `0` of `g.tasks`, shifting any
active `taskInsertBase` right by 1 so work chained in the current scope still
runs before the bottom-most driver. -/
def insertBottomDriver (g : Game) (d : ControlDriver) : Game :=
  let g' := g.change (.insertTask 0 (.driver d))
  match g.taskInsertBase with
  | some b => { g' with taskInsertBase := some (b + 1) }
  | none => g'

/-- Ensure `g.tasks` has a bottom-most control-flow owner; if none is present
(and `!g.over`), insert `.driver (.receivePriority (g.priorityInstead p))` at
index `0` so priority returns to `p` once all higher work completes (CR 117.3). -/
def ensureControlOwner (g : Game) (p : PlayerId) : Game :=
  if g.over || g.hasControlOwner then g
  else g.insertBottomDriver (.receivePriority (g.priorityInstead p))

/-- Insert `.driver .finishResolution` right above any bottom `.driver` frames
(below all `.work` / `.interp` / `.sbaFixpoint` frames) if not already present,
shifting `taskInsertBase` whenever the insertion is at or below it. -/
def ensureFinishResolutionDriver (g : Game) : Game :=
  if g.tasks.any (· == .driver .finishResolution) then g
  else
    let idx := Id.run do
      let mut i := 0
      while i < g.tasks.size do
        match g.tasks[i]! with
        | .driver _ => i := i + 1
        | _ => break
      return i
    let g' :=
      if idx < g.tasks.size then g.change (.insertTask idx (.driver .finishResolution))
      else g.change (.pushTask (.driver .finishResolution))
    match g.taskInsertBase with
    | some b => if idx ≤ b then { g' with taskInsertBase := some (b + 1) } else g'
    | none => g'

/-- Run `f` with a fresh synchronous task-chaining scope anchored at `g.tasks.size`,
restoring any outer `taskInsertBase` adjusted for task-stack shifts on return
(always `none` at rest). -/
def withFreshTaskScope {α : Type} (g : Game) (f : Game → Game × α) : Game × α :=
  let prev := g.taskInsertBase
  let preTasks := g.tasks
  let (g1, res) := f { g with taskInsertBase := some g.tasks.size }
  ({ g1 with taskInsertBase := prev.map (remapTaskInsertBase preTasks g1.tasks) }, res)

/-- Run `f` inside an active synchronous task-chaining scope, initializing
`taskInsertBase := some g.tasks.size` only if none is active yet. -/
def withTaskScopeReturn {α : Type} (g : Game) (f : Game → Game × α) : Game × α :=
  match g.taskInsertBase with
  | some _ => f g
  | none => g.withFreshTaskScope f

def withTaskScope (g : Game) (f : Game → Game) : Game :=
  (g.withTaskScopeReturn (fun g => (f g, ()))).1

def withTaskScopeM {ε : Type} (g : Game) (f : Game → Except ε Game) : Except ε Game := do
  match g.taskInsertBase with
  | some _ => f g
  | none =>
    let g1 ← f { g with taskInsertBase := some g.tasks.size }
    return { g1 with taskInsertBase := none }

/-- Push `frame` onto `g.tasks` and run `f` with a fresh task scope above it,
so any work chained by `f` runs before `frame`. -/
def withPushedTask (g : Game) (frame : TaskFrame) (f : Game → Game) : Game :=
  let g0 := g.pushTask frame
  (g0.withFreshTaskScope (fun g => (f g, ()))).1

/-- Push a delimited CR 734.1 `.proposalScope` frame paired with a captured
`ProposalCheckpoint` in `g.proposalCheckpoints`. -/
def pushProposalScope (g : Game) (caster : PlayerId) (onComplete : ProposalCompleteStep) : Game :=
  g.change (.pushProposalScope caster onComplete)

/-- Clear the topmost `.proposalScope` frame and its paired `ProposalCheckpoint`. -/
def clearProposalScope (g : Game) : Game :=
  g.change .clearProposalScope

/-- If the topmost `.proposalScope` is a nested mana-ability scope inside an
enclosing proposal, pop it once so reversal targets the enclosing proposal. -/
def popNestedManaProposalScope (g : Game) : Game :=
  if g.isNestedManaProposalScope then g.clearProposalScope else g

private def replayEventCore (g : Game) (e : GameEvent) : Game :=
  let evIdx := g.events.size
  let g := g.pushEvent e
  let g := g.applyChange e.change (some evIdx)
  match e with
  | .engine .. => g
  | .rules _ r cause batch =>
    let batchBump :=
      match batch with
      | some b => b.raw + 1
      | none => 0
    let extraBatch :=
      match r with
      | .triggerQueue (.triggered _ _ _ origin) => origin.raw + 1
      | _ => 0
    let nextBatch := max g.nextBatchId (max batchBump extraBatch)
    let nextEff :=
      match cause.oneShotEffectId? with
      | some eid => max g.nextEffectId (eid.raw + 1)
      | none => g.nextEffectId
    let curBatch :=
      match g.currentBatch with
      | some (bid, prevCause?) =>
        if batch == some bid then
          let (_, _, nextBatchCause?) := g.resolveCauseInBatch prevCause? cause
          some (bid, nextBatchCause?)
        else some (bid, prevCause?)
      | none => none
    { g with
      nextBatchId := nextBatch
      nextEffectId := nextEff
      currentBatch := curBatch }

/-- Replay a single recorded `GameEvent` envelope onto `g` without minting new
object/effect/batch ids or re-evaluating `closeBatch` triggers (CR 603.2). -/
def replayEvent (g : Game) (e : GameEvent) : Game :=
  let g :=
    match e with
    | .engine _ (.pauseBatch _ _ (some sIdx) none) _ =>
      if g.openBatch.startIdx? == some sIdx || sIdx == g.events.size then g
      else if sIdx < g.events.size then
        let preG := (g.events.extract 0 sIdx).foldl Game.replayEventCore {}
        { g with openBatch := preG.captureOpenBatchSnapshot }
      else g
    | _ => g
  g.replayEventCore e

/-- Deterministically reconstruct a `Game` from its recorded `GameEvent` stream,
starting from `init` (`({} : Game)` by default, matching `Start.startWithRng`). -/
def replayEvents (es : Array GameEvent) (init : Game := {}) : Game :=
  let neededStartIdxs : Array Nat :=
    es.foldl (fun acc ev =>
      match ev with
      | .engine _ (.pauseBatch _ _ (some sIdx) none) _ =>
        if acc.contains sIdx then acc else acc.push sIdx
      | _ => acc) #[]
  if neededStartIdxs.isEmpty then
    es.foldl Game.replayEventCore init
  else Id.run do
    let mut cur := init
    let mut snaps : Array (Nat × OpenBatchSnapshot) :=
      match init.openBatch.startIdx? with
      | some sIdx =>
        if neededStartIdxs.contains sIdx then #[(sIdx, init.openBatch)] else #[]
      | none => #[]
    for e in es do
      let curIdx := cur.events.size
      if neededStartIdxs.contains curIdx && !snaps.any (·.1 == curIdx) then
        snaps := snaps.push (curIdx, cur.captureOpenBatchSnapshot)
      match e with
      | .engine _ (.pauseBatch _ _ (some sIdx) none) _ =>
        match snaps.find? (·.1 == sIdx) with
        | some (_, snap) =>
          cur := ({ cur with openBatch := snap }).replayEventCore e
        | none =>
          cur := cur.replayEvent e
      | _ =>
        cur := cur.replayEventCore e
    return cur

/-- Close a synchronous (non-paused) outermost rules-event batch `batchId` that
started at `startIdx`, reconstructing its pre-batch `GameSnapshot` from
`g.openBatch` without emitting extra engine events. -/
private def finishOpenBatchSync (g : Game) (batchId : BatchId) (startIdx : Nat)
    (suppressInteractive : Bool := false) : Game :=
  let g2 :=
    { g with
      currentBatch := none
      openBatch := {}
      openBatchSuppressInteractive := false }
  let slice := g2.events.extract (min startIdx g2.events.size) g2.events.size
  let batchEvents := slice.filter (fun ev =>
    match ev.change with
    | .rules _ => ev.batch == some batchId
    | .engine _ => false)
  let g3 :=
    if suppressInteractive || g2.over || g2.suppressInteractiveReplay || batchEvents.isEmpty then g2
    else
      let pre : GameSnapshot := g.withOpenBatchSnapshot g.openBatch (eventsEnd? := some startIdx)
      g2.closeBatch pre batchId batchEvents
  if suppressInteractive || g3.suppressInteractiveReplay then g3
  else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork)

/-- Close a paused outermost rules-event batch `batchId` that started at `startIdx`,
clearing the journaled `pauseBatch` state via `EngineChange.clearPausedBatch` and
evaluating batch-level triggers once (CR 603.2c). -/
def finishOpenBatch (g : Game) (batchId : BatchId) (startIdx : Nat) : Game :=
  let openSnap := g.openBatch
  let g2 := g.change .clearPausedBatch
  let slice := g2.events.extract (min startIdx g2.events.size) g2.events.size
  let batchEvents := slice.filter (fun ev =>
    match ev.change with
    | .rules _ => ev.batch == some batchId
    | .engine _ => false)
  let g3 :=
    if g2.over || g2.suppressInteractiveReplay || batchEvents.isEmpty then g2
    else
      let pre : GameSnapshot := g.withOpenBatchSnapshot openSnap (eventsEnd? := some startIdx)
      g2.closeBatch pre batchId batchEvents
  if g3.suppressInteractiveReplay then g3
  else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork)

/-- Core batch runner (without `Movement`'s deferred `linkedExile` flush): run `f`
inside a simultaneous rules-event batch (CR 603.2c / 608.2c / 704.3).
If a batch is already active on `g`, `f` joins the enclosing batch; otherwise a
new `BatchId` is opened (advancing `nextBatchId` only if an event uses `batchId`
or the batch pauses) and triggers are evaluated once when `f` completes (or
after `Pending.chooseReplacement` finishes if `f` pauses for a replacement choice). -/
def withBatchCoreReturn {α : Type} (g : Game) (cause : Option EventCause := none)
    (f : Game → Game × α) (suppressInteractive : Bool := false) : Game × α :=
  let isPausePending : Pending → Bool
    | .chooseReplacement .. | .chooseLegend .. => true
    | _ => false
  let isPauseTask : TaskFrame → Bool
    | .work _ | .sbaFixpoint _ => true
    | _ => false
  let quiet0 := suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay
  match g.currentBatch with
  | some (batchId, prevCause?) =>
    let mergedCause? := prevCause?.orElse (fun _ => cause)
    let wasPaused := isPausePending g.pending
    let (g1, res) := f
      { g with
        currentBatch := some (batchId, mergedCause?)
        openBatchSuppressInteractive := quiet0 }
    let g2 :=
      match g1.currentBatch with
      | none =>
        { g1 with openBatchSuppressInteractive := false }
      | some _ =>
        let nowPaused := isPausePending g1.pending
        let innerOpenedPause :=
          (!wasPaused && nowPaused) ||
            (g1.pending != .none &&
              g1.tasks.filter isPauseTask != g.tasks.filter isPauseTask)
        let innerEndCause? := (g1.currentBatch.map Prod.snd).join
        let targetCause? : Option EventCause :=
          if innerOpenedPause then innerEndCause?
          else if prevCause?.isNone && cause.isSome then none
          else innerEndCause?
        let replayedPausedBatch? : Option (BatchId × Option EventCause) := Id.run do
          let mut pauseIdx? : Option (Nat × BatchId × Option EventCause) := none
          let mut i := g1.events.size
          while i > 0 do
            i := i - 1
            match g1.events[i]!.change with
            | .engine .clearPausedBatch => return none
            | .engine (.pauseBatch bid c ..) =>
              pauseIdx? := some (i, bid, c)
              break
            | _ => pure ()
          match pauseIdx? with
          | none => return none
          | some (pIdx, bid0, c0) =>
            let mut cur : BatchId × Option EventCause := (bid0, c0)
            for j in [pIdx + 1 : g1.events.size] do
              match g1.events[j]! with
              | .engine _ (.setPausedBatchCause c') _ =>
                cur := (cur.1, c')
              | .rules _ _ evCause evBatch =>
                if evBatch == some cur.1 then
                  let (_, _, nextC?) := g1.resolveCauseInBatch cur.2 evCause
                  cur := (cur.1, nextC?)
              | _ => pure ()
            return some cur
        let g2Core :=
          match replayedPausedBatch? with
          | some (pBid, pCause?) =>
            if pBid == batchId && pCause? != targetCause? then
              g1.change (.setPausedBatchCause targetCause?)
            else
              { g1 with currentBatch := some (batchId, targetCause?) }
          | none =>
            { g1 with currentBatch := some (batchId, targetCause?) }
        { g2Core with openBatchSuppressInteractive := g.openBatchSuppressInteractive }
    (g2, res)
  | none =>
    let batchId : BatchId := ⟨g.nextBatchId⟩
    let startIdx := g.events.size
    let preSnap := g.captureOpenBatchSnapshot
    let g0 :=
      { g with
        currentBatch := some (batchId, cause)
        openBatch := preSnap
        openBatchSuppressInteractive := quiet0 }
    let (g1, res) := f g0
    let noInteractive := quiet0 || g1.over || g1.suppressInteractiveReplay
    let keepOpen :=
      !noInteractive &&
        match g1.pending with
        | .chooseReplacement .. | .chooseLegend .. => true
        | .none => false
        | _ => g1.tasks.filter isPauseTask != g.tasks.filter isPauseTask
    if keepOpen then
      let batchCause? := (g1.currentBatch.map Prod.snd).join
      let g2 := g1.pauseBatchWithSnapshot batchId batchCause? preSnap
      (g2.chainWork (.closeBatch batchId startIdx), res)
    else
      (g1.finishOpenBatchSync batchId startIdx
        (suppressInteractive := suppressInteractive || g.openBatchSuppressInteractive || g1.suppressInteractiveReplay), res)

/-- Core batch runner (without `Movement`'s deferred `linkedExile` flush). -/
def withBatchCore (g : Game) (cause : Option EventCause := none) (f : Game → Game)
    (suppressInteractive : Bool := false) : Game :=
  (g.withBatchCoreReturn cause (fun g => (f g, ())) (suppressInteractive := suppressInteractive)).1

/-- Bracket a single mana ability or cost action executed during a spell/ability
proposal with `EngineChange.beginProposalAction` / `endProposalAction` so
`reverseToProposalCheckpoint?` reverses or retains the entire action as a unit (CR 734.1). -/
def withProposalAction (g : Game) (kind : ProposalActionKind) (f : Game → Game) : Game :=
  if !g.hasProposalScope then f g
  else
    let g0 := g.change (.beginProposalAction kind)
    let g1 := f g0
    if !g1.hasProposalScope || (g.proposedSpell.isSome && g1.proposedSpell.isNone) then
      g1
    else if g1.sbaPaused then
      g1.chainWork (.endProposalAction false)
    else
      g1.change .endProposalAction

/-- Monadic `Except` variant of `withProposalAction`: emits `beginProposalAction` /
`endProposalAction` around `f` when `g.hasProposalScope`, propagating `.error` untouched. -/
def withProposalActionM {ε : Type} (g : Game) (kind : ProposalActionKind)
    (f : Game → Except ε Game) : Except ε Game := do
  if !g.hasProposalScope then f g
  else
    let g0 := g.change (.beginProposalAction kind)
    let g1 ← f g0
    if !g1.hasProposalScope || (g.proposedSpell.isSome && g1.proposedSpell.isNone) then
      return g1
    else if g1.sbaPaused then
      return g1.chainWork (.endProposalAction false)
    else
      return g1.change .endProposalAction

/-- Forward reference to `Movement.flushQueuedLinkedExile` (resolved at link time via `@[export]`). -/
@[extern "mtg_game_flush_queued_linked_exile"]
opaque flushQueuedLinkedExileFwd (g : Game) (suppressInteractive : Bool := false) : Game := g

/-- Forward reference to `Trampoline.runUntilIdleOrPrompt` (resolved at link time via `@[export]`). -/
@[extern "mtg_game_run_until_idle_or_prompt"]
opaque runUntilIdleOrPromptFwd (g : Game) (stopDepth : Nat := 0) : Game := g

/-- Ensure a bottom-most priority owner for `p`; if `g.tasks` was empty before
ensuring the owner and no prompt is open, drain the newly inserted priority
driver immediately without popping pre-existing frames from an enclosing stack. -/
def ensureControlOwnerAndDrainIfIdle (g : Game) (p : PlayerId) : Game :=
  if g.over then g
  else
    let wasEmpty := g.tasks.isEmpty
    let g := g.ensureControlOwner p
    if wasEmpty && g.pending == .none && g.afterRandom == .none && !g.sbaPaused then
      g.runUntilIdleOrPromptFwd 0
    else g


/-- Commit a batch of simultaneous rules events with explicit per-event causes
under a single `BatchId`, then evaluate batch-level triggers once (CR 603.2c / 704.3). -/
def commitBatchWithCauses (g : Game) (events : Array (EventCause × RulesEvent)) : Game :=
  if events.isEmpty then g
  else
    g.withBatchCore none (fun g =>
      events.foldl (fun acc (cause, r) =>
        acc.record (GameEvent.rules acc.turnNumber r cause)) g)

/-- Commit a batch of simultaneous rules events sharing `cause` and a single
`BatchId` (CR 608.2c / 610). Resolves `g.resolveOneShotCause cause` once so every
event of a one-shot instruction shares one `EffectId` and one `BatchId`. -/
def commitBatch (g : Game) (cause : EventCause) (events : Array RulesEvent) : Game :=
  if events.isEmpty then g
  else
    let (cause', _) := g.resolveOneShotCause cause
    g.commitBatchWithCauses (events.map (fun r => (cause', r)))

/-- Run `f` under an active resolving context `(src, ctrl)` (CR 608 / 610.1),
pushing a `ContinuationFrame` for the resolution and popping it if no pending
choice or random continuation remains open. -/
def withResolvingContext (g : Game) (src : Option ObjectId) (ctrl : PlayerId)
    (f : Game → Game) : Game :=
  let prevDepth := g.continuations.size
  let g := f (g.change (.pushContinuationFrame { resolvingContext := some (src, ctrl) }))
  if g.pending != .none || g.afterRandom != .none then g
  else if g.continuations.size > prevDepth then g.change .popContinuationFrame
  else g

/-- Ensure a `ContinuationFrame` exists for continuation-scoped scratch fields
without fabricating a `resolvingContext`, popping it if no pending choice or
`afterRandom` continuation remains open. -/
def withContinuationFrame (g : Game) (f : Game → Game) : Game :=
  if !g.continuations.isEmpty then f g
  else
    let prevDepth := g.continuations.size
    let g := f (g.change (.pushContinuationFrame {}))
    if g.pending != .none || g.afterRandom != .none then g
    else if g.continuations.size > prevDepth then g.change .popContinuationFrame
    else g

/-- Resolving one-shot cause for a player action when an active batch or
resolving spell/ability is present (`none` on a quiet board so non-resolving
helpers do not allocate an `EffectId`; CR 610.1). -/
def resolvingOneShotCause (g : Game) (p : PlayerId)
    (source : Option ObjectId := none) : Option EventCause :=
  match g.currentBatch with
  | some (_, some (.oneShotEffect bid bsrc bctrl)) =>
    some (.oneShotEffect bid (bsrc.orElse (fun _ => source)) (bctrl.orElse (fun _ => some p)))
  | some (_, some bc) => some bc
  | _ =>
    match g.currentResolvingContext? with
    | some (s, c) =>
      some (.oneShotEffect none (source.orElse (fun _ => s)) (c.orElse (fun _ => some p)))
    | none => none

/-- Resolving one-shot cause when a spell or ability is actively resolving,
or `defaultCause` on a quiet board so non-resolving helpers never consume an
`EffectId` (CR 610.1). -/
def resolvingOrRuleCause (g : Game) (p : PlayerId)
    (source : Option ObjectId := none)
    (defaultCause : EventCause := .gameRule .spellCast) : EventCause :=
  (g.resolvingOneShotCause p source).getD defaultCause

/-- Record `PlayerEvent.manaAdded` for `units` on `p` (skipping empty arrays; CR 106.4). -/
def addManaUnits (g : Game) (p : PlayerId) (units : Array ManaUnit)
    (cause : Option EventCause := none) : Game :=
  if !g.stillInGame p || units.isEmpty then g
  else
    let units :=
      units.map fun u =>
        let isTreasureSrc : Bool :=
          u.fromTreasure ||
            match u.source with
            | some srcId =>
              match g.findObject? srcId with
              | some src =>
                if src.isOnBattlefield then g.hasSubtype src .treasure
                else GameEvent.isTreasureSourceInLog g.events srcId
              | none => GameEvent.isTreasureSourceInLog g.events srcId
            | none => false
        { u with fromTreasure := isTreasureSrc }
    let c := cause.orElse (fun _ => g.resolvingOneShotCause p (units[0]?.bind (·.source)))
    g.record (GameEvent.manaAdded g.turnNumber p units (cause := c))

/-- Record `PlayerEvent.manaAdded` for `n` mana of type `t` on `p` (CR 106.4 / 106.6). -/
def addMana (g : Game) (p : PlayerId) (t : ManaType) (n : Nat := 1)
    (source : Option ObjectId := none)
    (restriction : Option ManaSpendRestriction := none)
    (riders : Array SpellRiderSpec := #[])
    (cause : Option EventCause := none)
    (fromTreasure : Bool := false) : Game :=
  if n == 0 then g
  else
    let units := Array.replicate n { mana := t, source, restriction, riders, fromTreasure }
    g.addManaUnits p units (cause := cause.orElse (fun _ => g.resolvingOneShotCause p source))

/-- Resolving one-shot cause for a batch when a spell or ability is actively
resolving, or `none` when called outside a resolving context (CR 608.2c / 610.1). -/
def resolvingBatchCause (g : Game) (p : PlayerId)
    (source : Option ObjectId := none) : Option EventCause :=
  g.currentResolvingContext?.map fun (src, ctrl) =>
    .oneShotEffect none (source.orElse (fun _ => src)) (ctrl.orElse (fun _ => some p))

/-- Allocate a one-shot `EventCause` for a delayed triggered ability (CR 603.7)
or linked-exile return (CR 610.3), bumping `g.nextEffectId` so the stored cause
carries the `EffectId` allocated when the delay or link was set up. -/
def allocDelayedCause (g : Game) (fallbackCtrl : Option PlayerId := none)
    (source : Option ObjectId := none) : Game × EventCause :=
  let (src, ctrl) :=
    match g.currentResolvingContext? with
    | some (s, c) => (source.orElse (fun _ => s), c.orElse (fun _ => fallbackCtrl))
    | none => (source, fallbackCtrl)
  let id : EffectId := ⟨g.nextEffectId⟩
  let g := g.change (.nextEffectId (g.nextEffectId + 1))
  (g, .oneShotEffect (some id) src ctrl)

/-- Record and apply the creation of a delayed triggered ability (CR 603.7). -/
def registerDelayedTrigger (g : Game) (dt : DelayedTrigger) : Game :=
  if !g.stillInGame dt.controller then g
  else g.record (GameEvent.delayedTriggerCreated g.turnNumber dt)

/-- Add and process a sequence of `EngineChange`s on the current turn. -/
def changes (g : Game) (cs : Array EngineChange) : Game :=
  cs.foldl Game.change g

/-- Remove any `ReplacementId`s that were applied during an event from
`g.replacementOrder` so player preferences apply only to the current event
and do not stick across subsequent events (CR 616.1). -/
def consumeReplacementOrder (g : Game) (applied : Array ReplacementId) : Game :=
  if g.replacementOrder.isEmpty || applied.isEmpty then g
  else
    let next := g.replacementOrder.filter fun prefId =>
      !applied.contains prefId &&
        !(prefId.counterKind.isNone &&
          applied.any (fun cid => { cid with counterKind := none } == prefId))
    if next == g.replacementOrder then g
    else g.change (.replacementOrder next)

/-- Open `Pending.chooseReplacement` for `chooser` over `choices` and chain
`step` onto `g.tasks` so `Action.chooseReplacement` can resume the event once
the player chooses (CR 616.1). -/
def promptChooseReplacement (g : Game) (chooser : PlayerId)
    (choices : Array ReplacementId) (step : WorkStep)
    (suppressInteractive : Bool := false) : Game :=
  if suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay then
    g
  else
    (g.change (.pending (.chooseReplacement chooser choices))).chainWork step

/-- Add and process a `PlayerChange` for `p`. -/
def changePlayer (g : Game) (p : PlayerId) (c : PlayerChange) : Game :=
  g.change (.player p c)

/-- Add and process a `ProposalChange` on the current proposed spell or ability. -/
def changeProposal (g : Game) (c : ProposalChange) : Game :=
  g.change (.proposal c)

/-- Add and process multiple `ProposalChange`s on the current proposed spell or ability. -/
def changeProposals (g : Game) (cs : Array ProposalChange) : Game :=
  g.change (.proposalChanges cs)

def logMsg (g : Game) (msg : String) : Game :=
  g.change (.logMsg msg)

/-- Update `lastKnownPower` / `lastKnownToughness` on the `StackEntry` for `objectId`. -/
def setStackEntryLastKnown (g : Game) (objectId : ObjectId)
    (lastKnownPower : Option Int := none) (lastKnownToughness : Option Int := none) : Game :=
  if g.stack.any (·.objectId == objectId) &&
      (lastKnownPower.isSome || lastKnownToughness.isSome) then
    g.change (.stackEntry objectId (.lastKnownPT lastKnownPower lastKnownToughness))
  else g

/-- The object a continuous effect applies to (or the source for an object-scoped
permission/rule). `none` for effects on players or the whole game. -/
def effectObject? : ContinuousEffectSpec → Option ObjectId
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

/-- A continuous effect on an object that lasts until end of turn and ends in
the cleanup step (CR 514.2). -/
def effectEndsAtCleanup : ContinuousEffectSpec → Bool
  | .layered _ (.copy ..) _ | .layered _ (.control _) _ => false
  | .layered _ _ .untilEndOfTurn => true
  | .permission _ _ .untilEndOfTurn => true
  | .gameRule _ .untilEndOfTurn => true
  | .replacement _ .untilEndOfTurn | .prevention _ .untilEndOfTurn => true
  | _ => false

/-- The active continuous effect recorded under `eid`, if any. -/
def activeEffect? (g : Game) (eid : EffectId) : Option ContinuousEffect :=
  (g.activeEffects.find? (·.1 == eid)).map (·.2)

/-- Whether `id` is currently being attacked as a planeswalker or battle. -/
def isBeingAttacked (g : Game) (id : ObjectId) : Bool :=
  g.battlefield.any (fun x =>
    x.status.attacking &&
      (x.status.attackingTarget == some (.planeswalker id) ||
       x.status.attackingTarget == some (.battle id)))

/-- Whether `id` was removed from combat during the current combat phase (CR 506.4). -/
def removedFromCombatThisCombat (g : Game) (id : ObjectId) : Bool :=
  Id.run do
    let mut idx := g.events.size
    while idx > 0 do
      idx := idx - 1
      let ev := g.events[idx]!
      match ev.change with
      | .rules (.turn (.stepBegan .beginningOfCombat _))
      | .rules (.turn (.phaseBegan .combat))
      | .rules (.turn (.turnBegan _ _)) =>
        return false
      | .rules (.combat (.removedFromCombat snap)) =>
        if snap.id == some id then return true
      | _ => pure ()
    return false

/-- Remove `o` from combat (CR 506.4). -/
def removeFromCombat (g : Game) (o : GameObject) (cause : Option EventCause := none) : Game :=
  if o.status.attacking || !o.status.blocking.isEmpty || o.status.blocked ||
      g.isBeingAttacked o.id then
    g.record (GameEvent.removedFromCombat g.turnNumber (g.snapshot o)
      (cause := g.resolveOptionalCause cause (fallbackCtrl := g.controllerOf o)))
  else g

/-- Capture lightweight per-battlefield-object controller state before a
control-changing transition so CR 800.4c / 506.4 reconciliation runs without
historical event replay. -/
def capturePreControlSnapshot (g : Game) : Array PreControlEntry :=
  (g.zoneObjects .battlefield).map fun o =>
    { id := o.id
      onBattlefield := o.isOnBattlefield
      controller? := g.controllerOf o
      phasedOutController? := o.status.phasedOutController
      hadControlEffect := !(g.appliedControlEffectIds o).isEmpty }

/-- Remove any battlefield permanent from combat whose controller changed
relative to `preCtrls` (CR 506.4). -/
def removeFromCombatOnControlChangeWithSnapshot (preCtrls : Array PreControlEntry)
    (post : Game) (cause : Option EventCause := none) : Game :=
  post.battlefield.foldl (fun acc o =>
    let preCtrl? :=
      match preCtrls.find? (·.id == o.id) with
      | some entry => entry.controller?
      | none => post.controllerOf o
    if preCtrl? != post.controllerOf o then
      match acc.findObject? o.id with
      | some cur => acc.removeFromCombat cur (cause := cause)
      | none => acc
    else acc) post

/-- Remove any battlefield permanent from combat whose controller changed
between `pre` and `post` (CR 506.4). -/
def removeFromCombatOnControlChange (pre post : Game)
    (cause : Option EventCause := none) : Game :=
  removeFromCombatOnControlChangeWithSnapshot pre.capturePreControlSnapshot post (cause := cause)

/-- Players currently tied for most life. -/
def playersWithMostLife (g : Game) : Array PlayerId :=
  let living := g.livingPlayers
  match living[0]? with
  | none => #[]
  | some first =>
    let best := living.foldl (fun acc pl => max acc pl.life) first.life
    living.filter (fun pl => pl.life == best) |>.map (·.id)

/-- `id` is a permanent that was cast for its impending cost (CR 702.176,
ruling 970). -/
def loggedCastForImpending (g : Game) (id : ObjectId) : Bool :=
  GameEvent.castForImpending g.events id

/-- Record `CombatEvent.becameAttacking` for `id` targeting `target` (defaulting
to `id`'s opponent) when a legal attack target exists (CR 508.4 / 810.7). -/
def markAttacking (g : Game) (id : ObjectId) (target : Option AttackTarget := none)
    (cause : Option EventCause := some (.turnBased .declareAttackers)) : Game :=
  match g.findObject? id with
  | some o =>
    let ctrl := (g.controllerOf o).getD g.activePlayer
    let tgt? : Option AttackTarget :=
      match target with
      | some (.player p) =>
        if g.stillInGame p then some (.player p)
        else (g.defaultAttackOpponent? ctrl).map .player
      | some (.planeswalker pwId) =>
        if (g.findObject? pwId).any (fun pw => pw.isOnBattlefield && g.isPlaneswalker pw) then
          some (.planeswalker pwId)
        else (g.defaultAttackOpponent? ctrl).map .player
      | some (.battle bId) =>
        if (g.findObject? bId).any (·.isOnBattlefield) then some (.battle bId)
        else (g.defaultAttackOpponent? ctrl).map .player
      | none =>
        (g.defaultAttackOpponent? ctrl).map .player
    match tgt? with
    | none => g
    | some tgt =>
      let effCause :=
        g.resolveOptionalCause cause (fallbackSrc := some id)
          (defaultCause := .turnBased .declareAttackers)
      let othersAttacking :=
        g.battlefield.any fun x => x.id != o.id && x.status.attacking
      let snap :=
        { g.snapshot o with
          attacking := true
          attackingTarget := some tgt
          attackingAlone := !othersAttacking }
      g.record (GameEvent.becameAttacking g.turnNumber snap tgt (cause := effCause))
  | none => g

/-- Record `CombatEvent.blockersDeclared` for `id` blocking `attackers` (CR 509.1g). -/
def markBlocking (g : Game) (id : ObjectId) (attackers : Array ObjectId)
    (cause : Option EventCause := some (.turnBased .declareBlockers)) : Game :=
  match g.findObject? id with
  | some o =>
    let p := (g.controllerOf o).getD o.owner
    let snap := g.snapshot o
    g.record (GameEvent.blockersDeclared g.turnNumber p (attackers.map (fun a => (snap, a)))
      (cause := cause))
  | none => g

/-- Record `CombatEvent.becameBlocked` for `id` (CR 509.1h). -/
def markBlocked (g : Game) (id : ObjectId) (blockers : Array ObjectId := #[])
    (cause : Option EventCause := some (.turnBased .declareBlockers)) : Game :=
  match g.findObject? id with
  | some o =>
    let snap := { g.snapshot o with blocked := true }
    g.record (GameEvent.becameBlocked g.turnNumber snap blockers (cause := cause))
  | none => g

/-- Record that combat damage was dealt to `p`. -/
def noteCombatDamageTo (g : Game) (p : PlayerId) (source : EventObject)
    (cause : Option EventCause := none) : Game :=
  let effCause :=
    g.resolveOptionalCause cause (fallbackSrc := source.id)
      (defaultCause := .turnBased (.assignCombatDamage false))
  g.record (GameEvent.damagedPlayer g.turnNumber source p 1 true (cause := effCause))

/-- Begin a `ResolutionChoice` for `p`, opening a `ContinuationFrame` if none is active. -/
def beginResolutionChoice (g : Game) (p : PlayerId) (choice : ResolutionChoice) (msg : String := "") : Game :=
  let g :=
    if g.continuations.isEmpty then g.change (.pushContinuationFrame {})
    else g
  let g := g.change (.pending (.resolutionChoice p choice))
  if msg.isEmpty then g else g.logMsg msg

/-- Append departed player `p` to any `.restorePending`, `.sbaFixpoint`, or
`.concedeTail` frame on `g.tasks` so prompt restoration re-runs
`redirectPendingAfterLeave` after pauses finish (CR 616.1 / 800.4). -/
def appendDepartedToTasks (g : Game) (p : PlayerId) : Game :=
  let nextTasks := g.tasks.map (·.appendDeparted p)
  if nextTasks == g.tasks then g
  else g.change (.setTasks nextTasks)

def appendDepartedManyToTasks (g : Game) (dep : Array PlayerId) : Game :=
  if dep.isEmpty then g
  else
    let nextTasks := g.tasks.map (TaskFrame.appendDepartedMany dep)
    if nextTasks == g.tasks then g
    else g.change (.setTasks nextTasks)

end Game
end Mtg.Engine
