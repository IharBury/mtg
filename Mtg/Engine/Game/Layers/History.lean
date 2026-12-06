import Mtg.Engine.Game.State.Core
import Mtg.Engine.Game.Event.TurnQueries

/-!
# Event-Index History, Phasing & Duration Queries (`Game.Layers.History`)

Event-index phasing/zone/counter/tapped/duration look-back queries
(`effectCreatedInfo?`, `objectZoneAndPhasedOutAt?`, `objectCounterCountAt`,
`objectTappedAt`, `durationActiveAt`, `durationActiveContinuouslySince`,
`effectPhasingAllows`), logged turn/activation/combat history queries, and
player/defending-player helpers.
-/

namespace Mtg.Engine
namespace Game

private def isOneShotEffectCause : EventCause → Bool
  | .oneShotEffect .. => true
  | .replaced _ orig => isOneShotEffectCause orig
  | _ => false

/-- `(createdIdx, cause)` recorded on `ContinuousEffectEvent.created` for `eid` (CR 611.2b–c). -/
def effectCreatedInfo? (g : Game) (eid : EffectId) : Option (Nat × EventCause) :=
  let ix := g.stateIndex
  match ix.effectCreatedIdx? eid with
  | some i =>
    if h : i < g.events.size then
      match g.events[i] with
      | .rules _ (.continuousEffect (.created id _)) cause _ =>
        if id == eid then some (i, cause) else none
      | _ => none
    else none
  | none =>
    if ix.indexedEventsSize == g.events.size then none
    else Id.run do
      for rev in [0:g.events.size] do
        let i := g.events.size - 1 - rev
        match g.events[i]! with
        | .rules _ (.continuousEffect (.created id _)) cause _ =>
          if id == eid then return some (i, cause)
        | _ => pure ()
      return none

/-- Pre-event `EventObject` snapshot recorded for `oid` on `ch`, if any (CR 113.7a). -/
private def eventObjectPreSnapshotOf? (ch : GameChange) (oid : ObjectId) : Option EventObject :=
  match ch with
  | .rules (.permanent (.counters (.object eo) ..))
  | .rules (.permanent (.tapped eo _))
  | .rules (.permanent (.untapped eo))
  | .rules (.permanent (.phasedOut eo _))
  | .rules (.permanent (.phasedIn eo _))
  | .rules (.permanent (.transformed eo _))
  | .rules (.permanent (.turnedFaceUp eo))
  | .rules (.permanent (.turnedFaceDown eo))
  | .rules (.permanent (.attached eo _ _))
  | .rules (.permanent (.unattached eo _))
  | .rules (.permanent (.designation eo _ _))
  | .rules (.combat (.becameAttacking eo _))
  | .rules (.combat (.becameBlocked eo _))
  | .rules (.combat (.remainedUnblocked eo))
  | .rules (.combat (.removedFromCombat eo))
  | .rules (.cast (.spellCast eo ..))
  | .rules (.cast (.abilityActivated _ eo ..))
  | .rules (.triggerQueue (.triggered eo ..))
  | .rules (.triggerQueue (.putOnStack _ eo ..))
  | .rules (.stackObject (.resolved eo ..))
  | .rules (.stackObject (.removedOnResolution eo))
  | .rules (.zone (.ceasedToExist eo)) =>
    if eo.id == some oid then some eo else none
  | .rules (.zone (.moved before _ ..)) =>
    if before.id == some oid then some before else none
  | .rules (.combat (.attackersDeclared _ decls)) =>
    decls.findSome? (fun (eo, _) => if eo.id == some oid then some eo else none)
  | .rules (.combat (.blockersDeclared _ decls)) =>
    decls.findSome? (fun (eo, _) => if eo.id == some oid then some eo else none)
  | .rules (.damage (.dealt pkts)) =>
    (pkts.findSome? fun pkt =>
      match pkt.recipient with
      | .permanent eo | .battle eo => if eo.id == some oid then some eo else none
      | .player _ => none).orElse fun _ =>
      pkts.findSome? (fun pkt => if pkt.source.id == some oid then some pkt.source else none)
  | .rules (.damage (.prevented src rec _)) =>
    match rec with
    | .permanent eo | .battle eo =>
      if eo.id == some oid then some eo
      else if src.id == some oid then some src
      else none
    | .player _ =>
      if src.id == some oid then some src else none
  | _ => none

private def abilitySourceLiveAt (g : Game) (evIdx : Nat) (eo : EventObject)
    (oid : ObjectId) : Bool := Id.run do
  if eo.id != some oid then return false
  match eo.zone with
  | .outside _ => return false
  | _ => pure ()
  if eo.zone == .battlefield && eo.name.isEmpty && eo.types.isEmpty &&
      eo.printed.isNone && !eo.faceDown then
    return false
  let mut b := min evIdx g.events.size
  while b > 0 do
    b := b - 1
    match g.events[b]!.change with
    | .rules (.zone (.ceasedToExist x)) =>
      if x.id == some oid then return false
    | .rules (.zone (.moved before after _ toZ ..)) =>
      if after.id == some oid then return toZ == eo.zone
      if before.id == some oid then return false
    | .rules (.zone (.created x _)) =>
      if x.id == some oid then return x.zone == eo.zone
    | .engine (.materializeObject obj _ _) =>
      if obj.id == oid then return obj.zone == eo.zone
    | .rules (.cast (.proposed obj ..)) =>
      if obj == oid then return eo.zone == .stack
    | .rules (.triggerQueue (.putOnStack stObj src ..)) =>
      if stObj == oid && src.id != some oid then return eo.zone == .stack
    | .rules (.cast (.abilityActivated ab src _ (.nonMana ..))) =>
      if ab == oid && src.id != some oid then return eo.zone == .stack
    | .rules (.stackObject (.copied orig copy _)) =>
      if copy.id == some oid && copy.id != some orig then return eo.zone == .stack
    | _ => pure ()
  for k in [evIdx + 1 : g.events.size] do
    match g.events[k]!.change with
    | .rules (.zone (.ceasedToExist x)) =>
      if x.id == some oid then return x.zone == eo.zone
    | .rules (.zone (.moved before after fromZ ..)) =>
      if before.id == some oid then return fromZ == eo.zone
      if after.id == some oid then return false
    | .rules (.zone (.created x _)) =>
      if x.id == some oid then return false
    | .engine (.materializeObject obj _ isInitial) =>
      if obj.id == oid then
        return !isInitial
    | _ => pure ()
  return (g.findObject? oid).any (fun cur => cur.zone == eo.zone)

private def eventObjectIsLiveSubject (g : Game) (evIdx : Nat) (ch : GameChange)
    (oid : ObjectId) : Bool :=
  match ch with
  | .rules (.permanent (.designation eo .ringBearer false)) =>
    abilitySourceLiveAt g evIdx eo oid
  | .rules (.permanent _)
  | .rules (.combat _)
  | .rules (.cast (.spellCast ..)) => true
  | .rules (.stackObject (.resolved eo ..))
  | .rules (.stackObject (.removedOnResolution eo)) =>
    abilitySourceLiveAt g evIdx eo oid
  | .rules (.stackObject _) => true
  | .rules (.cast (.abilityActivated _ eo ..)) => abilitySourceLiveAt g evIdx eo oid
  | .rules (.damage (.dealt pkts)) =>
    pkts.any fun pkt =>
      match pkt.recipient with
      | .permanent eo | .battle eo => eo.id == some oid
      | .player _ => false
  | .rules (.damage (.prevented _ rec _)) =>
    match rec with
    | .permanent eo | .battle eo => eo.id == some oid
    | .player _ => false
  | _ => false

def objectZoneAndPhasedOutAt? (g : Game) (oid : ObjectId) (evIdx : Nat) :
    Option (Zone × Bool) :=
  let bound := min evIdx g.events.size
  Id.run do
    let mut seenPhased? : Option Bool := none
    for rev in [0:bound] do
      let i := bound - 1 - rev
      match g.events[i]!.change with
      | .rules (.permanent (.phasedOut eo _)) =>
        if eo.id == some oid && seenPhased?.isNone then seenPhased? := some true
      | .rules (.permanent (.phasedIn eo _)) =>
        if eo.id == some oid && seenPhased?.isNone then seenPhased? := some false
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some oid then return none
      | .rules (.zone (.moved before after _ toZone ..)) =>
        if after.id == some oid then
          return some (toZone, toZone == .battlefield && seenPhased?.getD after.phasedOut)
        if before.id == some oid then return none
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then
          return some (eo.zone, eo.zone == .battlefield && seenPhased?.getD eo.phasedOut)
      | .engine (.materializeObject obj _ _) =>
        if obj.id == oid then
          return some (obj.zone, obj.zone == .battlefield && seenPhased?.getD obj.status.phasedOut)
      | _ => pure ()
    if let some ph := seenPhased? then
      return some (.battlefield, ph)
    let mut cur? : Option (Zone × Bool) :=
      (g.findObject? oid).map fun obj => (obj.zone, obj.zone == .battlefield && obj.status.phasedOut)
    for rev in [0 : g.events.size - bound] do
      let i := g.events.size - 1 - rev
      let ch := g.events[i]!.change
      match ch with
      | .rules (.permanent (.phasedOut eo _)) =>
        if eo.id == some oid then cur? := some (.battlefield, false)
      | .rules (.permanent (.phasedIn eo _)) =>
        if eo.id == some oid then cur? := some (.battlefield, true)
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some oid then
          cur? := some (eo.zone, eo.zone == .battlefield && eo.phasedOut)
      | .rules (.zone (.moved before after fromZone _ ..)) =>
        if before.id == some oid then
          cur? := some (fromZone, fromZone == .battlefield && before.phasedOut)
        else if after.id == some oid then
          cur? := none
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then
          cur? := none
      | .engine (.materializeObject obj _ isInitial) =>
        if obj.id == oid && isInitial then
          cur? := none
      | _ =>
        if eventObjectIsLiveSubject g i ch oid then
          if let some eo := eventObjectPreSnapshotOf? ch oid then
            cur? := some (eo.zone, eo.zone == .battlefield && eo.phasedOut)
    return cur?

/-- Whether `o` was phased out on the battlefield immediately before event
`evIdx` in `g.events` (CR 611.2b–c / 702.26b,e). -/
def objectWasPhasedOutAt (g : Game) (o : GameObject) (evIdx : Nat) : Bool :=
  (g.objectZoneAndPhasedOutAt? o.id evIdx).any (fun (z, ph) => z == .battlefield && ph)

/-- Latest `PermanentEvent.phasedOut` (or phased-out `.materializeObject` /
arrival) index for `o` in `g.events` when currently phased out (CR 702.26b,e). -/
def latestPhaseOutIdxOf? (g : Game) (o : GameObject) : Option Nat :=
  if o.status.phasedOut then o.status.phasedOutEventIdx.filter (· < g.events.size) else none

def objectCounterCountAt (g : Game) (oid : ObjectId) (k : CounterKind)
    (evIdx : Nat) : Nat :=
  let bound := min evIdx g.events.size
  Id.run do
    let mut count? : Option Nat := none
    let mut departed : Bool := false
    for i in [0:bound] do
      let ch := g.events[i]!.change
      match ch with
      | .rules (.permanent (.counters (.object eo) k' (.put n) _)) =>
        if eo.id == some oid then
          let base := count?.getD (eo.counters.count k)
          count? := some (if k' == k then base + n else base)
          departed := false
      | .rules (.permanent (.counters (.object eo) k' (.removed n) _)) =>
        if eo.id == some oid then
          let base := count?.getD (eo.counters.count k)
          count? := some (if k' == k then base - n else base)
          departed := false
      | .rules (.zone (.moved before after _ _ _ _ entersWith _)) =>
        if before.id == some oid && after.id != some oid then
          count? := some 0
          departed := true
        if after.id == some oid then
          count? := some (max (after.counters.count k) (entersWith.count k))
          departed := false
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then
          count? := some (eo.counters.count k)
          departed := false
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some oid then
          count? := some 0
          departed := true
      | .rules (.cast (.announced obj _ _ costs)) =>
        if obj == oid && k == .time then
          if let some n := costs.findSome? (fun | .impending n => some n | _ => none) then
            count? := some n
            departed := false
      | .engine (.materializeObject obj _ _) =>
        if obj.id == oid then
          count? := some (obj.status.counters.count k)
          departed := false
      | _ =>
        if count?.isNone then
          if let some eo := eventObjectPreSnapshotOf? ch oid then
            if !departed && eventObjectIsLiveSubject g i ch oid then
              count? := some (eo.counters.count k)
    if let some c := count? then
      return c
    for i in [bound : g.events.size] do
      let ch := g.events[i]!.change
      match ch with
      | .rules (.zone (.moved before after ..)) =>
        if before.id == some oid then return before.counters.count k
        else if after.id == some oid then return 0
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then return 0
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some oid then return eo.counters.count k
      | .rules (.cast (.announced obj _ _ costs)) =>
        if obj == oid && k == .time &&
            costs.any (fun | .impending _ => true | _ => false) then
          return 0
      | .engine (.materializeObject obj _ isInitial) =>
        if obj.id == oid && isInitial then
          return 0
      | _ =>
        if eventObjectIsLiveSubject g i ch oid then
          if let some eo := eventObjectPreSnapshotOf? ch oid then
            return eo.counters.count k
    return ((g.findObject? oid).map (·.status.counters.count k)).getD 0

/-- Whether `oid` was tapped on the battlefield immediately before event `evIdx`
in `g.events` (CR 611.2b–c / 702.26e). -/
def objectTappedAt (g : Game) (oid : ObjectId) (evIdx : Nat) : Bool :=
  let bound := min evIdx g.events.size
  Id.run do
    let mut tapped? : Option Bool := none
    let mut departed : Bool := false
    for i in [0:bound] do
      let ch := g.events[i]!.change
      match ch with
      | .rules (.permanent (.tapped eo _)) =>
        if eo.id == some oid then
          tapped? := some true
          departed := false
      | .rules (.permanent (.untapped eo)) =>
        if eo.id == some oid then
          tapped? := some false
          departed := false
      | .rules (.zone (.moved before after _ toZone ..)) =>
        if before.id == some oid && after.id != some oid then
          tapped? := some false
          departed := true
        if after.id == some oid then
          tapped? := some (toZone == .battlefield && after.tapped)
          departed := false
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then
          tapped? := some (eo.zone == .battlefield && eo.tapped)
          departed := false
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some oid then
          tapped? := some false
          departed := true
      | .engine (.materializeObject obj _ _) =>
        if obj.id == oid then
          tapped? := some (obj.zone == .battlefield && obj.status.tapped)
          departed := false
      | _ =>
        if tapped?.isNone then
          if let some eo := eventObjectPreSnapshotOf? ch oid then
            if !departed && eventObjectIsLiveSubject g i ch oid then
              tapped? := some (eo.zone == .battlefield && eo.tapped)
    if let some t := tapped? then
      return t
    for i in [bound : g.events.size] do
      let ch := g.events[i]!.change
      match ch with
      | .rules (.permanent (.tapped eo _)) =>
        if eo.id == some oid then return false
      | .rules (.permanent (.untapped eo)) =>
        if eo.id == some oid then return true
      | .rules (.zone (.moved before after fromZone _ ..)) =>
        if before.id == some oid then return fromZone == .battlefield && before.tapped
        else if after.id == some oid then return false
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then return false
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some oid then return eo.zone == .battlefield && eo.tapped
      | .engine (.materializeObject obj _ isInitial) =>
        if obj.id == oid && isInitial then return false
      | _ =>
        if eventObjectIsLiveSubject g i ch oid then
          if let some eo := eventObjectPreSnapshotOf? ch oid then
            return eo.zone == .battlefield && eo.tapped
    return (g.findObject? oid).any (fun o => o.zone == .battlefield && o.status.tapped)

def playerCounterCountAt (g : Game) (p : PlayerId) (k : CounterKind)
    (evIdx : Nat) : Nat :=
  let bound := min evIdx g.events.size
  Id.run do
    let mut cnt : Nat := 0
    for i in [0:bound] do
      match g.events[i]!.change with
      | .rules (.permanent (.counters (.player q) k' (.put n) _)) =>
        if q == p && k' == k then cnt := cnt + n
      | .rules (.permanent (.counters (.player q) k' (.removed n) _)) =>
        if q == p && k' == k then cnt := cnt - n
      | _ => pure ()
    return cnt

/-- Whether player `p` had neither lost nor left the game immediately before
event `evIdx` in `g.events` (CR 104.5 / 800.4). -/
def playerStillInGameAt (g : Game) (p : PlayerId) (evIdx : Nat) : Bool := Id.run do
  let hasAddPlayer :=
    g.events.any fun e =>
      match e.change with
      | .engine (.addPlayer pl) => pl.id == p
      | _ => false
  let hasDepartureInLog :=
    g.events.any fun e =>
      match e.change with
      | .rules (.player (.lost q _)) | .rules (.player (.leftGame q)) => q == p
      | _ => false
  let mut alive : Bool :=
    if hasAddPlayer then false
    else
      match g.players[p.idx]? with
      | some pl => (!pl.lost && !pl.leftTheGame) || hasDepartureInLog
      | none => false
  let bound := min evIdx g.events.size
  for i in [0:bound] do
    match g.events[i]!.change with
    | .engine (.addPlayer pl) =>
      if pl.id == p then
        alive := !pl.lost && !pl.leftTheGame
    | .rules (.player (.lost q _)) | .rules (.player (.leftGame q)) =>
      if q == p then
        alive := false
    | _ => pure ()
  return alive

/-- Whether player `p` had not yet left the game immediately before event
`evIdx` in `g.events` (CR 800.4). -/
private def playerNotLeftAt (g : Game) (p : PlayerId) (evIdx : Nat) : Bool := Id.run do
  let hasAddPlayer :=
    g.events.any fun e =>
      match e.change with
      | .engine (.addPlayer pl) => pl.id == p
      | _ => false
  let hasLeftInLog :=
    g.events.any fun e =>
      match e.change with
      | .rules (.player (.leftGame q)) => q == p
      | _ => false
  let mut present : Bool :=
    if hasAddPlayer then false
    else
      match g.players[p.idx]? with
      | some pl => !pl.leftTheGame || hasLeftInLog
      | none => false
  let bound := min evIdx g.events.size
  for i in [0:bound] do
    match g.events[i]!.change with
    | .engine (.addPlayer pl) =>
      if pl.id == p then
        present := !pl.leftTheGame
    | .rules (.player (.leftGame q)) =>
      if q == p then
        present := false
    | _ => pure ()
  return present

/-- Continuous effects present in `g.activeEffects` immediately before event
`evIdx` in `g.events`, paired with their pre-`evIdx` creation index and cause
when created within `g.events[0..evIdx)` (CR 611 / 613.7). -/
private def activeEffectsWithCreatedAt (g : Game) (evIdx : Nat) :
    Array (EffectId × ContinuousEffectSpec × Option (Nat × EventCause)) :=
  let bound := min evIdx g.events.size
  let preLogEffs : Array (EffectId × ContinuousEffectSpec × Option (Nat × EventCause)) := Id.run do
    let mut createdEids : Array EffectId := #[]
    let mut init : Array (EffectId × ContinuousEffectSpec × Option (Nat × EventCause)) := #[]
    for ev in g.events do
      match ev.change with
      | .rules (.continuousEffect (.created eid _)) =>
        if !createdEids.contains eid then createdEids := createdEids.push eid
      | .rules (.continuousEffect (.expired eid (some sp))) =>
        if !createdEids.contains eid && !init.any (·.1 == eid) then
          init := init.push (eid, sp, none)
      | _ => pure ()
    for (eid, sp) in g.activeEffects do
      if !createdEids.contains eid && !init.any (·.1 == eid) then
        init := init.push (eid, sp, none)
    return init
  Id.run do
    let mut acc := preLogEffs
    for i in [0:bound] do
      match g.events[i]! with
      | .rules _ (.continuousEffect (.created eid sp)) cause _ =>
        acc := (acc.filter (·.1 != eid)).push (eid, sp, some (i, cause))
      | .rules _ (.continuousEffect (.expired eid _)) _ _ =>
        acc := acc.filter (·.1 != eid)
      | _ => pure ()
    return acc

/-- Continuous effects present in `g.activeEffects` immediately before event
`evIdx` in `g.events` (CR 611). -/
def activeEffectsAt (g : Game) (evIdx : Nat) : Array (EffectId × ContinuousEffectSpec) :=
  (activeEffectsWithCreatedAt g evIdx).map fun (eid, sp, _) => (eid, sp)

private def objectBaseControllerAt? (g : Game) (oid : ObjectId) (evIdx : Nat) : Option PlayerId :=
  let bound := min evIdx g.events.size
  Id.run do
    let mut baseCtrl? : Option PlayerId := none
    let mut departed : Bool := false
    for i in [0:bound] do
      let ch := g.events[i]!.change
      match ch with
      | .rules (.zone (.moved before after _ toZone ..)) =>
        if before.id == some oid && after.id != some oid then
          baseCtrl? := none
          departed := true
        if after.id == some oid then
          baseCtrl? :=
            if toZone == .battlefield then
              (after.defaultController.orElse (fun _ => after.controller)).orElse (fun _ => some after.owner)
            else
              after.controller.orElse (fun _ => some after.owner)
          departed := false
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then
          baseCtrl? := (eo.defaultController.orElse (fun _ => eo.controller)).orElse (fun _ => some eo.owner)
          departed := false
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some oid then
          baseCtrl? := none
          departed := true
      | .rules (.cast (.proposed obj ctrl _ _)) =>
        if obj == oid then
          baseCtrl? := some ctrl
          departed := false
      | .rules (.triggerQueue (.putOnStack stObj _ ctrl _)) =>
        if stObj == oid then
          baseCtrl? := some ctrl
          departed := false
      | .rules (.cast (.abilityActivated ab _ ctrl (.nonMana ..))) =>
        if ab == oid then
          baseCtrl? := some ctrl
          departed := false
      | .rules (.stackObject (.copied _ copy ctrl)) =>
        if copy.id == some oid then
          baseCtrl? := some ctrl
          departed := false
      | .engine (.materializeObject obj _ _) =>
        if obj.id == oid then
          baseCtrl? := (obj.defaultController.orElse (fun _ => obj.controller)).orElse (fun _ => some obj.owner)
          departed := false
      | _ => pure ()
    if baseCtrl?.isSome || departed then
      return baseCtrl?
    for i in [bound : g.events.size] do
      let ch := g.events[i]!.change
      match ch with
      | .rules (.zone (.moved before after fromZone _ ..)) =>
        if before.id == some oid then
          return if fromZone == .battlefield then
            (before.defaultController.orElse (fun _ => before.controller)).orElse (fun _ => some before.owner)
          else
            before.controller.orElse (fun _ => some before.owner)
        else if after.id == some oid then
          return none
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then return none
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some oid then
          return (eo.defaultController.orElse (fun _ => eo.controller)).orElse (fun _ => some eo.owner)
      | .engine (.materializeObject obj _ isInitial) =>
        if obj.id == oid && isInitial then return none
      | _ =>
        if eventObjectIsLiveSubject g i ch oid then
          if let some eo := eventObjectPreSnapshotOf? ch oid then
            return (eo.defaultController.orElse (fun _ => eo.controller)).orElse (fun _ => some eo.owner)
    return (g.findObject? oid).map fun o =>
      (o.defaultController.orElse (fun _ => o.controller)).getD o.owner

private def flipPrintedFace (c : CardDef) : CardDef :=
  match c.otherFace with
  | some face =>
    let keepToken := c.isToken
    { face with
      isToken := keepToken
      otherFace := some { c with isToken := keepToken, otherFace := none } }
  | none => c

private def cardOfEventObject (eo : EventObject) : CardDef :=
  match eo.printed with
  | some c => c
  | none =>
    let kws :=
      if eo.changeling && !eo.keywords.contains (.simple .changeling) then
        eo.keywords.push (.simple .changeling)
      else eo.keywords
    { name := eo.name
      types := eo.types
      subtypes := eo.subtypes
      keywords := kws }

/-- Reconstruct `(printed, faceDown)` of `oid` immediately before `evIdx`
in `g.events`, tracking zone arrivals, transforms, and face-up/face-down flips. -/
@[noinline] private def objectPrintedAndFaceDownAt? (g : Game) (oid : ObjectId)
    (evIdx : Nat) : Option (CardDef × Bool) :=
  let bound := min evIdx g.events.size
  Id.run do
    let mut cur? : Option (CardDef × Bool × Bool) := none
    let mut departed : Bool := false
    for i in [0:bound] do
      match g.events[i]!.change with
      | .rules (.zone (.moved before after ..)) =>
        if before.id == some oid && after.id != some oid then
          cur? := none
          departed := true
        if after.id == some oid then
          cur? := some (cardOfEventObject after, after.transformed, after.faceDown)
          departed := false
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then
          cur? := some (cardOfEventObject eo, eo.transformed, eo.faceDown)
          departed := false
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some oid then
          cur? := none
          departed := true
      | .engine (.materializeObject obj _ _) =>
        if obj.id == oid then
          cur? := some (obj.printed, obj.status.transformed, obj.status.faceDown)
          departed := false
      | .rules (.permanent (.transformed eo nowBackFace)) =>
        if eo.id == some oid then
          match cur? with
          | some (c, tr, fd) =>
            cur? := some (if tr != nowBackFace then flipPrintedFace c else c, nowBackFace, fd)
          | none =>
            let c0 := cardOfEventObject eo
            cur? := some (if eo.transformed != nowBackFace then flipPrintedFace c0 else c0,
              nowBackFace, eo.faceDown)
          departed := false
      | .rules (.permanent (.turnedFaceUp eo)) =>
        if eo.id == some oid then
          match cur? with
          | some (c, tr, _) => cur? := some (c, tr, false)
          | none => cur? := some (cardOfEventObject eo, eo.transformed, false)
          departed := false
      | .rules (.permanent (.turnedFaceDown eo)) =>
        if eo.id == some oid then
          match cur? with
          | some (c, tr, _) => cur? := some (c, tr, true)
          | none => cur? := some (cardOfEventObject eo, eo.transformed, true)
          departed := false
      | _ => pure ()
    if cur?.isSome || departed then
      return cur?.map fun (c, _, fd) => (c, fd)
    let mut back? : Option (CardDef × Bool × Bool) :=
      (g.findObject? oid).map fun o => (o.printed, o.status.transformed, o.status.faceDown)
    for rev in [0 : g.events.size - bound] do
      let i := g.events.size - 1 - rev
      let ch := g.events[i]!.change
      match ch with
      | .rules (.permanent (.transformed eo _)) =>
        if eo.id == some oid then
          match back? with
          | some (c, tr, fd) =>
            back? := some (if tr != eo.transformed then flipPrintedFace c else c, eo.transformed, fd)
          | none =>
            back? := some (cardOfEventObject eo, eo.transformed, eo.faceDown)
      | .rules (.permanent (.turnedFaceUp eo)) =>
        if eo.id == some oid then
          match back? with
          | some (c, tr, _) => back? := some (c, tr, true)
          | none => back? := some (cardOfEventObject eo, eo.transformed, true)
      | .rules (.permanent (.turnedFaceDown eo)) =>
        if eo.id == some oid then
          match back? with
          | some (c, tr, _) => back? := some (c, tr, false)
          | none => back? := some (cardOfEventObject eo, eo.transformed, false)
      | .rules (.zone (.moved before after ..)) =>
        if before.id == some oid then
          back? := some (cardOfEventObject before, before.transformed, before.faceDown)
        else if after.id == some oid then
          back? := none
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then back? := none
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some oid then
          back? := some (cardOfEventObject eo, eo.transformed, eo.faceDown)
      | .engine (.materializeObject obj _ isInitial) =>
        if obj.id == oid && isInitial then back? := none
      | _ =>
        if back?.isNone && eventObjectIsLiveSubject g i ch oid then
          if let some eo := eventObjectPreSnapshotOf? ch oid then
            back? := some (cardOfEventObject eo, eo.transformed, eo.faceDown)
    return back?.map fun (c, _, fd) => (c, fd)

/-- Latest phase-out (or phased-out arrival/materialization) index strictly before
`evIdx` for `oid`, matching `latestPhaseOutIdxOf?` at `evIdx` (CR 702.26b,e). -/
private def objectLatestPhaseOutIdxAt? (g : Game) (oid : ObjectId) (evIdx : Nat) : Option Nat :=
  let bound := min evIdx g.events.size
  Id.run do
    for rev in [0:bound] do
      let i := bound - 1 - rev
      match g.events[i]!.change with
      | .rules (.permanent (.phasedOut eo _)) =>
        if eo.id == some oid then return some i
      | .rules (.permanent (.phasedIn eo _)) =>
        if eo.id == some oid then return none
      | .rules (.zone (.moved _ after _ toZone ..)) =>
        if after.id == some oid then
          return if toZone == .battlefield && after.phasedOut then some i else none
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then
          return if eo.zone == .battlefield && eo.phasedOut then some i else none
      | .engine (.materializeObject obj _ _) =>
        if obj.id == oid then
          return if obj.zone == .battlefield && obj.status.phasedOut then some i else none
      | _ => pure ()
    return none

private structure HistLayer1Entry where
  idx : Nat
  ts : Nat × Nat
  scope : ObjectScope
  card : CardDef
deriving Inhabited

private structure HistLayer2Entry where
  idx : Nat
  ts : Nat × Nat
  scope : ObjectScope
  ctrl : PlayerId
deriving Inhabited

/-- Historical Layer 1 copiable values of `oid` at `evIdx` after Layer 1a copy
effects (CR 613.7 timestamp + CR 613.8 dependency) and Layer 1b face-down
masking, matching `Layer13.copiableValues`. -/
@[noinline] private def histBaseCardAt (oid : ObjectId) (initCtrl : Option PlayerId)
    (printed : CardDef) (faceDown : Bool) (copyRaw : Array HistLayer1Entry) : CardDef :=
  if faceDown then
    { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }
  else if copyRaw.isEmpty then printed
  else
    let scopeMatchesL1 (cur : CardDef) (sc : ObjectScope) : Bool :=
      match sc with
      | .objects ids => ids.contains oid
      | .creaturesControlledBy p =>
        initCtrl == some p && cur.types.contains .creature
      | .creaturesWithout kw =>
        cur.types.contains .creature && kw.any (fun k => !cur.keywords.contains k)
      | .permanentsOfSubtype p s =>
        initCtrl == some p &&
          (cur.subtypes.contains s ||
            (cur.hasSimpleKeyword .changeling &&
              (cur.types.contains .creature || cur.types.contains .kindred) && !s.isNoncreature))
    let sorted :=
      if copyRaw.size < 2 then copyRaw
      else copyRaw.qsort fun a b =>
        if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
        else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
        else a.idx < b.idx
    Id.run do
      let mut rem := sorted
      let mut cur := printed
      for _ in [0:sorted.size] do
        let applicable := rem.filter (fun e => scopeMatchesL1 cur e.scope)
        if applicable.isEmpty then break
        let dependsOn (a b : HistLayer1Entry) : Bool :=
          a.idx != b.idx &&
            scopeMatchesL1 cur a.scope != scopeMatchesL1 b.card a.scope
        let chosen :=
          (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD applicable[0]!
        cur := chosen.card
        rem := rem.filter (fun e => e.idx != chosen.idx)
      return cur

/-- Historical Layer 2 control evaluation for battlefield permanent `oid` using
CR 613.7 timestamp sorting and CR 613.8 dependency selection against Layer 1
characteristics `bc`, matching `Layer13.effectiveControllerWithApplied`. -/
@[noinline] private def histEvalLayer2 (oid : ObjectId) (initCtrl : Option PlayerId)
    (bc : CardDef) (raw : Array HistLayer2Entry) : Option PlayerId :=
  let scopeMatchesL2 (cur : Option PlayerId) (sc : ObjectScope) : Bool :=
    match sc with
    | .objects ids => ids.contains oid
    | .creaturesControlledBy p =>
      cur == some p && bc.types.contains .creature
    | .creaturesWithout kw =>
      bc.types.contains .creature && kw.any (fun k => !bc.keywords.contains k)
    | .permanentsOfSubtype p s =>
      cur == some p &&
        (bc.subtypes.contains s ||
          (bc.hasSimpleKeyword .changeling &&
            (bc.types.contains .creature || bc.types.contains .kindred) && !s.isNoncreature))
  let sorted :=
    if raw.size < 2 then raw
    else raw.qsort fun a b =>
      if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
      else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
      else a.idx < b.idx
  Id.run do
    let mut rem := sorted
    let mut cur := initCtrl
    for _ in [0:sorted.size] do
      let applicable := rem.filter (fun e => scopeMatchesL2 cur e.scope)
      if applicable.isEmpty then break
      let dependsOn (a b : HistLayer2Entry) : Bool :=
        a.idx != b.idx &&
          scopeMatchesL2 cur a.scope != scopeMatchesL2 (some b.ctrl) a.scope
      let chosen :=
        (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD applicable[0]!
      cur := some chosen.ctrl
      rem := rem.filter (fun e => e.idx != chosen.idx)
    return cur

/-- Historical CR 611.2b–c resolving-effect phasing lock-in and CR 702.26b,e
phased-out continuity check at `evIdx`, matching `effectPhasingAllows`. -/
private def effectPhasingAllowsAt (g : Game) (oid : ObjectId)
    (sc : ObjectScope) (d : EffectDuration)
    (created? : Option (Nat × EventCause))
    (phaseOutIdx? : Option Nat)
    (contActive : EffectDuration → Nat → Bool) : Bool :=
  let isExplicitObjects := match sc with | .objects _ => true | _ => false
  if isExplicitObjects && phaseOutIdx?.isNone then true
  else
    let lockOk :=
      match created? with
      | none => true
      | some (createdIdx, createdCause) =>
        let isLocked := d.isTimedResolvingDuration || isOneShotEffectCause createdCause
        isExplicitObjects || !isLocked ||
          !(g.objectZoneAndPhasedOutAt? oid createdIdx).any (fun (z, ph) => z == .battlefield && ph)
    let curPhaseOutOk :=
      match phaseOutIdx? with
      | none => true
      | some pIdx =>
        let createdBefore :=
          match created? with
          | none => true
          | some (createdIdx, _) => createdIdx < pIdx
        createdBefore && (d.isTimedResolvingDuration || contActive d pIdx)
    lockOk && curPhaseOutOk

private def durationActiveCoreAt (g : Game) (d : EffectDuration) (evIdx : Nat) : Bool :=
  match d with
  | .whileSourceOnBattlefield src =>
    (g.objectZoneAndPhasedOutAt? src evIdx).any (fun (z, ph) => z == .battlefield && !ph)
  | .whileTapped src =>
    (g.objectZoneAndPhasedOutAt? src evIdx).any (fun (z, ph) => z == .battlefield && !ph) &&
      g.objectTappedAt src evIdx
  | .untilSourceLeaves src =>
    (g.objectZoneAndPhasedOutAt? src evIdx).any (fun (z, _) => z == .battlefield)
  | .whileSourceHasCounter src k =>
    (g.objectZoneAndPhasedOutAt? src evIdx).any (fun (z, ph) => z == .battlefield && !ph) &&
      g.objectCounterCountAt src k evIdx > 0
  | .whilePlayerHasCounter p k =>
    g.playerStillInGameAt p evIdx && g.playerCounterCountAt p k evIdx > 0
  | .whileInZone oid z =>
    (g.objectZoneAndPhasedOutAt? oid evIdx).any (fun (z', _) => z' == z)
  | _ => true

/-- Check whether non-`.whileControlledBy` duration `d` remained uninterrupted
across `[startIdx, endIdx)` in `g.events`. -/
@[noinline] private def durationCoreContinuousRange (g : Game) (d : EffectDuration)
    (startIdx endIdx : Nat) : Bool :=
  let start := min startIdx g.events.size
  let stop := min endIdx g.events.size
  match d with
  | .whileSourceOnBattlefield src =>
    Id.run do
      for i in [start : stop] do
        match g.events[i]!.change with
        | .rules (.permanent (.phasedOut eo _)) =>
          if eo.id == some src then return false
        | .rules (.zone (.ceasedToExist eo)) =>
          if eo.id == some src then return false
        | .rules (.zone (.moved before ..)) =>
          if before.id == some src then return false
        | .engine (.materializeObject obj _ _) =>
          if obj.id == src && (obj.zone != .battlefield || obj.status.phasedOut) then
            return false
        | _ => pure ()
      return true
  | .whileTapped src =>
    Id.run do
      for i in [start : stop] do
        match g.events[i]!.change with
        | .rules (.permanent (.untapped eo)) =>
          if eo.id == some src then return false
        | .rules (.permanent (.phasedOut eo _)) =>
          if eo.id == some src then return false
        | .rules (.zone (.ceasedToExist eo)) =>
          if eo.id == some src then return false
        | .rules (.zone (.moved before ..)) =>
          if before.id == some src then return false
        | .engine (.materializeObject obj _ _) =>
          if obj.id == src && (obj.zone != .battlefield || obj.status.phasedOut || !obj.status.tapped) then
            return false
        | _ => pure ()
      return true
  | .untilSourceLeaves src =>
    Id.run do
      for i in [start : stop] do
        match g.events[i]!.change with
        | .rules (.zone (.ceasedToExist eo)) =>
          if eo.id == some src then return false
        | .rules (.zone (.moved before ..)) =>
          if before.id == some src then return false
        | .engine (.materializeObject obj _ _) =>
          if obj.id == src && obj.zone != .battlefield then
            return false
        | _ => pure ()
      return true
  | .whileSourceHasCounter src k =>
    Id.run do
      let mut cnt := g.objectCounterCountAt src k start
      if cnt == 0 then return false
      for i in [start : stop] do
        match g.events[i]!.change with
        | .rules (.permanent (.phasedOut eo _)) =>
          if eo.id == some src then return false
        | .rules (.zone (.ceasedToExist eo)) =>
          if eo.id == some src then return false
        | .rules (.zone (.moved before ..)) =>
          if before.id == some src then return false
        | .rules (.permanent (.counters (.object eo) k' (.put n) _)) =>
          if eo.id == some src && k' == k then cnt := cnt + n
        | .rules (.permanent (.counters (.object eo) k' (.removed n) _)) =>
          if eo.id == some src && k' == k then
            cnt := cnt - n
            if cnt == 0 then return false
        | .engine (.materializeObject obj _ _) =>
          if obj.id == src then
            if obj.zone != .battlefield || obj.status.phasedOut then return false
            cnt := obj.status.counters.count k
            if cnt == 0 then return false
        | _ => pure ()
      return true
  | .whilePlayerHasCounter p k =>
    Id.run do
      if !g.playerStillInGameAt p start then return false
      let mut cnt := g.playerCounterCountAt p k start
      if cnt == 0 then return false
      for i in [start : stop] do
        match g.events[i]!.change with
        | .rules (.player (.lost q _)) | .rules (.player (.leftGame q)) =>
          if q == p then return false
        | .rules (.permanent (.counters (.player q) k' (.put n) _)) =>
          if q == p && k' == k then cnt := cnt + n
        | .rules (.permanent (.counters (.player q) k' (.removed n) _)) =>
          if q == p && k' == k then
            cnt := cnt - n
            if cnt == 0 then return false
        | _ => pure ()
      return true
  | .whileInZone oid z =>
    Id.run do
      for i in [start : stop] do
        match g.events[i]!.change with
        | .rules (.zone (.ceasedToExist eo)) =>
          if eo.id == some oid then return false
        | .rules (.zone (.moved before after _ toZone ..)) =>
          if before.id == some oid && !(after.id == some oid && toZone == z) then
            return false
        | .engine (.materializeObject obj _ _) =>
          if obj.id == oid && obj.zone != z then
            return false
        | _ => pure ()
      return true
  | _ => true

/-- Check whether `.whileControlledBy src ctrl` remained uninterrupted across
`[startIdx, endIdx)` using `ctrlAt` to evaluate `src`'s Layer 2 controller after
any event that can change Layer 1/Layer 2 characteristics or control effects. -/
@[noinline] private def whileControlledContinuousRange (g : Game) (src : ObjectId)
    (ctrl : PlayerId) (startIdx endIdx : Nat) (ctrlAt : Nat → Option PlayerId) : Bool :=
  let start := min startIdx g.events.size
  let stop := min endIdx g.events.size
  Id.run do
    for i in [start : stop] do
      match g.events[i]!.change with
      | .rules (.permanent (.phasedOut eo _)) =>
        if eo.id == some src then return false
        else if ctrlAt (i + 1) != some ctrl then return false
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some src then return false
        else if ctrlAt (i + 1) != some ctrl then return false
      | .rules (.zone (.moved before ..)) =>
        if before.id == some src then return false
        else if ctrlAt (i + 1) != some ctrl then return false
      | .rules (.player (.leftGame q)) =>
        if q == ctrl then return false
        else if ctrlAt (i + 1) != some ctrl then return false
      | .rules (.player (.lost ..))
      | .rules (.permanent (.phasedIn ..))
      | .rules (.permanent (.tapped ..))
      | .rules (.permanent (.untapped ..))
      | .rules (.permanent (.transformed ..))
      | .rules (.permanent (.turnedFaceUp ..))
      | .rules (.permanent (.turnedFaceDown ..))
      | .rules (.permanent (.counters ..))
      | .rules (.zone (.created ..))
      | .rules (.continuousEffect (.created _ (.layered _ (.control _) _)))
      | .rules (.continuousEffect (.created _ (.layered _ (.copy _) _)))
      | .rules (.continuousEffect (.expired _ _)) =>
        if ctrlAt (i + 1) != some ctrl then return false
      | .engine (.materializeObject obj _ _) =>
        if obj.id == src then
          if !((obj.zone == .battlefield && !obj.status.phasedOut) || obj.zone == .stack) then
            return false
          if ctrlAt (i + 1) != some ctrl then return false
      | _ => pure ()
    return true

mutual

private def durationActiveAtFuel : Nat → Game → EffectDuration → Nat →
    Option (Array (EffectId × ContinuousEffectSpec × Option (Nat × EventCause))) →
    Array ObjectId → Bool
  | 0, g, d, evIdx, _, _ => durationActiveCoreAt g d evIdx
  | fuel + 1, g, .whileControlledBy src ctrl, evIdx, effs?, visiting =>
    if visiting.contains src then false
    else if !playerNotLeftAt g ctrl evIdx then false
    else
      (g.objectZoneAndPhasedOutAt? src evIdx).any (fun (z, ph) => (z == .battlefield && !ph) || z == .stack) &&
        objectControllerAtFuel fuel g src evIdx effs? visiting == some ctrl
  | _, g, d, evIdx, _, _ => durationActiveCoreAt g d evIdx

private def durationContinuousBetweenFuel : Nat → Game → EffectDuration → Nat → Nat →
    Array ObjectId → Bool
  | 0, g, d, pIdx, evIdx, _ =>
    durationActiveCoreAt g d pIdx &&
      durationCoreContinuousRange g d pIdx evIdx &&
      durationActiveCoreAt g d evIdx
  | fuel + 1, g, d, pIdx, evIdx, visiting =>
    if !durationActiveAtFuel fuel g d pIdx none visiting then false
    else
      match d with
      | .whileControlledBy src ctrl =>
        if visiting.contains src then false
        else
          whileControlledContinuousRange g src ctrl pIdx evIdx
            (fun idx => objectControllerAtFuel fuel g src idx none visiting) &&
            durationActiveAtFuel fuel g d evIdx none visiting
      | _ =>
        durationCoreContinuousRange g d pIdx evIdx &&
          durationActiveCoreAt g d evIdx

private def objectControllerAtFuel : Nat → Game → ObjectId → Nat →
    Option (Array (EffectId × ContinuousEffectSpec × Option (Nat × EventCause))) →
    Array ObjectId → Option PlayerId
  | 0, g, oid, evIdx, _, _ =>
    match g.objectZoneAndPhasedOutAt? oid evIdx with
    | none => none
    | some (z, _) =>
      if z != .battlefield && z != .stack then none
      else
        match objectBaseControllerAt? g oid evIdx with
        | some p => if playerNotLeftAt g p evIdx then some p else none
        | none => none
  | fuel + 1, g, oid, evIdx, effs?, visiting =>
    match g.objectZoneAndPhasedOutAt? oid evIdx with
    | none => none
    | some (z, phasedOut) =>
      if z != .battlefield && z != .stack then none
      else
        let initCtrl : Option PlayerId :=
          match objectBaseControllerAt? g oid evIdx with
          | some p => if playerNotLeftAt g p evIdx then some p else none
          | none => none
        if z == .stack then initCtrl
        else
          let visiting' := visiting.push oid
          let effs := effs?.getD (activeEffectsWithCreatedAt g evIdx)
          let phaseOutIdx? : Option Nat :=
            if phasedOut then some ((objectLatestPhaseOutIdxAt? g oid evIdx).getD 0) else none
          let contActive (d : EffectDuration) (pIdx : Nat) : Bool :=
            durationContinuousBetweenFuel fuel g d pIdx evIdx visiting'
          let effsSome := some effs
          let (ctrlRaw, needBaseCard) : Array HistLayer2Entry × Bool := Id.run do
            let mut raw : Array HistLayer2Entry := #[]
            let mut needBc := false
            for pos in [0:effs.size] do
              let (_, sp, created?) := effs[pos]!
              match sp with
              | .layered sc (.control c) d' =>
                let scopeMayMatch := match sc with | .objects ids => ids.contains oid | _ => true
                if scopeMayMatch &&
                    durationActiveAtFuel fuel g d' evIdx effsSome visiting' &&
                    effectPhasingAllowsAt g oid sc d' created? phaseOutIdx? contActive then
                  let ts := match created? with
                    | some (ci, _) => (1, ci)
                    | none => (0, 1000000 + pos)
                  raw := raw.push { idx := raw.size, ts := ts, scope := sc, ctrl := c }
                  match sc with
                  | .objects _ => pure ()
                  | _ => needBc := true
              | _ => pure ()
            return (raw, needBc)
          if ctrlRaw.isEmpty then initCtrl
          else
            let bc : CardDef :=
              if !needBaseCard then { name := "" }
              else
                let (printed, faceDown) := (objectPrintedAndFaceDownAt? g oid evIdx).getD ({ name := "" }, false)
                let copyRaw : Array HistLayer1Entry :=
                  if faceDown then #[]
                  else Id.run do
                    let mut raw : Array HistLayer1Entry := #[]
                    for pos in [0:effs.size] do
                      let (_, sp, created?) := effs[pos]!
                      match sp with
                      | .layered sc (.copy card) d' =>
                        let scopeMayMatch := match sc with | .objects ids => ids.contains oid | _ => true
                        if scopeMayMatch &&
                            durationActiveAtFuel fuel g d' evIdx effsSome visiting' &&
                            effectPhasingAllowsAt g oid sc d' created? phaseOutIdx? contActive then
                          let ts := match created? with
                            | some (ci, _) => (1, ci)
                            | none => (0, 1000000 + pos)
                          raw := raw.push { idx := raw.size, ts := ts, scope := sc, card := card }
                      | _ => pure ()
                    return raw
                histBaseCardAt oid initCtrl printed faceDown copyRaw
            histEvalLayer2 oid initCtrl bc ctrlRaw

end

/-- Historical controller of `oid` on the battlefield or stack immediately
before event `evIdx` in `g.events` (CR 611.2b / 613.1a–b / 613.7–8). -/
def objectControllerAt? (g : Game) (oid : ObjectId) (evIdx : Nat) : Option PlayerId :=
  let effs := activeEffectsWithCreatedAt g evIdx
  objectControllerAtFuel (effs.size + 4) g oid evIdx (some effs) #[]

def durationActiveAt (g : Game) (d : EffectDuration) (evIdx : Nat) : Bool :=
  match d with
  | .whileControlledBy src ctrl =>
    if !playerNotLeftAt g ctrl evIdx then false
    else
      (g.objectZoneAndPhasedOutAt? src evIdx).any (fun (z, ph) => (z == .battlefield && !ph) || z == .stack) &&
        g.objectControllerAt? src evIdx == some ctrl
  | _ => durationActiveCoreAt g d evIdx

def durationActiveContinuouslySince (g : Game) (d : EffectDuration) (pIdx : Nat) : Bool :=
  if !g.durationActiveAt d pIdx then false
  else
    let start := min pIdx g.events.size
    match d with
    | .whileControlledBy src ctrl =>
      whileControlledContinuousRange g src ctrl start g.events.size (g.objectControllerAt? src) &&
        g.durationActiveAt d g.events.size
    | _ =>
      durationCoreContinuousRange g d start g.events.size &&
        g.durationActive d

/-- Whether continuous effect `(eid, sc, d)` is eligible to affect `o` under
CR 611.2b–c resolving-effect scope lock-in (Layers 1–7) and, when `phaseOutIdx?`
is supplied (Layers 1–2 while `o.status.phasedOut`), continuous active duration
across `[pIdx .. now]` (CR 611.3a / 702.26b,d,e,f). -/
def effectPhasingAllows (g : Game) (o : GameObject) (eid : EffectId)
    (sc : ObjectScope) (d : EffectDuration)
    (phaseOutIdx? : Option Nat := none)
    (ignoreDuration : Bool := false) : Bool :=
  let isExplicitObjects := match sc with | .objects _ => true | _ => false
  if isExplicitObjects && phaseOutIdx?.isNone then true
  else
    let contActive (pIdx : Nat) : Bool :=
      ignoreDuration || d.isTimedResolvingDuration || g.durationActiveContinuouslySince d pIdx
    match g.effectCreatedInfo? eid with
    | none =>
      match phaseOutIdx? with
      | none => true
      | some pIdx => contActive pIdx
    | some (createdIdx, createdCause) =>
      let isLocked := d.isTimedResolvingDuration || isOneShotEffectCause createdCause
      let lockOk := isExplicitObjects || !isLocked || !g.objectWasPhasedOutAt o createdIdx
      let curPhaseOutOk :=
        match phaseOutIdx? with
        | none => true
        | some pIdx => createdIdx < pIdx && contActive pIdx
      lockOk && curPhaseOutOk

/-- The `EventCause` recorded on the most recent zone-change event that moved
an object into `id`. Used to thread a one-shot instruction's `EffectId` across
multi-step library reveal / exile / bottom-of-library effects and linked-exile
returns (CR 610.3). -/
def lastMoveCauseOf? (g : Game) (id : ObjectId) : Option EventCause :=
  g.events.findSomeRev? fun e =>
    match e.change with
    | .rules (.zone (.moved _ after ..)) =>
      if after.id == some id then e.cause? else none
    | _ => none

/-- Cards `p` has drawn this turn. Opening hands are not recorded. -/
def loggedDraws (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.draws g.events g.turnNumber p lo hi

/-- Life `p` has gained this turn. -/
def loggedLifeGained (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.lifeGained g.events g.turnNumber p lo hi

/-- Creatures that have died this turn. -/
def loggedCreatureDeaths (g : Game) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.creatureDeaths g.events g.turnNumber lo hi

/-- Spells `p` has cast this turn. -/
def loggedSpellsCast (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.spellsCast g.events g.turnNumber p lo hi

/-- Creature spells `p` has cast this turn. -/
def loggedCreatureSpells (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.creatureSpells g.events g.turnNumber p lo hi

/-- Noncreature spells `p` has cast this turn. -/
def loggedNoncreatureSpells (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.noncreatureSpells g.events g.turnNumber p lo hi

/-- `p` has scried at least one card this turn. Scry 0 does not count. -/
def loggedScried (g : Game) (p : PlayerId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.scried g.events g.turnNumber p lo hi

/-- `p` has surveilled this turn. Surveil 0 does not count. -/
def loggedSurveilled (g : Game) (p : PlayerId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.surveilled g.events g.turnNumber p lo hi

/-- An artifact has entered under `p`'s control this turn. -/
def loggedArtifactEntered (g : Game) (p : PlayerId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.artifactEntered g.events g.turnNumber p lo hi

/-- `p` has activated a loyalty ability this turn. -/
def loggedActivatedLoyalty (g : Game) (p : PlayerId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.activatedLoyalty g.events g.turnNumber p lo hi

/-- `p` was dealt noncombat damage this turn. -/
def loggedNoncombatDamage (g : Game) (p : PlayerId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.dealtNoncombat g.events g.turnNumber p lo hi

/-- `id` entered the battlefield this turn. -/
def loggedEntered (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.objectEntered g.events g.turnNumber id lo hi

/-- Equip abilities `p` has completed this turn. -/
def loggedEquipActivations (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.equipActivations g.events g.turnNumber p lo hi

/-- Mana values of spells `p` has cast this turn, oldest first. -/
def loggedCastManaValues (g : Game) (p : PlayerId) : Array Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.castManaValues g.events g.turnNumber p lo hi

/-- Resolutions `p`'s counting ability has recorded this turn (optionally scoped to `sourceId` / `ability`). -/
def loggedResolutions (g : Game) (p : PlayerId)
    (sourceId : Option ObjectId := none) (ability : Option TriggeredAbility := none) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.resolutions g.events g.turnNumber p sourceId ability lo hi

/-- `ab` on `sourceId` has triggered this turn (CR 603.2h). -/
def loggedTriggeredThisTurn (g : Game) (sourceId : ObjectId) (ab : TriggeredAbility) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.abilityTriggeredThisTurn g.events g.turnNumber sourceId ab lo hi

/-- An ability on `sourceId` has triggered this turn (CR 603.2h). -/
def loggedSourceTriggeredThisTurn (g : Game) (sourceId : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.sourceTriggeredThisTurn g.events g.turnNumber sourceId lo hi

/-- Lands `p` has played this turn. -/
def loggedLandsPlayed (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.landsPlayed g.events g.turnNumber p lo hi

/-- Graveyard id of the most recent attacking creature that died. -/
def loggedLastDiedAttacker (g : Game) : Option ObjectId :=
  GameEvent.lastDiedAttacker g.events

/-- Permanent that most recently became tapped. -/
def loggedLastBecameTapped (g : Game) : Option ObjectId :=
  GameEvent.lastBecameTapped g.events

/-- Player most recently dealt combat damage. -/
def loggedLastCombatDamagePlayer (g : Game) : Option PlayerId :=
  GameEvent.lastCombatDamagePlayer g.events

/-- The Sensational She-Hulk has dealt damage this turn. -/
def loggedSheHulkDealtDamage (g : Game) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.sheHulkDealtDamageThisTurn g.events g.turnNumber lo hi

/-- True when `id` has been dealt a positive amount of damage by a source with
deathtouch since the last time state-based actions were checked (CR 704.5h). -/
def deathtouchDealtSinceLastSba (g : Game) (id : ObjectId) : Bool := Id.run do
  let mut i := g.events.size
  while i > 0 do
    i := i - 1
    match g.events[i]!.change with
    | .engine .sbaChecked => return false
    | .rules (.damage (.dealt pkts)) =>
      if pkts.any (fun pkt =>
          pkt.amount > 0 && pkt.source.hasDeathtouch &&
            match pkt.recipient with
            | .permanent c => c.id == some id
            | _ => false) then
        return true
    | _ => pure ()
  return false

/-- How many times an activated ability of `id` has been activated this turn (CR 602.5b). -/
def activationsThisTurn (g : Game) (id : ObjectId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.foldTurnRange g.events g.turnNumber 0 (fun n e =>
    match e.change with
    | .rules (.cast (.abilityActivated _ src _ _)) =>
      if src.id == some id then n + 1 else n
    | _ => n) lo hi

/-- Count how many leading `(PlayerId, α)` or `PlayerId` entries in `queued`
belong to the remaining seats of the currently in-progress shared extra turn
(`seatsExtra && !seats.isEmpty`), matched as an ordered subsequence of
`g.teamMembers seats[0]!` strictly after `seats.back!` (CR 500.7 / 805.8 / 810.2). -/
def countInProgressSharedExtraSeats (g : Game) (seats : Array PlayerId) (seatsExtra : Bool)
    (queued : Array PlayerId) : Nat :=
  if !seatsExtra || seats.isEmpty then 0
  else Id.run do
    let curTeam := g.teamMembers seats[0]!
    let lastSeat := seats.back!
    let mut remIdx : Nat :=
      match curTeam.findIdx? (· == lastSeat) with
      | some k => k + 1
      | none => curTeam.size
    let mut cnt : Nat := 0
    for q in queued do
      match (curTeam.extract remIdx curTeam.size).findIdx? (· == q) with
      | some rel =>
        remIdx := remIdx + rel + 1
        cnt := cnt + 1
      | none =>
        return cnt
    return cnt

/-- Indices of activated abilities of `id` activated this turn (CR 602.5b). -/
def abilitiesActivatedThisTurn (g : Game) (id : ObjectId) : Array Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.foldTurnRange g.events g.turnNumber #[] (fun acc e =>
    match e.change with
    | .rules (.cast (.abilityActivated _ src _ (.nonMana _ _ _ _ (some idx) _ _)))
    | .rules (.cast (.abilityActivated _ src _ (.mana (some idx) ..))) =>
      if src.id == some id then acc.push idx else acc
    | _ => acc) lo hi

/-- How many times ability `idx` of `id` was activated this turn (CR 602.5b / 702.142a).
When `isBoast` is true, also counts legacy boast events that did not record `abilityIdx`. -/
def abilityActivationsThisTurn (g : Game) (id : ObjectId) (idx : Nat)
    (isBoast : Bool := false) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.foldTurnRange g.events g.turnNumber 0 (fun n e =>
    match e.change with
    | .rules (.cast (.abilityActivated _ src _ kind)) =>
      if src.id != some id then n
      else
        match kind.abilityIdx? with
        | some k => if k == idx then n + 1 else n
        | none =>
          if isBoast then
            match kind with
            | .nonMana _ _ _ true _ _ _ => n + 1
            | _ => n
          else n
    | _ => n) lo hi

/-- How many times ability `idx` of `id` has been activated since `id` entered
the battlefield (CR 702.177a Exhaust / CR 702.193a Power-up).
When `isPowerUp` / `isExhaust` is true, also counts legacy events without `abilityIdx`. -/
def abilityActivationsSinceEntered (g : Game) (id : ObjectId) (idx : Nat)
    (isPowerUp : Bool := false) (isExhaust : Bool := false) : Nat :=
  g.events.foldl (fun n e =>
    match e.change with
    | .rules (.zone (.moved _ after _ .battlefield ..)) =>
      if after.id == some id then 0 else n
    | .rules (.zone (.created obj _)) =>
      if obj.zone == .battlefield && obj.id == some id then 0 else n
    | .rules (.cast (.abilityActivated _ src _ kind)) =>
      if src.id != some id then n
      else
        match kind.abilityIdx? with
        | some k => if k == idx then n + 1 else n
        | none =>
          match kind with
          | .nonMana _ _ pu _ _ ex _ =>
            if (isPowerUp && pu) || (isExhaust && ex) then n + 1 else n
          | .mana _ pu ex =>
            if (isPowerUp && pu) || (isExhaust && ex) then n + 1 else n
    | _ => n) 0

/-- True when a loyalty ability of `id` was activated this turn (CR 606.3). -/
def loyaltyActivatedThisTurn (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.cast (.abilityActivated _ src _ (.nonMana (some _) ..))) =>
      src.id == some id
    | _ => false) lo hi

/-- True when a boast ability of `id` was activated this turn (CR 702.142a). -/
def boastUsedThisTurn (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.cast (.abilityActivated _ src _ (.nonMana _ _ _ true ..))) =>
      src.id == some id
    | _ => false) lo hi

/-- How many times a power-up ability of `id` has been activated since `id` entered (CR 702.193). -/
def powerUpActivations (g : Game) (id : ObjectId) : Nat :=
  g.events.foldl (fun n e =>
    match e.change with
    | .rules (.zone (.moved _ after _ .battlefield ..)) =>
      if after.id == some id then 0 else n
    | .rules (.zone (.created obj _)) =>
      if obj.zone == .battlefield && obj.id == some id then 0 else n
    | .rules (.cast (.abilityActivated _ src _ (.nonMana _ _ true ..)))
    | .rules (.cast (.abilityActivated _ src _ (.mana _ true _))) =>
      if src.id == some id then n + 1 else n
    | _ => n) 0

/-- True when a power-up ability of `id` has been activated since `id` entered (CR 702.193). -/
def powerUpUsed (g : Game) (id : ObjectId) : Bool :=
  g.powerUpActivations id > 0

/-- True when an exhaust ability of `id` has been activated since `id` entered (CR 702.177). -/
def exhaustUsed (g : Game) (id : ObjectId) : Bool :=
  g.events.foldl (fun used e =>
    match e.change with
    | .rules (.zone (.moved _ after _ .battlefield ..)) =>
      if after.id == some id then false else used
    | .rules (.zone (.created obj _)) =>
      if obj.zone == .battlefield && obj.id == some id then false else used
    | .rules (.cast (.abilityActivated _ src _ (.nonMana _ _ _ _ _ true _)))
    | .rules (.cast (.abilityActivated _ src _ (.mana _ _ true))) =>
      used || src.id == some id
    | _ => used) false

/-- True when `id` was declared as an attacker this turn (CR 508.1k / 702.142a). -/
def declaredAsAttackerThisTurn (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.combat (.attackersDeclared _ decls)) =>
      decls.any (fun (attacker, _) => attacker.id == some id)
    | _ => false) lo hi

/-- True when `id` became tapped this turn (CR 701.26a). -/
def becameTappedThisTurn (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.permanent (.tapped obj _)) => obj.id == some id
    | _ => false) lo hi

/-- True when a +1/+1 counter was put on `id` this turn (CR 122.1 / 122.6). -/
def gotPlusOneThisTurn (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    e.countersPutInEvent.any (fun (eo, kind, n, _) =>
      eo.id == some id && kind == .plusOnePlusOne && n > 0)) lo hi

/-- True when `id` dealt a positive amount of damage this turn (CR 120.2). -/
def dealtDamageThisTurn (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.damage (.dealt pkts)) =>
      pkts.any (fun pkt => pkt.amount > 0 && pkt.source.id == some id)
    | _ => false) lo hi

/-- Distinct players `id` dealt combat damage to this turn. -/
def combatDamageToPlayers (g : Game) (id : ObjectId) : Array PlayerId :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.foldTurnRange g.events g.turnNumber #[] (fun acc e =>
    match e.change with
    | .rules (.damage (.dealt pkts)) =>
      pkts.foldl (fun acc pkt =>
        if pkt.combat && pkt.amount > 0 && pkt.source.id == some id then
          match pkt.recipient with
          | .player p => if acc.contains p then acc else acc.push p
          | _ => acc
        else acc) acc
    | _ => acc) lo hi

/-- True when the optional once-each-turn action of `sourceId` was chosen this turn. -/
def optionalOnceUsedThisTurn (g : Game) (sourceId : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.player (.optionalOnceActed _ sid)) => sid == sourceId
    | _ => false) lo hi

/-- Modes chosen this turn for `sourceId`'s modal triggered ability (CR 700.2). -/
def modesChosenThisTurn (g : Game) (sourceId : ObjectId) : Array Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.foldTurnRange g.events g.turnNumber #[] (fun acc e =>
    match e.change with
    | .rules (.triggerQueue (.modeChosen sid m false)) =>
      if sid == sourceId then acc.push m else acc
    | _ => acc) lo hi

/-- Modes chosen for `sourceId`'s lifetime modal triggered ability since it entered (CR 700.2). -/
def modesChosenEver (g : Game) (sourceId : ObjectId) : Array Nat :=
  g.events.foldl (fun acc e =>
    match e.change with
    | .rules (.zone (.moved _ after _ .battlefield ..)) =>
      if after.id == some sourceId then #[] else acc
    | .rules (.zone (.created obj _)) =>
      if obj.zone == .battlefield && obj.id == some sourceId then #[] else acc
    | .rules (.triggerQueue (.modeChosen sid m true)) =>
      if sid == sourceId then acc.push m else acc
    | _ => acc) #[]

/-- Qualities `p` has beheld this game (CR 701.4). -/
def beheldQualities (g : Game) (p : PlayerId) : Array CardSubtype :=
  g.events.foldl (fun acc e =>
    match e.change with
    | .rules (.player (.beheld q qual)) =>
      if q == p then acc.push qual else acc
    | _ => acc) #[]

/-- True when `p` has attempted to draw a card from an empty library (CR 121.4 / 704.5b). -/
def drewFromEmpty (g : Game) (p : PlayerId) : Bool :=
  g.events.any fun e =>
    match e.change with
    | .rules (.player (.drawFromEmptyAttempted q)) => q == p
    | _ => false

-- Layer 6: Ability-adding and ability-removing effects (CR 613.1f / 613.7 / 613.7a / 613.7e / 613.8)

/-- True when a grantor of hexproof or damage prevention is still on the
battlefield. -/
def grantorStillInPlay (g : Game) (id : ObjectId) : Bool :=
  match g.findObject? id with
  | some o => o.isOnBattlefield
  | none => false

/-- True when `q` is a living opponent of `p` (CR 102.2 / 810). -/
def isLivingOpponentOf (g : Game) (p q : PlayerId) : Bool :=
  (g.livingOpponents p).any (fun pl => pl.id == q)

/-- First living opponent of `p` in turn order after `p`, or `none` when no
living opponent remains (CR 102.2 / 810). -/
def firstLivingOpponent? (g : Game) (p : PlayerId) : Option PlayerId :=
  let opps := g.livingOpponents p
  let n := g.players.size
  if n == 0 || opps.isEmpty then none
  else
    Id.run do
      for k in [1:n+1] do
        let q : PlayerId := ⟨(p.idx + k) % n⟩
        if opps.any (fun pl => pl.id == q) then
          return some q
      return none

def opponent (g : Game) (p : PlayerId) : PlayerId :=
  match g.firstLivingOpponent? p with
  | some q => q
  | none =>
    if g.stillInGame p then p
    else
      let n := g.players.size
      if n == 0 then p
      else
        Id.run do
          for k in [1:n+1] do
            let q : PlayerId := ⟨(p.idx + k) % n⟩
            if g.stillInGame q then
              return q
          return p

/-- Look up a live `GameObject` at `sid`, treating phased-out battlefield
permanents as absent so callers consult pre-phase-out LKI (CR 702.26b). -/
def findLiveSourceObject? (g : Game) (sid : ObjectId) : Option GameObject :=
  (g.findObject? sid).filter (fun o => !(o.zone == .battlefield && o.status.phasedOut))

end Game
end Mtg.Engine
