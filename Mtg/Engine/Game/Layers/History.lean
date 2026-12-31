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
    for h : i in [0:bound] do
      let ch := (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change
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
      | .rules (.zone (.moved before after _ _ _ _ entersWith _ _)) =>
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
    for h : i in [bound : g.events.size] do
      let ch := (g.events[i]'h.upper).change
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
    for h : i in [0:bound] do
      let ch := (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change
      match ch with
      | .rules (.permanent (.tapped eo _ _)) =>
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
    for h : i in [bound : g.events.size] do
      let ch := (g.events[i]'h.upper).change
      match ch with
      | .rules (.permanent (.tapped eo _ _)) =>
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
    for h : i in [0:bound] do
      match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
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
  for h : i in [0:bound] do
    match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
    | .engine (.addPlayer pl) =>
      if pl.id == p then
        alive := !pl.lost && !pl.leftTheGame
    | .rules (.player (.lost q _)) | .rules (.player (.leftGame q)) =>
      if q == p then
        alive := false
    | _ => pure ()
  return alive

/-- Whether player `p` was the monarch (and still in the game) immediately before
event `evIdx` in `g.events` (CR 726 / 611.2b). -/
def playerIsMonarchAt (g : Game) (p : PlayerId) (evIdx : Nat) : Bool := Id.run do
  let firstMonarchEv? := g.events.findSome? fun e =>
    match e.change with
    | .rules (.player (.becameMonarch _ prev)) => some prev
    | _ => none
  let mut cur : Option PlayerId :=
    match firstMonarchEv? with
    | some prev => prev
    | none => (g.players.find? (·.isMonarch)).map (·.id)
  let bound := min evIdx g.events.size
  for h : i in [0:bound] do
    match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
    | .rules (.player (.becameMonarch q _)) => cur := some q
    | .rules (.player (.lost q _)) | .rules (.player (.leftGame q)) =>
      if cur == some q then cur := none
    | _ => pure ()
  return cur == some p && g.playerStillInGameAt p evIdx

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
  for h : i in [0:bound] do
    match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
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
    for h : i in [0:bound] do
      match g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _)) with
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
    for h : i in [0:bound] do
      let ch := (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change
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
    for h : i in [bound : g.events.size] do
      let ch := (g.events[i]'h.upper).change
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
    for h : i in [0:bound] do
      match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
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
      | .rules (.permanent (.turnedFaceUp eo _)) =>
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
    for h : rev in [0 : g.events.size - bound] do
      have hrev : rev < g.events.size - bound := h.upper
      let i := g.events.size - 1 - rev
      let ch := (g.events[i]'(by omega)).change
      match ch with
      | .rules (.permanent (.transformed eo _)) =>
        if eo.id == some oid then
          match back? with
          | some (c, tr, fd) =>
            back? := some (if tr != eo.transformed then flipPrintedFace c else c, eo.transformed, fd)
          | none =>
            back? := some (cardOfEventObject eo, eo.transformed, eo.faceDown)
      | .rules (.permanent (.turnedFaceUp eo _)) =>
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
    for h : rev in [0:bound] do
      have hrev : rev < bound := h.upper
      have hle : bound ≤ g.events.size := Nat.min_le_right _ _
      let i := bound - 1 - rev
      match (g.events[i]'(by omega)).change with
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
      | .chooseColorCommander _ => false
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
        if hne : 0 < applicable.size then
          let dependsOn (a b : HistLayer1Entry) : Bool :=
            a.idx != b.idx &&
              scopeMatchesL1 cur a.scope != scopeMatchesL1 b.card a.scope
          let chosen :=
            (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD (applicable[0]'hne)
          cur := chosen.card
          rem := rem.filter (fun e => e.idx != chosen.idx)
        else break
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
    | .chooseColorCommander _ => false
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
      if hne : 0 < applicable.size then
        let dependsOn (a b : HistLayer2Entry) : Bool :=
          a.idx != b.idx &&
            scopeMatchesL2 cur a.scope != scopeMatchesL2 (some b.ctrl) a.scope
        let chosen :=
          (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD (applicable[0]'hne)
        cur := some chosen.ctrl
        rem := rem.filter (fun e => e.idx != chosen.idx)
      else break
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
    let lockOk := g.effectPhasingLockAllowsWith oid sc d created?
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
  | .duringNextCombat t targetC =>
    let bound := min evIdx g.events.size
    let combatsBegun := g.combatPhasesBegunThisTurn t bound
    if combatsBegun != targetC then false
    else Id.run do
      -- Check that combat `targetC` on turn `t` has not ended before `evIdx`.
      let (lo, hi0) := g.turnEventRange t
      let hi := min (min hi0 bound) g.events.size
      let mut inCombat : Bool := false
      for h : i in [lo:hi] do
        let e := g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))
        if e.turn == t then
          match e.change with
          | .rules (.turn (.phaseBegan .combat)) => inCombat := true
          | .rules (.turn (.phaseEnded .combat)) => inCombat := false
          | _ => pure ()
      return inCombat
  | .duringNextTurnOf p createdTurn =>
    let bound := min evIdx g.events.size
    let curTurnAndActive : Option (Nat × PlayerId) := Id.run do
      for h : rev in [0:bound] do
        have hrev : rev < bound := h.upper
        let i := bound - 1 - rev
        have hi : i < bound := by omega
        let e := g.events[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _))
        match e.change with
        | .rules (.turn (.turnBegan activeP _)) =>
          return some (e.turn, activeP)
        | _ => pure ()
      return none
    match curTurnAndActive with
    | some (turnNum, activeP) =>
      turnNum > createdTurn && (activeP == p || g.areTeammates activeP p)
    | none =>
      g.turnNumber > createdTurn && (g.activePlayer == p || g.areTeammates g.activePlayer p)
  | .whileSourceOnBattlefield src =>
    (g.objectZoneAndPhasedOutAt? src evIdx).any (fun (z, ph) => z == .battlefield && !ph)
  | .whileTapped src =>
    (g.objectZoneAndPhasedOutAt? src evIdx).any (fun (z, ph) => z == .battlefield && !ph) &&
      g.objectTappedAt src evIdx
  | .whileAttached att host =>
    (g.objectZoneAndPhasedOutAt? att evIdx).any (fun (z, ph) => z == .battlefield && !ph) &&
      (g.objectZoneAndPhasedOutAt? host evIdx).any (fun (z, ph) => z == .battlefield && !ph) &&
      (let bound := min evIdx g.events.size
       Id.run do
         let mut curAtt : Option ObjectId := none
         for h : i in [0:bound] do
           let ch := (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change
           match ch with
           | .rules (.permanent (.attached eo hId _)) =>
             if eo.id == some att then curAtt := some hId
           | .rules (.permanent (.unattached eo _)) =>
             if eo.id == some att then curAtt := none
           | .rules (.zone (.moved before after _ toZ ..)) =>
             if before.id == some att && after.id != some att then curAtt := none
             if after.id == some att then curAtt := if toZ == .battlefield then after.attachedTo else none
           | .rules (.zone (.created eo _)) =>
             if eo.id == some att then curAtt := if eo.zone == .battlefield then eo.attachedTo else none
           | .rules (.zone (.ceasedToExist eo)) =>
             if eo.id == some att then curAtt := none
           | .engine (.materializeObject obj _ _) =>
             if obj.id == att then curAtt := if obj.zone == .battlefield then obj.attachedTo else none
           | _ => pure ()
         return curAtt == some host)
  | .untilSourceLeaves src =>
    (g.objectZoneAndPhasedOutAt? src evIdx).any (fun (z, _) => z == .battlefield)
  | .untilControllersNextUntap oid =>
    (g.objectZoneAndPhasedOutAt? oid evIdx).any (fun (z, _) => z == .battlefield)
  | .whileSourceHasCounter src k =>
    (g.objectZoneAndPhasedOutAt? src evIdx).any (fun (z, ph) => z == .battlefield && !ph) &&
      g.objectCounterCountAt src k evIdx > 0
  | .whilePlayerHasCounter p k =>
    g.playerStillInGameAt p evIdx && g.playerCounterCountAt p k evIdx > 0
  | .whilePlayerIsMonarch p =>
    g.playerIsMonarchAt p evIdx
  | .whileInZone oid z =>
    (g.objectZoneAndPhasedOutAt? oid evIdx).any (fun (z', _) => z' == z)
  | .untilLeaveHandOrNonUpkeep oid =>
    let bound := min evIdx g.events.size
    let inUpkeep : Bool := Id.run do
      for h : rev in [0:bound] do
        have hrev : rev < bound := h.upper
        let i := bound - 1 - rev
        have hi : i < bound := by omega
        let e := g.events[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _))
        match e.change with
        | .rules (.turn (.stepBegan st _)) => return st == .upkeep
        | .rules (.turn (.phaseBegan ph)) =>
          if ph != .beginning then return false
        | _ => pure ()
      return g.step == .upkeep
    inUpkeep &&
      (g.objectZoneAndPhasedOutAt? oid evIdx).any fun (z', _) =>
        match z' with
        | .hand _ => true
        | _ => false
  | .untilPlaneswalkAwayFromPlane createdIdx =>
    let bound := min evIdx g.events.size
    let start := min createdIdx bound
    Id.run do
      for h : i in [start : bound] do
        match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
        | .rules (.player (.planeswalked _ _ fromIds _)) =>
          if fromIds.any (fun fid => (g.findObject? fid).any (fun o => o.printed.types.contains .plane)) then
            return false
        | _ => pure ()
      return true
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
      for h : i in [start : stop] do
        match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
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
      for h : i in [start : stop] do
        match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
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
  | .whileAttached att host =>
    Id.run do
      for h : i in [start : stop] do
        match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
        | .rules (.permanent (.unattached eo _)) =>
          if eo.id == some att then return false
        | .rules (.permanent (.attached eo hId _)) =>
          if eo.id == some att && hId != host then return false
        | .rules (.permanent (.phasedOut eo _)) =>
          if eo.id == some att || eo.id == some host then return false
        | .rules (.zone (.ceasedToExist eo)) =>
          if eo.id == some att || eo.id == some host then return false
        | .rules (.zone (.moved before ..)) =>
          if before.id == some att || before.id == some host then return false
        | .engine (.materializeObject obj _ _) =>
          if obj.id == att && (obj.zone != .battlefield || obj.status.phasedOut || obj.attachedTo != some host) then
            return false
          if obj.id == host && (obj.zone != .battlefield || obj.status.phasedOut) then
            return false
        | _ => pure ()
      return true
  | .untilSourceLeaves src =>
    Id.run do
      for h : i in [start : stop] do
        match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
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
      for h : i in [start : stop] do
        match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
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
      for h : i in [start : stop] do
        match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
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
  | .whilePlayerIsMonarch p =>
    Id.run do
      if !g.playerIsMonarchAt p start then return false
      for h : i in [start : stop] do
        match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
        | .rules (.player (.lost q _)) | .rules (.player (.leftGame q)) =>
          if q == p then return false
        | .rules (.player (.becameMonarch q _)) =>
          if q != p then return false
        | _ => pure ()
      return true
  | .whileInZone oid z =>
    Id.run do
      for h : i in [start : stop] do
        match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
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
  | .untilLeaveHandOrNonUpkeep oid =>
    Id.run do
      for h : i in [start : stop] do
        match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
        | .rules (.turn (.stepBegan st _)) =>
          if st != .upkeep then return false
        | .rules (.turn (.phaseBegan ph)) =>
          if ph != .beginning then return false
        | .rules (.zone (.ceasedToExist eo)) =>
          if eo.id == some oid then return false
        | .rules (.zone (.moved before after _ toZone ..)) =>
          if before.id == some oid &&
              !(after.id == some oid && match toZone with | .hand _ => true | _ => false) then
            return false
        | .engine (.materializeObject obj _ _) =>
          if obj.id == oid && obj.zone != .hand obj.owner then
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
    for h : i in [start : stop] do
      match (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change with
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
      | .rules (.player (.becameMonarch ..))
      | .rules (.permanent (.phasedIn ..))
      | .rules (.permanent (.attached ..))
      | .rules (.permanent (.unattached ..))
      | .rules (.permanent (.tapped ..))
      | .rules (.permanent (.untapped ..))
      | .rules (.permanent (.transformed ..))
      | .rules (.permanent (.turnedFaceUp ..))
      | .rules (.permanent (.turnedFaceDown ..))
      | .rules (.permanent (.doorChanged ..))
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
        else if obj.attachedTo == some src then
          if ctrlAt (i + 1) != some ctrl then return false
      | _ => pure ()
    return true

/-- All phased-in battlefield objects attached to `hostId` immediately before
event `evIdx` in `g.events`, together with their CR 613.7e attachment timestamp
`(tier, sub)` matching `Game.attachmentTimestamp`. -/
@[noinline] private def attachedObjectsAt (g : Game) (hostId : ObjectId)
    (evIdx : Nat) : Array (ObjectId × (Nat × Nat)) :=
  let bound := min evIdx g.events.size
  let upsert (arr : Array (ObjectId × Option ObjectId × (Nat × Nat)))
      (aid : ObjectId) (h? : Option ObjectId) (ts : Nat × Nat) :
      Array (ObjectId × Option ObjectId × (Nat × Nat)) :=
    match arr.findIdx? (·.1 == aid) with
    | some idx => arr.setIfInBounds idx (aid, h?, ts)
    | none => arr.push (aid, h?, ts)
  Id.run do
    let mut state : Array (ObjectId × Option ObjectId × (Nat × Nat)) := #[]
    for h : i in [0:bound] do
      let ch := (g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))).change
      match ch with
      | .rules (.permanent (.attached eo hId _)) =>
        if let some aid := eo.id then
          state := upsert state aid (some hId) (1, i)
      | .rules (.permanent (.unattached eo _)) =>
        if let some aid := eo.id then
          state := upsert state aid none (0, 0)
      | .rules (.zone (.moved before after _ toZ ..)) =>
        if let some bid := before.id then
          if after.id != some bid then
            state := upsert state bid none (0, 0)
        if let some aid := after.id then
          if toZ == .battlefield then
            match after.attachedTo with
            | some hId => state := upsert state aid (some hId) (1, i)
            | none => state := upsert state aid none (0, 0)
          else
            state := upsert state aid none (0, 0)
      | .rules (.zone (.created eo _)) =>
        if let some aid := eo.id then
          if eo.zone == .battlefield then
            match eo.attachedTo with
            | some hId => state := upsert state aid (some hId) (1, i)
            | none => state := upsert state aid none (0, 0)
          else
            state := upsert state aid none (0, 0)
      | .rules (.zone (.ceasedToExist eo)) =>
        if let some aid := eo.id then
          state := upsert state aid none (0, 0)
      | .engine (.materializeObject obj _ _) =>
        if obj.zone == .battlefield then
          match obj.attachedTo with
          | some hId =>
            let ts := match obj.attachedEventIdx with
              | some (hid, idx) => if hid == hId && idx < bound then (1, idx) else (0, 2 + obj.timestamp)
              | none => (0, 2 + obj.timestamp)
            state := upsert state obj.id (some hId) ts
          | none => state := upsert state obj.id none (0, 0)
        else
          state := upsert state obj.id none (0, 0)
      | _ => pure ()
    -- Reconstruct pre-`bound` attachment state for objects whose first event is at `≥ bound`.
    for h : i in [bound : g.events.size] do
      let ch := (g.events[i]'h.upper).change
      match ch with
      | .rules (.zone (.moved before after fromZ _ ..)) =>
        if let some bid := before.id then
          if !state.any (·.1 == bid) then
            let preH? := if fromZ == .battlefield then before.attachedTo else none
            let ts := (0, 2 + ((g.findObject? bid).map (·.timestamp) |>.getD 0))
            state := state.push (bid, preH?, ts)
        if let some aid := after.id then
          if !state.any (·.1 == aid) then
            state := state.push (aid, none, (0, 0))
      | .rules (.zone (.created eo _)) =>
        if let some aid := eo.id then
          if !state.any (·.1 == aid) then
            state := state.push (aid, none, (0, 0))
      | .rules (.zone (.ceasedToExist eo)) =>
        if let some aid := eo.id then
          if !state.any (·.1 == aid) then
            let preH? := if eo.zone == .battlefield then eo.attachedTo else none
            let ts := (0, 2 + ((g.findObject? aid).map (·.timestamp) |>.getD 0))
            state := state.push (aid, preH?, ts)
      | .rules (.permanent (.attached eo _ _))
      | .rules (.permanent (.unattached eo _)) =>
        if let some aid := eo.id then
          if !state.any (·.1 == aid) then
            let preH? := if eo.zone == .battlefield then eo.attachedTo else none
            let ts := (0, 2 + ((g.findObject? aid).map (·.timestamp) |>.getD 0))
            state := state.push (aid, preH?, ts)
      | .engine (.materializeObject obj _ isInitial) =>
        if isInitial && !state.any (·.1 == obj.id) then
          state := state.push (obj.id, none, (0, 0))
      | _ => pure ()
    -- Include fixture-created battlefield objects attached to `hostId` with no event record.
    for o in g.objects do
      if o.id != hostId && o.isOnBattlefield && o.attachedTo == some hostId &&
          !state.any (·.1 == o.id) then
        let ts := match o.attachedEventIdx with
          | some (hid, idx) => if hid == hostId && idx < bound then (1, idx) else (0, 2 + o.timestamp)
          | none => (0, 2 + o.timestamp)
        state := state.push (o.id, some hostId, ts)
    let mut out : Array (ObjectId × (Nat × Nat)) := #[]
    for (aid, h?, ts) in state do
      if aid != hostId && h? == some hostId &&
          (g.objectZoneAndPhasedOutAt? aid evIdx).any (fun (z, ph) => z == .battlefield && !ph) then
        out := out.push (aid, ts)
    return out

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
          let hasCopyEff : Bool :=
            effs.any (fun (_, sp, _) => match sp with | .layered _ (.copy _) _ => true | _ => false)
          let evalHistCopyCard (targetId : ObjectId) (targetInitCtrl : Option PlayerId)
              (printed : CardDef) (faceDown : Bool) : CardDef :=
            if !hasCopyEff || faceDown then
              if faceDown then { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }
              else printed
            else
              let copyRaw : Array HistLayer1Entry := Id.run do
                let mut raw : Array HistLayer1Entry := #[]
                for h : pos in [0:effs.size] do
                  let (_, sp, created?) := effs[pos]'h.upper
                  match sp with
                  | .layered sc (.copy card) d' =>
                    let scopeMayMatch := match sc with | .objects ids => ids.contains targetId | _ => true
                    if scopeMayMatch &&
                        durationActiveAtFuel fuel g d' evIdx effsSome visiting' &&
                        effectPhasingAllowsAt g targetId sc d' created? phaseOutIdx? contActive then
                      let ts := match created? with
                        | some (ci, _) => (1, ci)
                        | none => (0, 1000000 + pos)
                      raw := raw.push { idx := raw.size, ts := ts, scope := sc, card := card }
                  | _ => pure ()
                return raw
              histBaseCardAt targetId targetInitCtrl printed faceDown copyRaw
          let (ctrlRaw, needBaseCard) : Array HistLayer2Entry × Bool := Id.run do
            let mut raw : Array HistLayer2Entry := #[]
            let mut needBc := false
            for h : pos in [0:effs.size] do
              let (_, sp, created?) := effs[pos]'h.upper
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
            if !phasedOut then
              for (attId, attTs) in attachedObjectsAt g oid evIdx do
                let (attPrinted, attFaceDown) :=
                  (objectPrintedAndFaceDownAt? g attId evIdx).getD ({ name := "" }, false)
                if !attFaceDown then
                  let attBc : CardDef :=
                    if !hasCopyEff then attPrinted
                    else
                      let attInitCtrl : Option PlayerId :=
                        match objectBaseControllerAt? g attId evIdx with
                        | some p => if playerNotLeftAt g p evIdx then some p else none
                        | none => none
                      evalHistCopyCard attId attInitCtrl attPrinted false
                  for ab in attBc.staticAbilities do
                    match ab with
                    | .continuous none sc mod =>
                      if StaticAbility.isAttachedHostScope sc then
                        for m in mod.flatten do
                          match m with
                          | .gainControl ctrlExpr =>
                            let newCtrl? : Option PlayerId :=
                              match ctrlExpr with
                              | .monarch =>
                                (g.players.find? (fun pl => g.playerIsMonarchAt pl.id evIdx)).map (·.id)
                              | .you =>
                                if visiting'.contains attId then none
                                else objectControllerAtFuel fuel g attId evIdx effsSome visiting'
                              | _ => none
                            if let some c := newCtrl? then
                              raw := raw.push {
                                idx := raw.size
                                ts := attTs
                                scope := .objects #[oid]
                                ctrl := c
                              }
                          | _ => pure ()
                    | _ => pure ()
            return (raw, needBc)
          if ctrlRaw.isEmpty then initCtrl
          else
            let bc : CardDef :=
              if !needBaseCard then { name := "" }
              else
                let (printed, faceDown) := (objectPrintedAndFaceDownAt? g oid evIdx).getD ({ name := "" }, false)
                evalHistCopyCard oid initCtrl printed faceDown
            histEvalLayer2 oid initCtrl bc ctrlRaw

end

/-- Historical controller of `oid` on the battlefield or stack immediately
before event `evIdx` in `g.events` (CR 611.2b / 613.1a–b / 613.7–8). -/
def objectControllerAt? (g : Game) (oid : ObjectId) (evIdx : Nat) : Option PlayerId :=
  let effs := activeEffectsWithCreatedAt g evIdx
  objectControllerAtFuel ((effs.size + g.objects.size + 6) * 2) g oid evIdx (some effs) #[]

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
    let created? := g.effectCreatedInfo? eid
    let lockOk := g.effectPhasingLockAllowsWith o.id sc d created?
    let curPhaseOutOk :=
      match phaseOutIdx? with
      | none => true
      | some pIdx =>
        let createdBefore :=
          match created? with
          | none => true
          | some (createdIdx, _) => createdIdx < pIdx
        createdBefore && contActive pIdx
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
def loggedTriggeredThisTurn (g : Game) (sourceId : ObjectId) (ab : TriggeredAbility)
    (grantorId? : Option ObjectId := none) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.abilityTriggeredThisTurn g.events g.turnNumber sourceId ab lo hi grantorId?

/-- Number of times `ab` on `sourceId` has triggered this turn (CR 603.2i, e.g. Nadu). -/
def loggedTriggeredCountThisTurn (g : Game) (sourceId : ObjectId) (ab : TriggeredAbility)
    (grantorId? : Option ObjectId := none) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.abilityTriggeredCountThisTurn g.events g.turnNumber sourceId ab lo hi grantorId?

/-- `ab` on `sourceId` has triggered at any time during this game (CR 603.2h / 400.7). -/
def loggedTriggeredEver (g : Game) (sourceId : ObjectId) (ab : TriggeredAbility)
    (grantorId? : Option ObjectId := none) : Bool :=
  GameEvent.abilityTriggeredEver g.currentGameEvents sourceId ab grantorId?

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
  GameEvent.lastDiedAttacker g.currentGameEvents

/-- Permanent that most recently became tapped. -/
def loggedLastBecameTapped (g : Game) : Option ObjectId :=
  GameEvent.lastBecameTapped g.currentGameEvents

/-- Player most recently dealt combat damage. -/
def loggedLastCombatDamagePlayer (g : Game) : Option PlayerId :=
  GameEvent.lastCombatDamagePlayer g.currentGameEvents

/-- The Sensational She-Hulk has dealt damage this turn. -/
def loggedSheHulkDealtDamage (g : Game) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.sheHulkDealtDamageThisTurn g.events g.turnNumber lo hi

/-- True when `id` has been dealt a positive amount of damage by a source with
deathtouch since the last time state-based actions were checked (CR 704.5h). -/
def deathtouchDealtSinceLastSba (g : Game) (id : ObjectId) : Bool := Id.run do
  for h : rev in [0:g.events.size] do
    have hrev : rev < g.events.size := h.upper
    let i := g.events.size - 1 - rev
    match (g.events[i]'(by omega)).change with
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

/-- True when `id` was dealt a positive amount of damage by a source with
deathtouch since the last SBA check strictly prior to simultaneous batch `bid`
(CR 120.10 / 510.2 / 702.2c / 704.5h). -/
def deathtouchDealtSinceLastSbaBeforeBatch (g : Game) (id : ObjectId) (bid : BatchId) : Bool := Id.run do
  for h : rev in [0:g.events.size] do
    have hrev : rev < g.events.size := h.upper
    let i := g.events.size - 1 - rev
    let ev := g.events[i]'(by omega)
    match ev.change with
    | .engine .sbaChecked => return false
    | .rules (.damage (.dealt pkts)) =>
      if ev.batch != some bid then
        if pkts.any (fun pkt =>
            pkt.amount > 0 && pkt.source.hasDeathtouch &&
              match pkt.recipient with
              | .permanent c | .battle c => c.id == some id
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

/-- Number of times `p` descended this turn (permanent cards put into `p`'s
graveyard from anywhere this turn, CR 700.11). -/
def timesDescendedThisTurn (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.timesDescended g.events g.turnNumber p lo hi

/-- True when `p` descended this turn (at least one permanent card was put into
`p`'s graveyard from anywhere this turn, CR 700.11). -/
def descendedThisTurn (g : Game) (p : PlayerId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.descended g.events g.turnNumber p lo hi

/-- Count how many leading entries in `queued` belong to the remaining seats of
the currently in-progress shared extra turn (`seatsExtra && !seats.isEmpty`),
matched as an ordered subsequence of `g.teamMembers seats[0]` strictly after
the last seat in `seats` (CR 500.7 / 805.8 / 810.2). -/
def countInProgressSharedExtraSeats (g : Game) (seats : Array PlayerId) (seatsExtra : Bool)
    (queued : Array PlayerId) : Nat :=
  if !seatsExtra then 0
  else if hne : 0 < seats.size then Id.run do
    let curTeam := g.teamMembers (seats[0]'hne)
    let lastSeat := seats[seats.size - 1]'(by omega)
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
  else 0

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
  g.currentGameEvents.foldl (fun n e =>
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
          | .mana _ pu ex _ =>
            if (isPowerUp && pu) || (isExhaust && ex) then n + 1 else n
    | _ => n) 0

/-- Number of loyalty abilities of `id` activated this turn (CR 606.3). -/
def loyaltyActivationCountThisTurn (g : Game) (id : ObjectId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  let hi' := min hi g.events.size
  Id.run do
    let mut cnt : Nat := 0
    for h : i in [lo:hi'] do
      let e := g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi g.events.size))
      if e.turn == g.turnNumber then
        match e.change with
        | .rules (.cast (.abilityActivated _ src _ (.nonMana (some _) ..))) =>
          if src.id == some id then cnt := cnt + 1
        | _ => pure ()
    return cnt

/-- True when a loyalty ability of `id` was activated this turn (CR 606.3). -/
def loyaltyActivatedThisTurn (g : Game) (id : ObjectId) : Bool :=
  g.loyaltyActivationCountThisTurn id > 0

/-- True when permanent `id` was the source of an ability that was activated
this turn (CR 700.10 / 602.2 / 605.3b). -/
def wasActivatedThisTurn (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.permanentWasActivatedThisTurn g.events g.turnNumber id lo hi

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
  g.currentGameEvents.foldl (fun n e =>
    match e.change with
    | .rules (.zone (.moved _ after _ .battlefield ..)) =>
      if after.id == some id then 0 else n
    | .rules (.zone (.created obj _)) =>
      if obj.zone == .battlefield && obj.id == some id then 0 else n
    | .rules (.cast (.abilityActivated _ src _ (.nonMana _ _ true ..)))
    | .rules (.cast (.abilityActivated _ src _ (.mana _ true _ _))) =>
      if src.id == some id then n + 1 else n
    | _ => n) 0

/-- True when a power-up ability of `id` has been activated since `id` entered (CR 702.193). -/
def powerUpUsed (g : Game) (id : ObjectId) : Bool :=
  g.powerUpActivations id > 0

/-- True when an exhaust ability of `id` has been activated since `id` entered (CR 702.177). -/
def exhaustUsed (g : Game) (id : ObjectId) : Bool :=
  g.currentGameEvents.foldl (fun used e =>
    match e.change with
    | .rules (.zone (.moved _ after _ .battlefield ..)) =>
      if after.id == some id then false else used
    | .rules (.zone (.created obj _)) =>
      if obj.zone == .battlefield && obj.id == some id then false else used
    | .rules (.cast (.abilityActivated _ src _ (.nonMana _ _ _ _ _ true _)))
    | .rules (.cast (.abilityActivated _ src _ (.mana _ _ true _))) =>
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

/-- True when `id` was declared as a blocker this turn (CR 509.1g). -/
def declaredAsBlockerThisTurn (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.combat (.blockersDeclared _ decls)) =>
      decls.any (fun (blocker, _) => blocker.id == some id)
    | _ => false) lo hi

/-- True when `id` became tapped this turn (CR 701.26a). -/
def becameTappedThisTurn (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.permanent (.tapped obj _ _)) => obj.id == some id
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

/-- True when `player` already used the optional once-each-turn action of `sourceId` this turn
(used for per-player allowances on shared 2HG team turns, e.g. Ian Malcolm, Chaotician). -/
def optionalOnceUsedByPlayerThisTurn (g : Game) (player : PlayerId) (sourceId : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.player (.optionalOnceActed q sid)) => q == player && sid == sourceId
    | _ => false) lo hi

/-- Permanent card types `player` has already played or cast this turn using `muldrothaId`'s
per-permanent-type graveyard permission (`Muldrotha, the Gravetide`). -/
def muldrothaUsedTypesThisTurn (g : Game) (player : PlayerId) (muldrothaId : ObjectId) :
    Array CardType :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.foldTurnRange g.events g.turnNumber #[] (fun acc e =>
    match e.change with
    | .rules (.player (.muldrothaTypeUsed q sid ct)) =>
      if q == player && sid == muldrothaId && !acc.contains ct then acc.push ct else acc
    | _ => acc) lo hi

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
  g.currentGameEvents.foldl (fun acc e =>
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
  g.currentGameEvents.foldl (fun acc e =>
    match e.change with
    | .rules (.player (.beheld q qual)) =>
      if q == p then acc.push qual else acc
    | _ => acc) #[]

/-- True when `p` has attempted to draw a card from an empty library during the current game
(CR 121.4 / 704.5b / 727). -/
def drewFromEmpty (g : Game) (p : PlayerId) : Bool :=
  let ix := g.stateIndex
  if ix.indexedEventsSize == g.events.size && !ix.hasDrawFromEmpty then false
  else
    g.currentGameEvents.any fun e =>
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
