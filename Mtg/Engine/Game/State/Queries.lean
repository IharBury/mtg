import Mtg.Engine.Game.State.Core

/-!
# Turn-Log & CR 613.7 Timestamp Queries (`Game.State.Queries`)

Shared-turn state reconstruction (`currentSharedTurnState`), turn-boundary
queries (`hasTurnBegunSince`, `hasTurnAfterBegunSince`), and indexed CR 613.7
timestamp lookups (`objectEntryTimestamp`, `attachmentTimestamp`,
`counterTimestamp`, `effectTimestamp`), compiling in parallel with
`State.Reducers`.
-/

namespace Mtg.Engine
namespace Game

/-- True when a `.gameRule .powerUpsForbidden _` continuous effect was already
active at index `0` before `g.events` (created solely on extra turns, CR 500.7). -/
def hasPreLogPowerUpsForbidden (g : Game) : Bool :=
  let isPowerUpsForbidden (s : ContinuousEffectSpec) : Bool :=
    match s with
    | .gameRule .powerUpsForbidden _ => true
    | _ => false
  let createdEids : Array EffectId :=
    g.events.foldl (fun acc ev =>
      match ev.change with
      | .rules (.continuousEffect (.created eid _)) => acc.push eid
      | _ => acc) #[]
  g.activeEffects.any (fun (eid, s) =>
    isPowerUpsForbidden s && !createdEids.contains eid) ||
    g.events.any (fun ev =>
      match ev.change with
      | .rules (.continuousEffect (.expired eid (some s))) =>
        isPowerUpsForbidden s && !createdEids.contains eid
      | _ => false)

/-- Infer whether a pre-`turnBegan` slice on turn `t0` with active player `ap`
began inside an extra turn (CR 500.7 / 805.8). -/
def inferPreLogTurnIsExtra (g : Game) (ap : PlayerId) (t0 : Nat) : Bool :=
  let sameTeam (a b : PlayerId) : Bool := a == b || g.areTeammates a b
  match g.events.findSome? (fun ev =>
    match ev.change with
    | .rules (.turn (.turnBegan p extra)) =>
      if ev.turn == t0 && sameTeam ap p then some extra else none
    | _ => none) with
  | some extra => extra
  | none =>
    if g.hasPreLogPowerUpsForbidden then true
    else Id.run do
      let n := g.players.size
      if n == 0 then return false
      let hasStartingPlayer :=
        g.events.any fun ev =>
          match ev.change with
          | .engine (.startingPlayer _) => true
          | _ => false
      let addedMidLog (p : PlayerId) : Bool :=
        g.events.any fun ev =>
          match ev.change with
          | .engine (.addPlayer pl) => pl.id == p
          | _ => false
      let hasLeaveEvent (p : PlayerId) : Bool :=
        g.events.any fun ev =>
          match ev.change with
          | .rules (.player (.lost q ..))
          | .rules (.player (.leftGame q)) => q == p
          | _ => false
      let alive0 : Array Bool := Array.ofFn (n := n) fun ⟨k, _⟩ =>
        let pk : PlayerId := ⟨k⟩
        !addedMidLog pk && (g.stillInGame pk || hasLeaveEvent pk)
      let isAliveAt (al : Array Bool) (q : PlayerId) : Bool :=
        if h : q.idx < al.size then al[q.idx] else false
      if !hasStartingPlayer && t0 >= 2 && g.startingPlayer.idx < n then
        let startSeat := g.startingPlayer
        let startEnd := (g.teamMembers startSeat).back? |>.getD startSeat
        if sameTeam ap startSeat then
          let mut otherTeams : Array PlayerId := #[]
          for k in [1 : n + 1] do
            let s : PlayerId := ⟨(startEnd.idx + k) % n⟩
            if !sameTeam s startSeat &&
                (g.teamMembers s).any (isAliveAt alive0) &&
                !otherTeams.any (sameTeam · s) then
              otherTeams := otherTeams.push s
          if !otherTeams.isEmpty && t0 <= otherTeams.size + 1 then
            return true
        else
          let mut betweenTeams : Array PlayerId := #[]
          for k in [1 : n + 1] do
            let s : PlayerId := ⟨(startEnd.idx + k) % n⟩
            if sameTeam s ap then
              break
            if !sameTeam s startSeat &&
                (g.teamMembers s).any (isAliveAt alive0) &&
                !betweenTeams.any (sameTeam · s) then
              betweenTeams := betweenTeams.push s
          if t0 <= betweenTeams.size + 1 then
            return true
      let team := g.teamMembers ap
      let apTeamEnd := team.back? |>.getD ap
      let mut scanAlive := alive0
      for ev in g.events do
        match ev.change with
        | .engine (.startingPlayer _) => break
        | .engine (.addPlayer pl) =>
          if h : pl.id.idx < scanAlive.size then
            scanAlive := scanAlive.set pl.id.idx (!pl.lost && !pl.leftTheGame) h
        | .rules (.player (.lost q ..))
        | .rules (.player (.leftGame q)) =>
          if h : q.idx < scanAlive.size then
            scanAlive := scanAlive.set q.idx false h
        | .rules (.turn (.turnBegan q false)) =>
          let mut exp? : Option PlayerId := none
          for k in [1 : n + 1] do
            if exp?.isNone then
              let cand : PlayerId := ⟨(apTeamEnd.idx + k) % n⟩
              if isAliveAt scanAlive cand then
                exp? := some cand
          if let some exp := exp? then
            if !sameTeam exp ap && q != exp then
              return true
          break
        | _ => pure ()
      let apIdx := (team.findIdx? (· == ap)).getD 0
      let remTeammates := team.extract (apIdx + 1) team.size
      if remTeammates.isEmpty then return false
      let countInProg (stSeats : Array PlayerId) (stExtra : Bool)
          (q : Array PlayerId) : Nat :=
        if !stExtra then 0
        else if hne : 0 < stSeats.size then Id.run do
          let curTeam := g.teamMembers (stSeats[0]'hne)
          let lastSeat := stSeats[stSeats.size - 1]'(by omega)
          let mut remIdx : Nat :=
            match curTeam.findIdx? (· == lastSeat) with
            | some k => k + 1
            | none => curTeam.size
          let mut cnt : Nat := 0
          for x in q do
            match (curTeam.extract remIdx curTeam.size).findIdx? (· == x) with
            | some rel =>
              remIdx := remIdx + rel + 1
              cnt := cnt + 1
            | none =>
              return cnt
          return cnt
        else 0
      let seats0 := team.extract 0 (apIdx + 1)
      let mut simSeats := if seats0.isEmpty then #[ap] else seats0
      let mut simExtra := false
      let mut simAlive := alive0
      let mut simQ : Array PlayerId := #[]
      for ev in g.events do
        match ev.change with
        | .engine (.startingPlayer _) => return false
        | .engine (.addPlayer pl) =>
          if h : pl.id.idx < simAlive.size then
            simAlive := simAlive.set pl.id.idx (!pl.lost && !pl.leftTheGame) h
        | .rules (.player (.lost q ..))
        | .rules (.player (.leftGame q)) =>
          if h : q.idx < simAlive.size then
            simAlive := simAlive.set q.idx false h
        | .rules (.turn (.extraTurnAdded player _ _)) =>
          let inProg := countInProg simSeats simExtra simQ
          let pTeam := g.teamMembers player
          simQ := simQ.extract 0 inProg ++ pTeam ++ simQ.extract inProg simQ.size
        | .rules (.turn (.turnBegan p extra)) =>
          let sameShared :=
            extra == simExtra &&
              (simSeats[0]?.any (fun s0 => g.areTeammates s0 p)) && !simSeats.contains p
          let trimmed := (simQ.toList.dropWhile (fun q => !isAliveAt simAlive q)).toArray
          if extra then
            if trimmed[0]? == some p then
              simQ := trimmed.extract 1 trimmed.size
            else
              if remTeammates.contains p && isAliveAt simAlive ap then
                return true
              let pTeam := g.teamMembers p
              let pPos := (pTeam.findIdx? (· == p)).getD 0
              simQ := pTeam.extract (pPos + 1) pTeam.size
          else if !sameShared then
            simQ := trimmed
          if sameShared then
            simSeats := simSeats.push p
          else
            simSeats := #[p]
            simExtra := extra
        | _ => pure ()
      let extraPlayers := g.extraTurnPlayers
      let survivingPre :=
        if simQ.size < extraPlayers.size then
          extraPlayers.extract simQ.size extraPlayers.size
        else #[]
      let survCount (q : PlayerId) : Nat := (survivingPre.filter (· == q)).size
      let apSurv := survCount ap
      return remTeammates.any (fun tm => survCount tm > apSurv)

/-- `(seats, isExtra)` for the current shared turn in `g.events` (up to `limit?`,
defaulting to all of `g.events`), tracking whether the shared turn is an extra
turn (CR 805.4 / 805.8 / 810.2). -/
def currentSharedTurnState (g : Game) (limit? : Option Nat := none) :
    Array PlayerId × Bool :=
  let endIdx := min (limit?.getD g.events.size) g.events.size
  Id.run do
    let mut seats : Array PlayerId := #[⟨0⟩]
    let mut seatsExtra : Bool := false
    let mut seenStartOrTurnBegan : Bool := false
    let mut seenPreLogStep : Bool := false
    for h : i in [0:endIdx] do
      let ev := g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))
      match ev.change with
      | .engine (.startingPlayer v)
      | .engine (.restartGame v _) =>
        seats := #[v]
        seatsExtra := false
        seenStartOrTurnBegan := true
      | .rules (.turn (.turnBegan q extra)) =>
        seenStartOrTurnBegan := true
        if extra == seatsExtra && seats[0]?.any (fun s0 => g.areTeammates s0 q) && !seats.contains q then
          seats := seats.push q
        else
          seats := #[q]
          seatsExtra := extra
      | .rules (.turn (.stepBegan _ ap))
      | .rules (.turn (.turnEnded ap)) =>
        if !seenStartOrTurnBegan then
          if !seenPreLogStep then
            seenPreLogStep := true
            let team := g.teamMembers ap
            let apPos := (team.findIdx? (· == ap)).getD 0
            let s0 := team.extract 0 (apPos + 1)
            seats := if s0.isEmpty then #[ap] else s0
            seatsExtra := g.inferPreLogTurnIsExtra ap ev.turn
          else if seats[0]?.any (fun s0 => g.areTeammates s0 ap) && !seats.contains ap then
            seats := seats.push ap
      | _ => pure ()
    if !seenStartOrTurnBegan && !seenPreLogStep then
      let ap := g.activePlayer
      let team := g.teamMembers ap
      let apPos := (team.findIdx? (· == ap)).getD 0
      let s0 := team.extract 0 (apPos + 1)
      seats := if s0.isEmpty then #[ap] else s0
      seatsExtra := g.inferPreLogTurnIsExtra ap g.turnNumber
    return (seats, seatsExtra)

/-- Seats that have begun as part of the current shared turn in `g.events`
(CR 805.4 / 805.8 / 810.2). In non-team games this has size 1 (`#[g.activePlayer]`). -/
def currentSharedTurnSeats (g : Game) : Array PlayerId :=
  (g.currentSharedTurnState).1

/-- True when the current shared turn is an extra turn (CR 500.7 / 805.8). -/
def currentSharedTurnIsExtra (g : Game) : Bool :=
  (g.currentSharedTurnState).2

/-- Seat of the most recent regular (non-extra) turn in `g.events`, defaulting
to `g.startingPlayer` before any turn events (CR 500.7 / 805.4 / 805.8). -/
def lastRegularTurnSeat (g : Game) : PlayerId := Id.run do
  let mut seat : PlayerId := g.startingPlayer
  let mut seenStart : Bool := false
  let mut seenTurnBegan : Bool := false
  let mut seenPreLogStep : Bool := false
  for ev in g.events do
    match ev.change with
    | .engine (.startingPlayer v) =>
      seat := v
      seenStart := true
      seenTurnBegan := false
    | .rules (.turn (.turnBegan q extra)) =>
      seenTurnBegan := true
      if !extra then
        seat := q
    | .rules (.turn (.stepBegan _ ap))
    | .rules (.turn (.turnEnded ap)) =>
      if !seenTurnBegan then
        seenPreLogStep := true
        if !g.inferPreLogTurnIsExtra ap ev.turn then
          seat := ap
    | _ => pure ()
  if !seenStart && !seenTurnBegan && !seenPreLogStep &&
      !g.inferPreLogTurnIsExtra g.activePlayer g.turnNumber then
    seat := g.activePlayer
  return seat

/-- True when `g.activePlayer` is the first living seat of the current shared turn
(CR 805.4 / 810.2). Always true in non-team games. -/
def isSharedTurnFirstSeat (g : Game) : Bool :=
  g.currentSharedTurnSeats.size ≤ 1

/-- True when no further living teammate seat remains in the current shared turn
(CR 805.4 / 805.8 / 810.2). Always true in non-team games. -/
def isSharedTurnFinalSeat (g : Game) : Bool :=
  let n := g.players.size
  if n == 0 then true
  else
    let seats := g.currentSharedTurnSeats
    Id.run do
      for k in [1:n+1] do
        let q : PlayerId := ⟨(g.activePlayer.idx + k) % n⟩
        if g.stillInGame q then
          return !(g.areTeammates g.activePlayer q && !seats.contains q)
      return true

/-- Whether a new shared turn of `p` (or `p`'s Two-Headed Giant teammate, CR 805.4 /
805.8 / 810.2) has begun (`TurnEvent.turnBegan`) in `g.events` after the creation of
continuous effect `eid` (CR 611.2a). -/
def hasTurnBegunSince (g : Game) (eid : EffectId) (p : PlayerId) : Bool :=
  g.events.foldl (fun (seats, seatsExtra, seenCreate, seenTurn) ev =>
    match ev.change with
    | .engine (.startingPlayer v) => (#[v], false, seenCreate, seenTurn)
    | .rules (.continuousEffect (.created id _)) =>
      if id == eid then (seats, seatsExtra, true, false)
      else (seats, seatsExtra, seenCreate, seenTurn)
    | .rules (.turn (.turnBegan q extra)) =>
      let sameSharedTurn :=
        extra == seatsExtra && seats[0]?.any (fun s0 => g.areTeammates s0 q) && !seats.contains q
      let seats' := if sameSharedTurn then seats.push q else #[q]
      if !sameSharedTurn && seenCreate && (q == p || g.areTeammates q p) then
        (seats', extra, seenCreate, true)
      else
        (seats', extra, seenCreate, seenTurn)
    | _ => (seats, seatsExtra, seenCreate, seenTurn)) (#[⟨0⟩], false, false, false) |>.2.2.2

/-- Whether another shared turn has begun (`TurnEvent.turnBegan _ _`) in `g.events`
after the first new shared turn of `p` (and `p`'s Two-Headed Giant teammate, CR 805.4 /
805.8 / 810.2) that began since continuous effect `eid` was created (CR 724.1: "during
their next turn" lasts until the beginning of the next turn). -/
def hasTurnAfterBegunSince (g : Game) (eid : EffectId) (p : PlayerId) : Bool :=
  g.events.foldl (fun (seats, seatsExtra, seenCreate, seenTeamTurn, seenAfter) ev =>
    match ev.change with
    | .engine (.startingPlayer v) => (#[v], false, seenCreate, seenTeamTurn, seenAfter)
    | .rules (.continuousEffect (.created id _)) =>
      if id == eid then (seats, seatsExtra, true, false, false)
      else (seats, seatsExtra, seenCreate, seenTeamTurn, seenAfter)
    | .rules (.turn (.turnBegan q extra)) =>
      let sameSharedTurn :=
        extra == seatsExtra && seats[0]?.any (fun s0 => g.areTeammates s0 q) && !seats.contains q
      let seats' := if sameSharedTurn then seats.push q else #[q]
      if sameSharedTurn || !seenCreate || seenAfter then
        (seats', extra, seenCreate, seenTeamTurn, seenAfter)
      else if seenTeamTurn then
        (seats', extra, seenCreate, seenTeamTurn, true)
      else if q == p || g.areTeammates q p then
        (seats', extra, seenCreate, true, false)
      else
        (seats', extra, seenCreate, seenTeamTurn, seenAfter)
    | _ => (seats, seatsExtra, seenCreate, seenTeamTurn, seenAfter))
    (#[⟨0⟩], false, false, false, false) |>.2.2.2.2

/-- `(begun, ended)` for the first combat phase of `p` (or `p`'s 2HG teammate) that
begins in `g.events` after continuous effect `eid` was created (CR 724.1, Secret of Bloodbending). -/
def combatWindowSince (g : Game) (eid : EffectId) (p : PlayerId) : Bool × Bool :=
  let res := g.events.foldl (fun (active, seenCreate, begun, ended) ev =>
    match ev.change with
    | .engine (.startingPlayer v) => (v, seenCreate, begun, ended)
    | .rules (.turn (.turnBegan q _)) => (q, seenCreate, begun, ended)
    | .rules (.turn (.stepBegan _ q)) => (q, seenCreate, begun, ended)
    | .rules (.continuousEffect (.created id _)) =>
      if id == eid then (active, true, false, false)
      else (active, seenCreate, begun, ended)
    | .rules (.turn (.phaseBegan .combat)) =>
      if seenCreate && !begun && (active == p || g.areTeammates active p) then
        (active, true, true, false)
      else (active, seenCreate, begun, ended)
    | .rules (.turn (.phaseEnded .combat)) =>
      if seenCreate && begun && !ended then
        (active, true, true, true)
      else (active, seenCreate, begun, ended)
    | _ => (active, seenCreate, begun, ended)) (g.startingPlayer, false, false, false)
  (res.2.2.1, res.2.2.2)

/-- Whether `p`'s first combat phase after creation of `eid` has begun. -/
@[inline] def hasCombatBegunSince (g : Game) (eid : EffectId) (p : PlayerId) : Bool :=
  (g.combatWindowSince eid p).1

/-- Whether `p`'s first combat phase after creation of `eid` has ended. -/
@[inline] def hasCombatEndedSince (g : Game) (eid : EffectId) (p : PlayerId) : Bool :=
  (g.combatWindowSince eid p).2

/-- Timestamp `(tier, sub)` of `k` counters on `oid` (CR 613.7c): putting a new
counter of kind `k` on `oid` gives all `k` counters on `oid` that new timestamp. -/
def counterTimestamp (g : Game) (oid : ObjectId) (k : CounterKind) : Nat × Nat :=
  match g.findObject? oid with
  | some o =>
    match o.counterEventIdx.find? (·.1 == k) with
    | some (_, idx) => if idx < g.events.size then (1, idx) else (0, 1)
    | none => (0, 1)
  | none => (0, 1)

/-- Timestamp `(tier, sub)` when `oid` became suspected (CR 613.7 / 701.60c). -/
def suspectedTimestamp (g : Game) (oid : ObjectId) : Nat × Nat :=
  match g.findObject? oid with
  | some o =>
    match o.status.suspectedEventIdx with
    | some idx => if idx < g.events.size then (1, idx) else (0, 1)
    | none => (0, 1)
  | none => (0, 1)

/-- Timestamp `(tier, sub)` when `aura` most recently became attached to `hostId` (CR 613.7e). -/
def attachmentTimestamp (g : Game) (aura : GameObject) (hostId : ObjectId) : Nat × Nat :=
  let cur := if aura.isLkiSnapshot then aura else (g.findObject? aura.id).getD aura
  match cur.attachedEventIdx with
  | some (hid, idx) =>
    if hid == hostId && idx < g.events.size then (1, idx)
    else (0, 2 + aura.timestamp)
  | none => (0, 2 + aura.timestamp)

/-- Timestamp `(tier, sub)` when `obj` entered its current zone (CR 613.7d). -/
def objectEntryTimestamp (g : Game) (obj : GameObject) : Nat × Nat :=
  if obj.isLkiSnapshot then
    Id.run do
      let oid := obj.id
      let mut alive := false
      let mut ts? : Option Nat := none
      for h : i in [0:g.events.size] do
        match (g.events[i]'h.upper).change with
        | .rules (.zone (.moved before after ..)) =>
          if before.id == some oid && after.id != some oid then alive := false
          if after.id == some oid then alive := true; ts? := some i
        | .rules (.zone (.created eo _)) =>
          if eo.id == some oid then alive := true; ts? := some i
        | .rules (.zone (.ceasedToExist eo)) =>
          if eo.id == some oid then alive := false
        | .rules (.stackObject (.copied _ copy _)) =>
          if copy.id == some oid then alive := true; ts? := some i
        | .rules (.triggerQueue (.putOnStack stackObj _ _ _)) =>
          if stackObj == oid && !alive then alive := true; ts? := some i
        | .rules (.cast (.abilityActivated ability source _ (.nonMana ..))) =>
          if ability == oid && !alive && source.id != some oid then alive := true; ts? := some i
        | .engine (.materializeObject o _ _) =>
          if o.id == oid then alive := true; ts? := some i
        | _ => pure ()
      return match ts? with
        | some idx => (1, idx)
        | none => (0, 2 + obj.timestamp)
  else
    let cur := (g.findObject? obj.id).getD obj
    match cur.entryEventIdx with
    | some idx => if idx < g.events.size then (1, idx) else (0, 2 + obj.timestamp)
    | none => (0, 2 + obj.timestamp)

/-- Timestamp `(tier, sub)` when continuous effect `eid` was created (CR 613.7b). -/
def effectTimestamp (g : Game) (eid : EffectId) (pos : Nat) : Nat × Nat :=
  let ix := g.stateIndex
  match ix.effectCreatedIdx? eid with
  | some i =>
    if h : i < g.events.size then
      match g.events[i].change with
      | .rules (.continuousEffect (.created id _)) =>
        if id == eid then (1, i) else (0, 1000000 + pos)
      | _ => (0, 1000000 + pos)
    else (0, 1000000 + pos)
  | none =>
    if ix.indexedEventsSize == g.events.size then
      (0, 1000000 + pos)
    else Id.run do
      for h : rev in [0:g.events.size] do
        have hrev : rev < g.events.size := h.upper
        let i := g.events.size - 1 - rev
        match (g.events[i]'(by omega)).change with
        | .rules (.continuousEffect (.created id _)) =>
          if id == eid then return (1, i)
        | _ => pure ()
      return (0, 1000000 + pos)

/-- Later of two CR 613.7 `(tier, sub)` timestamps (CR 613.7a). -/
def maxTs (a b : Nat × Nat) : Nat × Nat :=
  if a.1 != b.1 then
    if a.1 > b.1 then a else b
  else
    if a.2 >= b.2 then a else b

/-- Fallback `(tier, key)` timestamp for when `obj` entered its current zone
without an explicit `Status.worldSupertypeSince` stamp (CR 205.4f / 704.5k):
uses `(1, bid.raw)` when `obj.entryEventIdx` points to a batched rules event so
simultaneously entering permanents tie, and `(0, obj.timestamp)` otherwise. -/
def worldSupertypeFallbackTs (g : Game) (obj : GameObject) : Nat × Nat :=
  match obj.entryEventIdx with
  | some idx =>
    match g.events[idx]? with
    | some ev =>
      match ev.batch with
      | some bid => (1, bid.raw)
      | none => (0, obj.timestamp)
    | none => (0, obj.timestamp)
  | none => (0, obj.timestamp)

/-- Effective `(tier, key)` timestamp when `obj` continuously began having the
`world` supertype on the battlefield (CR 205.4f / 704.5k). Larger timestamps
represent more recent acquisition (shorter time with the `world` supertype). -/
def worldSupertypeTimestamp (g : Game) (obj : GameObject) : Nat × Nat :=
  match obj.status.worldSupertypeSince with
  | some ts => ts
  | none => g.worldSupertypeFallbackTs obj

end Game
end Mtg.Engine
