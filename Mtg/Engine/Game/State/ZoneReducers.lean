import Mtg.Engine.Game.State.Core

/-!
# Zone, Stack, Combat & LKI-Follower Reducers (`Game.State.ZoneReducers`)

Pure state-transition appliers for `ZoneEvent`, `StackObjectEvent`, and
`CombatEvent`, plus zone-movement LKI followers (`followMoved`,
`followMovedToZone?`, `followMovedWithOrigin?`, `followMilledPublic?`),
compiling in parallel with `State.PermanentReducers` and `State.Queries`.
-/

namespace Mtg.Engine
namespace Game

/-- Remap `oldId -> newId` in active `.perpetual` continuous effects when an object
changes zones (Pearl Collector ruling #3: perpetual modifications persist across all
zone changes until the end of the game). -/
def remapPerpetualEffects (g : Game) (oldId newId : ObjectId) : Game :=
  if oldId == newId then g
  else if !g.activeEffects.any (fun (_, e) =>
      match e with
      | .layered (.objects ids) _ .perpetual => ids.contains oldId
      | _ => false) then g
  else
    { g with
      activeEffects := g.activeEffects.map fun (eid, e) =>
        match e with
        | .layered (.objects ids) le .perpetual =>
          if ids.contains oldId then
            (eid, .layered (.objects (ids.map (fun x => if x == oldId then newId else x))) le .perpetual)
          else (eid, e)
        | _ => (eid, e) }

/-- Remove `id` from active `.perpetual` continuous effects when the object ceases to exist. -/
def prunePerpetualEffects (g : Game) (id : ObjectId) : Game :=
  if !g.activeEffects.any (fun (_, e) =>
      match e with
      | .layered (.objects ids) _ .perpetual => ids.contains id
      | _ => false) then g
  else
    { g with
      activeEffects := g.activeEffects.filterMap fun (eid, e) =>
        match e with
        | .layered (.objects ids) le .perpetual =>
          if ids.contains id then
            let ids' := ids.filter (· != id)
            if ids'.isEmpty then none else some (eid, .layered (.objects ids') le .perpetual)
          else some (eid, e)
        | _ => some (eid, e) }

@[noinline] def materializeMovedObject (before after : EventObject)
    (toZone : Zone) (entersWith : CounterBag) (evIdx? : Option Nat)
    (newId : ObjectId) (ts : Nat) (printed : CardDef) (existing? : Option GameObject) :
    GameObject :=
  let effToZone := toZone.toOwnerZone after.owner
  let mergedCounters : CounterBag :=
    if after.counters == entersWith ||
        after.counters == (Status.withCounterBag {} entersWith).toCounterBag then
      after.counters
    else
      after.counters.merge entersWith
  let faceDown := (effToZone == .battlefield || effToZone == .stack || effToZone == .exile) && after.faceDown
  let prepared :=
    effToZone == .battlefield && !faceDown &&
      if after.copiable.isSome then after.prepared
      else after.prepared || printed.entersPrepared
  let sick :=
    if after.printed.isSome then after.summoningSick
    else true
  let echoUnpaid :=
    effToZone == .battlefield && !faceDown &&
      (after.echoUnpaid || printed.hasEcho || after.keywords.any (fun | .echo _ => true | _ => false))
  let bestowed :=
    (effToZone == .stack || (effToZone == .battlefield && after.attachedTo.isSome)) && after.bestowed
  let baseStatus : Status :=
    if effToZone == .battlefield then
      { faceDown := faceDown
        manifested := faceDown && after.manifested
        faceDownForest := faceDown && after.faceDownForest
        faceDownCyberman := faceDown && after.faceDownCyberman
        faceDownWard := faceDown && after.faceDownWard
        tapped := after.tapped
        summoningSick := sick
        attackingTarget := after.attackingTarget
        phasedOut := after.phasedOut
        chosenOdd := if !faceDown then after.chosenOdd else none
        chosenCreatureType := if !faceDown then after.chosenCreatureType else none
        chosenPlaneswalkerType := if !faceDown then after.chosenPlaneswalkerType else none
        chosenColor := if !faceDown then after.chosenColor else none
        chosenColors := if !faceDown then after.chosenColors else ColorSet.empty
        chosenName := if !faceDown then after.chosenName else none
        chosenCardType := if !faceDown then after.chosenCardType else none
        craftedWith := after.craftedWith
        chosenBasicLandType := if !faceDown then after.chosenBasicLandType else none
        chosenAnchor := if !faceDown then after.chosenAnchor else none
        chosenNumber := if !faceDown then after.chosenNumber else none
        etbLifePaid := if !faceDown then after.etbLifePaid else none
        chosenPlayer := if !faceDown then after.chosenPlayer else none
        secondChosenPlayer := if !faceDown then after.secondChosenPlayer else none
        protector := if !faceDown then after.protector else none
        prepared := prepared
        transformed := after.transformed
        classLevel := after.classLevel
        echoUnpaid := echoUnpaid
        echoControlEventIdx := if echoUnpaid then evIdx? else none
        bestowed := bestowed
        escaped := after.escaped
        escapeReplacementApplied := after.escapeReplacementApplied
        leftDoorUnlocked := !faceDown && after.leftDoorUnlocked
        rightDoorUnlocked := !faceDown && after.rightDoorUnlocked
        leftDoorUnlockedEventIdx := if !faceDown && after.leftDoorUnlocked then evIdx? else none
        rightDoorUnlockedEventIdx := if !faceDown && after.rightDoorUnlocked then evIdx? else none }
    else if effToZone == .stack then
      { faceDown := faceDown, faceDownWard := faceDown && after.faceDownWard, transformed := after.transformed, bestowed := bestowed }
    else if effToZone == .exile then
      { faceDown := faceDown }
    else {}
  let status :=
    if mergedCounters.isEmpty then baseStatus
    else baseStatus.withCounterBag mergedCounters
  let chosenX : Option Nat :=
    if effToZone == .stack then after.chosenX.orElse (fun _ => existing?.bind (·.chosenX))
    else none
  let attachedTo := if effToZone == .battlefield then after.attachedTo else none
  let attachedToPlayer := if effToZone == .battlefield then after.attachedToPlayer else none
  { id := newId
    printed := printed
    owner := after.owner
    controller :=
      if effToZone == .battlefield || effToZone == .stack || after.printed.isSome then after.controller
      else none
    defaultController :=
      if effToZone == .battlefield then
        after.defaultController.orElse (fun _ => after.controller)
      else none
    zone := effToZone
    status := status
    timestamp := ts
    entryEventIdx := evIdx?
    attachedEventIdx :=
      if effToZone == .battlefield then
        evIdx?.bind (fun idx => attachedTo.map (·, idx))
      else none
    counterEventIdx :=
      match evIdx? with
      | some idx => GameObject.initCounterEventIdx status.counters idx
      | none => #[]
    attachedTo := attachedTo
    attachedToPlayer := attachedToPlayer
    adventurerCard := if effToZone == .stack then after.adventurerCard else none
    unprototypedCard :=
      if effToZone == .stack || effToZone == .battlefield then
        existing?.bind (·.unprototypedCard)
      else none
    chosenX := chosenX
    linkedExile :=
      if effToZone == .battlefield then
        match existing? with
        | some ex => if ex.zone == .stack then ex.linkedExile else #[]
        | none => #[]
      else #[]
    leaveTriggerExile :=
      if effToZone == .battlefield then
        match existing? with
        | some ex => if ex.zone == .stack then ex.leaveTriggerExile else #[]
        | none => #[]
      else #[]
    isCopy := after.isCopy
    isCommander := after.isCommander || before.isCommander || existing?.any (·.isCommander)
    disturbedCast :=
      if effToZone == .battlefield then
        existing?.any (fun ex => ex.zone == .stack && ex.disturbedCast)
      else false }

@[noinline] def applyZoneMovedEvent (g : Game) (before after : EventObject)
    (fromZone toZone : Zone) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (evIdx? : Option Nat) : Game :=
  let effToZone := toZone.toOwnerZone after.owner
  let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
  let ts : Nat := g.timestamp + 1
  let existing? : Option GameObject :=
    before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == fromZone))
  match existing? with
  | some existing =>
    let g := g.stripFromZoneList existing.id fromZone
    let leavingPlay :=
      (fromZone == .battlefield || fromZone == .stack) &&
        effToZone != .battlefield && effToZone != .stack
    let printed0 : CardDef :=
      match after.printed with
      | some p => p
      | none =>
        if leavingPlay then
          if let some origCard := existing.unprototypedCard then
            origCard
          else if existing.status.transformed then
            match existing.printed.otherFace with
            | some front =>
              let keepToken := existing.printed.isToken
              let keepModal := existing.printed.isModalDfc
              { front with
                isToken := keepToken
                isModalDfc := keepModal
                otherFace := some { existing.printed with isToken := keepToken, isModalDfc := keepModal, otherFace := none } }
            | none => existing.printed
          else existing.printed
        else if (effToZone == .battlefield || effToZone == .stack) && after.transformed && !existing.status.transformed then
          match existing.printed.otherFace with
          | some back =>
            let keepToken := existing.printed.isToken
            let keepModal := existing.printed.isModalDfc
            { back with
              isToken := keepToken
              isModalDfc := keepModal
              otherFace := some { existing.printed with isToken := keepToken, isModalDfc := keepModal, otherFace := none } }
          | none => existing.printed
        else existing.printed
    let printed : CardDef := adjustTokenCardDef after.token printed0
    let fresh := materializeMovedObject before after effToZone entersWith evIdx? newId ts printed (some existing)
    let g := g.replaceObjectMoved existing.id fresh
    let g :=
      if fromZone == .stack && effToZone == .battlefield && !existing.leaveTriggerExile.isEmpty then
        existing.leaveTriggerExile.foldl (fun g eid =>
          match h : g.findObjectIdx? eid with
          | some i =>
            have hi : i < g.objects.size := g.findObjectIdx?_lt eid i h
            let ex := g.objects[i]
            if ex.zone == .exile && ex.exiledBy == some existing.id then
              g.setObjectAt i { ex with exiledBy := some newId } hi rfl rfl
            else g
          | none => g) g
      else g
    let g := g.remapPerpetualEffects existing.id newId
    let g :=
      { g with
        nextObjectId := max g.nextObjectId (newId.raw + 1)
        timestamp := max g.timestamp ts }
    g.insertIntoZoneList newId effToZone libPos
  | none =>
    if before.id != after.id || !after.name.isEmpty || !after.types.isEmpty then
      let g :=
        match before.id with
        | some bid => g.stripFromZoneList bid fromZone
        | none => g
      let printed0 :=
        match after.printed.orElse (fun _ => before.printed) with
        | some p => p
        | none =>
          if !after.name.isEmpty || !after.types.isEmpty then after.toCardDef
          else before.toCardDef
      let printed := adjustTokenCardDef after.token printed0
      let fresh := materializeMovedObject before after effToZone entersWith evIdx? newId ts printed none
      let g := g.putObject fresh
      let g :=
        match before.id with
        | some bid => g.remapPerpetualEffects bid newId
        | none => g
      let g :=
        { g with
          nextObjectId := max g.nextObjectId (newId.raw + 1)
          timestamp := max g.timestamp ts }
      g.insertIntoZoneList newId effToZone libPos
    else g

@[noinline] def applyZoneCreatedEvent (g : Game) (object : EventObject)
    (controller : PlayerId) (evIdx? : Option Nat) : Game :=
  let effZone := object.zone.toOwnerZone object.owner
  let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
  let ts : Nat := g.timestamp + 1
  let printed := adjustTokenCardDef object.token object.toCardDef
  let baseStatus : Status :=
    if effZone == Zone.battlefield then
      let faceDown := object.faceDown
      let prepared :=
        !faceDown &&
          if object.copiable.isSome then object.prepared
          else object.prepared || printed.entersPrepared
      let echoUnpaid :=
        !faceDown &&
          (object.echoUnpaid || printed.hasEcho || object.keywords.any (fun | .echo _ => true | _ => false))
      let bestowed := object.attachedTo.isSome && object.bestowed
      { tapped := object.tapped
        summoningSick := true
        attackingTarget := object.attackingTarget
        phasedOut := object.phasedOut
        faceDown := faceDown
        chosenOdd := if !faceDown then object.chosenOdd else none
        chosenCreatureType := if !faceDown then object.chosenCreatureType else none
        chosenPlaneswalkerType := if !faceDown then object.chosenPlaneswalkerType else none
        chosenColor := if !faceDown then object.chosenColor else none
        chosenColors := if !faceDown then object.chosenColors else ColorSet.empty
        chosenName := if !faceDown then object.chosenName else none
        chosenCardType := if !faceDown then object.chosenCardType else none
        chosenBasicLandType := if !faceDown then object.chosenBasicLandType else none
        chosenAnchor := if !faceDown then object.chosenAnchor else none
        chosenNumber := if !faceDown then object.chosenNumber else none
        etbLifePaid := if !faceDown then object.etbLifePaid else none
        chosenPlayer := if !faceDown then object.chosenPlayer else none
        secondChosenPlayer := if !faceDown then object.secondChosenPlayer else none
        protector := if !faceDown then object.protector else none
        prepared := prepared
        transformed := object.transformed
        classLevel := object.classLevel
        echoUnpaid := echoUnpaid
        echoControlEventIdx := if echoUnpaid then evIdx? else none
        bestowed := bestowed
        leftDoorUnlocked := !faceDown && object.leftDoorUnlocked
        rightDoorUnlocked := !faceDown && object.rightDoorUnlocked
        leftDoorUnlockedEventIdx := if !faceDown && object.leftDoorUnlocked then evIdx? else none
        rightDoorUnlockedEventIdx := if !faceDown && object.rightDoorUnlocked then evIdx? else none }
    else if effZone == Zone.stack || effZone == Zone.exile then
      { faceDown := object.faceDown, bestowed := effZone == .stack && object.bestowed }
    else {}
  let status :=
    if object.counters.isEmpty then baseStatus
    else baseStatus.withCounterBag object.counters
  let ctrl :=
    if effZone == Zone.battlefield || effZone == Zone.stack then
      object.controller.orElse (fun _ => some controller)
    else object.controller
  let attachedTo := if effZone == Zone.battlefield then object.attachedTo else none
  let attachedToPlayer := if effZone == Zone.battlefield then object.attachedToPlayer else none
  let fresh : GameObject :=
    { id := newId
      printed := printed
      owner := object.owner
      controller := ctrl
      defaultController :=
        if effZone == Zone.battlefield then
          object.defaultController.orElse (fun _ => ctrl)
        else none
      zone := effZone
      status := status
      timestamp := ts
      entryEventIdx := evIdx?
      attachedEventIdx :=
        if effZone == Zone.battlefield then
          evIdx?.bind (fun idx => attachedTo.map (·, idx))
        else none
      counterEventIdx :=
        match evIdx? with
        | some idx => GameObject.initCounterEventIdx status.counters idx
        | none => #[]
      attachedTo := attachedTo
      attachedToPlayer := attachedToPlayer
      adventurerCard := object.adventurerCard
      isCopy := object.isCopy
      isCommander := object.isCommander
      chosenX := if effZone == Zone.stack then object.chosenX else none }
  let g := g.putObject fresh
  let g :=
    { g with
      nextObjectId := max g.nextObjectId (newId.raw + 1)
      timestamp := max g.timestamp ts }
  g.insertIntoZoneList newId fresh.zone

@[noinline] def applyZoneCeasedEvent (g : Game) (object : EventObject) : Game :=
  match object.id with
  | none => g
  | some id =>
    let g :=
      match g.findObject? id with
      | some cur => g.stripFromZoneList id cur.zone
      | none => g
    let g := g.stripFromZoneList id object.zone
    (g.prunePerpetualEffects id).removeObjectById id

/-- Apply one `ZoneEvent` in isolation (CR 400.6, 400.7, 111.10, 704.5d–e). -/
def applyZoneEvent (g : Game) (e : ZoneEvent) (evIdx? : Option Nat := none) : Game :=
  match e with
  | .moved before after fromZone toZone _ _ entersWith libPos _ =>
    applyZoneMovedEvent g before after fromZone toZone entersWith libPos evIdx?
  | .created object controller =>
    applyZoneCreatedEvent g object controller evIdx?
  | .ceasedToExist object =>
    applyZoneCeasedEvent g object

/-- Immediate CR 400.7 successor of `id` recorded by `ZoneEvent.moved` in `g.events`, if any. -/
def followMovedStep? (g : Game) (id : ObjectId) : Option ObjectId :=
  g.events.reverse.findSome? (fun e =>
    match e.change with
    | .rules (.zone (.moved before after _ _ _ _ _ _)) =>
      if before.id == some id then
        match after.id with
        | some next => if next != id then some next else none
        | none => none
      else none
    | _ => none)

/-- Fueled cycle-safe follower for `followMoved` (bounded by `g.events.size`). -/
def followMovedFuel (g : Game) : Nat → Array ObjectId → ObjectId → ObjectId
  | 0, _, id => id
  | fuel + 1, visited, id =>
    match g.followMovedStep? id with
    | some next =>
      if visited.contains next then id
      else g.followMovedFuel fuel (visited.push id) next
    | none => id

/-- The object a moved object became, following `ZoneEvent.moved` records in
`g.events` (CR 400.7), guarded against synthetic cycles with a visited set and
fuel bounded by `g.events.size`. -/
def followMoved (g : Game) (id : ObjectId) : ObjectId :=
  g.followMovedFuel g.events.size #[] id

/-- Single-hop CR 400.7e new-object lookup into `expectedZone`: returns `o` if
`id` itself is live in `expectedZone`, or if `id`'s immediate `ZoneEvent.moved`
placed it into `toZone` (`expectedZone toZone`) as `afterId` and `afterId` is
still live in `toZone` (has not flickered or moved again). -/
def followMovedToZone? (g : Game) (id : ObjectId) (expectedZone : Zone → Bool) :
    Option GameObject :=
  match g.findObject? id with
  | some o => if expectedZone o.zone then some o else none
  | none =>
    match g.events.reverse.findSome? (fun e =>
      match e.change with
      | .rules (.zone (.moved before after _ toZone _ _ _ _)) =>
        if before.id == some id then
          after.id.filter (· != id) |>.map (·, toZone)
        else none
      | _ => none) with
    | some (afterId, toZone) =>
      if !expectedZone toZone then none
      else (g.findObject? afterId).filter (·.zone == toZone)
    | none => none

/-- Single-hop CR 400.7e / 713.8c lookup of ALL live objects `id` became in
`expectedZone` (returns one element for a normal card and both front-face cards
when a melded permanent splits on leaving the battlefield). -/
def followMovedAllToZone (g : Game) (id : ObjectId) (expectedZone : Zone → Bool) :
    Array GameObject :=
  match g.findObject? id with
  | some o => if expectedZone o.zone then #[o] else #[]
  | none =>
    Id.run do
      let mut out : Array GameObject := #[]
      for e in g.events do
        match e.change with
        | .rules (.zone (.moved before after _ toZone _ _ _ _ _)) =>
          if before.id == some id && expectedZone toZone then
            if let some afterId := after.id.filter (· != id) then
              if let some live := (g.findObject? afterId).filter (·.zone == toZone) then
                if !out.any (·.id == live.id) then
                  out := out.push live
        | _ => pure ()
      return out

/-- Like `followMovedAllToZone`, also returning the `fromZone` of each moved card. -/
def followMovedAllWithOrigin (g : Game) (id : ObjectId) (expectedZone : Zone → Bool) :
    Array (GameObject × Zone) :=
  match g.findObject? id with
  | some o => if expectedZone o.zone then #[(o, o.zone)] else #[]
  | none =>
    Id.run do
      let mut out : Array (GameObject × Zone) := #[]
      for e in g.events do
        match e.change with
        | .rules (.zone (.moved before after fromZone toZone _ _ _ _ _)) =>
          if before.id == some id && expectedZone toZone then
            if let some afterId := after.id.filter (· != id) then
              if let some live := (g.findObject? afterId).filter (·.zone == toZone) then
                if !out.any (fun (x, _) => x.id == live.id) then
                  out := out.push (live, fromZone)
        | _ => pure ()
      return out

/-- Like `followMovedToZone?`, also returning the `fromZone` recorded on `id`'s
immediate `ZoneEvent.moved` (or `o.zone` when `id` itself is in `expectedZone`). -/
def followMovedWithOrigin? (g : Game) (id : ObjectId) (expectedZone : Zone → Bool) :
    Option (GameObject × Zone) :=
  match g.findObject? id with
  | some o => if expectedZone o.zone then some (o, o.zone) else none
  | none =>
    match g.events.reverse.findSome? (fun e =>
      match e.change with
      | .rules (.zone (.moved before after fromZone toZone _ _ _ _)) =>
        if before.id == some id then
          after.id.filter (· != id) |>.map (·, fromZone, toZone)
        else none
      | _ => none) with
    | some (afterId, fromZone, toZone) =>
      if !expectedZone toZone then none
      else ((g.findObject? afterId).filter (·.zone == toZone)).map (·, fromZone)
    | none => none

/-- Whether `z` is a public zone (CR 400.2). -/
@[inline] def isPublicZone (z : Zone) : Bool :=
  z.isPublic

/-- CR 701.17c: find the object resulting from milling `preId` (`ZoneVerb.mill`)
if it moved from a library into a public zone and is still live in that zone. -/
def followMilledPublic? (g : Game) (preId : ObjectId) : Option GameObject :=
  match g.events.reverse.findSome? (fun e =>
    match e.change with
    | .rules (.zone (.moved before after (.library _) toZone .mill _ _ _)) =>
      if before.id == some preId && isPublicZone toZone then
        after.id.map (·, toZone)
      else none
    | _ => none) with
  | some (afterId, toZone) =>
    (g.findObject? afterId).filter (·.zone == toZone)
  | none => none

/-- Apply a `StackObjectEvent` to `g` (CR 608 / 707.10). -/
def applyStackObjectEvent (g : Game) (e : StackObjectEvent) (evIdx? : Option Nat := none) : Game :=
  match e with
  | .copied original copy controller =>
    let newId : ObjectId := copy.id.getD ⟨g.nextObjectId⟩
    let ts : Nat := g.timestamp + 1
    let origObj? := (g.findObject? original).filter (·.zone == .stack)
    let origEntry? := g.stack.find? (·.objectId == original)
    let isFaceDown := copy.faceDown || origObj?.any (·.status.faceDown)
    let isFaceDownWard := isFaceDown && (copy.faceDownWard || origObj?.any (·.status.faceDownWard))
    let faceDownCard : CardDef :=
      { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2),
        keywords := if isFaceDownWard then #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))] else #[] }
    let printed :=
      if isFaceDown then
        copy.copiable.getD faceDownCard
      else
        match copy.copiable.orElse (fun _ => copy.printed) with
        | some p => p
        | none =>
          match origObj? with
          | some o => o.printed
          | none => copy.toCardDef
    let timeCounters :=
      let c := copy.counters.count .time
      if c > 0 then c else origObj?.map (·.status.time) |>.getD 0
    let isTransformedCopy := !isFaceDown && origObj?.any (·.status.transformed)
    let baseStatus : Status := { faceDown := isFaceDown, faceDownWard := isFaceDownWard, transformed := isTransformedCopy }
    let copyStatus : Status :=
      if timeCounters > 0 then { baseStatus with counters := baseStatus.counters.set .time timeCounters }
      else baseStatus
    let counterEvIdx :=
      match evIdx? with
      | some idx => GameObject.initCounterEventIdx copy.counters idx
      | none => #[]
    let fresh : GameObject :=
      match origObj? with
      | some orig =>
        -- CR 707.10: A copy of a spell or ability on the stack is not cast and
        -- only copies choices made for it (modes, targets, X, whether it was
        -- kicked/gifted/etc.), not cast-origin flags or linked cards.
        { id := newId
          printed := printed
          owner := controller
          controller := some controller
          zone := .stack
          status := copyStatus
          timestamp := ts
          entryEventIdx := evIdx?
          counterEventIdx := counterEvIdx
          isCopy := true
          chosenX := copy.chosenX.orElse (fun _ => orig.chosenX)
          castTimeMaxPower := copy.castTimeMaxPower.orElse (fun _ => orig.castTimeMaxPower)
          adventurerCard := if isFaceDown then none else orig.adventurerCard
          abilityEffect := orig.abilityEffect
          triggeredAbility := orig.triggeredAbility
          isReflexive := orig.isReflexive
          sourceId := orig.sourceId
          triggerCauseId := orig.triggerCauseId
          triggerCauseIds := orig.triggerCauseIds
          triggerCauseAttachmentId? := orig.triggerCauseAttachmentId?
          triggerCauseController := orig.triggerCauseController
          triggerCausePlayers := orig.triggerCausePlayers
          triggerCauseVotes := orig.triggerCauseVotes
          triggerCausePower := orig.triggerCausePower
          triggerCauseStatus := orig.triggerCauseStatus
          triggerCauseCounters := orig.triggerCauseCounters }
      | none =>
        { id := newId
          printed := printed
          owner := controller
          controller := some controller
          zone := .stack
          status := copyStatus
          timestamp := ts
          entryEventIdx := evIdx?
          counterEventIdx := counterEvIdx
          isCopy := true
          chosenX := copy.chosenX
          castTimeMaxPower := copy.castTimeMaxPower
          adventurerCard := if isFaceDown then none else copy.adventurerCard }
    let entry : StackEntry :=
      match origEntry? with
      | some origE =>
        { origE with
          objectId := newId
          controller := controller }
      | none =>
        let modes :=
          g.events.foldl (fun acc ev =>
            match ev.change with
            | .rules (.cast (.announced oid ms _ _)) =>
              if oid == original && !ms.isEmpty then ms else acc
            | _ => acc) #[]
        let (tgts, div, skipped) :=
          g.events.foldl (fun acc ev =>
            match ev.change with
            | .rules (.cast (.targeted oid ts dv sk)) =>
              if oid == original then
                let ( _, prevDiv, prevSk ) := acc
                (ts, if dv.isEmpty then prevDiv else dv, if sk.isEmpty then prevSk else sk)
              else acc
            | _ => acc) (#[], #[], #[])
        { objectId := newId
          controller := controller
          targets := tgts
          dividedDamage := div
          skippedOptionalSlots := skipped
          chosenMode := modes[0]?
          extraModes := if modes.size > 1 then modes.extract 1 modes.size else #[]
          targetsAnnounced := true }
    let g := g.putObject fresh
    let stk :=
      match h : g.stack.findIdx? (·.objectId == newId) with
      | some i => g.stack.set i entry (Array.findIdx?_eq_some_iff_getElem.mp h).1
      | none => g.stack.push entry
    { g with
      stack := stk
      nextObjectId := max g.nextObjectId (newId.raw + 1)
      timestamp := max g.timestamp ts }
  | .resolved .. | .removedOnResolution .. => g

/-- Apply a `CombatEvent` to `g` (CR 506–511). -/
def applyCombatEvent (g : Game) (e : CombatEvent) : Game :=
  match e with
  | .attackersDeclared _ decls =>
    decls.foldl (fun acc (attacker, target) =>
      match h : attacker.id.bind acc.findObjectIdx? with
      | some i =>
        have hi : i < acc.objects.size := acc.option_bind_findObjectIdx?_lt attacker.id i h
        let o := acc.objects[i]
        acc.setObjectAt i { o with status :=
          { o.status with attackingTarget := some target } } hi rfl rfl
      | none => acc) g
  | .becameAttacking creature target =>
    match h : creature.id.bind g.findObjectIdx? with
    | some i =>
      have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt creature.id i h
      let o := g.objects[i]
      g.setObjectAt i { o with status :=
        { o.status with attackingTarget := some target } } hi rfl rfl
    | none => g
  | .blockersDeclared _ decls =>
    decls.foldl (fun acc (blocker, attackerId) =>
      match h : blocker.id.bind acc.findObjectIdx? with
      | some i =>
        have hi : i < acc.objects.size := acc.option_bind_findObjectIdx?_lt blocker.id i h
        let o := acc.objects[i]
        let st :=
          { o.status with
            blocking :=
              if o.status.blocking.contains attackerId then o.status.blocking
              else o.status.blocking.push attackerId }
        acc.setObjectAt i { o with status := st } hi rfl rfl
      | none => acc) g
  | .becameBlocked attacker _ _ =>
    match h : attacker.id.bind g.findObjectIdx? with
    | some i =>
      have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt attacker.id i h
      let o := g.objects[i]
      g.setObjectAt i { o with status :=
        { o.status with blocked := true } } hi rfl rfl
    | none => g
  | .addedBlockers _ _ _ _ _ => g
  | .remainedUnblocked _ => g
  | .damageAssigned _ forAttackers batch =>
    if forAttackers then
      { g with assignedCombatDamage := batch }
    else
      { g with assignedCombatDamage := g.assignedCombatDamage ++ batch }
  | .removedFromCombat object =>
    match h : object.id.bind g.findObjectIdx? with
    | some i =>
      have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt object.id i h
      let o := g.objects[i]
      let st0 :=
        { o.status with
          attackingTarget := none
          blocking := #[]
          blocked := false }
      g.setObjectAt i { o with status := st0 } hi rfl rfl
    | none => g

end Game
end Mtg.Engine
