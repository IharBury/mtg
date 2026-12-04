import Mtg.Engine.Game.State.Core

/-!
# Core `Game` Event Reducers (`Game.State.Reducers`)

Pure state-transition appliers for `ContinuousEffectEvent`, `PermanentEvent`,
`DamageEvent`, `LifeEvent`, `ZoneEvent`, `PlayerEvent`, `TriggerQueueEvent`,
`StackObjectEvent`, and `CombatEvent`, plus zone-movement LKI followers,
compiling in parallel with `State.Queries`.
-/

namespace Mtg.Engine
namespace Game

/-- Apply one `ContinuousEffectEvent` in isolation (CR 611). -/
def applyContinuousEffectEvent (g : Game) (e : ContinuousEffectEvent) : Game :=
  match e with
  | .created effectId spec =>
    { g with
      nextEffectId := max g.nextEffectId (effectId.raw + 1)
      activeEffects := g.activeEffects.push (effectId, spec) }
  | .expired effectId _ =>
    match g.activeEffects.findIdx? (·.1 == effectId) with
    | none => g
    | some idx =>
      { g with
        nextEffectId := max g.nextEffectId (effectId.raw + 1)
        activeEffects := g.activeEffects.eraseIdx! idx }

/-- Apply one `PermanentEvent` in isolation (CR 110.5, 122, 701.3, 701.26). -/
def applyPermanentEvent (g : Game) (e : PermanentEvent) (evIdx? : Option Nat := none) : Game :=
  let findEventIdx? (object : EventObject) : Option Nat :=
    object.id.bind g.findObjectIdx?
  match e with
  | .tapped object _ =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let s := { o.status with tapped := true }
      g.setObjectAt i { o with status := s }
    | none => g
  | .untapped object =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let s := { o.status with tapped := false }
      g.setObjectAt i { o with status := s }
    | none => g
  | .phasedOut object indirectly =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let pw := if indirectly then o.attachedTo else none
      g.setObjectAt i { o with status := { o.status with phasedOut := true, phasedWith := pw } }
    | none => g
  | .phasedIn object _ =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with status := { o.status with
          phasedOut := false
          phasedWith := none
          phasedOutController := none
          phasedOutEventIdx := none } }
    | none => g
  | .transformed object nowBackFace =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let printed :=
        if o.status.transformed != nowBackFace then
          match o.printed.otherFace with
          | some face =>
            let keepToken := o.printed.isToken
            { face with
              isToken := keepToken
              otherFace := some { o.printed with isToken := keepToken, otherFace := none } }
          | none => o.printed
        else o.printed
      g.setObjectAt i { o with printed, status := { o.status with transformed := nowBackFace } }
    | none => g
  | .turnedFaceUp object =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with status := { o.status with faceDown := false, manifested := false } }
    | none => g
  | .turnedFaceDown object =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with status := { o.status with faceDown := true } }
    | none => g
  | .counters (.player p) .poison (.removed n) _ =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      -- CR 810.10b: remove from `p` first, spilling any remainder across teammates.
      let takeSelf := Nat.min pl.poison n
      let players0 := g.players.set! p.idx (pl.setCounter .poison (pl.poison - takeSelf))
      let rem0 := n - takeSelf
      if rem0 == 0 then { g with players := players0 }
      else
        let (playersFinal, _) :=
          (g.teamMembers p).foldl (fun (pls, rem) q =>
            if rem == 0 || q == p then (pls, rem)
            else if hq : q.idx < pls.size then
              let mq := pls[q.idx]
              let takeMate := Nat.min mq.poison rem
              (pls.set! q.idx (mq.setCounter .poison (mq.poison - takeMate)), rem - takeMate)
            else (pls, rem)) (players0, rem0)
        { g with players := playersFinal }
    else g
  | .counters (.player p) kind delta _ =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      let cur := pl.counterCount kind
      let next :=
        match delta with
        | .put n => cur + n
        | .removed n => cur - n
      { g with players := g.players.set! p.idx (pl.setCounter kind next) }
    else g
  | .counters (.object object) kind delta _ =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let st' := o.status.applyCounterDelta kind delta
      let o' := { o with status := st' }
      let o'' :=
        match delta, evIdx? with
        | .put n, some idx =>
          if n > 0 then o'.setCounterEventIdx kind idx else o'
        | .removed _, _ =>
          if st'.counterCount kind == 0 then o'.eraseCounterEventIdx kind else o'
        | _, _ => o'
      g.setObjectAt i o''
    | none => g
  | .attached attachment host _ =>
    match findEventIdx? attachment with
    | some i =>
      let o := g.objects[i]!
      let ts := g.timestamp + 1
      { g.setObjectAt i { o with
          attachedTo := some host
          timestamp := ts
          attachedEventIdx := evIdx?.map (host, ·) } with
        timestamp := ts }
    | none => g
  | .unattached attachment _ =>
    match findEventIdx? attachment with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with attachedTo := none, attachedEventIdx := none }
    | none => g
  | .designation object d gained =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let (g, o') : Game × GameObject :=
        match d with
        | .ringBearer =>
          let clearAll (g : Game) : Game :=
            { g with players := g.players.map fun (pl : Player) =>
                if pl.ringBearerId == some o.id then { pl with ringBearerId := none } else pl }
          let g :=
            match object.controller.orElse (fun _ => o.controller) with
            | some c =>
              if gained then
                g.modifyPlayer c (fun pl => { pl with ringBearerId := some o.id })
              else clearAll g
            | none =>
              if gained then g else clearAll g
          (g, o)
        | .goaded byPlayer untilNextTurn =>
          let (goadedBy, goadedUntilNextTurnOf) :=
            if gained then
              let byNow :=
                if o.status.goadedBy.contains byPlayer then o.status.goadedBy
                else o.status.goadedBy.push byPlayer
              let untilNow :=
                if !untilNextTurn then
                  o.status.goadedUntilNextTurnOf.filter (· != byPlayer)
                else if !o.status.goadedBy.contains byPlayer ||
                    o.status.goadedUntilNextTurnOf.contains byPlayer then
                  if o.status.goadedUntilNextTurnOf.contains byPlayer then
                    o.status.goadedUntilNextTurnOf
                  else
                    o.status.goadedUntilNextTurnOf.push byPlayer
                else
                  o.status.goadedUntilNextTurnOf
              (byNow, untilNow)
            else
              let untilNow := o.status.goadedUntilNextTurnOf.filter (· != byPlayer)
              let byNow :=
                if !untilNextTurn || o.status.goadedUntilNextTurnOf.contains byPlayer then
                  o.status.goadedBy.filter (· != byPlayer)
                else
                  o.status.goadedBy
              (byNow, untilNow)
          (g, { o with status := { o.status with goadedBy, goadedUntilNextTurnOf } })
        | .prepared => (g, { o with status := { o.status with prepared := gained } })
        | .harnessed => (g, { o with status := { o.status with harnessed := gained } })
      g.setObjectAt i o'
    | none =>
      match d, gained, object.id with
      | .ringBearer, false, some oid =>
        { g with players := g.players.map fun (pl : Player) =>
            if pl.ringBearerId == some oid then { pl with ringBearerId := none } else pl }
      | _, _, _ => g
  | .exerted object actor =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let ex :=
        if o.status.exertedUntilNextUntapOf.contains actor then o.status.exertedUntilNextUntapOf
        else o.status.exertedUntilNextUntapOf.push actor
      g.setObjectAt i { o with status := { o.status with exertedUntilNextUntapOf := ex } }
    | none => g
  | .exertCleared object player =>
    match findEventIdx? object with
    | some i =>
      let o := g.objects[i]!
      let ex := o.status.exertedUntilNextUntapOf.filter (· != player)
      g.setObjectAt i { o with status := { o.status with exertedUntilNextUntapOf := ex } }
    | none => g

/-- Apply one `DamageEvent` in isolation (CR 120.3 / 120.4b). -/
def applyDamageEvent (g : Game) (e : DamageEvent) : Game :=
  match e with
  | .dealt _ | .prevented _ _ _ => g
  | .marked objectId amount =>
    match g.findObjectIdx? objectId with
    | some i =>
      let o := g.objects[i]!
      let s := { o.status with damage := o.status.damage + (amount : Int) }
      g.setObjectAt i { o with status := s }
    | none => g
  | .markedCleared objectIds =>
    objectIds.foldl (fun acc id =>
      match acc.findObjectIdx? id with
      | some i =>
        let o := acc.objects[i]!
        acc.setObjectAt i { o with status := { o.status with damage := 0 } }
      | none => acc) g

/-- Apply one `LifeEvent` in isolation (CR 119.2 / 119.3 / 810.9). -/
def applyLifeEvent (g : Game) (e : LifeEvent) : Game :=
  let locked (p : PlayerId) : Bool :=
    g.activeEffects.any fun (_, s) =>
      match s with
      | .playerRule q .lifeLocked d | .playerRule q .lifeCantChange d =>
        (q == p || g.areTeammates q p) && g.durationActive d
      | _ => false
  let setTeamLife (p : PlayerId) (newLife : Int) : Game :=
    let team := g.teamMembers p
    { g with
      players :=
        team.foldl (fun pls q =>
          if hq : q.idx < pls.size then
            pls.set! q.idx { pls[q.idx] with life := newLife }
          else pls) g.players }
  match e with
  | .gained p amount =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      if locked p then g
      else setTeamLife p (pl.life + (amount : Int))
    else g
  | .lost p amount _ _ =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      if locked p then g
      else setTeamLife p (pl.life - (amount : Int))
    else g

/-- Apply one `ZoneEvent` in isolation (CR 400.6, 400.7, 111.10, 704.5d–e). -/
def applyZoneEvent (g : Game) (e : ZoneEvent) (evIdx? : Option Nat := none) : Game :=
  match e with
  | .moved before after fromZone toZone _ _ entersWith libPos =>
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    let ts : Nat := g.timestamp + 1
    let mergedCounters : CounterBag :=
      if after.counters == entersWith ||
          after.counters == (Status.withCounterBag {} entersWith).toCounterBag then
        after.counters
      else
        after.counters.merge entersWith
    let existing? : Option GameObject :=
      before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == fromZone))
    let materialize (printed : CardDef) (existing? : Option GameObject) : GameObject :=
      let faceDown := (toZone == .battlefield || toZone == .stack || toZone == .exile) && after.faceDown
      let prepared :=
        toZone == .battlefield && !faceDown &&
          if after.copiable.isSome then after.prepared
          else after.prepared || printed.entersPrepared
      let sick :=
        if after.printed.isSome then after.summoningSick
        else true
      let baseStatus : Status :=
        if toZone == .battlefield then
          { faceDown := faceDown
            manifested := faceDown && after.manifested
            tapped := after.tapped
            summoningSick := sick
            attackingTarget := after.attackingTarget
            phasedOut := after.phasedOut
            chosenOdd := if !faceDown then after.chosenOdd else none
            chosenCreatureType := if !faceDown then after.chosenCreatureType else none
            chosenColor := if !faceDown then after.chosenColor else none
            chosenName := if !faceDown then after.chosenName else none
            chosenCardType := if !faceDown then after.chosenCardType else none
            chosenAnchor := if !faceDown then after.chosenAnchor else none
            chosenNumber := if !faceDown then after.chosenNumber else none
            prepared := prepared
            transformed := after.transformed }
        else if toZone == .stack || toZone == .exile then
          { faceDown := faceDown }
        else {}
      let status :=
        if mergedCounters.isEmpty then baseStatus
        else baseStatus.withCounterBag mergedCounters
      let chosenX : Option Nat :=
        if toZone == .stack then after.chosenX.orElse (fun _ => existing?.bind (·.chosenX))
        else none
      let attachedTo := if toZone == .battlefield then after.attachedTo else none
      { id := newId
        printed := printed
        owner := after.owner
        controller :=
          if toZone == .battlefield || toZone == .stack || after.printed.isSome then after.controller
          else none
        defaultController :=
          if toZone == .battlefield then
            after.defaultController.orElse (fun _ => after.controller)
          else none
        zone := toZone
        status := status
        timestamp := ts
        entryEventIdx := evIdx?
        attachedEventIdx :=
          if toZone == .battlefield then
            evIdx?.bind (fun idx => attachedTo.map (·, idx))
          else none
        counterEventIdx :=
          match evIdx? with
          | some idx => GameObject.initCounterEventIdx status.counters idx
          | none => #[]
        attachedTo := attachedTo
        adventurerCard := if toZone == .stack then after.adventurerCard else none
        chosenX := chosenX
        isCopy := after.isCopy
        isCommander := after.isCommander || before.isCommander || existing?.any (·.isCommander) }
    match existing? with
    | some existing =>
      let g := g.stripFromZoneList existing.id fromZone
      let leavingPlay :=
        (fromZone == .battlefield || fromZone == .stack) &&
          toZone != .battlefield && toZone != .stack
      let printed0 : CardDef :=
        match after.printed with
        | some p => p
        | none =>
          if leavingPlay && existing.status.transformed then
            match existing.printed.otherFace with
            | some front =>
              let keepToken := existing.printed.isToken
              { front with
                isToken := keepToken
                otherFace := some { existing.printed with isToken := keepToken, otherFace := none } }
            | none => existing.printed
          else if toZone == .battlefield && after.transformed && !existing.status.transformed then
            match existing.printed.otherFace with
            | some back =>
              let keepToken := existing.printed.isToken
              { back with
                isToken := keepToken
                otherFace := some { existing.printed with isToken := keepToken, otherFace := none } }
            | none => existing.printed
          else existing.printed
      let printed : CardDef := adjustTokenCardDef after.token printed0
      let fresh := materialize printed (some existing)
      let g := g.replaceObjectMoved existing.id fresh
      let g :=
        { g with
          nextObjectId := max g.nextObjectId (newId.raw + 1)
          timestamp := max g.timestamp ts }
      g.insertIntoZoneList newId toZone libPos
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
        let fresh := materialize printed none
        let g := g.putObject fresh
        let g :=
          { g with
            nextObjectId := max g.nextObjectId (newId.raw + 1)
            timestamp := max g.timestamp ts }
        g.insertIntoZoneList newId toZone libPos
      else g
  | .created object controller =>
    let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
    let ts : Nat := g.timestamp + 1
    let printed := adjustTokenCardDef object.token object.toCardDef
    let baseStatus : Status :=
      if object.zone == Zone.battlefield then
        let faceDown := object.faceDown
        let prepared :=
          !faceDown &&
            if object.copiable.isSome then object.prepared
            else object.prepared || printed.entersPrepared
        { tapped := object.tapped
          summoningSick := true
          attackingTarget := object.attackingTarget
          phasedOut := object.phasedOut
          faceDown := faceDown
          chosenOdd := if !faceDown then object.chosenOdd else none
          chosenCreatureType := if !faceDown then object.chosenCreatureType else none
          chosenColor := if !faceDown then object.chosenColor else none
          chosenName := if !faceDown then object.chosenName else none
          chosenCardType := if !faceDown then object.chosenCardType else none
          chosenAnchor := if !faceDown then object.chosenAnchor else none
          chosenNumber := if !faceDown then object.chosenNumber else none
          prepared := prepared
          transformed := object.transformed }
      else if object.zone == Zone.stack || object.zone == Zone.exile then
        { faceDown := object.faceDown }
      else {}
    let status :=
      if object.counters.isEmpty then baseStatus
      else baseStatus.withCounterBag object.counters
    let ctrl :=
      if object.zone == Zone.battlefield || object.zone == Zone.stack then
        object.controller.orElse (fun _ => some controller)
      else object.controller
    let attachedTo := if object.zone == Zone.battlefield then object.attachedTo else none
    let fresh : GameObject :=
      { id := newId
        printed := printed
        owner := object.owner
        controller := ctrl
        defaultController :=
          if object.zone == Zone.battlefield then
            object.defaultController.orElse (fun _ => ctrl)
          else none
        zone := object.zone
        status := status
        timestamp := ts
        entryEventIdx := evIdx?
        attachedEventIdx :=
          if object.zone == Zone.battlefield then
            evIdx?.bind (fun idx => attachedTo.map (·, idx))
          else none
        counterEventIdx :=
          match evIdx? with
          | some idx => GameObject.initCounterEventIdx status.counters idx
          | none => #[]
        attachedTo := attachedTo
        adventurerCard := object.adventurerCard
        isCopy := object.isCopy
        isCommander := object.isCommander
        chosenX := if object.zone == Zone.stack then object.chosenX else none }
    let g := g.putObject fresh
    let g :=
      { g with
        nextObjectId := max g.nextObjectId (newId.raw + 1)
        timestamp := max g.timestamp ts }
    g.insertIntoZoneList newId fresh.zone
  | .ceasedToExist object =>
    match object.id with
    | none => g
    | some id =>
      let g :=
        match g.findObject? id with
        | some cur => g.stripFromZoneList id cur.zone
        | none => g
      let g := g.stripFromZoneList id object.zone
      g.removeObjectById id

/-- Apply a `PlayerEvent` to `g` (CR 104, 106.4, 500.5, 701.4, 701.20–25, 701.34, 701.54, 702.131, 726, 800.4a). -/
def applyPlayerEvent (g : Game) (e : PlayerEvent) : Game :=
  match e with
  | .manaAdded p units =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set! p.idx { pl with manaPool := pl.manaPool.addUnits units } }
    else g
  | .manaSpent p units _ =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set! p.idx { pl with manaPool := pl.manaPool.removeUnits units } }
    else g
  | .manaEmptied p _ keptColorless =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      let pool' : ManaPool :=
        if keptColorless then
          { units := pl.manaPool.units.map (fun u =>
              if u.keepUntilEndOfTurn && g.step != .cleanup then u
              else { u with mana := .colorless }) }
        else if g.step != .cleanup && pl.manaPool.units.any (·.keepUntilEndOfTurn) then
          { units := pl.manaPool.units.filter (·.keepUntilEndOfTurn) }
        else
          {}
      { g with players := g.players.set! p.idx { pl with manaPool := pool' } }
    else g
  | .scried p top bottom _ _ =>
    if h : p.idx < g.players.size then
      if top.isEmpty && bottom.isEmpty then g
      else
        let pl := g.players[p.idx]
        let lower := pl.library.filter (fun id => !top.contains id && !bottom.contains id)
        { g with players := g.players.set! p.idx { pl with library := bottom ++ lower ++ top } }
    else g
  | .surveilled p top graveyard _ _ =>
    if h : p.idx < g.players.size then
      if top.isEmpty && graveyard.isEmpty then g
      else
        let pl := g.players[p.idx]
        let lower := pl.library.filter (fun id => !top.contains id && !graveyard.contains id)
        let keptGy := graveyard.filter (fun id => pl.library.contains id)
        { g with players := g.players.set! p.idx { pl with library := keptGy ++ lower ++ top } }
    else g
  | .shuffled p newOrder =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set! p.idx { pl with library := newOrder } }
    else g
  | .ringTempted p bearer stage =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      let ringBearerId := bearer.orElse (fun _ => pl.ringBearerId)
      { g with players := g.players.set! p.idx { pl with theRingAbilities := stage, ringBearerId } }
    else g
  | .becameMonarch p _ =>
    { g with players := g.players.map (fun pl => { pl with isMonarch := pl.id == p }) }
  | .gainedDesignation p d =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      let pl' :=
        match d with
        | .citysBlessing => { pl with citysBlessing := true }
        | .enduringStory => { pl with enduringStory := true }
      { g with players := g.players.set! p.idx pl' }
    else g
  | .lost p _ =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set! p.idx { pl with lost := true } }
    else g
  | .leftGame p =>
    let g :=
      if h : p.idx < g.players.size then
        let pl := g.players[p.idx]
        { g with players := g.players.set! p.idx { pl with lost := true, leftTheGame := true, isMonarch := false } }
      else g
    { g with
      waitingTriggers := g.waitingTriggers.filter (·.controller != p)
      delayedTriggers := g.delayedTriggers.filter (·.controller != p) }
  | .gameEnded res =>
    { g with result := some res }
  | .proliferated .. | .sheHulkDealtDamage .. | .beheld ..
  | .optionalOnceActed .. | .drawFromEmptyAttempted .. | .facedDilemma ..
  | .lookedAt .. | .revealed .. | .searched .. => g

/-- Apply a `TriggerQueueEvent` to `g` (CR 603.2 / 603.3). -/
def applyTriggerQueueEvent (g : Game) (e : TriggerQueueEvent) (evIdx? : Option Nat := none) : Game :=
  match e with
  | .putOnStack stackObj source controller spec =>
    if (g.findObjectIdx? stackObj).isSome then g
    else
      let ts : Nat := g.timestamp + 1
      let abilityName := spec.abilityName.getD s!"{source.name}'s ability"
      let fresh : GameObject :=
        { id := stackObj
          printed := { name := abilityName, types := #[] }
          owner := source.owner
          controller := some controller
          zone := .stack
          timestamp := ts
          entryEventIdx := evIdx?
          abilityEffect := spec.abilityEffect
          triggeredAbility := spec.triggeredAbility
          isReflexive := spec.isReflexive
          sourceId := spec.sourceId.orElse (fun _ => source.id)
          triggerCauseId := spec.triggerCauseId
          triggerCauseIds := spec.triggerCauseIds
          triggerCauseController := spec.triggerCauseController
          triggerCausePower := spec.triggerCausePower
          triggerCauseStatus := spec.triggerCauseStatus }
      let se : StackEntry :=
        { objectId := stackObj
          controller := controller
          targets := #[]
          delayedTrigger := spec.delayedTrigger
          delayedStepEnv := spec.delayedStepEnv
          lastKnownPower := spec.lastKnownPower
          lastKnownToughness := spec.lastKnownToughness }
      let g := g.putObject fresh
      { g with
        stack := g.stack.push se
        nextObjectId := max g.nextObjectId (stackObj.raw + 1)
        timestamp := max g.timestamp ts
        consecutivePasses := 0 }
  | .triggered .. | .modeChosen .. => g

/-- The object a moved object became, following `ZoneEvent.moved` records in
`g.events` (CR 400.7). -/
partial def followMoved (g : Game) (id : ObjectId) : ObjectId :=
  let next? := g.events.reverse.findSome? (fun e =>
    match e.change with
    | .rules (.zone (.moved before after _ _ _ _ _ _)) =>
      if before.id == some id then
        match after.id with
        | some next => if next != id then some next else none
        | none => none
      else none
    | _ => none)
  match next? with
  | some next => g.followMoved next
  | none => id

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
    let faceDownCard : CardDef :=
      { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }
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
    let baseStatus : Status := { faceDown := isFaceDown }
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
          adventurerCard := if isFaceDown then none else orig.adventurerCard
          abilityEffect := orig.abilityEffect
          triggeredAbility := orig.triggeredAbility
          isReflexive := orig.isReflexive
          sourceId := orig.sourceId
          triggerCauseId := orig.triggerCauseId
          triggerCauseIds := orig.triggerCauseIds
          triggerCauseController := orig.triggerCauseController
          triggerCausePower := orig.triggerCausePower
          triggerCauseStatus := orig.triggerCauseStatus }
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
      match g.stack.findIdx? (·.objectId == newId) with
      | some i => g.stack.set! i entry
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
      match attacker.id.bind acc.findObjectIdx? with
      | some i =>
        let o := acc.objects[i]!
        acc.setObjectAt i { o with status :=
          { o.status with attackingTarget := some target } }
      | none => acc) g
  | .becameAttacking creature target =>
    match creature.id.bind g.findObjectIdx? with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with status :=
        { o.status with attackingTarget := some target } }
    | none => g
  | .blockersDeclared _ decls =>
    decls.foldl (fun acc (blocker, attackerId) =>
      match blocker.id.bind acc.findObjectIdx? with
      | some i =>
        let o := acc.objects[i]!
        let st :=
          { o.status with
            blocking :=
              if o.status.blocking.contains attackerId then o.status.blocking
              else o.status.blocking.push attackerId }
        acc.setObjectAt i { o with status := st }
      | none => acc) g
  | .becameBlocked attacker _ =>
    match attacker.id.bind g.findObjectIdx? with
    | some i =>
      let o := g.objects[i]!
      g.setObjectAt i { o with status :=
        { o.status with blocked := true } }
    | none => g
  | .remainedUnblocked _ => g
  | .damageAssigned _ forAttackers batch =>
    if forAttackers then
      { g with assignedCombatDamage := batch }
    else
      { g with assignedCombatDamage := g.assignedCombatDamage ++ batch }
  | .removedFromCombat object =>
    match object.id.bind g.findObjectIdx? with
    | some i =>
      let o := g.objects[i]!
      let st0 :=
        { o.status with
          attackingTarget := none
          blocking := #[]
          blocked := false }
      g.setObjectAt i { o with status := st0 }
    | none => g

end Game
end Mtg.Engine
