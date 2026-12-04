import Mtg.Engine.Game.State.Core

/-!
# Permanent, Damage, Life, Player & Trigger-Queue Reducers (`Game.State.PermanentReducers`)

Pure state-transition appliers for `ContinuousEffectEvent`, `PermanentEvent`,
`DamageEvent`, `LifeEvent`, `PlayerEvent`, and `TriggerQueueEvent`, compiling
in parallel with `State.ZoneReducers` and `State.Queries`.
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

end Game
end Mtg.Engine
