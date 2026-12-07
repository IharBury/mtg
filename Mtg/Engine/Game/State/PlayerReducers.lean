import Mtg.Engine.Game.State.Core

/-!
# Damage, Life, Player & Trigger-Queue Reducers (`Game.State.PlayerReducers`)

Pure state-transition appliers for `DamageEvent`, `LifeEvent`, `PlayerEvent`,
and `TriggerQueueEvent`, compiling in parallel with `State.PermanentReducers`,
`State.ZoneReducers`, and `State.Queries`.
-/

namespace Mtg.Engine
namespace Game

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

@[noinline] private def applyPlayerManaEvent (g : Game) (e : PlayerEvent) : Game :=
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
  | _ => g

@[noinline] private def applyPlayerLibraryEvent (g : Game) (e : PlayerEvent) : Game :=
  match e with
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
  | _ => g

@[noinline] private def applyPlayerStatusEvent (g : Game) (e : PlayerEvent) : Game :=
  match e with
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
  | .speedSet p spd =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set! p.idx { pl with speed := some spd } }
    else g
  | .gameEnded res =>
    { g with result := some res }
  | _ => g

/-- Apply a `PlayerEvent` to `g` (CR 104, 106.4, 500.5, 701.4, 701.20–25, 701.34, 701.54, 702.131, 726, 800.4a). -/
def applyPlayerEvent (g : Game) (e : PlayerEvent) : Game :=
  match e with
  | .manaAdded .. | .manaSpent .. | .manaEmptied .. =>
    applyPlayerManaEvent g e
  | .scried .. | .surveilled .. | .shuffled .. =>
    applyPlayerLibraryEvent g e
  | .ringTempted .. | .becameMonarch .. | .gainedDesignation ..
  | .lost .. | .leftGame .. | .speedSet .. | .gameEnded .. =>
    applyPlayerStatusEvent g e
  | .proliferated .. | .sheHulkDealtDamage .. | .beheld ..
  | .optionalOnceActed .. | .drawFromEmptyAttempted .. | .facedDilemma ..
  | .randomAction ..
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
          triggerCausePlayers := spec.triggerCausePlayers
          triggerCausePower := spec.triggerCausePower
          triggerCauseStatus := spec.triggerCauseStatus }
      let se : StackEntry :=
        { objectId := stackObj
          controller := controller
          targets := #[]
          delayedTrigger := spec.delayedTrigger
          delayedStepEnv := spec.delayedStepEnv
          triggerLkiObjects := spec.triggerLkiObjects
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
