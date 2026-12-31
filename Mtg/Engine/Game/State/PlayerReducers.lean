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
    match h : g.findObjectIdx? objectId with
    | some i =>
      have hi : i < g.objects.size := g.findObjectIdx?_lt objectId i h
      let o := g.objects[i]
      let s := { o.status with damage := o.status.damage + (amount : Int) }
      g.setObjectAt i { o with status := s } hi rfl rfl
    | none => g
  | .markedCleared objectIds =>
    objectIds.foldl (fun acc id =>
      match h : acc.findObjectIdx? id with
      | some i =>
        have hi : i < acc.objects.size := acc.findObjectIdx?_lt id i h
        let o := acc.objects[i]
        acc.setObjectAt i { o with status := { o.status with damage := 0 } } hi rfl rfl
      | none => acc) g
  | .markedRemoved objectId amount =>
    match h : g.findObjectIdx? objectId with
    | some i =>
      have hi : i < g.objects.size := g.findObjectIdx?_lt objectId i h
      let o := g.objects[i]
      let rem : Int := o.status.damage - (amount : Int)
      let dmg' : Int := if rem < 0 then 0 else rem
      g.setObjectAt i { o with status := { o.status with damage := dmg' } } hi rfl rfl
    | none => g

/-- Apply one `LifeEvent` in isolation (CR 119.2 / 119.3 / 119.7–119.8 / 810.9). -/
def applyLifeEvent (g : Game) (e : LifeEvent) : Game :=
  let blocked (p : PlayerId) (gained : Bool) : Bool :=
    g.activeEffects.any fun (_, s) =>
      match s with
      | .playerRule q .lifeLocked d | .playerRule q .lifeCantChange d =>
        (q == p || g.areTeammates q p) && g.durationActive d
      | .playerRule q .cantGainLife d =>
        gained && (q == p || g.areTeammates q p) && g.durationActive d
      | .playerRule q .cantLoseLife d =>
        !gained && (q == p || g.areTeammates q p) && g.durationActive d
      | _ => false
  let setTeamLife (p : PlayerId) (newLife : Int) : Game :=
    let team := g.teamMembers p
    { g with
      players :=
        team.foldl (fun pls q =>
          if hq : q.idx < pls.size then
            pls.set q.idx { pls[q.idx] with life := newLife } hq
          else pls) g.players }
  match e with
  | .gained p amount =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      if blocked p true then g
      else setTeamLife p (pl.life + (amount : Int))
    else g
  | .lost p amount _ _ =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      if blocked p false then g
      else setTeamLife p (pl.life - (amount : Int))
    else g

@[noinline] def applyPlayerManaEvent (g : Game) (e : PlayerEvent) : Game :=
  match e with
  | .manaAdded p units =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set p.idx { pl with manaPool := pl.manaPool.addUnits units } h }
    else g
  | .manaSpent p units _ =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set p.idx { pl with manaPool := pl.manaPool.removeUnits units } h }
    else g
  | .manaEmptied p units keptColorless keptColor? =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      let inCombatBeforeEnd : Bool :=
        g.step == .beginningOfCombat || g.step == .declareAttackers ||
        g.step == .declareBlockers || g.step == .combatDamage
      let keptByRule (m : ManaType) : Bool :=
        g.activeEffects.any fun (_, s) =>
          match s with
          | .playerRule q (.dontLoseUnspentMana col?) d =>
            q == p && g.durationActive d &&
              match col? with
              | none => true
              | some c => m == .colored c
          | _ => false
      let retained (u : ManaUnit) : Bool :=
        (u.keepUntilEndOfTurn && g.step != .cleanup) ||
        (u.keepUntilEndOfCombat && inCombatBeforeEnd) ||
        keptByRule u.mana
      let targetMana? : Option ManaType :=
        match keptColor? with
        | some c => some (.colored c)
        | none => if keptColorless then some .colorless else none
      let pool' : ManaPool :=
        match targetMana? with
        | some dstMana =>
          if units.isEmpty then
            { units := pl.manaPool.units.map (fun u =>
                if retained u then u else { u with mana := dstMana }) }
          else
            let conv := units.foldl (fun (acc : Array ManaUnit) target =>
              match hIdx : acc.findIdx? (· == target) with
              | some i => acc.set i { target with mana := dstMana }
                  (Array.findIdx?_eq_some_iff_getElem.mp hIdx).1
              | none => acc) pl.manaPool.units
            { units := conv }
        | none =>
          if !units.isEmpty then
            pl.manaPool.removeUnits units
          else if pl.manaPool.units.any retained then
            { units := pl.manaPool.units.filter retained }
          else
            {}
      { g with players := g.players.set p.idx { pl with manaPool := pool' } h }
    else g
  | _ => g

@[noinline] def applyPlayerLibraryEvent (g : Game) (e : PlayerEvent) : Game :=
  match e with
  | .scried p top bottom _ _ =>
    if h : p.idx < g.players.size then
      if top.isEmpty && bottom.isEmpty then g
      else
        let pl := g.players[p.idx]
        let lower := pl.library.filter (fun id => !top.contains id && !bottom.contains id)
        { g with players := g.players.set p.idx { pl with library := bottom ++ lower ++ top } h }
    else g
  | .surveilled p top graveyard _ _ =>
    if h : p.idx < g.players.size then
      if top.isEmpty && graveyard.isEmpty then g
      else
        let pl := g.players[p.idx]
        let lower := pl.library.filter (fun id => !top.contains id && !graveyard.contains id)
        let keptGy := graveyard.filter (fun id => pl.library.contains id)
        { g with players := g.players.set p.idx { pl with library := keptGy ++ lower ++ top } h }
    else g
  | .fatesealed _ opp top bottom _ _ =>
    if h : opp.idx < g.players.size then
      if top.isEmpty && bottom.isEmpty then g
      else
        let pl := g.players[opp.idx]
        let lower := pl.library.filter (fun id => !top.contains id && !bottom.contains id)
        { g with players := g.players.set opp.idx { pl with library := bottom ++ lower ++ top } h }
    else g
  | .shuffled p newOrder =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set p.idx { pl with library := newOrder } h }
    else g
  | _ => g

@[noinline] def applyPlayerRingMonarchDesignationEvent (g : Game) (e : PlayerEvent) : Game :=
  match e with
  | .ringTempted p bearer stage =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      let ringBearerId := bearer.orElse (fun _ => pl.ringBearerId)
      { g with players := g.players.set p.idx { pl with theRingAbilities := stage, ringBearerId } h }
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
        | .initiative => { pl with hasInitiative := true }
      { g with players := g.players.set p.idx pl' h }
    else g
  | _ => g

@[noinline] def applyPlayerLifecycleEvent (g : Game) (e : PlayerEvent) : Game :=
  match e with
  | .lost p _ =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set p.idx { pl with lost := true } h }
    else g
  | .leftGame p =>
    let g :=
      if h : p.idx < g.players.size then
        let pl := g.players[p.idx]
        { g with players := g.players.set p.idx { pl with lost := true, leftTheGame := true, isMonarch := false } h }
      else g
    { g with
      waitingTriggers := g.waitingTriggers.filter (·.controller != p)
      delayedTriggers := g.delayedTriggers.filter (·.controller != p) }
  | .speedSet p spd =>
    if h : p.idx < g.players.size then
      let pl := g.players[p.idx]
      { g with players := g.players.set p.idx { pl with speed := some spd } h }
    else g
  | .gameEnded res =>
    { g with result := some res }
  | _ => g

@[noinline] def applyPlayerStatusEvent (g : Game) (e : PlayerEvent) : Game :=
  match e with
  | .ringTempted .. | .becameMonarch .. | .gainedDesignation .. =>
    applyPlayerRingMonarchDesignationEvent g e
  | _ => applyPlayerLifecycleEvent g e

/-- Apply a `PlayerEvent` to `g` (CR 104, 106.4, 500.5, 701.4, 701.20–25, 701.32–34, 701.54, 702.131, 726, 800.4a). -/
def applyPlayerEvent (g : Game) (e : PlayerEvent) : Game :=
  match e with
  | .manaAdded .. | .manaSpent .. | .manaEmptied .. =>
    applyPlayerManaEvent g e
  | .scried .. | .surveilled .. | .fatesealed .. | .shuffled .. =>
    applyPlayerLibraryEvent g e
  | .ringTempted .. | .becameMonarch .. | .gainedDesignation ..
  | .lost .. | .leftGame .. | .speedSet .. | .gameEnded .. =>
    applyPlayerStatusEvent g e
  | .proliferated .. | .timeTraveled .. | .sheHulkDealtDamage .. | .beheld ..
  | .optionalOnceActed .. | .muldrothaTypeUsed .. | .drawFromEmptyAttempted .. | .facedDilemma ..
  | .randomAction .. | .coinFlipped .. | .bent .. | .committedCrime ..
  | .manifestedDread .. | .schemeSetInMotion .. | .schemeAbandoned ..
  | .expended .. | .foraged .. | .gaveGift .. | .dieRolled .. | .collectedEvidence ..
  | .investigated .. | .wonClash .. | .discovered .. | .tokenReplacementUsed ..
  | .lookedAt .. | .revealed .. | .searched .. | .finishedVoting ..
  | .planeswalked .. | .chaosEnsued .. | .rolledPlanarDie .. | .encounteredPhenomenon .. => g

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
          chosenX := spec.chosenX
          sourceId := spec.sourceId.orElse (fun _ => source.id)
          grantorId? := spec.grantorId?
          triggerCauseId := spec.triggerCauseId
          triggerCauseIds := spec.triggerCauseIds
          triggerCauseAttachmentId? := spec.triggerCauseAttachmentId?
          triggerCauseController := spec.triggerCauseController
          triggerCausePlayers := spec.triggerCausePlayers
          triggerCauseVotes := spec.triggerCauseVotes
          triggerCausePower := spec.triggerCausePower
          triggerCauseStatus := spec.triggerCauseStatus
          triggerCauseCounters := spec.triggerCauseCounters
          sourceTransformCount? := spec.sourceTransformCount? }
      let se : StackEntry :=
        { objectId := stackObj
          controller := controller
          targets := #[]
          delayedTrigger := spec.delayedTrigger
          delayedStepEnv := spec.delayedStepEnv
          triggerLkiObjects := spec.triggerLkiObjects
          triggerAttachmentId? := spec.triggerCauseAttachmentId?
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
