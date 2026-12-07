import Mtg.Engine.Game.State
import Mtg.Engine.Game.Layers.ProposalCheckpoint
import Mtg.Engine.Game.Layers.PlayPermissions

/-!
# Event Application (`applyTurnEvent`, `applyCastEvent`, `applyRulesEvent`, `applyChange`)

Deterministic reducers for `TurnEvent`, `CastEvent`, `RulesEvent`, and
`GameChange` (including CR 613.7 timestamp indexing, phased-out controller
tracking, and incremental CR 302.6 `summoningSick`/`controlChanged` updates),
re-exporting `Layers.ProposalCheckpoint` and `Layers.PlayPermissions`.
-/

namespace Mtg.Engine
namespace Game

/-- Clear `summoningSick` on every battlefield permanent controlled by `ap` or
any teammate on `ap`'s team as their shared turn or first-seat untap step begins
(CR 302.6 / 805.4a / 810.2). Includes phased-out permanents (CR 702.26d) and
permanents controlled via Layer 2 effects. -/
def clearSummoningSickFor (g : Game) (ap : PlayerId) : Game :=
  let team := g.teamMembers ap
  { g with
    objects := g.objects.map fun o =>
      if o.zone == .battlefield && o.status.summoningSick &&
          team.any (fun tm => g.controlledBy o tm) then
        { o with status := { o.status with summoningSick := false } }
      else o }

@[noinline] def applyTurnBeganEvent (g : Game) (priorLimit : Nat)
    (player : PlayerId) (extra : Bool) : Game :=
  let (seats, seatsExtra) := g.currentSharedTurnState (some priorLimit)
  let sameShared :=
    if hseats : 0 < seats.size then
      extra == seatsExtra && g.areTeammates seats[0] player && !seats.contains player
    else false
  let dropLost (xs : Array QueuedExtraTurn) : Array QueuedExtraTurn :=
    (xs.toList.dropWhile (fun q =>
      if q.player.idx < g.players.size then !g.stillInGame q.player else true)).toArray
  let restExtra :=
    if extra then
      let trimmed := dropLost g.extraTurns
      if trimmed[0]?.map (·.player) == some player then trimmed.extract 1 trimmed.size
      else trimmed
    else if sameShared then
      g.extraTurns
    else
      dropLost g.extraTurns
  let g :=
    { g with
      turnNumber := if sameShared then g.turnNumber else g.turnNumber + 1
      activePlayer := player
      isFirstTurn := g.isFirstTurn && sameShared
      extraTurns := restExtra
      additionalCombatPhases := if sameShared then g.additionalCombatPhases else 0
      scheduledPostMainCombats := if sameShared then g.scheduledPostMainCombats else #[]
      pendingAfterCurrentMainCombats := if sameShared then g.pendingAfterCurrentMainCombats else #[]
      pendingExtraMainAfterCombat := if sameShared then g.pendingExtraMainAfterCombat else 0
      firstPostcombatMainEnded := if sameShared then g.firstPostcombatMainEnded else false
      regularCombatPending := if sameShared then g.regularCombatPending else true
      extraCombatUntapAttacked := if sameShared then g.extraCombatUntapAttacked else false
      pendingExtraSteps := if sameShared then g.pendingExtraSteps else #[] }
  if sameShared then g else g.clearSummoningSickFor player

@[noinline] def applyPhaseBeganEvent (g : Game) (phase : Phase) : Game :=
  if phase == .combat then
    if g.step.phase == .combat && g.additionalCombatPhases > 0 then
      { g with additionalCombatPhases := g.additionalCombatPhases - 1, extraCombatUntapAttacked := false }
    else if hp : (g.step == .precombatMain || g.step == .postcombatMain) && 0 < g.pendingAfterCurrentMainCombats.size then
      let u := g.pendingAfterCurrentMainCombats[0]'(by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.2)
      { g with
        pendingAfterCurrentMainCombats := g.pendingAfterCurrentMainCombats.extract 1 g.pendingAfterCurrentMainCombats.size
        pendingExtraMainAfterCombat := g.pendingExtraMainAfterCombat + 1
        extraCombatUntapAttacked := u }
    else if hs : g.step == .postcombatMain && !g.regularCombatPending && 0 < g.scheduledPostMainCombats.size then
      let u := g.scheduledPostMainCombats[0]'(by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.2)
      { g with
        scheduledPostMainCombats := g.scheduledPostMainCombats.extract 1 g.scheduledPostMainCombats.size
        pendingExtraMainAfterCombat := g.pendingExtraMainAfterCombat + 1
        extraCombatUntapAttacked := u }
    else
      { g with regularCombatPending := false, extraCombatUntapAttacked := false }
  else if phase == .postcombatMain && g.pendingExtraMainAfterCombat > 0 then
    { g with pendingExtraMainAfterCombat := g.pendingExtraMainAfterCombat - 1 }
  else g

@[noinline] def applyExtraTurnAddedEvent (g : Game) (priorLimit : Nat)
    (player : PlayerId) (rule? : Option RuleModification) : Game :=
  let cause := (g.events.back?.bind GameEvent.cause?).getD (.gameRule .continuousEffect)
  let (seats, seatsExtra) := g.currentSharedTurnState (some priorLimit)
  let team := (g.teamMembers player).map fun seat => ({ player := seat, cause, rule? } : QueuedExtraTurn)
  let inProgress :=
    if hseats : seatsExtra && 0 < seats.size then Id.run do
      have hpos : 0 < seats.size := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hseats; exact hseats.2
      let curTeam := g.teamMembers (seats[0]'hpos)
      let lastSeat := seats[seats.size - 1]'(by omega)
      let mut remIdx : Nat :=
        match curTeam.findIdx? (· == lastSeat) with
        | some k => k + 1
        | none => curTeam.size
      let mut cnt : Nat := 0
      for entry in g.extraTurns do
        let q := entry.player
        match (curTeam.extract remIdx curTeam.size).findIdx? (· == q) with
        | some rel =>
          remIdx := remIdx + rel + 1
          cnt := cnt + 1
        | none =>
          return cnt
      return cnt
    else 0
  { g with
    extraTurns :=
      g.extraTurns.extract 0 inProgress ++ team ++
        g.extraTurns.extract inProgress g.extraTurns.size }

@[noinline] def applyTurnStepPhaseMiscEvent (g : Game) (e : TurnEvent) : Game :=
  match e with
  | .stepBegan st _ =>
    let extraSteps :=
      if g.pendingExtraSteps.back? == some st then g.pendingExtraSteps.pop
      else g.pendingExtraSteps
    { g with step := st, assignedCombatDamage := #[], pendingExtraSteps := extraSteps }
  | .stepEnded st =>
    if st == .combatDamage then { g with assignedCombatDamage := #[] } else g
  | .phaseEnded phase =>
    if phase == .combat then
      { g with assignedCombatDamage := #[], extraCombatUntapAttacked := false }
    else if phase == .postcombatMain && !g.regularCombatPending then
      { g with firstPostcombatMainEnded := true }
    else g
  | .extraStepAdded step where_ =>
    if step == .combatDamage && where_ == .afterCurrent then
      { g with assignedCombatDamage := #[] }
    else if where_ == .afterCurrent then
      { g with pendingExtraSteps := g.pendingExtraSteps.push step }
    else g
  | .dayNightChanged night =>
    { g with isNight := night }
  | .extraPhaseAdded phase afterPhase followedByMain untapAttackedAtStart =>
    if phase == .combat then
      match afterPhase with
      | .after .postcombatMain =>
        if !g.firstPostcombatMainEnded then
          { g with scheduledPostMainCombats := g.scheduledPostMainCombats.push untapAttackedAtStart }
        else g
      | .current =>
        if followedByMain then
          { g with pendingAfterCurrentMainCombats := g.pendingAfterCurrentMainCombats.push untapAttackedAtStart }
        else
          { g with additionalCombatPhases := g.additionalCombatPhases + 1 }
      | _ =>
        { g with additionalCombatPhases := g.additionalCombatPhases + 1 }
    else g
  | _ => g

/-- Apply a `TurnEvent` to `g` (CR 500 / 302.6 / 805.4 / 805.8 / 810.2). -/
def applyTurnEvent (g : Game) (e : TurnEvent) : Game :=
  let priorLimit : Nat :=
    match g.events.back? with
    | some last =>
      if last.change == .rules (.turn e) then g.events.size - 1 else g.events.size
    | none => 0
  match e with
  | .turnBegan player extra =>
    applyTurnBeganEvent g priorLimit player extra
  | .phaseBegan phase =>
    applyPhaseBeganEvent g phase
  | .extraTurnAdded player _ rule? =>
    applyExtraTurnAddedEvent g priorLimit player rule?
  | .turnEnded _ | .departedTurnSkipped _ => g
  | _ =>
    applyTurnStepPhaseMiscEvent g e


/-- Apply a `CastEvent` to `g` (CR 601.2 / 602.2 / 605.3b). -/
def applyCastEvent (g : Game) (e : CastEvent) (evIdx? : Option Nat := none) : Game :=
  match e with
  | .proposed .. => g
  | .announced obj modes x costs =>
    let g :=
      match h : g.findObjectIdx? obj with
      | some i =>
        have hi : i < g.objects.size := g.findObjectIdx?_lt obj i h
        let o := g.objects[i]
        let chosenX := x.orElse (fun _ => o.chosenX)
        let status :=
          match costs.findSome? (fun | .impending n => some n | _ => none) with
          | some n => { o.status with counters := o.status.counters.set .time n }
          | none => o.status
        let status :=
          if costs.contains .morph then { status with faceDown := true }
          else status
        g.setObjectAt i { o with status := status, chosenX := chosenX } hi rfl rfl
      | none => g
    if hmodes : 0 < modes.size then
      match h : g.stack.findIdx? (·.objectId == obj) with
      | some i =>
        have hi : i < g.stack.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
        let se := g.stack[i]
        { g with stack := g.stack.set i { se with
            chosenMode := some (modes[0]'hmodes)
            extraModes := modes.extract 1 modes.size } hi }
      | none => g
    else g
  | .targeted obj targets division skipped =>
    match h : g.stack.findIdx? (·.objectId == obj) with
    | some i =>
      have hi : i < g.stack.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
      let se := g.stack[i]
      { g with stack := g.stack.set i { se with
          targets := targets
          dividedDamage := division
          skippedOptionalSlots :=
            if skipped.isEmpty then se.skippedOptionalSlots else skipped
          targetsAnnounced := true } hi }
    | none => g
  | .spellCast .. => g
  | .abilityActivated ability source player kind =>
    match kind with
    | .nonMana _ _ _ _ abilityIdx _ _ =>
      if (g.findObject? ability).isSome then g
      else
        let ts : Nat := g.timestamp + 1
        let ab? : Option ActivatedAbility :=
          match abilityIdx with
          | some idx =>
            match source.id.bind g.findObject? with
            | some liveSrc => (g.activatedAbilitiesOf liveSrc)[idx]?
            | none =>
              (source.copiable.orElse (fun _ => source.printed)).bind (fun c => c.allActivatedAbilities[idx]?)
          | none => none
        let abilityEffect : Option Effect :=
          match ab? with
          | some ab => if ab.isModal then none else some ab.effect
          | none => none
        let fresh : GameObject :=
          { id := ability
            printed := { name := s!"{source.name}'s ability", types := #[] }
            owner := source.owner
            controller := some player
            zone := .stack
            timestamp := ts
            abilityEffect := abilityEffect
            sourceId := source.id
            entryEventIdx := if source.id != some ability then evIdx? else none }
        let se : StackEntry :=
          { objectId := ability
            controller := player
            targets := #[] }
        let g := g.putObject fresh
        { g with
          stack := g.stack.push se
          nextObjectId := max g.nextObjectId (ability.raw + 1)
          timestamp := max g.timestamp ts
          consecutivePasses := 0 }
    | .mana .. => g


/-- Process one `RulesEvent` in isolation, optionally stamping CR 613.7 event-index
timestamps from `evIdx?`. -/
def applyRulesEvent (g : Game) (r : RulesEvent) (evIdx? : Option Nat := none) : Game :=
  match r with
  | .zone e => g.applyZoneEvent e evIdx?
  | .permanent e => g.applyPermanentEvent e evIdx?
  | .damage e => g.applyDamageEvent e
  | .life e => g.applyLifeEvent e
  | .player e => g.applyPlayerEvent e
  | .turn e => g.applyTurnEvent e
  | .cast e => g.applyCastEvent e evIdx?
  | .triggerQueue e => g.applyTriggerQueueEvent e evIdx?
  | .stackObject e => g.applyStackObjectEvent e evIdx?
  | .combat e => g.applyCombatEvent e
  | .continuousEffect e => g.applyContinuousEffectEvent e
  | .delayedTrigger e => g.applyDelayedTriggerEvent e

@[noinline] private def captureExilePermsOnMove (g : Game) (c : GameChange) :
    Option (ObjectId × Array PlayPermission) :=
  match c with
  | .rules (.zone (.moved before after .exile _ ..)) =>
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    match before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == .exile)) with
    | some oldEx =>
      if g.activeEffects.any (fun (_, s) =>
          match s with
          | .permission _ (.playFromExile oid _) _ => oid == oldEx.id
          | _ => false) then
        some (newId, g.activePlayPermissions oldEx)
      else none
    | none => none
  | _ => none

@[noinline] private def changeMayAffectLayer2 (g : Game) (c : GameChange) : Bool :=
  let hasLayer2Ctrl : Bool :=
    g.activeEffects.any fun (_, s) =>
      match s with
      | .layered _ (.control _) _ => true
      | _ => false
  match c with
  | .rules (.continuousEffect (.created _ sp)) =>
    match sp with
    | .layered _ (.control _) _ | .layered _ (.copy _) _ => true
    | _ => false
  | .rules (.continuousEffect (.expired _ _)) =>
    g.activeEffects.any fun (_, s) =>
      match s with
      | .layered _ (.control _) _ | .layered _ (.copy _) _ => true
      | _ => false
  | .rules (.player (.leftGame _)) | .rules (.player (.lost _ _)) => true
  | .engine (.materializeObject obj _ _) =>
    obj.zone == .battlefield ||
      (g.findObject? obj.id).any (·.zone == .battlefield) ||
      hasLayer2Ctrl
  | .rules (.zone _) => hasLayer2Ctrl
  | .rules (.permanent (.tapped _ _))
  | .rules (.permanent (.untapped _))
  | .rules (.permanent (.phasedOut _ _))
  | .rules (.permanent (.phasedIn _ _))
  | .rules (.permanent (.transformed _ _))
  | .rules (.permanent (.turnedFaceUp _))
  | .rules (.permanent (.turnedFaceDown _))
  | .rules (.permanent (.attached ..))
  | .rules (.permanent (.unattached ..))
  | .rules (.permanent (.counters (.object _) _ _ _)) =>
    hasLayer2Ctrl
  | _ => false

def setPhasedFields (st : Game) (oid : ObjectId) (pIdx? : Option Nat)
    (pCtrl? : Option PlayerId) : Game :=
  match h : st.findObjectIdx? oid with
  | some i =>
    have hi : i < st.objects.size := st.findObjectIdx?_lt oid i h
    let o := st.objects[i]
    st.setObjectAt i
      { o with status := { o.status with phasedOutEventIdx := pIdx?, phasedOutController := pCtrl? } }
      hi rfl rfl
  | none => st

@[noinline] def updatePhasedOutTracking (g g1 : Game) (c : GameChange)
    (evIdx? : Option Nat) : Game :=
  match c with
  | .rules (.permanent (.phasedOut object _)) =>
    match object.id with
    | some oid =>
      let preObj? := g.findObject? oid
      let postObj? := g1.findObject? oid
      let pCtrl? :=
        object.controller
          |>.orElse (fun _ => preObj?.bind g.controllerOf)
          |>.orElse (fun _ => postObj?.bind (·.defaultController))
          |>.orElse (fun _ => postObj?.bind (·.controller))
          |>.orElse (fun _ => postObj?.map (·.owner))
      setPhasedFields g1 oid evIdx? pCtrl?
    | none => g1
  | .rules (.zone (.moved before after _ .battlefield ..)) =>
    if !after.phasedOut then g1
    else
      let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
      let prevSame? :=
        before.id.bind fun bid =>
          if after.id == some bid then g.findObject? bid else none
      match prevSame? with
      | some prev =>
        if prev.zone == .battlefield && prev.status.phasedOut then
          setPhasedFields g1 newId prev.status.phasedOutEventIdx prev.status.phasedOutController
        else
          let gIdx := setPhasedFields g1 newId evIdx? none
          let pCtrl? :=
            match gIdx.findObject? newId with
            | some fresh =>
              (gIdx.controllerOf fresh)
                |>.orElse (fun _ => after.controller)
                |>.orElse (fun _ => fresh.defaultController)
                |>.orElse (fun _ => fresh.controller)
                |>.orElse (fun _ => some fresh.owner)
            | none => after.controller
          setPhasedFields gIdx newId evIdx? pCtrl?
      | none =>
        let gIdx := setPhasedFields g1 newId evIdx? none
        let pCtrl? :=
          match gIdx.findObject? newId with
          | some fresh =>
            (gIdx.controllerOf fresh)
              |>.orElse (fun _ => after.controller)
              |>.orElse (fun _ => fresh.defaultController)
              |>.orElse (fun _ => fresh.controller)
              |>.orElse (fun _ => some fresh.owner)
          | none => after.controller
        setPhasedFields gIdx newId evIdx? pCtrl?
  | .rules (.zone (.created object controller)) =>
    if object.zone != .battlefield || !object.phasedOut then g1
    else
      let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
      let gIdx := setPhasedFields g1 newId evIdx? none
      let pCtrl? :=
        match gIdx.findObject? newId with
        | some fresh =>
          (gIdx.controllerOf fresh)
            |>.orElse (fun _ => object.controller)
            |>.orElse (fun _ => some controller)
        | none => object.controller.orElse (fun _ => some controller)
      setPhasedFields gIdx newId evIdx? pCtrl?
  | .engine (.materializeObject obj _ isInitial) =>
    if obj.zone == .battlefield && obj.status.phasedOut then
      let prev? := g.findObject? obj.id
      if !isInitial && prev?.any (fun p => p.zone == .battlefield && p.status.phasedOut) then
        let pIdx? := obj.status.phasedOutEventIdx.orElse (fun _ => prev?.bind (·.status.phasedOutEventIdx))
        let pCtrl? := obj.status.phasedOutController.orElse (fun _ => prev?.bind (·.status.phasedOutController))
        setPhasedFields g1 obj.id pIdx? pCtrl?
      else
        let pIdx? := obj.status.phasedOutEventIdx.orElse (fun _ => evIdx?)
        let gIdx := setPhasedFields g1 obj.id pIdx? obj.status.phasedOutController
        let pCtrl? :=
          obj.status.phasedOutController.orElse fun _ =>
            match gIdx.findObject? obj.id with
            | some fresh =>
              (gIdx.controllerOf fresh)
                |>.orElse (fun _ => fresh.defaultController)
                |>.orElse (fun _ => fresh.controller)
                |>.orElse (fun _ => some fresh.owner)
            | none => obj.controller.orElse (fun _ => some obj.owner)
        setPhasedFields gIdx obj.id pIdx? pCtrl?
    else if obj.status.phasedOutController.isSome || obj.status.phasedOutEventIdx.isSome then
      setPhasedFields g1 obj.id none none
    else g1
  | _ => g1

@[noinline] def syncBattlefieldControlChanges (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) : Game :=
  let nonInitMatId? : Option ObjectId :=
    match c with
    | .engine (.materializeObject obj _ false) => some obj.id
    | _ => none
  (g2.zoneObjects .battlefield).foldl (fun gOut o' =>
    let (postCtrl, applied) := g2.effectiveControllerWithApplied o'
    let (sick', cc') :=
      match preBf.find? (·.1 == o'.id) with
      | some (_, preCtrl) =>
        let ctrlChangedNow := preCtrl != postCtrl
        (o'.status.summoningSick || ctrlChangedNow,
         o'.status.controlChanged || ctrlChangedNow || !applied.isEmpty)
      | none =>
        let matArrival := nonInitMatId? == some o'.id
        (o'.status.summoningSick || matArrival,
         o'.status.controlChanged || !applied.isEmpty)
    if sick' != o'.status.summoningSick || cc' != o'.status.controlChanged then
      match hidx : gOut.findObjectIdx? o'.id with
      | some idx =>
        have hi : idx < gOut.objects.size := gOut.findObjectIdx?_lt o'.id idx hidx
        let cur := gOut.objects[idx]
        gOut.setObjectAt idx
          { cur with status := { cur.status with summoningSick := sick', controlChanged := cc' } }
          hi rfl rfl
      | none => gOut
    else gOut) g2

/-- Process one `GameChange` in isolation, maintaining authoritative
`exilePlayPermissions`, `phasedOutController`/`phasedOutEventIdx`, $O(1)$
CR 613.7 timestamp indices, and incremental CR 302.6 `summoningSick`/`controlChanged`
status deterministically across live execution and `replayEvent`. -/
def applyChange (g : Game) (c : GameChange) (evIdx? : Option Nat := none) : Game :=
  let capturedExilePerms? := captureExilePermsOnMove g c
  let mayAffectLayer2 := changeMayAffectLayer2 g c
  let preBf : Array (ObjectId × Option PlayerId) :=
    if !mayAffectLayer2 then #[]
    else
      (g.zoneObjects .battlefield).map fun o => (o.id, g.controllerOf o)
  let g1 :=
    match c with
    | .rules r => g.applyRulesEvent r evIdx?
    | .engine e => g.applyEngineChange e evIdx?
  let g1 :=
    match capturedExilePerms? with
    | some (newId, perms) =>
      match h : g1.findObjectIdx? newId with
      | some i =>
        have hi : i < g1.objects.size := g1.findObjectIdx?_lt newId i h
        let o := g1.objects[i]
        g1.setObjectAt i { o with exilePlayPermissions := some perms } hi rfl rfl
      | none => g1
    | none => g1
  let g2 := updatePhasedOutTracking g g1 c evIdx?
  if !mayAffectLayer2 then g2
  else syncBattlefieldControlChanges g2 c preBf

end Game
end Mtg.Engine
