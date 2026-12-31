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
  let nextPlayers :=
    if sameShared then g.players
    else
      g.players.map fun pl =>
        let onNewTeam := pl.id == player || g.areTeammates player pl.id
        if onNewTeam then
          { pl with
            skipAllCombatThisTurn := pl.skipAllCombatNextTurn
            skipAllCombatNextTurn := false }
        else if pl.skipAllCombatThisTurn then
          { pl with skipAllCombatThisTurn := false }
        else pl
  let g :=
    { g with
      players := nextPlayers
      turnNumber := if sameShared then g.turnNumber else g.turnNumber + 1
      activePlayer := player
      isFirstTurn := g.isFirstTurn && sameShared
      extraTurns := restExtra
      additionalCombatPhases := if sameShared then g.additionalCombatPhases else 0
      additionalCombatAttackerPreds := if sameShared then g.additionalCombatAttackerPreds else #[]
      activeCombatAttackerPred? := if sameShared then g.activeCombatAttackerPred? else none
      scheduledPostMainCombats := if sameShared then g.scheduledPostMainCombats else #[]
      pendingAfterCurrentMainCombats := if sameShared then g.pendingAfterCurrentMainCombats else #[]
      pendingExtraMainAfterCombat := if sameShared then g.pendingExtraMainAfterCombat else 0
      firstPostcombatMainEnded := if sameShared then g.firstPostcombatMainEnded else false
      regularCombatPending := if sameShared then g.regularCombatPending else true
      extraCombatUntapAttacked := if sameShared then g.extraCombatUntapAttacked else false
      extraCombatUntapAllControlled := if sameShared then g.extraCombatUntapAllControlled else false
      pendingExtraSteps := if sameShared then g.pendingExtraSteps else #[]
      pendingExtraBeginningPhases := if sameShared then g.pendingExtraBeginningPhases else 0
      inExtraBeginningPhase := if sameShared then g.inExtraBeginningPhase else false
      pendingAfterPhaseStack := if sameShared then g.pendingAfterPhaseStack else #[]
      inUpkeepOnlyBeginningPhase := if sameShared then g.inUpkeepOnlyBeginningPhase else false
      inCombatExtraBeginningPhase := if sameShared then g.inCombatExtraBeginningPhase else false }
  if sameShared then g else g.clearSummoningSickFor player

@[noinline] def applyPhaseBeganEvent (g : Game) (phase : Phase) : Game :=
  if phase == .beginning && g.pendingAfterPhaseStack.back? == some .upkeepOnlyBeginning then
    { g with
      pendingAfterPhaseStack := g.pendingAfterPhaseStack.pop
      inUpkeepOnlyBeginningPhase := true }
  else if phase == .beginning && g.pendingAfterPhaseStack.back? == some .fullBeginning then
    { g with
      pendingAfterPhaseStack := g.pendingAfterPhaseStack.pop
      inCombatExtraBeginningPhase := true }
  else if phase == .beginning && g.pendingExtraBeginningPhases > 0 && (g.step != .untap || g.inExtraBeginningPhase) then
    { g with
      pendingExtraBeginningPhases := g.pendingExtraBeginningPhases - 1
      inExtraBeginningPhase := true }
  else if phase == .combat then
    let stackPopCombat :=
      if g.pendingAfterPhaseStack.back? == some .combat then g.pendingAfterPhaseStack.pop
      else g.pendingAfterPhaseStack
    if g.step.phase == .combat && g.additionalCombatPhases > 0 then
      let pred? := g.additionalCombatAttackerPreds.back?.join
      let remPreds :=
        if g.additionalCombatAttackerPreds.isEmpty then #[]
        else g.additionalCombatAttackerPreds.pop
      { g with
        additionalCombatPhases := g.additionalCombatPhases - 1
        additionalCombatAttackerPreds := remPreds
        activeCombatAttackerPred? := pred?
        extraCombatUntapAttacked := false
        extraCombatUntapAllControlled := false
        pendingAfterPhaseStack := stackPopCombat }
    else if hp : (g.step == .precombatMain || g.step == .postcombatMain ||
        (g.step == .endOfCombat && g.pendingExtraMainAfterCombat == 0)) &&
        0 < g.pendingAfterCurrentMainCombats.size then
      let entry := g.pendingAfterCurrentMainCombats[g.pendingAfterCurrentMainCombats.size - 1]'(by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; omega)
      { g with
        pendingAfterCurrentMainCombats := g.pendingAfterCurrentMainCombats.pop
        pendingExtraMainAfterCombat := g.pendingExtraMainAfterCombat + (if entry.followedByMain then 1 else 0)
        activeCombatAttackerPred? := none
        extraCombatUntapAttacked := entry.untapAttacked
        extraCombatUntapAllControlled := entry.untapAllControlled
        pendingAfterPhaseStack := stackPopCombat }
    else if hs : g.step == .postcombatMain && !g.regularCombatPending && 0 < g.scheduledPostMainCombats.size then
      let u := g.scheduledPostMainCombats[0]'(by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.2)
      { g with
        scheduledPostMainCombats := g.scheduledPostMainCombats.extract 1 g.scheduledPostMainCombats.size
        pendingExtraMainAfterCombat := g.pendingExtraMainAfterCombat + 1
        activeCombatAttackerPred? := none
        extraCombatUntapAttacked := u
        extraCombatUntapAllControlled := false }
    else
      { g with
        regularCombatPending := false
        activeCombatAttackerPred? := none
        extraCombatUntapAttacked := false
        extraCombatUntapAllControlled := false }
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

@[noinline] def applyTurnStepPhaseEvent (g : Game) (e : TurnEvent) : Game :=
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
      { g with
        assignedCombatDamage := #[]
        activeCombatAttackerPred? := none
        extraCombatUntapAttacked := false
        extraCombatUntapAllControlled := false }
    else if phase == .postcombatMain && !g.regularCombatPending then
      { g with firstPostcombatMainEnded := true }
    else if phase == .beginning && g.inUpkeepOnlyBeginningPhase then
      { g with inUpkeepOnlyBeginningPhase := false }
    else if phase == .beginning && g.inCombatExtraBeginningPhase then
      { g with inCombatExtraBeginningPhase := false }
    else if phase == .beginning && g.inExtraBeginningPhase && g.pendingExtraBeginningPhases == 0 then
      { g with inExtraBeginningPhase := false }
    else g
  | _ => g

@[noinline] def applyTurnExtraAndDayNightEvent (g : Game) (e : TurnEvent) : Game :=
  match e with
  | .extraStepAdded step where_ =>
    if step == .combatDamage && where_ == .afterCurrent then
      { g with assignedCombatDamage := #[] }
    else if where_ == .afterCurrent then
      { g with pendingExtraSteps := g.pendingExtraSteps.push step }
    else if where_ == .afterCurrentPhase && step == .upkeep then
      { g with pendingAfterPhaseStack := g.pendingAfterPhaseStack.push .upkeepOnlyBeginning }
    else g
  | .dayNightChanged night =>
    { g with isNight := night }
  | .extraPhaseAdded phase afterPhase followedByMain untapAttackedAtStart attackerPred? untapAllControlledAtStart mainOnly =>
    if phase == .combat then
      match afterPhase with
      | .after .postcombatMain =>
        if !g.firstPostcombatMainEnded then
          { g with scheduledPostMainCombats := g.scheduledPostMainCombats.push untapAttackedAtStart }
        else g
      | .current =>
        let pushCombat :=
          if g.step.phase == .combat then g.pendingAfterPhaseStack.push .combat
          else g.pendingAfterPhaseStack
        if followedByMain || untapAllControlledAtStart || mainOnly then
          { g with
            pendingAfterCurrentMainCombats := g.pendingAfterCurrentMainCombats.push {
              followedByMain
              untapAttacked := untapAttackedAtStart
              untapAllControlled := untapAllControlledAtStart
            }
            pendingAfterPhaseStack := pushCombat }
        else
          { g with
            additionalCombatPhases := g.additionalCombatPhases + 1
            additionalCombatAttackerPreds := g.additionalCombatAttackerPreds.push attackerPred?
            pendingAfterPhaseStack := pushCombat }
      | _ =>
        { g with
          additionalCombatPhases := g.additionalCombatPhases + 1
          additionalCombatAttackerPreds := g.additionalCombatAttackerPreds.push attackerPred? }
    else if phase == .beginning then
      if g.step.phase == .combat && afterPhase == .current then
        { g with pendingAfterPhaseStack := g.pendingAfterPhaseStack.push .fullBeginning }
      else
        { g with pendingExtraBeginningPhases := g.pendingExtraBeginningPhases + 1 }
    else g
  | _ => g

@[noinline] def applyTurnStepPhaseMiscEvent (g : Game) (e : TurnEvent) : Game :=
  match e with
  | .stepBegan .. | .stepEnded .. | .phaseEnded .. =>
    applyTurnStepPhaseEvent g e
  | .extraStepAdded .. | .dayNightChanged .. | .extraPhaseAdded .. =>
    applyTurnExtraAndDayNightEvent g e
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
  | .turnOrderReversed =>
    { g with turnOrderReversed := !g.turnOrderReversed }
  | .turnEnded _ | .departedTurnSkipped _ => g
  | _ =>
    applyTurnStepPhaseMiscEvent g e


@[noinline] def applyCastAnnouncedEvent (g : Game) (e : CastEvent) : Game :=
  match e with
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
          if costs.contains .disguise then { status with faceDown := true, faceDownWard := true }
          else if costs.contains .morph then { status with faceDown := true }
          else status
        let (printed, status) :=
          if costs.contains .moreThanMeetsTheEye && !status.transformed then
            match o.printed.otherFace with
            | some back =>
              let keepToken := o.printed.isToken
              let keepModal := o.printed.isModalDfc
              ({ back with
                  isToken := keepToken
                  isModalDfc := keepModal
                  otherFace := some { o.printed with isToken := keepToken, isModalDfc := keepModal, otherFace := none } },
               { status with transformed := true })
            | none => (o.printed, status)
          else (o.printed, status)
        g.setObjectAt i { o with printed := printed, status := status, chosenX := chosenX } hi rfl rfl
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
  | _ => g

@[noinline] def applyCastTargetedEvent (g : Game) (obj : ObjectId)
    (targets : Array Target) (division skipped : Array Nat) : Game :=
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

@[noinline] def applyCastNonManaActivatedEvent (g : Game) (ability : ObjectId)
    (source : EventObject) (player : PlayerId) (abilityIdx : Option Nat)
    (evIdx? : Option Nat) : Game :=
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
    let inheritedMonX : Option Nat :=
      match ab? with
      | some ab =>
        let hasOwnX :=
          ab.cost.mana.containsX || ab.cost.removeAnyNumberPlusOne || ab.cost.removeOneOrMorePlusOne ||
            ab.cost.removeOneOrMoreFilterPlusOne?.isSome ||
            ab.cost.loyaltySymbols.any (fun | .plusX | .minusX => true | _ => false) ||
            ab.cost.items.any (fun
              | .tapObjects (.count .chosenX) _ | .tapObjects (.countDistinctNames .chosenX) _
              | .untapObjects (.count .chosenX) _ | .untapObjects (.countDistinctNames .chosenX) _
              | .sacrifice (.count .chosenX) _ | .sacrifice (.countDistinctNames .chosenX) _
              | .exile (.count .chosenX) _ _ _ | .exile (.countDistinctNames .chosenX) _ _ _
              | .discard (.count .chosenX) _ | .discard (.countDistinctNames .chosenX) _
              | .putIntoGraveyard (.count .chosenX) _ _ | .putIntoGraveyard (.countDistinctNames .chosenX) _ _
              | .removeCounters (.count .chosenX) _ _ _ _ | .removeCounters (.countDistinctNames .chosenX) _ _ _ _ => true
              | _ => false)
        if hasOwnX then none else source.monstrosityX
      | none => none
    let fresh : GameObject :=
      { id := ability
        printed := { name := s!"{source.name}'s ability", types := #[] }
        owner := source.owner
        controller := some player
        zone := .stack
        timestamp := ts
        chosenX := inheritedMonX
        abilityEffect := abilityEffect
        sourceId := source.id
        entryEventIdx := if source.id != some ability then evIdx? else none
        sourceTransformCount? := source.id.bind g.findObject? |>.map (·.transformCount) }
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

/-- Apply a `CastEvent` to `g` (CR 601.2 / 602.2 / 605.3b). -/
def applyCastEvent (g : Game) (e : CastEvent) (evIdx? : Option Nat := none) : Game :=
  match e with
  | .proposed .. | .spellCast .. => g
  | .announced .. => applyCastAnnouncedEvent g e
  | .targeted obj targets division skipped =>
    applyCastTargetedEvent g obj targets division skipped
  | .abilityActivated ability source player kind =>
    match kind with
    | .nonMana _ _ _ _ abilityIdx _ _ =>
      applyCastNonManaActivatedEvent g ability source player abilityIdx evIdx?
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
  | .engine (.retargetEffect _ sp) =>
    match sp with
    | .layered _ (.control _) _ | .layered _ (.copy _) _ => true
    | _ => false
  | .rules (.zone _) => hasLayer2Ctrl
  | .rules (.permanent (.tapped _ _ _))
  | .rules (.permanent (.untapped _))
  | .rules (.permanent (.phasedOut _ _))
  | .rules (.permanent (.phasedIn _ _))
  | .rules (.permanent (.transformed _ _))
  | .rules (.permanent (.turnedFaceUp _ _))
  | .rules (.permanent (.turnedFaceDown _))
  | .rules (.permanent (.doorChanged ..))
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

private def computeBattlefieldControlSync (g2 : Game)
    (nonInitMatId? : Option ObjectId) (preBf : Array (ObjectId × Option PlayerId))
    (evIdx? : Option Nat) (o' : GameObject) : Bool × Bool × Bool × Option Nat :=
  let (postCtrl, applied) := g2.effectiveControllerWithApplied o'
  match preBf.find? (·.1 == o'.id) with
  | some (_, preCtrl) =>
    let ctrlChangedNow := preCtrl != postCtrl
    let gainedEcho :=
      ctrlChangedNow && (o'.printed.hasEcho || (g2.evalLayer6Fast o').kw.any (fun | .echo _ => true | _ => false))
    (o'.status.summoningSick || ctrlChangedNow,
     o'.status.controlChanged || ctrlChangedNow || !applied.isEmpty,
     o'.status.echoUnpaid || gainedEcho,
     if gainedEcho then evIdx?.orElse (fun _ => o'.status.echoControlEventIdx) else o'.status.echoControlEventIdx)
  | none =>
    let matArrival := nonInitMatId? == some o'.id
    let gainedEcho :=
      matArrival && (o'.printed.hasEcho || (g2.evalLayer6Fast o').kw.any (fun | .echo _ => true | _ => false))
    (o'.status.summoningSick || matArrival,
     o'.status.controlChanged || !applied.isEmpty,
     o'.status.echoUnpaid || gainedEcho,
     if gainedEcho then evIdx?.orElse (fun _ => o'.status.echoControlEventIdx) else o'.status.echoControlEventIdx)

@[noinline] def syncBattlefieldControlChangesStep (g2 : Game)
    (nonInitMatId? : Option ObjectId) (preBf : Array (ObjectId × Option PlayerId))
    (evIdx? : Option Nat) (gOut : Game) (o' : GameObject) : Game :=
  let res := computeBattlefieldControlSync g2 nonInitMatId? preBf evIdx? o'
  let sick' := res.1
  let cc' := res.2.1
  let echo' := res.2.2.1
  let echoIdx' := res.2.2.2
  if sick' != o'.status.summoningSick || cc' != o'.status.controlChanged ||
      echo' != o'.status.echoUnpaid || echoIdx' != o'.status.echoControlEventIdx then
    match hidx : gOut.findObjectIdx? o'.id with
    | some idx =>
      have hi : idx < gOut.objects.size := gOut.findObjectIdx?_lt o'.id idx hidx
      let cur := gOut.objects[idx]
      gOut.setObjectAt idx
        { cur with
          status := { cur.status with
            summoningSick := sick'
            controlChanged := cc'
            echoUnpaid := echo'
            echoControlEventIdx := echoIdx' } }
        hi rfl rfl
    | none => gOut
  else gOut

@[noinline] def syncBattlefieldControlChanges (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat := none) : Game :=
  let nonInitMatId? : Option ObjectId :=
    match c with
    | .engine (.materializeObject obj _ false) => some obj.id
    | _ => none
  (g2.zoneObjects .battlefield).foldl
    (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) g2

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
  else syncBattlefieldControlChanges g2 c preBf evIdx?

/-- Tier-A post-condition: when `g.activeEffects = #[]` and the created event object
is either not on the battlefield or not phased out, `Game.applyChange` on
`ZoneEvent.created` reduces directly to `Game.applyZoneCreatedEvent`. -/
theorem applyChange_zoneCreated_noEff (g : Game) (eo : EventObject) (ctrl : PlayerId)
    (evIdx? : Option Nat) (heff : g.activeEffects = #[])
    (hph : (eo.zone != .battlefield || !eo.phasedOut) = true) :
    g.applyChange (.rules (.zone (.created eo ctrl))) evIdx? =
      g.applyZoneCreatedEvent eo ctrl evIdx? := by
  unfold applyChange captureExilePermsOnMove changeMayAffectLayer2 applyRulesEvent applyZoneEvent
    updatePhasedOutTracking
  simp [heff, hph]

/-! ### Composable Tier-A `HasObject` & `HasPlayer` Preservation Lemmas -/

private theorem setPhasedFields_hasObject_iff (g : Game) (oid : ObjectId)
    (pIdx? : Option Nat) (pCtrl? : Option PlayerId) (id : ObjectId) :
    (setPhasedFields g oid pIdx? pCtrl?).HasObject id ↔ g.HasObject id := by
  unfold setPhasedFields
  split
  · exact setObjectAt_hasObject_iff ..
  · exact Iff.rfl

private theorem setPhasedFields_players_size (g : Game) (oid : ObjectId)
    (pIdx? : Option Nat) (pCtrl? : Option PlayerId) :
    (setPhasedFields g oid pIdx? pCtrl?).players.size = g.players.size := by
  unfold setPhasedFields
  split <;> rfl

private theorem updatePhasedOutTracking_hasObject_iff (g g1 : Game) (c : GameChange)
    (evIdx? : Option Nat) (id : ObjectId) :
    (updatePhasedOutTracking g g1 c evIdx?).HasObject id ↔ g1.HasObject id := by
  unfold updatePhasedOutTracking
  split
  · split
    · dsimp only; exact setPhasedFields_hasObject_iff ..
    · exact Iff.rfl
  · split
    · exact Iff.rfl
    · dsimp only; split
      · split
        · exact setPhasedFields_hasObject_iff ..
        · rw [setPhasedFields_hasObject_iff, setPhasedFields_hasObject_iff]
      · rw [setPhasedFields_hasObject_iff, setPhasedFields_hasObject_iff]
  · split
    · exact Iff.rfl
    · dsimp only; rw [setPhasedFields_hasObject_iff, setPhasedFields_hasObject_iff]
  · split
    · dsimp only; split
      · exact setPhasedFields_hasObject_iff ..
      · rw [setPhasedFields_hasObject_iff, setPhasedFields_hasObject_iff]
    · split
      · exact setPhasedFields_hasObject_iff ..
      · exact Iff.rfl
  · exact Iff.rfl

private theorem updatePhasedOutTracking_players_size (g g1 : Game) (c : GameChange)
    (evIdx? : Option Nat) :
    (updatePhasedOutTracking g g1 c evIdx?).players.size = g1.players.size := by
  unfold updatePhasedOutTracking
  split
  · split
    · dsimp only; exact setPhasedFields_players_size ..
    · rfl
  · split
    · rfl
    · dsimp only; split
      · split
        · exact setPhasedFields_players_size ..
        · rw [setPhasedFields_players_size, setPhasedFields_players_size]
      · rw [setPhasedFields_players_size, setPhasedFields_players_size]
  · split
    · rfl
    · dsimp only; rw [setPhasedFields_players_size, setPhasedFields_players_size]
  · split
    · dsimp only; split
      · exact setPhasedFields_players_size ..
      · rw [setPhasedFields_players_size, setPhasedFields_players_size]
    · split
      · exact setPhasedFields_players_size ..
      · rfl
  · rfl

private theorem syncBattlefieldControlChangesStep_hasObject_iff (g2 : Game)
    (nonInitMatId? : Option ObjectId) (preBf : Array (ObjectId × Option PlayerId))
    (evIdx? : Option Nat) (gOut : Game) (o' : GameObject) (id : ObjectId) :
    (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').HasObject id ↔
      gOut.HasObject id := by
  unfold syncBattlefieldControlChangesStep
  extract_lets res sick' cc' echo' echoIdx'
  split
  · split
    · exact setObjectAt_hasObject_iff ..
    · exact Iff.rfl
  · exact Iff.rfl

private theorem syncBattlefieldControlChangesStep_players_size (g2 : Game)
    (nonInitMatId? : Option ObjectId) (preBf : Array (ObjectId × Option PlayerId))
    (evIdx? : Option Nat) (gOut : Game) (o' : GameObject) :
    (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').players.size =
      gOut.players.size := by
  unfold syncBattlefieldControlChangesStep
  extract_lets res sick' cc' echo' echoIdx'
  split
  · split <;> rfl
  · rfl

private theorem syncBattlefieldControlChanges_hasObject_iff (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat) (id : ObjectId) :
    (syncBattlefieldControlChanges g2 c preBf evIdx?).HasObject id ↔ g2.HasObject id := by
  unfold syncBattlefieldControlChanges
  extract_lets nonInitMatId?
  rw [← Array.foldl_toList]
  generalize (g2.zoneObjects .battlefield).toList = xs
  suffices ∀ (init : Game),
      (xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).HasObject id ↔
        init.HasObject id from this g2
  induction xs with
  | nil => intro init; exact Iff.rfl
  | cons x rest ih =>
    intro init
    simp only [List.foldl_cons]
    rw [ih]
    exact syncBattlefieldControlChangesStep_hasObject_iff g2 nonInitMatId? preBf evIdx? init x id

private theorem syncBattlefieldControlChanges_players_size (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat) :
    (syncBattlefieldControlChanges g2 c preBf evIdx?).players.size = g2.players.size := by
  unfold syncBattlefieldControlChanges
  extract_lets nonInitMatId?
  rw [← Array.foldl_toList]
  generalize (g2.zoneObjects .battlefield).toList = xs
  suffices ∀ (init : Game),
      (xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).players.size =
        init.players.size from this g2
  induction xs with
  | nil => intro init; rfl
  | cons x rest ih =>
    intro init
    simp only [List.foldl_cons]
    rw [ih]
    exact syncBattlefieldControlChangesStep_players_size g2 nonInitMatId? preBf evIdx? init x

theorem applyChange_hasObject_iff_step (g : Game) (c : GameChange) (evIdx? : Option Nat)
    (id : ObjectId) :
    (g.applyChange c evIdx?).HasObject id ↔
      (match c with
       | .rules r => g.applyRulesEvent r evIdx?
       | .engine e => g.applyEngineChange e evIdx?).HasObject id := by
  unfold applyChange
  dsimp only
  have htail : ∀ (g1 : Game),
      (if (!g.changeMayAffectLayer2 c) = true then
        updatePhasedOutTracking g g1 c evIdx?
       else
        syncBattlefieldControlChanges (updatePhasedOutTracking g g1 c evIdx?) c
          (if (!g.changeMayAffectLayer2 c) = true then #[]
           else (g.zoneObjects .battlefield).map fun o => (o.id, g.controllerOf o)) evIdx?).HasObject id ↔
        g1.HasObject id := by
    intro g1
    split
    · exact updatePhasedOutTracking_hasObject_iff g g1 c evIdx? id
    · rw [syncBattlefieldControlChanges_hasObject_iff]
      exact updatePhasedOutTracking_hasObject_iff g g1 c evIdx? id
  rw [htail]
  split
  · split
    · exact setObjectAt_hasObject_iff ..
    · exact Iff.rfl
  · exact Iff.rfl

theorem applyChange_players_size_eq_step (g : Game) (c : GameChange) (evIdx? : Option Nat) :
    (g.applyChange c evIdx?).players.size =
      (match c with
       | .rules r => g.applyRulesEvent r evIdx?
       | .engine e => g.applyEngineChange e evIdx?).players.size := by
  unfold applyChange
  dsimp only
  have htail : ∀ (g1 : Game),
      (if (!g.changeMayAffectLayer2 c) = true then
        updatePhasedOutTracking g g1 c evIdx?
       else
        syncBattlefieldControlChanges (updatePhasedOutTracking g g1 c evIdx?) c
          (if (!g.changeMayAffectLayer2 c) = true then #[]
           else (g.zoneObjects .battlefield).map fun o => (o.id, g.controllerOf o)) evIdx?).players.size =
        g1.players.size := by
    intro g1
    split
    · exact updatePhasedOutTracking_players_size g g1 c evIdx?
    · rw [syncBattlefieldControlChanges_players_size]
      exact updatePhasedOutTracking_players_size g g1 c evIdx?
  rw [htail]
  split
  · split <;> rfl
  · rfl

theorem applyChange_materializeObject_hasObject (g : Game) (obj : GameObject)
    (libPos : Option LibraryPosition) (isInitial : Bool) (evIdx? : Option Nat) :
    (g.applyChange (.engine (.materializeObject obj libPos isInitial)) evIdx?).HasObject obj.id := by
  rw [applyChange_hasObject_iff_step]
  exact applyMaterializeObject_hasObject g obj libPos evIdx?

theorem applyChange_materializeObject_preserves_hasObject (g : Game) (obj : GameObject)
    (libPos : Option LibraryPosition) (isInitial : Bool) (evIdx? : Option Nat)
    (id : ObjectId) (h : g.HasObject id) :
    (g.applyChange (.engine (.materializeObject obj libPos isInitial)) evIdx?).HasObject id := by
  rw [applyChange_hasObject_iff_step]
  exact applyMaterializeObject_preserves_hasObject g obj libPos evIdx? id h

theorem applyChange_logMsg_hasObject_iff (g : Game) (msg : String)
    (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyChange (.engine (.logMsg msg)) evIdx?).HasObject id ↔ g.HasObject id := by
  rw [applyChange_hasObject_iff_step]
  exact applyEngineChange_logMsg_hasObject_iff g msg evIdx? id

theorem applyChange_logMsg_hasPlayer_iff (g : Game) (msg : String)
    (evIdx? : Option Nat) (p : PlayerId) :
    (g.applyChange (.engine (.logMsg msg)) evIdx?).HasPlayer p ↔ g.HasPlayer p := by
  unfold HasPlayer
  rw [applyChange_players_size_eq_step]
  exact applyEngineChange_logMsg_hasPlayer_iff g msg evIdx? p

theorem applyChange_pending_hasObject_iff (g : Game) (pend : Pending)
    (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyChange (.engine (.pending pend)) evIdx?).HasObject id ↔ g.HasObject id := by
  rw [applyChange_hasObject_iff_step]
  exact applyEngineChange_pending_hasObject_iff g pend evIdx? id

theorem applyChange_pending_hasPlayer_iff (g : Game) (pend : Pending)
    (evIdx? : Option Nat) (p : PlayerId) :
    (g.applyChange (.engine (.pending pend)) evIdx?).HasPlayer p ↔ g.HasPlayer p := by
  unfold HasPlayer
  rw [applyChange_players_size_eq_step]
  exact applyEngineChange_pending_hasPlayer_iff g pend evIdx? p

theorem applyChange_nextEffectId_hasObject_iff (g : Game) (n : Nat)
    (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyChange (.engine (.nextEffectId n)) evIdx?).HasObject id ↔ g.HasObject id := by
  rw [applyChange_hasObject_iff_step]
  exact applyEngineChange_nextEffectId_hasObject_iff g n evIdx? id

theorem applyChange_waitingTriggers_hasObject_iff (g : Game) (wts : Array WaitingTrigger)
    (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyChange (.engine (.waitingTriggers wts)) evIdx?).HasObject id ↔ g.HasObject id := by
  rw [applyChange_hasObject_iff_step]
  exact applyEngineChange_waitingTriggers_hasObject_iff g wts evIdx? id

theorem applyChange_enqueueWaitingTriggers_hasObject_iff (g : Game) (wts : Array WaitingTrigger)
    (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyChange (.engine (.enqueueWaitingTriggers wts)) evIdx?).HasObject id ↔ g.HasObject id := by
  rw [applyChange_hasObject_iff_step]
  exact applyEngineChange_enqueueWaitingTriggers_hasObject_iff g wts evIdx? id

theorem applyChange_logPlayFromExileExpired_hasObject_iff (g : Game) (oid : ObjectId)
    (nm : String) (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyChange (.engine (.logPlayFromExileExpired oid nm)) evIdx?).HasObject id ↔ g.HasObject id := by
  rw [applyChange_hasObject_iff_step]
  exact applyEngineChange_logPlayFromExileExpired_hasObject_iff g oid nm evIdx? id

theorem applyChange_clearPfeCheck_hasObject_iff (g : Game) (oids : Array ObjectId)
    (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyChange (.engine (.clearPfeCheck oids)) evIdx?).HasObject id ↔ g.HasObject id := by
  rw [applyChange_hasObject_iff_step]
  exact applyEngineChange_clearPfeCheck_hasObject_iff g oids evIdx? id

theorem applyChange_object_hasObject_iff (g : Game) (oid : ObjectId) (oc : ObjectChange)
    (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyChange (.engine (.object oid oc)) evIdx?).HasObject id ↔ g.HasObject id := by
  rw [applyChange_hasObject_iff_step]
  exact applyEngineChange_object_hasObject_iff g oid oc evIdx? id

theorem applyChange_zoneCreated_preserves_hasObject (g : Game) (eo : EventObject)
    (controller : PlayerId) (evIdx? : Option Nat) (id : ObjectId) (h : g.HasObject id) :
    (g.applyChange (.rules (.zone (.created eo controller))) evIdx?).HasObject id := by
  rw [applyChange_hasObject_iff_step]
  unfold applyRulesEvent applyZoneEvent applyZoneCreatedEvent
  dsimp only
  have hins : ∀ (g1 : Game) (oid : ObjectId) (z : Zone), (g1.insertIntoZoneList oid z).HasObject id ↔ g1.HasObject id := by
    intro g1 oid z
    unfold insertIntoZoneList
    cases z with
    | library p | hand p | graveyard p => exact g1.modifyPlayer_hasObject_iff p _ id
    | stack | battlefield | exile | command | ante | outside _ => exact Iff.rfl
  rw [hins]
  refine (hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id).mpr ?_
  exact g.putObject_hasObject_of_hasObject _ id h

theorem applyChange_effectCreated_hasObject_iff (g : Game) (eid : EffectId)
    (spec : ContinuousEffectSpec) (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyChange (.rules (.continuousEffect (.created eid spec))) evIdx?).HasObject id ↔ g.HasObject id := by
  rw [applyChange_hasObject_iff_step]
  exact hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id

theorem applyChange_gainedDesignation_hasObject_iff (g : Game) (p : PlayerId)
    (d : PlayerDesignation) (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyChange (.rules (.player (.gainedDesignation p d))) evIdx?).HasObject id ↔ g.HasObject id := by
  rw [applyChange_hasObject_iff_step]
  unfold applyRulesEvent applyPlayerEvent applyPlayerStatusEvent applyPlayerRingMonarchDesignationEvent
  dsimp only; split
  · exact hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id
  · exact Iff.rfl

theorem applyChange_permDesignation_ringBearer_hasObject_iff (g : Game) (eo : EventObject)
    (val : Bool) (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyChange (.rules (.permanent (.designation eo .ringBearer val))) evIdx?).HasObject id ↔ g.HasObject id := by
  rw [applyChange_hasObject_iff_step]
  unfold applyRulesEvent applyPermanentEvent applyPermanentDesignationEvent
  dsimp only; split
  · split
    · split
      · exact g.modifyPlayer_hasObject_iff _ _ id
      · exact hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id
    · split
      · exact Iff.rfl
      · exact hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id
  · split
    · exact hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id
    · exact Iff.rfl

theorem applyChange_removedFromCombat_hasObject_iff (g : Game) (eo : EventObject)
    (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyChange (.rules (.combat (.removedFromCombat eo))) evIdx?).HasObject id ↔ g.HasObject id := by
  rw [applyChange_hasObject_iff_step]
  unfold applyRulesEvent applyCombatEvent
  dsimp only; split
  · exact setObjectAt_hasObject_iff ..
  · exact Iff.rfl

theorem applyChange_delayedTriggerConsumed_hasObject_iff (g : Game) (dt : DelayedTrigger)
    (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyChange (.rules (.delayedTrigger (.consumed dt))) evIdx?).HasObject id ↔ g.HasObject id := by
  rw [applyChange_hasObject_iff_step]
  unfold applyRulesEvent applyDelayedTriggerEvent
  dsimp only; split
  · exact hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id
  · exact Iff.rfl

theorem applyChange_triggered_hasObject_iff (g : Game) (src : EventObject) (ctrl : PlayerId)
    (ab : TriggeredAbility) (orig : BatchId) (resolved : Bool := false)
    (grantorId? : Option ObjectId := none) (evIdx? : Option Nat) (id : ObjectId) :
    (g.applyChange (.rules (.triggerQueue (.triggered src ctrl ab orig resolved grantorId?))) evIdx?).HasObject id ↔ g.HasObject id := by
  rw [applyChange_hasObject_iff_step]
  exact Iff.rfl

/-! ### Composable Tier-A Harness Persistence & Transition Lemmas (CR 701.64) -/

private theorem setPhasedFields_objects_harnessed (st : Game) (oid : ObjectId)
    (pIdx? : Option Nat) (pCtrl? : Option PlayerId) :
    (setPhasedFields st oid pIdx? pCtrl?).objects.size = st.objects.size ∧
    ∀ (k : Nat) (hk : k < st.objects.size)
      (hk' : k < (setPhasedFields st oid pIdx? pCtrl?).objects.size),
      ((setPhasedFields st oid pIdx? pCtrl?).objects[k]'hk').id = (st.objects[k]'hk).id ∧
      ((setPhasedFields st oid pIdx? pCtrl?).objects[k]'hk').zone = (st.objects[k]'hk).zone ∧
      ((setPhasedFields st oid pIdx? pCtrl?).objects[k]'hk').status.harnessed = (st.objects[k]'hk).status.harnessed := by
  unfold setPhasedFields
  split
  · refine ⟨by simp [Game.setObjectAt], fun k hk hk' => ?_⟩
    simp only [Game.setObjectAt, Array.getElem_set]
    split
    · rename_i heq; subst heq; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem updatePhasedOutTracking_objects_harnessed (g g1 : Game) (c : GameChange)
    (evIdx? : Option Nat) :
    (updatePhasedOutTracking g g1 c evIdx?).objects.size = g1.objects.size ∧
    ∀ (k : Nat) (hk : k < g1.objects.size)
      (hk' : k < (updatePhasedOutTracking g g1 c evIdx?).objects.size),
      ((updatePhasedOutTracking g g1 c evIdx?).objects[k]'hk').id = (g1.objects[k]'hk).id ∧
      ((updatePhasedOutTracking g g1 c evIdx?).objects[k]'hk').zone = (g1.objects[k]'hk).zone ∧
      ((updatePhasedOutTracking g g1 c evIdx?).objects[k]'hk').status.harnessed = (g1.objects[k]'hk).status.harnessed := by
  have hcomp : ∀ (s0 s1 s2 : Game),
      (s1.objects.size = s0.objects.size ∧
        ∀ (k : Nat) (hk0 : k < s0.objects.size) (hk1 : k < s1.objects.size),
          (s1.objects[k]'hk1).id = (s0.objects[k]'hk0).id ∧
          (s1.objects[k]'hk1).zone = (s0.objects[k]'hk0).zone ∧
          (s1.objects[k]'hk1).status.harnessed = (s0.objects[k]'hk0).status.harnessed) →
      (s2.objects.size = s1.objects.size ∧
        ∀ (k : Nat) (hk1 : k < s1.objects.size) (hk2 : k < s2.objects.size),
          (s2.objects[k]'hk2).id = (s1.objects[k]'hk1).id ∧
          (s2.objects[k]'hk2).zone = (s1.objects[k]'hk1).zone ∧
          (s2.objects[k]'hk2).status.harnessed = (s1.objects[k]'hk1).status.harnessed) →
      (s2.objects.size = s0.objects.size ∧
        ∀ (k : Nat) (hk0 : k < s0.objects.size) (hk2 : k < s2.objects.size),
          (s2.objects[k]'hk2).id = (s0.objects[k]'hk0).id ∧
          (s2.objects[k]'hk2).zone = (s0.objects[k]'hk0).zone ∧
          (s2.objects[k]'hk2).status.harnessed = (s0.objects[k]'hk0).status.harnessed) := by
    intro s0 s1 s2 ⟨h1sz, h1p⟩ ⟨h2sz, h2p⟩
    refine ⟨h2sz.trans h1sz, fun k hk0 hk2 => ?_⟩
    have hk1 : k < s1.objects.size := by omega
    rcases h1p k hk0 hk1 with ⟨hi1, hz1, hh1⟩
    rcases h2p k hk1 hk2 with ⟨hi2, hz2, hh2⟩
    exact ⟨hi2.trans hi1, hz2.trans hz1, hh2.trans hh1⟩
  unfold updatePhasedOutTracking
  cases c with
  | rules r =>
    cases r with
    | permanent pe =>
      cases pe with
      | phasedOut obj _ =>
        dsimp only
        split
        · exact setPhasedFields_objects_harnessed ..
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
      | _ => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    | zone ze =>
      cases ze with
      | moved before after fromZ toZ _ _ _ _ _ =>
        cases toZ with
        | battlefield =>
          dsimp only
          split
          · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
          · cases hprev : before.id.bind (fun bid => if after.id == some bid then g.findObject? bid else none) with
            | none =>
              dsimp only
              exact hcomp _ _ _ (setPhasedFields_objects_harnessed ..) (setPhasedFields_objects_harnessed ..)
            | some prev =>
              dsimp only
              split
              · exact setPhasedFields_objects_harnessed ..
              · exact hcomp _ _ _ (setPhasedFields_objects_harnessed ..) (setPhasedFields_objects_harnessed ..)
        | _ => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
      | created obj _ =>
        dsimp only
        split
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
        · exact hcomp _ _ _ (setPhasedFields_objects_harnessed ..) (setPhasedFields_objects_harnessed ..)
      | _ => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    | _ => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  | engine e =>
    cases e with
    | materializeObject obj _ isInit =>
      dsimp only
      split
      · split
        · exact setPhasedFields_objects_harnessed ..
        · exact hcomp _ _ _ (setPhasedFields_objects_harnessed ..) (setPhasedFields_objects_harnessed ..)
      · split
        · exact setPhasedFields_objects_harnessed ..
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    | _ => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem syncBattlefieldControlChangesStep_objects_harnessed (g2 : Game)
    (nonInitMatId? : Option ObjectId) (preBf : Array (ObjectId × Option PlayerId))
    (evIdx? : Option Nat) (gOut : Game) (o' : GameObject) :
    (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects.size = gOut.objects.size ∧
    ∀ (k : Nat) (hk : k < gOut.objects.size)
      (hk' : k < (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects.size),
      ((syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects[k]'hk').id = (gOut.objects[k]'hk).id ∧
      ((syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects[k]'hk').zone = (gOut.objects[k]'hk).zone ∧
      ((syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects[k]'hk').status.harnessed = (gOut.objects[k]'hk).status.harnessed := by
  unfold syncBattlefieldControlChangesStep
  dsimp only
  split
  · split
    · refine ⟨by simp [Game.setObjectAt], fun k hk hk' => ?_⟩
      simp only [Game.setObjectAt, Array.getElem_set]
      split
      · rename_i heq; subst heq; exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem syncBattlefieldControlChanges_objects_harnessed (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat) :
    (syncBattlefieldControlChanges g2 c preBf evIdx?).objects.size = g2.objects.size ∧
    ∀ (k : Nat) (hk : k < g2.objects.size)
      (hk' : k < (syncBattlefieldControlChanges g2 c preBf evIdx?).objects.size),
      ((syncBattlefieldControlChanges g2 c preBf evIdx?).objects[k]'hk').id = (g2.objects[k]'hk).id ∧
      ((syncBattlefieldControlChanges g2 c preBf evIdx?).objects[k]'hk').zone = (g2.objects[k]'hk).zone ∧
      ((syncBattlefieldControlChanges g2 c preBf evIdx?).objects[k]'hk').status.harnessed = (g2.objects[k]'hk).status.harnessed := by
  unfold syncBattlefieldControlChanges
  dsimp only
  let nonInitMatId? : Option ObjectId :=
    match c with
    | .engine (.materializeObject obj _ false) => some obj.id
    | _ => none
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List GameObject) (init : Game),
      (xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects.size = init.objects.size ∧
      ∀ (k : Nat) (hk : k < init.objects.size)
        (hk' : k < (xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects.size),
        ((xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects[k]'hk').id = (init.objects[k]'hk).id ∧
        ((xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects[k]'hk').zone = (init.objects[k]'hk).zone ∧
        ((xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects[k]'hk').status.harnessed = (init.objects[k]'hk).status.harnessed from
    this _ g2
  intro xs
  induction xs with
  | nil => intro init; exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  | cons x rest ih =>
    intro init
    simp only [List.foldl_cons]
    rcases syncBattlefieldControlChangesStep_objects_harnessed g2 nonInitMatId? preBf evIdx? init x with ⟨hsz1, hp1⟩
    rcases ih (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? init x) with ⟨hsz2, hp2⟩
    refine ⟨hsz2.trans hsz1, fun k hk hk' => ?_⟩
    have hk1 : k < (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? init x).objects.size := by omega
    rcases hp1 k hk hk1 with ⟨hi1, hz1, hh1⟩
    rcases hp2 k hk1 hk' with ⟨hi2, hz2, hh2⟩
    exact ⟨hi2.trans hi1, hz2.trans hz1, hh2.trans hh1⟩

/-- CR 701.64b: Post-processing in `Game.applyChange` (`captureExilePermsOnMove`,
`updatePhasedOutTracking`, and `syncBattlefieldControlChanges`) preserves `objects.size` and
every object's `id`, `zone`, and `status.harnessed` across every `GameChange`. -/
theorem applyChange_objects_harnessed_step (g : Game) (c : GameChange) (evIdx? : Option Nat) :
    let g1 := match c with
      | .rules r => g.applyRulesEvent r evIdx?
      | .engine e => g.applyEngineChange e evIdx?
    (g.applyChange c evIdx?).objects.size = g1.objects.size ∧
    ∀ (k : Nat) (hk : k < g1.objects.size) (hk' : k < (g.applyChange c evIdx?).objects.size),
      ((g.applyChange c evIdx?).objects[k]'hk').id = (g1.objects[k]'hk).id ∧
      ((g.applyChange c evIdx?).objects[k]'hk').zone = (g1.objects[k]'hk).zone ∧
      ((g.applyChange c evIdx?).objects[k]'hk').status.harnessed = (g1.objects[k]'hk).status.harnessed := by
  dsimp only
  unfold applyChange
  dsimp only
  let g1 := match c with
    | .rules r => g.applyRulesEvent r evIdx?
    | .engine e => g.applyEngineChange e evIdx?
  let gCap := match captureExilePermsOnMove g c with
    | some (newId, perms) =>
      match h : g1.findObjectIdx? newId with
      | some i =>
        have hi : i < g1.objects.size := g1.findObjectIdx?_lt newId i h
        let o := g1.objects[i]
        g1.setObjectAt i { o with exilePlayPermissions := some perms } hi rfl rfl
      | none => g1
    | none => g1
  have hcap : gCap.objects.size = g1.objects.size ∧
      ∀ (k : Nat) (hk : k < g1.objects.size) (hk' : k < gCap.objects.size),
        (gCap.objects[k]'hk').id = (g1.objects[k]'hk).id ∧
        (gCap.objects[k]'hk').zone = (g1.objects[k]'hk).zone ∧
        (gCap.objects[k]'hk').status.harnessed = (g1.objects[k]'hk).status.harnessed := by
    dsimp only [gCap]
    cases captureExilePermsOnMove g c with
    | none => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    | some pair =>
      rcases pair with ⟨newId, perms⟩
      dsimp only
      split
      · refine ⟨by simp [Game.setObjectAt], fun k hk hk' => ?_⟩
        simp only [Game.setObjectAt, Array.getElem_set]
        split
        · rename_i heq; subst heq; exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  rcases hcap with ⟨hszCap, hpCap⟩
  rcases updatePhasedOutTracking_objects_harnessed g gCap c evIdx? with ⟨hszPh, hpPh⟩
  let g2 := updatePhasedOutTracking g gCap c evIdx?
  change (if (!g.changeMayAffectLayer2 c) = true then g2
          else syncBattlefieldControlChanges g2 c _ evIdx?).objects.size = g1.objects.size ∧ _
  split
  · refine ⟨hszPh.trans hszCap, fun k hk hk' => ?_⟩
    have hkCap : k < gCap.objects.size := by rw [hszCap]; exact hk
    rcases hpCap k hk hkCap with ⟨hi1, hz1, hh1⟩
    rcases hpPh k hkCap hk' with ⟨hi2, hz2, hh2⟩
    exact ⟨hi2.trans hi1, hz2.trans hz1, hh2.trans hh1⟩
  · rcases syncBattlefieldControlChanges_objects_harnessed g2 c _ evIdx? with ⟨hszSy, hpSy⟩
    refine ⟨(hszSy.trans hszPh).trans hszCap, fun k hk hk' => ?_⟩
    have hkCap : k < gCap.objects.size := by rw [hszCap]; exact hk
    have hk2 : k < g2.objects.size := by rw [hszPh, hszCap]; exact hk
    rcases hpCap k hk hkCap with ⟨hi1, hz1, hh1⟩
    rcases hpPh k hkCap hk2 with ⟨hi2, hz2, hh2⟩
    rcases hpSy k hk2 hk' with ⟨hi3, hz3, hh3⟩
    exact ⟨(hi3.trans hi2).trans hi1, (hz3.trans hz2).trans hz1, (hh3.trans hh2).trans hh1⟩

/-- CR 701.64a–b: `Game.applyChange` on a `.harnessed` designation event reduces directly
to `Game.applyPermanentDesignationEvent g eo .harnessed gained evIdx?`. -/
theorem applyChange_permanent_designation_harnessed (g : Game) (eo : EventObject)
    (gained : Bool) (evIdx? : Option Nat) :
    g.applyChange (.rules (.permanent (.designation eo .harnessed gained))) evIdx? =
      g.applyPermanentDesignationEvent eo .harnessed gained evIdx? := by
  unfold applyChange captureExilePermsOnMove changeMayAffectLayer2
  rfl

/-- `Game.applyChange` on `EngineChange.logMsg` leaves `g.objects` unchanged. -/
theorem applyChange_logMsg_objects (g : Game) (msg : String) (evIdx? : Option Nat) :
    (g.applyChange (.engine (.logMsg msg)) evIdx?).objects = g.objects := by
  unfold applyChange captureExilePermsOnMove changeMayAffectLayer2
  rfl

/-! ### Composable Tier-A Suspect Persistence & Transition Lemmas (CR 701.60) -/

private theorem setPhasedFields_objects_suspected (st : Game) (oid : ObjectId)
    (pIdx? : Option Nat) (pCtrl? : Option PlayerId) :
    (setPhasedFields st oid pIdx? pCtrl?).objects.size = st.objects.size ∧
    ∀ (k : Nat) (hk : k < st.objects.size)
      (hk' : k < (setPhasedFields st oid pIdx? pCtrl?).objects.size),
      ((setPhasedFields st oid pIdx? pCtrl?).objects[k]'hk').id = (st.objects[k]'hk).id ∧
      ((setPhasedFields st oid pIdx? pCtrl?).objects[k]'hk').zone = (st.objects[k]'hk).zone ∧
      ((setPhasedFields st oid pIdx? pCtrl?).objects[k]'hk').status.suspected = (st.objects[k]'hk).status.suspected ∧
      ((setPhasedFields st oid pIdx? pCtrl?).objects[k]'hk').status.suspectedEventIdx = (st.objects[k]'hk).status.suspectedEventIdx := by
  unfold setPhasedFields
  split
  · refine ⟨by simp [Game.setObjectAt], fun k hk hk' => ?_⟩
    simp only [Game.setObjectAt, Array.getElem_set]
    split
    · rename_i heq; subst heq; exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem updatePhasedOutTracking_objects_suspected (g g1 : Game) (c : GameChange)
    (evIdx? : Option Nat) :
    (updatePhasedOutTracking g g1 c evIdx?).objects.size = g1.objects.size ∧
    ∀ (k : Nat) (hk : k < g1.objects.size)
      (hk' : k < (updatePhasedOutTracking g g1 c evIdx?).objects.size),
      ((updatePhasedOutTracking g g1 c evIdx?).objects[k]'hk').id = (g1.objects[k]'hk).id ∧
      ((updatePhasedOutTracking g g1 c evIdx?).objects[k]'hk').zone = (g1.objects[k]'hk).zone ∧
      ((updatePhasedOutTracking g g1 c evIdx?).objects[k]'hk').status.suspected = (g1.objects[k]'hk).status.suspected ∧
      ((updatePhasedOutTracking g g1 c evIdx?).objects[k]'hk').status.suspectedEventIdx = (g1.objects[k]'hk).status.suspectedEventIdx := by
  have hcomp : ∀ (s0 s1 s2 : Game),
      (s1.objects.size = s0.objects.size ∧
        ∀ (k : Nat) (hk0 : k < s0.objects.size) (hk1 : k < s1.objects.size),
          (s1.objects[k]'hk1).id = (s0.objects[k]'hk0).id ∧
          (s1.objects[k]'hk1).zone = (s0.objects[k]'hk0).zone ∧
          (s1.objects[k]'hk1).status.suspected = (s0.objects[k]'hk0).status.suspected ∧
          (s1.objects[k]'hk1).status.suspectedEventIdx = (s0.objects[k]'hk0).status.suspectedEventIdx) →
      (s2.objects.size = s1.objects.size ∧
        ∀ (k : Nat) (hk1 : k < s1.objects.size) (hk2 : k < s2.objects.size),
          (s2.objects[k]'hk2).id = (s1.objects[k]'hk1).id ∧
          (s2.objects[k]'hk2).zone = (s1.objects[k]'hk1).zone ∧
          (s2.objects[k]'hk2).status.suspected = (s1.objects[k]'hk1).status.suspected ∧
          (s2.objects[k]'hk2).status.suspectedEventIdx = (s1.objects[k]'hk1).status.suspectedEventIdx) →
      (s2.objects.size = s0.objects.size ∧
        ∀ (k : Nat) (hk0 : k < s0.objects.size) (hk2 : k < s2.objects.size),
          (s2.objects[k]'hk2).id = (s0.objects[k]'hk0).id ∧
          (s2.objects[k]'hk2).zone = (s0.objects[k]'hk0).zone ∧
          (s2.objects[k]'hk2).status.suspected = (s0.objects[k]'hk0).status.suspected ∧
          (s2.objects[k]'hk2).status.suspectedEventIdx = (s0.objects[k]'hk0).status.suspectedEventIdx) := by
    intro s0 s1 s2 ⟨h1sz, h1p⟩ ⟨h2sz, h2p⟩
    refine ⟨h2sz.trans h1sz, fun k hk0 hk2 => ?_⟩
    have hk1 : k < s1.objects.size := by omega
    rcases h1p k hk0 hk1 with ⟨hi1, hz1, hs1, he1⟩
    rcases h2p k hk1 hk2 with ⟨hi2, hz2, hs2, he2⟩
    exact ⟨hi2.trans hi1, hz2.trans hz1, hs2.trans hs1, he2.trans he1⟩
  unfold updatePhasedOutTracking
  cases c with
  | rules r =>
    cases r with
    | permanent pe =>
      cases pe with
      | phasedOut obj _ =>
        dsimp only
        split
        · exact setPhasedFields_objects_suspected ..
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
      | _ => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    | zone ze =>
      cases ze with
      | moved before after fromZ toZ _ _ _ _ _ =>
        cases toZ with
        | battlefield =>
          dsimp only
          split
          · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
          · cases hprev : before.id.bind (fun bid => if after.id == some bid then g.findObject? bid else none) with
            | none =>
              dsimp only
              exact hcomp _ _ _ (setPhasedFields_objects_suspected ..) (setPhasedFields_objects_suspected ..)
            | some prev =>
              dsimp only
              split
              · exact setPhasedFields_objects_suspected ..
              · exact hcomp _ _ _ (setPhasedFields_objects_suspected ..) (setPhasedFields_objects_suspected ..)
        | _ => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
      | created obj _ =>
        dsimp only
        split
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
        · exact hcomp _ _ _ (setPhasedFields_objects_suspected ..) (setPhasedFields_objects_suspected ..)
      | _ => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    | _ => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  | engine e =>
    cases e with
    | materializeObject obj _ isInit =>
      dsimp only
      split
      · split
        · exact setPhasedFields_objects_suspected ..
        · exact hcomp _ _ _ (setPhasedFields_objects_suspected ..) (setPhasedFields_objects_suspected ..)
      · split
        · exact setPhasedFields_objects_suspected ..
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    | _ => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem syncBattlefieldControlChangesStep_objects_suspected (g2 : Game)
    (nonInitMatId? : Option ObjectId) (preBf : Array (ObjectId × Option PlayerId))
    (evIdx? : Option Nat) (gOut : Game) (o' : GameObject) :
    (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects.size = gOut.objects.size ∧
    ∀ (k : Nat) (hk : k < gOut.objects.size)
      (hk' : k < (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects.size),
      ((syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects[k]'hk').id = (gOut.objects[k]'hk).id ∧
      ((syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects[k]'hk').zone = (gOut.objects[k]'hk).zone ∧
      ((syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects[k]'hk').status.suspected = (gOut.objects[k]'hk).status.suspected ∧
      ((syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects[k]'hk').status.suspectedEventIdx = (gOut.objects[k]'hk).status.suspectedEventIdx := by
  unfold syncBattlefieldControlChangesStep
  dsimp only
  split
  · split
    · refine ⟨by simp [Game.setObjectAt], fun k hk hk' => ?_⟩
      simp only [Game.setObjectAt, Array.getElem_set]
      split
      · rename_i heq; subst heq; exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem syncBattlefieldControlChanges_objects_suspected (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat) :
    (syncBattlefieldControlChanges g2 c preBf evIdx?).objects.size = g2.objects.size ∧
    ∀ (k : Nat) (hk : k < g2.objects.size)
      (hk' : k < (syncBattlefieldControlChanges g2 c preBf evIdx?).objects.size),
      ((syncBattlefieldControlChanges g2 c preBf evIdx?).objects[k]'hk').id = (g2.objects[k]'hk).id ∧
      ((syncBattlefieldControlChanges g2 c preBf evIdx?).objects[k]'hk').zone = (g2.objects[k]'hk).zone ∧
      ((syncBattlefieldControlChanges g2 c preBf evIdx?).objects[k]'hk').status.suspected = (g2.objects[k]'hk).status.suspected ∧
      ((syncBattlefieldControlChanges g2 c preBf evIdx?).objects[k]'hk').status.suspectedEventIdx = (g2.objects[k]'hk).status.suspectedEventIdx := by
  unfold syncBattlefieldControlChanges
  dsimp only
  let nonInitMatId? : Option ObjectId :=
    match c with
    | .engine (.materializeObject obj _ false) => some obj.id
    | _ => none
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List GameObject) (init : Game),
      (xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects.size = init.objects.size ∧
      ∀ (k : Nat) (hk : k < init.objects.size)
        (hk' : k < (xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects.size),
        ((xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects[k]'hk').id = (init.objects[k]'hk).id ∧
        ((xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects[k]'hk').zone = (init.objects[k]'hk).zone ∧
        ((xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects[k]'hk').status.suspected = (init.objects[k]'hk).status.suspected ∧
        ((xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects[k]'hk').status.suspectedEventIdx = (init.objects[k]'hk).status.suspectedEventIdx from
    this _ g2
  intro xs
  induction xs with
  | nil => intro init; exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  | cons x rest ih =>
    intro init
    simp only [List.foldl_cons]
    rcases syncBattlefieldControlChangesStep_objects_suspected g2 nonInitMatId? preBf evIdx? init x with ⟨hsz1, hp1⟩
    rcases ih (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? init x) with ⟨hsz2, hp2⟩
    refine ⟨hsz2.trans hsz1, fun k hk hk' => ?_⟩
    have hk1 : k < (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? init x).objects.size := by omega
    rcases hp1 k hk hk1 with ⟨hi1, hz1, hs1, he1⟩
    rcases hp2 k hk1 hk' with ⟨hi2, hz2, hs2, he2⟩
    exact ⟨hi2.trans hi1, hz2.trans hz1, hs2.trans hs1, he2.trans he1⟩

/-- CR 701.60a: Post-processing in `Game.applyChange` (`captureExilePermsOnMove`,
`updatePhasedOutTracking`, and `syncBattlefieldControlChanges`) preserves `objects.size` and
every object's `id`, `zone`, `status.suspected`, and `status.suspectedEventIdx` across every
`GameChange`. -/
theorem applyChange_objects_suspected_step (g : Game) (c : GameChange) (evIdx? : Option Nat) :
    let g1 := match c with
      | .rules r => g.applyRulesEvent r evIdx?
      | .engine e => g.applyEngineChange e evIdx?
    (g.applyChange c evIdx?).objects.size = g1.objects.size ∧
    ∀ (k : Nat) (hk : k < g1.objects.size) (hk' : k < (g.applyChange c evIdx?).objects.size),
      ((g.applyChange c evIdx?).objects[k]'hk').id = (g1.objects[k]'hk).id ∧
      ((g.applyChange c evIdx?).objects[k]'hk').zone = (g1.objects[k]'hk).zone ∧
      ((g.applyChange c evIdx?).objects[k]'hk').status.suspected = (g1.objects[k]'hk).status.suspected ∧
      ((g.applyChange c evIdx?).objects[k]'hk').status.suspectedEventIdx = (g1.objects[k]'hk).status.suspectedEventIdx := by
  dsimp only
  unfold applyChange
  dsimp only
  let g1 := match c with
    | .rules r => g.applyRulesEvent r evIdx?
    | .engine e => g.applyEngineChange e evIdx?
  let gCap := match captureExilePermsOnMove g c with
    | some (newId, perms) =>
      match h : g1.findObjectIdx? newId with
      | some i =>
        have hi : i < g1.objects.size := g1.findObjectIdx?_lt newId i h
        let o := g1.objects[i]
        g1.setObjectAt i { o with exilePlayPermissions := some perms } hi rfl rfl
      | none => g1
    | none => g1
  have hcap : gCap.objects.size = g1.objects.size ∧
      ∀ (k : Nat) (hk : k < g1.objects.size) (hk' : k < gCap.objects.size),
        (gCap.objects[k]'hk').id = (g1.objects[k]'hk).id ∧
        (gCap.objects[k]'hk').zone = (g1.objects[k]'hk).zone ∧
        (gCap.objects[k]'hk').status.suspected = (g1.objects[k]'hk).status.suspected ∧
        (gCap.objects[k]'hk').status.suspectedEventIdx = (g1.objects[k]'hk).status.suspectedEventIdx := by
    dsimp only [gCap]
    cases captureExilePermsOnMove g c with
    | none => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    | some pair =>
      rcases pair with ⟨newId, perms⟩
      dsimp only
      split
      · refine ⟨by simp [Game.setObjectAt], fun k hk hk' => ?_⟩
        simp only [Game.setObjectAt, Array.getElem_set]
        split
        · rename_i heq; subst heq; exact ⟨rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  rcases hcap with ⟨hszCap, hpCap⟩
  rcases updatePhasedOutTracking_objects_suspected g gCap c evIdx? with ⟨hszPh, hpPh⟩
  let g2 := updatePhasedOutTracking g gCap c evIdx?
  change (if (!g.changeMayAffectLayer2 c) = true then g2
          else syncBattlefieldControlChanges g2 c _ evIdx?).objects.size = g1.objects.size ∧ _
  split
  · refine ⟨hszPh.trans hszCap, fun k hk hk' => ?_⟩
    have hkCap : k < gCap.objects.size := by rw [hszCap]; exact hk
    rcases hpCap k hk hkCap with ⟨hi1, hz1, hs1, he1⟩
    rcases hpPh k hkCap hk' with ⟨hi2, hz2, hs2, he2⟩
    exact ⟨hi2.trans hi1, hz2.trans hz1, hs2.trans hs1, he2.trans he1⟩
  · rcases syncBattlefieldControlChanges_objects_suspected g2 c _ evIdx? with ⟨hszSy, hpSy⟩
    refine ⟨(hszSy.trans hszPh).trans hszCap, fun k hk hk' => ?_⟩
    have hkCap : k < gCap.objects.size := by rw [hszCap]; exact hk
    have hk2 : k < g2.objects.size := by rw [hszPh, hszCap]; exact hk
    rcases hpCap k hk hkCap with ⟨hi1, hz1, hs1, he1⟩
    rcases hpPh k hkCap hk2 with ⟨hi2, hz2, hs2, he2⟩
    rcases hpSy k hk2 hk' with ⟨hi3, hz3, hs3, he3⟩
    exact ⟨(hi3.trans hi2).trans hi1, (hz3.trans hz2).trans hz1,
      (hs3.trans hs2).trans hs1, (he3.trans he2).trans he1⟩

/-- CR 701.60a: `Game.applyChange` on a `.suspected` designation event reduces directly
to `Game.applyPermanentDesignationEvent g eo .suspected gained evIdx?`. -/
theorem applyChange_permanent_designation_suspected (g : Game) (eo : EventObject)
    (gained : Bool) (evIdx? : Option Nat) :
    g.applyChange (.rules (.permanent (.designation eo .suspected gained))) evIdx? =
      g.applyPermanentDesignationEvent eo .suspected gained evIdx? := by
  unfold applyChange captureExilePermsOnMove changeMayAffectLayer2
  rfl

/-! ### Composable Tier-A Renown Persistence & Transition Lemmas (CR 702.112) -/

private theorem setPhasedFields_objects_renowned (st : Game) (oid : ObjectId)
    (pIdx? : Option Nat) (pCtrl? : Option PlayerId) :
    (setPhasedFields st oid pIdx? pCtrl?).objects.size = st.objects.size ∧
    ∀ (k : Nat) (hk : k < st.objects.size)
      (hk' : k < (setPhasedFields st oid pIdx? pCtrl?).objects.size),
      ((setPhasedFields st oid pIdx? pCtrl?).objects[k]'hk').id = (st.objects[k]'hk).id ∧
      ((setPhasedFields st oid pIdx? pCtrl?).objects[k]'hk').zone = (st.objects[k]'hk).zone ∧
      ((setPhasedFields st oid pIdx? pCtrl?).objects[k]'hk').status.renowned = (st.objects[k]'hk).status.renowned := by
  unfold setPhasedFields
  split
  · refine ⟨by simp [Game.setObjectAt], fun k hk hk' => ?_⟩
    simp only [Game.setObjectAt, Array.getElem_set]
    split
    · rename_i heq; subst heq; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem updatePhasedOutTracking_objects_renowned (g g1 : Game) (c : GameChange)
    (evIdx? : Option Nat) :
    (updatePhasedOutTracking g g1 c evIdx?).objects.size = g1.objects.size ∧
    ∀ (k : Nat) (hk : k < g1.objects.size)
      (hk' : k < (updatePhasedOutTracking g g1 c evIdx?).objects.size),
      ((updatePhasedOutTracking g g1 c evIdx?).objects[k]'hk').id = (g1.objects[k]'hk).id ∧
      ((updatePhasedOutTracking g g1 c evIdx?).objects[k]'hk').zone = (g1.objects[k]'hk).zone ∧
      ((updatePhasedOutTracking g g1 c evIdx?).objects[k]'hk').status.renowned = (g1.objects[k]'hk).status.renowned := by
  have hcomp : ∀ (s0 s1 s2 : Game),
      (s1.objects.size = s0.objects.size ∧
        ∀ (k : Nat) (hk0 : k < s0.objects.size) (hk1 : k < s1.objects.size),
          (s1.objects[k]'hk1).id = (s0.objects[k]'hk0).id ∧
          (s1.objects[k]'hk1).zone = (s0.objects[k]'hk0).zone ∧
          (s1.objects[k]'hk1).status.renowned = (s0.objects[k]'hk0).status.renowned) →
      (s2.objects.size = s1.objects.size ∧
        ∀ (k : Nat) (hk1 : k < s1.objects.size) (hk2 : k < s2.objects.size),
          (s2.objects[k]'hk2).id = (s1.objects[k]'hk1).id ∧
          (s2.objects[k]'hk2).zone = (s1.objects[k]'hk1).zone ∧
          (s2.objects[k]'hk2).status.renowned = (s1.objects[k]'hk1).status.renowned) →
      (s2.objects.size = s0.objects.size ∧
        ∀ (k : Nat) (hk0 : k < s0.objects.size) (hk2 : k < s2.objects.size),
          (s2.objects[k]'hk2).id = (s0.objects[k]'hk0).id ∧
          (s2.objects[k]'hk2).zone = (s0.objects[k]'hk0).zone ∧
          (s2.objects[k]'hk2).status.renowned = (s0.objects[k]'hk0).status.renowned) := by
    intro s0 s1 s2 ⟨h1sz, h1p⟩ ⟨h2sz, h2p⟩
    refine ⟨h2sz.trans h1sz, fun k hk0 hk2 => ?_⟩
    have hk1 : k < s1.objects.size := by omega
    rcases h1p k hk0 hk1 with ⟨hi1, hz1, hr1⟩
    rcases h2p k hk1 hk2 with ⟨hi2, hz2, hr2⟩
    exact ⟨hi2.trans hi1, hz2.trans hz1, hr2.trans hr1⟩
  unfold updatePhasedOutTracking
  cases c with
  | rules r =>
    cases r with
    | permanent pe =>
      cases pe with
      | phasedOut obj _ =>
        dsimp only
        split
        · exact setPhasedFields_objects_renowned ..
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
      | _ => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    | zone ze =>
      cases ze with
      | moved before after fromZ toZ _ _ _ _ _ =>
        cases toZ with
        | battlefield =>
          dsimp only
          split
          · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
          · cases hprev : before.id.bind (fun bid => if after.id == some bid then g.findObject? bid else none) with
            | none =>
              dsimp only
              exact hcomp _ _ _ (setPhasedFields_objects_renowned ..) (setPhasedFields_objects_renowned ..)
            | some prev =>
              dsimp only
              split
              · exact setPhasedFields_objects_renowned ..
              · exact hcomp _ _ _ (setPhasedFields_objects_renowned ..) (setPhasedFields_objects_renowned ..)
        | _ => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
      | created obj _ =>
        dsimp only
        split
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
        · exact hcomp _ _ _ (setPhasedFields_objects_renowned ..) (setPhasedFields_objects_renowned ..)
      | _ => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    | _ => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  | engine e =>
    cases e with
    | materializeObject obj _ isInit =>
      dsimp only
      split
      · split
        · exact setPhasedFields_objects_renowned ..
        · exact hcomp _ _ _ (setPhasedFields_objects_renowned ..) (setPhasedFields_objects_renowned ..)
      · split
        · exact setPhasedFields_objects_renowned ..
        · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    | _ => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem syncBattlefieldControlChangesStep_objects_renowned (g2 : Game)
    (nonInitMatId? : Option ObjectId) (preBf : Array (ObjectId × Option PlayerId))
    (evIdx? : Option Nat) (gOut : Game) (o' : GameObject) :
    (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects.size = gOut.objects.size ∧
    ∀ (k : Nat) (hk : k < gOut.objects.size)
      (hk' : k < (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects.size),
      ((syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects[k]'hk').id = (gOut.objects[k]'hk).id ∧
      ((syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects[k]'hk').zone = (gOut.objects[k]'hk).zone ∧
      ((syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? gOut o').objects[k]'hk').status.renowned = (gOut.objects[k]'hk).status.renowned := by
  unfold syncBattlefieldControlChangesStep
  dsimp only
  split
  · split
    · refine ⟨by simp [Game.setObjectAt], fun k hk hk' => ?_⟩
      simp only [Game.setObjectAt, Array.getElem_set]
      split
      · rename_i heq; subst heq; exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem syncBattlefieldControlChanges_objects_renowned (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat) :
    (syncBattlefieldControlChanges g2 c preBf evIdx?).objects.size = g2.objects.size ∧
    ∀ (k : Nat) (hk : k < g2.objects.size)
      (hk' : k < (syncBattlefieldControlChanges g2 c preBf evIdx?).objects.size),
      ((syncBattlefieldControlChanges g2 c preBf evIdx?).objects[k]'hk').id = (g2.objects[k]'hk).id ∧
      ((syncBattlefieldControlChanges g2 c preBf evIdx?).objects[k]'hk').zone = (g2.objects[k]'hk).zone ∧
      ((syncBattlefieldControlChanges g2 c preBf evIdx?).objects[k]'hk').status.renowned = (g2.objects[k]'hk).status.renowned := by
  unfold syncBattlefieldControlChanges
  dsimp only
  let nonInitMatId? : Option ObjectId :=
    match c with
    | .engine (.materializeObject obj _ false) => some obj.id
    | _ => none
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List GameObject) (init : Game),
      (xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects.size = init.objects.size ∧
      ∀ (k : Nat) (hk : k < init.objects.size)
        (hk' : k < (xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects.size),
        ((xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects[k]'hk').id = (init.objects[k]'hk).id ∧
        ((xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects[k]'hk').zone = (init.objects[k]'hk).zone ∧
        ((xs.foldl (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) init).objects[k]'hk').status.renowned = (init.objects[k]'hk).status.renowned from
    this _ g2
  intro xs
  induction xs with
  | nil => intro init; exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  | cons x rest ih =>
    intro init
    simp only [List.foldl_cons]
    rcases syncBattlefieldControlChangesStep_objects_renowned g2 nonInitMatId? preBf evIdx? init x with ⟨hsz1, hp1⟩
    rcases ih (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? init x) with ⟨hsz2, hp2⟩
    refine ⟨hsz2.trans hsz1, fun k hk hk' => ?_⟩
    have hk1 : k < (syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? init x).objects.size := by omega
    rcases hp1 k hk hk1 with ⟨hi1, hz1, hr1⟩
    rcases hp2 k hk1 hk' with ⟨hi2, hz2, hr2⟩
    exact ⟨hi2.trans hi1, hz2.trans hz1, hr2.trans hr1⟩

/-- CR 702.112b: Post-processing in `Game.applyChange` (`captureExilePermsOnMove`,
`updatePhasedOutTracking`, and `syncBattlefieldControlChanges`) preserves `objects.size` and
every object's `id`, `zone`, and `status.renowned` across every `GameChange`. -/
theorem applyChange_objects_renowned_step (g : Game) (c : GameChange) (evIdx? : Option Nat) :
    let g1 := match c with
      | .rules r => g.applyRulesEvent r evIdx?
      | .engine e => g.applyEngineChange e evIdx?
    (g.applyChange c evIdx?).objects.size = g1.objects.size ∧
    ∀ (k : Nat) (hk : k < g1.objects.size) (hk' : k < (g.applyChange c evIdx?).objects.size),
      ((g.applyChange c evIdx?).objects[k]'hk').id = (g1.objects[k]'hk).id ∧
      ((g.applyChange c evIdx?).objects[k]'hk').zone = (g1.objects[k]'hk).zone ∧
      ((g.applyChange c evIdx?).objects[k]'hk').status.renowned = (g1.objects[k]'hk).status.renowned := by
  dsimp only
  unfold applyChange
  dsimp only
  let g1 := match c with
    | .rules r => g.applyRulesEvent r evIdx?
    | .engine e => g.applyEngineChange e evIdx?
  let gCap := match captureExilePermsOnMove g c with
    | some (newId, perms) =>
      match h : g1.findObjectIdx? newId with
      | some i =>
        have hi : i < g1.objects.size := g1.findObjectIdx?_lt newId i h
        let o := g1.objects[i]
        g1.setObjectAt i { o with exilePlayPermissions := some perms } hi rfl rfl
      | none => g1
    | none => g1
  have hcap : gCap.objects.size = g1.objects.size ∧
      ∀ (k : Nat) (hk : k < g1.objects.size) (hk' : k < gCap.objects.size),
        (gCap.objects[k]'hk').id = (g1.objects[k]'hk).id ∧
        (gCap.objects[k]'hk').zone = (g1.objects[k]'hk).zone ∧
        (gCap.objects[k]'hk').status.renowned = (g1.objects[k]'hk).status.renowned := by
    dsimp only [gCap]
    cases captureExilePermsOnMove g c with
    | none => exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    | some pair =>
      rcases pair with ⟨newId, perms⟩
      dsimp only
      split
      · refine ⟨by simp [Game.setObjectAt], fun k hk hk' => ?_⟩
        simp only [Game.setObjectAt, Array.getElem_set]
        split
        · rename_i heq; subst heq; exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
      · exact ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  rcases hcap with ⟨hszCap, hpCap⟩
  rcases updatePhasedOutTracking_objects_renowned g gCap c evIdx? with ⟨hszPh, hpPh⟩
  let g2 := updatePhasedOutTracking g gCap c evIdx?
  change (if (!g.changeMayAffectLayer2 c) = true then g2
          else syncBattlefieldControlChanges g2 c _ evIdx?).objects.size = g1.objects.size ∧ _
  split
  · refine ⟨hszPh.trans hszCap, fun k hk hk' => ?_⟩
    have hkCap : k < gCap.objects.size := by rw [hszCap]; exact hk
    rcases hpCap k hk hkCap with ⟨hi1, hz1, hr1⟩
    rcases hpPh k hkCap hk' with ⟨hi2, hz2, hr2⟩
    exact ⟨hi2.trans hi1, hz2.trans hz1, hr2.trans hr1⟩
  · rcases syncBattlefieldControlChanges_objects_renowned g2 c _ evIdx? with ⟨hszSy, hpSy⟩
    refine ⟨(hszSy.trans hszPh).trans hszCap, fun k hk hk' => ?_⟩
    have hkCap : k < gCap.objects.size := by rw [hszCap]; exact hk
    have hk2 : k < g2.objects.size := by rw [hszPh, hszCap]; exact hk
    rcases hpCap k hk hkCap with ⟨hi1, hz1, hr1⟩
    rcases hpPh k hkCap hk2 with ⟨hi2, hz2, hr2⟩
    rcases hpSy k hk2 hk' with ⟨hi3, hz3, hr3⟩
    exact ⟨(hi3.trans hi2).trans hi1, (hz3.trans hz2).trans hz1, (hr3.trans hr2).trans hr1⟩

/-- CR 702.112a–b: `Game.applyChange` on a `.renowned` designation event reduces directly
to `Game.applyPermanentDesignationEvent g eo .renowned gained evIdx?`. -/
theorem applyChange_permanent_designation_renowned (g : Game) (eo : EventObject)
    (gained : Bool) (evIdx? : Option Nat) :
    g.applyChange (.rules (.permanent (.designation eo .renowned gained))) evIdx? =
      g.applyPermanentDesignationEvent eo .renowned gained evIdx? := by
  unfold applyChange captureExilePermsOnMove changeMayAffectLayer2
  rfl

end Game
end Mtg.Engine
