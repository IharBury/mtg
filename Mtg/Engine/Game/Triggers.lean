import Mtg.Engine.Game.Expiry
import Mtg.Engine.Game.Library
import Mtg.Engine.Game.SpellTargets
import Mtg.Engine.Game.Targeting

/-!
# Triggered abilities onto the stack (CR 603.3)

Putting triggered abilities on the stack, intervening-if conditions
(CR 603.4), extra trigger copies, Saga lore counters (CR 715.3a / 715.3c),
battlefield folds, `becomeTapped` (CR 603.2e), activated- and mana-ability
lookups, waiting-trigger batches stacked in APNAP order (CR 603.3b), and
`receivePriority`.
-/

namespace Mtg.Engine
namespace Game

/-- Record a CR 700.13 crime event if `targets` contains at least one crime
target for `actor` (CR 700.13). Emits at most one event per spell
or ability regardless of how many crime targets it has. -/
def recordCrimeIfCommitted (g : Game) (actor : PlayerId) (targets : Array Target)
    (cause : EventCause) : Game :=
  if g.targetsCommitCrime actor targets then
    g.record (GameEvent.committedCrime g.turnNumber actor cause)
  else g

/-- Modes of the triggered ability `obj` (already Layer-3 text-changed on extraction). -/
def triggerModesOf (_g : Game) (obj : GameObject) : Array Effect :=
  match obj.abilityEffect.bind (·.modalSpec?) with
  | some ms => ms.modes
  | none =>
    match obj.triggeredAbility with
    | some ab => ab.modeEffects
    | none => #[]

/-- Whether `p` may choose this mode of a triggered ability (CR 603.3c / 700.2b / 115.5). -/
def triggerModeChoosable (g : Game) (p : PlayerId) (obj : GameObject) (e : Effect) : Bool :=
  let e := g.expandEachOpponentEffect p e (some obj.id) (sourceId := obj.sourceId)
  let spec := e.targets
  let stackSelf := if obj.zone == .stack then some obj.id else none
  let divOk :=
    e.dividedDamage?.all (fun (n, _) =>
      spec.allowsZero ||
        let legal := g.legalTargetsForSpec p spec obj.sourceId stackSelf
        !legal.isEmpty && e.targetCount ≤ n)
  divOk && (!e.requiresTarget || spec.allowsZero ||
    g.effectHasEnoughTargets p e obj.sourceId stackSelf)

/-- Ask for the modes of a modal triggered ability just put on the stack
(CR 603.3c / 700.2), enforcing invariant total bounds `(minTotal, maxTotal)`. -/
def beginTriggerModeChoice (g : Game) (p : PlayerId) (obj : GameObject)
    (minTotal : Nat) (maxTotal : Nat := minTotal) : Game :=
  let modes := g.triggerModesOf obj
  let choosable := modes.filter (g.triggerModeChoosable p obj)
  let maxEff := Nat.min maxTotal modes.size
  if choosable.size < minTotal || maxEff < minTotal then
    let objName := g.name obj
    let g := g.ceaseToExist obj.id (cause := some (.gameRule .noLegalMode))
    let detail :=
      if choosable.isEmpty then "has no mode that can be chosen"
      else s!"has fewer than {minTotal} modes that can be chosen"
    g.logMsg s!"{objName} {detail} and is removed from the stack (CR 603.3c / 700.2b)"
  else if maxEff == 0 || choosable.isEmpty then
    let noop : Effect := { body := .noop }
    let g := g.record (GameEvent.announced g.turnNumber obj.id (modes := #[]))
    let g := g.changes #[
      .object obj.id (.abilityEffect (some noop)),
      .stackEntry obj.id (.targetsAnnounced true)]
    g.logMsg s!"{g.playerName p} chooses 0 modes for {g.name obj} (CR 603.3c)"
  else
    let prompt := ModeChoiceTarget.triggerModePrompt minTotal maxEff 0
    let what :=
      if minTotal == 0 then s!"up to {maxEff} mode(s)"
      else if minTotal == maxEff then
        if minTotal == 2 then "two modes"
        else if minTotal == 1 then "a mode"
        else s!"{minTotal} modes"
      else s!"{minTotal} to {maxEff} modes"
    g.beginResolutionChoice p
      (.chooseOption (.mode (.stackTrigger obj.id minTotal maxEff #[]) #[] prompt))
      s!"{g.playerName p} chooses {what} for {g.name obj} (CR 603.3c)"

/-- Materialize `forEach?`, dynamic `xBound?`, and CR 701.37c `"monstrosity X"`
target count/division bounds on a triggered ability's `Effect` at stack-placement
time (CR 601.2c–d / 603.3d / 701.37c). -/
private def materializeTriggerEffect (g : Game) (controller : PlayerId)
    (srcIdOpt : Option ObjectId) (srcMonX? : Option Nat) (eff : Effect) : Effect :=
  let eff :=
    if eff.targets.slots.any (fun s =>
        s.forEach?.isSome || (s.xBound?.isSome && s.xBound? != some .eventAmount)) then
      g.expandEachOpponentEffect controller eff (sourceId := srcIdOpt)
    else eff
  let needsXOrDiv :=
    eff.targets.slots.any fun s =>
      (s.xBound?.isNone && (s.count == .upToX || s.count == .exactX)) ||
        (match s.division? with | some (_, .const _) | none => false | _ => true)
  if !needsXOrDiv then eff
  else
    let mx := (srcMonX?.orElse (fun _ => srcIdOpt.bind g.chosenXOf?)).getD 0
    let spec1 := eff.targets.resolveChosenXBounds mx
    let env : EvalEnv := { controller, sourceId := srcIdOpt, chosenX := mx }
    let slots2 := spec1.slots.map fun sl =>
      match sl.division? with
      | some (_, .const _) | none => sl
      | some (kind, expr) =>
        let v := max 0 (EvalExpr.evalValue g env expr)
        { sl with division? := some (kind, .const v) }
    { eff with targets := { spec1 with slots := slots2 } }

/-- Put a triggered ability of `source` onto the stack (CR 603.3). A modal
ability's modes are chosen as it is put on the stack (CR 603.3c). -/
def putTriggeredAbilityOnStack (g : Game) (controller : PlayerId) (source : GameObject)
    (ab : TriggeredAbility) (event : String) (lastKnownPower : Option Int := none)
    (lastKnownToughness : Option Int := none) (cause : Option GameObject := none)
    (causeId : Option ObjectId := none)
    (causeController : Option PlayerId := none)
    (causeIds : Array ObjectId := #[])
    (causePlayers : Array PlayerId := #[])
    (causeVotes : Array (PlayerId × VoteChoice) := #[])
    (causeCounters : CounterBag := #[])
    (eventCause : Option EventCause := none)
    (delayedTrigger : Option (DelayedTriggerKind × EventCause) := none)
    (delayedStepEnv : Array (VarId × StepOutcome) := #[])
    (triggerLkiObjects : Array (ObjectId × EventObject) := #[])
    (abilityEffectOverride : Option Effect := none)
    (isReflexive : Bool := false)
    (sourceTransformCount? : Option Nat := none)
    (grantorId? : Option ObjectId := none)
    (causedByAttack : Bool := false)
    (causeAttachmentId? : Option ObjectId := none) : Game :=
  if !g.stillInGame controller then g
  else
    let srcIdOpt : Option ObjectId :=
      if source.id == noSourceSentinelId then none
      else some source.id
    let srcMonX? : Option Nat :=
      (srcIdOpt.bind g.monstrosityXOf?).orElse (fun _ => source.status.monstrosityX)
    -- “For each opponent / player, ...”, dynamic `xBound?` (“up to X target ..., where X is ...”),
    -- and CR 701.37c `"monstrosity X"` target counts/divisions: expand into concrete target slots
    -- at trigger-stacking time (CR 601.2c–d / 603.3d / 701.37c).
    let needsMaterialize :=
      ab.effect.targets.slots.any (fun s =>
        s.forEach?.isSome ||
          (s.xBound?.isSome && s.xBound? != some .eventAmount) ||
          (s.xBound?.isNone && (s.count == .upToX || s.count == .exactX)) ||
          (match s.division? with | some (_, .const _) | none => false | _ => true))
    let abilityEffect :=
      abilityEffectOverride.orElse fun _ =>
        if needsMaterialize then
          some (materializeTriggerEffect g controller srcIdOpt srcMonX? ab.effect)
        else none
    let srcSnap : EventObject :=
      match srcIdOpt.bind g.findLiveSourceObject? with
      | some cur => g.snapshot cur
      | none =>
        match srcIdOpt.bind g.lastKnownBefore? with
        | some eo => eo
        | none =>
          if srcIdOpt.isNone then
            { (g.snapshot source) with
              id := none
              controller := source.controller.orElse (fun _ => some controller) }
          else g.snapshot source
    let srcTransformCount? : Option Nat :=
      sourceTransformCount?.orElse fun _ =>
        (srcIdOpt.bind g.findObject?).map (·.transformCount) |>.orElse (fun _ =>
          if srcIdOpt.isSome then some source.transformCount else none)
    let newId : ObjectId := ⟨g.nextObjectId⟩
    let spec : StackTriggerSpec := {
      triggeredAbility := some ab
      abilityEffect := abilityEffect
      isReflexive := isReflexive || abilityEffectOverride.isSome
      sourceId := srcIdOpt
      abilityName := some s!"{if srcIdOpt.isSome then srcSnap.name else g.name source}'s ability"
      delayedTrigger := delayedTrigger
      delayedStepEnv := delayedStepEnv
      triggerLkiObjects := triggerLkiObjects
      lastKnownPower := lastKnownPower
      lastKnownToughness := lastKnownToughness
      triggerCauseId := (cause.map (·.id)).orElse (fun _ => causeId)
      triggerCauseIds := causeIds
      triggerCauseAttachmentId? := causeAttachmentId?
      triggerCauseController := causeController.orElse (fun _ => cause.bind g.controllerOf)
      triggerCausePlayers := causePlayers
      triggerCauseVotes := causeVotes
      triggerCausePower := cause.bind (fun c =>
        match g.findObject? c.id with
        | some cur =>
          if cur.isOnBattlefield then some (g.power cur)
          else (g.lastKnownPowerOf? c.id).orElse (fun _ => some (g.power c))
        | none => (g.lastKnownPowerOf? c.id).orElse (fun _ => some (g.power c)))
      triggerCauseStatus := cause.map (·.status)
      triggerCauseCounters := causeCounters
      chosenX := srcMonX?
      sourceTransformCount? := srcTransformCount?
      grantorId? := grantorId?
      causedByAttack := causedByAttack
    }
    let g := g.record (GameEvent.triggerPutOnStack g.turnNumber newId srcSnap controller
      (spec := spec) (cause := eventCause))
    match g.findObject? newId with
    | none => g
    | some obj =>
      let srcLabel := if srcIdOpt.isNone then source.name else srcSnap.name
      let g := g.logMsg s!"{srcLabel}'s {event} is put on the stack"
      let modal? := (obj.abilityEffect.bind (·.modalSpec?)).orElse (fun _ =>
        if abilityEffectOverride.isSome then none else ab.modalSpec?)
      match modal? with
      | none => g
      | some ms =>
        if ms.chooseAtResolution then g
        else if ms.maxModes == .eventAmount || ms.maxModes == .chosenX then
          let cap : Nat :=
            if ms.maxModes == .eventAmount then
              (lastKnownPower.map Int.toNat).getD 0
            else
              (srcMonX?.orElse (fun _ => source.chosenX.orElse (fun _ => g.chosenXOf? source.id))).getD 0
          g.beginTriggerModeChoice controller obj 0 cap
        else if ms.unusedThisTurn || ms.unusedEver then
          let lifetime := ms.unusedEver
          let memory :=
            match srcIdOpt with
            | some sid => if lifetime then g.modesChosenEver sid else g.modesChosenThisTurn sid
            | none => #[]
          let available := (List.range ms.modes.size).toArray.filter (fun m =>
            !memory.contains m && (ms.modes[m]?.any (g.triggerModeChoosable controller obj)))
          let allChosen := (List.range ms.modes.size).all (memory.contains ·)
          if available.isEmpty then
            let objName := g.name obj
            let g := g.ceaseToExist obj.id (cause := some (.gameRule .noLegalMode))
            let allDesc := if ms.modes.size == 3 then "all three modes" else "all modes"
            let scopeDesc := if lifetime then "" else " this turn"
            let msg :=
              if !allChosen then
                s!"no legal mode can be chosen. {objName} is removed from the stack (CR 603.3c)"
              else
                s!"{allDesc} have been chosen{scopeDesc}. {objName} is removed from the stack (CR 603.3c)"
            g.logMsg msg
          else
            let prompt :=
              if lifetime then
                s!"{g.playerName controller} chooses a mode that hasn't been chosen (CR 603.3c)"
              else
                s!"{g.playerName controller} chooses a mode that hasn't been chosen this turn (CR 603.3c)"
            g.beginResolutionChoice controller
              (.chooseOption (.mode (.stackTriggerUnused obj.id srcIdOpt lifetime) available
                s!"choose an unused mode {available}"))
              prompt
        else
          let env : EvalEnv := {
            controller
            sourceId := srcIdOpt
            sourceSnapshot := some srcSnap
            triggerSubjectId := (cause.map (·.id)).orElse (fun _ => causeId)
            triggerSubjectIds := causeIds
            chosenX := (srcMonX?.orElse (fun _ => source.chosenX.orElse (fun _ => g.chosenXOf? source.id))).getD 0
            eventAmount := lastKnownPower.getD 0
          }
          let (minExpr, maxExpr) :=
            match ms.altCountIf? with
            | some (cond, altMin, altMax) =>
              if EvalExpr.evalCondition g env cond then (altMin, altMax)
              else (ms.minModes, ms.maxModes)
            | none => (ms.minModes, ms.maxModes)
          let minTotal := (EvalExpr.evalValue g env minExpr).toNat
          let maxTotal := max minTotal (EvalExpr.evalValue g env maxExpr).toNat
          if (ms.atRandom || ms.randomUnless?.any (fun c => !EvalExpr.evalCondition g env c)) && ms.modes.size > 0 then
            let eligibleIdxs := (List.range ms.modes.size).toArray.filter (fun m =>
              ms.modes[m]?.any (g.triggerModeChoosable controller obj))
            if eligibleIdxs.isEmpty then
              let objName := g.name obj
              (g.ceaseToExist obj.id (cause := some (.gameRule .noLegalMode))).logMsg
                s!"no legal mode can be chosen. {objName} is removed from the stack (CR 603.3c)"
            else
              g.withContinuationFrame fun g =>
                g.changes #[
                  .pending (.resolveRandom (.chooseIndex eligibleIdxs.size)),
                  .afterRandom (.chooseRandomTriggerMode controller obj.id none eligibleIdxs)]
          else
            g.beginTriggerModeChoice controller obj minTotal maxTotal

/-- True when this trigger would be put on the stack with no legal target (CR 603.3d). -/
def triggerHasNoLegalTarget (g : Game) (controller : PlayerId) (ab : TriggeredAbility)
    (sourceId : ObjectId) (abilityEffectOverride : Option Effect := none)
    (srcMonX? : Option Nat := none)
    (delayedStepEnv : Array (VarId × StepOutcome) := #[])
    (triggerLkiObjects : Array (ObjectId × EventObject) := #[])
    (lastKnownPower : Option Int := none)
    (causePlayers : Array PlayerId := #[])
    (causeController : Option PlayerId := none) : Bool :=
  let g :=
    if delayedStepEnv.isEmpty && triggerLkiObjects.isEmpty then g
    else
      let frame : ContinuationFrame :=
        { g.topFrame with
          stepEnv := if delayedStepEnv.isEmpty then g.topFrame.stepEnv else delayedStepEnv
          triggerLkiObjects := if triggerLkiObjects.isEmpty then g.topFrame.triggerLkiObjects else triggerLkiObjects }
      { g with continuations := g.continuations.push frame }
  let srcIdOpt :=
    if sourceId == noSourceSentinelId then none
    else some sourceId
  let effMonX? := srcMonX?.orElse (fun _ => srcIdOpt.bind g.monstrosityXOf?)
  let trigPlayers : Array (TriggerPlayerRole × PlayerId) :=
    (match causeController with | some p => #[(.actor, p)] | none => #[]) ++
    (causePlayers.map fun p => (.damagedPlayer, p))
  match abilityEffectOverride with
  | some eff =>
    let eff := materializeTriggerEffect g controller srcIdOpt effMonX? eff
    let spec := eff.effectiveTargetSpec
    if !eff.requiresTarget || spec.maxTargetCount == 0 then false
    else
      match eff.dividedDamage? with
      | some (0, _) => false
      | some (_, _) =>
        !targetSpecIsUpToDivision spec &&
          (g.legalTargetsForSpec controller spec srcIdOpt (chosenXOverride := effMonX?)
            (eventAmountOverride := lastKnownPower) (triggerPlayersOverride := trigPlayers)).isEmpty
      | none =>
        !eff.allowsZeroTargets && !spec.allowsZero &&
          !g.effectHasEnoughTargets controller eff srcIdOpt (allowFreeX := false)
            (eventAmountOverride := lastKnownPower) (triggerPlayersOverride := trigPlayers)
  | none =>
    let eff := materializeTriggerEffect g controller srcIdOpt effMonX? ab.effect
    let spec := eff.effectiveTargetSpec
    if !eff.requiresTarget || spec.maxTargetCount == 0 then false
    else
      match eff.dividedDamage? with
      | some (0, _) => false
      | some (_, _) =>
        !targetSpecIsUpToDivision spec &&
          (g.legalTargetsForSpec controller spec srcIdOpt (chosenXOverride := effMonX?)
            (eventAmountOverride := lastKnownPower) (triggerPlayersOverride := trigPlayers)).isEmpty
      | none =>
        !eff.allowsZeroTargets && !spec.allowsZero &&
          (g.legalTargetsForSpec controller spec srcIdOpt (chosenXOverride := effMonX?)
            (eventAmountOverride := lastKnownPower) (triggerPlayersOverride := trigPlayers)).isEmpty

/-- Put `ab` on the stack, or log that it is removed for lack of a target (CR 603.3d). -/
def putTriggerOrFizzle (g : Game) (controller : PlayerId) (source : GameObject)
    (ab : TriggeredAbility) (event : String)
    (lastKnownPower : Option Int := none) (lastKnownToughness : Option Int := none)
    (cause : Option GameObject := none) (causeId : Option ObjectId := none)
    (causeController : Option PlayerId := none)
    (causeIds : Array ObjectId := #[])
    (causePlayers : Array PlayerId := #[])
    (causeVotes : Array (PlayerId × VoteChoice) := #[])
    (causeCounters : CounterBag := #[])
    (eventCause : Option EventCause := none)
    (delayedTrigger : Option (DelayedTriggerKind × EventCause) := none)
    (delayedStepEnv : Array (VarId × StepOutcome) := #[])
    (triggerLkiObjects : Array (ObjectId × EventObject) := #[])
    (abilityEffectOverride : Option Effect := none)
    (isReflexive : Bool := false)
    (sourceTransformCount? : Option Nat := none)
    (grantorId? : Option ObjectId := none)
    (causedByAttack : Bool := false)
    (causeAttachmentId? : Option ObjectId := none) : Game :=
  let srcMonX? : Option Nat :=
    (if source.id == noSourceSentinelId then none else g.monstrosityXOf? source.id).orElse
      (fun _ => source.status.monstrosityX)
  if g.triggerHasNoLegalTarget controller ab source.id abilityEffectOverride srcMonX?
      delayedStepEnv triggerLkiObjects lastKnownPower causePlayers causeController then
    let isRefl := isReflexive || abilityEffectOverride.isSome
    let srcLabel :=
      if source.id == noSourceSentinelId then source.name
      else g.name source
    if isRefl then
      g.logMsg s!"{srcLabel}'s {event} has no legal target and is removed (CR 603.3d)"
    else
      g.logMsg
        s!"{srcLabel}'s {event} is removed from the stack (no legal target) (CR 603.3d)"
  else
    g.putTriggeredAbilityOnStack controller source ab event lastKnownPower lastKnownToughness
      (cause := cause) (causeId := causeId) (causeController := causeController)
      (causeIds := causeIds) (causePlayers := causePlayers)
      (causeVotes := causeVotes)
      (causeCounters := causeCounters)
      (eventCause := eventCause)
      (delayedTrigger := delayedTrigger)
      (delayedStepEnv := delayedStepEnv)
      (triggerLkiObjects := triggerLkiObjects)
      (abilityEffectOverride := abilityEffectOverride)
      (isReflexive := isReflexive)
      (sourceTransformCount? := sourceTransformCount?)
      (grantorId? := grantorId?)
      (causedByAttack := causedByAttack)
      (causeAttachmentId? := causeAttachmentId?)

/-- Put `ab` on the stack for `pattern`, using that pattern's label and CR 603.3d check. -/
def putQueuedTrigger (g : Game) (controller : PlayerId) (source : GameObject)
    (ab : TriggeredAbility) (pattern : TriggerPattern)
    (lastKnownPower : Option Int := none) (lastKnownToughness : Option Int := none)
    (cause : Option GameObject := none) (causeId : Option ObjectId := none)
    (causeController : Option PlayerId := none)
    (causeIds : Array ObjectId := #[])
    (causePlayers : Array PlayerId := #[])
    (causeVotes : Array (PlayerId × VoteChoice) := #[])
    (causeCounters : CounterBag := #[])
    (eventCause : Option EventCause := none)
    (delayedTrigger : Option (DelayedTriggerKind × EventCause) := none)
    (delayedStepEnv : Array (VarId × StepOutcome) := #[])
    (triggerLkiObjects : Array (ObjectId × EventObject) := #[])
    (abilityEffectOverride : Option Effect := none)
    (isReflexive : Bool := false)
    (sourceTransformCount? : Option Nat := none)
    (grantorId? : Option ObjectId := none)
    (causedByAttack : Bool := false)
    (causeAttachmentId? : Option ObjectId := none) : Game :=
  if !g.stillInGame controller then g
  else
    let label :=
      if isReflexive || abilityEffectOverride.isSome then "reflexive ability"
      else pattern.label
    if abilityEffectOverride.isSome || ab.requiresTarget then
      g.putTriggerOrFizzle controller source ab label lastKnownPower lastKnownToughness
        (cause := cause) (causeId := causeId) (causeController := causeController)
        (causeIds := causeIds) (causePlayers := causePlayers)
        (causeVotes := causeVotes)
        (causeCounters := causeCounters)
        (eventCause := eventCause)
        (delayedTrigger := delayedTrigger)
        (delayedStepEnv := delayedStepEnv)
        (triggerLkiObjects := triggerLkiObjects)
        (abilityEffectOverride := abilityEffectOverride)
        (isReflexive := isReflexive)
        (sourceTransformCount? := sourceTransformCount?)
        (grantorId? := grantorId?)
        (causedByAttack := causedByAttack)
        (causeAttachmentId? := causeAttachmentId?)
    else
      g.putTriggeredAbilityOnStack controller source ab label
        lastKnownPower lastKnownToughness (cause := cause) (causeId := causeId)
        (causeController := causeController)
        (causeIds := causeIds) (causePlayers := causePlayers)
        (causeVotes := causeVotes)
        (causeCounters := causeCounters)
        (eventCause := eventCause) (delayedTrigger := delayedTrigger)
        (delayedStepEnv := delayedStepEnv)
        (triggerLkiObjects := triggerLkiObjects)
        (abilityEffectOverride := abilityEffectOverride)
        (isReflexive := isReflexive)
        (sourceTransformCount? := sourceTransformCount?)
        (grantorId? := grantorId?)
        (causedByAttack := causedByAttack)
        (causeAttachmentId? := causeAttachmentId?)

/-- Add `n` lore counters via `putCountersCore`, including Doc Samson's
+1 replacement (CR 614.1a / MSH 517), emitting a single `n'`-counter `.lore`
`PermanentEvent.counters` (CR 715.2b), pausing for CR 616.1 choice when
competing counter replacements tie, and preserving `EventCause.replaced`. -/
def addLoreCounters (g : Game) (saga : GameObject) (n : Nat)
    (cause : Option EventCause := some (.turnBased .sagaLoreOnMain)) : Game :=
  g.putCountersCore saga.id .lore n (cause := cause)
    (log? := some .getsWithTotal) (requireSaga := true)

/-- Put one lore counter on `saga` and queue the matching chapter abilities
(CR 715.2). -/
def addOneLoreCounter (g : Game) (saga : GameObject) : Game :=
  g.addLoreCounters saga 1

/-- Add a lore counter to each Saga in `sagaIds` sequentially, pausing and
chaining `.addLoreAfterDrawStep rest` if a CR 616.1 replacement choice opens. -/
def addLoreAfterDrawStepIds (g : Game) (sagaIds : Array ObjectId) : Game :=
  Id.run do
    let mut g := g
    let mut idx := 0
    while h : idx < sagaIds.size do
      let sid := sagaIds[idx]'h
      idx := idx + 1
      match g.findObject? sid with
      | some o =>
        if o.isOnBattlefield && g.hasSubtype o .saga && g.finalChapterNumber o > 0 then
          g := g.addOneLoreCounter o
          if let .chooseReplacement .. := g.pending then
            let rest := sagaIds.extract idx sagaIds.size
            if !rest.isEmpty then
              g := g.chainWork (.addLoreAfterDrawStep rest)
            idx := sagaIds.size
      | none => pure ()
    return g

/-- After the draw step / as first main begins, add a lore counter to each
Saga the active player controls simultaneously in one batch (CR 613.1d,f / 703.4f / 715.3c). -/
def addLoreAfterDrawStep (g : Game) : Game :=
  let sagaIds := ((g.permanentsOf g.activePlayer).filter (fun o =>
    g.hasSubtype o .saga && g.finalChapterNumber o > 0)).map (·.id)
  if sagaIds.isEmpty then g
  else
    (g.withBatchCore (some (.turnBased .sagaLoreOnMain)) fun g =>
      g.addLoreAfterDrawStepIds sagaIds).flushQueuedLinkedExile

/-- Tap an untapped permanent and queue becomes-tapped triggers (CR 603.2e).
Entering the battlefield tapped is not becoming tapped; only a change from
untapped to tapped fires these abilities (Hawkeye's Bow, Trick Arrows,
Captain America, Living Legend). -/
def becomeTapped (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (actor : Option PlayerId := none) : Game :=
  let oName := g.name o
  if o.status.tapped then
    g.logMsg s!"{oName} is already tapped"
  else if cause != some (.turnBased .declareAttackers) && g.cantBecomeTappedExceptAttacking o then
    g.logMsg s!"{oName} can't become tapped unless it's being declared as an attacker"
  else
    let during := (g.controllerOf o).any g.isOnActiveTeam
    let effCause := g.resolveOptionalCause cause (fallbackCtrl := g.controllerOf o)
    let effActor : Option PlayerId :=
      actor.orElse fun _ =>
        match effCause.unreplaced with
        | .costPayment _ payer _ => some payer
        | .specialAction _ payer => some payer
        | .oneShotEffect _ _ ctrl? => ctrl?
        | .turnBased .declareAttackers => g.controllerOf o
        | _ => none
    let happened := GameEvent.tapped g.turnNumber (g.snapshot o) true during
      (cause := effCause) (actor := effActor)
    (g.record happened).logMsg s!"{oName} becomes tapped"

def promptTriggerTargetsLoop (fuel : Nat) (g : Game) : Game :=
  match fuel with
  | 0 => g
  | fuel + 1 =>
    match g.triggerNeedingTargets with
    | some e =>
      if g.pending != .none then g
      else
        let atRandomSlot? : Option (GameObject × TargetSlot) :=
          (g.findObject? e.objectId).bind fun o =>
            let spec : TargetSpec :=
              (o.abilityEffect.map (·.effectiveTargetSpec)).orElse
                (fun _ => o.triggeredAbility.map (·.targetSpec)) |>.getD .none
            let curPos := e.targets.size
            (spec.slots[curPos]?).bind fun slot =>
              if slot.atRandom then some (o, slot) else none
        match atRandomSlot? with
        | some (o, slot) =>
          let legal := g.legalTargetsForSlot e.controller slot o.sourceId (some e.objectId)
            (e.targets.map fun t => #[t])
          let legalIds := legal.filterMap fun
            | .permanent id | .card id => some id
            | _ => none
          if legalIds.isEmpty then
            let g := g.ceaseToExist e.objectId (cause := some (.gameRule .noLegalMode))
            promptTriggerTargetsLoop fuel
              (g.logMsg s!"{g.name o} has no legal target and is removed from the stack (CR 603.3d)")
          else if h1 : legalIds.size = 1 then
            let chosenId := legalIds[0]'(by omega)
            let chosenObj? := g.findObject? chosenId
            let tgt : Target :=
              if chosenObj?.any (·.isOnBattlefield) then .permanent chosenId
              else .card chosenId
            let newTargets := e.targets.push tgt
            let spec : TargetSpec :=
              (o.abilityEffect.map (·.effectiveTargetSpec)).orElse
                (fun _ => o.triggeredAbility.map (·.targetSpec)) |>.getD .none
            let done := newTargets.size + e.skippedOptionalSlots.size ≥ spec.totalPositions
            let g :=
              if done && !o.isCopy && g.targetsCommitCrime e.controller newTargets then
                g.withBatchCore (some (.gameRule .triggeredAbility)) fun g =>
                  let g := g.record (GameEvent.targeted g.turnNumber e.objectId newTargets
                    (division := e.dividedDamage) (skippedOptionalSlots := e.skippedOptionalSlots))
                  g.recordCrimeIfCommitted e.controller newTargets (.gameRule .triggeredAbility)
              else
                g.record (GameEvent.targeted g.turnNumber e.objectId newTargets
                  (division := e.dividedDamage) (skippedOptionalSlots := e.skippedOptionalSlots))
            let g :=
              if done then
                g.change (.stackEntry e.objectId (.targetsAnnounced true))
              else g
            let chosenName :=
              match hobj : g.findObject? chosenId with
              | some _ => g.name (g.object chosenId (g.findObject?_some_hasObject hobj))
              | none => (chosenObj?.map g.name).getD (toString chosenId)
            promptTriggerTargetsLoop fuel
              (g.logMsg s!"{g.name o} targets {chosenName} at random")
          else
            g.withContinuationFrame fun g =>
              g.changes #[
                .pending (.resolveRandom (.chooseObject legalIds)),
                .afterRandom (.chooseRandomTriggerTarget e.controller e.objectId none)]
        | none =>
          let (tPend, msg) :=
            match (g.findObject? e.objectId).bind (fun o =>
                o.abilityEffect.bind (·.targets.divisionInfo?) <|>
                  o.triggeredAbility.bind (·.targetSpec.divisionInfo?)) with
            | some (.damage, n, maxTargets) =>
              (.chooseTargets e.controller,
                s!"{g.playerName e.controller} must divide {n} damage among one to {maxTargets} targets (CR 603.3d / 601.2d)")
            | some (.preventDamage, n, maxTargets) =>
              (.chooseTargets e.controller,
                s!"{g.playerName e.controller} must divide preventing the next {n} damage among one to {maxTargets} targets (CR 603.3d / 601.2d)")
            | some (.counters k upTo, n, maxTargets) =>
              (.chooseTargets e.controller,
                if upTo then
                  s!"{g.playerName e.controller} may distribute up to {k.countersPhrase n} among any number of targets (CR 603.3d / 601.2d)"
                else
                  s!"{g.playerName e.controller} must distribute {k.countersPhrase n} among one to {maxTargets} targets (CR 603.3d / 601.2d)")
            | none =>
              match g.findObject? e.objectId with
              | some trigObj =>
                let (tp, _) := g.nextTargetPromptFor trigObj e.controller
                let whoName := match tp with
                  | .chooseTargets q => g.playerName q
                  | _ => g.playerName e.controller
                let m := match tp with
                  | .resolutionChoice .. => s!"{g.playerName e.controller} must choose a player to choose a target (CR 603.3d / 601.2c)"
                  | _ => s!"{whoName} must choose a target (CR 603.3d / 601.2c)"
                (tp, m)
              | none =>
                (.chooseTargets e.controller, s!"{g.playerName e.controller} must choose a target (CR 603.3d / 601.2c)")
          (g.change (.pending tPend)).logMsg msg
    | none => g

/-- If a stacked triggered ability still needs targets, prompt its controller
(CR 603.3d / 601.2c), or initiate random target selection for `TargetSlot.atRandom` (Power Pack). -/
def promptTriggerTargetsIfNeeded (g : Game) : Game :=
  let fuel :=
    g.stack.foldl (fun acc e =>
      let pos :=
        match g.findObject? e.objectId with
        | some o =>
          let spec : TargetSpec :=
            (o.abilityEffect.map (·.effectiveTargetSpec)).orElse
              (fun _ => o.triggeredAbility.map (·.targetSpec)) |>.getD .none
          spec.totalPositions
        | none => 0
      acc + 1 + pos) 0 + 1
  promptTriggerTargetsLoop fuel g

/-- When no stacked triggered ability needs targets (`g.triggerNeedingTargets = none`),
`promptTriggerTargetsIfNeeded` is a no-op (CR 603.3d). -/
theorem promptTriggerTargetsIfNeeded_of_triggerNeedingTargets_none (g : Game)
    (ht : g.triggerNeedingTargets = none) :
    g.promptTriggerTargetsIfNeeded = g := by
  unfold promptTriggerTargetsIfNeeded promptTriggerTargetsLoop
  rw [ht]

/-- When the stack is empty, `promptTriggerTargetsIfNeeded` is a no-op (no
stacked triggered abilities need targets, CR 603.3d). -/
theorem promptTriggerTargetsIfNeeded_of_stack_empty (g : Game) (hstk : g.stack = #[]) :
    g.promptTriggerTargetsIfNeeded = g :=
  promptTriggerTargetsIfNeeded_of_triggerNeedingTargets_none g (by
    unfold triggerNeedingTargets; rw [hstk]; rfl)

/-- CR 603.3b: part 1 is every waiting trigger whose condition is not another
ability triggering; part 2 is the remainder. -/
def waitingTriggersPart (g : Game) (part2 : Bool) : Array WaitingTrigger :=
  g.waitingTriggers.filter (fun wt => wt.pattern.isAnotherAbilityTriggering == part2)

/-- The current CR 603.3b batch: part 1 if any remain, otherwise part 2. -/
def currentTriggerBatch (g : Game) : Array WaitingTrigger :=
  let part1 := g.waitingTriggersPart false
  if !part1.isEmpty then part1 else g.waitingTriggersPart true

/-- This player's waiting triggers in the current CR 603.3b part. -/
def waitingTriggersOf (g : Game) (p : PlayerId) : Array WaitingTrigger :=
  g.currentTriggerBatch.filter (·.controller == p)

/-- Candidate indices (`0 .. n - 1`) of `p`'s current batch, oldest first (the default order). -/
def defaultTriggerSourceIds (g : Game) (p : PlayerId) : Array Nat :=
  Array.range (g.waitingTriggersOf p).size

/-- Next player in APNAP order who has a waiting trigger in this part
(CR 603.3b / 101.4). -/
def nextTriggerStackingPlayer? (g : Game) : Option PlayerId :=
  let batch := g.currentTriggerBatch
  g.apnapPlayers.find? (fun p => batch.any (·.controller == p))

/-- Identity matcher used by `removeWaitingTrigger` to locate a queued
`WaitingTrigger` entry in `g.waitingTriggers`. -/
def waitingTriggerSame (w wt : WaitingTrigger) : Bool :=
  let sameQueueId :=
    match w.queueId?, wt.queueId? with
    | some id1, some id2 => id1 == id2
    | _, _ => false
  w.controller == wt.controller && w.source.id == wt.source.id &&
    w.causeId == wt.causeId && w.causeIds == wt.causeIds &&
    w.causeAttachmentId? == wt.causeAttachmentId? &&
    w.causeController == wt.causeController &&
    w.causePlayers == wt.causePlayers &&
    w.causeVotes == wt.causeVotes &&
    w.isReflexive == wt.isReflexive &&
    w.sourceTransformCount? == wt.sourceTransformCount? &&
    (sameQueueId ||
      (w.ability == wt.ability && w.pattern == wt.pattern &&
        w.delayedTrigger == wt.delayedTrigger &&
        w.delayedStepEnv == wt.delayedStepEnv &&
        w.triggerLkiObjects == wt.triggerLkiObjects &&
        w.abilityEffect == wt.abilityEffect))

/-- Remove `wt` from the waiting list. -/
def removeWaitingTrigger (g : Game) (wt : WaitingTrigger) : Game :=
  match h : g.waitingTriggers.findIdx? (waitingTriggerSame · wt) with
  | none => g
  | some i =>
    let hi : i < g.waitingTriggers.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
    g.change (.waitingTriggers (g.waitingTriggers.eraseIdx i hi))

/-- Put one waiting trigger on the stack. A trigger queued without
`checked := true` is checked here for “only once each turn” (CR 603.2h) and
gets its extra copies (Chief of the Wilds, Bifur). -/
def putWaitingTrigger (g : Game) (wt : WaitingTrigger) (pattern : TriggerPattern) : Game :=
  if !g.stillInGame wt.controller then g
  else
  let put (g : Game) :=
    g.putQueuedTrigger wt.controller wt.source wt.ability pattern
      wt.lastKnownPower wt.lastKnownToughness
      (cause := wt.cause) (causeId := wt.causeId) (causeController := wt.causeController)
      (causeIds := wt.causeIds) (causePlayers := wt.causePlayers)
      (causeVotes := wt.causeVotes)
      (causeCounters := wt.causeCounters)
      (eventCause := wt.eventCause) (delayedTrigger := wt.delayedTrigger)
      (delayedStepEnv := wt.delayedStepEnv)
      (triggerLkiObjects := wt.triggerLkiObjects)
      (abilityEffectOverride := wt.abilityEffect)
      (isReflexive := wt.isReflexive)
      (sourceTransformCount? := wt.sourceTransformCount?)
      (grantorId? := wt.grantorId?)
      (causedByAttack := wt.causedByAttack)
      (causeAttachmentId? := wt.causeAttachmentId?)
  if wt.checked then (put g).promptTriggerTargetsIfNeeded
  else
    if wt.ability.onceEachTurn && g.loggedTriggeredThisTurn wt.source.id wt.ability then g
    else if wt.ability.onceEver && g.loggedTriggeredEver wt.source.id wt.ability then g
    else if wt.ability.optionalOnceEachTurn && g.optionalOnceUsedThisTurn wt.source.id then g
    else if (match wt.ability.limit with
      | .timesEachTurn n => decide (g.loggedTriggeredCountThisTurn wt.source.id wt.ability ≥ n)
      | _ => false) then g
    else if !g.triggerConditionHolds wt.controller wt.ability wt.cause (some wt.source)
        (causeController := wt.causeController) then g
    else
      let originBatch :=
        match g.currentBatch with
        | some (bid, _) => bid
        | none => ⟨g.nextBatchId⟩
      let srcSnap : EventObject :=
        if wt.source.id == noSourceSentinelId then
          { (g.snapshot wt.source) with
            id := none
            controller := wt.source.controller.orElse (fun _ => some wt.controller) }
        else
          match g.findLiveSourceObject? wt.source.id with
          | some cur => g.snapshot cur
          | none => (g.lastKnownBefore? wt.source.id).getD (g.snapshot wt.source)
      let copies0 := g.extraTriggerCopies wt.controller wt.source + 1
      let copies :=
        match wt.ability.limit with
        | .timesEachTurn n => min copies0 (n - g.loggedTriggeredCountThisTurn wt.source.id wt.ability)
        | _ => copies0
      Id.run do
        let mut g := g
        for _ in [0:copies] do
          g := g.recordTriggeredWithOrigin srcSnap wt.controller wt.ability originBatch
        for i in [0:copies] do
          g := (put g).promptTriggerTargetsIfNeeded
          if g.pending != .none then
            let remCount := copies - (i + 1)
            if remCount > 0 then
              let remCopy := { wt with pattern := pattern, checked := true, ordered := true }
              let rem := Array.replicate remCount remCopy
              g := g.change (.waitingTriggers (rem ++ g.waitingTriggers))
            return g
        return g

/-- Put these waiting triggers on the stack in the given order (CR 603.3 / 603.3d),
stopping early if a triggered ability pauses on mode or target selection
(CR 603.3c–d) and preserving `ordered := true` on any remaining triggers in the
ordered batch. -/
def putTriggerBatch (g : Game) (wts : Array WaitingTrigger) : Game :=
  if wts.isEmpty then g
  else
    Id.run do
      let mut g := g
      for i in [0:wts.size] do
        if let some wt := wts[i]? then
          g := g.removeWaitingTrigger wt
          let beforeSize := g.waitingTriggers.size
          g := g.putWaitingTrigger wt wt.pattern
          if g.pending != .none then
            let rem := wts.extract (i + 1) wts.size
            if !rem.isEmpty then
              let prependedCount := g.waitingTriggers.size - beforeSize
              let prepended := g.waitingTriggers.extract 0 prependedCount
              g := g.change (.waitingTriggers (g.waitingTriggers.extract prependedCount g.waitingTriggers.size))
              for r in rem do
                g := g.removeWaitingTrigger r
              let orderedRem := rem.map ({ · with ordered := true })
              g := g.change (.waitingTriggers (prepended ++ orderedRem ++ g.waitingTriggers))
            return g
      return g.promptTriggerTargetsIfNeeded

/-- Start scrying `n` as a keyword action (CR 701.22).
Scry 0 is skipped and does not trigger “whenever you scry” (CR 701.22b).
Active `StaticReplacementSpec.modifyScry` replacements (e.g. Kenessos, Priest of Thassa)
increase positive scry counts before looking at cards (CR 614.1a / 701.22b). -/
def beginScry (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.withContinuationFrame fun g =>
    if !g.stillInGame p then g
    else
      let scryBonus : Nat :=
        if n == 0 then 0
        else
          g.battlefieldAndEmblems.foldl (fun acc src =>
            let srcCtrl := (g.controllerOf src).getD src.owner
            let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
            (g.staticAbilities src).foldl (fun acc ab =>
              match ab with
              | .replacement cond? sp =>
                if cond?.all (EvalExpr.evalCondition g env) then
                  sp.flatten.foldl (fun a s =>
                    match s with
                    | .modifyScry who add =>
                      if EvalExpr.matchesPlayerFilter g env who p then a + add else a
                    | _ => a) acc
                else acc
              | _ => acc) acc) 0
      let effN := n + scryBonus
      match g.findPlayer? p with
      | none => g
      | some pl =>
        let count := min effN pl.library.size
        if effN == 0 then
          g.logMsg s!"{pl.name} scries {effN} (no cards to look at)"
        else if count == 0 then
          let happened :=
            GameEvent.looked g.turnNumber p 0 false effN (cause := some (g.resolvingOrRuleCause p))
          let g := g.record happened
          g.logMsg s!"{pl.name} scries {effN} (no cards to look at)"
        else
          (g.changes #[.pending (.scry p count effN), .surveilReturnMvAtMost none]).logMsg s!"{pl.name} scries {effN}"

/-- Scry `scryN`, then draw `drawN`. An empty library draws immediately.
The draw waits on `pendingDrawAfterScry` while the scry choice is open. -/
def scryThenDraw (g : Game) (p : PlayerId) (scryN drawN : Nat) : Game :=
  g.withContinuationFrame fun g =>
    let g := g.change (.pendingDrawAfterScry (some (p, drawN)))
    let g := g.beginScry p scryN
    if g.pendingDrawAfterScry.isSome &&
        (match g.pending with | .scry .. => false | _ => true) then
      let g := g.change (.pendingDrawAfterScry none)
      g.draw p drawN
    else g

end Game
end Mtg.Engine
