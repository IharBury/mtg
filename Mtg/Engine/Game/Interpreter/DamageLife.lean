import Mtg.Engine.Game.Interpreter.Common

/-!
# Interpreter Action Families 4, 5 & 7: `damage`, `life`, and `turn`

Pause-safe damage batches and fighting, life changes, and turn/combat-phase
ending (CR 725.2).
-/

namespace Mtg.Engine
namespace Game

/-! ### Action Family 4: `damage` -/

/-- Unified pause-safe damage batch runner backing `InterpCont.afterDamageBatch`
(replaces separate permanent, divided, mixed, and targeted-damage loops). -/
def dealDamageBatchStep (g : Game) (ctx : InterpCtx)
    (remaining : Array (Option Nat × Target × Nat)) (srcName : String)
    (srcSnap? : Option EventObject) (startEventIdx : Nat) (cause : EventCause)
    (oppOnlyCtrl? : Option PlayerId := none)
    (logIllegalSlot : Bool := false)
    (trackExcess : Bool := false) (accumExcess : Nat := 0)
    (pendingExcess? : Option (ObjectId × Nat × Nat) := none) : Game × Nat × Bool := Id.run do
  if g.sbaPaused then
    let g := g.chainTask (.interp {
      ctx, queue := #[],
      stack := #[.afterDamageBatch remaining srcName srcSnap? startEventIdx cause
        oppOnlyCtrl? logIllegalSlot trackExcess accumExcess pendingExcess?] })
    return (g, accumExcess, true)
  let mut g := g
  let mut ex := accumExcess
  if trackExcess then
    if let some (oid, lethal, pIdx) := pendingExcess? then
      let dealt := g.damageDealtToPermanentSince oid pIdx
      ex := ex + (dealt - lethal)
  let srcObj? :=
    (srcSnap?.map g.damageSourceFromSnapshot).orElse fun _ =>
      (g.resolvingSpell.bind g.damageSourceById?).orElse (fun _ => ctx.sourceId.bind g.damageSourceById?)
  let stackSelf := g.resolvingAbility.orElse (fun _ => g.resolvingSpell)
  let srcHasDeathtouch : Bool :=
    match srcSnap?.bind (fun eo => eo.id.bind g.findLiveSourceObject?) with
    | some liveSrc => g.hasDeathtouch liveSrc
    | none => srcSnap?.any (·.hasDeathtouch)
  for i in [0:remaining.size] do
    let (slotIdx?, r, n) := remaining[i]!
    if n > 0 then
      let legal : Bool :=
        match slotIdx? with
        | none => true
        | some si =>
          if logIllegalSlot then g.targetLegalAt ctx.controller ctx.targetSpec si r ctx.sourceId
          else
            match ctx.targetSpec.slots[si]? with
            | some slot => (g.legalTargetsForSlot ctx.controller slot ctx.sourceId stackSelf).contains r
            | none => true
      if !legal then
        if logIllegalSlot then g := g.illegalAbilityTarget r
      else
        let mut curPendingExcess? : Option (ObjectId × Nat × Nat) := none
        match r with
        | .permanent oid =>
          if let some o := g.findObject? oid then
            let ok :=
              o.isOnBattlefield &&
                match oppOnlyCtrl? with
                | none => true
                | some c =>
                  (g.isCreature o || g.isPlaneswalker o) &&
                    (g.controllerOf o).any (g.isLivingOpponentOf c)
            if ok then
              let lethal := if trackExcess then g.lethalDamageThreshold o (deathtouch := srcHasDeathtouch) else 0
              let pIdx := g.events.size
              g := g.dealDamageFrom srcName o (Int.ofNat n)
                (source := srcObj?) (sourceSnap := srcSnap?) (cause := some cause)
                (suppressLifelink := true)
              if g.sbaPaused then
                curPendingExcess? := if trackExcess then some (oid, lethal, pIdx) else none
              else if trackExcess then
                let dealt := g.damageDealtToPermanentSince oid pIdx
                ex := ex + (dealt - lethal)
        | .player pid =>
          if g.stillInGame pid then
            g := g.dealDamageToPlayer pid n (source := srcObj?) (sourceSnap := srcSnap?)
              (cause := some cause) (suppressLifelink := true)
        | .card _ => pure ()
        if g.sbaPaused then
          let rem := remaining.extract (i + 1) remaining.size
          g := g.chainTask (.interp {
            ctx, queue := #[],
            stack := #[.afterDamageBatch rem srcName srcSnap? startEventIdx cause
              oppOnlyCtrl? logIllegalSlot trackExcess ex curPendingExcess?] })
          return (g, ex, true)
  g := g.applyAggregatedLifelinkSince startEventIdx (cause := some cause)
  return (g, ex, false)

def execDamage (g : Game) (ctx : InterpCtx) (op : DamageOp) : Game × Option StepOutcome :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  match op with
  | .deal srcExpr recExpr amtExpr flags =>
    let rawAmt := (EvalExpr.evalValue g env amtExpr).toNat
    let amt :=
      if rawAmt == 0 &&
          (amtExpr == .objectStat .manaValue .triggerSubject ||
            amtExpr == .objectStat .power .triggerSubject) &&
          (EvalExpr.evalObjects g env .triggerSubject).isEmpty then
        (ctx.lastKnownPower.getD 0).toNat
      else rawAmt
    if amt == 0 then (g, none)
    else
      let srcView? : Option ObjectView :=
        match (EvalExpr.evalObjects g env srcExpr)[0]? with
        | some v => some v
        | none =>
          if srcExpr == .attachedHost then
            (EvalExpr.evalObjects g env .triggerSubject)[0]?
          else none
      let srcObj? : Option GameObject :=
        match srcView? with
        | some (.live o) => some o
        | some (.lki eo) => eo.id.bind g.damageSourceById?
        | none => ctx.sourceId.bind g.damageSourceById?
      let srcSnap? : Option EventObject :=
        match srcView? with
        | some (.live o) => some (g.snapshotDamageSource o)
        | some (.lki eo) => some eo
        | none => srcObj?.map g.snapshotDamageSource
      let srcName := (srcObj?.map g.name).orElse (fun _ => srcSnap?.map (·.name)) |>.getD "The source"
      let blockingSelfNeedsSource :=
        match recExpr with
        | .objects (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])) => true
        | _ => false
      if blockingSelfNeedsSource && !(ctx.sourceId.bind g.findObject?).any (·.isOnBattlefield) then
        (g.logMsg "The triggered ability's source is no longer in play", none)
      else
      let recipients : Array Target :=
        match recExpr with
        | .objects oe => (resolveLiveObjects g env oe).filter (·.isOnBattlefield) |>.map (fun o => .permanent o.id)
        | .players pe => (EvalExpr.evalPlayer g env pe).map Target.player
        | .targetSlot slot => env.targetSlots[slot]?.getD #[]
        | .both oe pe =>
          ((resolveLiveObjects g env oe).filter (·.isOnBattlefield) |>.map (fun o => .permanent o.id)) ++
            ((EvalExpr.evalPlayer g env pe).map Target.player)
        | .allTargets => env.targetSlots.foldl (· ++ ·) #[]
      if recipients.isEmpty then (g, none)
      else if !flags.divided && !flags.trackExcess then
        let allPlayers := recipients.all fun | .player _ => true | _ => false
        let allPerms := recipients.all fun | .permanent _ => true | _ => false
        if allPlayers then
          let pids := recipients.filterMap fun | .player pid => some pid | _ => none
          (g.dealDamageToPlayers pids (Int.ofNat amt)
            (source := srcObj?) (sourceSnap := srcSnap?) (cause := some cause), none)
        else if allPerms then
          let items := recipients.map (none, ·, amt)
          let oppOnlyCtrl? : Option PlayerId :=
            match recExpr with
            | .objects (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .opponent]))
            | .objects (.inZones .battlefield (.all #[.any #[.hasType .creature, .hasType .planeswalker], .controlledBy .opponent])) =>
              some ctx.controller
            | _ => none
          let startIdx := g.events.size
          let g := g.withBatch (some cause) fun g =>
            (dealDamageBatchStep g ctx items srcName srcSnap? startIdx cause
              (oppOnlyCtrl? := oppOnlyCtrl?)).1
          (g, none)
        else
          let indexed : Array (Nat × Target) :=
            match recExpr with
            | .allTargets | .both (.target _) (.target _) =>
              Id.run do
                let mut pairs : Array (Nat × Target) := #[]
                for si in [0:env.targetSlots.size] do
                  for t in env.targetSlots[si]! do
                    pairs := pairs.push (si, t)
                return pairs
            | _ => #[]
          if !indexed.isEmpty && !ctx.targetSpec.slots.isEmpty then
            let startIdx := g.events.size
            let items := indexed.map fun (si, t) => (some si, t, amt)
            let g := g.withBatch (some cause) fun g =>
              (dealDamageBatchStep g ctx items srcName srcSnap? startIdx cause
                (logIllegalSlot := true)).1
            (g, none)
          else
            let (g, batchCause) :=
              if ctx.oneShotEffectId.raw != 0 then (g, cause)
              else g.allocDelayedCause (some ctx.controller) ctx.sourceId
            let startIdx := g.events.size
            let items := recipients.map (none, ·, amt)
            let g := g.withBatch (some batchCause) fun g =>
              (dealDamageBatchStep g ctx items srcName srcSnap? startIdx batchCause).1
            (g, none)
      else if g.sbaPaused then
        (g.chainTask (.interp {
          ctx, queue := #[.damage op], stack := #[] }), none)
      else
        let startIdx := g.events.size
        let div := g.resolvingDivision
        let withSlots := flags.divided && !flags.trackExcess
        let items : Array (Option Nat × Target × Nat) := Id.run do
          let mut out : Array (Option Nat × Target × Nat) := #[]
          let slotFor (i : Nat) : Option Nat :=
            if withSlots then
              some (if ctx.targetSpec.slots.size <= 1 then 0 else min i (ctx.targetSpec.slots.size - 1))
            else none
          if flags.divided && !ctx.targets.isEmpty then
            for i in [0:ctx.targets.size] do
              let r := ctx.targets[i]!
              if recipients.contains r then
                let n := if i < div.size then div[i]! else amt
                out := out.push (slotFor i, r, n)
          else
            for i in [0:recipients.size] do
              let r := recipients[i]!
              let n := if flags.divided && i < div.size then div[i]! else amt
              out := out.push (slotFor i, r, n)
          return out
        let (g, (totalExcess, pausedInLoop)) := g.withBatchReturn (some cause) fun g =>
          let (g', ex, paused) :=
            dealDamageBatchStep g ctx items srcName srcSnap? startIdx cause
              (trackExcess := flags.trackExcess)
          (g', (ex, paused))
        if flags.trackExcess && !pausedInLoop then
          (g, some { excessDamage := totalExcess })
        else (g, none)
  | .fight aExpr bExpr oneWay =>
    match (resolveLiveObjects g env aExpr)[0]?, (resolveLiveObjects g env bExpr)[0]? with
    | some a, some b =>
      if a.isOnBattlefield && g.isCreature a && b.isOnBattlefield && g.isCreature b then
        if oneWay then
          let pw := (g.power a).toNat
          if pw == 0 then (g, none)
          else (g.dealDamageFrom (g.name a) b (Int.ofNat pw) (source := some a) (cause := some cause), none)
        else
          (g.fightCreatures a b (cause := some cause), none)
      else if !oneWay && a.isOnBattlefield && g.isCreature a then
        (g.logMsg s!"{g.name a} has nothing to fight", none)
      else (g, none)
    | some a, none =>
      if !oneWay && a.isOnBattlefield && g.isCreature a then
        (g.logMsg s!"{g.name a} has nothing to fight", none)
      else (g, none)
    | _, _ => (g, none)

/-! ### Action Family 5: `life` -/

def execLife (g : Game) (ctx : InterpCtx) (op : LifeOp) : Game :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  match op with
  | .gain whoExpr amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    if n == 0 then g
    else (EvalExpr.evalPlayer g env whoExpr).foldl (fun g p => g.gainLife p n (cause := some cause)) g
  | .lose whoExpr amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    if n == 0 then
      match amtExpr with
      | .aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal s), .attachedTo .this])) =>
        if s == .equipment then g.logMsg s!"{g.effectSourceName ctx.sourceId} isn't equipped" else g
      | _ => g
    else (EvalExpr.evalPlayer g env whoExpr).foldl (fun g p => g.loseLife p n (cause := some cause)) g
  | .set whoExpr amtExpr =>
    let targetLife := EvalExpr.evalValue g env amtExpr
    (EvalExpr.evalPlayer g env whoExpr).foldl (fun g p =>
      g.setLife p targetLife s!"{(g.player p).name}'s life total becomes {targetLife}" (cause := some cause)) g

/-! ### Action Family 7: `turn` -/

/-- Continue ending the combat phase per CR 725.2b–d, resuming after any
`.chooseReplacement` paused during stack exile (725.2b) or state-based actions
(725.2c). Triggered abilities waiting before CR 725.2 began were already cleared
by the caller (CR 725.2a); abilities that trigger during 725.2b–d remain in
`waitingTriggers` to go on the stack in the next phase (CR 725.2f). -/
def endCombatPhaseContinue (g : Game) (remainingStackIds : Array ObjectId)
    (actor : PlayerId) (cause : EventCause) (sbaDone : Bool) : Game := Id.run do
  let mut g := g
  if !sbaDone then
    -- CR 725.2b: exile every object on the stack (including the resolving spell);
    -- non-card objects cease to exist.
    for i in [:remainingStackIds.size] do
      let sid := remainingStackIds[i]!
      match g.findObject? sid with
      | none => pure ()
      | some so =>
        if so.zone == .stack then
          if so.isCopy || so.abilityEffect.isSome || so.triggeredAbility.isSome then
            if g.stack.any (·.objectId == sid) then
              g := g.change (.removeStackEntry sid)
            g := g.ceaseToExist sid (cause := some cause)
          else
            g := (g.move sid .exile none (verb := some .exile) (actor := some actor)
              (cause := some cause)).1
            if let .chooseReplacement .. := g.pending then
              let rest := remainingStackIds.extract (i + 1) remainingStackIds.size
              return g.chainWork
                (.finishPostStep (.finishEndCombatPhase rest actor cause false))
    -- CR 725.2c: check state-based actions while creatures/planeswalkers are still
    -- in combat and "until end of combat" effects are still active.
    g := g.checkSBA
    if g.over then
      return g
    if let .chooseReplacement .. := g.pending then
      return g.chainWork
        (.finishPostStep (.finishEndCombatPhase #[] actor cause false))
  -- CR 725.2d: remove all creatures and planeswalkers from combat, expire
  -- "until end of combat" effects, empty mana pools, and skip straight to the
  -- next phase (an extra combat if queued, otherwise postcombat main).
  g := g.battlefield.foldl (fun acc o => acc.removeFromCombat o (cause := some cause)) g
  g := g.activeEffects.foldl (fun acc (eid, e) =>
    match e.duration with
    | .untilEndOfCombat => acc.expireEffectById eid (cause := some cause)
    | _ => acc) g
  g := g.emptyManaPools
  let nextStep : Step :=
    if g.additionalCombatPhases > 0 then .beginningOfCombat else .postcombatMain
  g := g.record (GameEvent.stepEnded g.turnNumber g.step (cause := some cause))
  g := g.record (GameEvent.phaseEnded g.turnNumber .combat (cause := some cause))
  g := g.record (GameEvent.phaseBegan g.turnNumber nextStep.phase (cause := some cause))
  g := g.record (GameEvent.stepped g.turnNumber nextStep g.activePlayer)
  g := g.changes #[.consecutivePasses 0, .blockersQueue #[]]
  return g.logMsg "The combat phase ends (CR 725.2)"

def execTurn (g : Game) (ctx : InterpCtx) (op : TurnOp) : Game :=
  let env := interpEnv g ctx
  match op with
  | .extraTurn whoExpr rule? =>
    let pids := EvalExpr.evalPlayer g env whoExpr
    let (g, cause) :=
      if ctx.oneShotEffectId.raw != 0 then (g, interpCause g ctx)
      else g.allocDelayedCause (some ctx.controller) ctx.sourceId
    pids.foldl (fun g p =>
      if !g.stillInGame p then g
      else
        let teamSeats := (g.teamMembers p).filter g.stillInGame
        let firstSeat := teamSeats[0]?.getD p
        let whoVerb :=
          if teamSeats.size ≤ 1 then s!"{(g.player p).name} takes"
          else s!"{g.formatPlayerNames teamSeats} take"
        let g := g.record (GameEvent.extraTurnAdded g.turnNumber firstSeat (rule? := rule?) (cause := cause))
        let suffix :=
          match rule? with
          | some (.player (.forbidAbilityActivation _ .powerUp)) =>
            ". During that turn, power-up abilities can't be activated."
          | _ => ""
        g.logMsg s!"{whoVerb} an extra turn after this one{suffix}") g
  | .extraPhase .combat afterCurrent afterPhase? followedByMain untapAttackedAtStart =>
    let cause := interpCause g ctx
    let isMain := g.step == .precombatMain || g.step == .postcombatMain
    match afterPhase? with
    | some ph =>
      let g := g.record (GameEvent.extraPhaseAdded g.turnNumber .combat (.after ph)
        (followedByMain := followedByMain) (untapAttackedAtStart := untapAttackedAtStart) (cause := cause))
      g.logMsg "After the first postcombat main phase this turn, there is an additional combat phase followed by an additional main phase"
    | none =>
      if afterCurrent && followedByMain && !isMain then g
      else
        let g := g.record (GameEvent.extraPhaseAdded g.turnNumber .combat .current
          (followedByMain := followedByMain) (untapAttackedAtStart := untapAttackedAtStart) (cause := cause))
        if followedByMain then
          g.logMsg "After this main phase, there is an additional combat phase followed by an additional main phase"
        else
          g.logMsg "Attacking creatures untap. After this phase, there is an additional combat phase"
  | .endPhase ph =>
    -- CR 725.2g: attempting to end the combat phase outside a combat phase does nothing.
    if ph != .combat || g.step.phase != .combat then g
    else
      let cause := interpCause g ctx
      -- CR 725.2a: triggered abilities that triggered before this process began
      -- and haven't been put onto the stack yet cease to exist.
      let g := g.change (.waitingTriggers #[])
      let stackIds := g.stack.reverse.map (·.objectId)
      g.endCombatPhaseContinue stackIds ctx.controller cause false
  | .extraPhase _ _ _ _ _ | .extraStep _ _ => g

end Game
end Mtg.Engine
