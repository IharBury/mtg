import Mtg.Engine.Game.Damage
import Mtg.Engine.Game.Interpreter.Common
import Mtg.Engine.Game.ResolutionHelpers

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
    if let some (slotIdx?, r, n) := remaining[i]? then
      if n > 0 then
        let legal : Bool :=
          match slotIdx? with
          | none => true
          | some si =>
            match ctx.targetSpec.slots[si]? with
            | some slot =>
              (g.legalTargetsForSlot ctx.controller slot ctx.sourceId stackSelf ctx.targetSlots).contains r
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

private def predMentionsThatPlayer : ObjectPred → Bool
  | .controlledBy pf | .ownedBy pf =>
    match pf.pred with
    | .thatPlayer => true
    | _ => false
  | .all ps | .any ps => ps.attach.any fun ⟨p, _⟩ => predMentionsThatPlayer p
  | .not p => predMentionsThatPlayer p
  | _ => false
termination_by p => sizeOf p

private def zoneOwnerMentionsThatPlayer : ZoneOwnerSpec → Bool
  | .matching pf => pf.pred == .thatPlayer
  | .ofPlayer (.matching _ pred) => pred == .thatPlayer
  | .ofPlayer (.triggerPlayer .actor) => true
  | _ => false

private def objExprMentionsThatPlayer : ObjectExpr → Bool
  | .inZones z p => zoneOwnerMentionsThatPlayer z.owner || predMentionsThatPlayer p
  | .filter e p => objExprMentionsThatPlayer e || predMentionsThatPlayer p
  | .union es => es.attach.any fun ⟨e, _⟩ => objExprMentionsThatPlayer e
  | .diff a b => objExprMentionsThatPlayer a || objExprMentionsThatPlayer b
  | .extremum _ _ e => objExprMentionsThatPlayer e
  | _ => false
termination_by e => sizeOf e

private def valExprMentionsThatPlayer : ValueExpr → Bool
  | .aggregate _ _ e | .basicLandTypeCount e | .cardTypeCount e
  | .subtypeCount _ e | .colorCountAmong e | .objectStat _ e
  | .counterCount _ e | .manaSymbols _ e _ | .manaSpent e _ _ _ _ _ | .castCount _ e =>
    objExprMentionsThatPlayer e
  | .playerMetric _ pe =>
    match pe with
    | .matching _ pred => pred == .thatPlayer
    | .triggerPlayer .actor => true
    | _ => false
  | .binary _ a b => valExprMentionsThatPlayer a || valExprMentionsThatPlayer b
  | _ => false
termination_by v => sizeOf v

@[noinline] private def execDamageDividedEvenly (g : Game) (ctx : InterpCtx)
    (recExpr : RecipientExpr) (recipients : Array Target) (amt : Nat)
    (srcName : String) (srcSnap? : Option EventObject) (cause : EventCause) :
    Game × Option StepOutcome :=
  -- CR 608.2b / Fireball Rulings 2416–2418: recalculate floor(amt / legalCount) at resolution.
  let stackSelf := g.resolvingAbility.orElse (fun _ => g.resolvingSpell)
  let slot? :=
    match recExpr with
    | .targetSlot si => ctx.targetSpec.slots[si]?
    | _ => ctx.targetSpec.slots[0]?
  let (g, legalRecs) := recipients.foldl (fun ((g, acc) : Game × Array Target) r =>
    let legal : Bool :=
      match slot? with
      | some slot =>
        (g.legalTargetsForSlot ctx.controller slot ctx.sourceId stackSelf ctx.targetSlots).contains r
      | none =>
        match r with
        | .permanent oid => (g.findObject? oid).any (·.isOnBattlefield)
        | .player pid => g.stillInGame pid
        | .card _ => false
    if legal then (g, acc.push r) else (g.illegalAbilityTarget r, acc)) (g, #[])
  let n := legalRecs.size
  if n == 0 then (g, none)
  else
    let perTarget := amt / n
    if perTarget == 0 then (g, none)
    else
      let startIdx := g.events.size
      let items := legalRecs.map (none, ·, perTarget)
      let g := g.withBatch (some cause) fun g =>
        (dealDamageBatchStep g ctx items srcName srcSnap? startIdx cause).1
      (g, none)

@[noinline] private def execDamageExcessToController (g : Game) (ctx : InterpCtx)
    (recipients : Array Target) (amt : Nat) (srcName : String)
    (srcObj? : Option GameObject) (srcSnap? : Option EventObject) (cause : EventCause) :
    Game × Option StepOutcome :=
  -- CR 120.4a (Ravenous Tyrannosaurus): simultaneously deal lethal damage to each target creature
  -- and any excess damage to that creature's controller (ignoring prevention/indestructible).
  let srcHasDt : Bool :=
    match srcSnap?.bind (fun eo => eo.id.bind g.findLiveSourceObject?) with
    | some liveSrc => g.hasDeathtouch liveSrc
    | none => srcObj?.any g.hasDeathtouch || srcSnap?.any (·.hasDeathtouch)
  let (items, totalExcess) : Array (Option Nat × Target × Nat) × Nat := Id.run do
    let mut out : Array (Option Nat × Target × Nat) := #[]
    let mut excessSum : Nat := 0
    for r in recipients do
      match r with
      | .permanent oid =>
        if let some o := (g.findObject? oid).filter (·.isOnBattlefield) then
          if g.isCreature o then
            let lethal := g.lethalDamageThreshold o (deathtouch := srcHasDt)
            let toCreature := min amt lethal
            let excess := amt - toCreature
            excessSum := excessSum + excess
            if toCreature > 0 then
              out := out.push (none, .permanent oid, toCreature)
            if excess > 0 then
              if let some ctrl := g.controllerOf o then
                out := out.push (none, .player ctrl, excess)
          else
            out := out.push (none, .permanent oid, amt)
      | other =>
        out := out.push (none, other, amt)
    return (out, excessSum)
  if items.isEmpty then (g, some { excessDamage := 0, succeeded := false })
  else
    let startIdx := g.events.size
    let g := g.withBatch (some cause) fun g =>
      (dealDamageBatchStep g ctx items srcName srcSnap? startIdx cause).1
    (g, some { excessDamage := totalExcess, succeeded := totalExcess > 0 })

private def damagedPermOutcome (g : Game) (startIdx : Nat) : Option StepOutcome :=
  if g.pending != .none || g.sbaPaused then none
  else
    let (damagedIds, damagedPlayers) : Array ObjectId × Array PlayerId :=
      (g.events.extract startIdx g.events.size).foldl (fun (acc : Array ObjectId × Array PlayerId) ev =>
        match ev.change with
        | .rules (.damage (.dealt pkts)) =>
          pkts.foldl (fun (oids, pids) pkt =>
            if pkt.amount > 0 then
              match pkt.recipient with
              | .permanent eo | .battle eo =>
                match eo.id with
                | some oid => (if oids.contains oid then oids else oids.push oid, pids)
                | none => (oids, pids)
              | .player pid =>
                (oids, if pids.contains pid then pids else pids.push pid)
            else (oids, pids)) acc
        | _ => acc) (#[], #[])
    some {
      objects := damagedIds
      players := damagedPlayers
      movedCount := damagedIds.size + damagedPlayers.size
      succeeded := !damagedIds.isEmpty || !damagedPlayers.isEmpty
    }

@[noinline] private def execDamageStandard (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (recExpr : RecipientExpr) (recipients : Array Target) (amt : Nat)
    (srcName : String) (srcObj? : Option GameObject) (srcSnap? : Option EventObject)
    (cause : EventCause) : Game × Option StepOutcome :=
  let allPlayers := recipients.all fun | .player _ => true | _ => false
  let allPerms := recipients.all fun | .permanent _ => true | _ => false
  if allPlayers then
    let startIdx := g.events.size
    let pids := recipients.filterMap fun | .player pid => some pid | _ => none
    let g' := g.dealDamageToPlayers pids (Int.ofNat amt)
      (source := srcObj?) (sourceSnap := srcSnap?) (cause := some cause)
    (g', damagedPermOutcome g' startIdx)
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
    (g, damagedPermOutcome g startIdx)
  else
    let indexed : Array (Nat × Target) :=
      match recExpr with
      | .allTargets | .objects .allTargets | .both (.target _) (.target _) =>
        Id.run do
          let mut pairs : Array (Nat × Target) := #[]
          for si in [0:env.targetSlots.size] do
            for t in env.targetSlots[si]?.getD #[] do
              pairs := pairs.push (si, t)
          return pairs
      | _ => #[]
    if !indexed.isEmpty && !ctx.targetSpec.slots.isEmpty then
      let startIdx := g.events.size
      let items := indexed.map fun (si, t) => (some si, t, amt)
      let g := g.withBatch (some cause) fun g =>
        (dealDamageBatchStep g ctx items srcName srcSnap? startIdx cause
          (logIllegalSlot := true)).1
      (g, damagedPermOutcome g startIdx)
    else
      let (g, batchCause) :=
        if ctx.oneShotEffectId.raw != 0 then (g, cause)
        else g.allocDelayedCause (some ctx.controller) ctx.sourceId
      let startIdx := g.events.size
      let items := recipients.map (none, ·, amt)
      let g := g.withBatch (some batchCause) fun g =>
        (dealDamageBatchStep g ctx items srcName srcSnap? startIdx batchCause).1
      (g, damagedPermOutcome g startIdx)

@[noinline] private def execDamageDividedOrTrackExcess (g : Game) (ctx : InterpCtx)
    (op : DamageOp) (recipients : Array Target) (amt : Nat) (flags : DamageFlags)
    (srcName : String) (srcSnap? : Option EventObject) (cause : EventCause) :
    Game × Option StepOutcome :=
  if g.sbaPaused then
    (g.chainTask (.interp { ctx, queue := #[.damage op], stack := #[] }), none)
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
          if let some r := ctx.targets[i]? then
            if recipients.contains r then
              let n :=
                match div[i]? with
                | some d => d
                | none =>
                  if ctx.targets.size > 0 then
                    amt / ctx.targets.size + (if i < amt % ctx.targets.size then 1 else 0)
                  else amt
              out := out.push (slotFor i, r, n)
      else
        for i in [0:recipients.size] do
          if let some r := recipients[i]? then
            let n := if flags.divided then div[i]?.getD amt else amt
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

@[noinline] private def execDamageFight (g : Game) (env : EvalEnv)
    (aExpr bExpr : ObjectExpr) (oneWay useToughness : Bool) (cause : EventCause) :
    Game × Option StepOutcome :=
  match (resolveLiveObjects g env aExpr)[0]?, (resolveLiveObjects g env bExpr)[0]? with
  | some a, some b =>
    if a.isOnBattlefield && g.isCreature a && b.isOnBattlefield && g.isCreature b then
      let lethalB := g.lethalDamageThreshold b (deathtouch := g.hasDeathtouch a)
      let pIdx := g.events.size
      if oneWay then
        let amt := if useToughness then (g.toughness a).toNat else (g.power a).toNat
        if amt == 0 then (g, none)
        else
          let g' := g.dealDamageFrom (g.name a) b (Int.ofNat amt) (source := some a) (cause := some cause)
          let dealt := g'.damageDealtToPermanentSince b.id pIdx
          (g', some { excessDamage := dealt - lethalB, succeeded := true })
      else if useToughness then
        -- The Great Aerie: each creature deals damage equal to its toughness to the other
        -- simultaneously; if either is no longer a creature on the battlefield, neither deals damage.
        let g' := g.withBatch (some cause) fun g0 =>
          if a.id == b.id then
            let selfAmt := 2 * (g0.toughness a).toNat
            g0.dealFightDamage a a (cause := some cause) (amount := some selfAmt)
          else
            let aAmt := (g0.toughness a).toNat
            let bAmt := (g0.toughness b).toNat
            let g1 := g0.dealFightDamage a b (cause := some cause) (amount := some aAmt)
            if g1.sbaPaused then
              g1.chainWork (.dealFightDamage b.id a.id (some cause) (some bAmt))
            else
              match g1.findObject? b.id, g1.findObject? a.id with
              | some b', some a' =>
                if b'.isOnBattlefield && a'.isOnBattlefield && g1.isCreature b' && g1.isCreature a' then
                  g1.dealFightDamage b' a' (cause := some cause) (amount := some bAmt)
                else g1
              | _, _ => g1
        let dealt := g'.damageDealtToPermanentSince b.id pIdx
        (g', some { excessDamage := dealt - lethalB, succeeded := true })
      else
        let g' := g.fightCreatures a b (cause := some cause)
        let dealt := g'.damageDealtToPermanentSince b.id pIdx
        (g', some { excessDamage := dealt - lethalB, succeeded := true })
    else if !oneWay && a.isOnBattlefield && g.isCreature a then
      (g.logMsg s!"{g.name a} has nothing to fight", none)
    else (g, none)
  | some a, none =>
    if !oneWay && a.isOnBattlefield && g.isCreature a then
      (g.logMsg s!"{g.name a} has nothing to fight", none)
    else (g, none)
  | _, _ => (g, none)

/-- CR 701.14 / Ezuri's Predation (ruling 8266): snapshot powers of every chosen
`(aId, bId)` pair simultaneously before dealing any fight damage, then execute
all pairwise fights inside one simultaneous batch. -/
def executePairFightBatch (g : Game) (chosenPairs : Array (ObjectId × ObjectId))
    (cause : EventCause) : Game :=
  let pairs : Array (ObjectId × ObjectId × Nat × Nat) := chosenPairs.filterMap fun (aId, bId) =>
    match g.findObject? aId, g.findObject? bId with
    | some a, some b =>
      if a.isOnBattlefield && g.isCreature a && b.isOnBattlefield && g.isCreature b then
        some (a.id, b.id, (g.power a).toNat, (g.power b).toNat)
      else none
    | _, _ => none
  if pairs.isEmpty then g
  else
    g.withBatch (some cause) fun g => Id.run do
      let mut g := g
      let c := some cause
      for (aId, bId, aPow, bPow) in pairs do
        if g.sbaPaused then
          g := g.chainWork (.dealFightDamage aId bId c (some aPow))
          g := g.chainWork (.dealFightDamage bId aId c (some bPow))
        else
          match g.findObject? aId, g.findObject? bId with
          | some a, some b =>
            if a.isOnBattlefield && g.isCreature a && b.isOnBattlefield && g.isCreature b then
              g := g.dealFightDamage a b (cause := c) (amount := some aPow)
              if g.sbaPaused then
                g := g.chainWork (.dealFightDamage bId aId c (some bPow))
              else
                match g.findObject? bId, g.findObject? aId with
                | some b', some a' =>
                  g := g.dealFightDamage b' a' (cause := c) (amount := some bPow)
                | _, _ => pure ()
          | _, _ => pure ()
      return g

/-- CR 701.14 / Ezuri's Predation (rulings 8266, 8277, 8410): advance sequential pairing
of `remFixed` against `remPool`, prompting `ctrl` whenever ≥ 2 candidates remain and
executing all chosen pairs simultaneously once pairing completes. -/
def advancePairFights (g : Game) (ctrl : PlayerId) (fixedIsA : Bool)
    (remFixed remPool : Array ObjectId) (chosen : Array (ObjectId × ObjectId))
    (cause : EventCause) : Game :=
  let rec go (fixed pool : List ObjectId) (acc : Array (ObjectId × ObjectId)) : Game :=
    match fixed, pool with
    | [], _ | _, [] => executePairFightBatch g acc cause
    | cur :: _, [onlyCand] =>
      let pair := if fixedIsA then (cur, onlyCand) else (onlyCand, cur)
      executePairFightBatch g (acc.push pair) cause
    | cur :: restFixed, _ =>
      let poolArr := pool.toArray
      let curName := (g.findObject? cur).map g.name |>.getD "creature"
      let prompt := s!"choose a creature to fight {curName}"
      g.beginResolutionChoice ctrl
        (.chooseObjects {
          candidates := poolArr
          prompt
          policy := .range 1 1 false
          defaultPick := .first 1
          action := .pairFightNext ctrl fixedIsA cur restFixed.toArray poolArr acc cause
          liveZone? := some .battlefield
        })
        s!"{g.playerName ctrl} chooses which creature fights {curName}"
  go remFixed.toList remPool.toList chosen

@[noinline] private def execDamagePairFights (g : Game) (env : EvalEnv)
    (aExpr bExpr : ObjectExpr) (cause : EventCause) :
    Game × Option StepOutcome :=
  let aIds := ((resolveLiveObjects g env aExpr).filter fun o => o.isOnBattlefield && g.isCreature o).map (·.id)
  let bIds := ((resolveLiveObjects g env bExpr).filter fun o => o.isOnBattlefield && g.isCreature o).map (·.id)
  if aIds.isEmpty || bIds.isEmpty then (g, none)
  else
    let (fixedIsA, remFixed, remPool) :=
      if aIds.size ≤ bIds.size then (true, aIds, bIds)
      else (false, bIds, aIds)
    let g' := advancePairFights g env.controller fixedIsA remFixed remPool #[] cause
    (g', some { succeeded := true })

def execDamage (g : Game) (ctx : InterpCtx) (op : DamageOp) : Game × Option StepOutcome :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  match op with
  | .deal srcExpr recExpr amtExpr flags =>
    let perPlayerAmt :=
      match recExpr with
      | .players _ => valExprMentionsThatPlayer amtExpr
      | _ => false
    let rawAmt := if perPlayerAmt then 1 else (EvalExpr.evalValue g env amtExpr).toNat
    let amt :=
      if !perPlayerAmt && rawAmt == 0 &&
          (amtExpr == .objectStat .manaValue .triggerSubject ||
            amtExpr == .objectStat .power .triggerSubject) &&
          (EvalExpr.evalObjects g env .triggerSubject).isEmpty then
        (ctx.lastKnownPower.getD 0).toNat
      else rawAmt
    let hasLockedDivision := flags.divided && g.resolvingDivision.any (· > 0)
    if !perPlayerAmt && !hasLockedDivision && amt == 0 then (g, none)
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
      else if let .playerOrControlledPlaneswalker pe := recExpr then
        let pids := (EvalExpr.evalPlayer g env pe).filter g.stillInGame
        match pids[0]? with
        | none => (g, none)
        | some pid =>
          let pws : Array Target :=
            g.battlefield.filterMap fun b =>
              if g.controlledBy b pid && g.isPlaneswalker b then some (.permanent b.id) else none
          if pws.isEmpty then
            execDamageStandard g env ctx (.players pe) #[.player pid] amt srcName srcObj? srcSnap? cause
          else
            let cands := #[.player pid] ++ pws
            let g1 := g.beginResolutionChoice ctx.controller
              (.chooseOption (.damageRecipient cands (srcObj?.map (·.id)) srcSnap? amt cause
                s!"choose {g.playerName pid} or a planeswalker they control to be dealt {amt} damage"))
              s!"{g.playerName ctx.controller} chooses {g.playerName pid} or a planeswalker they control"
            (g1, none)
      else if recExpr == .chosenCreatureOrPlayer then
        let cands : Array Target :=
          (g.livingPlayers.map fun pl => Target.player pl.id) ++
          (g.battlefield.filterMap fun b => if g.isCreature b then some (.permanent b.id) else none)
        if cands.isEmpty then (g, none)
        else if cands.size == 1 then
          execDamageStandard g env ctx recExpr cands amt srcName srcObj? srcSnap? cause
        else
          let g1 := g.beginResolutionChoice ctx.controller
            (.chooseOption (.damageRecipient cands (srcObj?.map (·.id)) srcSnap? amt cause
              s!"choose a creature or player to be dealt {amt} damage"))
            s!"{g.playerName ctx.controller} chooses a creature or player"
          (g1, none)
      else
      let recipients : Array Target :=
        match recExpr with
        | .objects .allTargets => env.targetSlots.foldl (· ++ ·) #[]
        | .objects oe => (resolveLiveObjects g env oe).filter (·.isOnBattlefield) |>.map (fun o => .permanent o.id)
        | .players pe => (EvalExpr.evalPlayer g env pe).map Target.player
        | .playerOrControlledPlaneswalker pe => (EvalExpr.evalPlayer g env pe).map Target.player
        | .chosenCreatureOrPlayer => #[]
        | .defendingTargetOf oe =>
          -- CR 506.2 / Raid Bombardment ruling 13839: `"the player or planeswalker ... is attacking"`
          -- excludes battles.
          let atkTgtToRecipient : AttackTarget → Option Target
            | .player pid => some (.player pid)
            | .planeswalker pwId => some (.permanent pwId)
            | .battle _ => none
          let views := EvalExpr.evalObjects g env oe
          let fromViews : Array Target := views.filterMap fun
            | .live o =>
              let atkTgt? :=
                o.status.attackingTarget.orElse fun _ =>
                  if oe == .this then env.sourceSnapshot.bind (·.attackingTarget)
                  else if oe == .triggerSubject then env.triggerSubjectSnapshot.bind (·.attackingTarget)
                  else none
              atkTgt?.bind atkTgtToRecipient
            | .lki eo => eo.attackingTarget.bind atkTgtToRecipient
          if !fromViews.isEmpty then fromViews
          else
            let lkiTgt? : Option AttackTarget :=
              (if oe == .this then env.sourceSnapshot.bind (·.attackingTarget)
               else if oe == .triggerSubject then env.triggerSubjectSnapshot.bind (·.attackingTarget)
               else none).orElse fun _ =>
                let oid? := (views[0]?.bind ObjectView.id?).orElse fun _ =>
                  match oe with
                  | .this => ctx.sourceId
                  | .triggerSubject => ctx.triggerSubjectId
                  | _ => none
                oid?.bind fun oid =>
                  g.events.findSomeRev? fun e =>
                    if e.turn != g.turnNumber then none
                    else match e.change with
                      | .rules (.combat (.attackersDeclared _ decls)) =>
                        (decls.find? fun (eo, _) => eo.id == some oid).map Prod.snd
                      | .rules (.combat (.becameAttacking eo tgt)) =>
                        if eo.id == some oid then some tgt else none
                      | _ => none
            match lkiTgt?.bind atkTgtToRecipient with
            | some tgt => #[tgt]
            | none => #[]
        | .targetSlot slot => env.targetSlots[slot]?.getD #[]
        | .both oe pe =>
          let ps := EvalExpr.evalPlayer g env pe
          let objs : Array Target :=
            if objExprMentionsThatPlayer oe then
              ps.foldl (fun acc pid =>
                let pEnv := { env with
                  triggerPlayers := #[(.actor, pid)] ++ env.triggerPlayers.filter (·.1 != .actor) }
                let pObjs := (resolveLiveObjects g pEnv oe).filter (·.isOnBattlefield) |>.map (fun o => .permanent o.id)
                pObjs.foldl (fun a t => if a.contains t then a else a.push t) acc) #[]
            else
              (resolveLiveObjects g env oe).filter (·.isOnBattlefield) |>.map (fun o => .permanent o.id)
          objs ++ (ps.map Target.player)
        | .allTargets => env.targetSlots.foldl (· ++ ·) #[]
      if recipients.isEmpty then (g, none)
      else if perPlayerAmt then
        let items : Array (Option Nat × Target × Nat) := recipients.filterMap fun
          | .player pid =>
            let pEnv := { env with
              triggerPlayers := #[(.actor, pid)] ++ env.triggerPlayers.filter (·.1 != .actor) }
            let n := (EvalExpr.evalValue g pEnv amtExpr).toNat
            if n > 0 then some (none, .player pid, n) else none
          | _ => none
        if items.isEmpty then (g, none)
        else
          let startIdx := g.events.size
          let g := g.withBatch (some cause) fun g =>
            (dealDamageBatchStep g ctx items srcName srcSnap? startIdx cause).1
          (g, none)
      else if flags.dividedEvenly then
        execDamageDividedEvenly g ctx recExpr recipients amt srcName srcSnap? cause
      else if flags.excessToController && !flags.divided && !flags.dividedEvenly then
        execDamageExcessToController g ctx recipients amt srcName srcObj? srcSnap? cause
      else if !flags.divided && !flags.trackExcess then
        execDamageStandard g env ctx recExpr recipients amt srcName srcObj? srcSnap? cause
      else
        execDamageDividedOrTrackExcess g ctx op recipients amt flags srcName srcSnap? cause
  | .dealConditional srcExpr branches =>
    if g.sbaPaused then
      (g.chainTask (.interp { ctx, queue := #[.damage op], stack := #[] }), none)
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
      -- Evaluate every branch's condition, recipients, and damage amount up front before
      -- dealing any damage so characteristics (e.g. flying on Firespout) are snapshotted once
      -- and all applicable damage runs inside a single simultaneous batch (CR 120.4).
      let merged : Array (Target × Nat) := Id.run do
        let mut acc : Array (Target × Nat) := #[]
        for (cond, recExpr, amtExpr) in branches do
          if EvalExpr.evalCondition g env cond then
            let amt := (EvalExpr.evalValue g env amtExpr).toNat
            if amt > 0 then
              let recs : Array Target :=
                match recExpr with
                | .objects .allTargets => env.targetSlots.foldl (· ++ ·) #[]
                | .objects oe => (resolveLiveObjects g env oe).filter (·.isOnBattlefield) |>.map (fun o => .permanent o.id)
                | .players pe | .playerOrControlledPlaneswalker pe => (EvalExpr.evalPlayer g env pe).map Target.player
                | .targetSlot slot => env.targetSlots[slot]?.getD #[]
                | .allTargets => env.targetSlots.foldl (· ++ ·) #[]
                | .both oe pe =>
                  let objs := (resolveLiveObjects g env oe).filter (·.isOnBattlefield) |>.map (fun o => .permanent o.id)
                  objs ++ ((EvalExpr.evalPlayer g env pe).map Target.player)
                | .defendingTargetOf _ | .chosenCreatureOrPlayer => #[]
              for r in recs do
                match acc.findIdx? (fun (t, _) => t == r) with
                | some idx =>
                  if hIdx : idx < acc.size then
                    let (t, prev) := acc[idx]'hIdx
                    acc := acc.set idx (t, prev + amt) hIdx
                | none =>
                  acc := acc.push (r, amt)
        return acc
      if merged.isEmpty then (g, none)
      else
        let (g, batchCause) :=
          if ctx.oneShotEffectId.raw != 0 then (g, cause)
          else g.allocDelayedCause (some ctx.controller) ctx.sourceId
        let startIdx := g.events.size
        let items := merged.map fun (t, n) => (none, t, n)
        let g := g.withBatch (some batchCause) fun g =>
          (dealDamageBatchStep g ctx items srcName srcSnap? startIdx batchCause).1
        (g, damagedPermOutcome g startIdx)
  | .fight aExpr bExpr oneWay useToughness =>
    execDamageFight g env aExpr bExpr oneWay useToughness cause
  | .pairFights aExpr bExpr =>
    execDamagePairFights g env aExpr bExpr cause
  | .eachDealsPowerTo sourcesExpr recExpr =>
    let srcs := (resolveLiveObjects g env sourcesExpr).filter (·.isOnBattlefield)
    let recs : Array Target :=
      match recExpr with
      | .objects oe => (resolveLiveObjects g env oe).filter (·.isOnBattlefield) |>.map (fun o => .permanent o.id)
      | .players pe | .playerOrControlledPlaneswalker pe => (EvalExpr.evalPlayer g env pe).map Target.player
      | .targetSlot slot => env.targetSlots[slot]?.getD #[]
      | .allTargets => env.targetSlots.foldl (· ++ ·) #[]
      | .both oe pe =>
        let objs := (resolveLiveObjects g env oe).filter (·.isOnBattlefield) |>.map (fun o => .permanent o.id)
        objs ++ ((EvalExpr.evalPlayer g env pe).map Target.player)
      | .defendingTargetOf _ | .chosenCreatureOrPlayer => #[]
    if srcs.isEmpty || recs.isEmpty then (g, none)
    else
      let (g, batchCause) :=
        if ctx.oneShotEffectId.raw != 0 then (g, cause)
        else g.allocDelayedCause (some ctx.controller) ctx.sourceId
      let startIdx := g.events.size
      let srcData := srcs.map fun s => (s, g.snapshotDamageSource s, (g.power s).toNat)
      let g := g.withBatch (some batchCause) fun g =>
        srcData.foldl (fun acc (s, sSnap, amt) =>
          if amt == 0 then acc
          else
            let hasDt := acc.hasDeathtouch s
            let hasLl := acc.hasLifelink s
            let llCtrl? := if hasLl then acc.lifelinkControllerOf (some s.id) (some sSnap) else none
            let evStart := acc.events.size
            let acc := recs.foldl (fun g0 tgt =>
              match tgt with
              | .permanent tid =>
                match g0.findObject? tid with
                | some tObj =>
                  if tObj.isOnBattlefield then
                    g0.markDamageOn tObj (Int.ofNat amt) s!"{g0.name s} deals {amt} damage to {g0.name tObj}"
                      (deathtouch := hasDt) (source := some sSnap) (sourceObj := some s) (cause := some batchCause)
                  else g0
                | none => g0
              | .player pid =>
                g0.dealDamageToPlayer pid (Int.ofNat amt) (source := some s) (sourceSnap := some sSnap)
                  (cause := some batchCause) (suppressLifelink := true)
              | .card _ => g0) acc
            match llCtrl? with
            | some c =>
              let dealt := acc.dealtDamageAmountSince evStart (combat := false) (srcId? := some s.id)
              if dealt > 0 then acc.gainLife c dealt (cause := some batchCause) else acc
            | none => acc) g
      (g, damagedPermOutcome g startIdx)
  | .dealDividedAtResolution srcExpr chooserExpr recipientsExpr amountExpr =>
    let srcObj? := (resolveLiveObjects g env srcExpr).find? (·.isOnBattlefield)
    let chooser? := (EvalExpr.evalPlayer g env chooserExpr).find? g.stillInGame
    let cands := (resolveLiveObjects g env recipientsExpr).filter (·.isOnBattlefield)
    let amt := (EvalExpr.evalValue g env amountExpr).toNat
    match srcObj?, chooser? with
    | some srcObj, some chooser =>
      if amt == 0 || cands.isEmpty then (g, none)
      else
        let srcSnap := g.snapshotDamageSource srcObj
        let g := g.beginResolutionChoice chooser
          (.chooseOption (.divideDamageAtResolution srcObj.id (some srcSnap) amt (cands.map (·.id)) #[] cause))
          s!"{g.playerName chooser} divides {amt} damage from {g.name srcObj} among the chosen creatures"
        (g, none)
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
    -- Reanimate ruling 155: when losing life equal to the mana value of a creature
    -- just put onto the battlefield from a graveyard (e.g. a Clone that copied a
    -- different creature), use the card's mana value in the graveyard (X = 0).
    let reanimateGyMv? : Option Nat :=
      match amtExpr with
      | .objectStat .manaValue (.stepObjects v) =>
        match env.stepEnv.find? (·.1 == v) with
        | some (_, out) =>
          match out.objects[0]? with
          | some oid =>
            g.events.findSomeRev? fun e =>
              match e.change with
              | .rules (.zone (.moved before after (.graveyard _) .battlefield ..)) =>
                if after.id == some oid then some before.manaValue else none
              | _ => none
          | none => none
        | none => none
      | _ => none
    match amtExpr with
    | .binary op (.playerMetric .life w2) (.const d) =>
      if w2 == whoExpr && (op == .divCeil || op == .divFloor) then
        -- CR 608.2h / OTC rulings 10902, 10923: "Each player loses half / a third of their life,
        -- rounded up/down" computes each living player's life loss from their own life total.
        (EvalExpr.evalPlayer g env whoExpr).foldl (fun g p =>
          match g.findPlayer? p with
          | some pl =>
            let loss := (op.eval pl.life d).toNat
            if loss == 0 then g else g.loseLife p loss (cause := some cause)
          | none => g) g
      else
        let n := reanimateGyMv?.getD (EvalExpr.evalValue g env amtExpr).toNat
        if n == 0 then g
        else (EvalExpr.evalPlayer g env whoExpr).foldl (fun g p => g.loseLife p n (cause := some cause)) g
    | _ =>
      let n := reanimateGyMv?.getD (EvalExpr.evalValue g env amtExpr).toNat
      if n == 0 then
        match amtExpr with
        | .aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal s), .attachedTo .this])) =>
          if s == .equipment then g.logMsg s!"{g.effectSourceName ctx.sourceId} isn't equipped" else g
        | _ => g
      else (EvalExpr.evalPlayer g env whoExpr).foldl (fun g p => g.loseLife p n (cause := some cause)) g
  | .set whoExpr amtExpr =>
    let targetLife := EvalExpr.evalValue g env amtExpr
    (EvalExpr.evalPlayer g env whoExpr).foldl (fun g p =>
      g.setLife p targetLife s!"{g.playerName p}'s life total becomes {targetLife}" (cause := some cause)) g
  | .exchangeWithToughness whoExpr objExpr =>
    -- CR 701.12g / 701.12a / CR 119.7–119.8 (`Tree of Perdition`): both the player and the
    -- creature on the battlefield must exist, and the player's life total must be able to
    -- become the creature's toughness (not blocked by life-total-can't-change, can't-gain-life
    -- when oldT > oldLife per 119.7, or can't-lose-life when oldT < oldLife per 119.8);
    -- if either half cannot be completed, the entire exchange does not happen (CR 701.12a).
    match (EvalExpr.evalPlayer g env whoExpr).find? g.stillInGame,
          (resolveLiveObjects g env objExpr).find? (fun o => o.isOnBattlefield && g.isCreature o) with
    | some p, some o =>
      match g.findPlayer? p with
      | none => g
      | some pl =>
        let oldLife := pl.life
        let oldT := g.toughness o
        let blocked :=
          (g.playerLifeTotalCantChange p && oldT != oldLife) ||
          (oldT > oldLife && g.playerCantGainLife p) ||
          (oldT < oldLife && g.playerCantLoseLife p)
        if blocked then
          g.logMsg s!"{g.playerName p}'s life total can't be exchanged with {g.name o}'s toughness (CR 701.12g / 119.7–119.8)"
        else
          let g := g.createEffect (.layered (.objects #[o.id]) (.toughnessSet oldLife) .indefinite)
            (cause := some cause)
          let g := g.logMsg s!"{g.name o}'s base toughness becomes {oldLife}"
          g.setLife p oldT s!"{g.playerName p}'s life total becomes {oldT}" (cause := some cause)
    | _, _ => g
  | .exchangePlayers aExpr bExpr =>
    -- CR 701.12a, c / CR 119.7–119.8 (`Mister Negative`): both players must be distinct living
    -- players and each must be able to gain/lose the required life difference; if either
    -- player cannot complete their half, the entire exchange does not happen.
    match (EvalExpr.evalPlayer g env aExpr).find? g.stillInGame,
          (EvalExpr.evalPlayer g env bExpr).find? g.stillInGame with
    | some pa, some pb =>
      if pa == pb then g
      else
        match g.findPlayer? pa, g.findPlayer? pb with
        | some plA, some plB =>
          let lifeA := plA.life
          let lifeB := plB.life
          let blockedA :=
            (g.playerLifeTotalCantChange pa && lifeB != lifeA) ||
            (lifeB > lifeA && g.playerCantGainLife pa) ||
            (lifeB < lifeA && g.playerCantLoseLife pa)
          let blockedB :=
            (g.playerLifeTotalCantChange pb && lifeA != lifeB) ||
            (lifeA > lifeB && g.playerCantGainLife pb) ||
            (lifeA < lifeB && g.playerCantLoseLife pb)
          if blockedA || blockedB then
            g.logMsg s!"{plA.name} and {plB.name} can't exchange life totals (CR 701.12a, c / 119.7–119.8)"
          else if lifeA == lifeB then
            g.logMsg s!"{plA.name} and {plB.name} exchange life totals ({lifeA})"
          else
            g.withBatch (some cause) fun g =>
              let g := g.setLife pa lifeB s!"{plA.name}'s life total becomes {lifeB}" (cause := some cause)
              g.setLife pb lifeA s!"{plB.name}'s life total becomes {lifeA}" (cause := some cause)
        | _, _ => g
    | _, _ => g
  | .redistribute =>
    -- CR 119.5 / Gatherer rulings 9104, 9193, 9216 (You Live Only Because I Will It):
    -- interactively assign a permutation of living players'/teams' life totals (any subset of
    -- affected players or teams may swap or cycle totals; unaffected players keep their own total,
    -- each shared-life team is redistributed as a single life total, and each affected player/team
    -- gains or loses the difference with replacement effects and triggers applying).
    let living := g.players.foldl (fun acc pl =>
      if !g.stillInGame pl.id then acc
      else if acc.any (fun q => g.areTeammates q.id pl.id) then acc
      else acc.push pl) #[]
    if h2 : 2 ≤ living.size then
      if !g.stillInGame ctx.controller then g
      else
        let available := living.map (fun pl => (pl.id, pl.life))
        let targets := living.map (·.id)
        let firstTgt := targets[0]'(by simp [targets]; omega)
        let restTgts := targets.extract 1 targets.size
        g.beginResolutionChoice ctx.controller
          (.chooseOption (.redistributeLife firstTgt available restTgts #[] cause))
          s!"{g.playerName ctx.controller} chooses which life total {g.playerName firstTgt} gets"
    else g

/-! ### Action Family 7: `turn` -/

private def endCombatPhaseAfterPhaseBegin (g : Game) (actor : PlayerId)
    (cause : EventCause) (nextStep : Step) : Game :=
  if g.over then g
  else if g.sbaPaused then
    g.chainWork (.finishPostStep (.finishEndCombatPhase #[] actor cause (.afterPhaseBegin nextStep)))
  else
    let stepBeginPred (_ : EffectId) (d : EffectDuration) : Bool :=
      match d with
      | .untilStepOrPhase (.step s) => s == nextStep
      | .untilLeaveHandOrNonUpkeep _ => nextStep != .upkeep
      | _ => false
    let hasStepBeginExpiry :=
      g.activeEffects.any (fun (eid, e) => stepBeginPred eid e.duration)
    let beginStep (g : Game) : Game :=
      let g := g.record (GameEvent.stepped g.turnNumber nextStep g.activePlayer)
      let g := g.changes #[.consecutivePasses 0, .blockersQueue #[]]
      let g := g.logMsg "The combat phase ends (CR 725.2)"
      g.expireEffectsByDuration stepBeginPred
        (some (.turnBased .expireAtStepBegin))
    if hasStepBeginExpiry then g.withBatch none beginStep else beginStep g

private def endCombatPhaseAfterCombatExpiry (g : Game) (actor : PlayerId)
    (cause : EventCause) : Game :=
  if g.over then g
  else if g.sbaPaused then
    g.chainWork (.finishPostStep (.finishEndCombatPhase #[] actor cause .afterCombatExpiry))
  else
    let g := g.emptyManaPools (endingCombat := true)
    let nextStep : Step :=
      if g.additionalCombatPhases > 0 then .beginningOfCombat else .postcombatMain
    let g := g.record (GameEvent.stepEnded g.turnNumber g.step (cause := some cause))
    let g := g.record (GameEvent.phaseEnded g.turnNumber .combat (cause := some cause))
    let phaseBeginPred (_ : EffectId) (d : EffectDuration) : Bool :=
      match d with
      | .untilStepOrPhase (.phase ph) => ph == nextStep.phase
      | .untilLeaveHandOrNonUpkeep _ => nextStep.phase != .beginning
      | _ => false
    let hasPhaseBeginExpiry :=
      g.activeEffects.any (fun (eid, e) => phaseBeginPred eid e.duration)
    let beginPhase (g : Game) : Game :=
      (g.record (GameEvent.phaseBegan g.turnNumber nextStep.phase (cause := some cause)))
        |>.expireEffectsByDuration phaseBeginPred
          (some (.turnBased .expireAtStepBegin))
    let g := if hasPhaseBeginExpiry then g.withBatch none beginPhase else beginPhase g
    if g.over then g
    else if g.sbaPaused then
      g.chainWork (.finishPostStep (.finishEndCombatPhase #[] actor cause (.afterPhaseBegin nextStep)))
    else
      endCombatPhaseAfterPhaseBegin g actor cause nextStep

private def endCombatPhaseAfterSba (g : Game) (actor : PlayerId) (cause : EventCause) : Game :=
  if g.over then g
  else if g.sbaPaused then
    g.chainWork (.finishPostStep (.finishEndCombatPhase #[] actor cause .afterSba))
  else
    -- CR 725.2d: remove all creatures and planeswalkers from combat and
    -- simultaneously expire "until end of combat", current combat-phase, and
    -- current combat-step effects (preserving adventure and while-exiled
    -- play-from-exile permissions and honoring `includePhasedOut := true`).
    let g := g.battlefield.foldl (fun acc o => acc.removeFromCombat o (cause := some cause)) g
    let curStep := g.step
    let g := g.expireEffectsByDuration
      (fun _ d =>
        d == .untilEndOfCombat ||
          (match d with
           | .duringNextCombat t targetC => g.turnNumber == t && g.combatPhasesBegunThisTurn t >= targetC
           | _ => false) ||
          d == .untilEndOfStepOrPhase (.phase .combat) ||
          d == .untilEndOfStepOrPhase (.step curStep))
      (some cause)
    if g.over then g
    else if g.sbaPaused then
      g.chainWork (.finishPostStep (.finishEndCombatPhase #[] actor cause .afterCombatExpiry))
    else
      endCombatPhaseAfterCombatExpiry g actor cause

/-- Continue ending the combat phase per CR 725.2b–d, resuming across any
`sbaPaused` (`Pending.chooseReplacement` / `Pending.chooseLegend`) pause during
stack exile (725.2b), state-based actions (725.2c), simultaneous combat-end
expiry, or next-phase-begin / next-step-begin expiry (725.2d / 500.4–5).
Triggered abilities waiting before CR 725.2 began were already cleared by the
caller (CR 725.2a); abilities that trigger during 725.2b–d remain in
`waitingTriggers` to go on the stack in the next phase (CR 725.2f). -/
def endCombatPhaseContinue (g : Game) (remainingStackIds : Array ObjectId)
    (actor : PlayerId) (cause : EventCause)
    (stage : EndCombatPhaseStage := .exileStack) : Game := Id.run do
  match stage with
  | .exileStack =>
    let mut g := g
    -- CR 725.2b: exile every object on the stack (including the resolving spell);
    -- non-card objects cease to exist.
    for i in [:remainingStackIds.size] do
      if g.over then return g
      if g.sbaPaused then
        let rest := remainingStackIds.extract i remainingStackIds.size
        return g.chainWork
          (.finishPostStep (.finishEndCombatPhase rest actor cause .exileStack))
      if let some sid := remainingStackIds[i]? then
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
            if g.sbaPaused then
              let rest := remainingStackIds.extract (i + 1) remainingStackIds.size
              return g.chainWork
                (.finishPostStep (.finishEndCombatPhase rest actor cause .exileStack))
    if g.over then return g
    -- CR 725.2c: check state-based actions while creatures/planeswalkers are still
    -- in combat and "until end of combat" effects are still active, yielding to
    -- the trampoline's `.sbaFixpoint` driver before finishing CR 725.2d.
    g := g.chainTask (.sbaFixpoint {})
    return g.chainWork
      (.finishPostStep (.finishEndCombatPhase #[] actor cause .afterSba))
  | .afterSba => endCombatPhaseAfterSba g actor cause
  | .afterCombatExpiry => endCombatPhaseAfterCombatExpiry g actor cause
  | .afterPhaseBegin nextStep => endCombatPhaseAfterPhaseBegin g actor cause nextStep

/-- Finalize CR 725.1d ending-the-turn transition after combat/step/phase expiry:
empty mana pools, end the current step (and phase if not already `.ending`,
beginning `.ending`), clear transient priority/combat/cleanup flags, and chain
`.beginStepAfterPhaseBegan .cleanup`. -/
def endTurnAfterCombatExpiry (g : Game) (actor : PlayerId) (cause : EventCause) : Game :=
  if g.over then g
  else if g.sbaPaused then
    g.chainWork (.finishPostStep (.finishEndTurn #[] actor cause .afterCombatExpiry))
  else
    let curStep := g.step
    let curPhase := curStep.phase
    let g := g.emptyManaPools (endingCombat := true)
    let g := g.record (GameEvent.stepEnded g.turnNumber curStep (cause := some cause))
    let g :=
      if curPhase != .ending then
        (g.record (GameEvent.phaseEnded g.turnNumber curPhase (cause := some cause)))
          |>.record (GameEvent.phaseBegan g.turnNumber .ending (cause := some cause))
      else g
    let g := g.changes #[.consecutivePasses 0, .blockersQueue #[], .cleanupGivesPriority false]
    let g := g.logMsg "The turn ends (CR 725.1)"
    g.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .cleanup)))

/-- Continue ending the turn per CR 725.1b–f (Obeka, Brute Chronologist):
exile every spell and ability on the stack (725.1b), check state-based actions
while creatures are still in combat and "until end of combat" effects are still
active (725.1c), then end the current phase/step—removing creatures and
planeswalkers from combat and expiring combat/phase/step effects—and skip
directly to the cleanup step (725.1d). -/
def endTurnContinue (g : Game) (remainingStackIds : Array ObjectId)
    (actor : PlayerId) (cause : EventCause)
    (stage : EndCombatPhaseStage := .exileStack) : Game := Id.run do
  match stage with
  | .exileStack =>
    let mut g := g
    -- CR 725.1b: exile every object on the stack (including the resolving spell/ability);
    -- copies and abilities cease to exist.
    for i in [:remainingStackIds.size] do
      if g.over then return g
      if g.sbaPaused then
        let rest := remainingStackIds.extract i remainingStackIds.size
        return g.chainWork
          (.finishPostStep (.finishEndTurn rest actor cause .exileStack))
      if let some sid := remainingStackIds[i]? then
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
            if g.sbaPaused then
              let rest := remainingStackIds.extract (i + 1) remainingStackIds.size
              return g.chainWork
                (.finishPostStep (.finishEndTurn rest actor cause .exileStack))
    if g.over then return g
    -- CR 725.1c: check state-based actions without priority or stacking triggers,
    -- while creatures and planeswalkers are still in combat and "until end of combat"
    -- effects are still active.
    g := g.chainTask (.sbaFixpoint {})
    return g.chainWork
      (.finishPostStep (.finishEndTurn #[] actor cause .afterSba))
  | .afterSba =>
    if g.over then return g
    if g.sbaPaused then
      return g.chainWork (.finishPostStep (.finishEndTurn #[] actor cause .afterSba))
    -- CR 725.1d: end the current phase/step, removing all creatures and planeswalkers
    -- from combat and expiring combat/phase/step-scoped effects before skipping to cleanup.
    let g := g.battlefield.foldl (fun acc o => acc.removeFromCombat o (cause := some cause)) g
    let curStep := g.step
    let curPhase := curStep.phase
    let g := g.expireEffectsByDuration
      (fun _ d =>
        d == .untilEndOfCombat ||
          (match d with
           | .duringNextCombat t targetC => g.turnNumber == t && g.combatPhasesBegunThisTurn t >= targetC
           | _ => false) ||
          d == .untilEndOfStepOrPhase (.phase curPhase) ||
          d == .untilEndOfStepOrPhase (.step curStep))
      (some cause)
    if g.over then return g
    if g.sbaPaused then
      return g.chainWork (.finishPostStep (.finishEndTurn #[] actor cause .afterCombatExpiry))
    return endTurnAfterCombatExpiry g actor cause
  | .afterCombatExpiry | .afterPhaseBegin _ =>
    return endTurnAfterCombatExpiry g actor cause

def execTurn (g : Game) (ctx : InterpCtx) (op : TurnOp) : Game :=
  let env := interpEnv g ctx
  match op with
  | .extraTurn whoExpr rule? loseAtEndStep countExpr =>
    let turnCount := (EvalExpr.evalValue g env countExpr).toNat
    if turnCount == 0 then g
    else
    let pids := EvalExpr.evalPlayer g env whoExpr
    let (g, cause) :=
      if ctx.oneShotEffectId.raw != 0 then (g, interpCause g ctx)
      else g.allocDelayedCause (some ctx.controller) ctx.sourceId
    pids.foldl (fun g p =>
      if !g.stillInGame p then g
      else
        let teamSeats := (g.teamMembers p).filter (fun q => decide (q.idx < g.players.size) && g.stillInGame q)
        let firstSeat := teamSeats[0]?.getD p
        let whoVerb :=
          if teamSeats.size ≤ 1 then s!"{g.playerName p} takes"
          else s!"{g.formatPlayerNames teamSeats (fun q hq => by
            simp only [teamSeats, Array.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hq
            exact hq.2.1)} take"
        let effRule? : Option RuleModification :=
          if !loseAtEndStep then rule?
          else
            match rule? with
            | none => some (.player (.loseAtEndOfTurn .you))
            | some (.all rs) => some (.all (rs.push (.player (.loseAtEndOfTurn .you))))
            | some r => some (.all #[r, .player (.loseAtEndOfTurn .you)])
        let g := (List.range turnCount).foldl (fun g _ =>
          g.record (GameEvent.extraTurnAdded g.turnNumber firstSeat (rule? := effRule?) (cause := cause))) g
        let suffix :=
          match rule? with
          | some (.player (.forbidAbilityActivation _ .powerUp)) =>
            ". During that turn, power-up abilities can't be activated."
          | _ =>
            if loseAtEndStep then ". At the beginning of that turn's end step, you lose the game."
            else ""
        let turnPhrase :=
          if turnCount == 1 then "an extra turn" else s!"{turnCount} extra turns"
        g.logMsg s!"{whoVerb} {turnPhrase} after this one{suffix}") g
  | .extraPhase .combat afterCurrent afterPhase? followedByMain untapAttackedAtStart attackerPred? untapAllControlledAtStart mainOnly count =>
    let cause := interpCause g ctx
    let isMain := g.step == .precombatMain || g.step == .postcombatMain
    let n := max 1 count
    match afterPhase? with
    | some ph =>
      let g := (List.range n).foldl (fun g _ =>
        g.record (GameEvent.extraPhaseAdded g.turnNumber .combat (.after ph)
          (followedByMain := followedByMain) (untapAttackedAtStart := untapAttackedAtStart)
          (cause := cause) (attackerPred? := attackerPred?)
          (untapAllControlledAtStart := untapAllControlledAtStart)
          (mainOnly := mainOnly))) g
      g.logMsg "After the first postcombat main phase this turn, there is an additional combat phase followed by an additional main phase"
    | none =>
      if (afterCurrent && (followedByMain || mainOnly) && !isMain) then g
      else
        let g := (List.range n).foldl (fun g _ =>
          g.record (GameEvent.extraPhaseAdded g.turnNumber .combat .current
            (followedByMain := followedByMain) (untapAttackedAtStart := untapAttackedAtStart)
            (cause := cause) (attackerPred? := attackerPred?)
            (untapAllControlledAtStart := untapAllControlledAtStart)
            (mainOnly := mainOnly))) g
        if followedByMain then
          g.logMsg "After this main phase, there is an additional combat phase followed by an additional main phase"
        else if mainOnly && n > 1 then
          g.logMsg s!"After this main phase, there are {n} additional combat phases"
        else if untapAllControlledAtStart then
          g.logMsg "After this phase, there is an additional combat phase. At the beginning of that combat, untap all creatures you control"
        else
          g.logMsg "Attacking creatures untap. After this phase, there is an additional combat phase"
  | .skipTurns whoExpr countExpr =>
    let n := (EvalExpr.evalValue g env countExpr).toNat
    if n == 0 then g
    else
      let pids := EvalExpr.evalPlayer g env whoExpr
      pids.foldl (fun g p =>
        if !g.stillInGame p then g
        else
          let cur := (g.findPlayer? p).map (·.skippedTurns) |>.getD 0
          let g := g.change (.player p (.skippedTurns (cur + n)))
          let turnsS := if n == 1 then "turn" else s!"{n} turns"
          g.logMsg s!"{g.playerName p} skips their next {turnsS}") g
  | .endPhase ph =>
    -- CR 725.2g: attempting to end the combat phase outside a combat phase does nothing.
    if ph != .combat || g.step.phase != .combat then g
    else
      let cause := interpCause g ctx
      -- CR 725.2a: triggered abilities that triggered before this process began
      -- and haven't been put onto the stack yet cease to exist.
      let g := g.change (.waitingTriggers #[])
      let stackIds := g.stack.reverse.map (·.objectId)
      g.endCombatPhaseContinue stackIds ctx.controller cause .exileStack
  | .endTurn =>
    -- CR 725.1a–f: clear waiting triggers and remaining resolution frames, then
    -- exile every object on the stack and skip directly to cleanup.
    let cause := interpCause g ctx
    let g := Id.run do
      let mut g := g.changes #[.waitingTriggers #[], .setTasks #[], .pending .none]
      while !g.continuations.isEmpty do
        g := g.change .popContinuationFrame
      return g
    let stackIds := g.stack.reverse.map (·.objectId)
    g.endTurnContinue stackIds ctx.controller cause .exileStack
  | .skipPhaseNextTurn whoExpr ph =>
    if ph != .combat then g
    else
      let pids := EvalExpr.evalPlayer g env whoExpr
      pids.foldl (fun g p =>
        if !g.stillInGame p then g
        else
          (g.change (.player p (.skipAllCombatNextTurn true))).logMsg
            s!"{g.playerName p} skips all combat phases of their next turn") g
  | .extraStep step _ count afterPhase =>
    let cause := interpCause g ctx
    let n := (EvalExpr.evalValue g env count).toNat
    if n == 0 then g
    else
      let anchor : StepAnchor := if afterPhase then .afterCurrentPhase else .afterCurrent
      let g := Id.run do
        let mut g := g
        for _ in [0:n] do
          g := g.record (GameEvent.extraStepAdded g.turnNumber step anchor (cause := cause))
        return g
      let whereStr := if afterPhase then "after this phase" else "after this step"
      if n == 1 then
        g.logMsg s!"{whereStr.capitalize}, there is an additional {step.englishName}"
      else
        g.logMsg s!"{whereStr.capitalize}, there are {n} additional {step.englishName}s"
  | .extraPhase .beginning _ _ =>
    let cause := interpCause g ctx
    let g := g.record (GameEvent.extraPhaseAdded g.turnNumber .beginning .current (cause := cause))
    g.logMsg "After this phase, there is an additional beginning phase"
  | .reverseTurnOrder =>
    let cause := interpCause g ctx
    let g := g.record (GameEvent.turnOrderReversed g.turnNumber (cause := cause))
    g.logMsg "The game's turn order is reversed"
  | .restartGame keepExiled? putCtrl? =>
    let putCtrl :=
      (putCtrl?.bind fun pe => (EvalExpr.evalPlayer g env pe).find? g.stillInGame).getD ctx.controller
    let keepIds : Array ObjectId :=
      match keepExiled? with
      | some oe =>
        (resolveLiveObjects g env oe).filterMap fun o =>
          if o.zone == .exile && !o.printed.isToken && !o.isCopy && g.stillInGame o.owner then some o.id
          else none
      | none => #[]
    let keepPairs := keepIds.map (·, putCtrl)
    let g := g.change (.restartGame ctx.controller keepPairs)
    let g := g.logMsg s!"{g.playerName ctx.controller} restarts the game (CR 727.1)"
    g.change (.pushTask (.work .beginRestartedGame))
  | .extraPhase .. => g

end Game
end Mtg.Engine
