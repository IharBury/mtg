import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.PrintOracle
import Mtg.Engine.Game.Interpreter.MoveZone
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Game.Interpreter.DamageLife
import Mtg.Engine.Game.Interpreter.InstallEffect
import Mtg.Engine.Game.Interpreter.Player
import Mtg.Engine.Game.Interpreter.Stack
import Mtg.Engine.Game.Interpreter.OptionalStep

/-!
# Interpreter Instruction Step (`Instruction` Dispatch)

Dispatches individual `Instruction` constructors against the action-family
executors, handling lexical bindings, conditionals, loops, modal selection,
reflexive triggers, and fused scry/draw sequences.
-/

namespace Mtg.Engine
namespace Game

private def evalCondWithCtx (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (cond : Condition) : Bool :=
  match cond with
  | .exists .this =>
    (ctx.sourceId.bind g.findObject?).any (·.isOnBattlefield)
  | .exists (.filter .triggerSubject (.inZone zk)) =>
    -- CR 400.7e: track a dying/discarded/zone-changing trigger subject into its
    -- single-hop destination public zone (e.g. Timothar graveyard check).
    let rawIds :=
      if !ctx.triggerSubjectIds.isEmpty then ctx.triggerSubjectIds
      else match ctx.triggerSubjectId with
        | some id => #[id]
        | none => #[]
    rawIds.any fun id =>
      !(g.followMovedAllToZone id (fun z => z.kind == zk)).isEmpty
  | .castPred (.castFrom .graveyard .this _) =>
    ctx.castFromGraveyard || EvalExpr.evalCondition g env cond
  | .castPred (.castFrom .hand .this _) =>
    if ctx.castFromGraveyard then false else EvalExpr.evalCondition g env cond
  | .castPred (.wasKicked .this) =>
    ctx.kicked || EvalExpr.evalCondition g env cond
  | .castPred (.giftPromised .this) =>
    ctx.giftPromised || EvalExpr.evalCondition g env cond
  | .not inner => !evalCondWithCtx g env ctx inner
  | .all cs =>
    match cs.toList with
    | [.exists .this, .forAll .this _] => EvalExpr.evalCondition g env (.all cs)
    | _ => cs.attach.all fun ⟨c, hc⟩ =>
      have := Array.sizeOf_lt_of_mem hc
      evalCondWithCtx g env ctx c
  | .any cs => cs.attach.any fun ⟨c, hc⟩ =>
    have := Array.sizeOf_lt_of_mem hc
    evalCondWithCtx g env ctx c
  | _ => EvalExpr.evalCondition g env cond
termination_by sizeOf cond

/-- Freeze dynamic `.objectStat .manaValue .triggerSubject` bounds inside a
reflexive trigger's `TargetSpec` against the resolving outer ability's `env`
(CR 603.12 / 608.2h) so target legality queries on the queued reflexive ability
do not depend on outer trigger context, and resolve any `xBound?` count expressions. -/
def freezeReflexiveTargetEffect (g : Game) (env : EvalEnv) (eff : Effect)
    (freezeEventAmount : Bool := true) : Effect :=
  let tr : AstTransform := {
    expr := {
      onValueExpr := fun
        | .objectStat .manaValue .triggerSubject =>
          let mv : Int :=
            match env.triggerSubjectId with
            | some cid =>
              match g.findLiveSourceObject? cid with
              | some spell => Int.ofNat (g.objectManaValue spell (includeLkiX := spell.zone == .stack))
              | none =>
                match g.lastKnownBefore? cid with
                | some eo => Int.ofNat eo.manaValue
                | none => 0
            | none => 0
          .const mv
        | .chosenX => .const (Int.ofNat env.chosenX)
        | v => v
    }
  }
  let effFrozen := tr.mapEffect eff
  let frozenSpec := effFrozen.targets
  let resolveXBound (sl : TargetSlot) : TargetSlot :=
    match sl.xBound? with
    | none => sl
    | some .eventAmount =>
      if !freezeEventAmount then sl
      else
        let xVal := (EvalExpr.evalValue g env .eventAmount).toNat
        let count' : CountRange :=
          match sl.count with
          | .upToX => .upTo xVal
          | .exactX => .exact xVal
          | other => other
        { sl with count := count', xBound? := none }
    | some expr =>
      let xVal := (EvalExpr.evalValue g env expr).toNat
      let count' : CountRange :=
        match sl.count with
        | .upToX => .upTo xVal
        | .exactX => .exact xVal
        | other => other
      { sl with count := count', xBound? := none }
  { effFrozen with targets := { frozenSpec with slots := frozenSpec.slots.map resolveXBound } }

@[noinline] private def stepInterpSeq (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (steps : Array Instruction) :
    Game × InterpState × Bool :=
  let env := interpEnv g ctx
  match steps.toList with
  | [exileStep@(.moveZone _ .exile .exile _),
     inspStep@(.player (.inspectLibrary _))] =>
    let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    let id : EffectId := ⟨max 1 g.nextEffectId⟩
    let g := g.change (.nextEffectId (id.raw + 1))
    let stack := stack.push (.seqRest #[inspStep] 0 true)
    let ctx := { ctx with oneShotEffectId := id }
    (g, { ctx, queue := #[exileStep], pc := 0, stack }, false)
  | [loseStep@(.life (.lose ..)),
     gainStep@(.life (.gain ..)),
     planStep@(.permanent (.modifyCounters (.put .plan (.const 1)) .this none))] =>
    let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    let stack := stack.push (.seqRest #[planStep] 0 true)
    (g, { ctx, queue := #[loseStep, gainStep], pc := 0, stack }, false)
  | [.stack (.mayCastOrPlay .this { duration := .whileInZone .this .exile, landsAllowed := false, .. }),
     .installEffect (.applyContinuous (.whileInZone .this .exile) (.target 0) (.grantActivated _))]
  | [.installEffect (.applyContinuous (.whileInZone .this .exile) (.target 0) (.grantActivated _)),
     .stack (.mayCastOrPlay .this { duration := .whileInZone .this .exile, landsAllowed := false, .. })] =>
    let g :=
      match ctx.sourceId.bind (fun id => g.followMovedToZone? id (· == Zone.exile)) with
      | none => g
      | some card =>
        let targets := resolveLiveObjects g env (.target 0)
        g.withBatch none fun g =>
          let perm : PlayPermission := { player := ctx.controller, whileExiled := true, landsAllowed := false }
          let g := (g.createEffect (.playPermission card.id perm)).logMsg
            s!"{g.playerName ctx.controller} may cast {g.name card} for as long as it remains exiled"
          targets.foldl (fun g land =>
            if land.isOnBattlefield then
              let g := g.createEffect (.colorlessGrantUntilCast land.id card.id)
              g.logMsg s!"{g.name land} gains \"\{T}: Add \{C}\{C}\" until {g.name card} is cast from exile"
            else g) g
    (g, { ctx, queue, pc, stack }, false)
  | [.permanent (.modifyCounters (.put .influence (.const 1)) .this _),
     .player (.scry .you (.const 2)),
     step3@(.optional (.target 0) none (.player (.drawCards .you (.const 1))) _ _)] =>
    -- Palantír of Orthanc: illegal opponent target skips influence, scry, draw, and mill.
    let opp? := (EvalExpr.evalPlayer g env (.target 0))[0]?
    match ctx.sourceId with
    | some sid =>
      let before := ((g.findObject? sid).map (·.status.influence)).getD 0
      let (g, ok) := g.putPalantirInfluence sid opp?
      match ok with
      | none => (g, { ctx, queue, pc, stack }, false)
      | some none =>
        let g := g.chainWork (.finishPostStep (.logInfluenceThenScryTwo sid before))
        let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g, { ctx, queue := #[step3], pc := 0, stack }, false)
      | some (some _) =>
        let g :=
          if let some src := g.findObject? sid then g.beginScry (g.you src) 2
          else g
        let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g, { ctx, queue := #[step3], pc := 0, stack }, false)
    | none => (g, { ctx, queue, pc, stack }, false)
  | [moveStep@(.moveZone ..), refl@(.queueReflexiveTrigger _)] =>
    -- CR 603.12: A reflexive "When you do, ..." trigger directly following a zone move
    -- (e.g., Riveteers Overlook's "sacrifice it. When you do, ...") triggers only if that
    -- move actually happened (`outcome.succeeded`).
    let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    let id : EffectId := ⟨max 1 g.nextEffectId⟩
    let g := g.change (.nextEffectId (id.raw + 1))
    let startIdx := g.events.size
    let stack := stack.push (.ifStepSucceeded startIdx id refl .noop none)
    let ctx := { ctx with oneShotEffectId := id }
    (g, { ctx, queue := #[moveStep], pc := 0, stack }, false)
  | _ =>
    if !steps.isEmpty then
      let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
      (g, { ctx, queue := steps, pc := 0, stack }, false)
    else
      (g, { ctx, queue, pc, stack }, false)

@[noinline] private def stepInterpBind (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (v : VarId) (step body : Instruction) :
    Game × InterpState × Bool :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  if g.sbaPaused && (match step with
      | .player (.inspectLibrary { source := .revealUntil _ _ _ true, .. }) => true
      | _ => false) then
    let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    let g := g.chainTask (.interp { ctx, queue := #[.bind v step body], stack })
    (g, { ctx, queue, pc, stack }, true)
  else
  let isSacEachBeast : Bool :=
    match step, body with
    | .forEach (.eachPlayer .any) _ (.moveZone _ .graveyard .sacrifice _),
      .ifCond (.exists (.filter (.stepObjects v') (.controlledBy .you)))
        (.create (.tokens .you (.const 1) tok _)) .noop =>
      v == v' && tok == .beast44trample
    | _, _ => false
  if isSacEachBeast then
    let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    let stack := stack.push (.collectPlayersChoice
      (.sacrificeCreatures (.hasType .creature) (allowEmptyMsg := false)
        (createBeastFor? := some ctx.controller))
      none g.apnapOrder #[])
    (g, { ctx, queue := #[], pc := 0, stack }, false)
  else
  let handledSpecial : Bool × Game :=
    match step, body with
    | .player (.inspectLibrary {
        source := .revealUntil .you (.all #[.not (.hasType .land), .stat .manaValue .lt (.objectStat .manaValue .this)]) (.const 1) true
        action := .none, rest := .leaveInPlace, .. }),
      .seq #[.stack (.mayCastOrPlay _ { freeCast := true, castNow := true, .. }),
             .moveZone (.stepObjects v') (.library .owner .bottomRandom) .put _] =>
      if v == v' then
        let maxMv :=
          let mv := (EvalExpr.evalValue g env (.objectStat .manaValue .this)).toNat
          if mv > 0 then mv else (ctx.lastKnownPower.getD 0).toNat
        (true, g.resolveCascade ctx.controller maxMv)
      else (false, g)
    | .player (.inspectLibrary {
        source := .revealUntil (.triggerPlayer .damagedPlayer) (.any #[.hasType .instant, .hasType .sorcery]) (.const 1) true
        action := .none, rest := .leaveInPlace, .. }),
      .seq #[.stack (.mayCastOrPlay _ { freeCast := true, castNow := true, .. }),
             .moveZone (.stepObjects v') (.library .owner .bottomRandom) .put _] =>
      if v == v' then
        let victim? :=
          (EvalExpr.evalPlayer g env (.triggerPlayer .damagedPlayer))[0]?
            |>.orElse (fun _ => g.loggedLastCombatDamagePlayer)
            |>.orElse (fun _ => g.firstLivingOpponent? ctx.controller)
        let g1 :=
          match victim? with
          | none => g
          | some victim =>
            if !g.stillInGame victim then g
            else
              let (g0, exCause) := g.allocDelayedCause (some ctx.controller) ctx.sourceId
              g0.exileUntilInstantOrSorceryLoop victim ctx.controller
                (cause := some exCause)
        (true, g1)
      else (false, g)
    | .player (.inspectLibrary {
        source := .topCards .you nExpr false, action := .none, rest := .leaveInPlace, .. }),
      .seq #[.stack (.mayCastOrPlay (.stepObjects v1) { freeCast := true, castNow := true, maxTotalManaValue? := maxExpr?, .. }),
             .moveZone (.stepObjects v2) (.library .owner .bottomRandom) .put _] =>
      if v == v1 && v == v2 then
        let n := (EvalExpr.evalValue g env nExpr).toNat
        let maxMv? := maxExpr?.map (EvalExpr.evalValue g env)
        (true, g.beginMayCastFromLooked ctx.controller n maxMv?)
      else (false, g)
    | .player (.surveil .you nExpr),
      .moveZone (.filter (.stepObjects v') (.stat .manaValue .le mvExpr)) (.hand .owner) .put _ =>
      if v == v' then
        let n := (EvalExpr.evalValue g env nExpr).toNat
        let mv := (EvalExpr.evalValue g env mvExpr).toNat
        let g1 := g.beginSurveil ctx.controller n
        let g1 :=
          match g1.pending with
          | .surveil .. => g1.change (.surveilReturnMvAtMost (some mv))
          | _ => g1
        (true, g1)
      else (false, g)
    | .player (.amass .you subtype amtExpr),
      .permanent (.attach .this (.stepObjects v') false) =>
      if v == v' then
        let n := (EvalExpr.evalValue g env amtExpr).toNat
        (true, g.amass ctx.controller subtype n (attach := ctx.sourceId) (cause := some cause))
      else (false, g)
    | _, _ => (false, g)
  if handledSpecial.1 then
    (handledSpecial.2, { ctx, queue, pc, stack }, false)
  else
    let id : EffectId := ⟨max 1 g.nextEffectId⟩
    let g := g.change (.nextEffectId (id.raw + 1))
    let startIdx := g.events.size
    let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    let stack := stack.push (.bindClose v startIdx id body none)
    let ctx := { ctx with oneShotEffectId := id }
    (g, { ctx, queue := #[step], pc := 0, stack }, false)

@[noinline] private def stepInterpIfCond (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (cond : Condition)
    (thenBranch elseBranch : Instruction) : Game × InterpState × Bool :=
  let env := interpEnv g ctx
  if evalCondWithCtx g env ctx cond then
    -- Mark optionalOnceActed eagerly only for non-optional bodies;
    -- optional bodies record it upon acceptance via `BoolChoiceGuard.optionalOnceSource?`.
    let g :=
      if cond == .turnHistory .optionalOnceUnusedThisTurn &&
          (match thenBranch with | .optional .. => false | _ => true) then
        match ctx.sourceId with
        | some sid => g.record (GameEvent.optionalOnceActed g.turnNumber ctx.controller sid (cause := some (interpCause g ctx)))
        | none => g
      else g
    let ctx :=
      match cond, thenBranch with
      | .exists oe, .queueReflexiveTrigger _ =>
        if ctx.lastKnownPower.isNone then
          let n := (EvalExpr.evalObjects g env oe).size
          { ctx with lastKnownPower := some (Int.ofNat n) }
        else ctx
      | .stepSucceeded v, .queueReflexiveTrigger _ =>
        if ctx.lastKnownPower.isNone then
          match g.currentStepEnv.find? (·.1 == v) with
          | some (_, out) =>
            let n := if out.movedCount > 0 then out.movedCount else out.objects.size
            if n > 0 then { ctx with lastKnownPower := some (Int.ofNat n) } else ctx
          | none => ctx
        else ctx
      | _, _ => ctx
    let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    (g, { ctx, queue := #[thenBranch], pc := 0, stack }, false)
  else if elseBranch != .noop then
    let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    (g, { ctx, queue := #[elseBranch], pc := 0, stack }, false)
  else
    let g :=
      if cond == TriggeredAbility.condSourceHarnessed then
        g.logMsg s!"{g.effectSourceName ctx.sourceId} is not harnessed"
      else if cond == .cmp .ge (.objectStat .power .this) (.const 4) then
        g.logMsg s!"{g.effectSourceName ctx.sourceId}'s power is not 4 or greater"
      else if cond == .exists (.target 0) && ctx.targets.isEmpty then
        match thenBranch with
        | .seq #[.moveZone (.target 0) .graveyard .destroy _, .player (.amass ..), _] =>
          g.logMsg "No target was chosen. Its controller is undefined and no player amasses Goblins."
        | _ => g
      else g
    (g, { ctx, queue, pc, stack }, false)

private inductive ForEachPlayerBatchKind where
  | putFromHand (pred : ObjectPred) (maxPer : Nat) (opt : Bool)
  | discardHalfHand
  | sacrificeHalfPermanents (pred : ObjectPred)
  | worlds
  | sacEachCreature (allPlayers : Bool) (count : Nat := 1)
  | sacEachPred (pred : ObjectPred) (allPlayers : Bool) (count : Nat := 1)
  | onePerPlayerKeepSacrificeRest (pred : ObjectPred) (filter? : Option ObjectPred)
  | nontokenSacEach
  | sacDamagersEach
  | wheel (amtExpr : ValueExpr)
  | wheelShuffleGy (amtExpr : ValueExpr)
  | collectDiscard (n : Nat) (afterBatch? : Option (Nat × ObjectPred × Instruction × Option VarId))
  | loseLifeEach (amtExpr : ValueExpr)
  | returnExtremePerm (pred : ObjectPred) (isMax : Bool) (metric : ObjectMetric)
  | revealLoseMvToHand

private def valueExprRefsVar (v : VarId) (ve : ValueExpr) : Bool :=
  ExprFold.foldValueExpr { shortCircuit := id, onVar := fun v' acc => acc || v' == v } false ve

@[noinline] private def matchForEachPlayerPutOrSac? (g : Game) (env : EvalEnv)
    (pf : PlayerFilter) (ps : Array PlayerId) (simultaneous : Bool) (v : VarId) (body : Instruction) :
    Option ForEachPlayerBatchKind :=
  let evalUniformDiscardCount? (ch : MoveChoiceSpec) : Option Nat :=
    if ch.chooser == .player (.stepPlayers v) &&
        ch.filter?.isNone && ch.extremeMetric?.isNone &&
        !ch.invertSelection && !ch.atRandom then
      match ch.count with
      | .exact amtExpr =>
        if !valueExprRefsVar v amtExpr then
          some (EvalExpr.evalValue g env amtExpr).toNat
        else none
      | _ => none
    else none
  if simultaneous then
    let extractMove (m : Instruction) (opt : Bool) : Option ForEachPlayerBatchKind :=
      match m with
      | .moveZone (.inZones (.handOf (.stepPlayers v2)) pred)
          (.battlefield (.player (.stepPlayers v3))) .put { choice? := some ch, .. } =>
        if v == v2 && v == v3 then
          let (lo, hi) := evalInterpCountRange g env ch.count
          some (.putFromHand pred hi (opt || lo == 0))
        else none
      | _ => none
    match body with
    | .optional (.stepPlayers v1) none inner .noop _ =>
      if v == v1 then extractMove inner true else none
    | .moveZone (.inZones zs .anyObject) .graveyard .discard { choice? := some ch, .. } =>
      match ch.chooser, ch.count with
      | .player (.stepPlayers v3),
        .exact (.binary .divFloor (.playerMetric .handSize (.stepPlayers v4)) (.const 2)) =>
        if zs == .handOf (.stepPlayers v) && v == v3 && v == v4 then some .discardHalfHand else none
      | _, _ =>
        if zs == .handOf (.stepPlayers v) then
          match evalUniformDiscardCount? ch with
          | some n => some (.collectDiscard n none)
          | none => extractMove body false
        else extractMove body false
    | .moveZone (.inZones zs (.all #[pred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v2) }]))
        .graveyard .sacrifice { choice? := some ch, .. } =>
      match ch.chooser, ch.count with
      | .player (.stepPlayers v3), .exact (.const n) =>
        if zs == .battlefield && v == v2 && v == v3 && n > 0 &&
            ch.filter?.isNone && ch.extremeMetric?.isNone &&
            !ch.invertSelection && !ch.atRandom then
          some (.sacEachPred pred (pf == .any) n.toNat)
        else extractMove body false
      | .player (.stepPlayers v3),
        .exact (.binary .divFloor (.aggregate .count .one _) (.const 2)) =>
        if zs == .battlefield && v == v2 && v == v3 then some (.sacrificeHalfPermanents pred) else none
      | _, _ => extractMove body false
    | .moveZone (.inZones zs (.controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v2) }))
        .graveyard .sacrifice { choice? := some ch, .. } =>
      match ch.chooser, ch.count with
      | .player (.stepPlayers v3),
        .exact (.binary .divFloor (.aggregate .count .one _) (.const 2)) =>
        if zs == .battlefield && v == v2 && v == v3 then some (.sacrificeHalfPermanents .anyObject) else none
      | _, _ => extractMove body false
    | .life (.lose (.stepPlayers v2) amtExpr) =>
      if v == v2 then some (.loseLifeEach amtExpr) else none
    | inner => extractMove inner false
  else
    let isWorldsMove (m : Instruction) : Bool :=
      match m with
      | .moveZone (.inZones (.handOf (.stepPlayers v2)) pred)
          (.battlefield (.player (.stepPlayers v3))) .put { choice? := some { count := .anyNumber, .. }, .. } =>
        v == v2 && v == v3 &&
          (pred == .hasType .creature || pred == .all #[.hasType .creature, .isKind .card])
      | _ => false
    let isWorlds : Bool :=
      match pf, body with
      | .any, .optional (.stepPlayers v1) none inner .noop _ => v == v1 && isWorldsMove inner
      | .any, inner => isWorldsMove inner
      | _, _ => false
    if isWorlds then some .worlds
    else
      let unfilteredSacCount? (ch : MoveChoiceSpec) : Option Nat :=
        if ch.filter?.isNone && ch.extremeMetric?.isNone &&
            !ch.invertSelection && !ch.atRandom &&
            ch.chooser == .player (.stepPlayers v) then
          match ch.count with
          | .exact (.const n) => if n > 0 then some n.toNat else none
          | _ => none
        else none
      let isSingleUnfilteredSac (ch : MoveChoiceSpec) : Bool :=
        unfilteredSacCount? ch == some 1
      let isOppOrOtherPlayer (pf : PlayerFilter) : Bool :=
        pf == .opponent || pf == { relation := .anyPlayer, pred := .not (.matchesExpr .you) }
      match pf, body with
      | .any, .moveZone (.inZones .battlefield (.all #[
          .hasType .creature, .controlledBy (.ofExpr (.stepPlayers v2))]))
          .graveyard .sacrifice { choice? := some ch, .. } =>
        if v == v2 && ch.chooser == .controller && ch.count == .exact (.const 1) &&
            ch.invertSelection && ch.onePerType.isEmpty && !ch.atRandom && ch.extremeMetric?.isNone then
          some (.onePerPlayerKeepSacrificeRest (.hasType .creature) ch.filter?)
        else if v == v2 then (unfilteredSacCount? ch).map (fun n => .sacEachCreature true n)
        else none
      | pf', .moveZone (.inZones .battlefield (.all #[
          .hasType .creature, .controlledBy (.ofExpr (.stepPlayers v2))]))
          .graveyard .sacrifice { choice? := some ch, .. } =>
        if isOppOrOtherPlayer pf' && v == v2 then (unfilteredSacCount? ch).map (fun n => .sacEachCreature false n) else none
      | pf', .moveZone (.inZones .battlefield (.all #[
          .hasType .creature, .isToken false, .controlledBy (.ofExpr (.stepPlayers v2))]))
          .graveyard .sacrifice { choice? := some ch, .. }
      | pf', .moveZone (.inZones .battlefield (.all #[
          .isToken false, .hasType .creature, .controlledBy (.ofExpr (.stepPlayers v2))]))
          .graveyard .sacrifice { choice? := some ch, .. } =>
        if isOppOrOtherPlayer pf' && v == v2 && isSingleUnfilteredSac ch then some .nontokenSacEach else none
      | .opponent, .moveZone (.inZones .battlefield (.all #[
          .hasType .creature, .controlledBy (.ofExpr (.stepPlayers v2)),
          .history (.dealtDamageThisTurn true (some (.player .you)) true)]))
          .graveyard .sacrifice { choice? := some ch, .. } =>
        if v == v2 && isSingleUnfilteredSac ch then some .sacDamagersEach else none
      | pf', .moveZone (.inZones .battlefield (.controlledBy (.ofExpr (.stepPlayers v2))))
          .graveyard .sacrifice { choice? := some ch, .. } =>
        if pf' == .any && v == v2 then (unfilteredSacCount? ch).map (fun n => .sacEachPred .anyObject true n)
        else if isOppOrOtherPlayer pf' && v == v2 then (unfilteredSacCount? ch).map (fun n => .sacEachPred .anyObject false n)
        else none
      | .any, .moveZone (.inZones .battlefield (.all #[pred, .controlledBy (.ofExpr (.stepPlayers v2))]))
          .graveyard .sacrifice { choice? := some ch, .. } =>
        if v == v2 && ch.chooser == .controller && ch.count == .exact (.const 1) &&
            ch.invertSelection && ch.onePerType.isEmpty && !ch.atRandom && ch.extremeMetric?.isNone then
          some (.onePerPlayerKeepSacrificeRest pred ch.filter?)
        else if v == v2 then (unfilteredSacCount? ch).map (fun n => .sacEachPred pred true n)
        else none
      | pf', .moveZone (.inZones .battlefield (.all #[pred, .controlledBy (.ofExpr (.stepPlayers v2))]))
          .graveyard .sacrifice { choice? := some ch, .. } =>
        if isOppOrOtherPlayer pf' && v == v2 then (unfilteredSacCount? ch).map (fun n => .sacEachPred pred false n)
        else none
      | .opponent, .moveZone (.inZones .battlefield (.all #[pred, .controlledBy { relation := .anyPlayer, pred := .matchesExpr (.stepPlayers v2) }]))
          (.hand .owner) .returnToHand { choice? := some ch, .. } =>
        match ch.extremeMetric? with
        | some (isMax, metric) =>
          if v == v2 && ch.chooser == .player (.stepPlayers v) && ch.count == .exact (.const 1) &&
              ch.filter?.isNone && !ch.invertSelection && !ch.atRandom then
            some (.returnExtremePerm pred isMax metric)
          else none
        | none => none
      | .opponent, .moveZone (.inZones zs .anyObject) .graveyard .discard { choice? := some ch, .. } =>
        if (ps.filter g.stillInGame).size ≥ 2 && zs == .handOf (.stepPlayers v) then
          (evalUniformDiscardCount? ch).map (fun n => .collectDiscard n none)
        else none
      | _, _ => none

@[noinline] private def matchForEachPlayerWheelOrDiscard? (pf : PlayerFilter)
    (v : VarId) (body : Instruction) : Option ForEachPlayerBatchKind :=
  match pf, body with
  | .any, .optional (.stepPlayers v1) none
      (.seq #[.moveZone (.inZones (.handOf (.stepPlayers v2)) .anyObject) .graveyard .discard _,
              .player (.drawCards (.stepPlayers v3) amtExpr)]) .noop _ =>
    if v == v1 && v == v2 && v == v3 then some (.wheel amtExpr) else none
  | .any, .optional (.stepPlayers v1) none
      (.bind vd (.moveZone (.inZones (.handOf (.stepPlayers v2)) .anyObject) .graveyard .discard _)
        (.ifCond (.stepSucceeded vd') (.player (.drawCards (.stepPlayers v3) amtExpr)) .noop)) .noop _ =>
    if v == v1 && v == v2 && v == v3 && vd == vd' then some (.wheel amtExpr) else none
  | .any, .optional (.stepPlayers v1) none
      (.seq #[.moveZone (.inZones { zones := #[.hand, .graveyard], owner := .ofPlayer (.stepPlayers v2) } .anyObject)
                (.library .owner .shuffledIn false) .shuffleIntoLibrary _,
              .player (.drawCards (.stepPlayers v3) amtExpr)]) .noop _ =>
    if v == v1 && v == v2 && v == v3 then some (.wheelShuffleGy amtExpr) else none
  | _, .bind vDisc
      (.moveZone (.inZones (.handOf (.stepPlayers v1)) .anyObject) .graveyard .discard
        { choice? := some { count := .exact (.const n), atRandom := false, filter? := none, unlessMatching? := none, .. }, .. })
      (.ifCond (.cmp .lt (.aggregate .count .one (.filter (.stepObjects vDisc') matchPred)) (.const m))
        follow .noop) =>
    if v == v1 && vDisc == vDisc' && n > 0 && m ≥ 0 then
      some (.collectDiscard n.toNat (some (m.toNat, matchPred, follow, some v)))
    else none
  | .any, .bind vTop (.player (.reveal (.stepPlayers vP1) (.topOfLibrary (.stepPlayers vP2) (.const 1)) none false false))
      (.seq #[.life (.lose (.stepPlayers vP3) (.objectStat .manaValue (.stepObjects vTop1))),
              .moveZone (.stepObjects vTop2) (.hand .owner) .put mPut]) =>
    if v == vP1 && v == vP2 && v == vP3 && vTop == vTop1 && vTop == vTop2 && mPut == {} then
      some .revealLoseMvToHand
    else none
  | _, _ => none

@[noinline] private def stepInterpForEachPlayer (g : Game) (ctx : InterpCtx) (env : EvalEnv)
    (stack : Array InterpCont) (pf : PlayerFilter) (simultaneous : Bool) (v : VarId) (body : Instruction) :
    Game × InterpState × Bool :=
  let ps := EvalExpr.evalPlayerFilter g env pf
  let batchKind? :=
    (matchForEachPlayerPutOrSac? g env pf ps simultaneous v body).orElse fun _ =>
      matchForEachPlayerWheelOrDiscard? pf v body
  match batchKind? with
  | some (.putFromHand pred maxPer opt) =>
    let order :=
      let apnap := g.apnapOrder.filter fun p => g.stillInGame p && ps.contains p
      if apnap.isEmpty then ps.filter g.stillInGame else apnap
    if order.isEmpty then (g, { ctx, queue := #[], pc := 0, stack }, false)
    else
      (g, { ctx, queue := #[], pc := 0,
            stack := stack.push (.collectPlayersChoice (.putFromHand pred maxPer opt) none order #[]) }, false)
  | some .worlds =>
    let order :=
      let apnap := g.apnapOrder
      if apnap.isEmpty then #[ctx.controller] else apnap
    (g, { ctx, queue := #[], pc := 0, stack := stack.push (.collectPlayersChoice (.worldsPutCreatures ⟨0⟩) none order #[]) }, false)
  | some .discardHalfHand =>
    let order := g.apnapOrder.filter fun p => g.stillInGame p && ps.contains p
    if order.isEmpty then (g, { ctx, queue := #[], pc := 0, stack }, false)
    else (g, { ctx, queue := #[], pc := 0, stack := stack.push (.collectPlayersChoice (.discardHalfHand false) none order #[]) }, false)
  | some (.sacrificeHalfPermanents pred) =>
    let order := g.apnapOrder.filter fun p => g.stillInGame p && ps.contains p
    if order.isEmpty then (g, { ctx, queue := #[], pc := 0, stack }, false)
    else (g, { ctx, queue := #[], pc := 0, stack := stack.push (.collectPlayersChoice (.sacrificeHalfPermanents pred false) none order #[]) }, false)
  | some (.sacEachCreature allPlayers cnt) =>
    let order := if allPlayers then g.apnapOrder else g.apnapOrder.filter (ps.contains ·)
    (g, { ctx, queue := #[], pc := 0, stack := stack.push (.collectPlayersChoice (.sacrificeCreatures (.hasType .creature) (count := cnt)) none order #[]) }, false)
  | some (.sacEachPred pred allPlayers cnt) =>
    let order := if allPlayers then g.apnapOrder else g.apnapOrder.filter (ps.contains ·)
    (g, { ctx, queue := #[], pc := 0, stack := stack.push (.collectPlayersChoice (.sacrificeCreatures pred (count := cnt)) none order #[]) }, false)
  | some (.onePerPlayerKeepSacrificeRest pred filter?) =>
    let allPool := (resolveLiveObjects g env (.inZones .battlefield pred)).filter (·.isOnBattlefield)
    let (g1, cs) := stepOnePerPlayerKeepDestroyRest g env ctx ctx.controller g.apnapOrder
      (allPool.map (·.id)) #[] filter? (interpCause g ctx) (isSacrifice := true)
    (g1, { ctx, queue := #[], pc := 0, stack := stack ++ cs }, false)
  | some .nontokenSacEach =>
    let order := g.apnapOrder.filter (ps.contains ·)
    (g, { ctx, queue := #[], pc := 0, stack := stack.push (.collectPlayersChoice
      (.sacrificeCreatures (.all #[.hasType .creature, .isToken false]) (allowEmptyMsg := false))
      none order #[]) }, false)
  | some .sacDamagersEach =>
    let pred : ObjectPred :=
      .all #[.hasType .creature, .history (.dealtDamageThisTurn true (some (.player .you)) true)]
    (g, { ctx, queue := #[], pc := 0, stack := stack.push (.collectPlayersChoice (.sacrificeCreatures pred (allowEmptyMsg := true)) none ps #[]) }, false)
  | some (.wheel amtExpr) =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    let psLiving := ps.filter g.stillInGame
    let stack :=
      if !psLiving.isEmpty then stack.push (.collectPlayersChoice (.mayWheel n) none psLiving #[])
      else stack
    (g, { ctx, queue := #[], pc := 0, stack }, false)
  | some (.wheelShuffleGy amtExpr) =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    let psLiving :=
      let apnap := g.apnapOrder.filter fun p => g.stillInGame p && ps.contains p
      if apnap.isEmpty then ps.filter g.stillInGame else apnap
    let stack :=
      if !psLiving.isEmpty then stack.push (.collectPlayersChoice (.mayWheelShuffleGy n) none psLiving #[])
      else stack
    (g, { ctx, queue := #[], pc := 0, stack }, false)
  | some (.collectDiscard n afterBatch?) =>
    if n == 0 && afterBatch?.isNone then
      (g, { ctx, queue := #[], pc := 0, stack }, false)
    else
      let order :=
        let apnap := g.apnapOrder.filter fun p => g.stillInGame p && ps.contains p
        if apnap.isEmpty then ps.filter g.stillInGame else apnap
      (g, { ctx, queue := #[], pc := 0, stack := stack.push (.collectPlayersChoice (.discardCards n n afterBatch?) none order #[]) }, false)
  | some (.returnExtremePerm pred isMax metric) =>
    let order :=
      let apnap := g.apnapOrder.filter fun p => g.stillInGame p && ps.contains p
      if apnap.isEmpty then ps.filter g.stillInGame else apnap
    if order.isEmpty then (g, { ctx, queue := #[], pc := 0, stack }, false)
    else
      (g, { ctx, queue := #[], pc := 0, stack := stack.push (.collectPlayersChoice (.returnExtremePerm pred isMax metric) none order #[]) }, false)
  | some (.loseLifeEach amtExpr) =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    if n == 0 then
      (g, { ctx, queue := #[], pc := 0, stack }, false)
    else
      let order :=
        let apnap := g.apnapOrder.filter fun p => g.stillInGame p && ps.contains p
        if apnap.isEmpty then ps.filter g.stillInGame else apnap
      if order.isEmpty then
        (g, { ctx, queue := #[], pc := 0, stack }, false)
      else
        let cause := interpCause g ctx
        let g := g.withBatch (some cause) fun g => Id.run do
          -- Evaluate life-loss replacement amounts against the pre-batch state for
          -- all affected players before recording simultaneous life losses (CR 608.2e / 119.8).
          let planned : Array (PlayerId × String × Int × Nat × EventCause × Option String) :=
            order.filterMap fun p =>
              match g.findPlayer? p with
              | none => none
              | some pl =>
                if g.playerLifeTotalCantChange p then
                  some (p, pl.name, pl.life, 0, cause, some s!"{pl.name}'s life total can't change")
                else if g.playerCantLoseLife p then
                  some (p, pl.name, pl.life, 0, cause, some s!"{pl.name} can't lose life (CR 119.8)")
                else
                  let effCause := g.resolveOptionalCause (some cause) (fallbackCtrl := some p)
                  let (lossAmt, lossCause) := g.replaceLifeLossAmount p n effCause
                  some (p, pl.name, pl.life, lossAmt, lossCause, none)
          let mut g := g
          for (p, pName, preLife, lossAmt, lossCause, blockedMsg?) in planned do
            match blockedMsg? with
            | some blockedMsg =>
              g := g.logMsg blockedMsg
            | none =>
              g := (g.record (GameEvent.life g.turnNumber p lossAmt false (cause := lossCause))).logMsg
                s!"{pName} loses {lossAmt} life ({preLife - (lossAmt : Int)} life)"
          return g
        (g, { ctx, queue := #[], pc := 0, stack }, false)
  | some .revealLoseMvToHand =>
    let order :=
      let apnap := g.apnapOrder.filter fun p => g.stillInGame p && ps.contains p
      if apnap.isEmpty then ps.filter g.stillInGame else apnap
    if order.isEmpty then
      (g, { ctx, queue := #[], pc := 0, stack }, false)
    else
      let cause := interpCause g ctx
      -- Phase 1 (Ruling 11804 / Duskmantle Seer): all players reveal their top card
      -- before any player loses life or puts cards into hand.
      let revealed : Array (PlayerId × Option ObjectId × Nat) := order.map fun p =>
        match (g.findPlayer? p).bind (·.library.back?) with
        | some cid =>
          let mv := (g.findObject? cid).map (g.objectManaValue ·) |>.getD 0
          (p, some cid, mv)
        | none => (p, none, 0)
      let g := g.withBatch (some cause) fun g =>
        revealed.foldl (fun g (p, cid?, _) =>
          match cid? with
          | some cid =>
            let nm := (g.findObject? cid).map g.name |>.getD "a card"
            (g.record (GameEvent.revealed g.turnNumber p #[cid] (cause := some cause))).logMsg
              s!"{g.playerName p} reveals {nm} from the top of their library"
          | none => g) g
      -- Phase 2 (CR 608.2e / 119.8 / Ruling 11804): evaluate life-loss replacements against
      -- the pre-batch state and apply all life losses simultaneously in a single batch.
      let g := g.withBatch (some cause) fun g => Id.run do
        let planned : Array (PlayerId × String × Int × Nat × EventCause × Option String) :=
          revealed.filterMap fun (p, _, mv) =>
            if mv == 0 then none
            else
              match g.findPlayer? p with
              | none => none
              | some pl =>
                if g.playerLifeTotalCantChange p then
                  some (p, pl.name, pl.life, 0, cause, some s!"{pl.name}'s life total can't change")
                else if g.playerCantLoseLife p then
                  some (p, pl.name, pl.life, 0, cause, some s!"{pl.name} can't lose life (CR 119.8)")
                else
                  let effCause := g.resolveOptionalCause (some cause) (fallbackCtrl := some p)
                  let (lossAmt, lossCause) := g.replaceLifeLossAmount p mv effCause
                  some (p, pl.name, pl.life, lossAmt, lossCause, none)
        let mut g := g
        for (p, pName, preLife, lossAmt, lossCause, blockedMsg?) in planned do
          match blockedMsg? with
          | some blockedMsg =>
            g := g.logMsg blockedMsg
          | none =>
            if lossAmt > 0 then
              g := (g.record (GameEvent.life g.turnNumber p lossAmt false (cause := lossCause))).logMsg
                s!"{pName} loses {lossAmt} life ({preLife - (lossAmt : Int)} life)"
        return g
      -- Phase 3: put all revealed cards into their owners' hands.
      let g := g.withBatch (some cause) fun g =>
        revealed.foldl (fun g (p, cid?, _) =>
          match cid? with
          | some cid =>
            match g.findObject? cid with
            | some cur =>
              if cur.zone == .library p then
                let nm := g.name cur
                let (g', _) := g.move cid (.hand cur.owner) none
                  (verb := some .put) (actor := some p) (cause := some cause)
                g'.logMsg s!"{g'.playerName p} puts {nm} into their hand"
              else g
            | none => g
          | none => g) g
      (g, { ctx, queue := #[], pc := 0, stack }, false)
  | none =>
    match ps[0]? with
    | none => (g, { ctx, queue := #[], pc := 0, stack }, false)
    | some p0 =>
      let rem := ps.extract 1 ps.size
      let stack := if !rem.isEmpty then stack.push (.forEachPlayerRest v rem body) else stack
      let g := g.change (.bindStepOutcome v { players := #[p0], succeeded := true })
      (g, { ctx, queue := #[body], pc := 0, stack }, false)

@[noinline] private def stepInterpForEach (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (iter : ForEachSpec) (v : VarId)
    (body : Instruction) : Game × InterpState × Bool :=
  let env := interpEnv g ctx
  let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
  match iter with
  | .eachPlayer pf simultaneous => stepInterpForEachPlayer g ctx env stack pf simultaneous v body
  | .eachObject oe =>
    let oids := resolveObjectIds g env oe
    let canBatchCopyMods (m : EnterMods) : Bool :=
      !m.tapped && !m.attacking && m.attackingPlayer?.isNone && !m.attackingPlayerOnly &&
      m.mustAttackPlayer?.isNone && m.linkObjects?.isNone &&
      m.attachTo?.isNone && m.attachToPlayer?.isNone &&
      m.counters.isEmpty && !m.chooseOneCopySource && !m.isEmbalmed &&
      m.blocking?.isNone && !m.chooseName && !m.isInvestigate &&
      (match m.delayedAction? with
       | none | some .sacrificeAtEndStep | some .sacrificeAtYourEndStep | some .sacrificeAtNextUpkeep
       | some .destroyAtEndStep | some .exileAtEndStep
       | some .exileAtEndOfCombat | some .sacrificeAtEndOfCombat
       | some .exileWhenSourceLeaves => true
       | some (.sacrificeAtEndStepUnless _) | some (.exileAtEndStepUnless _) => false)
    let batchCopy? : Option (PlayerExpr × Array CopyModification × EnterMods) :=
      match body with
      | .create (.tokens whoExpr (.const 1) (.copyOf (.stepObjects v') copyMods) tokMods) =>
        if v == v' && canBatchCopyMods tokMods then some (whoExpr, copyMods, tokMods) else none
      | _ => none
    match batchCopy? with
    | some (whoExpr, copyMods, tokMods) =>
      let cause := interpCause g ctx
      let pids := EvalExpr.evalPlayer g env whoExpr
      let (g, stack) := Id.run do
        let mut g := g
        let mut stack := stack
        for h : i in [0:pids.size] do
          let p := pids[i]'h.upper
          if g.stillInGame p && !oids.isEmpty then
            let startEventIdx := g.events.size
            let snapshots : Array CardDef := oids.filterMap fun oid =>
              g.resolveTokenPrinted? (.copyOf .this copyMods) ctx.chosenX
                { env.toStored with sourceId := some oid } (controller := p)
            if !snapshots.isEmpty then
              g := g.withBatch (some cause) fun g =>
                g.copyNontokenCreaturesStep p snapshots (cause := some cause)
              if g.sbaPaused || g.pending != .none then
                if i + 1 == pids.size then
                  stack := stack.push (.afterTokensEnter startEventIdx p tokMods cause)
                else
                  g := g.chainTask (.interp {
                    ctx, queue := #[], stack := #[.afterTokensEnter startEventIdx p tokMods cause] })
              else
                g := applyAfterTokensEnter g env ctx startEventIdx p tokMods cause
        return (g, stack)
      (g, { ctx, queue := #[], pc := 0, stack }, false)
    | none =>
      let batchSearch? : Option (PlayerExpr × ObjectPred × Bool × Bool) :=
        match body with
        | .player (.searchLibrary sp) =>
          let expectedCtrl : PlayerExpr := .controllerOf (.stepObjects v)
          if sp.searcher == expectedCtrl &&
              sp.zones == .libraryOf expectedCtrl &&
              sp.count == .upTo (.const 1) &&
              sp.dest == .battlefield .controller &&
              sp.groupConstraint?.isNone &&
              sp.secondDest?.isNone &&
              sp.altDest?.isNone &&
              !sp.exileRest &&
              sp.untapIf?.isNone &&
              sp.mods == { tapped := sp.mods.tapped } then
            some (sp.searcher, sp.filter, sp.mods.tapped, sp.shuffle)
          else none
        | _ => none
      match batchSearch? with
      | some (searcherExpr, filter, tapped, shuffle) =>
        -- CR 701.23h / 701.23i: aggregate the per-controller search count so each
        -- controller searches once for up to N cards in APNAP order, all found cards
        -- enter the battlefield simultaneously, and each searching player shuffles once.
        let rawCounts : Array (PlayerId × Nat) := Id.run do
          let mut acc : Array (PlayerId × Nat) := #[]
          for oid in oids do
            let subEnv : EvalEnv :=
              { env with stepEnv := #[(v, { objects := #[oid], succeeded := true })] ++ env.stepEnv }
            for p in EvalExpr.evalPlayer g subEnv searcherExpr do
              if g.stillInGame p then
                match acc.findIdx? (fun (q, _) => q == p) with
                | some idx =>
                  if h : idx < acc.size then
                    let (q, c) := acc[idx]
                    acc := acc.set idx (q, c + 1)
                | none =>
                  acc := acc.push (p, 1)
          return acc
        let orderedCounts : Array (PlayerId × Nat) :=
          g.apnapOrder.filterMap fun p => rawCounts.find? (fun (q, _) => q == p)
        let orderedCounts := if orderedCounts.isEmpty then rawCounts else orderedCounts
        if orderedCounts.isEmpty then
          (g, { ctx, queue := #[], pc := 0, stack }, false)
        else
          let stack := stack.push (.collectPlayersChoice
            (.searchLibraryPerPlayer orderedCounts filter tapped shuffle)
            none (orderedCounts.map Prod.fst) #[])
          (g, { ctx, queue := #[], pc := 0, stack }, false)
      | none =>
        -- Whirlwind Denial (CR 101.4 / Gatherer ruling): ask each opponent in APNAP order
        -- which spells/abilities they control to pay for, then counter all unpaid simultaneously.
        let whirlwindCost? : Option CostSpec :=
          match body with
          | .unlessPays (.controllerOf (.stepObjects v1)) cost
              (.stack (.counterStack (.stepObjects v2) false false none true false false false false)) =>
            if v == v1 && v == v2 then some cost else none
          | _ => none
        match whirlwindCost? with
        | some payCost =>
          let livePairs : Array (PlayerId × ObjectId) := oids.filterMap fun oid =>
            match g.findObject? oid with
            | some o =>
              if o.zone == .stack then
                let ctrl := ((g.stackEntry? oid).map (·.controller)).orElse (fun _ => g.controllerOf o) |>.getD o.owner
                some (ctrl, oid)
              else none
            | none => none
          let ordered : Array (PlayerId × ObjectId) :=
            g.apnapOrder.foldl (fun acc p =>
              acc ++ livePairs.filter (fun (ctrl, _) => ctrl == p)) #[]
          if ordered.isEmpty then
            (g, { ctx, queue := #[], pc := 0, stack }, false)
          else
            let stack := stack.push (.whirlwindDenialStep payCost ordered #[] none none)
            (g, { ctx, queue := #[], pc := 0, stack }, false)
        | none =>
        match oids[0]? with
        | none => (g, { ctx, queue := #[], pc := 0, stack }, false)
        | some o0 =>
          let rem := oids.extract 1 oids.size
          let stack := if !rem.isEmpty then stack.push (.forEachObjectRest v rem body) else stack
          let g := g.change (.bindStepOutcome v { objects := #[o0], succeeded := true })
          (g, { ctx, queue := #[body], pc := 0, stack }, false)
  | .chosenObjects chooserExpr oe cntRange =>
    match resolveLivingPlayerOpt g env (some chooserExpr) ctx.controller with
    | none => (g, { ctx, queue := #[], pc := 0, stack }, false)
    | some chooser =>
      let cands := resolveObjectIds g env oe
      let (lo, hi) := evalInterpCountRange g env cntRange
      let effLo := min lo cands.size
      let effHi := min hi cands.size
      if effHi == 0 || cands.isEmpty then
        (g, { ctx, queue := #[], pc := 0, stack }, false)
      else if effLo > 0 && cands.size ≤ effLo then
        match cands[0]? with
        | none => (g, { ctx, queue := #[], pc := 0, stack }, false)
        | some o0 =>
          let rem := cands.extract 1 cands.size
          let stack := if !rem.isEmpty then stack.push (.forEachObjectRest v rem body) else stack
          let g := g.change (.bindStepOutcome v { objects := #[o0], succeeded := true })
          (g, { ctx, queue := #[body], pc := 0, stack }, false)
      else
        let liveCands := cands.filterMap g.findObject?
        let canDecline := effLo == 0
        let prompt :=
          if canDecline then s!"may choose up to {effHi} object(s), or decline"
          else if effLo == effHi then s!"choose {effLo} object(s)"
          else s!"choose {effLo} to {effHi} object(s)"
        let g := g.beginResolutionChoice chooser
          (.chooseObjects {
            candidates := cands
            prompt
            policy := .range effLo effHi canDecline
            defaultPick := if effLo > 0 then .first effLo else .decline
            action := .resumeInterp
            liveZone? := uniformLiveZone chooser liveCands
          })
          s!"{g.playerName chooser} chooses {effLo} object(s)"
        (g, { ctx, queue := #[], pc := 0, stack := stack.push (.onObjectsChoice (.forEachChosenObjects v body)) }, false)
  | .eachTargetSlot =>
    (g, { ctx, queue := #[body], pc := 0, stack }, false)
  | .repeatTimes cntExpr =>
    let n := (EvalExpr.evalValue g env cntExpr).toNat
    if n == 0 then (g, { ctx, queue := #[], pc := 0, stack }, false)
    else
      let stack := if n > 1 then stack.push (.repeatRest (n - 1) body) else stack
      (g, { ctx, queue := #[body], pc := 0, stack }, false)

@[noinline] private def stepInterpChooseModes (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (spec : ModalSpec) : Game × InterpState × Bool :=
  let dispatchChosenModes (chosenModes : Array Nat) : Game × InterpState × Bool :=
    if chosenModes.isEmpty then (g, { ctx, queue, pc, stack }, false)
    else
      let sorted := chosenModes.qsort (· < ·)
      let stackSelf := g.resolvingAbility.orElse (fun _ => g.resolvingSpell)
      let pickedModes := sorted.filterMap fun mi =>
        spec.modes[mi]?.map fun m => g.expandEachOpponentEffect ctx.controller m stackSelf (sourceId := ctx.sourceId)
      let ctx :=
        if !ctx.targets.isEmpty then
          let combinedSlots := pickedModes.foldl (fun acc m => acc ++ m.targets.slots) #[]
          if !combinedSlots.isEmpty then
            let (modeSlots, _) := g.buildLegalTargetSlots ctx.controller
              { slots := combinedSlots } ctx.targets ctx.sourceId ctx.skippedOptionalSlots
            { ctx with targetSlots := modeSlots, targetSpec := { slots := combinedSlots } }
          else ctx
        else ctx
      let modeInstrs : Array Instruction := Id.run do
        let mut acc : Array Instruction := #[]
        let mut slotOff : Nat := 0
        for m in pickedModes do
          acc := acc.push (shiftInstrTargetSlots slotOff m.body)
          slotOff := slotOff + m.targets.slots.size
        if let some ae := spec.alwaysEffect? then
          acc := acc.push ae
        return acc
      if modeInstrs.isEmpty then (g, { ctx, queue, pc, stack }, false)
      else
        let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        (g, { ctx, queue := modeInstrs, pc := 0, stack }, false)
  if spec.chooseAtResolution && spec.modes.size > 1 then
    match resolveLivingPlayerOpt g (interpEnv g ctx) spec.chooser? ctx.controller with
    | none => (g, { ctx, queue, pc, stack }, false)
    | some chooser =>
      -- CR 701.55 / The Valeyard: check if any battlefield static replacement causes
      -- `chooser` to face this villainous choice one or more additional times.
      let extraTimes : Nat :=
        if !spec.isVillainousChoice then 0
        else
          g.battlefieldAndEmblems.foldl (fun acc src =>
            let srcCtrl := (g.controllerOf src).getD src.owner
            let sEnv : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
            (g.staticAbilities src).foldl (fun a ab =>
              match ab with
              | .replacement cond? rspec =>
                if cond?.all (EvalExpr.evalCondition g sEnv) then
                  rspec.flatten.foldl (fun b sp =>
                    match sp with
                    | .extraVillainousChoice who extra =>
                      if EvalExpr.matchesPlayerFilter g sEnv who chooser then b + extra else b
                    | _ => b) a
                else a
              | _ => a) acc) 0
      let extraQueue : Array Instruction :=
        if extraTimes == 0 then #[]
        else Array.replicate extraTimes (.chooseModes { spec with isVillainousChoice := false })
      let remQueue := extraQueue ++ queue.extract pc queue.size
      let stack := (if !remQueue.isEmpty then stack.push (.seqRest remQueue 0) else stack).push
        (.chooseBranch (spec.modes.map (·.body)) false)
      let phrases := String.intercalate " or " (spec.modes.toList.map (·.toNotation))
      let avail := (List.range spec.modes.size).toArray
      let g := g.beginResolutionChoice chooser
        (.chooseOption (.mode (.interp false "top" none false 0) avail s!"choose one: {phrases}"))
        s!"{g.playerName chooser} chooses one: {phrases}"
      (g, { ctx, queue := #[], pc := 0, stack }, false)
  else if let some chosenModes := g.resolvingModes then
    dispatchChosenModes chosenModes
  else if spec.unusedThisTurn || spec.unusedEver then
    let lifetime := spec.unusedEver
    match ctx.sourceId with
    | none => (g.logMsg "The ability is removed from the stack with no effect", { ctx, queue, pc, stack }, false)
    | some sid =>
      let allModes := (List.range spec.modes.size).toArray
      let chosen := if lifetime then g.modesChosenEver sid else g.modesChosenThisTurn sid
      let available := unusedModes chosen allModes
      if available.isEmpty then
        let allDesc := if spec.modes.size == 3 then "all three modes" else "all modes"
        let scopeDesc := if lifetime then "" else " this turn"
        let g := g.logMsg s!"{allDesc} have been chosen{scopeDesc}. The ability is removed from the stack with no effect"
        (g, { ctx, queue, pc, stack }, false)
      else if !g.stillInGame ctx.controller then
        (g, { ctx, queue, pc, stack }, false)
      else
        let stack := (if pc < queue.size then stack.push (.seqRest queue pc) else stack).push
          (.chooseBranch (spec.modes.map (·.body)) false none (some (sid, lifetime)))
        let prompt :=
          if lifetime then "choose a mode that hasn't been chosen"
          else "choose one that hasn't been chosen this turn"
        let logMsg :=
          if lifetime then s!"{g.playerName ctx.controller} chooses a mode that hasn't been chosen"
          else s!"{g.playerName ctx.controller} chooses a mode that hasn't been chosen this turn"
        let g := g.beginResolutionChoice ctx.controller
          (.chooseOption (.mode (.interp false "top" none false (available[0]?.getD 0)) available prompt))
          logMsg
        (g, { ctx, queue := #[], pc := 0, stack }, false)
  else if spec.maxModes == .chosenX then
    dispatchChosenModes ((ctx.sourceId.map g.modesChosenEver).getD #[])
  else if spec.modes.size > 1 then
    if !g.stillInGame ctx.controller then
      (g, { ctx, queue, pc, stack }, false)
    else
      let stack := (if pc < queue.size then stack.push (.seqRest queue pc) else stack).push
        (.chooseBranch (spec.modes.map (·.body)) false)
      let phrases := String.intercalate " or " (spec.modes.toList.map (·.toNotation))
      let avail := (List.range spec.modes.size).toArray
      let g := g.beginResolutionChoice ctx.controller
        (.chooseOption (.mode (.interp false "top" none false 0) avail s!"choose one: {phrases}"))
        s!"{g.playerName ctx.controller} chooses one: {phrases}"
      (g, { ctx, queue := #[], pc := 0, stack }, false)
  else if let some m0 := spec.modes[0]? then
    let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    (g, { ctx, queue := #[m0.body], pc := 0, stack }, false)
  else
    (g, { ctx, queue, pc, stack }, false)

@[noinline] private def stepInterpAtomic (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (instr : Instruction) : Game × InterpState × Bool :=
  match instr with
  | .queueReflexiveTrigger whenDone =>
    let hasEvtAmt :=
      ctx.lastKnownPower.isSome || (g.resolvingAbility.bind g.lastKnownPowerOf?).isSome
    let eff0 := freezeReflexiveTargetEffect g (interpEnv g ctx) whenDone.effect
      (freezeEventAmount := hasEvtAmt)
    -- Capture outer-scope target references (`ObjectExpr.outerTarget s`) into fresh `stepEnv`
    -- variables so reflexive triggers with their own inner targets (e.g. *Curse of the Werefox*:
    -- outer targeted creature fights inner up-to-1 target opponent creature) resolve both targets
    -- accurately (CR 603.12 / 608.2h).
    let (eff, stepEnv) : Effect × Array (VarId × StepOutcome) := Id.run do
      let mut curEff := eff0
      let mut curEnv := g.currentStepEnv
      let mut nextIdx : Nat := curEnv.foldl (fun acc (v, _) => max acc (v.idx + 1)) 100
      let maxSlots := max ctx.targetSlots.size (if ctx.targets.isEmpty then 0 else 1)
      for s in [0:maxSlots] do
        let slotTgts : Array Target :=
          if h : s < ctx.targetSlots.size then ctx.targetSlots[s]
          else if s == 0 then ctx.targets else #[]
        let objIds : Array ObjectId := slotTgts.filterMap fun
          | .permanent oid | .card oid => some oid
          | .player _ => none
        let freshVar : VarId := ⟨nextIdx⟩
        let tr : AstTransform := {
          expr := {
            onObjectExpr := fun
              | .outerTarget slot => if slot == s then .stepObjects freshVar else .outerTarget slot
              | o => o
          }
        }
        let mapped := tr.mapEffect curEff
        if mapped != curEff then
          curEff := mapped
          curEnv := curEnv.push (freshVar, { objects := objIds, succeeded := !objIds.isEmpty })
          nextIdx := nextIdx + 1
      -- Capture outer cost-paid objects (e.g. Megatron, Destructive Force's sacrificed artifact)
      -- into a fresh `stepEnv` binding so the reflexive trigger can evaluate its LKI stats
      -- (mana value, power, etc.) independently of the outer trigger's `InterpCtx` (CR 603.12 / 608.2h).
      if !ctx.costPaidObjects.isEmpty then
        let freshVar : VarId := ⟨nextIdx⟩
        let tr : AstTransform := {
          expr := {
            onObjectExpr := fun
              | .costPaidObjects => .stepObjects freshVar
              | o => o
          }
        }
        let mapped := tr.mapEffect curEff
        if mapped != curEff then
          curEff := mapped
          curEnv := curEnv.push (freshVar, { objects := ctx.costPaidObjects, succeeded := true })
          nextIdx := nextIdx + 1
      return (curEff, curEnv)
    let boundObjs :=
      (stepEnv.find? (·.1 == ⟨0⟩)).map (·.2.objects) |>.getD #[]
    let causeId? := boundObjs[0]?.orElse (fun _ => ctx.triggerSubjectId)
    let causeIds := if boundObjs.isEmpty then ctx.triggerSubjectIds else boundObjs
    let trigCtrl? := ctx.triggerPlayers.findSome? fun (role, q) => if role == .actor then some q else none
    let trigDamaged := ctx.triggerPlayers.filterMap fun (role, q) => if role == .damagedPlayer then some q else none
    let g := g.putReflexiveTrigger ctx.controller ctx.sourceId eff
      (causeIds := causeIds) (causeId := causeId?)
      (lastKnownPower := ctx.lastKnownPower) (lastKnownToughness := ctx.lastKnownToughness)
      (pattern := whenDone.pattern) (word := whenDone.word)
      (delayedStepEnv := stepEnv)
      (causeController := trigCtrl?) (causePlayers := trigDamaged)
    (g, { ctx, queue, pc, stack }, false)
  | .moveZone objs dest verb mods =>
    let (g1, conts) := execMoveZone g ctx objs dest verb mods
    -- CR 400.7h: when a resolving spell/ability returns a targeted card from a non-battlefield
    -- zone onto the battlefield and immediately refers to that target (e.g. Coalstoke Gearhulk,
    -- Tune Up), remap the moved target slot to the resulting battlefield permanent.
    let ctx' :=
      match dest with
      | .battlefield _ =>
        let remapTarget (t : Target) : Target :=
          match t with
          | .card oldId =>
            match g1.followMovedToZone? oldId (· == .battlefield) with
            | some newObj => .permanent newObj.id
            | none => t
          | other => other
        let targetSlots' :=
          match objs with
          | .target slot =>
            if h : slot < ctx.targetSlots.size then
              ctx.targetSlots.set slot ((ctx.targetSlots[slot]'h).map remapTarget) h
            else ctx.targetSlots
          | .allTargets => ctx.targetSlots.map (·.map remapTarget)
          | _ => ctx.targetSlots
        let targets' :=
          match objs with
          | .target _ | .allTargets => ctx.targets.map remapTarget
          | _ => ctx.targets
        { ctx with targetSlots := targetSlots', targets := targets' }
      | _ => ctx
    if !conts.isEmpty then
      let stack := (if pc < queue.size then stack.push (.seqRest queue pc) else stack) ++ conts
      (g1, { ctx := ctx', queue := #[], pc := 0, stack }, false)
    else (g1, { ctx := ctx', queue, pc, stack }, false)
  | .create op =>
    let (g1, conts) := execCreate g ctx op
    if !conts.isEmpty then
      let stack := (if pc < queue.size then stack.push (.seqRest queue pc) else stack) ++ conts
      (g1, { ctx, queue := #[], pc := 0, stack }, false)
    else (g1, { ctx, queue, pc, stack }, false)
  | .permanent op =>
    let (g1, ov?, conts) :=
      match op with
      | .modifyCounters (.put kind countExpr) objs none =>
        let env := interpEnv g ctx
        let allowExile := kind == CounterKind.time || kind == CounterKind.intel
        let live : Array GameObject := (resolveLiveObjects g env objs).filter fun (o : GameObject) =>
          o.isOnBattlefield || (allowExile && o.zone == Zone.exile)
        if live.size > 1 then
          let n := (EvalExpr.evalValue g env countExpr).toNat
          if n > 0 then
            let cause := interpCause g ctx
            let (g', cs) := g.withBatchReturn (some cause) fun g =>
              execCounterOpStep g ctx (live.map GameObject.id) (.put kind (.const (Int.ofNat n))) cause
            (g', none, cs)
          else (g, none, #[])
        else
          execPermanent g ctx op
      | _ =>
        execPermanent g ctx op
    let (g2, stack) :=
      match ov? with
      | some ov => deliverStepOutcomeOverride g1 stack ov
      | none => (g1, stack)
    if !conts.isEmpty then
      let stack := (if pc < queue.size then stack.push (.seqRest queue pc) else stack) ++ conts
      (g2, { ctx, queue := #[], pc := 0, stack }, false)
    else (g2, { ctx, queue, pc, stack }, false)
  | .damage op =>
    if g.sbaPaused then
      let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
      (g.chainTask (.interp { ctx, queue := #[.damage op], stack }), { ctx, queue, pc, stack }, true)
    else
      let (g1, ov?) := execDamage g ctx op
      let (g2, stack) :=
        match ov? with
        | some ov => deliverStepOutcomeOverride g1 stack ov
        | none => (g1, stack)
      (g2, { ctx, queue, pc, stack }, false)
  | .life op =>
    (execLife g ctx op, { ctx, queue, pc, stack }, false)
  | .player op =>
    let fusedScryDraw? : Option (PlayerId × Nat × Nat) :=
      match op, queue[pc]? with
      | .scry whoExpr scryAmt, some (.player (.drawCards whoExpr' drawAmt)) =>
        let env := interpEnv g ctx
        let pids := (EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
        if h1 : pids.size = 1 ∧ whoExpr == whoExpr' then
          let drawN := (EvalExpr.evalValue g env drawAmt).toNat
          if drawN > 0 then
            some (pids[0]'(by omega), (EvalExpr.evalValue g env scryAmt).toNat, drawN)
          else none
        else none
      | _, _ => none
    match fusedScryDraw? with
    | some (p, scryN, drawN) =>
      (g.scryThenDraw p scryN drawN, { ctx, queue, pc := pc + 1, stack }, false)
    | none =>
      let (g1, ov?, conts) := execPlayer g ctx op
      let (g2, stack) :=
        match ov? with
        | some ov =>
          let unionObjs := match op with | .discover .. => true | _ => false
          deliverStepOutcomeOverride g1 stack ov (appendObjects := unionObjs)
        | none => (g1, stack)
      if !conts.isEmpty then
        let pushAboveBind := conts.any fun
          | .afterRevealUntilExileLoop .. | .afterRandomObject .. | .afterRandomIndex ..
          | .afterDiscoverLoop ..
          | .afterDiscoverCast .. | .afterDiscoverPlayersLoop .. | .onObjectsChoice ..
          | .afterChoosePileSplitter .. | .afterChooseExtrapolateOpponent .. | .afterChooseSeqPickOpponent ..
          | .afterInspectBattlefieldMove .. | .afterInspectSecondTake .. | .afterMoveLoop .. | .afterMayTransform ..
          | .afterLibraryTopBottom .. | .afterExploreLoop .. | .exploreAfterLandMove ..
          | .exploreOfferGraveyard .. | .afterAddManaLoop ..
          | .afterConniveLoop .. | .afterAmassLoop .. | .afterBlightLoop .. | .afterScryLoop ..
          | .afterSurveilLoop .. | .afterFatesealLoop .. | .afterProliferateLoop ..
          | .afterTimeTravelLoop ..
          | .afterFlipCoinLoop .. | .afterRollDieLoop ..
          | .afterExileAsManyAsYouChoose .. | .afterExileUntilTotalMv ..
          | .afterFaceDownFaceUpPileChoice .. | .afterInspectAttachEquipment ..
          | .afterDiscardHandBatch .. | .afterDiscardHandDrawLoop ..
          | .vexingDevilStep .. | .desecrationDemonStep .. | .killingWaveStep ..
          | .councilsDilemmaVote .. | .willOfTheCouncilVote ..
          | .limDulsVaultLoop .. | .limDulsVaultTop .. | .ext _ => true
          | _ => false
        match stack.back? with
        | some (bc@(.bindClose ..)) =>
          if pushAboveBind then
            let stack := (if pc < queue.size then stack.push (.seqRest queue pc) else stack) ++ conts
            (g2, { ctx, queue := #[], pc := 0, stack }, false)
          else
            (g2, { ctx, queue, pc, stack := (stack.pop ++ conts).push bc }, false)
        | _ =>
          let stack := (if pc < queue.size then stack.push (.seqRest queue pc) else stack) ++ conts
          (g2, { ctx, queue := #[], pc := 0, stack }, false)
      else (g2, { ctx, queue, pc, stack }, false)
  | .turn op =>
    match op with
    | .restartGame .. =>
      (execTurn g ctx op, { ctx, queue := #[], pc := 0, stack := #[] }, true)
    | _ =>
      (execTurn g ctx op, { ctx, queue, pc, stack }, false)
  | .stack op =>
    let (g1, ov?, conts) := execStackWithConts g ctx op
    let (g2, stack) :=
      match ov? with
      | some ov => deliverStepOutcomeOverride g1 stack ov
      | none => (g1, stack)
    if !conts.isEmpty then
      let stack := (if pc < queue.size then stack.push (.seqRest queue pc) else stack) ++ conts
      (g2, { ctx, queue := #[], pc := 0, stack }, false)
    else (g2, { ctx, queue, pc, stack }, false)
  | .installEffect op =>
    -- CR 810 / Contested Game Ball ruling 12669 (2HG): when a `gainControl` recipient expression
    -- (e.g. `PlayerExpr.attackingPlayer`) evaluates to multiple living players, controller chooses
    -- which player gains control.
    let multiGainCtrl? : Option (Array PlayerId × Array ObjectId × EffectDuration × EventCause) :=
      match op with
      | .applyContinuous durExpr affectedExpr (.gainControl newCtrlExpr) =>
        let env := interpEnv g ctx
        let ctrls := (EvalExpr.evalPlayer g env newCtrlExpr).filter g.stillInGame
        if ctrls.size > 1 && g.stillInGame ctx.controller then
          match EvalExpr.evalDuration g env durExpr with
          | some dur =>
            if effectDurationStillValid g dur then
              let live := (resolveLiveObjects g env affectedExpr).filter fun o => o.isOnBattlefield || o.zone == .stack
              if !live.isEmpty then some (ctrls, live.map (·.id), dur, interpCause g ctx)
              else none
            else none
          | none => none
        else none
      | _ => none
    match multiGainCtrl? with
    | some (ctrls, objIds, dur, cause) =>
      let g1 := g.beginResolutionChoice ctx.controller
        (.chooseOption (.player ctrls none "choose which attacking player gains control"))
        s!"{g.playerName ctx.controller} chooses which player gains control"
      let stack' := stack.push (.ext (.gainControlChosenPlayer objIds dur cause none))
      (g1, { ctx, queue, pc, stack := stack' }, false)
    | none =>
      let (g1, ov?) := execInstallEffect g ctx op
      let (g2, stack) :=
        match ov? with
        | some ov => deliverStepOutcomeOverride g1 stack ov
        | none => (g1, stack)
      (g2, { ctx, queue, pc, stack }, false)
  | _ => (g, { ctx, queue, pc, stack }, false)

/-- Execute one `Instruction` in the resumable continuation-stack machine.
Returns `(g', nextState, earlyReturn)` where `earlyReturn = true` immediately
yields `g'` from `resumeInterpreter` (used for SBA-paused re-queueing). -/
def stepInterpInstr (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (instr : Instruction) :
    Game × InterpState × Bool :=
  match instr with
  | .noop => (g, { ctx, queue, pc, stack }, false)
  | .seq steps => stepInterpSeq g ctx queue pc stack steps
  | .bind v step body => stepInterpBind g ctx queue pc stack v step body
  | .ifCond cond thenBranch elseBranch => stepInterpIfCond g ctx queue pc stack cond thenBranch elseBranch
  | .forEach iter v body => stepInterpForEach g ctx queue pc stack iter v body
  | .optional whoExpr cost? onYes onNo maxTimes =>
    let (g1, st1) := stepInterpOptional g ctx queue pc stack whoExpr cost? onYes onNo maxTimes
    (g1, st1, false)
  | .unlessPays payerExpr cost ifUnpaid =>
    let (g1, st1) := stepInterpUnlessPays g ctx queue pc stack payerExpr cost ifUnpaid
    (g1, st1, false)
  | .chooseModes spec => stepInterpChooseModes g ctx queue pc stack spec
  | .repeatWhile cond v step optional =>
    let stepBindsV := match step with | .bind v' _ _ => v' == v | _ => false
    let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    let stack := stack.push (.repeatWhileCheck v cond step 100 optional)
    if stepBindsV then
      (g, { ctx, queue := #[step], pc := 0, stack }, false)
    else
      let id : EffectId := ⟨max 1 g.nextEffectId⟩
      let g := g.change (.nextEffectId (id.raw + 1))
      let startIdx := g.events.size
      let stack := stack.push (.bindClose v startIdx id .noop none)
      let ctx := { ctx with oneShotEffectId := id }
      (g, { ctx, queue := #[step], pc := 0, stack }, false)
  | .councilsDilemma optA optB v onA onB batched votersFilter isVote secret =>
    let env := interpEnv g ctx
    let n := g.players.size
    let baseVoters : Array PlayerId :=
      (List.range n).toArray.filterMap fun offset =>
        let q : PlayerId := ⟨(ctx.controller.idx + offset) % n⟩
        if g.stillInGame q && EvalExpr.matchesPlayerFilter g env votersFilter q then some q else none
    let voters : Array (PlayerId × Bool) := g.expandVoterQueue baseVoters isVote
    let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    if voters.isEmpty then
      (g, { ctx, queue := #[], pc := 0, stack }, false)
    else
      let stack := stack.push (.councilsDilemmaVote v optA optB onA onB none voters #[] #[] none batched isVote false secret false false)
      (g, { ctx, queue := #[], pc := 0, stack }, false)
  | .willOfTheCouncilChoice optA optB onAMore onBOrTie =>
    let n := g.players.size
    let baseVoters : Array PlayerId :=
      (List.range n).toArray.filterMap fun offset =>
        let q : PlayerId := ⟨(ctx.controller.idx + offset) % n⟩
        if g.stillInGame q then some q else none
    let voters : Array (PlayerId × Bool) := g.expandVoterQueue baseVoters true
    let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
    if voters.isEmpty then
      (g, { ctx, queue := #[onBOrTie], pc := 0, stack }, false)
    else
      let stack := stack.push (.councilsDilemmaVote ⟨0⟩ optA optB onAMore onBOrTie none voters #[] #[] none false true true false false false)
      (g, { ctx, queue := #[], pc := 0, stack }, false)
  | _ => stepInterpAtomic g ctx queue pc stack instr

/-- CR 702.115a: Executing `.moveZone objs .exile verb mods` in `stepInterpInstr` delegates
directly to `execMoveZone g ctx objs .exile verb mods`, preserving `ctx` unchanged (no
battlefield-return target remapping) and returning `earlyReturn = false`. -/
theorem stepInterpInstr_moveZone_exile (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (objs : ObjectExpr) (verb : ZoneVerb) (mods : MoveMods) :
    stepInterpInstr g ctx queue pc stack (.moveZone objs .exile verb mods) =
      let (g1, conts) := execMoveZone g ctx objs .exile verb mods
      if !conts.isEmpty then
        let stack := (if pc < queue.size then stack.push (.seqRest queue pc) else stack) ++ conts
        (g1, { ctx, queue := #[], pc := 0, stack }, false)
      else (g1, { ctx, queue, pc, stack }, false) := rfl

/-- CR 702.182a: Stepping `.bind v (.create op) body` in `stepInterpInstr` allocates a fresh
`EffectId`, advances `g.nextEffectId`, pushes `.bindClose v startIdx id body none` (above any
remaining `.seqRest`), sets `ctx.oneShotEffectId := id`, and queues `#[.create op]`. -/
theorem stepInterpInstr_bind_create (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (v : VarId) (op : CreateOp) (body : Instruction) :
    stepInterpInstr g ctx queue pc stack (.bind v (.create op) body) =
      let id : EffectId := ⟨max 1 g.nextEffectId⟩
      let g1 := g.change (.nextEffectId (id.raw + 1))
      let startIdx := g1.events.size
      let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
      let stack := stack.push (.bindClose v startIdx id body none)
      let ctx := { ctx with oneShotEffectId := id }
      (g1, { ctx, queue := #[.create op], pc := 0, stack }, false) := by
  unfold stepInterpInstr stepInterpBind
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- CR 702.182a / CR 701.3a–b: Stepping `.permanent (.attach attExpr toExpr chooseFromPool)` in
`stepInterpInstr` delegates directly to `execPermanent g ctx (.attach attExpr toExpr chooseFromPool)`
and pushes any returned continuations when non-empty. -/
theorem stepInterpInstr_permanent_attach (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (attExpr toExpr : ObjectExpr) (chooseFromPool : Bool) :
    stepInterpInstr g ctx queue pc stack (.permanent (.attach attExpr toExpr chooseFromPool)) =
      let (g1, ov?, conts) := execPermanent g ctx (.attach attExpr toExpr chooseFromPool)
      let (g2, stack) :=
        match ov? with
        | some ov => deliverStepOutcomeOverride g1 stack ov
        | none => (g1, stack)
      if !conts.isEmpty then
        let stack := (if pc < queue.size then stack.push (.seqRest queue pc) else stack) ++ conts
        (g2, { ctx, queue := #[], pc := 0, stack }, false)
      else (g2, { ctx, queue, pc, stack }, false) := rfl

end Game
end Mtg.Engine
