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

private partial def evalCondWithCtx (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (cond : Condition) : Bool :=
  match cond with
  | .exists .this =>
    (ctx.sourceId.bind g.findObject?).any (·.isOnBattlefield)
  | .castPred (.castFrom .graveyard .this _) =>
    ctx.castFromGraveyard || EvalExpr.evalCondition g env cond
  | .castPred (.castFrom .hand .this _) =>
    if ctx.castFromGraveyard then false else EvalExpr.evalCondition g env cond
  | .castPred (.wasKicked .this) =>
    ctx.kicked || EvalExpr.evalCondition g env cond
  | .castPred (.giftPromised .this) =>
    ctx.giftPromised || EvalExpr.evalCondition g env cond
  | .not inner => !evalCondWithCtx g env ctx inner
  | .all #[.exists .this, .forAll .this _] => EvalExpr.evalCondition g env cond
  | .all cs => cs.all (evalCondWithCtx g env ctx)
  | .any cs => cs.any (evalCondWithCtx g env ctx)
  | _ => EvalExpr.evalCondition g env cond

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
        | v => v
    }
  }
  let frozenSpec := tr.mapTargetSpec eff.targets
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
  { eff with targets := { frozenSpec with slots := frozenSpec.slots.map resolveXBound } }

/-- Execute one `Instruction` in the resumable continuation-stack machine.
Returns `(g', nextState, earlyReturn)` where `earlyReturn = true` immediately
yields `g'` from `resumeInterpreter` (used for SBA-paused re-queueing). -/
def stepInterpInstr (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (instr : Instruction) :
    Game × InterpState × Bool := Id.run do
  let mut g := g
  let mut ctx := ctx
  let mut queue := queue
  let mut pc := pc
  let mut stack := stack
  match instr with
    | .noop => pure ()
    | .seq steps =>
      let env := interpEnv g ctx
      match steps.toList with
      | [exileStep@(.moveZone _ .exile .exile _),
         inspStep@(.player (.inspectLibrary _))] =>
        if pc < queue.size then stack := stack.push (.seqRest queue pc)
        let id : EffectId := ⟨max 1 g.nextEffectId⟩
        g := g.change (.nextEffectId (id.raw + 1))
        stack := stack.push (.seqRest #[inspStep] 0 true)
        ctx := { ctx with oneShotEffectId := id }
        queue := #[exileStep]; pc := 0
      | [loseStep@(.life (.lose ..)),
         gainStep@(.life (.gain ..)),
         planStep@(.permanent (.modifyCounters (.put .plan (.const 1)) .this none))] =>
        if pc < queue.size then stack := stack.push (.seqRest queue pc)
        stack := stack.push (.seqRest #[planStep] 0 true)
        queue := #[loseStep, gainStep]; pc := 0
      | [.stack (.mayCastOrPlay .this { duration := .whileInZone .this .exile, landsAllowed := false, .. }),
         .installEffect (.applyContinuous (.whileInZone .this .exile) (.target 0) (.grantActivated _))]
      | [.installEffect (.applyContinuous (.whileInZone .this .exile) (.target 0) (.grantActivated _)),
         .stack (.mayCastOrPlay .this { duration := .whileInZone .this .exile, landsAllowed := false, .. })] =>
        match ctx.sourceId.bind (fun id => g.followMovedToZone? id (· == Zone.exile)) with
        | none => pure ()
        | some card =>
          let targets := resolveLiveObjects g env (.target 0)
          g := g.withBatch none fun g =>
            let perm : PlayPermission := { player := ctx.controller, whileExiled := true, landsAllowed := false }
            let g := (g.createEffect (.playPermission card.id perm)).logMsg
              s!"{(g.player ctx.controller).name} may cast {g.name card} for as long as it remains exiled"
            targets.foldl (fun g land =>
              if land.isOnBattlefield then
                let g := g.createEffect (.colorlessGrantUntilCast land.id card.id)
                g.logMsg s!"{g.name land} gains \"\{T}: Add \{C}\{C}\" until {g.name card} is cast from exile"
              else g) g
      | [.permanent (.modifyCounters (.put .influence (.const 1)) .this _),
         .player (.scry .you (.const 2)),
         step3@(.optional (.target 0) none (.player (.drawCards .you (.const 1))) _ _)] =>
        -- Palantír of Orthanc: illegal opponent target skips influence, scry, draw, and mill.
        let opp? := (EvalExpr.evalPlayer g env (.target 0))[0]?
        match ctx.sourceId with
        | some sid =>
          let before := ((g.findObject? sid).map (·.status.influence)).getD 0
          let (g1, ok) := g.putPalantirInfluence sid opp?
          g := g1
          match ok with
          | none => pure ()
          | some none =>
            g := g.chainWork (.finishPostStep (.logInfluenceThenScryTwo sid before))
            if pc < queue.size then stack := stack.push (.seqRest queue pc)
            queue := #[step3]; pc := 0
          | some (some _) =>
            if let some src := g.findObject? sid then
              g := g.beginScry (g.you src) 2
            if pc < queue.size then stack := stack.push (.seqRest queue pc)
            queue := #[step3]; pc := 0
        | none => pure ()
      | _ =>
        if !steps.isEmpty then
          if pc < queue.size then
            stack := stack.push (.seqRest queue pc)
          queue := steps; pc := 0
    | .bind v step body =>
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      if g.sbaPaused && (match step with
          | .player (.inspectLibrary { source := .revealUntil _ _ _ true, .. }) => true
          | _ => false) then
        if pc < queue.size then stack := stack.push (.seqRest queue pc)
        g := g.chainTask (.interp { ctx, queue := #[.bind v step body], stack })
        return (g, { ctx, queue, pc, stack }, true)
      let isSacEachBeast : Bool :=
        match step, body with
        | .forEach (.eachPlayer .any) _ (.moveZone _ .graveyard .sacrifice _),
          .ifCond (.exists (.filter (.stepObjects v') (.controlledBy .you)))
            (.create (.tokens .you (.const 1) tok _)) .noop =>
          v == v' && tok == .beast44trample
        | _, _ => false
      if isSacEachBeast then
        if pc < queue.size then stack := stack.push (.seqRest queue pc)
        queue := #[]; pc := 0
        stack := stack.push (.collectPlayersChoice
          (.sacrificeCreatures (.hasType .creature) (allowEmptyMsg := false)
            (createBeastFor? := some ctx.controller))
          none g.apnapOrder #[])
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
          .seq #[.stack (.mayCastOrPlay (.stepObjects v1) { freeCast := true, castNow := true, maxTotalManaValue? := some maxExpr, .. }),
                 .moveZone (.stepObjects v2) (.library .owner .bottomRandom) .put _] =>
          if v == v1 && v == v2 then
            let n := (EvalExpr.evalValue g env nExpr).toNat
            let maxMv := EvalExpr.evalValue g env maxExpr
            (true, g.beginMayCastFromLooked ctx.controller n maxMv)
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
        g := handledSpecial.2
      else
        let (g', eid) : Game × EffectId :=
          let id : EffectId := ⟨max 1 g.nextEffectId⟩
          (g.change (.nextEffectId (id.raw + 1)), id)
        g := g'
        let startIdx := g.events.size
        if pc < queue.size then
          stack := stack.push (.seqRest queue pc)
        stack := stack.push (.bindClose v startIdx eid body none)
        ctx := { ctx with oneShotEffectId := eid }
        queue := #[step]; pc := 0
    | .ifCond cond thenBranch elseBranch =>
      let env := interpEnv g ctx
      let holds := evalCondWithCtx g env ctx cond
      if holds then
        -- Mark optionalOnceActed eagerly only for non-optional bodies;
        -- optional bodies record it upon acceptance via `BoolChoiceGuard.optionalOnceSource?`.
        if cond == .turnHistory .optionalOnceUnusedThisTurn &&
            (match thenBranch with | .optional .. => false | _ => true) then
          if let some sid := ctx.sourceId then
            g := g.record (GameEvent.optionalOnceActed g.turnNumber ctx.controller sid (cause := some (interpCause g ctx)))
        match cond, thenBranch with
        | .exists oe, .queueReflexiveTrigger _ =>
          if ctx.lastKnownPower.isNone then
            let n := (EvalExpr.evalObjects g env oe).size
            ctx := { ctx with lastKnownPower := some (Int.ofNat n) }
        | .stepSucceeded v, .queueReflexiveTrigger _ =>
          if ctx.lastKnownPower.isNone then
            if let some (_, out) := g.currentStepEnv.find? (·.1 == v) then
              let n := if out.movedCount > 0 then out.movedCount else out.objects.size
              if n > 0 then ctx := { ctx with lastKnownPower := some (Int.ofNat n) }
        | _, _ => pure ()
        if pc < queue.size then
          stack := stack.push (.seqRest queue pc)
        queue := #[thenBranch]; pc := 0
      else if elseBranch != .noop then
        if pc < queue.size then
          stack := stack.push (.seqRest queue pc)
        queue := #[elseBranch]; pc := 0
      else
        if cond == TriggeredAbility.condSourceHarnessed then
          g := g.logMsg s!"{g.effectSourceName ctx.sourceId} is not harnessed"
        else if cond == .cmp .ge (.objectStat .power .this) (.const 4) then
          g := g.logMsg s!"{g.effectSourceName ctx.sourceId}'s power is not 4 or greater"
        else if cond == .exists (.target 0) && ctx.targets.isEmpty then
          match thenBranch with
          | .seq #[.moveZone (.target 0) .graveyard .destroy _, .player (.amass ..), _] =>
            g := g.logMsg "No target was chosen. Its controller is undefined and no player amasses Goblins."
          | _ => pure ()
    | .forEach iter v body =>
      let env := interpEnv g ctx
      if pc < queue.size then
        stack := stack.push (.seqRest queue pc)
      match iter with
      | .eachPlayer pf =>
        let ps := EvalExpr.evalPlayerFilter g env pf
        let isWorldsMove (m : Instruction) : Bool :=
          match m with
          | .moveZone (.inZones (.handOf (.stepPlayers v2)) pred)
              (.battlefield (.player (.stepPlayers v3))) .put { choice? := some { count := .anyNumber, .. }, .. } =>
            v == v2 && v == v3 &&
              (pred == .hasType .creature || pred == .all #[.hasType .creature, .isKind .card])
          | _ => false
        let isWorldsSimultaneous : Bool :=
          match pf, body with
          | .any, .optional (.stepPlayers v1) none inner .noop _ => v == v1 && isWorldsMove inner
          | .any, inner => isWorldsMove inner
          | _, _ => false
        let isSingleUnfilteredSac (ch : MoveChoiceSpec) : Bool :=
          ch.count == .exact (.const 1) && ch.filter?.isNone &&
            ch.extremeMetric?.isNone && !ch.invertSelection && !ch.atRandom &&
            ch.chooser == .player (.stepPlayers v)
        let isSacEachCreature : Bool :=
          match pf, body with
          | .any, .moveZone (.inZones .battlefield (.all #[
              .hasType .creature, .controlledBy (.ofExpr (.stepPlayers v2))]))
              .graveyard .sacrifice { choice? := some ch, .. }
          | .opponent, .moveZone (.inZones .battlefield (.all #[
              .hasType .creature, .controlledBy (.ofExpr (.stepPlayers v2))]))
              .graveyard .sacrifice { choice? := some ch, .. } =>
            v == v2 && isSingleUnfilteredSac ch
          | _, _ => false
        let isNontokenSacEach : Bool :=
          match pf, body with
          | .opponent, .moveZone (.inZones .battlefield (.all #[
              .hasType .creature, .isToken false, .controlledBy (.ofExpr (.stepPlayers v2))]))
              .graveyard .sacrifice { choice? := some ch, .. }
          | .opponent, .moveZone (.inZones .battlefield (.all #[
              .isToken false, .hasType .creature, .controlledBy (.ofExpr (.stepPlayers v2))]))
              .graveyard .sacrifice { choice? := some ch, .. } =>
            v == v2 && isSingleUnfilteredSac ch
          | _, _ => false
        let isSacDamagersEach : Bool :=
          match pf, body with
          | .opponent, .moveZone (.inZones .battlefield (.all #[
              .hasType .creature, .controlledBy (.ofExpr (.stepPlayers v2)),
              .history (.dealtDamageThisTurn true (some (.player .you)) true)]))
              .graveyard .sacrifice { choice? := some ch, .. } =>
            v == v2 && isSingleUnfilteredSac ch
          | _, _ => false
        let wheelDrawExpr? : Option ValueExpr :=
          match pf, body with
          | .any, .optional (.stepPlayers v1) none
              (.seq #[.moveZone (.inZones (.handOf (.stepPlayers v2)) .anyObject) .graveyard .discard _,
                      .player (.drawCards (.stepPlayers v3) amtExpr)]) .noop _ =>
            if v == v1 && v == v2 && v == v3 then some amtExpr else none
          | _, _ => none
        if isWorldsSimultaneous then
          let order :=
            let apnap := g.apnapOrder
            if apnap.isEmpty then #[ctx.controller] else apnap
          stack := stack.push (.collectPlayersChoice (.worldsPutCreatures ⟨0⟩) none order #[])
          queue := #[]; pc := 0
        else if isSacEachCreature then
          let order := if pf == .any then g.apnapOrder else ps
          stack := stack.push (.collectPlayersChoice (.sacrificeCreatures (.hasType .creature)) none order #[])
          queue := #[]; pc := 0
        else if isNontokenSacEach then
          stack := stack.push (.collectPlayersChoice
            (.sacrificeCreatures (.all #[.hasType .creature, .isToken false]) (allowEmptyMsg := false))
            none ps #[])
          queue := #[]; pc := 0
        else if isSacDamagersEach then
          let pred : ObjectPred :=
            .all #[.hasType .creature, .history (.dealtDamageThisTurn true (some (.player .you)) true)]
          stack := stack.push (.collectPlayersChoice (.sacrificeCreatures pred (allowEmptyMsg := true)) none ps #[])
          queue := #[]; pc := 0
        else
          match wheelDrawExpr? with
          | some amtExpr =>
            let n := (EvalExpr.evalValue g env amtExpr).toNat
            let psLiving := ps.filter g.stillInGame
            if !psLiving.isEmpty then
              stack := stack.push (.collectPlayersChoice (.mayWheel n) none psLiving #[])
            queue := #[]; pc := 0
          | none =>
            let collectDiscardSpec? : Option (Nat × Option (Nat × ObjectPred × Instruction)) :=
              match body with
              | .bind vDisc
                  (.moveZone (.inZones (.handOf (.stepPlayers v1)) .anyObject) .graveyard .discard
                    { choice? := some { count := .exact (.const n), atRandom := false, filter? := none, unlessMatching? := none, .. }, .. })
                  (.ifCond (.cmp .lt (.aggregate .count .one (.filter (.stepObjects vDisc') matchPred)) (.const m))
                    follow .noop) =>
                if v == v1 && vDisc == vDisc' && n > 0 && m ≥ 0 then
                  some (n.toNat, some (m.toNat, matchPred, follow))
                else none
              | _ => none
            match collectDiscardSpec? with
            | some (n, afterBatch?) =>
              stack := stack.push (.collectPlayersChoice (.discardCards n n afterBatch?) none ps #[])
              queue := #[]; pc := 0
            | none =>
              match ps[0]? with
              | none => queue := #[]; pc := 0
              | some p0 =>
                let rem := ps.extract 1 ps.size
                if !rem.isEmpty then
                  stack := stack.push (.forEachPlayerRest v rem body)
                g := g.change (.bindStepOutcome v { players := #[p0], succeeded := true })
                queue := #[body]; pc := 0
      | .eachObject oe =>
        let oids := resolveObjectIds g env oe
        let batchCopy? : Option (PlayerExpr × Array CopyModification) :=
          match body with
          | .create (.tokens whoExpr (.const 1) (.copyOf (.stepObjects v') copyMods) tokMods) =>
            if v == v' && tokMods == {} then some (whoExpr, copyMods) else none
          | _ => none
        match batchCopy? with
        | some (whoExpr, copyMods) =>
          let cause := interpCause g ctx
          let pids := EvalExpr.evalPlayer g env whoExpr
          for p in pids do
            if g.stillInGame p && !oids.isEmpty then
              let startEventIdx := g.events.size
              let snapshots : Array CardDef := oids.filterMap fun oid =>
                g.resolveTokenPrinted? (.copyOf .this copyMods) ctx.chosenX
                  { env.toStored with sourceId := some oid } (controller := p)
              if !snapshots.isEmpty then
                g := g.withBatch (some cause) fun g =>
                  g.copyNontokenCreaturesStep p snapshots (cause := some cause)
                if g.sbaPaused then
                  g := g.chainTask (.interp {
                    ctx, queue := #[], stack := #[.afterTokensEnter startEventIdx p {} cause] })
                else
                  g := applyAfterTokensEnter g env ctx startEventIdx p {} cause
          queue := #[]; pc := 0
        | none =>
          match oids[0]? with
          | none => queue := #[]; pc := 0
          | some o0 =>
            let rem := oids.extract 1 oids.size
            if !rem.isEmpty then
              stack := stack.push (.forEachObjectRest v rem body)
            g := g.change (.bindStepOutcome v { objects := #[o0], succeeded := true })
            queue := #[body]; pc := 0
      | .eachTargetSlot =>
        queue := #[body]; pc := 0
      | .repeatTimes cntExpr =>
        let n := (EvalExpr.evalValue g env cntExpr).toNat
        if n == 0 then queue := #[]; pc := 0
        else
          if n > 1 then
            stack := stack.push (.repeatRest (n - 1) body)
          queue := #[body]; pc := 0
    | .optional whoExpr cost? onYes onNo maxTimes =>
      let (g1, st1) := stepInterpOptional g ctx queue pc stack whoExpr cost? onYes onNo maxTimes
      return (g1, st1, false)
    | .unlessPays payerExpr cost ifUnpaid =>
      let (g1, st1) := stepInterpUnlessPays g ctx queue pc stack payerExpr cost ifUnpaid
      return (g1, st1, false)
    | .chooseModes spec =>
      let dispatchChosenModes (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
          (pc : Nat) (stack : Array InterpCont) (chosenModes : Array Nat) :
          InterpCtx × Array Instruction × Nat × Array InterpCont :=
        if chosenModes.isEmpty then (ctx, queue, pc, stack)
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
            return acc
          if modeInstrs.isEmpty then (ctx, queue, pc, stack)
          else
            let stack := if pc < queue.size then stack.push (.seqRest queue pc) else stack
            (ctx, modeInstrs, 0, stack)
      if spec.chooseAtResolution && spec.modes.size > 1 then
        if pc < queue.size then stack := stack.push (.seqRest queue pc)
        queue := #[]; pc := 0
        stack := stack.push (.chooseBranch (spec.modes.map (·.body)) false)
        let phrases := String.intercalate " or " (spec.modes.toList.map (·.toNotation))
        let avail := (List.range spec.modes.size).toArray
        g := g.beginResolutionChoice ctx.controller
          (.chooseOption (.mode (.interp false "top" none false 0) avail s!"choose one: {phrases}"))
          s!"{(g.player ctx.controller).name} chooses one: {phrases}"
      else if let some chosenModes := g.resolvingModes then
        let (ctx', q', pc', st') := dispatchChosenModes g ctx queue pc stack chosenModes
        ctx := ctx'; queue := q'; pc := pc'; stack := st'
      else if spec.unusedThisTurn || spec.unusedEver then
        let lifetime := spec.unusedEver
        match ctx.sourceId with
        | none => g := g.logMsg "The ability is removed from the stack with no effect"
        | some sid =>
          let allModes := (List.range spec.modes.size).toArray
          let chosen := if lifetime then g.modesChosenEver sid else g.modesChosenThisTurn sid
          let available := unusedModes chosen allModes
          if available.isEmpty then
            let allDesc := if spec.modes.size == 3 then "all three modes" else "all modes"
            let scopeDesc := if lifetime then "" else " this turn"
            g := g.logMsg s!"{allDesc} have been chosen{scopeDesc}. The ability is removed from the stack with no effect"
          else
            if pc < queue.size then stack := stack.push (.seqRest queue pc)
            queue := #[]; pc := 0
            stack := stack.push (.chooseBranch (spec.modes.map (·.body)) false none (some (sid, lifetime)))
            let prompt :=
              if lifetime then "choose a mode that hasn't been chosen"
              else "choose one that hasn't been chosen this turn"
            let logMsg :=
              if lifetime then s!"{(g.player ctx.controller).name} chooses a mode that hasn't been chosen"
              else s!"{(g.player ctx.controller).name} chooses a mode that hasn't been chosen this turn"
            g := g.beginResolutionChoice ctx.controller
              (.chooseOption (.mode (.interp false "top" none false (available[0]?.getD 0)) available prompt))
              logMsg
      else if spec.maxModes == .chosenX then
        let chosenModes := (ctx.sourceId.map g.modesChosenEver).getD #[]
        let (ctx', q', pc', st') := dispatchChosenModes g ctx queue pc stack chosenModes
        ctx := ctx'; queue := q'; pc := pc'; stack := st'
      else if spec.modes.size > 1 then
        if pc < queue.size then stack := stack.push (.seqRest queue pc)
        queue := #[]; pc := 0
        stack := stack.push (.chooseBranch (spec.modes.map (·.body)) false)
        let phrases := String.intercalate " or " (spec.modes.toList.map (·.toNotation))
        let avail := (List.range spec.modes.size).toArray
        g := g.beginResolutionChoice ctx.controller
          (.chooseOption (.mode (.interp false "top" none false 0) avail s!"choose one: {phrases}"))
          s!"{(g.player ctx.controller).name} chooses one: {phrases}"
      else if let some m0 := spec.modes[0]? then
        if pc < queue.size then
          stack := stack.push (.seqRest queue pc)
        queue := #[m0.body]; pc := 0
    | .queueReflexiveTrigger whenDone =>
      let hasEvtAmt :=
        ctx.lastKnownPower.isSome || (g.resolvingAbility.bind g.lastKnownPowerOf?).isSome
      let eff := freezeReflexiveTargetEffect g (interpEnv g ctx) whenDone.effect
        (freezeEventAmount := hasEvtAmt)
      let boundObj? :=
        (g.currentStepEnv.find? (·.1 == ⟨0⟩)).bind (fun (_, o) => o.objects[0]?)
      let causeId? := boundObj?.orElse (fun _ => ctx.triggerSubjectId)
      g := g.putReflexiveTrigger ctx.controller ctx.sourceId eff
        (causeIds := ctx.triggerSubjectIds) (causeId := causeId?)
        (lastKnownPower := ctx.lastKnownPower) (lastKnownToughness := ctx.lastKnownToughness)
        (pattern := whenDone.pattern) (word := whenDone.word)
    | .moveZone objs dest verb mods =>
      let (g1, conts) := execMoveZone g ctx objs dest verb mods
      g := g1
      if !conts.isEmpty then
        if pc < queue.size then stack := stack.push (.seqRest queue pc)
        queue := #[]; pc := 0
        stack := stack ++ conts
    | .create op =>
      let (g1, conts) := execCreate g ctx op
      g := g1
      if !conts.isEmpty then
        if pc < queue.size then stack := stack.push (.seqRest queue pc)
        queue := #[]; pc := 0
        stack := stack ++ conts
    | .permanent op =>
      let (g1, conts) :=
        match op with
        | .modifyCounters (.put kind countExpr) objs none =>
          let env := interpEnv g ctx
          let live : Array GameObject := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
          if live.size > 1 then
            let n := (EvalExpr.evalValue g env countExpr).toNat
            if n > 0 then
              let cause := interpCause g ctx
              g.withBatchReturn (some cause) fun g =>
                execCounterOpStep g ctx (live.map GameObject.id) (.put kind (.const (Int.ofNat n))) cause
            else (g, #[])
          else
            execPermanent g ctx op
        | _ =>
          execPermanent g ctx op
      g := g1
      if !conts.isEmpty then
        if pc < queue.size then stack := stack.push (.seqRest queue pc)
        queue := #[]; pc := 0
        stack := stack ++ conts
    | .damage op =>
      if g.sbaPaused then
        if pc < queue.size then stack := stack.push (.seqRest queue pc)
        return (g.chainTask (.interp { ctx, queue := #[.damage op], stack }), { ctx, queue, pc, stack }, true)
      let (g1, ov?) := execDamage g ctx op
      g := g1
      if let some ov := ov? then
        let (g2, st') := deliverStepOutcomeOverride g stack ov
        g := g2; stack := st'
    | .life op =>
      g := execLife g ctx op
    | .player op =>
      let fusedScryDraw? : Option (PlayerId × Nat × Nat) :=
        match op, queue[pc]? with
        | .scry whoExpr scryAmt, some (.player (.drawCards whoExpr' drawAmt)) =>
          let env := interpEnv g ctx
          match (EvalExpr.evalPlayer g env whoExpr)[0]? with
          | some p =>
            let drawN := (EvalExpr.evalValue g env drawAmt).toNat
            if whoExpr == whoExpr' && drawN > 0 then
              some (p, (EvalExpr.evalValue g env scryAmt).toNat, drawN)
            else none
          | none => none
        | _, _ => none
      match fusedScryDraw? with
      | some (p, scryN, drawN) =>
        pc := pc + 1
        g := g.scryThenDraw p scryN drawN
      | none =>
        let (g1, ov?, conts) := execPlayer g ctx op
        g := g1
        if let some ov := ov? then
          let (g2, st') := deliverStepOutcomeOverride g stack ov
          g := g2; stack := st'
        if !conts.isEmpty then
          let pushAboveBind := conts.any fun
            | .afterRevealUntilExileLoop .. | .afterRandomObject .. | .afterDiscoverLoop ..
            | .afterDiscoverCast .. | .onObjectsChoice .. | .afterChoosePileSplitter ..
            | .afterChooseExtrapolateOpponent ..
            | .afterInspectBattlefieldMove .. | .afterMoveLoop .. | .afterMayTransform ..
            | .afterLibraryTopBottom .. | .afterExploreLoop .. | .exploreAfterLandMove ..
            | .exploreOfferGraveyard .. | .afterAddManaLoop .. => true
            | _ => false
          match stack.back? with
          | some (bc@(.bindClose ..)) =>
            if pushAboveBind then
              if pc < queue.size then stack := stack.push (.seqRest queue pc)
              queue := #[]; pc := 0
              stack := stack ++ conts
            else stack := (stack.pop ++ conts).push bc
          | _ =>
            if pc < queue.size then stack := stack.push (.seqRest queue pc)
            queue := #[]; pc := 0
            stack := stack ++ conts
    | .turn op =>
      g := execTurn g ctx op
    | .stack op =>
      g := execStack g ctx op
    | .installEffect op =>
      let (g1, ov?) := execInstallEffect g ctx op
      g := g1
      if let some ov := ov? then
        let (g2, st') := deliverStepOutcomeOverride g stack ov
        g := g2; stack := st'
  return (g, { ctx, queue, pc, stack }, false)

end Game
end Mtg.Engine
