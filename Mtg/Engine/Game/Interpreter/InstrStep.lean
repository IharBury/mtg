import Mtg.Engine.Card.PrintOracle
import Mtg.Engine.Game.Interpreter.MoveZone
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Game.Interpreter.DamageLife
import Mtg.Engine.Game.Interpreter.InstallEffect
import Mtg.Engine.Game.Interpreter.Player
import Mtg.Engine.Game.Interpreter.Stack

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
  | .castPred (.castFrom .graveyard .this) =>
    ctx.castFromGraveyard || EvalExpr.evalCondition g env cond
  | .castPred (.castFrom .hand .this) =>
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
      let env := interpEnv g ctx
      let chooser := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
      let openBoolPrompt (prompt logMsg : String) (costOpt : Option CostSpec := none)
          (maxT : Nat := 1) (defAns : BoolDefault := .decline)
          (guard : BoolChoiceGuard := {}) (yesInstr : Instruction := onYes)
          (noInstr : Instruction := onNo) (useAfterCost : Bool := false)
          (thenIf? : Option Instruction := none) :
          Game × Array Instruction × Nat × Array InterpCont :=
        let st1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
        let st2 :=
          match costOpt with
          | some c =>
            if useAfterCost then
              st1.push (.afterOptionalCost whoExpr c yesInstr noInstr g.events.size (maxT - 1))
            else
              st1.push (.onBoolChoice yesInstr noInstr none 1 thenIf?)
          | none => st1.push (.onBoolChoice yesInstr noInstr none 1 thenIf?)
        let g1 := g.beginResolutionChoice chooser
          (.chooseBool prompt (cost? := costOpt) (maxTimes := maxT)
            (defaultAns := defAns) (sourceId := ctx.sourceId) (guard := guard))
          logMsg
        (g1, #[], 0, st2)
      match cost? with
      | some cost =>
        match cost.items.toList with
        | [.behold sub] =>
          if g.stillInGame chooser then
            let bfMatches := ((g.permanentsOf chooser).filter (fun o => g.hasSubtype o sub)).map (·.id)
            let handMatches := (g.player chooser).hand.filter fun id =>
              (g.findObject? id).any fun o => isDiscardableCard o && g.hasSubtype o sub
            let cands := bfMatches ++ handMatches
            if cands.isEmpty then
              g := g.logMsg s!"{(g.player chooser).name} does not behold a {sub}"
              if onNo != .noop then
                if pc < queue.size then stack := stack.push (.seqRest queue pc)
                queue := #[onNo]; pc := 0
            else
              let beholdCause := interpCause g ctx
              if pc < queue.size then stack := stack.push (.seqRest queue pc)
              queue := #[]; pc := 0
              stack := stack.push (.onObjectsChoice (.beholdQuality chooser sub onYes onNo beholdCause))
              g := g.beginResolutionChoice chooser
                (.chooseObjects {
                  candidates := cands
                  prompt := s!"may behold a {sub} (choose a {sub} you control or reveal one from your hand), or decline"
                  policy := .range 0 1 true
                  defaultPick := .first 1
                  action := .resumeInterp
                })
                s!"{(g.player chooser).name} may behold a {sub}"
        | [.mana mc] =>
          let isUltron := match onYes with
            | .bind _ (.create (.tokens _ (.const 1) (.copyOf .triggerSubject _) _)) _ => true
            | _ => false
          if isUltron && ctx.triggerSubjectId.isNone then
            if let some (Target.permanent artId) := ctx.targets[0]? then
              ctx := { ctx with triggerSubjectId := some artId }
          let pureGen := mc.symbols.all fun | .generic _ => true | _ => false
          let isDraw1Gen := pureGen && onYes == .player (.drawCards .you (.const 1))
          let isExtort := mc == { symbols := #[.hybrid .white .black] }
          let isRefl := match onYes with | .queueReflexiveTrigger _ => true | _ => false
          let timesStr := if maxTimes > 1 then s!" up to {maxTimes} times" else ""
          let shown := toString mc
          let defAns : BoolDefault :=
            if isUltron then .decline
            else if isDraw1Gen then .payManaForAgent
            else .acceptIfPayable
          let declLog? : Option String :=
            if isRefl then some "The cost isn't paid. The reflexive ability doesn't trigger."
            else if isExtort then some "Extort is not paid"
            else if isUltron then some s!"{(g.player chooser).name} doesn't pay {mc}"
            else none
          let prompt :=
            if isExtort then "may pay {W/B} (extort)"
            else if isDraw1Gen then s!"may pay {shown} to draw a card"
            else s!"may pay {shown}{timesStr}"
          let logMsg :=
            if isExtort then s!"{(g.player chooser).name} may pay \{W/B} (extort)"
            else if isDraw1Gen then s!"{(g.player chooser).name} may pay {shown} to draw a card"
            else s!"{(g.player chooser).name} may pay {shown}{timesStr}"
          let (g1, q1, pc1, st1) := openBoolPrompt prompt logMsg (some cost) maxTimes defAns
            { declineLog? := declLog? } (useAfterCost := true)
          g := g1; queue := q1; pc := pc1; stack := st1
        | [.tapSelf] =>
          if let some sid := ctx.sourceId then
            if (g.findObject? sid).any (fun o => o.isOnBattlefield && !o.status.tapped) then
              let srcName := g.effectSourceName (some sid)
              let (g1, q1, pc1, st1) := openBoolPrompt s!"may tap {srcName} (accept), or decline"
                s!"{(g.player chooser).name} may tap {srcName}" (some cost) 1 .decline
                { liveOnBattlefield := #[sid], untappedSource? := some sid } (useAfterCost := true)
              g := g1; queue := q1; pc := pc1; stack := st1
        | [.removeCounters _ (some .plusOnePlusOne) .self] =>
          if let some src := ctx.sourceId.bind g.findObject? then
            if src.isOnBattlefield && src.status.plusOnePlusOne > 0 then
              let (g1, q1, pc1, st1) := openBoolPrompt
                s!"may remove a +1/+1 counter from {g.name src} (accept), or decline"
                s!"{(g.player chooser).name} may remove a +1/+1 counter from {g.name src}"
                (some cost) 1 .decline
                { liveOnBattlefield := #[src.id], counterOnSource? := some (src.id, .plusOnePlusOne) }
                (useAfterCost := true)
              g := g1; queue := q1; pc := pc1; stack := st1
        | [.payLife amtExpr] =>
          let n := (EvalExpr.evalValue g env amtExpr).toNat
          let isKingpin :=
            match onYes with
            | .installEffect (.applyRule .untilEndOfTurn (.combat (.assignCombatDamageByToughness ..))) => true
            | _ => false
          if g.canPayLife chooser n then
            let frozenCost : CostSpec := { cost with items := #[.payLife (.const (Int.ofNat n))] }
            let declLog? : Option String :=
              if isKingpin then some "The Kingpin's cost wasn't paid"
              else some s!"{(g.player chooser).name} declines to pay {n} life"
            let logMsg :=
              if isKingpin then s!"You may pay {n} life"
              else s!"{(g.player chooser).name} may pay {n} life"
            let (g1, q1, pc1, st1) := openBoolPrompt
              s!"may pay {n} life (accept), or decline"
              logMsg
              (some frozenCost) maxTimes .decline
              { declineLog? := declLog? }
              (useAfterCost := true)
            g := g1; queue := q1; pc := pc1; stack := st1
          else
            g := g.logMsg (if isKingpin then "The Kingpin's cost wasn't paid"
              else s!"{(g.player chooser).name} declines to pay {n} life")
            if onNo != .noop then
              if pc < queue.size then stack := stack.push (.seqRest queue pc)
              queue := #[onNo]; pc := 0
        | .exile _ .stack .self :: _ =>
          if let some spell := g.resolvingSpell.bind g.findObject? then
            if spell.zone == .stack && !spell.isCopy &&
                (g.graveyardCardsNamed chooser "Sphinx's Approach").size ≥ 4 then
              let (g1, q1, pc1, st1) := openBoolPrompt
                "may exile Sphinx's Approach and four cards named Sphinx's Approach from your graveyard (accept), or decline"
                s!"{(g.player chooser).name} may exile Sphinx's Approach and four cards named Sphinx's Approach"
                (some cost) 1 .accept {} (useAfterCost := true)
              g := g1; queue := q1; pc := pc1; stack := st1
        | _ =>
          let nonManaPicks? : Option (Array CostPick) :=
            if cost.hasMana then none
            else
              match splitResolutionNonManaCost cost with
              | some (direct, picks) => if direct.isEmpty && !picks.isEmpty then some picks else none
              | none => none
          match nonManaPicks? with
          | some picks =>
            let pick := picks[0]!
            let restPicks := picks.extract 1 picks.size
            let need := pick.count
            let isSingleDiscardDraw :=
              picks.size == 1 && need == 1 && onNo == .noop && maxTimes == 1 && cost.bindVar?.isNone &&
                chooser == ctx.controller &&
                (match pick with | .custom (.discard _ .hand) => true | _ => false) &&
                (match onYes with | .player (.drawCards .you (.const _)) => true | _ => false)
            if isSingleDiscardDraw then
              let n := match onYes with | .player (.drawCards _ (.const k)) => k.toNat | _ => 1
              g := g.beginMayDiscardDraw chooser n
            else
              let cands := g.costPickCandidates chooser ctx.sourceId pick
              if cands.size ≥ need && g.costPicksPayable chooser ctx.sourceId picks then
                let isSacArtOrDisc := cost == CostSpec.sacrificeArtifactOrDiscardCard
                let isOrPick := match pick with | .custom (.or _) => true | _ => false
                let isDiscPick := match pick with | .custom (.discard ..) => true | _ => false
                if pc < queue.size then stack := stack.push (.seqRest queue pc)
                queue := #[]; pc := 0
                stack := stack.push (.afterOptionalCost whoExpr cost onYes onNo g.events.size (maxTimes - 1))
                g := g.beginResolutionChoice chooser
                  (.chooseObjects {
                    candidates := cands
                    prompt := s!"may {pick.phrase}, or decline"
                    policy := .costPick pick ctx.sourceId (canDecline := true)
                    defaultPick := if isSacArtOrDisc then .agentArtifactOrLastHand else .decline
                    action := .payPickThen pick .noop ctx.sourceId restPicks 1
                    acceptSacrificeAlias := pick.isBfSacRemoval || isOrPick
                    acceptDiscardAlias := isDiscPick || isOrPick
                    liveZone? := if pick.isBfSacRemoval && !isOrPick then some .battlefield else none
                  })
                  s!"{(g.player chooser).name} may {pick.phrase}"
              else if onNo != .noop then
                if pc < queue.size then stack := stack.push (.seqRest queue pc)
                queue := #[onNo]; pc := 0
          | none =>
            if !cost.hasMana && !g.canPayResolutionNonManaCost chooser cost ctx.sourceId then
              if onNo != .noop then
                if pc < queue.size then stack := stack.push (.seqRest queue pc)
                queue := #[onNo]; pc := 0
            else
              let (g1, q1, pc1, st1) := openBoolPrompt s!"may pay {cost.toNotation} (accept), or decline"
                s!"{(g.player chooser).name} may pay {cost.toNotation}"
                (some cost) maxTimes .decline {} (useAfterCost := true)
              g := g1; queue := q1; pc := pc1; stack := st1
      | none =>
        let topOrBot? : Bool :=
          match onYes, onNo with
          | .seq #[.moveZone (.target 0) (.library .owner .top false) .put _, .damage ..],
            .moveZone (.target 0) (.library .owner .bottom false) .put _ => true
          | .moveZone (.target 0) (.library .owner .top false) .put _,
            .moveZone (.target 0) (.library .owner .bottom false) .put _ => true
          | _, _ => false
        let handPutSpec? : Option (Option (VarId × Instruction) × ObjectPred × MoveMods) :=
          if chooser != ctx.controller then none
          else
            match onYes with
            | .moveZone (.inZones zs pred) (.battlefield .controller) .put mods =>
              if zs == .yourHand || zs == .handOf .you then some (none, pred, mods) else none
            | .bind v (.moveZone (.inZones zs pred) (.battlefield .controller) .put mods) body =>
              if zs == .yourHand || zs == .handOf .you then some (some (v, body), pred, mods) else none
            | _ => none
        let isHeroTopExile : Bool :=
          match onYes with
          | .bind _ (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile { grantPlayPerm? := some _, .. })
              (.ifCond (.exists (.filter (.stepObjects _) (.hasSubtype (.literal sub)))) _ .noop) =>
            sub == CardSubtype.hero
          | _ => false
        if topOrBot? then
          if let some o := (resolveLiveObjects g env (.target 0))[0]? then
            if o.isOnBattlefield then
              if pc < queue.size then stack := stack.push (.seqRest queue pc)
              queue := #[]; pc := 0
              stack := stack.push (.chooseBranch #[onYes, onNo] true)
              g := g.beginResolutionChoice o.owner
                (.chooseOption (.mode (.interp true "top" (some o.id) false 1 (some o.owner)) #[0, 1]
                  s!"put {g.name o} on top or bottom of your library"))
                s!"{(g.player o.owner).name} may put {g.name o} on top of their library"
        else if let some (bindBody?, pred, mods) := handPutSpec? then
          let isArt := pred == .hasType .artifact
          let isLand := pred == .hasType .land
          let isPlainSingleHandPut : Bool :=
            !moveModsHasExtraEnterMods mods &&
              match mods.choice? with
              | none => true
              | some ch =>
                let (lo, hi) := evalInterpCountRange g env ch.count
                lo ≤ 1 && hi == 1 && ch.filter?.isNone && ch.extremeMetric?.isNone &&
                  !ch.revealFirst && !ch.invertSelection && !ch.atRandom
          if isPlainSingleHandPut then
            let eligible := (g.player chooser).hand.filter fun id =>
              (g.findObject? id).any fun o => isDiscardableCard o && EvalExpr.evalObjectPred g env (.live o) pred
            if eligible.isEmpty then
              if onNo != .noop then
                if pc < queue.size then stack := stack.push (.seqRest queue pc)
                queue := #[onNo]; pc := 0
            else
              if pc < queue.size then stack := stack.push (.seqRest queue pc)
              queue := #[]; pc := 0
              match bindBody?, onNo != .noop with
              | some (v, body), false =>
                let id : EffectId := ⟨max 1 g.nextEffectId⟩
                g := g.change (.nextEffectId (id.raw + 1))
                stack := stack.push (.bindClose v g.events.size id body none)
                ctx := { ctx with oneShotEffectId := id }
              | some (v, body), true =>
                let id : EffectId := ⟨max 1 g.nextEffectId⟩
                g := g.change (.nextEffectId (id.raw + 1))
                stack := stack.push (.ifStepSucceeded g.events.size id body onNo (some v))
                ctx := { ctx with oneShotEffectId := id }
              | none, true =>
                let id : EffectId := ⟨max 1 g.nextEffectId⟩
                g := g.change (.nextEffectId (id.raw + 1))
                stack := stack.push (.ifStepSucceeded g.events.size id .noop onNo none)
                ctx := { ctx with oneShotEffectId := id }
              | none, false => pure ()
              let prompt :=
                if isLand && mods.tapped then "may put a land card from your hand onto the battlefield tapped, or decline"
                else if isArt then "may put an artifact card from your hand onto the battlefield, or decline"
                else "may put a matching card from your hand onto the battlefield, or decline"
              let logMsg :=
                if isLand && mods.tapped then s!"{(g.player chooser).name} may put a land card from their hand onto the battlefield tapped"
                else if isArt then s!"{(g.player chooser).name} may put an artifact card from their hand onto the battlefield"
                else s!"{(g.player chooser).name} may put a card from their hand onto the battlefield"
              g := g.beginResolutionChoice chooser
                (.chooseObjects {
                  candidates := eligible
                  prompt
                  policy := .range 0 1 true
                  defaultPick := if isArt || (isLand && mods.tapped) then .agentFirst 1 else .decline
                  action := .putFromHand (tapped := mods.tapped) (isArtifact := isArt)
                  acceptCastAlias := isArt || isLand
                  liveZone? := some .hand
                })
                logMsg
          else
            let handObjs0 := (g.player chooser).hand.filterMap fun id =>
              (g.findObject? id).filter fun o => isDiscardableCard o && EvalExpr.evalObjectPred g env (.live o) pred
            let handObjs1 :=
              match mods.choice?.bind (·.filter?) with
              | some fp => handObjs0.filter fun o => EvalExpr.evalObjectPred g env (.live o) fp
              | none => handObjs0
            let handObjs :=
              match mods.choice?.bind (·.extremeMetric?) with
              | some (wantMax, metric) => filterExtremeMetric g handObjs1 wantMax metric
              | none => handObjs1
            let (loRaw, hiRaw) :=
              match mods.choice? with
              | some ch => evalInterpCountRange g env ch.count
              | none => (0, 1)
            let hiEff := min hiRaw handObjs.size
            if handObjs.isEmpty || hiEff == 0 || loRaw > handObjs.size then
              if onNo != .noop then
                if pc < queue.size then stack := stack.push (.seqRest queue pc)
                queue := #[onNo]; pc := 0
            else
              let loEff := if loRaw ≤ 1 then 0 else loRaw
              if pc < queue.size then stack := stack.push (.seqRest queue pc)
              queue := #[]; pc := 0
              match bindBody?, onNo != .noop with
              | some (v, body), false =>
                let id : EffectId := ⟨max 1 g.nextEffectId⟩
                g := g.change (.nextEffectId (id.raw + 1))
                stack := stack.push (.bindClose v g.events.size id body none)
                ctx := { ctx with oneShotEffectId := id }
              | some (v, body), true =>
                let id : EffectId := ⟨max 1 g.nextEffectId⟩
                g := g.change (.nextEffectId (id.raw + 1))
                stack := stack.push (.ifStepSucceeded g.events.size id body onNo (some v))
                ctx := { ctx with oneShotEffectId := id }
              | none, true =>
                let id : EffectId := ⟨max 1 g.nextEffectId⟩
                g := g.change (.nextEffectId (id.raw + 1))
                stack := stack.push (.ifStepSucceeded g.events.size id .noop onNo none)
                ctx := { ctx with oneShotEffectId := id }
              | none, false => pure ()
              let moveCause := interpCause g ctx
              let tappedTxt := if mods.tapped then " tapped" else ""
              let cardLabel :=
                if isLand then "land card"
                else if isArt then "artifact card"
                else "matching card"
              let prompt :=
                if hiEff == 1 then
                  s!"may put a {cardLabel} from your hand onto the battlefield{tappedTxt}, or decline"
                else if loEff > 0 && loEff == hiEff then
                  s!"may put {loEff} {cardLabel}s from your hand onto the battlefield{tappedTxt}, or decline"
                else
                  s!"may put up to {hiEff} {cardLabel}(s) from your hand onto the battlefield{tappedTxt}, or decline"
              let logMsg :=
                if hiEff == 1 then
                  s!"{(g.player chooser).name} may put a {cardLabel} from their hand onto the battlefield{tappedTxt}"
                else
                  s!"{(g.player chooser).name} may put up to {hiEff} {cardLabel}(s) from their hand onto the battlefield{tappedTxt}"
              stack := stack.push (.onObjectsChoice
                (.moveObjects (.battlefield .controller) .put { mods with choice? := none } #[] moveCause))
              g := g.beginResolutionChoice chooser
                (.chooseObjects {
                  candidates := handObjs.map (·.id)
                  prompt
                  policy := .range loEff hiEff true
                  defaultPick := if loEff == 0 && hiEff == 1 && (isArt || (isLand && mods.tapped)) then .agentFirst 1 else .decline
                  action := .resumeInterp
                  acceptCastAlias := (isArt || isLand) && hiEff == 1
                  liveZone? := some .hand
                })
                logMsg
        else if isHeroTopExile then
          let (g1, q1, pc1, st1) := openBoolPrompt
            "may exile the top card of your library (accept), or decline"
            "You may exile the top card of your library"
            none 1 .accept
            { declineLog? := some s!"{(g.player chooser).name} doesn't exile the top card" }
          g := g1; queue := q1; pc := pc1; stack := st1
        else
          match onYes, onNo with
          | .player (.drawCards .you (.const 1)),
            .bind _ (.moveZone (.topOfLibrary _ (.counterCount (some .influence) .this)) .graveyard .mill _) _ =>
            if !g.stillInGame ctx.controller then pure ()
            else if !g.stillInGame chooser then
              if pc < queue.size then stack := stack.push (.seqRest queue pc)
              queue := #[onNo]; pc := 0
            else
              let (g1, q1, pc1, st1) := openBoolPrompt
                s!"may have {(g.player ctx.controller).name} draw a card (accept), or decline"
                s!"{(g.player chooser).name} may have {(g.player ctx.controller).name} draw a card"
                none 1 .decline { subjectPlayer? := some ctx.controller }
              g := g1; queue := q1; pc := pc1; stack := st1
          | .damage (.deal .this (.targetSlot 0) .eventAmount _), .noop =>
            if g.loggedSheHulkDealtDamage then
              g := g.logMsg "The Sensational She-Hulk already dealt damage this turn. The ability has no effect."
            else if let some tgt := ctx.targets[0]? then
              let amt := env.eventAmount
              if amt > 0 then
                if pc < queue.size then stack := stack.push (.seqRest queue pc)
                queue := #[]; pc := 0
                stack := stack.push (.afterSheHulkDamage chooser g.events.size ctx.sourceId)
                stack := stack.push (.onBoolChoice onYes .noop)
                g := g.beginResolutionChoice chooser
                  (.chooseBool s!"may have {g.effectSourceName ctx.sourceId} deal {amt} damage (accept), or decline"
                    (defaultAns := .decline) (sourceId := ctx.sourceId)
                    (guard := {
                      liveTarget? := some tgt
                      declineLog? := some s!"{(g.player chooser).name} declines to have The Sensational She-Hulk deal damage" }))
                  s!"{(g.player chooser).name} may have {g.effectSourceName ctx.sourceId} deal {amt} damage"
          | .player (.connive .triggerSubject), _ =>
            if g.stillInGame chooser then
              let vid? :=
                (ctx.sourceId.bind fun sid => g.villainConniveTarget? chooser sid ctx.targets)
                  |>.orElse (fun _ => ctx.triggerSubjectId)
              match vid? with
              | some vid =>
                let who :=
                  match g.findObject? vid with
                  | some o => g.name o
                  | none => "the Villain"
                ctx := { ctx with triggerSubjectId := some vid }
                let (g1, q1, pc1, st1) := openBoolPrompt
                  s!"may have {who} connive"
                  s!"{(g.player chooser).name} may have {who} connive (do this only once each turn)"
                  none 1 .acceptForAgent
                  { optionalOnceSource? := ctx.sourceId
                    declineLog? := some s!"{(g.player chooser).name} declines to have the Villain connive" }
                g := g1; queue := q1; pc := pc1; stack := st1
              | none =>
                if onNo != .noop then
                  if pc < queue.size then stack := stack.push (.seqRest queue pc)
                  queue := #[onNo]; pc := 0
          | .permanent (.attach _ hostExpr true), .noop =>
            if let some host := (resolveLiveObjects g env hostExpr)[0]? then
              if host.isOnBattlefield then
                let eligible := ((g.permanentsOf chooser).filter fun o =>
                  g.isEquipment o && o.attachedTo != some host.id).map (·.id)
                g := g.beginResolutionChoice chooser
                  (.chooseObjects {
                    candidates := eligible
                    prompt := s!"may attach an Equipment to {g.name host}, or decline"
                    policy := .range 0 1 true
                    defaultPick := .agentCanAttachTo host.id
                    action := .attachEquipment host.id ctx.sourceId false
                    requiredLiveObject? := some host.id
                    liveZone? := some .battlefield
                  })
                  s!"{(g.player chooser).name} may attach an Equipment to {g.name host}"
          | .player (.searchLibrary sp), .noop =>
            if sp.filter == (.all #[.hasSupertype .basic, .hasType .land]) && sp.mods.tapped &&
                (match sp.dest with | .battlefield _ => true | _ => false) then
              let (_, hi) := evalInterpCountRange g env sp.count
              g := g.offerMaySearchBasics chooser hi
            else
              let (_, hi) := evalInterpCountRange g env sp.count
              if hi > 0 || sp.count == .anyNumber then
                g := execSearchLibrary g env ctx sp (optional := true) (searcherOverride? := some chooser)
          | .player (.inspectLibrary { source := .outsideTheGame _ _, .. }), .noop =>
            if pc < queue.size then stack := stack.push (.seqRest queue pc)
            queue := #[onYes]; pc := 0
          | .moveZone objs .exile .exile mods@{ exileUntilSourceLeaves := true, choice? := some ch, .. }, .noop =>
            let hasSource := (ctx.sourceId.bind g.findObject?).any (·.isOnBattlefield)
            if !hasSource then
              g := g.logMsg "The source has left the battlefield. Nothing is exiled."
            else
              let count' := match ch.count with | .exact n => .upTo n | c => c
              let mods' := { mods with choice? := some { ch with count := count' } }
              let (g', conts) := execMoveZone g ctx objs .exile .exile mods'
              g := g'
              if !conts.isEmpty then
                if pc < queue.size then stack := stack.push (.seqRest queue pc)
                queue := #[]; pc := 0
                for c in conts do stack := stack.push c
          | _, _ =>
            let skipMsg? : Option String :=
              match onYes, onNo with
              | .seq #[.player (.drawCards .you amtExpr), .player (.drawCards .opponents (.const 1))], .noop =>
                if (EvalExpr.evalValue g env amtExpr).toNat == 0 then
                  some s!"{(g.player chooser).name} controls no artifacts"
                else none
              | .seq #[.player (.drawCards .you (.manaSpent .triggerSubject)), _], .noop =>
                if (EvalExpr.evalValue g env (.manaSpent .triggerSubject)).toNat == 0 then
                  some "No mana was spent to cast that spell"
                else none
              | .moveZone .triggerSubject .exile .exile m, .noop =>
                if chooser == ctx.controller &&
                    m == { grantPlayPerm? := some { duration := .untilEndOfNextTurnOf .you, landsAllowed := true } } then
                  let card? := ctx.triggerSubjectId.bind fun id =>
                    (g.followMovedToZone? id (fun | .graveyard q => q == chooser | _ => false)).filter isDiscardableCard
                  if card?.isNone then
                    some (if ctx.triggerSubjectId.isSome then "The discarded card is no longer in your graveyard"
                          else "No discarded card is in the graveyard")
                  else none
                else none
              | .bind v1 (.moveZone .triggerSubject .exile .exile m) (.stack (.mayCastOrPlay (.stepObjects v2) gp)), .noop =>
                if chooser == ctx.controller && v1 == v2 && m == {} &&
                    gp == { duration := .untilEndOfNextTurnOf .you, landsAllowed := true } then
                  let card? := ctx.triggerSubjectId.bind fun id =>
                    (g.followMovedToZone? id (fun | .graveyard q => q == chooser | _ => false)).filter isDiscardableCard
                  if card?.isNone then
                    some (if ctx.triggerSubjectId.isSome then "The discarded card is no longer in your graveyard"
                          else "No discarded card is in the graveyard")
                  else none
                else none
              | _, _ => none
            let skipSilent : Bool :=
              match onYes, onNo with
              | .create (.tokens .you cntExpr _ _), .noop =>
                (EvalExpr.evalValue g env cntExpr).toNat == 0
              | .installEffect (.applyContinuous .untilEndOfTurn aff (.setBasePT (some _) (some _))), .noop =>
                !((resolveLiveObjects g env aff)[0]?.any (·.isOnBattlefield))
              | .permanent (.modifyCounters (.moveAll .this none) (.target 0) _), .noop =>
                match ctx.sourceId.bind g.findObject?, (resolveLiveObjects g env (.target 0))[0]? with
                | some src, some tgt => !(src.isOnBattlefield && src.status.hasCounters && tgt.isOnBattlefield)
                | _, _ => true
              | _, _ => false
            if let some msg := skipMsg? then
              g := g.logMsg msg
            else if skipSilent then
              pure ()
            else
              let defAns : BoolDefault :=
                match onYes, onNo with
                | .seq #[.player (.drawCards .you (.manaSpent .triggerSubject)), _], .noop
                | .create (.tokens .you _ _ _), .noop
                | .installEffect (.applyContinuous .untilEndOfTurn _ (.setBasePT (some _) (some _))), .noop
                | .permanent (.modifyCounters (.moveAll .this none) (.target 0) _), .noop => .accept
                | .bind _ (.moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard _) _, .noop
                | .seq #[.moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard _, _], .noop
                | .seq #[.player (.drawCards .you _), .player (.drawCards .opponents _)], .noop
                | .moveZone .triggerSubject .exile .exile _, .noop
                | .bind _ (.moveZone .triggerSubject .exile .exile _) (.stack (.mayCastOrPlay ..)), .noop => .decline
                | .permanent (.modifyCounters (.put ..) .this _), noBr =>
                  if noBr != .noop then .decline else .acceptForAgentUnlessBad
                | _, _ => .acceptForAgentUnlessBad
              let guard : BoolChoiceGuard :=
                match onYes, onNo with
                | .bind _ (.moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard _) _, .noop
                | .seq #[.moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard _, _], .noop =>
                  { declineLog? := some s!"{(g.player chooser).name} does not discard their hand" }
                | .installEffect (.applyContinuous .untilEndOfTurn aff (.setBasePT (some _) (some _))), .noop =>
                  match (resolveLiveObjects g env aff)[0]? with
                  | some o => { liveOnBattlefield := #[o.id] }
                  | none => {}
                | .permanent (.modifyCounters (.moveAll .this none) (.target 0) _), .noop =>
                  match ctx.sourceId, (resolveLiveObjects g env (.target 0))[0]? with
                  | some sid, some tgt => { liveOnBattlefield := #[sid, tgt.id] }
                  | _, _ => {}
                | _, _ => {}
              let (effYes, effThenIf?) : Instruction × Option Instruction :=
                match onYes, onNo with
                | .seq #[.player (.drawCards .you amtExpr), .player (.drawCards .opponents oppAmt)], .noop =>
                  (.player (.drawCards .you amtExpr), some (.player (.drawCards .opponents oppAmt)))
                | .permanent (.modifyCounters (.put ..) .this _), noBr =>
                  (if noBr != .noop then .ifCond (.exists .this) onYes noBr else onYes, none)
                | _, _ => (onYes, none)
              let optLog : String :=
                match onYes, onNo with
                | .moveZone .triggerSubject .exile .exile _, .noop =>
                  let cName :=
                    (ctx.triggerSubjectId.bind g.findObject?).map g.name |>.getD "that card"
                  s!"You may exile {cName}"
                | .create (.tokens .you (.const 1) tok _), .noop =>
                  if tok == .wall04defender then
                    s!"{(g.player chooser).name} may create a 0/4 Wall creature token with defender"
                  else
                    s!"{(g.player chooser).name} may choose whether to resolve the optional effect"
                | _, _ =>
                  s!"{(g.player chooser).name} may choose whether to resolve the optional effect"
              let (g1, q1, pc1, st1) := openBoolPrompt
                "may choose whether to resolve the optional effect (accept), or decline"
                optLog
                none 1 defAns guard effYes onNo false effThenIf?
              g := g1; queue := q1; pc := pc1; stack := st1
    | .unlessPays payerExpr cost ifUnpaid =>
      let env := interpEnv g ctx
      let costTxt : String :=
        match cost.soleGenericMana? with
        | some n => s!"\{{n}}"
        | none => cost.toNotation
      let openUnlessPays (payer : PlayerId) (prompt logMsg : String)
          (counterTarget? : Option ObjectId)
          (g0 : Game) (q0 : Array Instruction) (pc0 : Nat) (st0 : Array InterpCont) :
          Game × Array Instruction × Nat × Array InterpCont :=
        let nonManaPicks? : Option (Array CostPick) :=
          if cost.hasMana then none
          else
            match splitResolutionNonManaCost cost with
            | some (direct, picks) => if direct.isEmpty && !picks.isEmpty then some picks else none
            | none => none
        match nonManaPicks? with
        | some picks =>
          let pick := picks[0]!
          let restPicks := picks.extract 1 picks.size
          let cands := g0.costPickCandidates payer ctx.sourceId pick
          if cands.size ≥ pick.count && g0.costPicksPayable payer ctx.sourceId picks then
            let isOrPick := match pick with | .custom (.or _) => true | _ => false
            let isDiscPick := match pick with | .custom (.discard ..) => true | _ => false
            let st1 := (if pc0 < q0.size then st0.push (.seqRest q0 pc0) else st0).push (.unlessPays payer ifUnpaid)
            let g1 := g0.beginResolutionChoice payer
              (.chooseObjects {
                candidates := cands
                prompt := s!"may {pick.phrase}, or decline"
                policy := .costPick pick ctx.sourceId (canDecline := true)
                defaultPick := .agentFirst pick.count
                action := .payPickThen pick .noop ctx.sourceId restPicks 1
                acceptSacrificeAlias := pick.isBfSacRemoval || isOrPick
                acceptDiscardAlias := isDiscPick || isOrPick
                liveZone? := if pick.isBfSacRemoval && !isOrPick then some .battlefield else none
              })
              s!"{(g0.player payer).name} may {pick.phrase}"
            (g1, #[], 0, st1)
          else
            let st1 := if pc0 < q0.size then st0.push (.seqRest q0 pc0) else st0
            (g0, #[ifUnpaid], 0, st1)
        | none =>
          if !cost.hasMana && !g0.canPayResolutionNonManaCost payer cost ctx.sourceId then
            let st1 := if pc0 < q0.size then st0.push (.seqRest q0 pc0) else st0
            (g0, #[ifUnpaid], 0, st1)
          else
            let st1 := (if pc0 < q0.size then st0.push (.seqRest q0 pc0) else st0).push (.unlessPays payer ifUnpaid)
            let g1 := g0.beginResolutionChoice payer
              (.chooseBool prompt
                (cost? := some cost) (defaultAns := .payManaForAgent)
                (kind := .interp true counterTarget?))
              logMsg
            (g1, #[], 0, st1)
      if ifUnpaid == Instruction.counter .triggerSubject then
        -- CR 702.21a: Ward trigger opens `Pending.payWard` against the targeting stack object.
        let abObj? := g.resolvingAbilityObject?
        let causeId? := abObj?.bind (·.triggerCauseId)
        let payer? :=
          (abObj?.bind (·.triggerCauseController)).orElse (fun _ =>
            causeId?.bind (fun cid => (g.stackEntry? cid).map (·.controller)))
        match causeId?, payer? with
        | some spellId, some payer =>
          match g.findObject? spellId with
          | some o =>
            if o.zone == .stack then
              let who := (g.player payer).name
              let costPhrase :=
                match cost.soleGenericMana? with
                | some n => s!"pay \{{n}}"
                | none =>
                  if cost == CostSpec.sacrificeLegendaryArtifactOrCreature then
                    "sacrifice a legendary artifact or creature"
                  else
                    match cost.items.toList with
                    | [.sacrifice (.count (.const n)) (.filter .anyObject)] =>
                      if n == 1 then "sacrifice a permanent" else s!"sacrifice {n} permanents"
                    | [.mana m] => s!"pay {m}"
                    | _ => cost.toInlinePhrase
              let msg := s!"{who} may {costPhrase} or the spell is countered (ward)"
              g := (g.change (.pending (.payWard payer spellId cost))).logMsg msg
          | none => pure ()
        | _, _ => pure ()
      else if ifUnpaid == Instruction.counter (.target 0) then
        match (resolveLiveObjects g env (.target 0))[0]? with
        | some spell =>
          if spell.zone == .stack then
            let payer := (g.stackEntry? spell.id).map (·.controller) |>.getD spell.owner
            let (g1, q1, pc1, st1) := openUnlessPays payer
              s!"may pay {costTxt} or {g.name spell} is countered"
              s!"{(g.player payer).name} may pay {costTxt} or {g.name spell} is countered"
              (some spell.id) g queue pc stack
            g := g1; queue := q1; pc := pc1; stack := st1
        | none => pure ()
      else if payerExpr == .activePlayer &&
          (match ifUnpaid with
           | .installEffect (.applyRule .untilEndOfTurn (.combat (.cantAttackPlayer _ _ (some _) false))) => true
           | _ => false) then
        if !g.isOnActiveTeam ctx.controller && g.stillInGame g.activePlayer then
          let ap := g.activePlayer
          let (g1, q1, pc1, st1) := openUnlessPays ap
            s!"may pay {costTxt} or your creatures can't attack Jaces {(g.player ctx.controller).name} controls this turn"
            s!"{(g.player ap).name} may pay {costTxt} or their creatures can't attack Jaces {(g.player ctx.controller).name} controls this turn"
            none g queue pc stack
          g := g1; queue := q1; pc := pc1; stack := st1
      else
        match (EvalExpr.evalPlayer g env payerExpr)[0]? with
        | some payer =>
          if g.stillInGame payer then
            let (g1, q1, pc1, st1) := openUnlessPays payer
              s!"may pay {costTxt}"
              s!"{(g.player payer).name} may pay {costTxt}"
              none g queue pc stack
            g := g1; queue := q1; pc := pc1; stack := st1
        | none => pure ()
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
