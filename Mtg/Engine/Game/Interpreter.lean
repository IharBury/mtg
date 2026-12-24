import Mtg.Engine.Game.Interpreter.ContStep
import Mtg.Engine.Game.Interpreter.InstrStep

/-!
# Unified `Instruction` Interpreter & `stepEnv` (CR 608 / 614.6 / 616.1)

Single resumable continuation-stack interpreter for all `Instruction`
bodies across spells, activated abilities, Saga chapters, and triggered
abilities (HOB, HOC, MSH, FRA, FRC, Supported).

Key properties:
- **Lexical `stepEnv` (CR 608.2c / 614.6)**: `Instruction.bind v step body`
  allocates a fresh `EffectId`, records `startEventIdx`, runs `step`, then
  summarizes post-replacement `RulesEvent`s in `g.events[startEventIdx..]`
  matching `EventCause.oneShotEffectId? == some eid` into a `StepOutcome`
  bound to `v` in `ContinuationFrame.stepEnv` before running `body`.
- **Full pause/resume across replacements, interactive choices, and random
  ordering**:
  - Replacements, interactive `Pending` choices, and `Pending.randomOrder`
    all suspend via `TaskFrame.interp st` on `Game.tasks` and resume through
    the single trampoline via `Game.stepInterpreter`.
-/

namespace Mtg.Engine
namespace Game

private def nthResolutionFold : AstFold Bool := {
  expr := {
    shortCircuit := id
    onEventHistoryPred := fun hp acc => acc ||
      match hp with
      | .nthResolutionThisTurn _ => true
      | _ => false
  }
  skipActivated := fun _ => true
  skipTriggered := fun _ => true
  skipDelayed := fun _ => true
}

def hasNthResolutionCheck (instr : Instruction) : Bool :=
  nthResolutionFold.foldInstruction false instr

private def interpreterShouldPause (g : Game) (curSt : InterpState)
    (pBefore : Pending) (rBefore : AfterRandom) (sbaBefore drawBefore : Nat) : Game × Bool :=
  let workQueued :=
    g.scopedSbaFixpointCount > sbaBefore || g.scopedDrawReplTaskCount > drawBefore
  if g.pending == .none && g.afterRandom == .none then
    if workQueued then
      if curSt.isQueueEmpty && curSt.stack.isEmpty then (g, true)
      else (g.chainTask (.interp curSt), true)
    else (g, false)
  else if curSt.isQueueEmpty && curSt.stack.isEmpty then
    if g.pending != pBefore || g.afterRandom != rBefore || workQueued then (g, true)
    else (g, false)
  else if g.sbaPaused then
    (g.chainTask (.interp curSt), true)
  else if g.pending != pBefore && g.pending != .none then
    match g.pending with
    | .resolveRandom .. =>
      let g := g.chainTask (.interp curSt)
      let g := if g.afterRandom == .none then g.change (.afterRandom (.continueInterpreter curSt.ctx.controller)) else g
      (g, true)
    | _ =>
      (g.chainTask (.interp curSt), true)
  else if g.afterRandom != rBefore && g.afterRandom != .none then
    (g.chainTask (.interp curSt), true)
  else if workQueued then
    (g.chainTask (.interp curSt), true)
  else (g, false)

private def resumeInterpreterLoop :
    Nat → Game → InterpState → Bool → Pending → AfterRandom → Nat → Nat → Game
  | 0, g, _, _, _, _, _, _ => g
  | fuel + 1, g, st, stepped, prevPending, prevRandom, prevSbaCount, prevDrawCount =>
    let (gPaused, didPause) :=
      if stepped then interpreterShouldPause g st prevPending prevRandom prevSbaCount prevDrawCount
      else (g, false)
    if didPause then gPaused
    else
      let curPending := g.pending
      let curRandom := g.afterRandom
      let curSbaCount := g.scopedSbaFixpointCount
      let curDrawCount := g.scopedDrawReplTaskCount
      match st.queue[st.pc]? with
      | none =>
        -- Pop the top continuation frame on `stack`.
        match st.stack.back? with
        | none => g
        | some cont =>
          let (g', st') := stepInterpCont g st.ctx st.queue st.pc st.stack.pop cont
          resumeInterpreterLoop fuel g' st' true curPending curRandom curSbaCount curDrawCount
      | some instr =>
        let (g', st', earlyReturn) := stepInterpInstr g st.ctx st.queue (st.pc + 1) st.stack instr
        if earlyReturn then g'
        else resumeInterpreterLoop fuel g' st' true curPending curRandom curSbaCount curDrawCount

/-- Resume the unified `Instruction` continuation-stack machine from `st`. -/
def resumeInterpreter (g : Game) (st : InterpState) : Game :=
  g.withTaskScope fun g =>
    resumeInterpreterLoop 2000 g st false g.pending g.afterRandom
      g.scopedSbaFixpointCount g.scopedDrawReplTaskCount

/-- Run a single `Instruction` under `ctx` inside a fresh continuation frame (or
reusing the active frame when already inside one). -/
def runInstruction (g : Game) (ctx : InterpCtx) (instr : Instruction) : Game :=
  let run (g : Game) : Game :=
    g.withContinuationFrame fun g =>
      let (g, ctx) :=
        if ctx.oneShotEffectId.raw == 0 then
          match g.currentBatch.bind Prod.snd with
          | some (.oneShotEffect (some eid) _ _) =>
            (g, { ctx with oneShotEffectId := eid })
          | _ =>
            match g.currentResolvingContext? with
            | some _ =>
              let id : EffectId := ⟨max 1 g.nextEffectId⟩
              (g.change (.nextEffectId (id.raw + 1)), { ctx with oneShotEffectId := id })
            | none => (g, ctx)
        else (g, ctx)
      g.resumeInterpreter { ctx, queue := #[instr], stack := #[] }
  match instr with
  | .create (.emblem .you _) =>
    if !g.stillInGame ctx.controller then g else run g
  | _ => run g

/-- Execute one popped `TaskFrame.interp st` frame on the trampoline, dropping a
temporary `stepEnv`-only `ContinuationFrame` once no further `.interp` frames
remain queued. -/
def stepInterpreter (g : Game) (st : InterpState) : Game :=
  let canDropStepEnvOnlyFrame :=
    g.continuations.isEmpty ||
      (g.continuations.size == 1 && { g.topFrame with stepEnv := #[] } == {})
  let g := g.withContinuationFrame fun g => g.resumeInterpreter st
  let hasMoreInterp := g.tasks.any fun
    | .interp _ | .work (.runDrawReplacement ..) | .work (.draw ..)
    | .work (.drawOne ..) | .work (.drawSubDraws ..) => true
    | _ => false
  if canDropStepEnvOnlyFrame && g.pending == .none && g.afterRandom == .none &&
      !hasMoreInterp &&
      g.continuations.size == 1 && { g.topFrame with stepEnv := #[] } == {} then
    g.change .popContinuationFrame
  else g

/-! ### Unified Public Effect Entrypoints (Spells, Activated, Saga chapters, Triggers) -/

@[noinline] private def applyUnifiedIllegalTargets (g : Game) (effect : Effect)
    (targets : Array Target) (isSpell : Bool) : Game :=
  let g := g.logIllegalSequenceTargets targets
  let isAbsorbingManCopy : Bool :=
    match effect.body with
    | .installEffect (.applyContinuous (.untilNextTurnOf .you) .this (.becomeCopyOf (.target 0) mods)) =>
      mods.contains (.setName "Absorbing Man")
    | _ => false
  let g :=
    if isAbsorbingManCopy && !targets.isEmpty then
      g.logMsg "The target isn't an artifact, non-Aura enchantment, or land"
    else if effect.body == .permanent (.attach (.target 0) (.target 1)) then
      g.logMsg "The Equipment won't move"
    else g
  if isSpell then g.logMsg "The spell doesn't resolve" else g

@[noinline] private def recordNthResolutionIfNeeded (g : Game) (controller : PlayerId)
    (srcId? : Option ObjectId) (body : Instruction) : Game :=
  if hasNthResolutionCheck body then
    let ab? := g.resolvingAbilityObject?.bind (·.triggeredAbility)
    let n := g.loggedResolutions controller srcId? ab? + 1
    let abSnap :=
      (g.resolvingAbilityObject?.map g.snapshot).getD
        (g.snapshot (g.abilitySourceFor controller srcId?))
    let g := g.record (GameEvent.resolved g.turnNumber controller n abSnap
      (sourceId := srcId?) (ability := ab?)
      (cause := some (.gameRule .abilityFinishedResolving)))
    if n > 3 then
      g.logMsg s!"{g.effectSourceName srcId?}'s ability has no effect (resolved {n} times this turn)"
    else g
  else g

@[noinline] def buildUnifiedInterpCtx (g : Game) (controller : PlayerId)
    (srcId? : Option ObjectId) (targets : Array Target)
    (legalSlots : Array (Array Target)) (spec : TargetSpec)
    (resolvedX : Nat) (castFromGraveyard kicked giftPromised : Bool)
    (lastKnownPower lastKnownToughness : Option Int)
    (effectiveSkipped : Array Nat) : InterpCtx :=
  let trigSubj? := g.resolvingAbilityObject?.bind (·.triggerCauseId)
  let trigSubjs := (g.resolvingAbilityObject?.map (·.triggerCauseIds)).getD #[]
  let trigAtt? := g.resolvingAbilityObject?.bind (·.triggerCauseAttachmentId?)
  let trigCtrl? := g.resolvingAbilityObject?.bind (·.triggerCauseController)
  let trigCausePlayers := (g.resolvingAbilityObject?.map (·.triggerCausePlayers)).getD #[]
  let trigCauseVotes := (g.resolvingAbilityObject?.map (·.triggerCauseVotes)).getD #[]
  let trigSubjCtrl? :=
    ((trigSubj?.bind g.findObject?).bind fun o =>
      if o.isOnBattlefield then g.controllerOf o else none)
    |>.orElse (fun _ => (trigSubj?.bind g.lastKnownBefore?).bind (·.controller))
    |>.orElse (fun _ => trigCtrl?)
  let damagedPs : Array PlayerId :=
    if !trigCausePlayers.isEmpty then trigCausePlayers
    else match trigCtrl?.orElse (fun _ => g.loggedLastCombatDamagePlayer) with
      | some p => #[p]
      | none => #[]
  let trigPlayers : Array (TriggerPlayerRole × PlayerId) :=
    (match trigSubjCtrl? with | some p => #[(.controllerOfSubject, p)] | none => #[]) ++
    (match trigCtrl? with | some p => #[(.actor, p)] | none => #[]) ++
    (damagedPs.map fun p => (.damagedPlayer, p))
  {
    controller
    sourceId := srcId?
    sourceSnapshot := srcId?.bind g.lastKnownBefore?
    targets
    targetSlots := legalSlots
    targetSpec := spec
    triggerSubjectId := trigSubj?
    triggerSubjectIds := trigSubjs
    triggerSubjectSnapshot := trigSubj?.bind g.lastKnownBefore?
    triggerAttachmentId? := trigAtt?
    triggerPlayers := trigPlayers
    triggerVotes := trigCauseVotes
    chosenX := resolvedX
    castFromGraveyard
    kicked
    giftPromised
    lastKnownPower
    lastKnownToughness
    skippedOptionalSlots := effectiveSkipped
    grantorId? := g.resolvingAbilityObject?.bind (·.grantorId?)
  }

@[noinline] private def resolveUnifiedCostBindVar? (g : Game) (effect : Effect) :
    Option VarId :=
  (g.resolvingAbility.bind fun aid =>
    (g.findObject? aid).bind fun aObj =>
      aObj.sourceId.bind fun sid =>
        (g.damageSourceById? sid).bind fun srcObj =>
          (g.activatedAbilitiesOf srcObj).findSome? fun ab =>
            if ab.effect == effect then ab.cost.bindVar? else none)
  |>.orElse fun _ =>
    g.resolvingSpell.bind fun sid =>
      (g.findObject? sid).bind fun sObj =>
        (g.additionalCostsFor sObj (g.baseCard sObj)).findSome? fun ac => ac.cost.bindVar?

/-- Resolve a unified `Effect` as a spell, activated ability, Saga chapter, or
triggered ability (CR 608). -/
def applyUnified (g : Game) (controller : PlayerId) (effect : Effect)
    (targets : Array Target) (castFromGraveyard := false)
    (kicked := false) (giftPromised := false) (chosenX : Option Nat := none)
    (sourceId : Option ObjectId := none)
    (skippedOptionalSlots : Array Nat := #[])
    (lastKnownPower : Option Int := none)
    (lastKnownToughness : Option Int := none)
    (isSpell : Bool := false)
    (presetTargetSlots? : Option (Array (Array Target)) := none) : Game :=
  -- While-source guard: if an effect is gated by `Condition.exists .this` and `.this` is not
  -- on the battlefield, do nothing silently before target validation (e.g. UntapTests).
  let missingWhileSource : Bool :=
    match effect.body with
    | .ifCond (.exists .this) _ .noop => !(sourceId.bind g.findObject?).any (·.isOnBattlefield)
    | _ => false
  if missingWhileSource then g
  else
  let resolvedX :=
    (chosenX <|> g.resolvingSpell.bind g.chosenXOf? <|>
      g.resolvingAbility.bind g.chosenXOf? <|> sourceId.bind g.chosenXOf?).getD 0
  let stackSelf := g.resolvingAbility.orElse (fun _ => g.resolvingSpell)
  let spec0 := g.pruneInactiveOnlyIfSpec controller effect.effectiveTargetSpec sourceId stackSelf (some resolvedX)
  let (spec, targets) :=
    if !isSpell && spec0.hasEventAmountBound then
      let evtAmt := (lastKnownPower.getD 0).toNat
      let spec' := spec0.resolveEventAmountBounds evtAmt
      let tgts' :=
        if spec'.isSingleSlot then targets.extract 0 spec'.maxTargetCount
        else targets
      (spec', tgts')
    else (spec0, targets)
  let effectForCheck := if spec == effect.effectiveTargetSpec then effect else { effect with targets := spec }
  let effectiveSkipped :=
    if skippedOptionalSlots.isEmpty then g.resolvingSkippedSlots else skippedOptionalSlots
  let allTargetsIllegal :=
    effectForCheck.requiresTarget &&
      !((effectForCheck.allowsZeroTargets || spec.allowsZero) && targets.isEmpty) &&
      (targets.isEmpty ||
        g.targetsAllIllegalForSpec controller spec targets
          (skippedOptionalSlots := effectiveSkipped)
          (sourceId := sourceId) (stackSelfId := stackSelf))
  let hasSyntheticStackCardTarget : Bool :=
    g.stack.isEmpty && spec.targetsStackSpell &&
      targets.any fun
        | .card id => (g.findObject? id).any (·.zone == .stack)
        | _ => false
  if presetTargetSlots?.isNone && !hasSyntheticStackCardTarget && allTargetsIllegal then
    applyUnifiedIllegalTargets g effect targets isSpell
  else
    let (legalSlots, illegals) :=
      match presetTargetSlots? with
      | some ps => (ps, #[])
      | none => g.buildLegalTargetSlots controller spec targets sourceId effectiveSkipped
    let g := illegals.foldl (fun g t => g.illegalAbilityTarget t) g
    let srcId? := sourceId.orElse (fun _ => g.resolvingSpell)
    -- Record nth-resolution event before evaluating `EventHistoryPred.nthResolutionThisTurn`
    -- (e.g. Belladonna Took); `Entering.finishAbilityResolution` skips double-recording.
    let g := recordNthResolutionIfNeeded g controller srcId? effect.body
    let ctx := buildUnifiedInterpCtx g controller srcId? targets legalSlots spec
      resolvedX castFromGraveyard kicked giftPromised lastKnownPower lastKnownToughness
      effectiveSkipped
    -- Wire `CostSpec.bindVar?` on resolving activated abilities / spells into `stepEnv`.
    let costBindVar? := resolveUnifiedCostBindVar? g effect
    g.withContinuationFrame fun g =>
      let g :=
        match costBindVar? with
        | some bv =>
          let paidObjs := (g.resolvingAbility.map g.boastExiledOf).getD #[]
          let paidCards := (paidObjs.filter fun id =>
            (g.findObject? id).any fun (o : GameObject) => !o.printed.isToken && !o.isCopy).size
          let sumPw := lastKnownPower.getD 0
          let out : StepOutcome := {
            objects := paidObjs
            movedCount := paidObjs.size
            movedCardsCount? := some paidCards
            sumPower := sumPw
            succeeded := !paidObjs.isEmpty || sumPw != 0
          }
          g.change (.bindStepOutcome bv out)
        | none => g
      g.runInstruction ctx effect.body

/-- Resolve a unified `Effect` as a spell (convenience wrapper over `applyUnified`). -/
def applyEffect (g : Game) (controller : PlayerId) (effect : Effect)
    (targets : Array Target) (castFromGraveyard := false)
    (kicked := false) (giftPromised := false) (chosenX : Option Nat := none)
    (sourceId : Option ObjectId := none)
    (skippedOptionalSlots : Array Nat := #[]) : Game :=
  g.applyUnified controller effect targets castFromGraveyard kicked giftPromised chosenX sourceId
    (skippedOptionalSlots := skippedOptionalSlots) (isSpell := true)

/-- Resolve a unified `Effect` as an activated or triggered ability (CR 608). -/
def applyUnifiedAbility (g : Game) (controller : PlayerId) (effect : Effect)
    (targets : Array Target) (sourceId : Option ObjectId := none)
    (lastKnownPower : Option Int := none) (chosenX : Option Nat := none)
    (lastKnownToughness : Option Int := none)
    (presetTargetSlots? : Option (Array (Array Target)) := none) : Game :=
  g.applyUnified controller effect targets
    (chosenX := chosenX) (sourceId := sourceId)
    (lastKnownPower := lastKnownPower) (lastKnownToughness := lastKnownToughness)
    (presetTargetSlots? := presetTargetSlots?)

/-- Resolve a unified `Effect` as an activated ability (convenience wrapper). -/
def applyAbilityEffect (g : Game) (controller : PlayerId) (effect : Effect)
    (targets : Array Target) (sourceId : Option ObjectId := none)
    (lastKnownPower : Option Int := none) (chosenX : Option Nat := none)
    (lastKnownToughness : Option Int := none) : Game :=
  g.applyUnifiedAbility controller effect targets sourceId lastKnownPower chosenX
    (lastKnownToughness := lastKnownToughness)

end Game
end Mtg.Engine
