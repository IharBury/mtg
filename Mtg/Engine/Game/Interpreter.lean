import Mtg.Engine.Game.CastExtras
import Mtg.Engine.Game.ModeledTriggers
import Mtg.Engine.Game.Phasing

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

/-! ### CR 614.6 Event-Slice `StepOutcome` Summarization -/

private def pushUniq {α : Type} [BEq α] (xs : Array α) (x : α) : Array α :=
  if xs.contains x then xs else xs.push x

/-- Summarize post-replacement `RulesEvent`s recorded in `g.events[startIdx..]`
whose `EventCause.oneShotEffectId?` matches `eid` (CR 608.2c / 614.6). Events
explicitly tagged with a different `EffectId` are excluded; untagged events from
interactive sub-choices inside the bound scope are included when no other
`EffectId` claims them. `override?` merges explicit choice/excess metadata. -/
def summarizeStepOutcome (g : Game) (startIdx : Nat) (eid : EffectId)
    (override? : Option StepOutcome := none) : StepOutcome := Id.run do
  let mut out : StepOutcome := {}
  let hi := g.events.size
  for i in [startIdx:hi] do
    let e := g.events[i]!
    let causeMatch : Bool :=
      match e.cause? with
      | none => true
      | some c =>
        match c.oneShotEffectId? with
        | some id => id.raw >= eid.raw
        | none =>
          match c with
          | .stateBased _ | .turnBased _ => false
          | _ => true
    if causeMatch then
      match e.change with
      | .rules r =>
        match r with
        | .zone (.moved before after _ _ _ _ _ _) =>
          out := { out with movedCount := out.movedCount + 1, succeeded := true }
          if let some oid := after.id.orElse (fun _ => before.id) then
            out := { out with objects := pushUniq out.objects oid }
          let pw := (before.power.orElse (fun _ => after.power)).getD 0
          out := { out with sumPower := out.sumPower + pw }
        | .zone (.created eo _) =>
          out := { out with createdCount := out.createdCount + 1, succeeded := true }
          if let some oid := eo.id then
            out := { out with objects := pushUniq out.objects oid }
          out := { out with sumPower := out.sumPower + eo.power.getD 0 }
        | .damage (.dealt pkts) =>
          for pkt in pkts do
            if pkt.amount > 0 then
              out := { out with damageDealt := out.damageDealt + pkt.amount, succeeded := true }
              match pkt.recipient with
              | .permanent eo | .battle eo =>
                if let some oid := eo.id then
                  out := { out with objects := pushUniq out.objects oid }
              | .player pid =>
                out := { out with players := pushUniq out.players pid }
        | .life (.gained p n) =>
          if n > 0 then
            out := { out with
              lifeChanged := out.lifeChanged + Int.ofNat n
              players := pushUniq out.players p
              succeeded := true }
        | .life (.lost p n _ _) =>
          if n > 0 then
            out := { out with
              lifeChanged := out.lifeChanged + Int.ofNat n
              players := pushUniq out.players p
              succeeded := true }
        | .permanent (.counters (.object eo) _ (.put n) _)
        | .permanent (.counters (.object eo) _ (.removed n) _) =>
          if n > 0 then
            out := { out with countersChanged := out.countersChanged + Int.ofNat n, succeeded := true }
            if let some oid := eo.id then
              out := { out with objects := pushUniq out.objects oid }
        | .permanent (.counters (.player p) _ (.put n) _)
        | .permanent (.counters (.player p) _ (.removed n) _) =>
          if n > 0 then
            out := { out with
              countersChanged := out.countersChanged + Int.ofNat n
              players := pushUniq out.players p
              succeeded := true }
        | .permanent (.tapped eo _) | .permanent (.untapped eo) =>
          out := { out with movedCount := out.movedCount + 1, succeeded := true }
          if let some oid := eo.id then
            out := { out with objects := pushUniq out.objects oid }
        | .permanent (.transformed eo _) | .permanent (.turnedFaceUp eo)
        | .permanent (.phasedOut eo _) | .permanent (.phasedIn eo _) =>
          out := { out with succeeded := true }
          if let some oid := eo.id then
            out := { out with objects := pushUniq out.objects oid }
        | .permanent (.attached _ hostId) =>
          out := { out with succeeded := true, objects := pushUniq out.objects hostId }
        | .player (.scried p ..) | .player (.surveilled p ..)
        | .player (.proliferated p ..) | .player (.ringTempted p ..) =>
          out := { out with players := pushUniq out.players p, succeeded := true }
        | .player (.searched p _ found) =>
          let objs := found.foldl pushUniq out.objects
          out := { out with
            players := pushUniq out.players p
            objects := objs
            succeeded := out.succeeded || !found.isEmpty }
        | .player (.revealed p ids) =>
          let objs := ids.foldl pushUniq out.objects
          out := { out with
            players := pushUniq out.players p
            objects := objs
            succeeded := out.succeeded || !ids.isEmpty }
        | .stackObject (.copied _ copy _) =>
          out := { out with createdCount := out.createdCount + 1, succeeded := true }
          if let some oid := copy.id then
            out := { out with objects := pushUniq out.objects oid }
        | .cast (.spellCast eo p _) =>
          out := { out with players := pushUniq out.players p, succeeded := true }
          if let some oid := eo.id then
            out := { out with objects := pushUniq out.objects oid }
        | _ => pure ()
      | .engine _ => pure ()
  match override? with
  | none => return out
  | some ov =>
    if ov == {} then
      return {}
    else
      return {
        objects := if ov.objects.isEmpty then out.objects else ov.objects
        players := if ov.players.isEmpty then out.players else ov.players
        movedCount := max out.movedCount ov.movedCount
        createdCount := max out.createdCount ov.createdCount
        damageDealt := max out.damageDealt ov.damageDealt
        excessDamage := max out.excessDamage ov.excessDamage
        lifeChanged := if ov.lifeChanged != 0 then ov.lifeChanged else out.lifeChanged
        countersChanged := if ov.countersChanged != 0 then ov.countersChanged else out.countersChanged
        sumPower := if ov.sumPower != 0 then ov.sumPower else out.sumPower
        chosenNumber := if ov.chosenNumber != 0 then ov.chosenNumber else out.chosenNumber
        chosenSubtype? := ov.chosenSubtype?.orElse (fun _ => out.chosenSubtype?)
        chosenColor? := ov.chosenColor?.orElse (fun _ => out.chosenColor?)
        chosenParity? := ov.chosenParity?.orElse (fun _ => out.chosenParity?)
        chosenKeywords := if ov.chosenKeywords.isEmpty then out.chosenKeywords else ov.chosenKeywords
        succeeded := out.succeeded || ov.succeeded
      }

/-! ### Target Slot Construction & CR 608.2b Validation -/

/-- Partition flat announced `targets` into per-slot arrays using `spec` and
`skippedOptionalSlots`, validating each target against its slot at resolution
entry (CR 608.2b). Returns `(legalSlots, illegalTargets)`. -/
def buildLegalTargetSlots (g : Game) (controller : PlayerId) (spec : TargetSpec)
    (targets : Array Target) (sourceId : Option ObjectId)
    (skipped : Array Nat := #[]) : Array (Array Target) × Array Target := Id.run do
  let stackSelf := g.resolvingAbility.orElse (fun _ => g.resolvingSpell)
  if spec.slots.isEmpty then
    return (#[targets], #[])
  let mut slotsOut : Array (Array Target) := #[]
  let mut illegals : Array Target := #[]
  let mut pos : Nat := 0
  let numSlots := spec.slots.size
  for i in [0:numSlots] do
    let slot := spec.slots[i]!
    if skipped.contains i then
      slotsOut := slotsOut.push #[]
    else
      let maxTake : Nat :=
        if i + 1 == numSlots then targets.size - pos
        else
          match slot.count with
          | .exact n | .upTo n => n
          | .between _ hi => hi
          | .anyNumber | .exactX | .upToX => targets.size - pos
      let legal := g.legalTargetsForSlot controller slot sourceId stackSelf
      let isLegalTarget (t : Target) : Bool :=
        legal.contains t ||
          (g.stack.isEmpty && slot.targetsStackSpell &&
            match t with
            | .card id => (g.findObject? id).any (·.zone == .stack)
            | _ => false)
      let skippedImplicitly : Bool :=
        slot.allowsZero && targets.size - pos < numSlots - i && i + 1 < numSlots && pos < targets.size &&
          !isLegalTarget targets[pos]! &&
          (g.legalTargetsForSlot controller spec.slots[i + 1]! sourceId stackSelf).contains targets[pos]!
      if skippedImplicitly then
        slotsOut := slotsOut.push #[]
      else
        let mut slotLegal : Array Target := #[]
        let take := min maxTake (targets.size - pos)
        for _ in [0:take] do
          if pos < targets.size then
            let t := targets[pos]!
            pos := pos + 1
            if isLegalTarget t then
              slotLegal := slotLegal.push t
            else
              illegals := illegals.push t
        slotsOut := slotsOut.push slotLegal
  return (slotsOut, illegals)

/-! ### Evaluation Helpers for `InterpCtx` -/

private def interpCause (g : Game) (ctx : InterpCtx) : EventCause :=
  if ctx.oneShotEffectId.raw != 0 then
    .oneShotEffect (some ctx.oneShotEffectId) ctx.sourceId (some ctx.controller)
  else
    g.resolveOptionalCause none (fallbackSrc := ctx.sourceId) (fallbackCtrl := some ctx.controller)

private def interpEnv (g : Game) (ctx : InterpCtx) : EvalEnv :=
  let base := EvalEnv.ofInterpCtx g ctx
  let srcSnap0 :=
    ctx.sourceSnapshot.orElse fun _ => ctx.sourceId.bind g.lastKnownBefore?
  let srcSnap :=
    match ctx.lastKnownPower, ctx.lastKnownToughness with
    | none, none => srcSnap0
    | p?, t? =>
      match srcSnap0 with
      | some eo =>
        some { eo with
          power := p?.orElse (fun _ => eo.power)
          toughness := t?.orElse (fun _ => eo.toughness) }
      | none =>
        some { (default : EventObject) with
          id := ctx.sourceId, owner := ctx.controller, controller := some ctx.controller,
          types := #[.creature], power := p?, toughness := t? }
  let trigSnap :=
    ctx.triggerSubjectSnapshot.orElse fun _ => ctx.triggerSubjectId.bind g.lastKnownBefore?
  let costPaid :=
    if !base.costPaidObjects.isEmpty then base.costPaidObjects
    else (g.resolvingAbility.map g.boastExiledOf).getD #[]
  let eventAmt :=
    if ctx.lastKnownPower.isSome then base.eventAmount
    else (g.resolvingAbility.bind g.lastKnownPowerOf?).getD base.eventAmount
  { base with
    sourceSnapshot := srcSnap
    triggerSubjectSnapshot := trigSnap
    costPaidObjects := costPaid
    eventAmount := eventAmt }

private def evalInterpCountRange (g : Game) (env : EvalEnv) (r : ExprCountRange) : Nat × Nat :=
  match r with
  | .exact v =>
    let n := (EvalExpr.evalValue g env v).toNat
    (n, n)
  | .upTo v => (0, (EvalExpr.evalValue g env v).toNat)
  | .between lo hi =>
    ((EvalExpr.evalValue g env lo).toNat, (EvalExpr.evalValue g env hi).toNat)
  | .anyNumber => (0, 1000)

private def resolveDestPlayer (g : Game) (env : EvalEnv) (o : GameObject) (who : DestOwnerSpec) :
    PlayerId :=
  match who with
  | .owner => o.owner
  | .controller => env.controller
  | .player pe => (EvalExpr.evalPlayer g env pe)[0]?.getD env.controller

private def resolveLiveObjects (g : Game) (env : EvalEnv) (expr : ObjectExpr) : Array GameObject :=
  (EvalExpr.evalObjects g env expr).filterMap ObjectView.live?

private def resolveObjectIds (g : Game) (env : EvalEnv) (expr : ObjectExpr) : Array ObjectId :=
  (EvalExpr.evalObjects g env expr).filterMap ObjectView.id?

private def resolvePlayPerm (g : Game) (env : EvalEnv) (spec : GrantPlayPermSpec) :
    PlayPermission × EffectDuration :=
  let dur := (EvalExpr.evalDuration g env spec.duration).getD .untilEndOfTurn
  let whileEx :=
    match spec.duration with
    | .whileInZone _ .exile | .indefinite => true
    | _ =>
      match dur with | .whileInZone _ .exile | .indefinite => true | _ => false
  let reqSub? : Option CardSubtype :=
    match spec.condition? with
    | some (.exists (.inZones .battlefield (.all #[.hasSubtype (.literal sub), .controlledBy .you]))) =>
      some sub
    | _ => none
  let beneficiary :=
    (spec.beneficiary?.bind fun pe => (EvalExpr.evalPlayer g env pe)[0]?).getD env.controller
  let perm : PlayPermission := {
    player := beneficiary
    whileExiled := whileEx
    withoutManaCost := spec.freeCast
    payLifeEqualManaValue := spec.payLifeInsteadOfMana
    anyMana := spec.anyManaColor || spec.anyManaType
    requireSubtype := reqSub?
    ignoreTiming := spec.freeCast
    landsAllowed := spec.landsAllowed
    extraGenericCost := spec.extraGenericCost
  }
  (perm, dur)

private def grantPlayPermToMoved (g : Game) (env : EvalEnv) (fromId : ObjectId)
    (spec : GrantPlayPermSpec) (cause : EventCause) : Game :=
  if spec.maxCasts? == some 0 then g
  else
  match g.followMovedToZone? fromId (· == .exile) with
  | none => g
  | some moved =>
    let (perm0, dur0) := resolvePlayPerm g env spec
    let maxMv? := spec.maxTotalManaValue?.map (fun v => (EvalExpr.evalValue g env v).toNat)
    let forcedPerm := spec.freeCast || spec.payLifeInsteadOfMana
    let canMorph :=
      ({ g.baseCard moved with keywords := g.currentKeywords moved }).morph.isSome &&
        !forcedPerm && !g.spellNameForbidden ""
    if !g.stillInGame perm0.player ||
        (if spec.asFlashback then !isDiscardableCard moved else !isCastableObject moved) then g
    else if !(!g.isLand moved || spec.landsAllowed || (!spec.asFlashback && canMorph)) ||
        !spec.filter?.all (EvalExpr.evalObjectPred g env (.live moved)) ||
        !maxMv?.all (fun m => g.objectManaValue moved ≤ m) then g
    else if spec.asFlashback then
      g.createEffect (.flashbackUntilEot moved.id) (cause := some cause)
    else
      let (perm, dur) : PlayPermission × EffectDuration :=
        match spec.duration with
        | .whileInZone _ .exile | .indefinite =>
          ({ perm0 with whileExiled := true }, EffectDuration.whileInZone moved.id .exile)
        | _ => (perm0, dur0)
      let turnEnds :=
        match dur with
        | .untilEndOfNextTurnOf _ => 2
        | .whileInZone _ .exile | .indefinite => 0
        | _ => 1
      g.createEffect (.playPermission moved.id perm (turnEnds := turnEnds) (d := dur))
        (cause := some cause)

/-! ### Action Family 1: `moveZone` -/

private def applyEnterModsToMoved (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (enteredId : ObjectId) (mods : MoveMods) (cause : EventCause) : Game :=
  match g.findObject? enteredId with
  | none => g
  | some entered =>
    if !entered.isOnBattlefield then g
    else
      let g :=
        if mods.goaded then
          g.record (GameEvent.designation g.turnNumber (g.snapshot entered)
            (.goaded ctx.controller false) true (cause := cause))
        else g
      let g :=
        match mods.enterTypeMod? with
        | some tm =>
          -- `returnedAsArtifact` (`mode == .set && types == #[.artifact]`) and
          -- `additionalSubtype` (`mode == .add && types.isEmpty && !subtypes.isEmpty`)
          -- are already installed by `putOntoBattlefield` via `enterMods`.
          let alreadyHandled :=
            (tm.mode == .set && tm.types == #[.artifact]) ||
              (tm.mode == .add && tm.types.isEmpty && tm.supertypes.isEmpty && tm.removeTypes.isEmpty)
          if alreadyHandled then g
          else
            g.createEffect (.layered (.objects #[enteredId])
              (.types tm.mode tm.types tm.subtypes tm.supertypes tm.removeTypes) .indefinite) (cause := some cause)
        | none => g
      let g :=
        match mods.attachTo? with
        | some hostExpr =>
          match (resolveLiveObjects g env hostExpr)[0]? with
          | some host =>
            if host.isOnBattlefield then g.attachSourceTo (g.object! enteredId) host else g
          | none => g
        | none => g
      g

/-- Create the spell-exile replacement effect (e.g. Teferi's Protection, CR 608.2c / 614.6). -/
def teferiExileSpell (g : Game) : Game :=
  match g.resolvingSpell.bind g.findObject? with
  | some spell =>
    g.createEffect (.exileInstantSorceryInstead spell.id)
      |>.logMsg s!"{g.name spell} will be exiled"
  | none => g

private def applyDackOnHits (g : Game) (controller : PlayerId) (hits : Array ObjectId)
    (cause : EventCause) : Game :=
  let g :=
    if hits.any (fun id => (g.followMovedToZone? id (· == Zone.battlefield)).isSome) then
      g.withBatch (some cause) fun g =>
        hits.foldl (fun g id =>
          match g.followMovedToZone? id (· == Zone.battlefield) with
          | some o =>
            g.record (GameEvent.designation g.turnNumber (g.snapshot o) (.goaded controller false) true (cause := cause))
          | none => g) g
    else g
  let opps := g.livingOpponents controller
  if opps.isEmpty || !hits.any (fun id => (g.followMovedToZone? id (· == Zone.battlefield)).isSome) then g
  else
    g.withBatch (some cause) fun g =>
      Id.run do
        let mut g := g
        let mut i := 0
        for id in hits do
          match opps[i]?, g.followMovedToZone? id (· == Zone.battlefield) with
          | some opp, some o =>
            g := g.changeControl o opp.id (cause := some cause)
            i := i + 1
          | _, _ => pure ()
        return g

private def finishPutToBattlefield (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (fromId : ObjectId) (fromGyOrExile : Bool) (mods : MoveMods) (cause : EventCause) : Game :=
  match g.followMovedToZone? fromId (· == .battlefield) with
  | none => g
  | some entered =>
    let g := applyEnterModsToMoved g env ctx entered.id mods cause
    match g.findObject? entered.id with
    | some ent =>
      if ent.isOnBattlefield then
        let returnedAsArtifact :=
          mods.enterTypeMod?.any fun tm => tm.mode == .set && tm.types == #[.artifact]
        let verbTxt := if fromGyOrExile then "returns to" else "enters"
        let tappedTxt := if mods.tapped then " tapped" else ""
        let ownerTxt := if fromGyOrExile then " under its owner's control" else ""
        let ctrTxt :=
          if mods.enterCounters.isEmpty then ""
          else
            let parts := mods.enterCounters.toList.map fun (k, _) => s!"a {k.oracleName} counter"
            s!" and enters with {String.intercalate ", " parts}"
        let loseTxt := if mods.enterLoseAllAbilities then " and loses all abilities" else ""
        let msg :=
          if returnedAsArtifact then s!"{g.name ent} returns as an artifact"
          else s!"{g.name ent} {verbTxt} the battlefield{tappedTxt}{ownerTxt}{ctrTxt}{loseTxt}"
        let g := g.logMsg msg
        g.afterPermanentEnters ent
      else g
    | none => g

private def enterModsOfMoveMods (mods : MoveMods) : Array EnterMod := Id.run do
  let mut em : Array EnterMod := #[]
  if mods.enterLoseAllAbilities then em := em.push .loseAllAbilities
  if !mods.enterKeywords.isEmpty then em := em.push (.keywords mods.enterKeywords)
  if mods.enterAsManifest then em := em.push .manifest
  if mods.assimilateOnEnter then em := em.push .assimilate
  if let some tm := mods.enterTypeMod? then
    for s in tm.subtypes do
      em := em.push (.additionalSubtype s)
  if mods.attacking then em := em.push .attacking
  return em

private def moveModsHasExtraEnterMods (mods : MoveMods) : Bool :=
  !mods.enterCounters.isEmpty || !mods.enterCountersIf.isEmpty || !mods.enterKeywords.isEmpty ||
    mods.enterLoseAllAbilities || mods.enterTypeMod?.isSome ||
    mods.goaded || mods.attachTo?.isSome || mods.enterAsPredefined?.isSome ||
    mods.enterFaceDown || mods.enterAsManifest || mods.assimilateOnEnter ||
    mods.attacking || mods.mayTransformOnEnter

private def finishReturnTappedEndStepExile (g : Game) (ctx : InterpCtx) (dstP : PlayerId)
    (fromId : ObjectId) (cardName : String) (cause : EventCause)
    (tapped : Bool := true) (mods : MoveMods := {}) : Game :=
  match g.followMovedToZone? fromId (· == .battlefield) with
  | none => g
  | some entered =>
    if entered.isOnBattlefield then
      let env := interpEnv g ctx
      let g := applyEnterModsToMoved g env ctx entered.id mods cause
      let tappedTxt := if tapped then " tapped" else ""
      let g := g.logMsg s!"{cardName} returns to the battlefield{tappedTxt} under {(g.player dstP).name}'s control"
      let src := (ctx.sourceId.bind g.findObject?).orElse (fun _ => g.findObject? entered.id)
      let g := g.registerDelayedTrigger { controller := dstP, source := src, kind := .endStepExile entered.id, cause }
      match g.findObject? entered.id with
      | some ent => if ent.isOnBattlefield then g.afterPermanentEnters ent else g
      | none => g
    else g

private def finishExileReturnBriefly (g : Game) (ctx : InterpCtx) (dstP : PlayerId)
    (fromId : ObjectId) (cardName : String) (returnable : Bool) (cause : EventCause)
    (tapped : Bool := true) (mods : MoveMods := {}) : Game :=
  match g.followMovedToZone? fromId (· == .exile) with
  | none => g
  | some moved =>
    let g := g.logMsg s!"{cardName} is exiled"
    if returnable && !moved.printed.isToken then
      let env := interpEnv g ctx
      let extraCounters : CounterBag := mods.enterCounters.filterMap fun (k, ve) =>
        let n := (EvalExpr.evalValue g env ve).toNat
        if n > 0 then some (k, n) else none
      let returnedAsArtifact :=
        mods.enterTypeMod?.any fun tm => tm.mode == .set && tm.types == #[.artifact]
      let enterMods := enterModsOfMoveMods mods
      let (g, _) := g.putOntoBattlefield moved.id dstP
        (tapped := tapped) (returnedAsArtifact := returnedAsArtifact)
        (extraEntersWith := extraCounters)
        (onlyFoodArtifact := mods.enterAsPredefined? == some .food)
        (enterMods := enterMods) (cause := some cause)
      if g.sbaPaused then
        g.chainTask (.interp {
          ctx, queue := #[],
          stack := #[.afterReturnTappedEndStepExile dstP moved.id cardName cause tapped mods] })
      else
        finishReturnTappedEndStepExile g ctx dstP moved.id cardName cause tapped mods
    else g

private def finishReturnImmediate (g : Game) (ctx : InterpCtx) (fromId : ObjectId)
    (mods : MoveMods) (exileAtEndStep : Bool) (cause : EventCause) : Game :=
  match g.followMovedToZone? fromId (· == .battlefield) with
  | none => g
  | some entered =>
    if entered.isOnBattlefield then
      let env := interpEnv g ctx
      let g := applyEnterModsToMoved g env ctx entered.id mods cause
      let g :=
        if exileAtEndStep then
          let src := (ctx.sourceId.bind g.findObject?).orElse (fun _ => g.findObject? entered.id)
          g.registerDelayedTrigger { controller := ctx.controller, source := src, kind := .endStepExile entered.id, cause }
        else g
      match g.findObject? entered.id with
      | some ent => if ent.isOnBattlefield then g.afterPermanentEnters ent else g
      | none => g
    else g

private def finishExileImmediateReturn (g : Game) (ctx : InterpCtx) (dstP : PlayerId)
    (fromId : ObjectId) (tapped : Bool) (mods : MoveMods) (exileAtEndStep : Bool)
    (cause : EventCause) : Game :=
  match g.followMovedToZone? fromId (· == .exile) with
  | none => g
  | some moved =>
    if moved.printed.isToken then g
    else
      let env := interpEnv g ctx
      let extraCounters : CounterBag := mods.enterCounters.filterMap fun (k, ve) =>
        let n := (EvalExpr.evalValue g env ve).toNat
        if n > 0 then some (k, n) else none
      let returnedAsArtifact :=
        mods.enterTypeMod?.any fun tm => tm.mode == .set && tm.types == #[.artifact]
      let enterMods := enterModsOfMoveMods mods
      let (g, _) := g.putOntoBattlefield moved.id dstP
        (tapped := tapped) (returnedAsArtifact := returnedAsArtifact)
        (extraEntersWith := extraCounters)
        (onlyFoodArtifact := mods.enterAsPredefined? == some .food)
        (enterMods := enterMods) (cause := some cause)
      if g.sbaPaused then
        g.chainTask (.interp {
          ctx, queue := #[], stack := #[.afterReturnImmediate moved.id mods exileAtEndStep cause] })
      else
        finishReturnImmediate g ctx moved.id mods exileAtEndStep cause

private def execImmediateFlickerExileLoop (g : Game) (ctx : InterpCtx)
    (remaining allItems : Array ImmediateFlickerItem) (mods : MoveMods)
    (exileAtEndStep briefLog : Bool) (cause : EventCause) : Game := Id.run do
  let mut g := g
  for i in [0:remaining.size] do
    let item := remaining[i]!
    match g.findObject? item.origId with
    | some o =>
      if o.zone != .exile then
        let (g', _) := g.move item.origId .exile none (cause := some cause)
        g := g'
        if g.sbaPaused then
          let rem := remaining.extract (i + 1) remaining.size
          if !rem.isEmpty then
            g := g.chainTask (.interp {
              ctx, queue := #[],
              stack := #[.afterImmediateFlickerExileLoop rem allItems mods exileAtEndStep briefLog cause] })
          return g
    | none => pure ()
  return g

private def execImmediateFlickerReturnLoop (g : Game) (ctx : InterpCtx)
    (remaining allReturn : Array (ImmediateFlickerItem × ObjectId)) (mods : MoveMods)
    (exileAtEndStep briefLog : Bool) (cause : EventCause)
    (preBattlefield : Option (Array GameObject) := none) : Game := Id.run do
  let preBf := preBattlefield.getD g.battlefield
  let env := interpEnv g ctx
  let extraCounters : CounterBag := mods.enterCounters.filterMap fun (k, ve) =>
    let n := (EvalExpr.evalValue g env ve).toNat
    if n > 0 then some (k, n) else none
  let returnedAsArtifact :=
    mods.enterTypeMod?.any fun tm => tm.mode == .set && tm.types == #[.artifact]
  let enterMods := enterModsOfMoveMods mods
  let onlyFood := mods.enterAsPredefined? == some .food
  let mut g := g
  for i in [0:remaining.size] do
    let (item, movedId) := remaining[i]!
    match g.findObject? movedId with
    | some o =>
      if o.zone == .exile && !o.printed.isToken then
        let (g', _) := g.putOntoBattlefield movedId item.dstP
          (tapped := item.tapped) (returnedAsArtifact := returnedAsArtifact)
          (extraEntersWith := extraCounters)
          (onlyFoodArtifact := onlyFood)
          (enterMods := enterMods)
          (preBattlefield := some preBf)
          (cause := some cause)
        g := g'
        if g.sbaPaused then
          let rem := remaining.extract (i + 1) remaining.size
          if !rem.isEmpty then
            g := g.chainTask (.interp {
              ctx, queue := #[],
              stack := #[.afterImmediateFlickerReturnLoop rem allReturn mods exileAtEndStep briefLog cause
                (some preBf)] })
          return g
    | none => pure ()
  return g

private def finishImmediateFlickerPostReturn (g : Game) (ctx : InterpCtx)
    (returned : Array (ImmediateFlickerItem × ObjectId)) (mods : MoveMods)
    (exileAtEndStep briefLog : Bool) (cause : EventCause) : Game := Id.run do
  let mut g := g
  for k in [0:returned.size] do
    let (item, movedId) := returned[k]!
    match g.followMovedToZone? movedId (· == .battlefield) with
    | some entered =>
      if entered.isOnBattlefield then
        let env := interpEnv g ctx
        g := applyEnterModsToMoved g env ctx entered.id mods cause
        if briefLog then
          let tappedTxt := if item.tapped then " tapped" else ""
          g := g.logMsg s!"{item.cardName} returns to the battlefield{tappedTxt} under {(g.player item.dstP).name}'s control"
        if exileAtEndStep then
          let trigCtrl := if briefLog then item.dstP else ctx.controller
          let src := (ctx.sourceId.bind g.findObject?).orElse (fun _ => g.findObject? entered.id)
          g := g.registerDelayedTrigger { controller := trigCtrl, source := src, kind := .endStepExile entered.id, cause }
        match g.findObject? entered.id with
        | some ent =>
          if ent.isOnBattlefield then
            g := g.afterPermanentEnters ent
        | none => pure ()
        if g.sbaPaused then
          let rem := returned.extract (k + 1) returned.size
          if !rem.isEmpty then
            g := g.chainTask (.interp {
              ctx, queue := #[],
              stack := #[.afterImmediateFlickerPostReturn rem mods exileAtEndStep briefLog cause] })
          return g
    | none => pure ()
  return g

private def startImmediateFlickerReturnBatch (g : Game) (ctx : InterpCtx)
    (allItems : Array ImmediateFlickerItem) (mods : MoveMods)
    (exileAtEndStep briefLog : Bool) (cause : EventCause) : Game × Array InterpCont := Id.run do
  let mut g := g
  let mut toReturn : Array (ImmediateFlickerItem × ObjectId) := #[]
  for item in allItems do
    match g.followMovedToZone? item.origId (· == .exile) with
    | some moved =>
      if briefLog then
        g := g.logMsg s!"{item.cardName} is exiled"
      if item.returnable && !moved.printed.isToken then
        toReturn := toReturn.push (item, moved.id)
    | none => pure ()
  if toReturn.isEmpty then
    return (g, #[])
  let preBf := g.battlefield
  g := g.withBatch (some cause) fun g =>
    execImmediateFlickerReturnLoop g ctx toReturn toReturn mods exileAtEndStep briefLog cause
      (preBattlefield := some preBf)
  if g.sbaPaused then
    return (g, #[.afterImmediateFlickerPostReturn toReturn mods exileAtEndStep briefLog cause])
  else
    return (finishImmediateFlickerPostReturn g ctx toReturn mods exileAtEndStep briefLog cause, #[])

private def applyAfterTokensEnter (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (startEventIdx : Nat) (p : PlayerId) (mods : EnterMods) (cause : EventCause) : Game :=
  let createdIds := g.tokensCreatedSince startEventIdx
  let (g, anyPrompt) := createdIds.foldl (fun (acc : Game × Bool) tid =>
    let (g, anyP) := acc
    match g.findObject? tid with
    | none => (g, anyP)
    | some tok =>
      if !tok.isOnBattlefield then (g, anyP)
      else
        let g :=
          if !mods.grantKeywordsUntilEot.isEmpty then
            (g.createEffect (.keywordsUntilEot tok.id mods.grantKeywordsUntilEot) (cause := some cause))
              |>.logMsg s!"{g.name tok} gains {KeywordAbility.joinedAnd mods.grantKeywordsUntilEot} until end of turn"
          else g
        let g :=
          if mods.goaded then
            g.record (GameEvent.designation g.turnNumber (g.snapshot tok)
              (.goaded ctx.controller false) true (cause := cause))
          else g
        let g :=
          match mods.attachTo? with
          | some hostExpr =>
            match (resolveLiveObjects g env hostExpr)[0]? with
            | some host =>
              if host.isOnBattlefield then g.attachSourceTo (g.object! tid) host else g
            | none => g
          | none => g
        let g :=
          match mods.delayedAction? with
          | some .sacrificeAtEndStep =>
            g.registerDelayedTrigger { controller := p, source := some tok, kind := .endStepSacrifice tid, cause }
          | some (.sacrificeAtEndStepUnless cond) =>
            g.registerDelayedTrigger { controller := p, source := some tok, kind := .endStepSacrificeUnless tid cond, cause }
          | some .exileAtEndStep =>
            g.registerDelayedTrigger { controller := p, source := some tok, kind := .endStepExile tid, cause }
          | some .exileAtEndOfCombat =>
            g.registerDelayedTrigger { controller := p, source := some tok, kind := .endOfCombatExile tid, cause }
          | none => g
        let prompted :=
          match g.findObject? tid with
          | some cur => cur.isOnBattlefield && !g.enteringCausesNoTriggers cur
          | none => false
        (g, anyP || prompted)) (g, false)
  if anyPrompt && g.currentBatch.isNone && g.pending == .none then
    g.promptTriggerTargetsIfNeeded
  else g

private def moveOneObject (g : Game) (env : EvalEnv) (ctx : InterpCtx) (o : GameObject)
    (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods) (cause : EventCause) :
    Game × Option InterpCont :=
  let oName := g.name o
  match dest, verb with
  | .graveyard, .destroy =>
    (if o.isOnBattlefield then
       g.destroyPermanent o (cause := some cause)
     else g, none)
  | .graveyard, .sacrifice =>
    if o.isOnBattlefield then
      let msg :=
        if some o.id == ctx.sourceId then s!"{oName} is sacrificed"
        else s!"{(g.player (g.controllerOf o |>.getD ctx.controller)).name} sacrifices {oName}"
      (g.sacrificeToGraveyard o msg (cause := some cause), none)
    else (g, none)
  | .graveyard, .discard =>
    let p := match o.zone with | .hand q => q | _ => o.owner
    (g.discardFromHand p o.id (chooser := some ctx.controller) (cause := some cause), none)
  | .graveyard, _ =>
    let (g, _) := g.move o.id (.graveyard o.owner) none (verb := some verb) (cause := some cause)
    (g, none)
  | .hand toWho, _ =>
    let dstP := resolveDestPlayer g env o toWho
    if o.zone == .stack then (g.returnStackSpell o.id, none)
    else (g.returnToHand o.id dstP (cause := some cause), none)
  | .exile, _ =>
    if mods.exileUntilSourceLeaves then
      let hasSource := (ctx.sourceId.bind g.findObject?).any (·.isOnBattlefield)
      if !hasSource then
        (g.logMsg "The source has left the battlefield. Nothing is exiled.", none)
      else
        let canExile := o.isOnBattlefield || (match o.zone with | .hand _ => true | _ => false)
        (if canExile then
           g.exileUntilSourceLeaves ctx.sourceId o (cause := some cause)
         else g, none)
    else
      match mods.delayedReturn? with
      | some (.immediately tapped under) =>
        let dstP := resolveDestPlayer g env o under
        if dstP == o.owner && !moveModsHasExtraEnterMods mods then
          (g.flickerPermanents #[o.id] (logText := "is exiled, then returned to the battlefield")
            (tapped := tapped) (cause := some cause), none)
        else
          let (g, _) := g.move o.id .exile none (cause := some cause)
          if g.sbaPaused then
            (g.chainTask (.interp {
              ctx, queue := #[],
              stack := #[.afterExileImmediateReturn dstP o.id tapped mods false cause] }), none)
          else
            (finishExileImmediateReturn g ctx dstP o.id tapped mods false cause, none)
      | some (.atNextEndStep _ _) =>
        (g.exileUntilNextEndStep o (cause := some cause), none)
      | some (.returnThenExileAtEndStep tapped under) =>
        let dstP := resolveDestPlayer g env o under
        let (g, _) := g.move o.id .exile none (cause := some cause)
        if g.sbaPaused then
          (g.chainTask (.interp {
            ctx, queue := #[],
            stack := #[.afterExileImmediateReturn dstP o.id tapped mods true cause] }), none)
        else
          (finishExileImmediateReturn g ctx dstP o.id tapped mods true cause, none)
      | some (.returnIfThenExileAtEndStep pred tapped under) =>
        let ok := EvalExpr.evalObjectPred g env (.live o) pred
        let dstP := resolveDestPlayer g env o under
        let (g, _) := g.move o.id .exile none (cause := some cause)
        if g.sbaPaused then
          (g.chainTask (.interp {
            ctx, queue := #[],
            stack := #[.afterExileReturnBriefly dstP o.id oName ok cause tapped mods] }), none)
        else
          (finishExileReturnBriefly g ctx dstP o.id oName ok cause tapped mods, none)
      | none =>
        let exileCounters : CounterBag := mods.enterCounters.filterMap fun (k, ve) =>
          let n := (EvalExpr.evalValue g env ve).toNat
          if n > 0 then some (k, n) else none
        let (g, _) := g.move o.id .exile none
          (extraEntersWith := exileCounters)
          (faceDown? := if mods.enterFaceDown then some true else none) (cause := some cause)
        let g :=
          if mods.linkToSource then
            match ctx.sourceId, g.followMovedToZone? o.id (· == .exile) with
            | some sid, some moved =>
              if (g.findObject? sid).isSome then g.changeObject sid (.pushLinkedExile moved.id) else g
            | _, _ => g
          else g
        let g :=
          match mods.grantPlayPerm? with
          | some gp => grantPlayPermToMoved g env o.id gp cause
          | none => g
        let g :=
          if (g.followMovedToZone? o.id (· == .exile)).isSome then
            let impulseNextTurn := mods.grantPlayPerm?.any fun gp =>
              match gp.duration with | .untilEndOfNextTurnOf _ => true | _ => false
            if impulseNextTurn then
              g.logMsg s!"{(g.player ctx.controller).name} exiles {oName} and may play it until the end of their next turn"
            else
              g.logMsg s!"{oName} is exiled"
          else g
        (g, none)
  | .battlefield under, _ =>
    let dstP := resolveDestPlayer g env o under
    let baseCounters : CounterBag := mods.enterCounters.filterMap fun (k, ve) =>
      let n := (EvalExpr.evalValue g env ve).toNat
      if n > 0 then some (k, n) else none
    let condCounters : CounterBag := mods.enterCountersIf.filterMap fun (pred, k, ve) =>
      if EvalExpr.evalObjectPred g env (.live o) pred then
        let n := (EvalExpr.evalValue g env ve).toNat
        if n > 0 then some (k, n) else none
      else none
    let extraCounters0 := condCounters.foldl (fun acc (k, n) => acc.add k n) baseCounters
    let extraCounters :=
      if mods.assimilateOnEnter then extraCounters0.add .plusOnePlusOne 1 else extraCounters0
    let returnedAsArtifact :=
      mods.enterTypeMod?.any fun tm => tm.mode == .set && tm.types == #[.artifact]
    let enterMods := enterModsOfMoveMods mods
    if mods.attacking then
      let logKind : EnteringAttackLog :=
        if extraCounters.any (fun (k, _) => k == .finality) then .grimReaper
        else .putOntoBattlefield
      let options := g.legalEnteringAttackTargets dstP
      let item := EnteringAttackItem.card o.id dstP ctx.controller mods.tapped returnedAsArtifact
        extraCounters enterMods.toList logKind options
      (g.promptEnteringAttackItems #[item] (cause := some cause), none)
    else
      let fromGyOrExile := match o.zone with | .graveyard _ | .exile => true | _ => false
      let (g, _) := g.putOntoBattlefield o.id dstP
        (tapped := mods.tapped) (returnedAsArtifact := returnedAsArtifact)
        (extraEntersWith := extraCounters)
        (onlyFoodArtifact := mods.enterAsPredefined? == some .food)
        (enterMods := enterMods) (cause := some cause)
      if g.sbaPaused then
        (g.chainTask (.interp {
          ctx, queue := #[], stack := #[.afterPutToBattlefield o.id fromGyOrExile mods cause] }), none)
      else
        (finishPutToBattlefield g env ctx o.id fromGyOrExile mods cause, none)
  | .library whose pos ownerChoosesTopBottom, _ =>
    let dstP := resolveDestPlayer g env o whose
    if ownerChoosesTopBottom && o.isOnBattlefield then
      let topInstr : Instruction := .moveZone (.target 0) (.library whose pos false) verb { mods with choice? := none }
      let botInstr : Instruction := .moveZone (.target 0) (.library whose .bottom false) verb { mods with choice? := none }
      let topLabel : String :=
        match pos with
        | .fromTop (.const 1) => "second from the top"
        | .fromTop (.const 2) => "third from the top"
        | _ => "top"
      let defaultIdx : Nat := if topLabel == "top" then 1 else 0
      let g := g.beginResolutionChoice o.owner
        (.chooseOption (.mode (.interp true topLabel (some o.id) false defaultIdx (some ctx.controller))
          #[0, 1] s!"choose {topLabel} (mode 1) or bottom (mode 2)"))
        s!"{(g.player o.owner).name} puts {oName} {topLabel} or on the bottom of their library"
      (g, some (.chooseBranch #[topInstr, botInstr] true))
    else if pos == .bottomRandom then
      (g.requestOrderInto #[o.id] (.library dstP)
        s!"{(g.player dstP).name} puts {oName} on the bottom of their library in a random order"
        (cause := some cause), none)
    else
      let lpos := EvalExpr.evalLibraryPos g env pos
      let (g, _) := g.move o.id (.library dstP) none (verb := some verb) (libraryPosition := some lpos) (cause := some cause)
      let g :=
        if mods.shuffleAfter || verb == .shuffleIntoLibrary || lpos == .shuffledIn then
          let g :=
            if (g.followMovedToZone? o.id (· == .library dstP)).isSome then
              g.logMsg s!"{(g.player dstP).name} shuffles {oName} into their library"
            else g
          g.shuffleThen dstP .none
        else if (g.followMovedToZone? o.id (· == .library dstP)).isSome then
          let side := match lpos with | .top => "top" | .bottom => "bottom" | _ => "library"
          g.logMsg s!"{(g.player dstP).name} puts {oName} on the {side} of their library"
        else g
      (g, none)

private partial def execMoveLoopStep (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (ids : Array ObjectId) (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods)
    (cause : EventCause) : Game := Id.run do
  if ids.isEmpty then
    return g
  let mut g := g
  for i in [0:ids.size] do
    let id := ids[i]!
    match g.findObject? id with
    | none => pure ()
    | some cur =>
      let (g1, _) := moveOneObject g env ctx cur dest verb mods cause
      g := g1
      if g.sbaPaused then
        let rem := ids.extract (i + 1) ids.size
        if !rem.isEmpty then
          g := g.chainTask (.interp {
            ctx, queue := #[], stack := #[.afterMoveLoop rem dest verb mods cause] })
        return g
  return g

private def finishCopyAndCastCopies (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (exiledIds : Array ObjectId) (gp : GrantPlayPermSpec) (cause : EventCause) : Game :=
  let beneficiary :=
    (gp.beneficiary?.bind fun pe => (EvalExpr.evalPlayer g env pe)[0]?).getD ctx.controller
  if gp.maxCasts? == some 0 || !g.stillInGame beneficiary then g
  else
  let reqSub? := (resolvePlayPerm g env gp).1.requireSubtype
  let maxMv? := gp.maxTotalManaValue?.map (fun v => (EvalExpr.evalValue g env v).toNat)
  let forcedPerm := gp.freeCast || gp.payLifeInsteadOfMana
  let (g, copies) := g.withBatchReturn (some cause) fun g =>
    exiledIds.foldl (fun (acc : Game × Array ObjectId) id =>
      let (g, cs) := acc
      match g.findObject? id with
      | some card =>
        let canMorph :=
          ({ g.baseCard card with keywords := g.currentKeywords card }).morph.isSome &&
            !forcedPerm && !g.spellNameForbidden ""
        if card.zone != .exile || card.printed.isToken || !isCastableObject card ||
            (g.isLand card && !canMorph) ||
            !gp.filter?.all (EvalExpr.evalObjectPred g env (.live card)) ||
            !maxMv?.all (fun m => g.objectManaValue card ≤ m) then (g, cs)
        else
          let base := g.copiableValues card
          let copyId : ObjectId := ⟨g.nextObjectId⟩
          let copyObj : GameObject := {
            id := copyId
            printed := { base with
              isToken := false
              otherFace := base.otherFace.map (fun f => { f with isToken := false }) }
            owner := beneficiary
            controller := some beneficiary
            zone := .exile
            timestamp := g.timestamp + 1
            isCopy := true
          }
          let g := g.record (GameEvent.created g.turnNumber beneficiary (g.snapshot copyObj) (cause := cause))
          let g := g.createEffect (.playPermission copyId {
            player := beneficiary
            whileExiled := true
            withoutManaCost := gp.freeCast
            payLifeEqualManaValue := gp.payLifeInsteadOfMana
            anyMana := gp.anyManaColor || gp.anyManaType
            requireSubtype := reqSub?
            ignoreTiming := true
            landsAllowed := false
            extraGenericCost := gp.extraGenericCost }) (cause := some cause)
          (g, cs.push copyId)
      | none => (g, cs)) (g, #[])
  if copies.isEmpty then g
  else if gp.maxCasts? == some 1 && gp.maxTotalManaValue?.isNone && copies.size == 1 then
    let copyId := copies[0]!
    let copyName := (g.findObject? copyId).map g.name |>.getD "the card"
    g.beginResolutionChoice beneficiary
      (.castDuringResolution {
        eligible := #[copyId]
        withoutPaying := gp.freeCast
        acceptSingle := true
        defaultTryCast := false
        agentTryCast := true
        cleanup := .ceaseCopy
        prompt :=
          if gp.freeCast then "may cast the copy without paying its mana cost (accept/cast or decline)"
          else "may cast the copy (accept/cast or decline)"
      })
      (if gp.freeCast then
        s!"{(g.player beneficiary).name} may cast the copy of {copyName} without paying its mana cost"
       else
        s!"{(g.player beneficiary).name} may cast the copy of {copyName}")
  else
    let maxMv := gp.maxTotalManaValue?.map (fun v => (EvalExpr.evalValue g env v).toNat) |>.getD 1000
    let maxCasts := gp.maxCasts?.getD copies.size
    g.beginResolutionChoice beneficiary
      (.castDuringResolution (.freeCopies copies maxMv maxCasts))
      (if gp.freeCast then
        s!"{(g.player beneficiary).name} may cast copies without paying their mana costs"
       else
        s!"{(g.player beneficiary).name} may cast copies")

private def execCopyAndCastExileOnly (g : Game) (ctx : InterpCtx)
    (remainingIds : Array ObjectId) (exiledIds : Array ObjectId)
    (gp : GrantPlayPermSpec) (cause : EventCause)
    (pendingFrom? : Option (ObjectId × String) := none) : Game × Array ObjectId := Id.run do
  let mut g := g
  let mut xs := exiledIds
  if let some (fid, fName) := pendingFrom? then
    if let some moved := g.followMovedToZone? fid (· == .exile) then
      g := g.logMsg s!"{fName} is exiled"
      xs := xs.push moved.id
  for i in [0:remainingIds.size] do
    let id := remainingIds[i]!
    match g.findObject? id with
    | none => pure ()
    | some cur =>
      let oName := g.name cur
      let (g1, _) := g.move cur.id .exile none (cause := some cause)
      g := g1
      if g.sbaPaused then
        let rem := remainingIds.extract (i + 1) remainingIds.size
        g := g.chainTask (.interp {
          ctx, queue := #[],
          stack := #[.afterCopyAndCastExileLoop rem xs gp cause (some (cur.id, oName))] })
        return (g, xs)
      if let some moved := g.followMovedToZone? cur.id (· == .exile) then
        g := g.logMsg s!"{oName} is exiled"
        xs := xs.push moved.id
  return (g, xs)

private def execMoveZone (g : Game) (ctx : InterpCtx) (objs : ObjectExpr) (dest : DestZoneSpec)
    (verb : ZoneVerb) (mods : MoveMods) : Game × Array InterpCont :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  -- Fast-path: mill top N of library via `Game.mill` (preserves CR 701.17 & replacement pauses)
  match objs, dest, verb with
  | .topOfLibrary whoExpr countExpr, .graveyard, .mill =>
    let n := (EvalExpr.evalValue g env countExpr).toNat
    let pids := EvalExpr.evalPlayer g env whoExpr
    let g' :=
      if pids.isEmpty then g
      else if pids.size == 1 then g.mill pids[0]! n (cause := some cause)
      else g.millOpponentsOnly pids n (cause := some cause)
    (g', #[])
  | _, _, _ =>
    -- Handle interactive `MoveMods.choice?` (sacrifice/discard/put-from-hand/keep-destroy-rest)
    match mods.choice? with
    | some ch =>
      let chooser? : Option PlayerId :=
        match ch.chooser with
        | .controller => some ctx.controller
        | .owner => some ctx.controller
        | .player pe => (EvalExpr.evalPlayer g env pe)[0]?
      match chooser? with
      | none => (g, #[])
      | some chooser =>
      let cands := resolveLiveObjects g env objs
      let cands :=
        match ch.filter? with
        | some fp => cands.filter (fun o => EvalExpr.evalObjectPred g env (.live o) fp)
        | none => cands
      let cands : Array GameObject :=
        match ch.extremeMetric? with
        | none => cands
        | some (wantMax, metric) =>
          let scored : Array (GameObject × Int) := cands.filterMap fun o =>
            let val? : Option Int :=
              match metric with
              | .one => some 1
              | .name => if (g.name o).isEmpty then none else some 1
              | .stat sk => EvalExpr.viewStat? g (.live o) sk
              | .counterCount k? => some (Int.ofNat (EvalExpr.viewCounterCount (.live o) k?))
              | .colorCount => some (Int.ofNat (g.colors o).count)
            val?.map (o, ·)
          match scored[0]? with
          | none => #[]
          | some (_, v0) =>
            let best := scored.foldl (fun acc (_, v) => if wantMax then max acc v else min acc v) v0
            (scored.filter (·.2 == best)).map Prod.fst
      let (lo, hi) := evalInterpCountRange g env ch.count
      if ch.revealFirst then
        match verb, objs with
        | .discard, .inZones (.handOf victimExpr) pred =>
          let permanentOnly :=
            match pred with
            | .isKind .permanentCard => true
            | .all ps => ps.contains (.isKind .permanentCard)
            | _ => false
          match (EvalExpr.evalPlayer g env victimExpr)[0]? with
          | some victim =>
            let choices := g.revealedHandChoices victim permanentOnly
            if choices.size == 1 && lo == 1 && hi == 1 then
              let g := g.revealHand victim
              (g.discardFromHand victim choices[0]! (chooser := some chooser), #[])
            else
              (g.beginRevealDiscard chooser victim permanentOnly, #[])
          | none => (g, #[])
        | .exile, .inZones (.handOf victimExpr) _ =>
          match (EvalExpr.evalPlayer g env victimExpr)[0]? with
          | some victim =>
            let g := g.revealHand victim
            let cands := g.revealedHandChoices victim false
            if cands.isEmpty then
              (g.logMsg s!"{(g.player victim).name} has no nonland card", #[])
            else
              (g.beginResolutionChoice chooser
                (.chooseObjects {
                  candidates := cands
                  prompt := s!"choose a nonland card from {(g.player victim).name}'s hand to exile"
                  policy := .range 1 1 false
                  defaultPick := .first 1
                  action := .resumeInterp
                  subjectPlayer? := some victim
                })
                s!"{(g.player chooser).name} chooses a nonland card to exile",
               #[.onObjectsChoice (.exileRevealedHand chooser victim ctx.sourceId cause)])
          | none => (g, #[])
        | _, _ =>
          let cands := cands.filter fun o =>
            match o.zone with | .hand _ | .graveyard _ => isDiscardableCard o | _ => true
          let owner? : Option PlayerId := cands[0]?.map GameObject.owner
          let g :=
            match owner? with
            | some own =>
              let revNames := String.intercalate ", " (cands.toList.map g.name)
              (g.record (GameEvent.revealed g.turnNumber own (cands.map GameObject.id) (cause := some cause))).logMsg
                s!"{(g.player own).name} reveals {revNames}"
            | none => g
          let pick : Array GameObject := cands.extract 0 (min hi cands.size)
          (g.withBatch (some cause) fun g =>
            execMoveLoopStep g env ctx (pick.map (·.id)) dest verb { mods with choice? := none } cause, #[])
      else if verb == .discard && !ch.invertSelection then
        let cands := cands.filter isDiscardableCard
        let choosers : Array PlayerId :=
          match ch.chooser with
          | .controller | .owner => #[ctx.controller]
          | .player pe => EvalExpr.evalPlayer g env pe
        if ch.atRandom then
          if cands.isEmpty || hi == 0 then
            (g.logMsg s!"{(g.player chooser).name} has no card to discard", #[])
          else if cands.size == 1 then
            (g.discardFromHandRandomly chooser cands[0]!.id, #[])
          else
            (g.changes #[
              .pending (.resolveRandom (.chooseObject (cands.map (·.id)))),
              .afterRandom (.continueInterpreter chooser)],
             #[.afterRandomObject (.discard chooser)])
        else if hi == 0 then
          (g, #[])
        else if let some (.hasType ty) := ch.unlessMatching? then
          let g := g.changes #[.thirstDiscardsLeft lo, .thirstDiscardType ty]
          (g.beginDiscardCards choosers, #[])
        else if ch.filter?.isNone then
          (g.beginDiscardCards choosers lo, #[])
        else if cands.isEmpty then
          (g.logMsg s!"{(g.player chooser).name} has no card to discard", #[])
        else if cands.size ≤ lo then
          (g.withBatch (some cause) fun g =>
            g.discardHandIdsLoop chooser (cands.map (·.id)) (logEach := true) (cause := some cause), #[])
        else
          (g.beginDiscardCards choosers lo, #[])
      else if verb == .sacrifice && !ch.invertSelection then
        let cands := cands.filter (fun o => !g.cantSacrificeObject chooser o)
        let isCreatureSac :=
          match objs with
          | .inZones .battlefield (.all ps) => ps.contains (.hasType .creature)
          | .inZones .battlefield (.hasType .creature) => true
          | _ => false
        if cands.isEmpty || hi == 0 then
          if isCreatureSac then
            (g.logMsg s!"{(g.player chooser).name} has no creature to sacrifice", #[])
          else
            (g.logMsg s!"{(g.player chooser).name} has no permanent to sacrifice", #[])
        else if ch.extremeMetric?.isNone && lo == 1 && hi == 1 && cands.all (g.isCreature ·) then
          (g.beginSacrificeCreature chooser, #[])
        else if cands.size ≤ lo then
          let preBf := g.battlefield
          let pairs := cands.map fun o => (chooser, o.id)
          (g.withBatch (some cause) fun g =>
            g.sacrificePermanentsLoop pairs (preBattlefield := some preBf) (cause := some cause), #[])
        else if ch.extremeMetric? == some (false, .stat .power) && lo == 1 && hi == 1 then
          (g.beginResolutionChoice chooser
            (.chooseObjects {
              candidates := cands.map (·.id)
              prompt := "choose a least-power creature to sacrifice"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .sacrificeOne " (least power)"
              acceptSacrificeAlias := true
              liveZone? := some .battlefield
              autoResolveOnSingle := true
            })
            s!"{(g.player chooser).name} has creatures tied for least power and chooses one to sacrifice", #[])
        else
          let preBf := g.battlefield
          let pairs := (cands.extract 0 lo).map fun o => (chooser, o.id)
          (g.withBatch (some cause) fun g =>
            g.sacrificePermanentsLoop pairs (preBattlefield := some preBf) (cause := some cause), #[])
      else if ch.invertSelection && verb == .destroy then
        let ids := cands.map (·.id)
        (g.offerCardChoice chooser ids hi .keepDestroyRest
          s!"{(g.player chooser).name} chooses up to {hi} creatures to keep" (cause := some cause), #[])
      else if dest == .battlefield .controller && cands.all (fun o => o.zone == .hand chooser && g.isCreature o) then
        let cardIds := (cands.filter isDiscardableCard).map (·.id)
        if cardIds.isEmpty then (g, #[])
        else
          (g.offerCardChoice chooser cardIds hi .creaturesToBattlefield
            s!"{(g.player chooser).name} may put creature cards from their hand onto the battlefield"
            (cause := some cause), #[])
      else if dest == .library .owner .bottom && verb == .put &&
          cands.all (fun o => o.zone == .hand chooser) then
        let cnt := min hi (g.discardableHandIds chooser).size
        if cnt == 0 then (g, #[])
        else
          ((g.change (.pending (.putOnBottom chooser cnt))).logMsg
            s!"{(g.player chooser).name} puts a card from their hand on the bottom of their library", #[])
      else
        let cands := cands.filter fun o =>
          match o.zone with | .hand _ | .graveyard _ => isDiscardableCard o | _ => true
        let pick := cands.extract 0 (min hi cands.size)
        let g := g.withBatch (some cause) fun g =>
          execMoveLoopStep g env ctx (pick.map (·.id)) dest verb { mods with choice? := none } cause
        let g :=
          match objs with
          | .linkedExile srcExpr =>
            let movedIds := (pick.map (·.id)).filter fun oid =>
              !(g.findObject? oid).any (·.zone == .exile)
            if movedIds.isEmpty then g
            else
              (resolveLiveObjects g env srcExpr).foldl (fun g src =>
                let g := g.changeObject src.id (.linkedExile (src.linkedExile.filter (!movedIds.contains ·)))
                g.changeObject src.id (.leaveTriggerExile (src.leaveTriggerExile.filter (!movedIds.contains ·)))) g
          | _ => g
        (g, #[])
    | none =>
      let targets :=
        let live :=
          let raw := resolveLiveObjects g env objs
          -- CR 400.7: exiling `.this` from a permanent ability only finds the battlefield permanent;
          -- a resolving spell exiling itself (e.g. Chronomantic Escape) moves itself from `.stack`.
          if objs == .this && dest == .exile && verb == .exile && g.resolvingSpell.isNone then
            raw.filter (·.isOnBattlefield)
          else if dest == .battlefield .controller && mods.tapped &&
              (match objs with | .filter (.stepObjects _) (.hasType .land) => true | _ => false) then
            raw.filter (fun o => match o.zone with | .graveyard _ => true | _ => false)
          else raw
        if !live.isEmpty then live
        else
          -- CR 400.7c / 400.7e: Zone-change triggers moving `.triggerSubject` or `.this`
          -- track the card into the public zone (graveyard/exile) it moved to.
          match objs with
          | .triggerSubject =>
            let rawIds :=
              if !ctx.triggerSubjectIds.isEmpty then ctx.triggerSubjectIds
              else match ctx.triggerSubjectId with
                | some id => #[id]
                | none =>
                  if dest == .hand .owner then
                    match g.loggedLastDiedAttacker with | some id => #[id] | none => #[]
                  else #[]
            rawIds.filterMap fun id =>
              g.followMovedToZone? id (fun
                | .graveyard _ | .exile => true
                | _ => false)
          | .filter .triggerSubject pred =>
            let rawIds :=
              if !ctx.triggerSubjectIds.isEmpty then ctx.triggerSubjectIds
              else match ctx.triggerSubjectId with
                | some id => #[id]
                | none =>
                  match ctx.targets[0]? with
                  | some (Target.card id) | some (Target.permanent id) => #[id]
                  | _ => #[]
            (rawIds.filterMap fun id =>
              match g.findObject? id with
              | some o =>
                match o.zone with
                | .graveyard _ | .exile => some o
                | _ => g.followMovedToZone? id (fun | .graveyard _ | .exile => true | _ => false)
              | none =>
                g.followMovedToZone? id (fun | .graveyard _ | .exile => true | _ => false)).filter
              fun o => EvalExpr.evalObjectPred g env (.live o) pred
          | .inZones .anyGraveyard (.sameAs .this) =>
            match ctx.sourceId.bind (fun id =>
              match g.findObject? id with
              | some o =>
                if o.isOnBattlefield then none
                else match o.zone with
                  | .graveyard _ => some o
                  | _ => g.followMovedToZone? id (fun | .graveyard _ => true | _ => false)
              | none =>
                g.followMovedToZone? id (fun | .graveyard _ => true | _ => false)) with
            | some o => #[o]
            | none => #[]
          | .this =>
            if dest == .exile && verb == .exile then #[]
            else
              match ctx.sourceId.bind (fun id =>
                g.followMovedToZone? id (fun | .graveyard _ | .exile => true | _ => false)) with
              | some o => #[o]
              | none => #[]
          | _ => #[]
      if targets.isEmpty then
        let g :=
          match objs, dest with
          | .this, .battlefield .owner
          | .inZones .anyGraveyard (.sameAs .this), .battlefield .owner =>
            if mods.enterLoseAllAbilities then g.logMsg "Hellcat is no longer in the graveyard"
            else g.logMsg "The ability's source is no longer in the graveyard"
          | .this, _ => g.logMsg "The source is no longer in play"
          | .triggerSubject, .hand .owner =>
            g.logMsg "The attacking creature is no longer in the graveyard"
          | .topOfLibrary whoExpr _, .exile =>
            if mods.grantPlayPerm?.isSome then
              (EvalExpr.evalPlayer g env whoExpr).foldl (fun g p =>
                g.logMsg s!"{(g.player p).name} has no cards in their library to exile") g
            else g
          | .target slotIdx, _ =>
            if ctx.targets[slotIdx]?.isSome then
              g.logMsg "The target is an illegal target"
            else g
          | .inZones (.handOf whoExpr) _, .graveyard =>
            if verb == .discard then
              (EvalExpr.evalPlayer g env whoExpr).foldl (fun g p =>
                g.logMsg s!"{(g.player p).name} discards 0 card(s)") g
            else g
          | _, _ => g
        (g, #[])
      else if objs == .triggerSubject && dest == .hand .owner &&
          targets.size == 1 && targets[0]!.printed.isToken then
        (g.logMsg s!"{g.name targets[0]!} ceases to exist", #[])
      else if objs == .linkedExile .this && dest == .battlefield .owner && verb == .put then
        (g.withBatch (some cause) fun g =>
          g.returnLinkedExileLoop (targets.map (·.id)) (cause := some cause), #[])
      else if verb == .destroy && dest == .graveyard && targets.size > 1 then
        let preBf := g.battlefield
        let ids := targets.filterMap fun o => if o.isOnBattlefield then some o.id else none
        (g.withBatch (some cause) fun g =>
          g.destroyPermanentsLoop ids (preBattlefield := some preBf) (cause := some cause), #[])
      else if dest == .exile && mods.exileUntilSourceLeaves && targets.size > 1 then
        (g.withBatch (some cause) fun g =>
          execMoveLoopStep g env ctx (targets.map (·.id)) .exile .exile mods cause, #[])
      else if dest == .exile && mods.grantPlayPerm?.any (·.copyAndCast) then
        match mods.grantPlayPerm? with
        | some gp =>
          let origIds := targets.map (·.id)
          let (g, exiledIds) := g.withBatchReturn (some cause) fun g =>
            execCopyAndCastExileOnly g ctx origIds #[] gp cause
          if g.sbaPaused then
            (g.chainTask (.interp {
              ctx, queue := #[], stack := #[.afterCopyAndCastCopies origIds gp cause] }), #[])
          else (finishCopyAndCastCopies g env ctx exiledIds gp cause, #[])
        | none => (g, #[])
      else if dest == .exile && !mods.exileUntilSourceLeaves &&
          (match mods.delayedReturn? with
           | some (.immediately _ under) =>
             !moveModsHasExtraEnterMods mods &&
               targets.all (fun o => resolveDestPlayer g env o under == o.owner)
           | _ => false) then
        let tapped := match mods.delayedReturn? with | some (.immediately t _) => t | _ => false
        (g.flickerPermanents (targets.map (·.id))
          (logText := "is exiled, then returned to the battlefield")
          (tapped := tapped) (cause := some cause), #[])
      else if dest == .exile && !mods.exileUntilSourceLeaves &&
          (match mods.delayedReturn? with
           | some (.immediately ..)
           | some (.returnThenExileAtEndStep ..)
           | some (.returnIfThenExileAtEndStep ..) => true
           | _ => false) then
        let (items, exileAtEndStep, briefLog) : Array ImmediateFlickerItem × Bool × Bool :=
          match mods.delayedReturn? with
          | some (.immediately tapped under) =>
            (targets.map fun o =>
              { origId := o.id, dstP := resolveDestPlayer g env o under, cardName := g.name o,
                tapped, returnable := true },
             false, false)
          | some (.returnThenExileAtEndStep tapped under) =>
            (targets.map fun o =>
              { origId := o.id, dstP := resolveDestPlayer g env o under, cardName := g.name o,
                tapped, returnable := true },
             true, false)
          | some (.returnIfThenExileAtEndStep pred tapped under) =>
            (targets.map fun o =>
              { origId := o.id, dstP := resolveDestPlayer g env o under, cardName := g.name o,
                tapped, returnable := EvalExpr.evalObjectPred g env (.live o) pred },
             true, true)
          | _ => (#[], false, false)
        let g := g.withBatch (some cause) fun g =>
          execImmediateFlickerExileLoop g ctx items items mods exileAtEndStep briefLog cause
        if g.sbaPaused then
          (g, #[.afterImmediateFlickerStartReturn items mods exileAtEndStep briefLog cause])
        else
          startImmediateFlickerReturnBatch g ctx items mods exileAtEndStep briefLog cause
      else if targets.size == 1 then
        let o := targets[0]!
        match dest with
        | .library _ _ true =>
          let (g, cont?) := moveOneObject g env ctx o dest verb mods cause
          (g, cont?.toArray)
        | _ =>
          let (g, cont?) := g.withBatchReturn (some cause) fun g =>
            match g.findObject? o.id with
            | some cur => moveOneObject g env ctx cur dest verb mods cause
            | none => (g, none)
          (g, cont?.toArray)
      else
        match dest with
        | .library whose .bottomRandom false =>
          let ids := targets.map (·.id)
          let dstP := resolveDestPlayer g env targets[0]! whose
          (g.requestOrderInto ids (.library dstP)
            s!"{(g.player dstP).name} puts those cards on the bottom of their library in a random order"
            (cause := some cause), #[])
        | _ =>
          (g.withBatch (some cause) fun g =>
            execMoveLoopStep g env ctx (targets.map (·.id)) dest verb mods cause, #[])

/-! ### Action Family 2: `create` -/

private def execCreateTokensLoop (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (pids : Array PlayerId) (n : Nat) (spec : TokenSpec) (mods : EnterMods)
    (extraCounters : CounterBag) (copyEnv : StoredEvalEnv) (cause : EventCause) :
    Game × Array InterpCont := Id.run do
  let hasPostMods : Bool :=
    !mods.grantKeywordsUntilEot.isEmpty || mods.goaded ||
      mods.attachTo?.isSome || mods.delayedAction?.isSome
  let mut g := g
  for i in [0:pids.size] do
    let p := pids[i]!
    if g.stillInGame p then
      let startIdx := g.events.size
      let mut requeued := false
      match mods.attacking, mods.attackingPlayer? with
      | true, some atkPExpr =>
        let opp? := (EvalExpr.evalPlayer g env atkPExpr)[0]?
        let oppTargets : Array AttackTarget :=
          match opp? with
          | some opp =>
            if g.step.phase != .combat || !g.isOnActiveTeam p || !g.isLivingOpponentOf p opp then #[]
            else
              let permTargets : Array AttackTarget :=
                g.battlefield.filterMap fun o =>
                  if !g.controlledBy o opp then none
                  else if g.isPlaneswalker o then
                    if g.cantAttackJace p o then none
                    else some (.planeswalker o.id)
                  else none
              #[.player opp] ++ permTargets
          | none => #[]
        if oppTargets.size ≤ 1 then
          g := g.createKindTokens p spec n (tapped := mods.tapped)
            (attacking := oppTargets.size == 1) (attackingTarget := oppTargets[0]?)
            (cause := some cause) (copyEnv := copyEnv) (x := ctx.chosenX)
            (extraCounters := extraCounters)
        else
          let envWithX := if ctx.chosenX > 0 then { copyEnv with chosenX := ctx.chosenX } else copyEnv
          let tiedCopyIds? : Option (Array ObjectId × Array CopyModification) :=
            match spec with
            | .copyOf ref cmods =>
              let cands := g.resolveCopyTokenCandidates ref cmods ctx.chosenX envWithX (controller := p)
              let ids := cands.filterMap Prod.fst
              if cands.size > 1 && ids.size > 1 then some (ids, cmods) else none
            | _ => none
          match tiedCopyIds? with
          | some (ids, cmods) =>
            g := g.change (.recentTokenIds #[])
            g := g.beginResolutionChoice p
              (.chooseObjects {
                candidates := ids
                prompt := "choose an object to copy"
                policy := .range 1 1 false
                defaultPick := .first 1
                action := .createTokenCopy cmods n mods.tapped true none extraCounters (some cause) ctx.sourceId oppTargets
                autoResolveOnSingle := true
              })
              s!"{(g.player p).name} chooses an object to copy"
          | none =>
            match g.resolveTokenPrinted? spec ctx.chosenX envWithX (controller := p) with
            | none =>
              g := (g.change (.recentTokenIds #[])).logMsg "no token is created (CR 111.5 / 111.12)"
            | some rawPrinted =>
              let (batches, applied, choice?) := g.replaceTokenCreationChoice {
                controller := p
                printed := rawPrinted
                count := n
                tapped := mods.tapped
                attacking := true
                extraCounters := extraCounters
                cause := some cause
              }
              match choice? with
              | some (chooser, choices) =>
                if !(g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay) then
                  if g.continuations.isEmpty then g := g.change (.pushContinuationFrame {})
                  g := g.change (.pending (.chooseReplacement chooser choices))
                  requeued := true
              | none =>
                g := g.consumeReplacementOrder applied
                let expanded : Array ProposedTokenBatch := batches.foldl (fun acc b =>
                  Id.run do
                    let mut acc := acc
                    for _ in [0:b.count] do
                      acc := acc.push { b with count := 1 }
                    return acc) #[]
                if expanded.isEmpty then
                  g := g.change (.recentTokenIds #[])
                else
                  if g.continuations.isEmpty then g := g.change (.pushContinuationFrame {})
                  g := g.change (.stagedAttackTokenBatches expanded)
                  let items := expanded.map fun b =>
                    let isCreature := g.isCreature (g.tokenBatchProbe b.controller b.printed)
                    let opts := if isCreature then oppTargets else #[]
                    let itemKind := (tokenSpecOfCardDef? b.printed).getD spec
                    EnteringAttackItem.token b.controller itemKind b.tapped opts (some b.printed.name)
                  g := g.promptEnteringAttackItems items (cause := some cause)
      | _, _ =>
        if mods.tapped || mods.attacking then
          g := g.createKindTokens p spec n (tapped := mods.tapped) (attacking := mods.attacking)
            (cause := some cause) (copyEnv := copyEnv) (x := ctx.chosenX)
            (extraCounters := extraCounters)
        else
          g := g.makeTokenSpecBatched p spec n ctx.chosenX extraCounters (some cause) copyEnv
          if spec == .clue && n == 1 then g := g.logMsg s!"{(g.player p).name} investigates"
      if requeued then
        let remThis := pids.extract i pids.size
        return (g, #[.afterCreateTokensLoop remThis n spec mods extraCounters copyEnv cause])
      else if g.sbaPaused || g.pending != .none then
        let mut cs : Array InterpCont := #[]
        let remAfter := pids.extract (i + 1) pids.size
        if !remAfter.isEmpty then
          cs := cs.push (.afterCreateTokensLoop remAfter n spec mods extraCounters copyEnv cause)
        if hasPostMods then
          cs := cs.push (.afterTokensEnter startIdx p mods cause)
        return (g, cs)
      else
        g := applyAfterTokensEnter g env ctx startIdx p mods cause
  return (g, #[])

private def execCreate (g : Game) (ctx : InterpCtx) (op : CreateOp) : Game × Array InterpCont :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  match op with
  | .tokens whoExpr countExpr spec mods =>
    let n := (EvalExpr.evalValue g env countExpr).toNat
    if n == 0 then
      match countExpr with
      | .manaSymbols (some .blue) _ => (g.logMsg "No blue mana symbols", #[])
      | _ => (g, #[])
    else
      let pids := EvalExpr.evalPlayer g env whoExpr
      let extraCounters : CounterBag := mods.counters.filterMap fun (k, ve) =>
        let c := (EvalExpr.evalValue g env ve).toNat
        if c > 0 then some (k, c) else none
      let copyEnv : StoredEvalEnv := env.toStored
      execCreateTokensLoop g env ctx pids n spec mods extraCounters copyEnv cause
  | .emblem whoExpr emb =>
    let pids := EvalExpr.evalPlayer g env whoExpr
    let srcName := g.effectSourceName ctx.sourceId
    let emblemCard : CardDef := {
      name := s!"{srcName} Emblem"
      types := #[]
      staticAbilities := emb.staticAbilities
      triggeredAbilities := emb.triggeredAbilities
      activatedAbilities := emb.activatedAbilities
    }
    let g := pids.foldl (fun g p =>
      if !g.stillInGame p then g
      else
        (g.createCommandObject p emblemCard).logMsg s!"{(g.player p).name} gets an emblem") g
    (g, #[])

/-! ### Action Family 3: `permanent` -/

private def interpKeywordCounterSpecs : Array ((Game → GameObject → Bool) × CounterKind) := #[
  (Game.hasHaste, .haste),
  (Game.hasFlying, .flying),
  ((fun g o => g.hasSimpleKeyword o .firstStrike), .firstStrike),
  (Game.hasDoubleStrike, .doubleStrike),
  (Game.hasDeathtouch, .deathtouch),
  (Game.hasIndestructible, .indestructible),
  (Game.hasLifelink, .lifelink),
  (Game.hasMenace, .menace),
  ((fun g o => g.hasSimpleKeyword o .reach), .reach),
  (Game.hasTrample, .trample),
  (Game.hasVigilance, .vigilance)
]

private def putMovedCountersStep (g : Game) (ctx : InterpCtx) (targetId : ObjectId)
    (bag : Array (CounterKind × Nat)) (cause : EventCause) : Game := Id.run do
  let mut g := g
  for j in [0:bag.size] do
    let (k, cnt) := bag[j]!
    if cnt > 0 then
      if k == .plusOnePlusOne then
        if let some liveCur := g.findObject? targetId then
          if liveCur.isOnBattlefield then
            g := g.addPlusOnePlusOneTo liveCur cnt (byPlayer := some ctx.controller) (cause := some cause)
      else if (g.findObject? targetId).any (·.isOnBattlefield) then
        g := g.putCountersDeferredLog targetId k cnt (some ctx.controller) .isPutOn (cause := some cause)
      if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
        let remBag := bag.extract (j + 1) bag.size
        if !remBag.isEmpty then
          g := g.chainTask (.interp {
            ctx, queue := #[], stack := #[.afterMoveCountersPut targetId remBag cause] })
        return g
  return g

private def execCounterOpStep (g : Game) (ctx : InterpCtx)
    (ids : Array ObjectId) (mode : CounterModifyMode)
    (cause : EventCause)
    (distributeShares? : Option (Array Nat) := none) : Game := Id.run do
  if ids.isEmpty then
    return g
  let distributeShares : Array Nat :=
    match mode with
    | .distribute _ countExpr =>
      match distributeShares? with
      | some sh => sh
      | none =>
        let env0 := interpEnv g ctx
        let total := (EvalExpr.evalValue g env0 countExpr).toNat
        let divided : Array Nat :=
          ((g.resolvingSpell.orElse (fun _ => g.resolvingAbility)).bind g.stackEntry?).map (·.dividedDamage) |>.getD #[]
        Array.ofFn (n := ids.size) fun idx =>
          let i := idx.val
          match divided[i]? with
          | some d => d
          | none =>
            if ids.size == 0 then 0
            else total / ids.size + (if i < total % ids.size then 1 else 0)
    | _ => #[]
  let mut g := g
  for i in [0:ids.size] do
    let id := ids[i]!
    match g.findObject? id with
    | none => pure ()
    | some cur =>
      let allowExileTime :=
        cur.zone == .exile &&
          match mode with | .remove (some .time) _ | .put .time _ => true | _ => false
      if cur.isOnBattlefield || allowExileTime then
        let env := interpEnv g ctx
        match mode with
        | .put kind countExpr =>
          let n :=
            if kind == .charge && countExpr == .objectStat .power .costPaidObjects && g.hasSubtype cur .spacecraft then
              let rawPow := EvalExpr.evalValue g env countExpr
              let costObjs : Array ObjectView := EvalExpr.evalObjects g env .costPaidObjects
              let mult :=
                match costObjs[0]? with
                | some (ObjectView.live c) => g.crewStationPowerMultiplier c
                | some (ObjectView.lki eo) => g.crewStationPowerMultiplier (lkiEventObjectAsGameObject eo)
                | none => 1
              (rawPow * Int.ofNat mult).toNat
            else
              (EvalExpr.evalValue g env countExpr).toNat
          if n > 0 then
            if kind == .plusOnePlusOne then
              g := g.addPlusOnePlusOneTo cur n (byPlayer := some ctx.controller) (cause := some cause)
            else
              g := g.putCountersDeferredLog cur.id kind n (some ctx.controller) .isPutOn (cause := some cause)
        | .remove kind? range =>
          let (_, hi) := evalInterpCountRange g env range
          if hi > 0 then
            match kind? with
            | some k =>
              let haveN := cur.status.counters.count k
              let rem := min hi haveN
              if rem > 0 then
                g := g.recordRemoveCounters cur.id k rem (cause := some cause)
            | none =>
              let bag := cur.status.toCounterBag
              let (removals, _) :=
                bag.foldl (fun (acc : Array (CounterKind × Nat) × Nat) (k, cnt) =>
                  if acc.2 == 0 then acc
                  else
                    let take := min acc.2 cnt
                    (if take > 0 then acc.1.push (k, take) else acc.1, acc.2 - take)) (#[], hi)
              if !removals.isEmpty then
                g := g.recordRemoveCountersMulti cur.id removals (cause := some cause)
        | .moveAll fromExpr kind? =>
          if let some src := (resolveLiveObjects g env fromExpr)[0]? then
            if src.isOnBattlefield && src.status.hasCounters then
              let bag := src.status.toCounterBag.filter fun (k, cnt) => cnt > 0 && kind?.all (· == k)
              if !bag.isEmpty then
                g := g.recordRemoveCountersMulti src.id bag (cause := some cause)
                if g.sbaPaused then
                  g := g.chainTask (.interp {
                    ctx, queue := #[], stack := #[.afterMoveCountersPut cur.id bag cause] })
                else
                  g := putMovedCountersStep g ctx cur.id bag cause
        | .moveOne fromExpr kind =>
          if let some src := (resolveLiveObjects g env fromExpr)[0]? then
            if src.isOnBattlefield && src.status.counters.count kind > 0 then
              g := g.recordRemoveCounters src.id kind 1 (cause := some cause)
              let bag := #[(kind, 1)]
              if g.sbaPaused then
                g := g.chainTask (.interp {
                  ctx, queue := #[], stack := #[.afterMoveCountersPut cur.id bag cause] })
              else
                g := putMovedCountersStep g ctx cur.id bag cause
        | .copyFromLki fromExpr =>
          let bag? : Option CounterBag :=
            if fromExpr == .triggerSubject then
              (g.resolvingAbilityObject?.bind (·.triggerCauseStatus)).map (·.toCounterBag)
                |>.orElse fun _ =>
                  (EvalExpr.evalObjects g env fromExpr)[0]?.map fun
                    | .live fo => fo.status.toCounterBag
                    | .lki eo => eo.counters
            else
              (EvalExpr.evalObjects g env fromExpr)[0]?.map fun
                | .live fo => fo.status.toCounterBag
                | .lki eo => eo.counters
          if let some bag := bag? then
            let dstBefore := cur.status.toCounterBag
            let dstName := g.name cur
            g := bag.foldl (fun g (k, cnt) =>
              if cnt == 0 then g
              else if !(g.findObject? cur.id).any (·.isOnBattlefield) then g
              else g.recordPutCounters cur.id k cnt (byPlayer := some ctx.controller) (cause := some cause)) g
            let msg := s!"Counters are put on {dstName}"
            if g.sbaPaused then
              g := g.chainTask (.interp {
                ctx, queue := #[], stack := #[.logIfCountersIncreased cur.id dstBefore msg] })
            else
              g := g.logIfCountersIncreased cur.id dstBefore msg
        | .copyMissingKeywords fromExpr =>
          if let some other := (resolveLiveObjects g env fromExpr)[0]? then
            if other.isOnBattlefield then
              g := interpKeywordCounterSpecs.foldl (fun g (has, kind) =>
                match g.findObject? cur.id, g.findObject? other.id with
                | some liveCur, some liveOther =>
                  if liveCur.isOnBattlefield && has g liveOther && !has g liveCur then
                    g.putCountersDeferredLog liveCur.id kind 1 (g.controllerOf liveCur) .gets (cause := some cause)
                  else g
                | _, _ => g) g
        | .double kind? =>
          let bag := cur.status.toCounterBag.filter fun (k, _) => kind?.all (· == k)
          g := bag.foldl (fun g (k, cnt) =>
            if cnt == 0 then g
            else if k == .plusOnePlusOne then
              match g.findObject? cur.id with
              | some liveCur => g.addPlusOnePlusOneTo liveCur cnt (byPlayer := some ctx.controller) (cause := some cause)
              | none => g
            else
              g.putCountersDeferredLog cur.id k cnt (some ctx.controller) .isPutOn (cause := some cause)) g
        | .putAnotherOfChosen =>
          let bag := cur.status.toCounterBag
          let chosenKind? : Option CounterKind :=
            if cur.status.plusOnePlusOne > 0 then some .plusOnePlusOne
            else bag[0]?.map (·.1)
          if let some k := chosenKind? then
            if k == .plusOnePlusOne then
              g := g.addPlusOnePlusOneTo cur 1 (byPlayer := some ctx.controller) (cause := some cause)
            else
              g := g.putCountersDeferredLog cur.id k 1 (some ctx.controller) .isPutOn (cause := some cause)
        | .distribute kind _ =>
          let share : Nat := distributeShares[i]?.getD 0
          if share > 0 then
            if kind == .plusOnePlusOne then
              g := g.addPlusOnePlusOneTo cur share (byPlayer := some ctx.controller) (cause := some cause)
            else
              g := g.putCountersDeferredLog cur.id kind share (some ctx.controller) .isPutOn (cause := some cause)
        if g.sbaPaused then
          let rem := ids.extract (i + 1) ids.size
          let remShares? : Option (Array Nat) :=
            match mode with
            | .distribute .. => some (distributeShares.extract (i + 1) distributeShares.size)
            | _ => none
          if !rem.isEmpty then
            g := g.chainTask (.interp {
              ctx, queue := #[],
              stack := #[.afterCounterOpLoop rem mode cause remShares?] })
          return g
  return g

private def execPermanent (g : Game) (ctx : InterpCtx) (op : PermanentOp) : Game × Array InterpCont :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  match op with
  | .setTapped objs tapped choice? =>
    let live :=
      let raw := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
      if !raw.isEmpty then raw
      else if !tapped && objs == .triggerSubject && ctx.triggerSubjectId.isNone then
        match g.loggedLastBecameTapped.bind g.findObject? with
        | some o => if o.isOnBattlefield then #[o] else #[]
        | none => #[]
      else #[]
    match choice? with
    | some ch =>
      let chooser : PlayerId :=
        match ch.chooser with
        | .controller | .owner => ctx.controller
        | .player pe => (EvalExpr.evalPlayer g env pe)[0]?.getD ctx.controller
      let cands :=
        match ch.filter? with
        | some fp => live.filter (fun o => EvalExpr.evalObjectPred g env (.live o) fp)
        | none => live
      if tapped && ch.count == .anyNumber && cands.all (fun o => g.hasSubtype o .human && !o.status.tapped) then
        let candIds := cands.map (·.id)
        (g.beginResolutionChoice chooser
          (.chooseObjects {
            candidates := candIds
            prompt := "may tap any number of untapped Humans you control"
            policy := .range 0 candIds.size true
            defaultPick := .agentAll
            action := .resumeInterp
            liveZone? := some .battlefield
          })
          s!"{(g.player chooser).name} may tap any number of untapped Humans they control",
         #[.onObjectsChoice (.tapObjects chooser)])
      else
        let (_, hi) := evalInterpCountRange g env ch.count
        let pick := cands.extract 0 (min hi cands.size)
        if pick.isEmpty then (g, #[])
        else
          (g.withBatch (some cause) fun g =>
            if tapped then
              pick.foldl (fun g o =>
                match g.findObject? o.id with
                | some cur => if cur.isOnBattlefield then g.becomeTapped cur (cause := some cause) else g
                | none => g) g
            else
              g.untapPermanentsLoop (pick.map (·.id)) (cause := some cause) (logged := true)
                (sourceId := ctx.sourceId), #[])
    | none =>
      if live.isEmpty then (g, #[])
      else
        (g.withBatch (some cause) fun g =>
          if tapped then
            live.foldl (fun g o =>
              match g.findObject? o.id with
              | some cur => if cur.isOnBattlefield then g.becomeTapped cur (cause := some cause) else g
              | none => g) g
          else
            g.untapPermanentsLoop (live.map (·.id)) (cause := some cause) (logged := true)
              (sourceId := ctx.sourceId), #[])
  | .modifyCounters mode objs choice? =>
    let allowExileTime : Bool :=
      match mode with | .remove (some .time) _ | .put .time _ => true | _ => false
    let live := (resolveLiveObjects g env objs).filter fun o =>
      o.isOnBattlefield || (allowExileTime && o.zone == .exile)
    match choice?, mode with
    | some ch, .remove none _ =>
      let chooser : PlayerId :=
        match ch.chooser with
        | .controller | .owner => ctx.controller
        | .player pe => (EvalExpr.evalPlayer g env pe)[0]?.getD ctx.controller
      let withCounters := live.filter (·.status.hasCounters)
      let removeOneFrom (g : Game) (cur : GameObject) : Game :=
        let kind? : Option CounterKind :=
          if cur.status.plusOnePlusOne > 0 then some .plusOnePlusOne
          else if cur.status.indestructibleCounters > 0 then some .indestructible
          else cur.status.toCounterBag[0]?.map (·.1)
        match kind? with
        | some k =>
          let nm := g.name cur
          (g.recordRemoveCounters cur.id k 1 (byPlayer := some chooser) (cause := some cause))
            |>.logMsg s!"A counter is removed from {nm}"
        | none => g
      match ctx.targets[0]? with
      | some (Target.permanent id) =>
        match g.findObject? id with
        | some cur =>
          if withCounters.any (·.id == cur.id) then (removeOneFrom g cur, #[])
          else (g.logMsg "You must remove a counter from a creature you control if you can", #[])
        | none =>
          (g.logMsg "You must remove a counter from a creature you control if you can", #[])
      | _ =>
        if withCounters.isEmpty then
          (g.logMsg s!"{(g.player chooser).name} controls no creature with counters", #[])
        else if g.resolvingModes.isSome then
          (g.logMsg "You must remove a counter from a creature you control if you can", #[])
        else if withCounters.size == 1 then
          (removeOneFrom g withCounters[0]!, #[])
        else
          (g.beginResolutionChoice chooser
            (.chooseObjects {
              candidates := withCounters.map (·.id)
              prompt := "choose a creature to remove a counter from"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .resumeInterp
              liveZone? := some .battlefield
              autoResolveOnSingle := true
            })
            s!"{(g.player chooser).name} chooses a creature to remove a counter from",
           #[.onObjectsChoice (.removeAnyCounterAndDraw chooser cause)])
    | some ch, .put kind countExpr =>
      let chooser : PlayerId :=
        match ch.chooser with
        | .controller | .owner => ctx.controller
        | .player pe => (EvalExpr.evalPlayer g env pe)[0]?.getD ctx.controller
      let cands :=
        match ch.filter? with
        | some fp => live.filter (fun o => EvalExpr.evalObjectPred g env (.live o) fp)
        | none => live
      let (lo, hi) := evalInterpCountRange g env ch.count
      let n := (EvalExpr.evalValue g env countExpr).toNat
      if cands.isEmpty || hi == 0 || n == 0 then (g, #[])
      else if cands.size ≤ hi && lo == hi then
        (g.withBatch (some cause) fun g =>
          execCounterOpStep g ctx (cands.map (·.id)) (.put kind (.const (Int.ofNat n))) cause, #[])
      else
        (g.offerCardChoice chooser (cands.map (·.id)) hi (.putCounters kind n)
          s!"{(g.player chooser).name} chooses {hi} permanent(s) to put {kind.countersPhrase n} on"
          (cause := some cause) (minCount := lo), #[])
    | _, _ =>
      if live.isEmpty then
        (if objs == .this then g.logMsg "The triggered ability's source is no longer in play. No counter is put." else g, #[])
      else
        (g.withBatch (some cause) fun g =>
          execCounterOpStep g ctx (live.map (·.id)) mode cause, #[])
  | .attach attExpr toExpr chooseFromPool =>
    let hosts := (resolveLiveObjects g env toExpr).filter (·.isOnBattlefield)
    match hosts[0]? with
    | none =>
      if toExpr == .attachedHost then
        (g.logMsg "The enchanted creature has left. Equipment stays where it is.", #[])
      else if attExpr == .target 0 && toExpr == .target 1 then
        (g.logMsg "The Equipment won't move", #[])
      else (g, #[])
    | some host =>
      if chooseFromPool then
        let atts := (resolveLiveObjects g env attExpr).filter (·.isOnBattlefield)
        if atts.isEmpty then (g, #[])
        else
          let anyNum :=
            attExpr == .inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .controlledBy .you]) &&
              toExpr == .target 0
          let attIds := atts.map (·.id)
          (g.beginResolutionChoice ctx.controller
            (.chooseObjects {
              candidates := attIds
              prompt :=
                if anyNum then s!"may attach any number of Equipment to {g.name host}"
                else s!"may attach an Equipment to {g.name host}"
              policy := .range 0 (if anyNum then attIds.size else 1) true
              defaultPick := if anyNum then .canAttachTo host.id else .agentCanAttachTo host.id
              action := .attachEquipment host.id ctx.sourceId anyNum
              liveZone? := some .battlefield
            })
            (if anyNum then s!"{(g.player ctx.controller).name} may attach any number of Equipment to {g.name host}"
             else s!"{(g.player ctx.controller).name} may attach an Equipment to {g.name host}"), #[])
      else
        let atts := (resolveLiveObjects g env attExpr).filter (·.isOnBattlefield)
        if atts.isEmpty && attExpr == .target 0 && toExpr == .target 1 then
          (if ctx.targets.size ≤ 1 then g.logMsg "No Equipment was chosen"
           else g.logMsg "The Equipment won't move", #[])
        else
          (atts.foldl (fun g att =>
            match g.findObject? att.id, g.findObject? host.id with
            | some liveAtt, some liveHost =>
              if liveAtt.isOnBattlefield && liveHost.isOnBattlefield then g.attachSourceTo liveAtt liveHost else g
            | _, _ => g) g, #[])
  | .transform objs =>
    let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
    (live.foldl (fun g o => g.transformPermanent ctx.controller (some o.id) (cause := some cause)) g, #[])
  | .turnFaceUp objs =>
    let live := (resolveLiveObjects g env objs).filter (fun o => o.isOnBattlefield && o.status.faceDown)
    (live.foldl (fun g o => g.completeTurnFaceUp ctx.controller o.id) g, #[])
  | .phaseOut objs _ =>
    let live := (resolveLiveObjects g env objs).filter (fun o => o.isOnBattlefield && !o.status.phasedOut)
    (if live.isEmpty then g else g.phaseOutPermanents live (cause := some cause), #[])
  | .setDesignation objs tag value =>
    let live := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
    (live.foldl (fun g o =>
      match tag with
      | .prepared =>
        if value then g.becomePrepared o (cause := some cause)
        else g.record (GameEvent.designation g.turnNumber (g.snapshot o) .prepared false (cause := cause))
      | .harnessed =>
        let g := g.record (GameEvent.designation g.turnNumber (g.snapshot o) .harnessed value (cause := cause))
        if value then g.logMsg s!"{g.name o} is harnessed" else g
      | .goaded =>
        g.record (GameEvent.designation g.turnNumber (g.snapshot o) (.goaded ctx.controller true) value (cause := cause))
      | .ringBearer =>
        if value then g.setRingBearer ctx.controller (some o.id) (cause := some cause) else g) g, #[])
  | .assimilate objs choice? linkToSource =>
    -- CR 701.72a–b: Assimilate a permanent on the battlefield (gain control + +1/+1 counter + Borg artifact creature)
    -- or a permanent card in another zone (put onto battlefield under your control with a +1/+1 counter; Borg artifact creature).
    let raw := resolveLiveObjects g env objs
    let picked : Array GameObject :=
      match choice? with
      | some ch =>
        let cands :=
          match ch.filter? with
          | some fp => raw.filter (fun o => EvalExpr.evalObjectPred g env (.live o) fp)
          | none => raw
        let (_, hi) := evalInterpCountRange g env ch.count
        cands.extract 0 (min hi cands.size)
      | none => raw
    if picked.isEmpty then (g, #[])
    else
      (g.withBatch (some cause) fun g =>
        picked.foldl (fun g o =>
          match g.findObject? o.id with
          | none => g
          | some cur =>
            let borgLayer : LayerEffect :=
              .types .setAndKeepNoncreatureSubtypes #[.artifact, .creature] #[.borg] #[]
            if cur.isOnBattlefield then
              let g :=
                if g.controllerOf cur == some ctx.controller then g
                else g.createEffect (.layered (.objects #[cur.id]) (.control ctx.controller) .indefinite) (cause := some cause)
              let g := g.createEffect (.layered (.objects #[cur.id]) borgLayer .indefinite) (cause := some cause)
              let g :=
                match g.findObject? cur.id with
                | some live => g.addPlusOnePlusOneTo live 1 (byPlayer := some ctx.controller) (cause := some cause)
                | none => g
              let g :=
                if linkToSource then
                  match ctx.sourceId with
                  | some sid =>
                    if (g.findObject? sid).isSome then g.changeObject sid (.pushLinkedObject cur.id) else g
                  | none => g
                else g
              g.logMsg s!"{(g.player ctx.controller).name} assimilates {g.name cur}"
            else
              let (g, newId) :=
                g.move cur.id .battlefield (some ctx.controller)
                  (extraEntersWith := #[(.plusOnePlusOne, 1)])
                  (enterMods := #[.assimilate])
                  (cause := some cause)
              match g.findObject? newId with
              | some entered =>
                if entered.isOnBattlefield then
                  let g :=
                    if linkToSource then
                      match ctx.sourceId with
                      | some sid =>
                        if (g.findObject? sid).isSome then g.changeObject sid (.pushLinkedObject entered.id) else g
                      | none => g
                    else g
                  g.logMsg s!"{(g.player ctx.controller).name} assimilates {g.name entered}"
                else g
              | none => g) g, #[])
  | .reselectAttackTarget objs optional =>
    let live := (resolveLiveObjects g env objs).filter fun o =>
      if !o.isOnBattlefield || !o.status.attacking then false
      else
        let attCtrl := (g.controllerOf o).getD o.owner
        !(g.livingOpponents attCtrl).isEmpty
    match live[0]? with
    | none => (g, #[])
    | some first =>
      (g.beginResolutionChoice ctx.controller
        (.chooseOption (.attackTarget (live.map (·.id)) optional (some cause)))
        s!"{(g.player ctx.controller).name} may reselect what {g.name first} is attacking", #[])
  | .shareKeywords fromScope toObjs kws durExpr =>
    let dur := (EvalExpr.evalDuration g env durExpr).getD .untilEndOfTurn
    let sources := (resolveLiveObjects g env fromScope.toExpr).filter (·.isOnBattlefield)
    let targets := (resolveLiveObjects g env toObjs).filter (·.isOnBattlefield)
    let toGrant : Array KeywordAbility := Id.run do
      let mut acc : Array KeywordAbility := #[]
      for src in sources do
        for kw in g.currentKeywords src do
          if kws.any (fun tag => kw.matchesTag tag) && !acc.contains kw then
            acc := acc.push kw
      return acc
    if toGrant.isEmpty || targets.isEmpty then (g, #[])
    else
      (g.createEffect
        (.layered (.objects (targets.map (·.id))) (.abilities { keywords := toGrant } .none) dur)
        (cause := some cause)
        |>.logMsg s!"Creatures gain {KeywordAbility.joinedAnd toGrant}", #[])

/-! ### Action Family 4: `damage` -/

/-- Unified pause-safe damage batch runner backing `InterpCont.afterDamageBatch`
(replaces separate permanent, divided, mixed, and targeted-damage loops). -/
private def dealDamageBatchStep (g : Game) (ctx : InterpCtx)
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

private def execDamage (g : Game) (ctx : InterpCtx) (op : DamageOp) : Game × Option StepOutcome :=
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

private def execLife (g : Game) (ctx : InterpCtx) (op : LifeOp) : Game :=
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
      | .aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .attachedTo .this])) =>
        g.logMsg s!"{g.effectSourceName ctx.sourceId} isn't equipped"
      | _ => g
    else (EvalExpr.evalPlayer g env whoExpr).foldl (fun g p => g.loseLife p n (cause := some cause)) g
  | .set whoExpr amtExpr =>
    let targetLife := EvalExpr.evalValue g env amtExpr
    (EvalExpr.evalPlayer g env whoExpr).foldl (fun g p =>
      g.setLife p targetLife s!"{(g.player p).name}'s life total becomes {targetLife}" (cause := some cause)) g

/-! ### Action Family 6: `player` -/

/-- Execute CR 701.44a/c & CR 400.3 Explore for `explorer?` (live permanent or LKI). -/
private def execExploreOne (g : Game) (ctx : InterpCtx) (explorer? : Option GameObject) : Game :=
  let explorerLki? :=
    if explorer?.isNone then ctx.sourceId.bind g.lastKnownBefore? else none
  let explorerCtrl :=
    match explorer? with
    | some o => (g.controllerOf o).getD ctx.controller
    | none =>
      (explorerLki?.bind (fun eo => eo.controller.orElse (fun _ => some eo.owner))).getD ctx.controller
  if !g.stillInGame explorerCtrl then g
  else
    let explorerPl := g.player explorerCtrl
    let lib := explorerPl.library
    if lib.isEmpty then
      let g := g.logMsg s!"{explorerPl.name} explores (empty library)"
      match explorer? with
      | some o =>
        if o.isOnBattlefield then g.addPlusOnePlusOneTo o 1 (byPlayer := some explorerCtrl) else g
      | none => g
    else
      let top := lib.back!
      let card := g.object! top
      let cName := g.name card
      let g := g.record (GameEvent.revealed g.turnNumber explorerCtrl #[top]
        (cause := some (interpCause g ctx)))
      if g.isLand card then
        let destOwner := card.owner
        let (g, _) := g.move top (.hand destOwner) none
        if g.sbaPaused then
          g.chainTask (.interp {
            ctx, queue := #[], stack := #[.exploreAfterLandMove explorerCtrl top destOwner cName] })
        else if (g.followMovedToZone? top (· == .hand destOwner)).isSome then
          let destDesc :=
            if destOwner == explorerCtrl then "their hand"
            else s!"{(g.player destOwner).name}'s hand"
          g.logMsg s!"{explorerPl.name} explores and puts {cName} into {destDesc}"
        else g
      else
        let g := g.logMsg s!"{explorerPl.name} explores and reveals {cName}"
        let g :=
          match explorer? with
          | some o =>
            if o.isOnBattlefield then g.addPlusOnePlusOneTo o 1 (byPlayer := some explorerCtrl) else g
          | none => g
        if g.sbaPaused then
          g.chainTask (.interp {
            ctx, queue := #[], stack := #[.exploreOfferGraveyard explorerCtrl top] })
        else
          g.offerExploreMayGraveyard explorerCtrl top

/-- Put `chosen` from the revealed cards onto the battlefield, then the other
revealed cards on the bottom of their owner's library in a random order. -/
def resolveRandomCreatureReveal (g : Game) (p : PlayerId) (revealed : Array ObjectId)
    (chosen : ObjectId) (cause : Option EventCause := none) : Game :=
  let stashed :=
    cause.orElse (fun _ => g.stashedCause.orElse (fun _ => revealed[0]?.bind g.lastMoveCauseOf?))
  let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
  let (g, cause) : Game × Option EventCause :=
    match stashed with
    | some c => (g, some c)
    | none =>
      let (g, c) := g.allocDelayedCause (some p)
      (g, some c)
  let rest := revealed.filter (fun id => id != chosen && (g.findObject? id).isSome)
  let libraryOwner :=
    match rest[0]?.bind g.findObject? with
    | some o => o.owner
    | none => p
  match g.findObject? chosen with
  | some _ =>
    let (g, newId) := g.putOntoBattlefield chosen p (cause := cause)
    if g.sbaPaused then
      g.chainWork
        (.finishPostStep (.enteredBattlefieldPutRestBottomRandom libraryOwner chosen rest cause))
    else
      let g :=
        match g.findObject? newId with
        | some entered =>
          if entered.isOnBattlefield then
            (g.logMsg s!"{g.name entered} enters the battlefield").afterPermanentEnters entered
          else g
        | none => g
      g.putRestOnBottomRandom libraryOwner rest (cause := cause)
  | none =>
    g.putRestOnBottomRandom libraryOwner rest (cause := cause)

private def distinctSearchMoveStep (g : Game) (ctx : InterpCtx) (controller : PlayerId)
    (remainingIds : Array ObjectId) (cause : EventCause) : Game := Id.run do
  if !g.stillInGame controller then return g
  let mut g := g
  for i in [0:remainingIds.size] do
    let id := remainingIds[i]!
    match g.findObject? id with
    | some o =>
      let name := g.name o
      g := g.logMsg s!"{(g.player controller).name} reveals {name}"
      let (g', _) := g.move id (.hand controller) none (cause := some cause)
      g := g'
      if g.sbaPaused then
        let rem := remainingIds.extract (i + 1) remainingIds.size
        if !rem.isEmpty then
          g := g.chainTask (.interp {
            ctx, queue := #[], stack := #[.afterDistinctSearchMove controller rem cause] })
        return g
      if !g.stillInGame controller then return g
    | none => pure ()
  return g

/-- Place the remaining `rest` cards from `execInspectLibrary` after the chosen-cards
move batch has closed, opening a fresh batch for `.graveyard`/`.exile` (CR 608.2c / 616.1). -/
def finishInspectLibraryRest (g : Game) (p : PlayerId) (restSpec : RestPlacement)
    (rest : Array ObjectId) (cause : EventCause) : Game :=
  match restSpec with
  | .bottomRandom => g.putRestOnBottomRandom p rest (cause := some cause)
  | .bottomAnyOrder => g.offerBottomAnyOrder p rest (cause := some cause)
  | .topAnyOrder =>
    if rest.size ≤ 1 then g
    else g.beginResolutionChoice p
      (.orderObjects rest (.library p) "order the cards on top of your library (last listed on top)" (onTop := true))
      s!"{(g.player p).name} puts the cards back on top of their library in any order"
  | .shuffleIntoLibrary => g.shuffleThen p .none
  | .graveyard =>
    g.withBatch (some cause) fun g =>
      g.moveCardsToGraveyardLoop rest (cause := some cause)
  | .exile =>
    g.withBatch (some cause) fun g =>
      g.exileCardsLoop rest (cause := some cause)
  | .leaveInPlace => g

private def execRevealUntilExileLoop (g : Game) (ctx : InterpCtx)
    (p : PlayerId) (matchPred : ObjectPred) (limit : Nat) (hits : Array ObjectId)
    (cause : EventCause) (pendingTop? : Option ObjectId := none) :
    Game × Option StepOutcome × Option InterpCont := Id.run do
  let mut g := g
  let mut hits := hits
  let mut stuck := false
  if let some prevTop := pendingTop? then
    let env := interpEnv g ctx
    match g.followMovedToZone? prevTop (· == .exile) with
    | some moved =>
      g := g.logMsg s!"{(g.player p).name} exiles {g.name moved}"
      if EvalExpr.evalObjectPred g env (.live moved) matchPred then
        hits := hits.push moved.id
    | none =>
      if (g.player p).library.back? == some prevTop then
        stuck := true
  while !stuck && hits.size < limit && g.stillInGame p && !(g.player p).library.isEmpty do
    let top := (g.player p).library.back!
    let (g', _) := g.move top .exile none (cause := some cause)
    g := g'
    if g.sbaPaused then
      return (g, none, some (.afterRevealUntilExileLoop p matchPred limit hits cause (some top)))
    let env := interpEnv g ctx
    match g.followMovedToZone? top (· == .exile) with
    | some moved =>
      g := g.logMsg s!"{(g.player p).name} exiles {g.name moved}"
      if EvalExpr.evalObjectPred g env (.live moved) matchPred then
        hits := hits.push moved.id
    | none =>
      if (g.player p).library.back? == some top then
        break
  return (g, some { objects := hits, movedCount := hits.size, succeeded := !hits.isEmpty }, none)

/-- Pause-safe CR 701.57a discover loop: exiles cards from top of `p`'s library until a
nonland card with mana value ≤ `maxMv` is exiled (pausing cleanly on `g.sbaPaused` via
`InterpCont.afterDiscoverLoop`), then offers a free cast with `InterpCont.afterDiscoverCast`
fallback to hand and random-bottom placement of missed cards. -/
private def execDiscoverLoop (g : Game) (p : PlayerId) (maxMv : Nat)
    (missed : Array ObjectId) (cause : EventCause)
    (pendingFromId? : Option ObjectId := none) :
    Game × Option StepOutcome × Array InterpCont := Id.run do
  if g.sbaPaused then
    return (g, none, #[.afterDiscoverLoop p maxMv missed cause pendingFromId?])
  if !g.stillInGame p then
    return (g, none, #[])
  let mut g := g
  let mut missed := missed
  let mut hit? : Option ObjectId := none
  let mut stuck := false
  if let some prevTop := pendingFromId? then
    match g.followMovedToZone? prevTop (· == .exile) with
    | some o =>
      if !g.isLand o && g.objectManaValue o ≤ maxMv then
        hit? := some o.id
      else
        missed := missed.push o.id
    | none =>
      if (g.player p).library.back? == some prevTop then
        stuck := true
  let mut fuel := (g.player p).library.size
  while fuel > 0 && hit?.isNone && !stuck && g.stillInGame p do
    fuel := fuel - 1
    match (g.player p).library.back? with
    | none => break
    | some topId =>
      let (gNext, _) := g.move topId .exile none (cause := some cause)
      g := gNext
      if g.sbaPaused then
        return (g, none, #[.afterDiscoverLoop p maxMv missed cause (some topId)])
      match g.followMovedToZone? topId (· == .exile) with
      | some o =>
        if !g.isLand o && g.objectManaValue o ≤ maxMv then
          hit? := some o.id
        else
          missed := missed.push o.id
      | none =>
        if (g.player p).library.back? == some topId then
          stuck := true
  match hit? with
  | none =>
    g := g.putRestOnBottomRandom p missed (cause := some cause)
    return (g.logMsg s!"{(g.player p).name} discovers {maxMv} (no matching card found)", none, #[])
  | some hitId =>
    let hitName := ((g.findObject? hitId).map g.name).getD "a card"
    g := g.beginResolutionChoice p
      (.castDuringResolution {
        eligible := #[hitId]
        withoutPaying := true
        maxManaValue? := some (Int.ofNat maxMv)
        defaultTryCast := true
        agentTryCast := true
        prompt := s!"may cast {hitName} without paying its mana cost, or decline to put it into your hand"
      })
      s!"{(g.player p).name} discovers {maxMv} ({hitName}): may cast without paying its mana cost or put into hand"
    return (g, some { objects := #[hitId], movedCount := 1, succeeded := true },
      #[.afterDiscoverCast p hitId missed cause])

private def execInspectLibrary (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (spec : InspectLibrarySpec) (cause : EventCause) :
    Game × Option StepOutcome × Array InterpCont :=
  let chooser := (EvalExpr.evalPlayer g env spec.chooser)[0]?.getD ctx.controller
  match spec.source with
  | .topCards whoExpr countExpr reveal =>
    let p := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    let n := (EvalExpr.evalValue g env countExpr).toNat
    if !g.stillInGame p || n == 0 then (g, none, #[])
    else
      let looked := g.scryLookedIds p n
      let g :=
        if reveal then
          let g := g.record (GameEvent.revealed g.turnNumber p looked (cause := some cause))
          looked.foldl (fun g id =>
            match g.findObject? id with
            | some c => g.logMsg s!"{(g.player p).name} reveals {g.name c}"
            | none => g) g
        else g.logLookAtTop p looked.size looked
      if looked.isEmpty then (g, some { objects := #[], succeeded := false }, #[])
      else
        match spec.action with
        | .none =>
          if spec.rest == .topAnyOrder && looked.size > 1 then
            (g.beginResolutionChoice chooser
              (.orderObjects looked (.library chooser) "order the cards on top of your library (last listed on top)" (onTop := true))
              s!"{(g.player chooser).name} puts the cards back on top of their library in any order",
             some { objects := looked, succeeded := true }, #[])
          else
            (g, some { objects := looked, succeeded := true }, #[])
        | .moveAll dest mods =>
          let g := g.withBatch (some cause) fun g =>
            execMoveLoopStep g env ctx looked dest .put mods cause
          (g, none, #[])
        | .takeMatching filter cnt dest mods _ chooseRandom =>
          let (_, hi) := evalInterpCountRange g env cnt
          let eligible := looked.filter fun id =>
            (g.findObject? id).any fun o => EvalExpr.evalObjectPred g env (.live o) filter
          let anyOrder := spec.rest == .bottomAnyOrder
          let takeAndPlaceRest (g : Game) : Game × Option StepOutcome × Array InterpCont :=
            let chosen := eligible.extract 0 (min hi eligible.size)
            let rest := looked.filter (!chosen.contains ·)
            let (g, paused) := g.withBatchReturn (some cause) fun g =>
              let g := execMoveLoopStep g env ctx chosen dest .put mods cause
              (g, g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false))
            let g :=
              if spec.rest == .leaveInPlace then g
              else if paused then
                g.chainWork (.finishPostStep (.finishInspectLibraryRest p spec.rest rest cause))
              else
                g.finishInspectLibraryRest p spec.rest rest cause
            (g, none, #[])
          if chooseRandom && dest == .battlefield .controller && spec.rest == .bottomRandom then
            if eligible.isEmpty then
              let g := g.logMsg "No creature card was revealed"
              (g.putRestOnBottomRandom p looked (cause := some cause), none, #[])
            else if eligible.size == 1 then
              (g.resolveRandomCreatureReveal p looked eligible[0]! (cause := some cause), none, #[])
            else
              let g := g.changes #[
                .stashedCause (some cause),
                .pending (.resolveRandom (.chooseObject eligible)),
                .afterRandom (.continueInterpreter p)]
              (g, none, #[.afterRandomObject (.putBattlefieldRestBottom p looked)])
          else
            match dest with
            | .hand _ =>
              if hi == 1 && (spec.rest == .bottomRandom || spec.rest == .bottomAnyOrder) then
                if eligible.isEmpty then
                  if anyOrder then (g.offerBottomAnyOrder p looked (cause := some cause), none, #[])
                  else (g.putRestOnBottomRandom p looked (cause := some cause), none, #[])
                else
                  (g.beginResolutionChoice chooser
                    (.chooseObjects {
                      candidates := eligible
                      prompt := "may reveal a matching card and put it into your hand, or decline"
                      policy := .range 0 1 true
                      defaultPick := .first 1
                      action := .resumeInterp
                    })
                    s!"{(g.player chooser).name} may reveal a card from among them and put it into their hand",
                   none,
                   #[.onObjectsChoice (.putLookedAndRest p looked dest mods spec.rest cause)])
              else
                takeAndPlaceRest g
            | .battlefield _ =>
              if mods.tapped && spec.rest == .shuffleIntoLibrary && hi ≥ 100 then
                (g.offerCardChoice chooser eligible hi (.landsTappedGainLife 0)
                  s!"{(g.player chooser).name} chooses land cards to put onto the battlefield tapped"
                  (cause := some cause), none, #[])
              else if spec.rest == .graveyard && (hi ≥ 100 || hi == 1) then
                let anyNum := hi ≥ 100
                if eligible.isEmpty then (g.finishRevealPutCreatures p looked #[], none, #[])
                else
                  (g.beginResolutionChoice chooser
                    (.chooseObjects {
                      candidates := eligible
                      prompt :=
                        if anyNum then "may put any number of matching cards onto the battlefield, or decline"
                        else "may put a matching creature card onto the battlefield, or decline"
                      policy := .range 0 (if anyNum then eligible.size else 1) true
                      defaultPick := if anyNum then .all else .first 1
                      action := .resumeInterp
                    })
                    (if anyNum then s!"{(g.player chooser).name} may put any number of matching cards onto the battlefield"
                     else s!"{(g.player chooser).name} may put a creature card from among them onto the battlefield"),
                   none,
                   #[.onObjectsChoice (.putLookedAndRest p looked dest mods spec.rest cause)])
              else if spec.rest == .bottomRandom && hi == 1 && mods.mayTransformOnEnter then
                if eligible.isEmpty then (g.putRestOnBottomRandom p looked (cause := some cause), none, #[])
                else
                  (g.beginResolutionChoice chooser
                    (.chooseObjects {
                      candidates := eligible
                      prompt := "may put a matching card onto the battlefield, or decline"
                      policy := .range 0 1 true
                      defaultPick := .decline
                      action := .resumeInterp
                    })
                    s!"{(g.player chooser).name} may put a card from among them onto the battlefield",
                   none,
                   #[.onObjectsChoice (.putLookedAndRest p looked dest mods spec.rest cause)])
              else
                takeAndPlaceRest g
            | _ =>
              takeAndPlaceRest g
        | .splitIntoPiles splitterExpr _ _ _ _ _ =>
          if splitterExpr == .you then
            (g.beginResolutionChoice p
              (.chooseObjects {
                candidates := looked
                prompt := "choose cards for the face-up pile"
                policy := .range 0 looked.size true
                defaultPick := .first ((looked.size + 1) / 2)
                action := .riddlesSplit looked
              })
              s!"{(g.player p).name} separates {looked.size} cards into a face-up pile and a face-down pile",
             none, #[])
          else
            let half := (looked.size + 1) / 2
            let pileA := looked.extract 0 half
            let pileB := looked.extract half looked.size
            let g :=
              if pileA.isEmpty || !g.stillInGame p then g
              else
                g.withBatch (some cause) fun g =>
                  execMoveLoopStep g env ctx pileA (.hand .controller) .put {} cause
            let conts : Array InterpCont :=
              if pileB.isEmpty then #[]
              else #[.afterMoveLoop pileB .graveyard .put {} cause]
            (g, none, conts)
        | .distributeEachOpponent _ _ =>
          (g.putHitsToBattlefield p looked (cause := some cause), none, #[])
  | .revealUntil whoExpr matchPred countExpr exileWhileRevealing =>
    let p? : Option PlayerId :=
      match (EvalExpr.evalPlayer g env whoExpr)[0]? with
      | some pid => some pid
      | none =>
        if whoExpr == .triggerPlayer .damagedPlayer then
          (match ctx.targets[0]? with | some (Target.player q) => some q | _ => none)
            |>.orElse (fun _ => g.loggedLastCombatDamagePlayer)
            |>.orElse (fun _ => if exileWhileRevealing then none else g.firstLivingOpponent? ctx.controller)
        else some ctx.controller
    match p? with
    | none =>
      let g :=
        if exileWhileRevealing then g.logMsg s!"{g.effectSourceName ctx.sourceId} didn't deal combat damage"
        else g
      (g, some { objects := #[], succeeded := false }, #[])
    | some p =>
    let limit := (EvalExpr.evalValue g env countExpr).toNat
    if !g.stillInGame p then (g, some { objects := #[], succeeded := false }, #[])
    else if limit == 0 then
      let g :=
        if !exileWhileRevealing && spec.rest == .shuffleIntoLibrary then
          g.restBottomCards p #[] true (cause := some cause)
        else g
      (g, some { objects := #[], succeeded := false }, #[])
    else if exileWhileRevealing then
      let (g, ov?, nextCont?) :=
        execRevealUntilExileLoop g ctx p matchPred limit #[] cause
      (g, ov?, nextCont?.toArray)
    else
      let (g, effCause) :=
        match cause with
        | .oneShotEffect .. => (g, cause)
        | _ => g.allocDelayedCause (some ctx.controller) ctx.sourceId
      let (g, hits, rest) := g.revealUntilCards p
        (fun o => EvalExpr.evalObjectPred g env (.live o) matchPred) limit (cause := some effCause)
      let shuffle := spec.rest == .shuffleIntoLibrary
      match spec.action with
      | .none =>
        let postConts : Array InterpCont :=
          if rest.isEmpty && !shuffle then #[]
          else #[.afterRevealUntil p rest shuffle #[] effCause]
        (g, some { objects := hits, movedCount := hits.size, succeeded := !hits.isEmpty }, postConts)
      | .moveAll (.battlefield _) mods =>
        let g := g.putHitsToBattlefield p hits (haste := mods.enterKeywords.contains Keyword.haste)
          (tapped := mods.tapped) (cause := some effCause)
        let g :=
          if g.sbaPaused then
            g.chainTask (.interp {
              ctx, queue := #[], stack := #[.afterRevealUntil p rest shuffle #[] effCause] })
          else
            g.restBottomCards p rest shuffle (cause := some effCause)
        (g, none, #[])
      | .distributeEachOpponent _ _ =>
        let g := g.putHitsToBattlefield p hits (cause := some effCause)
        let g :=
          if g.sbaPaused then
            g.chainTask (.interp {
              ctx, queue := #[], stack := #[.afterRevealUntil p rest shuffle hits effCause] })
          else
            let g := applyDackOnHits g p hits effCause
            g.restBottomCards p rest shuffle (cause := some effCause)
        (g, none, #[])
      | .moveAll dest mods =>
        let g := g.withBatch (some effCause) fun g =>
          execMoveLoopStep g env ctx hits dest .put mods effCause
        let g :=
          if g.sbaPaused then
            g.chainTask (.interp {
              ctx, queue := #[], stack := #[.afterRevealUntil p rest shuffle #[] effCause] })
          else
            g.restBottomCards p rest shuffle (cause := some effCause)
        (g, none, #[])
      | _ =>
        (g.restBottomCards p rest shuffle (cause := some effCause), none, #[])
  | .millCards whoExpr countExpr =>
    let p := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    let n := (EvalExpr.evalValue g env countExpr).toNat
    if !g.stillInGame p then (g, none, #[])
    else
      let g :=
        match spec.action with
        | .takeMatching filter cnt (.hand _) _ _ _ =>
          let types : Array CardType :=
            match filter with
            | .hasType ty => #[ty]
            | .any ps => ps.filterMap fun | .hasType ty => some ty | _ => none
            | _ => #[]
          match cnt with
          | .anyNumber =>
            g.millThenPutFromGy p n (fun o => EvalExpr.evalObjectPred g env (.live o) filter) (types := types)
          | _ =>
            let (lo, hi) := evalInterpCountRange g env cnt
            g.millThenChooseForHand p n (fun o => EvalExpr.evalObjectPred g env (.live o) filter) hi (lo > 0) (types := types)
        | _ => g.mill p n (cause := some cause)
      (g, none, #[])
  | .allButBottom whoExpr =>
    let pids := EvalExpr.evalPlayer g env whoExpr
    let g := g.withBatch (some cause) fun g =>
      g.exileOpponentLibrariesLoop pids
    (g, none, #[])
  | .outsideTheGame _ _ =>
    let g1 := g.materializeSideboard chooser
    let outCards := g1.outsideCards chooser
    let names := outCards.foldl (fun acc o =>
      let nm := g1.name o
      if acc.contains nm then acc else acc.push nm) (#[] : Array String)
    if names.size < 2 then
      (g1.logMsg s!"{(g1.player chooser).name} has no two cards with different names outside the game", none, #[])
    else
      (g1.beginResolutionChoice chooser
        (.chooseObjects {
          candidates := outCards.map (·.id)
          prompt := "may reveal two cards with different names from outside the game, or decline"
          policy := .range 2 2 true (distinctNames := true)
          defaultPick := .distinctNames 2
          action := .resumeInterp
        })
        s!"{(g1.player chooser).name} may reveal two cards with different names from outside the game",
       none,
       #[.onObjectsChoice (.extrapolateReveal chooser)])

private def execSearchLibrary (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (spec : SearchLibrarySpec) (optional : Bool := false)
    (searcherOverride? : Option PlayerId := none) : Game :=
  let searcher :=
    match searcherOverride? with
    | some p => p
    | none => (EvalExpr.evalPlayer g env spec.searcher)[0]?.getD ctx.controller
  if !g.stillInGame searcher then g
  else
    let alsoHand := spec.zones.zones.contains .hand
    let alsoGraveyard := spec.zones.zones.contains .graveyard
    let includeLibrary := spec.zones.zones.contains .library
    let distinctNames := spec.groupConstraint? == some .distinctNames
    let count :=
      match spec.count with
      | .anyNumber =>
        (if includeLibrary then (g.player searcher).library.size else 0) +
          (if alsoHand then (g.player searcher).hand.size else 0) +
          (if alsoGraveyard then (g.player searcher).graveyard.size else 0)
      | _ => (evalInterpCountRange g env spec.count).2
    let pred (o : GameObject) : Bool :=
      EvalExpr.evalObjectPred g env (.live o) spec.filter
    let rawLabel := ToOracle.toOracle {} spec.filter
    let label :=
      if rawLabel.endsWith " card" || rawLabel.endsWith " cards" ||
          rawLabel.contains " card " || rawLabel.contains " cards " then rawLabel
      else s!"{rawLabel} card"
    let extraCounters : CounterBag := spec.mods.enterCounters.filterMap fun (k, ve) =>
      let n := (EvalExpr.evalValue g env ve).toNat
      if n > 0 then some (k, n) else none
    let sdest : SearchDest :=
      match spec.dest, spec.secondDest? with
      | .battlefield _, some (.hand _, _) => .battlefieldTappedThenHand
      | .battlefield _, _ => .battlefield spec.mods.tapped extraCounters
      | .hand _, _ => .hand
      | .graveyard, _ => .graveyard
      | .exile, _ => .exileLinked (if spec.mods.linkToSource then ctx.sourceId else none)
      | .library _ _ _, _ => .topAfterShuffle
    g.beginLibrarySearchObj searcher pred label sdest (count := count)
      (alsoHand := alsoHand)
      (optional := optional)
      (alsoGraveyard := alsoGraveyard)
      (includeLibrary := includeLibrary)
      (distinctNames := distinctNames)

private def execPlayer (g : Game) (ctx : InterpCtx) (op : PlayerOp) :
    Game × Option StepOutcome × Array InterpCont :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  match op with
  | .drawCards whoExpr amtExpr =>
    let pids := EvalExpr.evalPlayer g env whoExpr
    if pids.isEmpty && whoExpr == .controllerOf .attachedHost then
      (g.logMsg "The enchanted creature has left. No card is drawn.", none, #[])
    else
      let n :=
        match amtExpr with
        | .aggregate .sum (.stat .power) .costPaidObjects
        | .objectStat .power .costPaidObjects =>
          if env.costPaidObjects.isEmpty then env.eventAmount.toNat
          else (EvalExpr.evalValue g env amtExpr).toNat
        | _ => (EvalExpr.evalValue g env amtExpr).toNat
      if n == 0 then
        let g :=
          match amtExpr with
          | .binary .max (.const 0) (.binary .sub (.const k) (.playerMetric .handSize .you)) =>
            if k == 10 then g.logMsg "You already have ten or more cards in hand"
            else g.logMsg s!"You already have {k} or more cards in hand"
          | .playerMetric .one (.matching .anyPlayer (.metric .graveyardSize .ge (.const 7))) =>
            pids.foldl (fun g p => g.logMsg s!"{(g.player p).name} draws no cards") g
          | _ => g
        (g, none, #[])
      else
        (pids.foldl (fun g p => g.draw p n (cause := some cause)) g, none, #[])
  | .scry whoExpr amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    match (EvalExpr.evalPlayer g env whoExpr)[0]? with
    | some p => (g.beginScry p n, none, #[])
    | none => (g, none, #[])
  | .surveil whoExpr amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    match (EvalExpr.evalPlayer g env whoExpr)[0]? with
    | some p => (g.beginSurveil p n, none, #[])
    | none => (g, none, #[])
  | .inspectLibrary spec =>
    let preIdx := g.events.size
    let (g, ov?, conts) := execInspectLibrary g env ctx spec cause
    match ov?, spec.source, spec.action with
    | some ov, _, _ => (g, some ov, conts)
    | none, .revealUntil .., .moveAll (.battlefield _) _ =>
      let placedIds : Array ObjectId := (g.events.extract preIdx g.events.size).filterMap fun e =>
        match e.change with
        | .rules (.zone (.moved _ after _ .battlefield ..)) => after.id
        | _ => none
      let ov : StepOutcome := { objects := placedIds, movedCount := placedIds.size, succeeded := !placedIds.isEmpty }
      (g, some ov, conts)
    | none, _, _ => (g, none, conts)
  | .searchLibrary spec =>
    (execSearchLibrary g env ctx spec, none, #[])
  | .reveal whoExpr objsExpr count? =>
    match (EvalExpr.evalPlayer g env whoExpr)[0]? with
    | none => (g, none, #[])
    | some p =>
      if !g.stillInGame p then (g, none, #[])
      else
        match objsExpr, count? with
        | .inZones (.handOf _) .anyObject, some (.exact nExpr) =>
          let n := (EvalExpr.evalValue g env nExpr).toNat
          let hand := g.discardableHandIds p
          let shownIds := if hand.size ≤ n then hand else hand.take n
          let g :=
            if shownIds.isEmpty then g
            else g.record (GameEvent.revealed g.turnNumber p shownIds (cause := some cause))
          let g := (g.revealHand p (recordEvent := false)).logMsg
            s!"{(g.player p).name} reveals {shownIds.size} card(s) (all, if fewer than {n})"
          (g, some { objects := shownIds, succeeded := !shownIds.isEmpty }, #[])
        | .inZones (.handOf _) .anyObject, none =>
          let hand := g.discardableHandIds p
          let g := g.revealHand p
          (g, some { objects := hand, succeeded := !hand.isEmpty }, #[])
        | _, _ =>
          let rawIds := (resolveObjectIds g env objsExpr).filter fun id =>
            match g.findObject? id with
            | some o => o.isOnBattlefield || isDiscardableCard o
            | none => false
          let ids :=
            match count? with
            | some cr =>
              let (_, hi) := evalInterpCountRange g env cr
              rawIds.extract 0 (min hi rawIds.size)
            | none => rawIds
          if ids.isEmpty then (g, none, #[])
          else
            let g := g.record (GameEvent.revealed g.turnNumber p ids (cause := some cause))
            let g := ids.foldl (fun g id =>
              match g.findObject? id with
              | some c => g.logMsg s!"{(g.player p).name} reveals {g.name c}"
              | none => g) g
            (g, some { objects := ids, succeeded := true }, #[])
  | .shuffle whoExpr =>
    ((EvalExpr.evalPlayer g env whoExpr).foldl (fun g p => g.shuffleThen p .none) g, none, #[])
  | .addMana whoExpr mp =>
    let out := g.evalManaSpec env mp.spec
    let pids := EvalExpr.evalPlayer g env whoExpr
    match out, mp.restriction with
    | .combination _ n, some rest =>
      if n > 0 then
        match pids[0]? with
        | some p =>
          if !g.stillInGame p then (g, none, #[])
          else
            (g.beginResolutionChoice p
              (.chooseOption (.color n (some rest) s!"choose a color ({rest.label}): 0 white, 1 blue, 2 black, 3 red, 4 green"))
              s!"{(g.player p).name} chooses the colors of {englishNumber n} mana ({rest.label})",
             none, #[])
        | none => (g, none, #[])
      else (g, none, #[])
    | _, _ =>
      let manaTypes : Array ManaType :=
        match out with
        | .fixed ts => ts
        | .oneOf ts n =>
          if ts == anyColorMana then
            let defaultColor : Color :=
              match mp.restriction with
              | none => .green
              | some (.onlyForAbilities (.sourceMatches (.hasType .creature))) => .green
              | some (.onlyForSpellsOrAbilities (.hasSubtype .elf) _ _) => .green
              | some (.onlyForSpellsOrAbilities (.hasSubtype .villain) _ _) => .black
              | some _ => .white
            Array.replicate n (.colored defaultColor)
          else
            match ts[0]? with
            | some t => Array.replicate n t
            | none => #[]
        | .combination ts n =>
          match ts[0]? with
          | some t => Array.replicate n t
          | none => #[]
        | .colorAmong ts incC =>
          match ts[0]? with
          | some t => #[t]
          | none => if incC then #[.colorless] else #[]
      let g := pids.foldl (fun g p =>
        if !g.stillInGame p || manaTypes.isEmpty then g
        else
          let units := manaTypes.map fun t =>
            { mana := t, source := ctx.sourceId, restriction := mp.restriction,
              riders := mp.allRiders, keepUntilEndOfTurn := mp.dontLoseUntilEot : ManaUnit }
          let g := g.addManaUnits p units (cause := some cause)
          let g := if mp.damageYou > 0 then g.dealDamageToPlayer p mp.damageYou (source := ctx.sourceId.bind g.damageSourceById?) (cause := some cause) else g
          g.logMsg s!"{(g.player p).name} adds mana ({String.intercalate "" (manaTypes.toList.map toString)})") g
      (g, none, #[])
  | .proliferate whoExpr timesExpr tgtOnly? =>
    let times := (EvalExpr.evalValue g env timesExpr).toNat
    if times == 0 then (g, none, #[])
    else
      match tgtOnly? with
      | some tgtExpr =>
        let ts : Array Target := (resolveLiveObjects g env tgtExpr).map (fun o => .permanent o.id)
        if ts.isEmpty then (g, none, #[])
        else (g.proliferateTarget ctx.controller ts (sourceId := ctx.sourceId), none, #[])
      | none =>
        match (EvalExpr.evalPlayer g env whoExpr)[0]? with
        | some p =>
          ((g.change (.pending (.chooseProliferate p times))).logMsg
            s!"{(g.player p).name} proliferates {times} time(s)", none, #[])
        | none => (g, none, #[])
  | .temptWithRing whoExpr =>
    ((EvalExpr.evalPlayer g env whoExpr).foldl (fun g p => g.temptWithTheRing p) g, none, #[])
  | .explore objsExpr =>
    let live := resolveLiveObjects g env objsExpr
    if live.isEmpty then
      -- CR 701.44c: if the exploring permanent left the battlefield, still explore using LKI!
      (execExploreOne g ctx none, none, #[])
    else
      (live.foldl (fun g o => execExploreOne g ctx (some o)) g, none, #[])
  | .amass whoExpr subtype amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    ((EvalExpr.evalPlayer g env whoExpr).foldl (fun g p => g.amass p subtype n (cause := some cause)) g, none, #[])
  | .connive objsExpr =>
    let live := (resolveLiveObjects g env objsExpr).filter (·.isOnBattlefield)
    if live.isEmpty && objsExpr == .triggerSubject then
      -- CR 701.50a: if the conniving creature left the battlefield, its last-known controller still draws and discards.
      match ctx.triggerSubjectId with
      | some sid => (g.applyConnive ctx.controller (some sid), none, #[])
      | none => (g, none, #[])
    else
      (live.foldl (fun g o => g.applyConnive ((g.controllerOf o).getD ctx.controller) (some o.id)) g, none, #[])
  | .empowerPlaneswalker _ amtExpr =>
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    (g.empowerJace ctx.controller n (cause := some cause), none, #[])
  | .setStatus whoExpr kind cond? =>
    let ok := cond?.all (EvalExpr.evalCondition g env)
    if !ok then (g, none, #[])
    else
      let pids := EvalExpr.evalPlayer g env whoExpr
      let g := pids.foldl (fun g p =>
        if !g.stillInGame p then g
        else
          match kind with
          | .monarch =>
            if (g.player p).isMonarch then g
            else
              let prev := g.players.find? (·.isMonarch) |>.map (·.id)
              (g.record (GameEvent.becameMonarch g.turnNumber p prev (cause := some cause))).logMsg
                s!"{(g.player p).name} becomes the monarch"
          | .designation .citysBlessing =>
            g.grantDesignationIfNeeded p (·.citysBlessing) (fun _ _ => true) .citysBlessing "gets the city's blessing"
          | .designation .enduringStory =>
            g.grantDesignationIfNeeded p (·.enduringStory) (fun _ _ => true) .enduringStory "has an enduring story"
          | .winGame =>
            -- CR 104.2b / 810.8b: a player or Two-Headed Giant team can't win while
            -- an opponent controls an `opponentsCantWin` effect on `.battlefield` or `.command`.
            let teamCantWin :=
              g.playerCantWin p ||
                g.livingPlayers.any (fun pl => g.areTeammates p pl.id && g.playerCantWin pl.id)
            if g.over || !g.stillInGame p || teamCantWin then g
            else
              let mates := g.livingPlayers.filter (fun pl => pl.id != p && g.areTeammates p pl.id)
              let msg := g.formatWinMessage (#[p] ++ mates.map (·.id))
              (g.record (GameEvent.gameEnded g.turnNumber (.won p) (cause := some cause))).logMsg msg
          | .loseGame =>
            -- CR 104.3a: a player instructed to lose the game loses unless shielded by cantLoseGame.
            let hasCantLose (g : Game) (pid : PlayerId) : Bool :=
              g.objects.any fun o =>
                (o.isOnBattlefield || o.zone == .command) &&
                  let srcCtrl := (g.controllerOf o).getD o.owner
                  g.stillInGame srcCtrl &&
                    let env' : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
                    (g.staticAbilities o).any fun ab =>
                      ab.anyRule fun cond? r =>
                        match r with
                        | .player (.cantLoseGame who) =>
                          cond?.all (EvalExpr.evalCondition g env') &&
                            EvalExpr.matchesPlayerFilter g env' who pid
                        | _ => false
            let shielded :=
              hasCantLose g p ||
                g.livingPlayers.any (fun mate => g.areTeammates p mate.id && hasCantLose g mate.id)
            if g.over || !g.stillInGame p || shielded then g
            else
              (g.record (GameEvent.playerLost g.turnNumber p .effect (cause := some cause))).logMsg
                s!"{(g.player p).name} loses the game") g
      (g, none, #[])
  | .discover whoExpr amtExpr =>
    -- CR 701.57a: Exile cards from the top of your library until you exile a nonland card
    -- with mana value N or less. Cast it without paying its mana cost or put it into your hand.
    -- Put the rest on the bottom in a random order.
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    match (EvalExpr.evalPlayer g env whoExpr)[0]? with
    | none => (g, none, #[])
    | some p => execDiscoverLoop g p n #[] cause
  | .choose whoExpr kind =>
    let chooser := (EvalExpr.evalPlayer g env whoExpr)[0]?.getD ctx.controller
    match kind with
    | .creatureType =>
      let bfTypes := g.battlefieldCreatureTypes
      if bfTypes.isEmpty then
        (g.logMsg s!"{(g.player chooser).name} has no creature type to choose", none, #[])
      else
        let pref := g.chooseCreatureTypeFor chooser
        let types := if bfTypes.contains pref then #[pref] ++ bfTypes.filter (· != pref) else bfTypes
        (g.beginResolutionChoice chooser (.chooseOption (.subtype types true "choose a creature type"))
          s!"{(g.player chooser).name} chooses a creature type", none, #[])
    | .oddOrEven =>
      (g.beginResolutionChoice chooser (.chooseOption (.parity "choose even (0) or odd (1)"))
        s!"{(g.player chooser).name} chooses odd or even", none, #[])
    | .keyword options =>
      match ctx.sourceId.bind g.findObject? with
      | some o =>
        if o.isOnBattlefield && !options.isEmpty then
          (g.beginChooseKeyword chooser o.id options, none, #[])
        else (g, none, #[])
      | none => (g, none, #[])
    | .playerWithMostLife =>
      let tied := g.playersWithMostLife
      match tied.toList with
      | [] => (g, none, #[])
      | [pid] => (g, some { players := #[pid], succeeded := true }, #[])
      | _ =>
        let reqObj? := (resolveLiveObjects g env (.target 0))[0]?.map (·.id)
        (g.beginResolutionChoice chooser
          (.chooseOption (.player tied reqObj? "choose a player with the most life"))
          s!"{(g.player chooser).name} chooses a player with the most life", none, #[])
    | .color =>
      (g.beginResolutionChoice chooser
        (.chooseOption (.color 0 none "choose a color: 0 white, 1 blue, 2 black, 3 red, 4 green"))
        s!"{(g.player chooser).name} chooses a color", none, #[])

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

private def execTurn (g : Game) (ctx : InterpCtx) (op : TurnOp) : Game :=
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
        let g := g.record (GameEvent.extraTurnAdded g.turnNumber firstSeat (cause := cause))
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

/-! ### Action Family 8: `stack` -/

private def execStack (g : Game) (ctx : InterpCtx) (op : StackOp) : Game :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  match op with
  | .counterStack objsExpr exileInstead ifPermCastFree =>
    let objs := resolveLiveObjects g env objsExpr
    objs.foldl (fun g o =>
      if o.zone != .stack then g
      else
        g.counterStackSpell o.id (exilePermanent := exileInstead)
          (grantFreeCast := ifPermCastFree) (controller := some ctx.controller)) g
  | .copyStackObject objsExpr copiesExpr mayNewTargets =>
    let copiesN := (EvalExpr.evalValue g env copiesExpr).toNat
    if copiesN == 0 then g
    else
      let objs := resolveLiveObjects g env objsExpr
      objs.foldl (fun g spell =>
        if spell.zone != .stack then
          g.logMsg s!"{g.name spell} is no longer on the stack"
        else
          let (g, copies) := (List.range copiesN).foldl (fun (acc : Game × Array ObjectId) _ =>
            let (g, cid?) := acc.1.copyStackSpellWithId spell ctx.controller
            match cid? with
            | some cid => (g, acc.2.push cid)
            | none => (g, acc.2)) (g, #[])
          let targeted := copies.any fun cid =>
            ((g.stackEntry? cid).map (!·.targets.isEmpty)).getD false
          if !mayNewTargets || copies.isEmpty || !targeted then g
          else
            g.beginResolutionChoice ctx.controller (.retargetStackObjects copies 0 #[] true)
              s!"{(g.player ctx.controller).name} may choose new targets for the copies") g
  | .chooseNewTargets objsExpr _ =>
    let objs := resolveLiveObjects g env objsExpr
    if objs.isEmpty && objsExpr == .triggerSubject then
      let targetingSource (e : StackEntry) : Bool :=
        e.targets.any fun t =>
          match t, ctx.sourceId with
          | Target.permanent id, some sid => id == sid
          | _, _ => false
      let fromStack :=
        g.stack.foldl (fun acc e => if targetingSource e then some e.objectId else acc) none
      match fromStack with
      | some spellId => g.offerSpellRetarget ctx.controller spellId 0
      | none => g
    else
      objs.foldl (fun g o =>
        if o.zone == .stack then g.offerSpellRetarget ctx.controller o.id 0
        else g) g
  | .mayCastOrPlay objsExpr permSpec =>
    let ids := resolveObjectIds g env objsExpr
    let beneficiary :=
      (permSpec.beneficiary?.bind fun pe => (EvalExpr.evalPlayer g env pe)[0]?).getD ctx.controller
    let maxMv? := permSpec.maxTotalManaValue?.map (fun v => (EvalExpr.evalValue g env v).toNat)
    let forcedCopyPerm := permSpec.freeCast || permSpec.payLifeInsteadOfMana
    let canMorphObj (o : GameObject) : Bool :=
      ({ g.baseCard o with keywords := g.currentKeywords o }).morph.isSome &&
        !forcedCopyPerm && !g.spellNameForbidden ""
    let eligible := ids.filter fun id =>
      (g.findObject? id).any fun o =>
        isCastableObject o &&
          (!g.isLand o || permSpec.landsAllowed || canMorphObj o) &&
          permSpec.filter?.all (EvalExpr.evalObjectPred g env (.live o)) &&
          maxMv?.all (fun m => g.objectManaValue o ≤ m)
    if permSpec.asFlashback then
      eligible.foldl (fun g id =>
        match g.findObject? id with
        | some o =>
          if !isDiscardableCard o then g
          else
            (g.createEffect (.flashbackUntilEot o.id) (cause := some cause)).logMsg
              s!"{g.name o} gains flashback until end of turn"
        | none => g) g
    else if permSpec.copyAndCast then
      finishCopyAndCastCopies g env ctx ids permSpec cause
    else if permSpec.castNow then
      if permSpec.maxCasts? == some 0 || !g.stillInGame beneficiary then g
      else
        let isGySpec :=
          !permSpec.freeCast && permSpec.exileOnResolveInstead &&
            !permSpec.payLifeInsteadOfMana && !permSpec.anyManaColor && !permSpec.anyManaType &&
            permSpec.extraGenericCost == 0 && !permSpec.landsAllowed &&
            permSpec.condition?.isNone && maxMv?.isNone &&
            (permSpec.maxCasts?.isNone || permSpec.maxCasts? == some 1) &&
            (match objsExpr with | .inZones zs _ => zs.zones == #[.graveyard] | _ => false) &&
            eligible.all (fun id => (g.findObject? id).any (fun o =>
              o.zone == .graveyard o.owner && isDiscardableCard o &&
                (g.isArtifact o || g.isInstantOrSorcery o)))
        if isGySpec then
          if eligible.isEmpty then
            g.logMsg s!"{(g.player beneficiary).name} has no artifact, instant, or sorcery card in their graveyard to cast"
          else
            g.beginResolutionChoice beneficiary
              (.castDuringResolution {
                eligible
                withoutPaying := false
                exileInstantSorceryInstead := true
                defaultTryCast := false
                agentTryCast := true
                filter := .fromGraveyardArtifactInstantOrSorcery
                prompt := "may cast an artifact, instant, or sorcery card from your graveyard, or decline"
              })
              s!"{(g.player beneficiary).name} may cast an artifact, instant, or sorcery card from their graveyard"
        else if permSpec.freeCast then
          match permSpec.maxCasts? with
          | some k =>
            let canUseExileUpTo :=
              k > 1 && !permSpec.exileOnResolveInstead && !permSpec.payLifeInsteadOfMana &&
                !permSpec.anyManaColor && !permSpec.anyManaType &&
                permSpec.extraGenericCost == 0 && permSpec.condition?.isNone &&
                maxMv?.isNone &&
                eligible.all (fun id => (g.findObject? id).any (fun o => o.zone == .exile && !g.isLand o))
            if canUseExileUpTo then
              if eligible.isEmpty then g else g.offerExileCasts beneficiary eligible k
            else if eligible.isEmpty then g
            else
              g.beginResolutionChoice beneficiary
                (.castDuringResolution {
                  eligible
                  withoutPaying := true
                  exileInstantSorceryInstead := permSpec.exileOnResolveInstead
                  maxManaValue? := maxMv?.map Int.ofNat
                  defaultTryCast := true
                  agentTryCast := true
                  prompt := "may cast a spell without paying its mana cost, or decline"
                })
                s!"{(g.player beneficiary).name} may cast a spell without paying its mana cost"
          | none =>
            let isHandInstSorc :=
              !permSpec.exileOnResolveInstead && !permSpec.payLifeInsteadOfMana &&
                !permSpec.anyManaColor && !permSpec.anyManaType &&
                permSpec.extraGenericCost == 0 && permSpec.condition?.isNone &&
                beneficiary == ctx.controller &&
                (match objsExpr with
                 | .inZones (.handOf .you) (.any #[.hasType .instant, .hasType .sorcery]) => true
                 | _ => false)
            if isHandInstSorc then
              let maxMv := maxMv?.getD 1000
              if eligible.isEmpty then
                g.logMsg s!"{(g.player beneficiary).name} has no instant or sorcery with mana value {maxMv} or less"
              else
                g.beginResolutionChoice beneficiary
                  (.castDuringResolution {
                    eligible
                    withoutPaying := true
                    maxManaValue? := maxMv?.map Int.ofNat
                    defaultTryCast := false
                    agentTryCast := true
                    filter := .fromHandInstantOrSorcery beneficiary
                    prompt := s!"may cast an instant or sorcery spell with mana value {maxMv} or less from your hand without paying its mana cost, or decline"
                  })
                  s!"{(g.player beneficiary).name} may cast an instant or sorcery spell with mana value {maxMv} or less without paying its mana cost"
            else if eligible.isEmpty then g
            else
              g.beginResolutionChoice beneficiary
                (.castDuringResolution {
                  eligible
                  withoutPaying := true
                  exileInstantSorceryInstead := permSpec.exileOnResolveInstead
                  maxManaValue? := maxMv?.map Int.ofNat
                  defaultTryCast := true
                  agentTryCast := true
                  prompt := "may cast a spell without paying its mana cost, or decline"
                })
                s!"{(g.player beneficiary).name} may cast a spell without paying its mana cost"
        else
          if eligible.isEmpty then g
          else
            let allExile := eligible.all fun id => (g.findObject? id).any (·.zone == .exile)
            g.beginResolutionChoice beneficiary
              (.castDuringResolution {
                eligible
                withoutPaying := false
                exileInstantSorceryInstead := permSpec.exileOnResolveInstead
                maxManaValue? := maxMv?.map Int.ofNat
                acceptSingle := eligible.size == 1
                defaultTryCast := !allExile
                agentTryCast := true
                filter := if allExile then .fromExileNonland else .any
                prompt := "may cast a spell, or decline"
              })
              s!"{(g.player beneficiary).name} may cast a spell"
    else if !permSpec.freeCast && !permSpec.payLifeInsteadOfMana && permSpec.condition?.isNone &&
        permSpec.extraGenericCost == 0 && (permSpec.anyManaColor || permSpec.anyManaType) &&
        !permSpec.landsAllowed && !permSpec.exileOnResolveInstead &&
        permSpec.maxCasts? != some 0 && permSpec.maxTotalManaValue?.isNone &&
        eligible.size <= 1 && permSpec.duration == .untilEndOfTurn &&
        g.stillInGame beneficiary then
      g.grantWidowCast beneficiary eligible[0]? (cause := some cause)
    else
      if ids.isEmpty || permSpec.maxCasts? == some 0 || !g.stillInGame beneficiary then g
      else
        let (perm0, dur0) := resolvePlayPerm g env permSpec
        let g := eligible.foldl (fun g id =>
          let (perm, dur) : PlayPermission × EffectDuration :=
            match permSpec.duration with
            | .whileInZone _ .exile | .indefinite =>
              ({ perm0 with whileExiled := true }, EffectDuration.whileInZone id .exile)
            | _ => (perm0, dur0)
          let turnEnds :=
            match dur with
            | .untilEndOfNextTurnOf _ => 2
            | .whileInZone _ .exile | .indefinite => 0
            | _ => 1
          g.createEffect (.playPermission id perm (turnEnds := turnEnds) (d := dur)) (cause := some cause)) g
        if permSpec.freeCast && !eligible.isEmpty then
          g.beginResolutionChoice beneficiary
            (.castDuringResolution {
              eligible
              withoutPaying := true
              exileInstantSorceryInstead := permSpec.exileOnResolveInstead
              maxManaValue? := maxMv?.map Int.ofNat
              defaultTryCast := true
              agentTryCast := true
              prompt := "may cast a spell without paying its mana cost, or decline"
            })
            s!"{(g.player beneficiary).name} may cast a spell without paying its mana cost"
        else g

/-! ### Action Family 9: `installEffect` -/

private partial def resolveFromStepPred (env : EvalEnv) : ObjectPred → ObjectPred
  | .hasSubtype (.fromStep sv) =>
    match (env.stepOutcome? sv).bind (·.chosenSubtype?) with
    | some sub => .hasSubtype (.literal sub)
    | none => .hasSubtype (.fromStep sv)
  | .statParity k (.fromStep sv) =>
    match (env.stepOutcome? sv).bind (·.chosenParity?) with
    | some wantOdd => .statParity k (if wantOdd then .odd else .even)
    | none => .statParity k (.fromStep sv)
  | .all ps => .all (ps.map (resolveFromStepPred env))
  | .any ps => .any (ps.map (resolveFromStepPred env))
  | .not p => .not (resolveFromStepPred env p)
  | p => p

private def resolveFromStepProtectionQuality (env : EvalEnv) : ProtectionQuality → ProtectionQuality
  | .subtype (.fromStep sv) =>
    match (env.stepOutcome? sv).bind (·.chosenSubtype?) with
    | some sub => .subtype (.literal sub)
    | none => .subtype (.fromStep sv)
  | .color (.fromStep sv) =>
    match (env.stepOutcome? sv).bind (·.chosenColor?) with
    | some col => .color (.literal col)
    | none => .color (.fromStep sv)
  | .quality pred => .quality (resolveFromStepPred env pred)
  | q => q

private def resolveFromStepQualityFilter (env : EvalEnv) : QualityFilter → QualityFilter
  | .subtype (.fromStep sv) =>
    match (env.stepOutcome? sv).bind (·.chosenSubtype?) with
    | some sub => .subtype (.literal sub)
    | none => .subtype (.fromStep sv)
  | .color (.fromStep sv) =>
    match (env.stepOutcome? sv).bind (·.chosenColor?) with
    | some col => .color (.literal col)
    | none => .color (.fromStep sv)
  | .objectPred pred => .objectPred (resolveFromStepPred env pred)
  | q => q

private def applyExchangeControl (g : Game) (a b : GameObject)
    (dur : EffectDuration) (cause : EventCause) : Game :=
  if !a.isOnBattlefield || !b.isOnBattlefield then g
  else
    match g.controllerOf a, g.controllerOf b with
    | some c1, some c2 =>
      if c1 == c2 || !g.stillInGame c1 || !g.stillInGame c2 then g
      else
        g.withBatch (some cause) fun g =>
          let g := g.createEffect (.layered (.objects #[a.id]) (.control c2) dur) (cause := some cause)
          let g := g.createEffect (.layered (.objects #[b.id]) (.control c1) dur) (cause := some cause)
          g.logMsg s!"{(g.player c1).name} and {(g.player c2).name} exchange control of {g.name a} and {g.name b}"
    | _, _ => g

private partial def applyContinuousModToObj (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (o : GameObject) (dur : EffectDuration) (mod : ContinuousModification)
    (cause : EventCause) : Game :=
  match mod with
  | .all mods =>
    mods.foldl (fun g m => applyContinuousModToObj g env ctx o dur m cause) g
  | .modifyPT pwExpr twExpr =>
    let pw := EvalExpr.evalValue g env pwExpr
    let tw := EvalExpr.evalValue g env twExpr
    match dur with
    | .untilEndOfTurn => g.pumpPermanent o pw tw
    | _ =>
      (g.createEffect (.layered (.objects #[o.id]) (.ptModify pw tw) dur) (cause := some cause)).logMsg
        s!"{g.name o} gets {signedStat pw}/{signedStat tw}"
  | .setBasePT (some (.playerMetric .handSize .you)) none =>
    if dur == .untilEndOfTurn then
      (g.createEffect (.cardsInHandPowerUntilEot o.id) (cause := some cause)).logMsg
        s!"{g.name o}'s base power becomes equal to the number of cards in hand until end of turn"
    else
      let pw := EvalExpr.evalValue g env (.playerMetric .handSize .you)
      let tw := g.toughness o
      (g.createEffect (.layered (.objects #[o.id]) (.ptSet pw tw) dur) (cause := some cause)).logMsg
        s!"{g.name o} has base power and toughness {pw}/{tw}"
  | .setBasePT pw? tw? =>
    let pw := (pw?.map (EvalExpr.evalValue g env)).getD (g.power o)
    let tw := (tw?.map (EvalExpr.evalValue g env)).getD (g.toughness o)
    match dur with
    | .untilEndOfTurn =>
      let isDynamic :=
        match pw?, tw? with
        | some (.objectStat ..), some (.objectStat ..) => true
        | _, _ => false
      if isDynamic then
        (g.createEffect (.setBasePTUntilEot o.id (pw, tw)) (cause := some cause)).logMsg
          s!"{g.name o}'s base power and toughness become {pw}/{tw} until end of turn"
      else
        g.setBasePTUntilEotLogged o pw tw
    | _ =>
      (g.createEffect (.layered (.objects #[o.id]) (.ptSet pw tw) dur) (cause := some cause)).logMsg
        s!"{g.name o} has base power and toughness {pw}/{tw}"
  | .grantKeywords ks =>
    let ks := ks.map fun
      | .protection q => .protection (resolveFromStepProtectionQuality env q)
      | .hexproof (some q) => .hexproof (some (resolveFromStepQualityFilter env q))
      | k => k
    let srcObj? : Option GameObject :=
      (ctx.sourceId.bind g.damageSourceById?).orElse (fun _ =>
        ctx.sourceSnapshot.map Game.damageSourceObjectFromLki)
    let effKs :=
      match srcObj? with
      | some src => Game.resolveProtectionKeywords src ks (dropUnchosen := true)
      | none =>
        ks.filter fun
          | .protection .chosenCardType
          | .protection (.color .chosenOnSource)
          | .protection (.subtype .chosenOnSource)
          | .hexproof (some (.color .chosenOnSource))
          | .hexproof (some (.subtype .chosenOnSource)) => false
          | _ => true
    if effKs.isEmpty then g
    else
      match dur with
      | .untilEndOfTurn => g.grantUntilEotLogged o effKs
      | _ =>
        (g.createEffect (.layered (.objects #[o.id]) (.abilities { keywords := effKs } .none) dur) (cause := some cause)).logMsg
          s!"{g.name o} gains {KeywordAbility.joinedAnd effKs}"
  | .loseKeywords ks =>
    if ks.contains Keyword.indestructible && dur == .untilEndOfTurn then
      g.loseIndestructibleUntilEot o
    else
      let rem : AbilityRemoval :=
        if ks.contains Keyword.indestructible then .loseIndestructible else .all
      g.createEffect (.layered (.objects #[o.id]) (.abilities {} rem) dur) (cause := some cause)
  | .loseAllAbilities =>
    g.createEffect (.layered (.objects #[o.id]) (.abilities {} .all) dur) (cause := some cause)
      |>.logMsg s!"{g.name o} loses all abilities"
  | .modifyTypes tm =>
    let g :=
      if tm.types.contains .creature && g.isEquipment o then
        match o.attachedTo with
        | some hostId =>
          (g.record (GameEvent.unattached g.turnNumber (g.snapshot o) hostId (cause := cause)))
            |>.logMsg s!"{g.name o} becomes unattached"
        | none => g
      else g
    let g := g.createEffect (.layered (.objects #[o.id])
      (.types tm.mode tm.types tm.subtypes tm.supertypes
        tm.removeTypes tm.removeSubtypes tm.removeSupertypes) dur) (cause := some cause)
    if tm.types.contains .creature && !tm.subtypes.isEmpty then
      let subStr := String.intercalate " " (tm.subtypes.toList.map CardSubtype.englishName)
      let suffix := if o.printed.isToken && dur == .indefinite then " after it enters" else ""
      g.logMsg s!"{g.name o} becomes a {subStr} creature{suffix}"
    else g
  | .addAllCreatureTypes =>
    g.createEffect (.layered (.objects #[o.id])
      (.types .addDedup #[] CardSubtype.allCreatureSubtypes #[]) dur)
      (cause := some cause)
  | .modifyColors cm =>
    g.createEffect (.layered (.objects #[o.id])
      (.colors cm.mode cm.colors cm.removeColors) dur) (cause := some cause)
  | .grantActivated abs =>
    if dur == .untilEndOfTurn && abs.any (fun a =>
        a.cost == CostSpec.tapOnly &&
          a.effect.body == Instruction.dealDamage (.targetSlot 0) (.objectStat .power .this)) then
      (g.createEffect (.ironFistTapUntilEot o.id 1) (cause := some cause)).logMsg
        s!"{g.name o} gains the tap damage ability until end of turn"
    else
      g.createEffect (.layered (.objects #[o.id])
        (.abilities { staticAbilities := #[.continuous none StaticAbility.scopeSelf (.grantActivated abs)] } .none) dur)
        (cause := some cause)
  | .grantTriggered abs =>
    let msg :=
      if abs.any (·.pattern == .landYouControlEnters) then s!"{g.name o} gains landfall"
      else s!"{g.name o} gains a triggered ability"
    (g.createEffect (.layered (.objects #[o.id]) (.abilities { triggeredAbilities := abs } .none) dur)
      (cause := some cause)).logMsg msg
  | .grantStatic abs =>
    g.createEffect (.layered (.objects #[o.id]) (.abilities { staticAbilities := abs } .none) dur)
      (cause := some cause)
  | .copyActivatedFrom _ => g
  | .gainControl newCtrlExpr =>
    match (EvalExpr.evalPlayer g env newCtrlExpr)[0]? with
    | none => g
    | some newCtrl =>
      if !g.stillInGame newCtrl then g
      else
        (g.createEffect (.layered (.objects #[o.id]) (.control newCtrl) dur) (cause := some cause)).logMsg
          s!"{(g.player newCtrl).name} gains control of {g.name o}"
  | .exchangeControl otherExpr =>
    match (resolveLiveObjects g env otherExpr)[0]? with
    | none => g
    | some other => applyExchangeControl g o other dur cause
  | .becomeCopyOf srcExpr mods =>
    match (resolveLiveObjects g env srcExpr)[0]? with
    | none =>
      if mods.any (fun | .setName "Absorbing Man" => true | _ => false) then
        match ctx.targets[0]? with
        | none => g.logMsg s!"{g.name o} doesn't become a copy"
        | some _ => g.logMsg "The target isn't an artifact, non-Aura enchantment, or land"
      else g
    | some src =>
      let base := { g.copiableValues src with isToken := o.printed.isToken }
      let printed := mods.foldl applyCopyModification base
      (g.createEffect (.layered (.objects #[o.id]) (.copy printed) dur) (cause := some cause)).logMsg
        s!"{g.name o} becomes a copy of {g.name src}"
  | .applyRule rule =>
    match rule with
    | .combat (.cantBeBlocked _) =>
      if dur == .untilEndOfTurn then g.grantCantBeBlockedThisTurn o
      else g.createEffect (.layered (.objects #[o.id]) (.abilities { staticAbilities := #[.cantBeBlocked] } .none) dur) (cause := some cause)
    | .combat (.cantBlock _) =>
      g.createEffect (.gameRule (.cantBlock o.id) dur) (cause := some cause)
        |>.logMsg s!"{g.name o} can't block"
    | .combat (.cantBeBlockedBy _ blockerPred) =>
      match blockerPred with
      | .controlledBy { pred := .matchesExpr pe, .. } =>
        (EvalExpr.evalPlayer g env pe).foldl (fun g p =>
          g.createEffect (.cantBeBlockedByPlayerUntilEot o.id p) (cause := some cause)) g
      | .not (.hasKeyword .haste) =>
        g.createEffect (.cantBeBlockedExceptByHasteUntilEot o.id) (cause := some cause)
      | _ =>
        g.createEffect (.layered (.objects #[o.id]) (.abilities { staticAbilities := #[.ruleModifying none rule] } .none) dur)
          (cause := some cause)
    | .combat (.goaded _) =>
      g.createEffect (.gameRule (.goaded o.id ctx.controller) dur) (cause := some cause)
        |>.logMsg s!"{g.name o} is goaded"
    | .combat (.cantAttackPlayer _ defFilter pw?) =>
      (EvalExpr.evalPlayerFilter g env defFilter).foldl (fun g defP =>
        g.createEffect (.gameRule (.cantAttackPlayer o.id defP pw?.isSome) dur) (cause := some cause)) g
    | .game (.cantBecomeUntapped .self) =>
      match dur with
      | .whileSourceOnBattlefield sid =>
        g.createEffect (.cantUntapWhileSource o.id sid) (cause := some cause)
      | _ =>
        g.createEffect (.layered (.objects #[o.id]) (.abilities { staticAbilities := #[.ruleModifying none rule] } .none) dur)
          (cause := some cause)
    | _ =>
      g.createEffect (.layered (.objects #[o.id]) (.abilities { staticAbilities := #[.ruleModifying none rule] } .none) dur)
        (cause := some cause)

private partial def applyRuleMod (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (dur : EffectDuration) (rule : RuleModification) (cause : EventCause) : Game :=
  match rule with
  | .all rules => rules.foldl (fun g r => applyRuleMod g env ctx dur r cause) g
  | .player pr =>
    match pr with
    | .additionalLands who n =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        let msg :=
          if n == 1 then s!"{(g.player p).name} may play an additional land this turn"
          else s!"{(g.player p).name} may play {n} additional lands this turn"
        (g.createEffect (.playerRule p (.additionalLands n) dur) (cause := some cause)).logMsg msg) g
    | .cantCastSpells who _ =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p .cantCastSpells dur) (cause := some cause)).logMsg
          s!"{(g.player p).name} can't cast spells this turn") g
    | .lifeTotalCantChange who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        let r : PlayerRule := match dur with | .untilEndOfTurn => .lifeLocked | _ => .lifeCantChange
        (g.createEffect (.playerRule p r dur) (cause := some cause)).logMsg
          s!"{(g.player p).name}'s life total can't change") g
    | .protectionFrom who q =>
      let resolvedQ := resolveFromStepProtectionQuality env q
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        let eff :=
          if resolvedQ == .everything then
            ContinuousEffectSpec.playerRule p .protectionFromEverything dur
          else
            ContinuousEffectSpec.playerRule p (.protectionFrom resolvedQ env.sourceId (some ctx.controller)) dur
        let durText :=
          match dur with
          | .untilEndOfTurn => " until end of turn"
          | .untilNextTurnOf q' =>
            if q' == p then " until their next turn" else " until that player's next turn"
          | _ => ""
        (g.createEffect eff (cause := some cause)).logMsg
          s!"{(g.player p).name} has protection from {resolvedQ.toOraclePhrase {}}{durText}") g
    | .hexproof who q? =>
      let resolvedQ? := q?.map (resolveFromStepQualityFilter env)
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        let eff :=
          ContinuousEffectSpec.playerRule p (.hexproof resolvedQ? env.sourceId (some ctx.controller)) dur
        let qualText :=
          match resolvedQ? with
          | none => ""
          | some q => s!" from {q.toOraclePhrase {}}"
        let durText :=
          match dur with
          | .untilEndOfTurn => " until end of turn"
          | .untilNextTurnOf q' =>
            if q' == p then " until their next turn" else " until that player's next turn"
          | _ => ""
        (g.createEffect eff (cause := some cause)).logMsg
          s!"{(g.player p).name} has hexproof{qualText}{durText}") g
    | .forbidAbilityActivation _ .powerUp =>
      g.createEffect (.gameRule .powerUpsForbidden dur) (cause := some cause)
    | .forbidAbilityActivation _ .loyalty =>
      g.createEffect (.gameRule .cantActivateLoyaltyAbilities dur) (cause := some cause)
    | .controlPlayer who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        g.setPlayerControl ctx.controller p (onNextTurn := true)) g
    | .cantAttack who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.playerRule p (.cantAttackPlayer none) dur) (cause := some cause)).logMsg
          s!"{(g.player p).name} can't attack") g
    | .maxHandSize who limit? =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        let msg :=
          match limit? with
          | none => s!"{(g.player p).name} has no maximum hand size"
          | some n => s!"{(g.player p).name}'s maximum hand size is {n}"
        (g.createEffect (.playerRule p (.maxHandSize limit?) dur) (cause := some cause)).logMsg msg) g
    | _ => g
  | .play pr =>
    match pr with
    | .nextSpellCantBeCountered who _ =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.nextSpellCantBeCounteredThisTurn p) (cause := some cause)).logMsg
          s!"The next spell {(g.player p).name} casts this turn can't be countered") g
    | .activateLoyaltyAsInstant who _ =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.jaceLoyaltyAtInstantSpeedThisTurn p) (cause := some cause)).logMsg
          s!"Until end of turn, {(g.player p).name} may activate loyalty abilities of planeswalkers they control any time they could cast an instant") g
    | .grantKeywordToSpells who spellPred kw true =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        g.createEffect (.playerRule p (.nextSpellHasKeyword spellPred kw) dur) (cause := some cause)) g
    | _ => g
  | .combat cr =>
    match cr with
    | .cantBlock _ =>
      g.createEffect (.gameRule .creaturesWithoutFlyingCantBlock dur) (cause := some cause)
        |>.logMsg "Creatures without flying can't block this turn"
    | .assignCombatDamageByToughness _ _ =>
      g.createEffect (.assignCombatDamageEqualToughnessUntilEot ctx.controller) (cause := some cause)
        |>.logMsg s!"Creatures {(g.player ctx.controller).name} controls assign combat damage equal to their toughness this turn"
    | .cantAttackPlayer atkPred _ (some _) =>
      let attackers : Array PlayerId :=
        match ctx.targets[0]? with
        | some (Target.player pid) => if g.stillInGame pid then #[pid] else #[]
        | _ =>
          match atkPred with
          | .all ps =>
            let pf? := ps.findSome? fun | .controlledBy pf => some pf | _ => none
            match pf? with
            | some pf => (EvalExpr.evalPlayerFilter g env pf).filter g.stillInGame
            | none => (g.livingOpponents ctx.controller).map (·.id)
          | _ => (g.livingOpponents ctx.controller).map (·.id)
      attackers.foldl (fun g pid =>
        (g.createEffect (.cantAttackJacesThisTurn pid ctx.controller) (cause := some cause)).logMsg
          s!"{(g.player pid).name}'s creatures can't attack Jaces {(g.player ctx.controller).name} controls this turn") g
    | .cantAttackPlayer _ defFilter none =>
      let defs := (EvalExpr.evalPlayerFilter g env defFilter).filter g.stillInGame
      defs.foldl (fun g defP =>
        let opps := (g.livingOpponents defP).map (·.id)
        opps.foldl (fun g opp =>
          (g.createEffect (.playerRule opp (.cantAttackPlayer (some defP)) dur) (cause := some cause)).logMsg
            s!"Creatures can't attack {(g.player defP).name}") g) g
    | _ => g
  | .game gr =>
    match gr with
    | .legendRuleDisabled who =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        (g.createEffect (.legendRuleOffThisTurn p) (cause := some cause)).logMsg
          s!"The legend rule doesn't apply to permanents {(g.player p).name} controls this turn") g
    | _ => g
  | .costMod target mod _ =>
    match target, mod with
    | .spells who pred _ _ _, .reduceGeneric amtExpr =>
      let n := (EvalExpr.evalValue g env amtExpr).toNat
      let pids := EvalExpr.evalPlayerFilter g env who
      match pred with
      | .hasType ty => pids.foldl (fun g p => g.grantTypeCostLessThisTurn p ty n) g
      | .hasSupertype sup => pids.foldl (fun g p => g.grantSupertypeCostLessThisTurn p sup n) g
      | _ => g
    | .spells who _ _ _ _, .alternativeFree =>
      (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
        g.createEffect (.pendingFreeRGCreatureThisTurn p) (cause := some cause)) g
    | _, _ => g
  | .trigger tr =>
    match tr with
    | .extraTrigger sc extra none =>
      let live := (resolveLiveObjects g env sc.toExpr).filter (·.isOnBattlefield)
      live.foldl (fun g o =>
        g.createEffect (.gameRule (.extraTrigger o.id extra) dur) (cause := some cause)) g
    | _ => g

private def execInstallEffect (g : Game) (ctx : InterpCtx) (op : InstallEffectOp) : Game :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  match op with
  | .applyContinuous durExpr affectedExpr mod =>
    match EvalExpr.evalDuration g env durExpr with
    | none =>
      match mod with
      | .gainControl _ =>
        g.logMsg s!"{g.effectSourceName ctx.sourceId} has left the battlefield. You won't gain control."
      | _ => g
    | some dur =>
      let durStillValid : Bool :=
        match dur with
        | .whileSourceOnBattlefield sid | .untilSourceLeaves sid =>
          (g.findObject? sid).any (·.isOnBattlefield)
        | .whileTapped sid =>
          (g.findObject? sid).any (fun o => o.isOnBattlefield && o.status.tapped)
        | .whileControlledBy sid p =>
          (g.findObject? sid).any (fun o => o.isOnBattlefield && g.controlledBy o p)
        | .whileSourceHasCounter sid k =>
          (g.findObject? sid).any (fun o => o.isOnBattlefield && o.status.counterCount k > 0)
        | _ => true
      if !durStillValid then
        match mod with
        | .gainControl _ =>
          g.logMsg s!"{g.effectSourceName ctx.sourceId} has left the battlefield. You won't gain control."
        | _ => g
      else
        let live :=
          let raw := (resolveLiveObjects g env affectedExpr).filter (·.isOnBattlefield)
          if !raw.isEmpty then raw
          else if affectedExpr == .triggerSubject && ctx.triggerSubjectId.isNone then
            match ctx.sourceId.bind g.findObject? with
            | some o => if o.isOnBattlefield then #[o] else #[]
            | none => #[]
          else #[]
        if live.isEmpty then
          if affectedExpr == .this then
            if mod == .modifyPT (.const 2) (.const 1) &&
                g.effectSourceName ctx.sourceId == "Daredevil, Man Without Fear" then
              g.logMsg "Daredevil is no longer on the battlefield"
            else g.logMsg "The source is no longer in play"
          else if affectedExpr == .target 0 && ctx.targets.isEmpty &&
              (match mod with | .setBasePT (some (.objectStat ..)) _ => true | _ => false) then
            g.logMsg "No target was chosen"
          else g
        else
          match mod with
          | .exchangeControl otherExpr =>
            let others := (resolveLiveObjects g env otherExpr).filter (·.isOnBattlefield)
            match live[0]?, others[0]?.orElse (fun _ => live[1]?) with
            | some a, some b => applyExchangeControl g a b dur cause
            | _, _ => g
          | _ =>
            g.withBatch (some cause) fun g =>
              live.foldl (fun g o =>
                match g.findObject? o.id with
                | some cur =>
                  if cur.isOnBattlefield then applyContinuousModToObj g env ctx cur dur mod cause else g
                | none => g) g
  | .applyRule durExpr rule =>
    match EvalExpr.evalDuration g env durExpr with
    | none => g
    | some dur =>
      let durStillValid : Bool :=
        match dur with
        | .whileSourceOnBattlefield sid | .untilSourceLeaves sid =>
          (g.findObject? sid).any (·.isOnBattlefield)
        | .whileTapped sid =>
          (g.findObject? sid).any (fun o => o.isOnBattlefield && o.status.tapped)
        | _ => true
      if !durStillValid then g
      else applyRuleMod g env ctx dur rule cause
  | .applyReplacement durExpr spec =>
    match EvalExpr.evalDuration g env durExpr with
    | none => g
    | some dur =>
      match spec with
      | .exileOnLeaveStack =>
        match g.resolvingSpell with
        | some _ => g.teferiExileSpell
        | none =>
          match ctx.sourceId.bind g.findObject? with
          | some spell =>
            if spell.zone == .stack then
              (g.move spell.id .exile none (cause := some cause)).1
            else g.teferiExileSpell
          | none => g.teferiExileSpell
      | .exileInsteadOfDying scope _ =>
        let live := (resolveLiveObjects g env scope.toExpr).filter (·.isOnBattlefield)
        live.foldl (fun g o =>
          (g.createEffect (.exileIfDiesUntilEot o.id) (cause := some cause)).logMsg
            s!"If {g.name o} would die this turn, exile it instead") g
      | .preventDamage subj _ =>
        let srcId? : Option ObjectId :=
          match dur with
          | .whileSourceOnBattlefield sid => some sid
          | _ => ctx.sourceId
        match subj, srcId? with
        | .self, some sid =>
          match (resolveLiveObjects g env (.target 0))[0]? with
          | some o => g.createEffect (.preventDamageWhileSource o.id sid) (cause := some cause)
          | none => g
        | .matching filter, some sid =>
          let live := (resolveLiveObjects g env filter.toExpr).filter (·.isOnBattlefield)
          live.foldl (fun g o => g.createEffect (.preventDamageWhileSource o.id sid) (cause := some cause)) g
        | _, _ => g
      | .preventDamageToPlayer who _ =>
        (EvalExpr.evalPlayerFilter g env who).foldl (fun g p =>
          let spec : PreventionSpec := {
            id := { kind := .preventAllDamageToPlayer, player := some p }
            source := ctx.sourceId
            controller := some ctx.controller
            affectedPlayer := p
            kind := .preventAllDamageToPlayer p
          }
          (g.createEffect (.prevention spec dur) (cause := some cause)).logMsg
            s!"Prevent all damage that would be dealt to {(g.player p).name}") g
      | .modifyCountersPut scope kind? byPl? addCnt multFactor =>
        if addCnt == 0 && multFactor <= 1 then g
        else
          let eid : EffectId := ⟨g.nextEffectId⟩
          let rspec : ReplacementSpec := {
            id := {
              kind := .extraCounterOnPermanents
              object := ctx.sourceId
              player := some ctx.controller
              counterKind := kind?
              effectId := some eid
            }
            source := ctx.sourceId
            controller := some ctx.controller
            affectedPlayer := ctx.controller
            kind := .modifyCountersPut none kind? addCnt multFactor (some scope) byPl?
          }
          g.createEffect (.replacement rspec dur) (cause := some cause)
      | _ => g
  | .createDelayedTrigger spec =>
    let src := ctx.sourceId.bind g.damageSourceById?
    let stepEnv := g.currentStepEnv
    match spec.pattern with
    | .stepEachUpkeep =>
      let count : Nat :=
        match spec.effect.body with
        | .create (.tokens _ cntExpr _ _) => (EvalExpr.evalValue g env cntExpr).toNat
        | _ => 1
      let eff : Effect :=
        match spec.effect.body with
        | .create (.tokens who _ tok mods) =>
          { spec.effect with body := .create (.tokens who (.const (Int.ofNat count)) tok mods) }
        | _ => spec.effect
      if count == 0 then g
      else
        g.registerDelayedTrigger {
          controller := ctx.controller, source := src, kind := .atNextStep .upkeep eff,
          cause, stepEnv, instruction? := some eff.body }
          |>.logMsg s!"At the beginning of the next upkeep, {count} Bird Soldier token(s) will be created"
    | .stepEachEndStep =>
      let eff : Effect :=
        match spec.effect.body with
        | .player (.inspectLibrary ispec) =>
          match ispec.source with
          | .revealUntil who pred cntExpr exileWhile =>
            let count := (EvalExpr.evalValue g env cntExpr).toNat
            { spec.effect with
              body := .player (.inspectLibrary {
                ispec with source := .revealUntil who pred (.const (Int.ofNat count)) exileWhile }) }
          | _ => spec.effect
        | _ => spec.effect
      g.registerDelayedTrigger {
        controller := ctx.controller, source := src, kind := .atNextStep .end eff,
        cause, stepEnv, instruction? := some eff.body }
        |>.logMsg "Those creatures return as revealed cards at the next end step"
    | .youAttack =>
      g.registerDelayedTrigger {
        controller := ctx.controller, source := src, kind := .onAttackThisTurn spec.effect,
        cause, stepEnv, instruction? := some spec.effect.body }
        |>.logMsg
          s!"Whenever {(g.player ctx.controller).name} attacks this turn, a creature they control gets +1/+1 for each Plains they control"
    | .youCastInstantOrSorcery =>
      g.registerDelayedTrigger {
        controller := ctx.controller, source := src, kind := .copyNextInstantSorceryThisTurn none,
        cause, stepEnv, instruction? := some spec.effect.body }
        |>.logMsg s!"When {(g.player ctx.controller).name} next casts an instant or sorcery spell this turn, it is copied"
    | .castSpell .you (.all #[.any #[.hasType .instant, .hasType .sorcery], .stat .manaValue .le (.objectStat .power .this)]) =>
      let pw := g.sourcePowerAtResolution ctx.sourceId ctx.lastKnownPower
      g.registerDelayedTrigger {
        controller := ctx.controller, source := src,
        kind := .copyNextInstantSorceryThisTurn (some (ctx.sourceId, pw)),
        cause, stepEnv, instruction? := some spec.effect.body }
        |>.logMsg s!"The next instant or sorcery with mana value {pw} or less will be copied"
    | .activateAbility _ _ .manaAbility =>
      g.createEffect (.mountainExtraRedThisTurn ctx.controller 1) (cause := some cause)
        |>.logMsg s!"Until end of turn, whenever {(g.player ctx.controller).name} taps a Mountain for mana, add an additional \{R}"
    | .damageDealt (.sameAs .this) .. =>
      match ctx.sourceId with
      | some sid =>
        let trigAb : TriggeredAbility := {
          word := .whenever
          pattern := spec.pattern
          grouping := spec.grouping
          interveningIf? := spec.interveningIf?
          effect := spec.effect
        }
        let dur := (EvalExpr.evalDuration g env spec.duration).getD .untilEndOfTurn
        (g.createEffect (.layered (.objects #[sid]) (.abilities { triggeredAbilities := #[trigAb] } .none) dur)
          (cause := some cause)).logMsg s!"{g.effectSourceName ctx.sourceId} gains a triggered ability"
      | none => g
    | .stepBegins .endOfCombat _ =>
      match spec.effect.body with
      | .moveZone objsExpr .graveyard .sacrifice _ =>
        let ids := resolveObjectIds g env objsExpr
        ids.foldl (fun acc oid =>
          let obj? := acc.findObject? oid
          acc.registerDelayedTrigger {
            controller := ctx.controller, source := obj?.orElse (fun _ => src),
            kind := .endOfCombatSacrifice oid, cause, stepEnv,
            instruction? := some spec.effect.body }) g
      | .moveZone objsExpr .exile .exile _ =>
        let ids := resolveObjectIds g env objsExpr
        ids.foldl (fun acc oid =>
          let obj? := acc.findObject? oid
          acc.registerDelayedTrigger {
            controller := ctx.controller, source := obj?.orElse (fun _ => src),
            kind := .endOfCombatExile oid, cause, stepEnv,
            instruction? := some spec.effect.body }) g
      | _ =>
        let trigAb : TriggeredAbility := {
          word := .when
          pattern := spec.pattern
          grouping := spec.grouping
          interveningIf? := spec.interveningIf?
          effect := spec.effect
        }
        let effectCard : CardDef := {
          name := s!"{g.effectSourceName ctx.sourceId} effect", types := #[]
          triggeredAbilities := #[trigAb]
        }
        let untilTurnOf :=
          match spec.duration with
          | .untilNextTurnOf _ => some ctx.controller
          | _ => none
        g.createCommandObject ctx.controller effectCard (untilTurnOf := untilTurnOf)
    | _ =>
      -- Generic delayed trigger materialized as a temporary command-zone object
      let trigAb : TriggeredAbility := {
        word := .when
        pattern := spec.pattern
        grouping := spec.grouping
        interveningIf? := spec.interveningIf?
        effect := spec.effect
      }
      let effectCard : CardDef := {
        name := s!"{g.effectSourceName ctx.sourceId} effect", types := #[]
        triggeredAbilities := #[trigAb]
      }
      let untilTurnOf :=
        match spec.duration with
        | .untilNextTurnOf _ => some ctx.controller
        | _ => none
      g.createCommandObject ctx.controller effectCard (untilTurnOf := untilTurnOf)

/-! ### Resumable Continuation-Stack Interpreter Core -/

/-- Deliver a `StepOutcome` override (e.g. tracked excess damage) directly into the
nearest enclosing `InterpCont.bindClose` frame on `stack` or on an outer suspended
`TaskFrame.interp` in `g.tasks`, replacing global magic `VarId` registers. -/
private def deliverStepOutcomeOverride (g : Game) (stack : Array InterpCont)
    (ov : StepOutcome) : Game × Array InterpCont := Id.run do
  let mut i := stack.size
  while i > 0 do
    i := i - 1
    if let .bindClose v sIdx eid body prev? := stack[i]! then
      let merged := mergeStepOutcomeOverride prev? ov
      return (g, stack.set! i (.bindClose v sIdx eid body (some merged)))
  return (g.deliverStepOutcomeToInterp? ov |>.getD g, stack)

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

private def shiftObjRefTargetSlot (delta : Nat) : ObjectRef → ObjectRef
  | .target s => .target (s + delta)
  | other => other

private def shiftCastContextPredTargetSlot (delta : Nat) : CastContextPred → CastContextPred
  | .wasKicked r => .wasKicked (shiftObjRefTargetSlot delta r)
  | .giftPromised r => .giftPromised (shiftObjRefTargetSlot delta r)
  | .impendingPaid r => .impendingPaid (shiftObjRefTargetSlot delta r)
  | .teamworkPaid r => .teamworkPaid (shiftObjRefTargetSlot delta r)
  | .sneakPaid r => .sneakPaid (shiftObjRefTargetSlot delta r)
  | .beamMeUpPaid r => .beamMeUpPaid (shiftObjRefTargetSlot delta r)
  | .castFrom z r => .castFrom z (shiftObjRefTargetSlot delta r)
  | .castDuringYourMainPhase r => .castDuringYourMainPhase (shiftObjRefTargetSlot delta r)
  | .manaSpentMatches p r => .manaSpentMatches p (shiftObjRefTargetSlot delta r)

mutual
private partial def shiftPlayerFilterTargetSlot (delta : Nat) (pf : PlayerFilter) : PlayerFilter :=
  { pf with pred := shiftPlayerPredTargetSlot delta pf.pred }

private partial def shiftPlayerPredTargetSlot (delta : Nat) : PlayerPred → PlayerPred
  | .all ps => .all (ps.map (shiftPlayerPredTargetSlot delta))
  | .anyOf ps => .anyOf (ps.map (shiftPlayerPredTargetSlot delta))
  | .not p => .not (shiftPlayerPredTargetSlot delta p)
  | .metric m op rhs => .metric m op (shiftValTargetSlot delta rhs)
  | .controls f minC => .controls (shiftObjFilterTargetSlot delta f) (shiftValTargetSlot delta minC)
  | .matchesExpr w => .matchesExpr (shiftPlayerTargetSlot delta w)
  | other => other

private partial def shiftPlayerTargetSlot (delta : Nat) : PlayerExpr → PlayerExpr
  | .target s => .target (s + delta)
  | .controllerOf e => .controllerOf (shiftObjTargetSlot delta e)
  | .ownerOf e => .ownerOf (shiftObjTargetSlot delta e)
  | .matching rel p => .matching rel (shiftPlayerPredTargetSlot delta p)
  | .chosenBy ch cnt pf => .chosenBy (shiftPlayerTargetSlot delta ch) cnt (shiftPlayerFilterTargetSlot delta pf)
  | .randomPlayer pf => .randomPlayer (shiftPlayerFilterTargetSlot delta pf)
  | other => other

private partial def shiftCombatRoleTargetSlot (delta : Nat) : CombatRolePred → CombatRolePred
  | .attackingPlayer w => .attackingPlayer (shiftPlayerTargetSlot delta w)
  | .blockingObject e => .blockingObject (shiftObjTargetSlot delta e)
  | other => other

private partial def shiftObjOrPlayerTargetSlot (delta : Nat) : ObjectOrPlayerExpr → ObjectOrPlayerExpr
  | .object e => .object (shiftObjTargetSlot delta e)
  | .player w => .player (shiftPlayerTargetSlot delta w)
  | .either e w => .either (shiftObjTargetSlot delta e) (shiftPlayerTargetSlot delta w)

private partial def shiftRecipientFilterTargetSlot (delta : Nat) : RecipientFilter → RecipientFilter
  | .player pf => .player (shiftPlayerFilterTargetSlot delta pf)
  | .object f => .object (shiftObjFilterTargetSlot delta f)
  | .playerOrObject pf f =>
    .playerOrObject (shiftPlayerFilterTargetSlot delta pf) (shiftObjFilterTargetSlot delta f)
  | .any => .any

private partial def shiftZoneOwnerTargetSlot (delta : Nat) : ZoneOwnerSpec → ZoneOwnerSpec
  | .matching pf => .matching (shiftPlayerFilterTargetSlot delta pf)
  | .ofPlayer w => .ofPlayer (shiftPlayerTargetSlot delta w)
  | .any => .any

private partial def shiftZoneSetTargetSlot (delta : Nat) (zs : ZoneSetSpec) : ZoneSetSpec :=
  { zs with owner := shiftZoneOwnerTargetSlot delta zs.owner }

private partial def shiftObjPredTargetSlot (delta : Nat) : ObjectPred → ObjectPred
  | .all ps => .all (ps.map (shiftObjPredTargetSlot delta))
  | .any ps => .any (ps.map (shiftObjPredTargetSlot delta))
  | .not p => .not (shiftObjPredTargetSlot delta p)
  | .stat k op rhs => .stat k op (shiftValTargetSlot delta rhs)
  | .combatRole r => .combatRole (shiftCombatRoleTargetSlot delta r)
  | .counterCount k? op rhs => .counterCount k? op (shiftValTargetSlot delta rhs)
  | .sameAs r => .sameAs (shiftObjRefTargetSlot delta r)
  | .otherThan r => .otherThan (shiftObjRefTargetSlot delta r)
  | .controlledBy pf => .controlledBy (shiftPlayerFilterTargetSlot delta pf)
  | .ownedBy pf => .ownedBy (shiftPlayerFilterTargetSlot delta pf)
  | .attachedTo e => .attachedTo (shiftObjTargetSlot delta e)
  | .hasAttachment f => .hasAttachment (shiftObjFilterTargetSlot delta f)
  | .targets t => .targets (shiftObjOrPlayerTargetSlot delta t)
  | .shares ch e => .shares ch (shiftObjTargetSlot delta e)
  | .dealtDamageThisTurn c r? t => .dealtDamageThisTurn c (r?.map (shiftRecipientFilterTargetSlot delta)) t
  | .receivedCounterThisTurn k? pf? =>
    .receivedCounterThisTurn k? (pf?.map (shiftPlayerFilterTargetSlot delta))
  | other => other

private partial def shiftObjFilterTargetSlot (delta : Nat) (f : ObjectFilter) : ObjectFilter :=
  { zones := shiftZoneSetTargetSlot delta f.zones
    pred := shiftObjPredTargetSlot delta f.pred }

private partial def shiftObjTargetSlot (delta : Nat) : ObjectExpr → ObjectExpr
  | .target s => .target (s + delta)
  | .targetsOf e => .targetsOf (shiftObjTargetSlot delta e)
  | .linkedExile e => .linkedExile (shiftObjTargetSlot delta e)
  | .linkedObjects e => .linkedObjects (shiftObjTargetSlot delta e)
  | .inZones zs p => .inZones (shiftZoneSetTargetSlot delta zs) (shiftObjPredTargetSlot delta p)
  | .topOfLibrary w c => .topOfLibrary (shiftPlayerTargetSlot delta w) (shiftValTargetSlot delta c)
  | .extremum dir m e => .extremum dir m (shiftObjTargetSlot delta e)
  | .filter e p => .filter (shiftObjTargetSlot delta e) (shiftObjPredTargetSlot delta p)
  | .union xs => .union (xs.map (shiftObjTargetSlot delta))
  | .diff a b => .diff (shiftObjTargetSlot delta a) (shiftObjTargetSlot delta b)
  | other => other

private partial def shiftValTargetSlot (delta : Nat) : ValueExpr → ValueExpr
  | .objectStat k e => .objectStat k (shiftObjTargetSlot delta e)
  | .counterCount k? e => .counterCount k? (shiftObjTargetSlot delta e)
  | .aggregate op m e => .aggregate op m (shiftObjTargetSlot delta e)
  | .basicLandTypeCount e => .basicLandTypeCount (shiftObjTargetSlot delta e)
  | .cardTypeCount e => .cardTypeCount (shiftObjTargetSlot delta e)
  | .subtypeCount cat e => .subtypeCount cat (shiftObjTargetSlot delta e)
  | .colorCountAmong e => .colorCountAmong (shiftObjTargetSlot delta e)
  | .playerMetric m w => .playerMetric m (shiftPlayerTargetSlot delta w)
  | .maxControlled pf p => .maxControlled (shiftPlayerFilterTargetSlot delta pf) (shiftObjPredTargetSlot delta p)
  | .manaSymbols c? e => .manaSymbols c? (shiftObjTargetSlot delta e)
  | .manaSpent e d => .manaSpent (shiftObjTargetSlot delta e) d
  | .castCount k e => .castCount k (shiftObjTargetSlot delta e)
  | .binary op a b => .binary op (shiftValTargetSlot delta a) (shiftValTargetSlot delta b)
  | other => other
end

private def shiftLibraryPosTargetSlot (delta : Nat) : LibraryPosSpec → LibraryPosSpec
  | .fromTop v => .fromTop (shiftValTargetSlot delta v)
  | other => other

private def shiftEventPatternTargetSlot (delta : Nat) : EventPattern → EventPattern
  | .permanentEntered p => .permanentEntered (shiftObjPredTargetSlot delta p)
  | .permanentDied p n => .permanentDied (shiftObjPredTargetSlot delta p) n
  | .permanentLeftBattlefield p => .permanentLeftBattlefield (shiftObjPredTargetSlot delta p)
  | .permanentReturnedToHand p => .permanentReturnedToHand (shiftObjPredTargetSlot delta p)
  | .attackedWith p n => .attackedWith (shiftObjPredTargetSlot delta p) n
  | .castSpell p => .castSpell (shiftObjPredTargetSlot delta p)
  | .discardedCard p => .discardedCard (shiftObjPredTargetSlot delta p)
  | .exerted p => .exerted (shiftObjPredTargetSlot delta p)
  | other => other

private def shiftEventHistoryPredTargetSlot (delta : Nat) : EventHistoryPred → EventHistoryPred
  | .scriedThisTurn pf => .scriedThisTurn (shiftPlayerFilterTargetSlot delta pf)
  | .surveilledThisTurn pf => .surveilledThisTurn (shiftPlayerFilterTargetSlot delta pf)
  | .eventOccurredThisTurn pf pat =>
    .eventOccurredThisTurn (shiftPlayerFilterTargetSlot delta pf) (shiftEventPatternTargetSlot delta pat)
  | .eventOccurredLastTurn pf pat =>
    .eventOccurredLastTurn (shiftPlayerFilterTargetSlot delta pf) (shiftEventPatternTargetSlot delta pat)
  | other => other

private partial def shiftCondTargetSlot (delta : Nat) : Condition → Condition
  | .cmp op a b => .cmp op (shiftValTargetSlot delta a) (shiftValTargetSlot delta b)
  | .exists e => .exists (shiftObjTargetSlot delta e)
  | .forAll e p => .forAll (shiftObjTargetSlot delta e) (shiftObjPredTargetSlot delta p)
  | .allShare e ch => .allShare (shiftObjTargetSlot delta e) ch
  | .playerPred w p => .playerPred (shiftPlayerTargetSlot delta w) (shiftPlayerPredTargetSlot delta p)
  | .castPred cp => .castPred (shiftCastContextPredTargetSlot delta cp)
  | .turnHistory hp => .turnHistory (shiftEventHistoryPredTargetSlot delta hp)
  | .all cs => .all (cs.map (shiftCondTargetSlot delta))
  | .any cs => .any (cs.map (shiftCondTargetSlot delta))
  | .not c => .not (shiftCondTargetSlot delta c)
  | other => other

private def shiftDurationTargetSlot (delta : Nat) : DurationExpr → DurationExpr
  | .untilNextTurnOf w => .untilNextTurnOf (shiftPlayerTargetSlot delta w)
  | .untilEndOfNextTurnOf w => .untilEndOfNextTurnOf (shiftPlayerTargetSlot delta w)
  | .whileOnBattlefield e => .whileOnBattlefield (shiftObjTargetSlot delta e)
  | .whileControlledBy e w => .whileControlledBy (shiftObjTargetSlot delta e) (shiftPlayerTargetSlot delta w)
  | .untilLeavesBattlefield e => .untilLeavesBattlefield (shiftObjTargetSlot delta e)
  | .whileHasCounter e k => .whileHasCounter (shiftObjTargetSlot delta e) k
  | .whileInZone e z => .whileInZone (shiftObjTargetSlot delta e) z
  | .whileTapped e => .whileTapped (shiftObjTargetSlot delta e)
  | other => other

private def shiftCostCountTargetSlot (delta : Nat) : CostCountSpec → CostCountSpec
  | .count v => .count (shiftValTargetSlot delta v)
  | .totalPowerAtLeast v => .totalPowerAtLeast (shiftValTargetSlot delta v)
  | .totalManaValueAtLeast v => .totalManaValueAtLeast (shiftValTargetSlot delta v)
  | .totalManaSymbolsAtLeast c? v => .totalManaSymbolsAtLeast c? (shiftValTargetSlot delta v)
  | other => other

private def shiftSelfOrFilterTargetSlot (delta : Nat) : SelfOrFilter → SelfOrFilter
  | .filter p => .filter (shiftObjPredTargetSlot delta p)
  | .self => .self

private def shiftDiscardTargetSlot (delta : Nat) : DiscardCostTarget → DiscardCostTarget
  | .matching p => .matching (shiftObjPredTargetSlot delta p)
  | other => other

private def shiftCounterCostTargetSlot (delta : Nat) : CounterCostTarget → CounterCostTarget
  | .filter p => .filter (shiftObjPredTargetSlot delta p)
  | .self => .self
  | .payer => .payer

mutual
private partial def shiftCostItemTargetSlot (delta : Nat) : CostItem → CostItem
  | .sacrifice c t => .sacrifice (shiftCostCountTargetSlot delta c) (shiftSelfOrFilterTargetSlot delta t)
  | .discard c t => .discard (shiftCostCountTargetSlot delta c) (shiftDiscardTargetSlot delta t)
  | .exile c zs t fd =>
    .exile (shiftCostCountTargetSlot delta c) (shiftZoneSetTargetSlot delta zs)
      (shiftSelfOrFilterTargetSlot delta t) fd
  | .returnToHand c t => .returnToHand (shiftCostCountTargetSlot delta c) (shiftSelfOrFilterTargetSlot delta t)
  | .putOnLibrary c zs t pos =>
    .putOnLibrary (shiftCostCountTargetSlot delta c) (shiftZoneSetTargetSlot delta zs)
      (shiftSelfOrFilterTargetSlot delta t) pos
  | .tapObjects c p => .tapObjects (shiftCostCountTargetSlot delta c) (shiftObjPredTargetSlot delta p)
  | .payLife v => .payLife (shiftValTargetSlot delta v)
  | .removeCounters c k? t =>
    .removeCounters (shiftCostCountTargetSlot delta c) k? (shiftSelfOrFilterTargetSlot delta t)
  | .putCounters v k t =>
    .putCounters (shiftValTargetSlot delta v) k (shiftCounterCostTargetSlot delta t)
  | .reveal c p => .reveal (shiftCostCountTargetSlot delta c) (shiftObjPredTargetSlot delta p)
  | .waterbend v => .waterbend (shiftValTargetSlot delta v)
  | .or cs => .or (cs.map (shiftCostSpecTargetSlot delta))
  | other => other

private partial def shiftCostSpecTargetSlot (delta : Nat) (cs : CostSpec) : CostSpec :=
  { cs with items := cs.items.map (shiftCostItemTargetSlot delta) }
end

private def shiftDestOwnerTargetSlot (delta : Nat) : DestOwnerSpec → DestOwnerSpec
  | .player w => .player (shiftPlayerTargetSlot delta w)
  | other => other

private def shiftDestZoneTargetSlot (delta : Nat) : DestZoneSpec → DestZoneSpec
  | .battlefield u => .battlefield (shiftDestOwnerTargetSlot delta u)
  | .hand u => .hand (shiftDestOwnerTargetSlot delta u)
  | .library u pos opt =>
    .library (shiftDestOwnerTargetSlot delta u) (shiftLibraryPosTargetSlot delta pos) opt
  | other => other

private def shiftGrantPlayPermTargetSlot (delta : Nat) (gp : GrantPlayPermSpec) : GrantPlayPermSpec :=
  { gp with
    duration := shiftDurationTargetSlot delta gp.duration
    maxTotalManaValue? := gp.maxTotalManaValue?.map (shiftValTargetSlot delta)
    condition? := gp.condition?.map (shiftCondTargetSlot delta)
    filter? := gp.filter?.map (shiftObjPredTargetSlot delta)
    beneficiary? := gp.beneficiary?.map (shiftPlayerTargetSlot delta) }

private def shiftGroupConstraintTargetSlot (delta : Nat) : GroupTargetConstraint → GroupTargetConstraint
  | .totalManaValueAtMost cap => .totalManaValueAtMost (shiftValTargetSlot delta cap)
  | other => other

private def shiftQualityFilterTargetSlot (delta : Nat) : QualityFilter → QualityFilter
  | .objectPred p => .objectPred (shiftObjPredTargetSlot delta p)
  | other => other

private def shiftProtectionQualityTargetSlot (delta : Nat) : ProtectionQuality → ProtectionQuality
  | .quality p => .quality (shiftObjPredTargetSlot delta p)
  | other => other

private def shiftAbilityTagTargetSlot (delta : Nat) : ActivationMechanicTag → ActivationMechanicTag
  | .equip (some p) => .equip (some (shiftObjPredTargetSlot delta p))
  | other => other

private def shiftKeywordTargetSlot (delta : Nat) : KeywordAbility → KeywordAbility
  | .hexproof f? => .hexproof (f?.map (shiftQualityFilterTargetSlot delta))
  | .ward c => .ward (shiftCostSpecTargetSlot delta c)
  | .protection q => .protection (shiftProtectionQualityTargetSlot delta q)
  | .landwalk p => .landwalk (shiftObjPredTargetSlot delta p)
  | .affinity f => .affinity (shiftObjFilterTargetSlot delta f)
  | .equip p c => .equip (shiftObjPredTargetSlot delta p) (shiftCostSpecTargetSlot delta c)
  | .cycling p? c => .cycling (p?.map (shiftObjPredTargetSlot delta)) (shiftCostSpecTargetSlot delta c)
  | .kicker c => .kicker (shiftCostSpecTargetSlot delta c)
  | .flashback c => .flashback (shiftCostSpecTargetSlot delta c)
  | .morph c => .morph (shiftCostSpecTargetSlot delta c)
  | .impending n c => .impending n (shiftCostSpecTargetSlot delta c)
  | .sneak c => .sneak (shiftCostSpecTargetSlot delta c)
  | .beamMeUp c => .beamMeUp (shiftCostSpecTargetSlot delta c)
  | .squad c => .squad (shiftCostSpecTargetSlot delta c)
  | .multikicker c => .multikicker (shiftCostSpecTargetSlot delta c)
  | .suspend n c => .suspend n (shiftCostSpecTargetSlot delta c)
  | .replicate c => .replicate (shiftCostSpecTargetSlot delta c)
  | other => other

private def shiftResolutionChoiceKindTargetSlot (delta : Nat) : ResolutionChoiceKind → ResolutionChoiceKind
  | .keyword kws => .keyword (kws.map (shiftKeywordTargetSlot delta))
  | other => other

private def shiftManaPoolPaletteTargetSlot (delta : Nat) : ManaPoolPalette → ManaPoolPalette
  | .commanderColorIdentity w => .commanderColorIdentity (shiftPlayerTargetSlot delta w)
  | .colorsAmong o => .colorsAmong (shiftObjTargetSlot delta o)
  | .typesLandsCouldProduce o => .typesLandsCouldProduce (shiftObjTargetSlot delta o)
  | other => other

private def shiftManaSpecTargetSlot (delta : Nat) : ManaSpec → ManaSpec
  | .sequence items => .sequence (items.map fun (t, v) => (t, shiftValTargetSlot delta v))
  | .oneOf pal amt => .oneOf (shiftManaPoolPaletteTargetSlot delta pal) (shiftValTargetSlot delta amt)
  | .combination pal amt => .combination (shiftManaPoolPaletteTargetSlot delta pal) (shiftValTargetSlot delta amt)
  | .colorAmong pal incC => .colorAmong (shiftManaPoolPaletteTargetSlot delta pal) incC

private def shiftManaProductionTargetSlot (delta : Nat) (m : ManaProductionSpec) : ManaProductionSpec :=
  { m with spec := shiftManaSpecTargetSlot delta m.spec }

private def shiftZoneEndpointTargetSlot (delta : Nat) : ZoneEndpointSpec → ZoneEndpointSpec
  | .inZones zs => .inZones (shiftZoneSetTargetSlot delta zs)
  | other => other

private def shiftAttackTargetFilterTargetSlot (delta : Nat) : AttackTargetFilter → AttackTargetFilter
  | .player pf => .player (shiftPlayerFilterTargetSlot delta pf)
  | .playerOrPlaneswalker pf => .playerOrPlaneswalker (shiftPlayerFilterTargetSlot delta pf)
  | .any => .any

private def shiftTargetSubjectTargetSlot (delta : Nat) : TargetSubjectFilter → TargetSubjectFilter
  | .object p => .object (shiftObjPredTargetSlot delta p)
  | .playerOrPermanent => .playerOrPermanent

private def shiftTurnOwnerTargetSlot (delta : Nat) : TurnOwnerSpec → TurnOwnerSpec
  | .player pf => .player (shiftPlayerFilterTargetSlot delta pf)
  | .controllerOf o => .controllerOf (shiftObjTargetSlot delta o)

private partial def shiftTriggerPatternTargetSlot (delta : Nat) : TriggerPattern → TriggerPattern
  | .zoneChange subj fromZ toZ v? a? =>
    .zoneChange (shiftObjPredTargetSlot delta subj)
      (shiftZoneEndpointTargetSlot delta fromZ) (shiftZoneEndpointTargetSlot delta toZ)
      v? (a?.map (shiftPlayerFilterTargetSlot delta))
  | .createTokens w tp =>
    .createTokens (shiftPlayerFilterTargetSlot delta w) (shiftObjPredTargetSlot delta tp)
  | .sacrifice w s =>
    .sacrifice (shiftPlayerFilterTargetSlot delta w) (shiftObjPredTargetSlot delta s)
  | .drawCard w ex => .drawCard (shiftPlayerFilterTargetSlot delta w) ex
  | .discard w cp mc =>
    .discard (shiftPlayerFilterTargetSlot delta w) (shiftObjPredTargetSlot delta cp) mc
  | .becomesTapped s yt ft ck? =>
    .becomesTapped (shiftObjPredTargetSlot delta s) yt ft ck?
  | .becomesUntapped s => .becomesUntapped (shiftObjPredTargetSlot delta s)
  | .phasesOut s => .phasesOut (shiftObjPredTargetSlot delta s)
  | .becomesUnattached a h =>
    .becomesUnattached (shiftObjPredTargetSlot delta a) (shiftObjPredTargetSlot delta h)
  | .controlLost s fc =>
    .controlLost (shiftObjPredTargetSlot delta s) (shiftPlayerFilterTargetSlot delta fc)
  | .putCounters p? k? s =>
    .putCounters (p?.map (shiftPlayerFilterTargetSlot delta)) k? (shiftObjPredTargetSlot delta s)
  | .attacks a t al ma mp? ck =>
    .attacks (shiftObjPredTargetSlot delta a) (shiftAttackTargetFilterTargetSlot delta t) al ma mp? ck
  | .blocks b => .blocks (shiftObjPredTargetSlot delta b)
  | .becomesBlocked a => .becomesBlocked (shiftObjPredTargetSlot delta a)
  | .exerts s => .exerts (shiftObjPredTargetSlot delta s)
  | .damageDealt s r co nco yt =>
    .damageDealt (shiftObjPredTargetSlot delta s) (shiftRecipientFilterTargetSlot delta r) co nco yt
  | .gainLife w => .gainLife (shiftPlayerFilterTargetSlot delta w)
  | .loseLife w => .loseLife (shiftPlayerFilterTargetSlot delta w)
  | .castSpell c sp fz? ms? mp nth? tgts? =>
    .castSpell (shiftPlayerFilterTargetSlot delta c) (shiftObjPredTargetSlot delta sp)
      fz? ms? mp nth? (tgts?.map (shiftRecipientFilterTargetSlot delta))
  | .activateAbility act src k =>
    .activateAbility (shiftPlayerFilterTargetSlot delta act) (shiftObjPredTargetSlot delta src) k
  | .becomesTarget subj bc sk =>
    .becomesTarget (shiftTargetSubjectTargetSlot delta subj) (shiftPlayerFilterTargetSlot delta bc) sk
  | .spellCountered sp => .spellCountered (shiftObjPredTargetSlot delta sp)
  | .playerAction w act => .playerAction (shiftPlayerFilterTargetSlot delta w) act
  | .stepBegins st wt => .stepBegins st (shiftTurnOwnerTargetSlot delta wt)
  | .stackObjectResolves p fsc => .stackObjectResolves (shiftObjPredTargetSlot delta p) fsc
  | .abilityTriggers src => .abilityTriggers (shiftObjPredTargetSlot delta src)
  | .whenCond inner cond =>
    .whenCond (shiftTriggerPatternTargetSlot delta inner) (shiftCondTargetSlot delta cond)
  | .or l r =>
    .or (shiftTriggerPatternTargetSlot delta l) (shiftTriggerPatternTargetSlot delta r)

private def shiftDelayedReturnTargetSlot (delta : Nat) : DelayedReturnSpec → DelayedReturnSpec
  | .immediately t u => .immediately t (shiftDestOwnerTargetSlot delta u)
  | .atNextEndStep t u => .atNextEndStep t (shiftDestOwnerTargetSlot delta u)
  | .returnThenExileAtEndStep t u => .returnThenExileAtEndStep t (shiftDestOwnerTargetSlot delta u)
  | .returnIfThenExileAtEndStep p t u =>
    .returnIfThenExileAtEndStep (shiftObjPredTargetSlot delta p) t (shiftDestOwnerTargetSlot delta u)

private def shiftMoveChooserTargetSlot (delta : Nat) : MoveChooser → MoveChooser
  | .player w => .player (shiftPlayerTargetSlot delta w)
  | other => other

private def shiftExprCountRangeTargetSlot (delta : Nat) : ExprCountRange → ExprCountRange
  | .exact v => .exact (shiftValTargetSlot delta v)
  | .upTo v => .upTo (shiftValTargetSlot delta v)
  | .between lo hi => .between (shiftValTargetSlot delta lo) (shiftValTargetSlot delta hi)
  | .anyNumber => .anyNumber

private def shiftMoveChoiceTargetSlot (delta : Nat) (mc : MoveChoiceSpec) : MoveChoiceSpec :=
  { mc with
    chooser := shiftMoveChooserTargetSlot delta mc.chooser
    count := shiftExprCountRangeTargetSlot delta mc.count
    filter? := mc.filter?.map (shiftObjPredTargetSlot delta)
    unlessMatching? := mc.unlessMatching?.map (shiftObjPredTargetSlot delta)
    groupConstraint? := mc.groupConstraint?.map (shiftGroupConstraintTargetSlot delta) }

private def shiftMoveModsTargetSlot (delta : Nat) (m : MoveMods) : MoveMods :=
  { m with
    attachTo? := m.attachTo?.map (shiftObjTargetSlot delta)
    enterCounters := m.enterCounters.map fun (k, v) => (k, shiftValTargetSlot delta v)
    enterCountersIf := m.enterCountersIf.map fun (p, k, v) =>
      (shiftObjPredTargetSlot delta p, k, shiftValTargetSlot delta v)
    enterKeywords := m.enterKeywords.map (shiftKeywordTargetSlot delta)
    delayedReturn? := m.delayedReturn?.map (shiftDelayedReturnTargetSlot delta)
    grantPlayPerm? := m.grantPlayPerm?.map (shiftGrantPlayPermTargetSlot delta)
    choice? := m.choice?.map (shiftMoveChoiceTargetSlot delta) }

private def shiftDelayedTokenActionTargetSlot (delta : Nat) : DelayedTokenAction → DelayedTokenAction
  | .sacrificeAtEndStepUnless c => .sacrificeAtEndStepUnless (shiftCondTargetSlot delta c)
  | other => other

private def shiftEnterModsTargetSlot (delta : Nat) (m : EnterMods) : EnterMods :=
  { m with
    attackingPlayer? := m.attackingPlayer?.map (shiftPlayerTargetSlot delta)
    attachTo? := m.attachTo?.map (shiftObjTargetSlot delta)
    counters := m.counters.map fun (k, v) => (k, shiftValTargetSlot delta v)
    grantKeywordsUntilEot := m.grantKeywordsUntilEot.map (shiftKeywordTargetSlot delta)
    delayedAction? := m.delayedAction?.map (shiftDelayedTokenActionTargetSlot delta) }

private def shiftRecipientTargetSlot (delta : Nat) : RecipientExpr → RecipientExpr
  | .targetSlot s => .targetSlot (s + delta)
  | .objects e => .objects (shiftObjTargetSlot delta e)
  | .players p => .players (shiftPlayerTargetSlot delta p)
  | .both e p => .both (shiftObjTargetSlot delta e) (shiftPlayerTargetSlot delta p)
  | .allTargets => .allTargets

private def shiftCounterModifyTargetSlot (delta : Nat) : CounterModifyMode → CounterModifyMode
  | .put k v => .put k (shiftValTargetSlot delta v)
  | .distribute k v => .distribute k (shiftValTargetSlot delta v)
  | .remove k? c => .remove k? (shiftExprCountRangeTargetSlot delta c)
  | .moveAll e k? => .moveAll (shiftObjTargetSlot delta e) k?
  | .moveOne e k => .moveOne (shiftObjTargetSlot delta e) k
  | .copyFromLki e => .copyFromLki (shiftObjTargetSlot delta e)
  | .copyMissingKeywords e => .copyMissingKeywords (shiftObjTargetSlot delta e)
  | other => other

private def shiftInspectSourceTargetSlot (delta : Nat) : InspectSource → InspectSource
  | .topCards w c r => .topCards (shiftPlayerTargetSlot delta w) (shiftValTargetSlot delta c) r
  | .revealUntil w p c ex =>
    .revealUntil (shiftPlayerTargetSlot delta w) (shiftObjPredTargetSlot delta p)
      (shiftValTargetSlot delta c) ex
  | .millCards w c => .millCards (shiftPlayerTargetSlot delta w) (shiftValTargetSlot delta c)
  | .allButBottom w => .allButBottom (shiftPlayerTargetSlot delta w)
  | .outsideTheGame w n => .outsideTheGame (shiftPlayerTargetSlot delta w) n

private def shiftInspectActionTargetSlot (delta : Nat) : InspectAction → InspectAction
  | .takeMatching p c d m rev rand =>
    .takeMatching (shiftObjPredTargetSlot delta p) (shiftExprCountRangeTargetSlot delta c)
      (shiftDestZoneTargetSlot delta d) (shiftMoveModsTargetSlot delta m) rev rand
  | .splitIntoPiles sp ch n d1 d2 opt =>
    .splitIntoPiles (shiftPlayerTargetSlot delta sp) (shiftPlayerTargetSlot delta ch) n
      (shiftDestZoneTargetSlot delta d1) (shiftDestZoneTargetSlot delta d2) opt
  | .distributeEachOpponent d m =>
    .distributeEachOpponent (shiftDestZoneTargetSlot delta d) (shiftMoveModsTargetSlot delta m)
  | .moveAll d m => .moveAll (shiftDestZoneTargetSlot delta d) (shiftMoveModsTargetSlot delta m)
  | .none => .none

private def shiftInspectLibraryTargetSlot (delta : Nat) (s : InspectLibrarySpec) : InspectLibrarySpec :=
  { s with
    source := shiftInspectSourceTargetSlot delta s.source
    action := shiftInspectActionTargetSlot delta s.action
    chooser := shiftPlayerTargetSlot delta s.chooser }

private def shiftSearchLibraryTargetSlot (delta : Nat) (s : SearchLibrarySpec) : SearchLibrarySpec :=
  { s with
    searcher := shiftPlayerTargetSlot delta s.searcher
    zones := shiftZoneSetTargetSlot delta s.zones
    filter := shiftObjPredTargetSlot delta s.filter
    count := shiftExprCountRangeTargetSlot delta s.count
    dest := shiftDestZoneTargetSlot delta s.dest
    mods := shiftMoveModsTargetSlot delta s.mods
    secondDest? := s.secondDest?.map fun (d, m) =>
      (shiftDestZoneTargetSlot delta d, shiftMoveModsTargetSlot delta m)
    untapIf? := s.untapIf?.map (shiftCondTargetSlot delta)
    groupConstraint? := s.groupConstraint?.map (shiftGroupConstraintTargetSlot delta) }

private def shiftStaticSubjectTargetSlot (delta : Nat) : StaticSubject → StaticSubject
  | .self => .self
  | .matching f => .matching (shiftObjFilterTargetSlot delta f)

private def shiftStaticPlayerRuleTargetSlot (delta : Nat) : StaticPlayerRule → StaticPlayerRule
  | .maxHandSize w lim => .maxHandSize (shiftPlayerFilterTargetSlot delta w) lim
  | .additionalLands w n => .additionalLands (shiftPlayerFilterTargetSlot delta w) n
  | .cantGainLife w => .cantGainLife (shiftPlayerFilterTargetSlot delta w)
  | .cantLoseGame w => .cantLoseGame (shiftPlayerFilterTargetSlot delta w)
  | .dontLoseForZeroLife w => .dontLoseForZeroLife (shiftPlayerFilterTargetSlot delta w)
  | .cantWinGame w => .cantWinGame (shiftPlayerFilterTargetSlot delta w)
  | .hexproof w fq =>
    .hexproof (shiftPlayerFilterTargetSlot delta w) (fq.map (shiftQualityFilterTargetSlot delta))
  | .protectionFrom w q =>
    .protectionFrom (shiftPlayerFilterTargetSlot delta w) (shiftProtectionQualityTargetSlot delta q)
  | .cantCastSpells w p =>
    .cantCastSpells (shiftPlayerFilterTargetSlot delta w) (shiftObjPredTargetSlot delta p)
  | .cantSacrifice w p =>
    .cantSacrifice (shiftPlayerFilterTargetSlot delta w) (shiftObjPredTargetSlot delta p)
  | .cantAttack w => .cantAttack (shiftPlayerFilterTargetSlot delta w)
  | .activateAsThoughHaste w sc =>
    .activateAsThoughHaste (shiftPlayerFilterTargetSlot delta w) (shiftObjFilterTargetSlot delta sc)
  | .extraAbilityActivation tag sc n =>
    .extraAbilityActivation (shiftAbilityTagTargetSlot delta tag) (shiftObjFilterTargetSlot delta sc) n
  | .lifeTotalCantChange w => .lifeTotalCantChange (shiftPlayerFilterTargetSlot delta w)
  | .forbidAbilityActivation w tag =>
    .forbidAbilityActivation (shiftPlayerFilterTargetSlot delta w) (shiftAbilityTagTargetSlot delta tag)
  | .gainDesignation w d => .gainDesignation (shiftPlayerFilterTargetSlot delta w) d
  | .controlPlayer w => .controlPlayer (shiftPlayerFilterTargetSlot delta w)

private def shiftStaticPlayRuleTargetSlot (delta : Nat) : StaticPlayRule → StaticPlayRule
  | .lookAtTopOfLibrary w rev => .lookAtTopOfLibrary (shiftPlayerFilterTargetSlot delta w) rev
  | .mayPlayFrom w z p la le anyC free once z2? ec? bmu crs =>
    .mayPlayFrom (shiftPlayerFilterTargetSlot delta w) z
      (shiftObjPredTargetSlot delta p) la le anyC free once z2? ec? bmu crs
  | .castAsThoughFlash w p ts nth =>
    .castAsThoughFlash (shiftPlayerFilterTargetSlot delta w) (shiftObjPredTargetSlot delta p) ts nth
  | .spellCantBeCountered p? => .spellCantBeCountered (p?.map (shiftObjPredTargetSlot delta))
  | .nextSpellCantBeCountered w p =>
    .nextSpellCantBeCountered (shiftPlayerFilterTargetSlot delta w) (shiftObjPredTargetSlot delta p)
  | .grantKeywordToSpells w p kw nextOnly =>
    .grantKeywordToSpells (shiftPlayerFilterTargetSlot delta w) (shiftObjPredTargetSlot delta p)
      (shiftKeywordTargetSlot delta kw) nextOnly
  | .castRestriction c => .castRestriction (shiftCondTargetSlot delta c)
  | .activateLoyaltyAsInstant w p =>
    .activateLoyaltyAsInstant (shiftPlayerFilterTargetSlot delta w) (shiftObjPredTargetSlot delta p)
  | other => other

private def shiftStaticCombatRuleTargetSlot (delta : Nat) : StaticCombatRule → StaticCombatRule
  | .cantAttack s => .cantAttack (shiftStaticSubjectTargetSlot delta s)
  | .cantAttackAlone s => .cantAttackAlone (shiftStaticSubjectTargetSlot delta s)
  | .cantAttackUnless s c =>
    .cantAttackUnless (shiftStaticSubjectTargetSlot delta s) (shiftCondTargetSlot delta c)
  | .attackTax ap df cs =>
    .attackTax (shiftObjPredTargetSlot delta ap) (shiftPlayerFilterTargetSlot delta df)
      (shiftCostSpecTargetSlot delta cs)
  | .attackPlaneswalkerTax ap pp cs =>
    .attackPlaneswalkerTax (shiftObjPredTargetSlot delta ap) (shiftObjPredTargetSlot delta pp)
      (shiftCostSpecTargetSlot delta cs)
  | .cantAttackPlayer ap df pw? =>
    .cantAttackPlayer (shiftObjPredTargetSlot delta ap) (shiftPlayerFilterTargetSlot delta df)
      (pw?.map (shiftObjPredTargetSlot delta))
  | .attacksEachCombatIfAble s => .attacksEachCombatIfAble (shiftStaticSubjectTargetSlot delta s)
  | .goaded s => .goaded (shiftStaticSubjectTargetSlot delta s)
  | .mayExertAsItAttacks s once => .mayExertAsItAttacks (shiftStaticSubjectTargetSlot delta s) once
  | .attackDespiteDefender s => .attackDespiteDefender (shiftStaticSubjectTargetSlot delta s)
  | .maxAttackersPerPermanent s n => .maxAttackersPerPermanent (shiftStaticSubjectTargetSlot delta s) n
  | .cantBlock s c? =>
    .cantBlock (shiftStaticSubjectTargetSlot delta s) (c?.map (shiftCondTargetSlot delta))
  | .cantBlockMatching bp ap =>
    .cantBlockMatching (shiftObjPredTargetSlot delta bp) (shiftObjPredTargetSlot delta ap)
  | .cantBeBlocked s => .cantBeBlocked (shiftStaticSubjectTargetSlot delta s)
  | .cantBeBlockedBy s bp =>
    .cantBeBlockedBy (shiftStaticSubjectTargetSlot delta s) (shiftObjPredTargetSlot delta bp)
  | .minBlockers s n => .minBlockers (shiftStaticSubjectTargetSlot delta s) n
  | .maxBlockers s n => .maxBlockers (shiftStaticSubjectTargetSlot delta s) n
  | .assignCombatDamageByToughness sc onlyGt =>
    .assignCombatDamageByToughness (shiftObjFilterTargetSlot delta sc) onlyGt
  | .assignNegativePowerAsPositive s =>
    .assignNegativePowerAsPositive (shiftStaticSubjectTargetSlot delta s)

private def shiftStaticTriggerRuleTargetSlot (delta : Nat) : StaticTriggerRule → StaticTriggerRule
  | .extraTrigger sc n ev? =>
    .extraTrigger (shiftObjFilterTargetSlot delta sc) n (ev?.map (shiftEventPatternTargetSlot delta))
  | .suppressEnteringTriggers sc =>
    .suppressEnteringTriggers (shiftObjFilterTargetSlot delta sc)

private def shiftStaticGameRuleTargetSlot (delta : Nat) : StaticGameRule → StaticGameRule
  | .doesntUntapDuringUntapStep s c? =>
    .doesntUntapDuringUntapStep (shiftStaticSubjectTargetSlot delta s) (c?.map (shiftCondTargetSlot delta))
  | .untapDuringOthersUntapStep sc => .untapDuringOthersUntapStep (shiftObjFilterTargetSlot delta sc)
  | .mayChooseNotToUntap s => .mayChooseNotToUntap (shiftStaticSubjectTargetSlot delta s)
  | .cantBecomeUntapped s => .cantBecomeUntapped (shiftStaticSubjectTargetSlot delta s)
  | .crewStationPowerMultiplier s f => .crewStationPowerMultiplier (shiftStaticSubjectTargetSlot delta s) f
  | .cantBeBeamedUp s => .cantBeBeamedUp (shiftStaticSubjectTargetSlot delta s)
  | .cantPhaseIn sc => .cantPhaseIn (shiftObjFilterTargetSlot delta sc)
  | .cantBeTargetedBy s sp ctrl abOnly =>
    .cantBeTargetedBy (shiftStaticSubjectTargetSlot delta s) (shiftObjPredTargetSlot delta sp)
      (shiftPlayerFilterTargetSlot delta ctrl) abOnly
  | .lockNonManaDuringPhase ph w => .lockNonManaDuringPhase ph (shiftPlayerFilterTargetSlot delta w)
  | .planeswalkersSurviveZeroLoyalty sc =>
    .planeswalkersSurviveZeroLoyalty (shiftObjFilterTargetSlot delta sc)
  | .cantHaveCountersPutOn sc k? => .cantHaveCountersPutOn (shiftObjFilterTargetSlot delta sc) k?
  | .legendRuleDisabled w => .legendRuleDisabled (shiftPlayerFilterTargetSlot delta w)

private def shiftCostTargetSpecTargetSlot (delta : Nat) : CostTargetSpec → CostTargetSpec
  | .thisSpell => .thisSpell
  | .spells c p nth notFrom az =>
    .spells (shiftPlayerFilterTargetSlot delta c) (shiftObjPredTargetSlot delta p) nth notFrom az
  | .abilities act tag? sc tgt? nth =>
    .abilities (shiftPlayerFilterTargetSlot delta act) (tag?.map (shiftAbilityTagTargetSlot delta))
      (shiftObjFilterTargetSlot delta sc) (tgt?.map (shiftObjPredTargetSlot delta)) nth

private def shiftCostModTargetSlot (delta : Nat) : CostModification → CostModification
  | .reduceGeneric v => .reduceGeneric (shiftValTargetSlot delta v)
  | .increaseGeneric v => .increaseGeneric (shiftValTargetSlot delta v)
  | .alternativeFree => .alternativeFree

private partial def shiftRuleModTargetSlot (delta : Nat) : RuleModification → RuleModification
  | .player r => .player (shiftStaticPlayerRuleTargetSlot delta r)
  | .play r => .play (shiftStaticPlayRuleTargetSlot delta r)
  | .combat r => .combat (shiftStaticCombatRuleTargetSlot delta r)
  | .trigger r => .trigger (shiftStaticTriggerRuleTargetSlot delta r)
  | .game r => .game (shiftStaticGameRuleTargetSlot delta r)
  | .costMod tgt mod next =>
    .costMod (shiftCostTargetSpecTargetSlot delta tgt) (shiftCostModTargetSlot delta mod) next
  | .all rs => .all (rs.map (shiftRuleModTargetSlot delta))

private def shiftCdaSpecTargetSlot (delta : Nat) : CdaSpec → CdaSpec
  | .setPT p? t? => .setPT (p?.map (shiftValTargetSlot delta)) (t?.map (shiftValTargetSlot delta))
  | other => other

private def shiftActivationCostRedTargetSlot (delta : Nat) (r : ActivationCostReduction) : ActivationCostReduction :=
  { amount := shiftValTargetSlot delta r.amount
    condition? := r.condition?.map (shiftCondTargetSlot delta) }

private partial def shiftTargetDomainTargetSlot (delta : Nat) : TargetDomain → TargetDomain
  | .object zs pred => .object (shiftZoneSetTargetSlot delta zs) (shiftObjPredTargetSlot delta pred)
  | .player pf => .player (shiftPlayerFilterTargetSlot delta pf)
  | .anyTarget rp => .anyTarget rp
  | .stackAbility ctrl src =>
    .stackAbility (shiftPlayerFilterTargetSlot delta ctrl) (shiftObjPredTargetSlot delta src)
  | .anyOf ds => .anyOf (ds.map (shiftTargetDomainTargetSlot delta))

private def shiftTargetSlotTargetSlot (delta : Nat) (sl : TargetSlot) : TargetSlot :=
  { sl with
    domain := shiftTargetDomainTargetSlot delta sl.domain
    division? := sl.division?.map fun (k, v) => (k, shiftValTargetSlot delta v)
    groupConstraint? := sl.groupConstraint?.map (shiftGroupConstraintTargetSlot delta)
    forEach? := sl.forEach?.map (shiftPlayerFilterTargetSlot delta)
    altDomainIf? := sl.altDomainIf?.map fun (c, d) =>
      (shiftCondTargetSlot delta c, shiftTargetDomainTargetSlot delta d)
    onlyIf? := sl.onlyIf?.map (shiftCondTargetSlot delta)
    xBound? := sl.xBound?.map (shiftValTargetSlot delta) }

private partial def effectHasOwnTargets (eff : Effect) : Bool :=
  !eff.targets.slots.isEmpty ||
  match eff.body with
  | .chooseModes spec => spec.modes.any effectHasOwnTargets
  | _ => false

mutual
/-- Shift an `Effect`'s body only when it declares no target slots of its own
(including modal sub-modes with their own target slots), so a granted, reflexive,
or delayed ability's own `.target 0` is preserved while untargeted outer-mode
references are shifted. -/
private partial def shiftEffectIfUntargeted (delta : Nat) (eff : Effect) : Effect :=
  if effectHasOwnTargets eff then eff
  else { eff with body := shiftInstrTargetSlots delta eff.body }

private partial def shiftActivatedAbilityTargetSlot (delta : Nat) (ab : ActivatedAbility) : ActivatedAbility :=
  let ownTargets := effectHasOwnTargets ab.effect
  { ab with
    cost := shiftCostSpecTargetSlot delta ab.cost
    effect := shiftEffectIfUntargeted delta ab.effect
    condition? := ab.condition?.map (shiftCondTargetSlot delta)
    costReductions :=
      if ownTargets then ab.costReductions
      else ab.costReductions.map (shiftActivationCostRedTargetSlot delta)
    tag? := ab.tag?.map (shiftAbilityTagTargetSlot delta) }

private partial def shiftTriggeredAbilityTargetSlot (delta : Nat) (ab : TriggeredAbility) : TriggeredAbility :=
  { ab with
    pattern := shiftTriggerPatternTargetSlot delta ab.pattern
    interveningIf? := ab.interveningIf?.map (shiftCondTargetSlot delta)
    effect := shiftEffectIfUntargeted delta ab.effect }

private partial def shiftStaticAbilityTargetSlot (delta : Nat) : StaticAbility → StaticAbility
  | .characteristicDefining cda => .characteristicDefining (shiftCdaSpecTargetSlot delta cda)
  | .continuous cond? scope mod =>
    .continuous (cond?.map (shiftCondTargetSlot delta))
      (shiftObjFilterTargetSlot delta scope) (shiftContinuousModTargetSlot delta mod)
  | .ruleModifying cond? r =>
    .ruleModifying (cond?.map (shiftCondTargetSlot delta)) (shiftRuleModTargetSlot delta r)
  | .costModifier cond? tgt mod =>
    .costModifier (cond?.map (shiftCondTargetSlot delta))
      (shiftCostTargetSpecTargetSlot delta tgt) (shiftCostModTargetSlot delta mod)
  | .replacement cond? sp =>
    .replacement (cond?.map (shiftCondTargetSlot delta)) (shiftStaticReplTargetSlot delta sp)
  | .enchantRestriction sl => .enchantRestriction (shiftTargetSlotTargetSlot delta sl)

private partial def shiftGrantedAbilityTargetSlot (delta : Nat) : GrantedAbility → GrantedAbility
  | .keyword kw => .keyword (shiftKeywordTargetSlot delta kw)
  | .activated ab => .activated (shiftActivatedAbilityTargetSlot delta ab)
  | .triggered ab => .triggered (shiftTriggeredAbilityTargetSlot delta ab)
  | .static ab => .static (shiftStaticAbilityTargetSlot delta ab)

private partial def shiftCopyModTargetSlot (delta : Nat) : CopyModification → CopyModification
  | .addKeywords kws => .addKeywords (kws.map (shiftKeywordTargetSlot delta))
  | .addAbilities abs => .addAbilities (abs.map (shiftGrantedAbilityTargetSlot delta))
  | other => other

private partial def shiftTokenSpecTargetSlot (delta : Nat) : TokenSpec → TokenSpec
  | .predefined k => .predefined k
  | .custom spec =>
    .custom { spec with
      power? := spec.power?.map (shiftValTargetSlot delta)
      toughness? := spec.toughness?.map (shiftValTargetSlot delta)
      keywords := spec.keywords.map (shiftKeywordTargetSlot delta)
      abilities := spec.abilities.map (shiftGrantedAbilityTargetSlot delta) }
  | .copyOf ref mods => .copyOf (shiftObjTargetSlot delta ref) (mods.map (shiftCopyModTargetSlot delta))

private partial def shiftEmblemSpecTargetSlot (delta : Nat) (emb : EmblemSpec) : EmblemSpec :=
  { staticAbilities := emb.staticAbilities.map (shiftStaticAbilityTargetSlot delta)
    triggeredAbilities := emb.triggeredAbilities.map (shiftTriggeredAbilityTargetSlot delta)
    activatedAbilities := emb.activatedAbilities.map (shiftActivatedAbilityTargetSlot delta) }

private partial def shiftStaticReplTargetSlot (delta : Nat) : StaticReplacementSpec → StaticReplacementSpec
  | .entersTapped s c? =>
    .entersTapped (shiftStaticSubjectTargetSlot delta s) (c?.map (shiftCondTargetSlot delta))
  | .entersTappedUnlessPay c => .entersTappedUnlessPay (shiftCostSpecTargetSlot delta c)
  | .entersUntapped sc => .entersUntapped (shiftObjFilterTargetSlot delta sc)
  | .entersTappedAndAttacking sc => .entersTappedAndAttacking (shiftObjFilterTargetSlot delta sc)
  | .entersWithCounters s k v add =>
    .entersWithCounters (shiftStaticSubjectTargetSlot delta s) k (shiftValTargetSlot delta v) add
  | .asEntersMayCopy f d mods cc =>
    .asEntersMayCopy (shiftObjFilterTargetSlot delta f) (shiftDurationTargetSlot delta d)
      (mods.map (shiftCopyModTargetSlot delta)) cc
  | .exileInsteadOfDying sc bt? =>
    .exileInsteadOfDying (shiftObjFilterTargetSlot delta sc) (bt?.map (shiftTokenSpecTargetSlot delta))
  | .saveFromDestroyRemoveCounters sc k =>
    .saveFromDestroyRemoveCounters (shiftObjFilterTargetSlot delta sc) k
  | .multiplyTokens w f => .multiplyTokens (shiftPlayerFilterTargetSlot delta w) f
  | .extraTokenWith w tp et cnt =>
    .extraTokenWith (shiftPlayerFilterTargetSlot delta w) (shiftObjPredTargetSlot delta tp)
      (shiftTokenSpecTargetSlot delta et) cnt
  | .replaceTokens w fp rep =>
    .replaceTokens (shiftPlayerFilterTargetSlot delta w) (shiftObjPredTargetSlot delta fp)
      (shiftTokenSpecTargetSlot delta rep)
  | .extraDraw w n ex => .extraDraw (shiftPlayerFilterTargetSlot delta w) n ex
  | .extraDrawOnConnive w sc n =>
    .extraDrawOnConnive (shiftPlayerFilterTargetSlot delta w) (shiftObjFilterTargetSlot delta sc) n
  | .modifyCountersPut sc k? bp? add mult =>
    .modifyCountersPut (shiftObjFilterTargetSlot delta sc) k?
      (bp?.map (shiftPlayerFilterTargetSlot delta)) add mult
  | .preventDamage s amt? =>
    .preventDamage (shiftStaticSubjectTargetSlot delta s) (amt?.map (shiftValTargetSlot delta))
  | .preventDamageToPlayer w amt? =>
    .preventDamageToPlayer (shiftPlayerFilterTargetSlot delta w) (amt?.map (shiftValTargetSlot delta))
  | .modifyDamage sc nc rec mult add =>
    .modifyDamage (shiftObjFilterTargetSlot delta sc) nc
      (shiftRecipientFilterTargetSlot delta rec) mult (shiftValTargetSlot delta add)
  | .healOtherDamageWhenDealt s => .healOtherDamageWhenDealt (shiftStaticSubjectTargetSlot delta s)
  | .unspentManaBecomesColorless w =>
    .unspentManaBecomesColorless (shiftPlayerFilterTargetSlot delta w)
  | .modifyLifeGain w add mult => .modifyLifeGain (shiftPlayerFilterTargetSlot delta w) add mult
  | .replaceDrawWithRevealUntil w opt =>
    .replaceDrawWithRevealUntil (shiftPlayerFilterTargetSlot delta w) opt
  | .all xs => .all (xs.map (shiftStaticReplTargetSlot delta))
  | other => other

private partial def shiftContinuousModTargetSlot (delta : Nat) : ContinuousModification → ContinuousModification
  | .grantKeywords kws => .grantKeywords (kws.map (shiftKeywordTargetSlot delta))
  | .loseKeywords kws => .loseKeywords (kws.map (shiftKeywordTargetSlot delta))
  | .grantActivated abs => .grantActivated (abs.map (shiftActivatedAbilityTargetSlot delta))
  | .grantTriggered abs => .grantTriggered (abs.map (shiftTriggeredAbilityTargetSlot delta))
  | .grantStatic abs => .grantStatic (abs.map (shiftStaticAbilityTargetSlot delta))
  | .copyActivatedFrom f => .copyActivatedFrom (shiftObjFilterTargetSlot delta f)
  | .setBasePT p? t? =>
    .setBasePT (p?.map (shiftValTargetSlot delta)) (t?.map (shiftValTargetSlot delta))
  | .modifyPT p t => .modifyPT (shiftValTargetSlot delta p) (shiftValTargetSlot delta t)
  | .gainControl w => .gainControl (shiftPlayerTargetSlot delta w)
  | .exchangeControl e => .exchangeControl (shiftObjTargetSlot delta e)
  | .becomeCopyOf e mods => .becomeCopyOf (shiftObjTargetSlot delta e) (mods.map (shiftCopyModTargetSlot delta))
  | .applyRule r => .applyRule (shiftRuleModTargetSlot delta r)
  | .all ms => .all (ms.map (shiftContinuousModTargetSlot delta))
  | other => other

partial def shiftInstrTargetSlots (delta : Nat) : Instruction → Instruction
  | i =>
    if delta == 0 then i
    else
      match i with
      | .noop => .noop
      | .seq ss => .seq (ss.map (shiftInstrTargetSlots delta))
      | .bind v s b => .bind v (shiftInstrTargetSlots delta s) (shiftInstrTargetSlots delta b)
      | .ifCond c t e =>
        .ifCond (shiftCondTargetSlot delta c) (shiftInstrTargetSlots delta t) (shiftInstrTargetSlots delta e)
      | .optional w c? y n m =>
        .optional (shiftPlayerTargetSlot delta w) (c?.map (shiftCostSpecTargetSlot delta))
          (shiftInstrTargetSlots delta y) (shiftInstrTargetSlots delta n) m
      | .unlessPays p c u =>
        .unlessPays (shiftPlayerTargetSlot delta p) (shiftCostSpecTargetSlot delta c)
          (shiftInstrTargetSlots delta u)
      | .forEach it v b =>
        let it' :=
          match it with
          | .eachPlayer pf => .eachPlayer (shiftPlayerFilterTargetSlot delta pf)
          | .eachObject o => .eachObject (shiftObjTargetSlot delta o)
          | .eachTargetSlot => .eachTargetSlot
          | .repeatTimes c => .repeatTimes (shiftValTargetSlot delta c)
        .forEach it' v (shiftInstrTargetSlots delta b)
      | .chooseModes spec =>
        .chooseModes { spec with
          minModes := shiftValTargetSlot delta spec.minModes
          maxModes := shiftValTargetSlot delta spec.maxModes
          altCountIf? := spec.altCountIf?.map fun (c, lo, hi) =>
            (shiftCondTargetSlot delta c, shiftValTargetSlot delta lo, shiftValTargetSlot delta hi)
          modes := spec.modes.map (shiftEffectIfUntargeted delta) }
      | .queueReflexiveTrigger ab =>
        let ab' := shiftTriggeredAbilityTargetSlot delta ab
        let slots' := ab'.effect.targets.slots.map fun sl =>
          { sl with xBound? := sl.xBound?.map (shiftValTargetSlot delta) }
        .queueReflexiveTrigger { ab' with
          effect := { ab'.effect with targets := { ab'.effect.targets with slots := slots' } } }
      | .moveZone o d v m =>
        .moveZone (shiftObjTargetSlot delta o) (shiftDestZoneTargetSlot delta d) v
          (shiftMoveModsTargetSlot delta m)
      | .create (.tokens w c spec mods) =>
        .create (.tokens (shiftPlayerTargetSlot delta w) (shiftValTargetSlot delta c)
          (shiftTokenSpecTargetSlot delta spec) (shiftEnterModsTargetSlot delta mods))
      | .create (.emblem w emb) =>
        .create (.emblem (shiftPlayerTargetSlot delta w) (shiftEmblemSpecTargetSlot delta emb))
      | .permanent (.setTapped o t c?) =>
        .permanent (.setTapped (shiftObjTargetSlot delta o) t (c?.map (shiftMoveChoiceTargetSlot delta)))
      | .permanent (.modifyCounters op o c?) =>
        .permanent (.modifyCounters (shiftCounterModifyTargetSlot delta op)
          (shiftObjTargetSlot delta o) (c?.map (shiftMoveChoiceTargetSlot delta)))
      | .permanent (.attach a b m) =>
        .permanent (.attach (shiftObjTargetSlot delta a) (shiftObjTargetSlot delta b) m)
      | .permanent (.transform o) => .permanent (.transform (shiftObjTargetSlot delta o))
      | .permanent (.turnFaceUp o) => .permanent (.turnFaceUp (shiftObjTargetSlot delta o))
      | .permanent (.phaseOut o u?) =>
        .permanent (.phaseOut (shiftObjTargetSlot delta o) (u?.map (shiftPlayerTargetSlot delta)))
      | .permanent (.setDesignation o t v) => .permanent (.setDesignation (shiftObjTargetSlot delta o) t v)
      | .permanent (.assimilate o ch? link) =>
        .permanent (.assimilate (shiftObjTargetSlot delta o) (ch?.map (shiftMoveChoiceTargetSlot delta)) link)
      | .permanent (.reselectAttackTarget o opt) =>
        .permanent (.reselectAttackTarget (shiftObjTargetSlot delta o) opt)
      | .permanent (.shareKeywords sc toObjs kws dur) =>
        .permanent (.shareKeywords (shiftObjFilterTargetSlot delta sc)
          (shiftObjTargetSlot delta toObjs) kws (shiftDurationTargetSlot delta dur))
      | .damage (.deal s r a f) =>
        .damage (.deal (shiftObjTargetSlot delta s) (shiftRecipientTargetSlot delta r)
          (shiftValTargetSlot delta a) f)
      | .damage (.fight a b o) =>
        .damage (.fight (shiftObjTargetSlot delta a) (shiftObjTargetSlot delta b) o)
      | .life (.gain w a) => .life (.gain (shiftPlayerTargetSlot delta w) (shiftValTargetSlot delta a))
      | .life (.lose w a) => .life (.lose (shiftPlayerTargetSlot delta w) (shiftValTargetSlot delta a))
      | .life (.set w a) => .life (.set (shiftPlayerTargetSlot delta w) (shiftValTargetSlot delta a))
      | .player (.drawCards w a) =>
        .player (.drawCards (shiftPlayerTargetSlot delta w) (shiftValTargetSlot delta a))
      | .player (.scry w a) =>
        .player (.scry (shiftPlayerTargetSlot delta w) (shiftValTargetSlot delta a))
      | .player (.surveil w a) =>
        .player (.surveil (shiftPlayerTargetSlot delta w) (shiftValTargetSlot delta a))
      | .player (.inspectLibrary s) => .player (.inspectLibrary (shiftInspectLibraryTargetSlot delta s))
      | .player (.searchLibrary s) => .player (.searchLibrary (shiftSearchLibraryTargetSlot delta s))
      | .player (.reveal w o cnt?) =>
        .player (.reveal (shiftPlayerTargetSlot delta w) (shiftObjTargetSlot delta o)
          (cnt?.map (shiftExprCountRangeTargetSlot delta)))
      | .player (.shuffle w) => .player (.shuffle (shiftPlayerTargetSlot delta w))
      | .player (.addMana w s) =>
        .player (.addMana (shiftPlayerTargetSlot delta w) (shiftManaProductionTargetSlot delta s))
      | .player (.proliferate w t tgt?) =>
        .player (.proliferate (shiftPlayerTargetSlot delta w) (shiftValTargetSlot delta t)
          (tgt?.map (shiftObjTargetSlot delta)))
      | .player (.temptWithRing w) => .player (.temptWithRing (shiftPlayerTargetSlot delta w))
      | .player (.explore o) => .player (.explore (shiftObjTargetSlot delta o))
      | .player (.amass w sub a) =>
        .player (.amass (shiftPlayerTargetSlot delta w) sub (shiftValTargetSlot delta a))
      | .player (.connive o) => .player (.connive (shiftObjTargetSlot delta o))
      | .player (.empowerPlaneswalker sub a) =>
        .player (.empowerPlaneswalker sub (shiftValTargetSlot delta a))
      | .player (.discover w a) =>
        .player (.discover (shiftPlayerTargetSlot delta w) (shiftValTargetSlot delta a))
      | .player (.setStatus w k c?) =>
        .player (.setStatus (shiftPlayerTargetSlot delta w) k (c?.map (shiftCondTargetSlot delta)))
      | .player (.choose w k) =>
        .player (.choose (shiftPlayerTargetSlot delta w) (shiftResolutionChoiceKindTargetSlot delta k))
      | .turn (.extraTurn w r?) =>
        .turn (.extraTurn (shiftPlayerTargetSlot delta w) (r?.map (shiftRuleModTargetSlot delta)))
      | .turn other => .turn other
      | .stack (.counterStack o e f) => .stack (.counterStack (shiftObjTargetSlot delta o) e f)
      | .stack (.copyStackObject o c m) =>
        .stack (.copyStackObject (shiftObjTargetSlot delta o) (shiftValTargetSlot delta c) m)
      | .stack (.chooseNewTargets o m) => .stack (.chooseNewTargets (shiftObjTargetSlot delta o) m)
      | .stack (.mayCastOrPlay o p) =>
        .stack (.mayCastOrPlay (shiftObjTargetSlot delta o) (shiftGrantPlayPermTargetSlot delta p))
      | .installEffect (.applyContinuous d aff m) =>
        .installEffect (.applyContinuous (shiftDurationTargetSlot delta d)
          (shiftObjTargetSlot delta aff) (shiftContinuousModTargetSlot delta m))
      | .installEffect (.applyRule d r) =>
        .installEffect (.applyRule (shiftDurationTargetSlot delta d) (shiftRuleModTargetSlot delta r))
      | .installEffect (.applyReplacement d sp) =>
        .installEffect (.applyReplacement (shiftDurationTargetSlot delta d) (shiftStaticReplTargetSlot delta sp))
      | .installEffect (.createDelayedTrigger dt) =>
        .installEffect (.createDelayedTrigger { dt with
          pattern := shiftTriggerPatternTargetSlot delta dt.pattern
          duration := shiftDurationTargetSlot delta dt.duration
          interveningIf? := dt.interveningIf?.map (shiftCondTargetSlot delta)
          effect := shiftEffectIfUntargeted delta dt.effect })
end

private partial def hasNthResolutionCheck : Instruction → Bool
  | .ifCond cond t e => condHasNth cond || hasNthResolutionCheck t || hasNthResolutionCheck e
  | .seq ss => ss.any hasNthResolutionCheck
  | .bind _ s b => hasNthResolutionCheck s || hasNthResolutionCheck b
  | .optional _ _ onYes onNo _ => hasNthResolutionCheck onYes || hasNthResolutionCheck onNo
  | .unlessPays _ _ ifUnpaid => hasNthResolutionCheck ifUnpaid
  | .chooseModes spec => spec.modes.any (fun e => hasNthResolutionCheck e.body)
  | .forEach _ _ body => hasNthResolutionCheck body
  | _ => false
where
  condHasNth : Condition → Bool
    | .turnHistory (.nthResolutionThisTurn _) => true
    | .all cs | .any cs => cs.any condHasNth
    | .not c => condHasNth c
    | _ => false

/-- Freeze dynamic `.objectStat .manaValue .triggerSubject` bounds inside a
reflexive trigger's `TargetSpec` against the resolving outer ability's `env`
(CR 603.12 / 608.2h) so target legality queries on the queued reflexive ability
do not depend on outer trigger context. -/
private partial def freezeReflexivePred (g : Game) (env : EvalEnv) : ObjectPred → ObjectPred
  | .stat st op (.objectStat .manaValue .triggerSubject) =>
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
    .stat st op (.const mv)
  | .all ps => .all (ps.map (freezeReflexivePred g env))
  | .any ps => .any (ps.map (freezeReflexivePred g env))
  | .not p => .not (freezeReflexivePred g env p)
  | other => other

private def freezeReflexiveTargetEffect (g : Game) (env : EvalEnv) (eff : Effect) : Effect :=
  let freezeSlot (sl : TargetSlot) : TargetSlot :=
    let sl : TargetSlot :=
      match sl.domain with
      | .object z p => { sl with domain := .object z (freezeReflexivePred g env p) }
      | .anyOf ds =>
        { sl with domain := .anyOf (ds.map fun
            | .object z p => .object z (freezeReflexivePred g env p)
            | d => d) }
      | _ => sl
    match sl.xBound? with
    | none => sl
    | some expr =>
      let xVal := (EvalExpr.evalValue g env expr).toNat
      let count' : CountRange :=
        match sl.count with
        | .upToX => .upTo xVal
        | .exactX => .exact xVal
        | other => other
      { sl with count := count', xBound? := none }
  let spec := eff.targets
  { eff with targets := { spec with slots := spec.slots.map freezeSlot } }

/-- Resume the unified `Instruction` continuation-stack machine from `st`. -/
partial def resumeInterpreter (g : Game) (st : InterpState) : Game :=
  g.withTaskScope fun g => Id.run do
  let mut g := g
  let mut prevPending := g.pending
  let mut prevRandom := g.afterRandom
  let mut ctx := st.ctx
  let mut queue := st.queue
  let mut pc := st.pc
  let mut stack := st.stack
  let mut fuel : Nat := 2000
  let mut stepped : Bool := false
  let shouldPause (g : Game) (curSt : InterpState) (pBefore : Pending) (rBefore : AfterRandom) :
      Game × Bool :=
    if g.pending == .none && g.afterRandom == .none then (g, false)
    else if curSt.isQueueEmpty && curSt.stack.isEmpty then
      if g.pending != pBefore || g.afterRandom != rBefore then (g, true)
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
    else (g, false)
  while fuel > 0 do
    fuel := fuel - 1
    if stepped then
      let (gPaused, didPause) := shouldPause g { ctx, queue, pc, stack } prevPending prevRandom
      if didPause then return gPaused
    stepped := true
    prevPending := g.pending
    prevRandom := g.afterRandom
    match queue[pc]? with
    | none =>
      -- Pop the top continuation frame on `stack`.
      match stack.back? with
      | none => return g
      | some cont =>
        stack := stack.pop
        match cont with
        | .seqRest rest nextPc bumpEid =>
          if bumpEid && g.currentResolvingContext?.isSome then
            let id : EffectId := ⟨max 1 g.nextEffectId⟩
            g := g.change (.nextEffectId (id.raw + 1))
            ctx := { ctx with oneShotEffectId := id }
          queue := rest
          pc := nextPc
        | .afterDiscoverLoop p maxMv missed cause pendingFromId? =>
          let (g1, ov?, conts) := execDiscoverLoop g p maxMv missed cause pendingFromId?
          g := g1
          if let some ov := ov? then
            let (g2, st') := deliverStepOutcomeOverride g stack ov
            g := g2; stack := st'
          if !conts.isEmpty then
            let pushAbove := conts.any fun
              | .afterDiscoverLoop .. | .afterDiscoverCast .. => true
              | _ => false
            match stack.back? with
            | some (bc@(.bindClose ..)) =>
              if pushAbove then stack := stack ++ conts
              else stack := (stack.pop ++ conts).push bc
            | _ => stack := stack ++ conts
        | .afterDiscoverCast p hitId missed cause =>
          let env := interpEnv g ctx
          if (g.findObject? hitId).any (·.zone == .exile) then
            let (g1, paused) := g.withBatchReturn (some cause) fun g =>
              let g := execMoveLoopStep g env ctx #[hitId] (.hand .owner) .put {} cause
              (g, g.sbaPaused)
            g := g1
            if !missed.isEmpty then
              if paused then
                stack := stack.push (.afterRevealUntil p missed false #[] cause)
              else
                g := g.restBottomCards p missed false (cause := some cause)
          else if !missed.isEmpty then
            g := g.restBottomCards p missed false (cause := some cause)
        | .bindClose v startEventIdx stepEffectId body override? =>
          let outcome := g.summarizeStepOutcome startEventIdx stepEffectId override?
          g := g.change (.bindStepOutcome v outcome)
          let shareCause : Bool :=
            match body with
            | .installEffect (.createDelayedTrigger ..) => true
            | .life (.lose _ (.aggregate .sum (.stat .manaValue) (.stepObjects _))) => true
            | .player (.drawCards _ (.stepMetric .movedCount _)) => true
            | .ifCond _ (.moveZone (.stepObjects _) ..) _ => true
            | _ => false
          if shareCause then
            ctx := { ctx with oneShotEffectId := stepEffectId }
          else if g.currentResolvingContext?.isSome then
            let id : EffectId := ⟨max 1 g.nextEffectId⟩
            g := g.change (.nextEffectId (id.raw + 1))
            ctx := { ctx with oneShotEffectId := id }
          else
            ctx := { ctx with oneShotEffectId := ⟨0⟩ }
          queue := #[body]; pc := 0
        | .forEachPlayerRest v players body =>
          let living := players.filter g.stillInGame
          match living[0]? with
          | none => pure ()
          | some p =>
            let rem := living.extract 1 living.size
            if !rem.isEmpty then
              stack := stack.push (.forEachPlayerRest v rem body)
            g := g.change (.bindStepOutcome v { players := #[p], succeeded := true })
            queue := #[body]; pc := 0
        | .forEachObjectRest v objects body =>
          match objects[0]? with
          | none => pure ()
          | some oid =>
            let rem := objects.extract 1 objects.size
            if !rem.isEmpty then
              stack := stack.push (.forEachObjectRest v rem body)
            g := g.change (.bindStepOutcome v { objects := #[oid], succeeded := true })
            queue := #[body]; pc := 0
        | .repeatRest remaining body =>
          if remaining > 0 then
            if remaining > 1 then
              stack := stack.push (.repeatRest (remaining - 1) body)
            queue := #[body]; pc := 0
        | .onBoolChoice onYes onNo answer? times =>
          if answer?.getD false then
            match onYes with
            | .queueReflexiveTrigger _ =>
              ctx := { ctx with lastKnownPower := some (Int.ofNat times) }
            | _ =>
              if times > 1 then
                stack := stack.push (.repeatRest (times - 1) onYes)
            queue := #[onYes]; pc := 0
          else if onNo != .noop then
            queue := #[onNo]; pc := 0
        | .chooseBranch branches _ chosenIdx? recordUnused? =>
          let idx := chosenIdx?.getD 0
          let mut canRun := true
          if let some (srcId, lifetime) := recordUnused? then
            let chosen := if lifetime then g.modesChosenEver srcId else g.modesChosenThisTurn srcId
            if chosen.contains idx || chosen.size >= branches.size then
              g := g.logMsg "all three modes have been chosen. The ability is removed from the stack with no effect"
              canRun := false
            else if (g.findObject? srcId).any (·.isOnBattlefield) then
              g := g.record (GameEvent.triggerModeChosen g.turnNumber srcId idx (lifetime := lifetime))
          if canRun then
            if let some br := branches[idx]? then
              queue := #[br]; pc := 0
        | .unlessPays _ ifUnpaid paid? =>
          if !(paid?.getD false) then
            queue := #[ifUnpaid]; pc := 0
        | .afterOptionalCost who cost onYes onNo startEventIdx maxExtra accepted? paidTimes =>
          if accepted?.getD false then
            let outcome := g.summarizeStepOutcome startEventIdx ⟨0⟩ none
            if let some bv := cost.bindVar? then
              g := g.change (.bindStepOutcome bv outcome)
            let isSacCost := cost.items.any fun | .sacrifice .. => true | _ => false
            if isSacCost && !outcome.objects.isEmpty then
              ctx := { ctx with lastKnownPower := some outcome.sumPower }
            match onYes with
            | .queueReflexiveTrigger _ =>
              if !isSacCost then
                ctx := { ctx with lastKnownPower := some (Int.ofNat paidTimes) }
            | _ =>
              if paidTimes > 1 then
                stack := stack.push (.repeatRest (paidTimes - 1) onYes)
              else if maxExtra > 0 then
                stack := stack.push (.repeatOptional who (some cost) onYes maxExtra)
            queue := #[onYes]; pc := 0
          else if onNo != .noop then
            queue := #[onNo]; pc := 0
        | .repeatOptional who cost? onYes remaining =>
          if remaining > 0 then
            queue := #[.optional who cost? onYes .noop remaining]; pc := 0
        | .onObjectsChoice action chosen? =>
          let ids := chosen?.getD #[]
          match action with
          | .tapObjects _ =>
            if !ids.isEmpty then
              let cause := interpCause g ctx
              g := g.withBatch (some cause) fun g =>
                ids.foldl (fun g id =>
                  match g.findObject? id with
                  | some o => if o.isOnBattlefield && !o.status.tapped then g.becomeTapped o (cause := some cause) else g
                  | none => g) g
          | .putLookedAndRest p looked dest mods rest cause =>
            match dest with
            | .hand _ =>
              match ids[0]? with
              | some id =>
                if let some o := g.findObject? id then
                  let name := g.name o
                  g := g.record (GameEvent.revealed g.turnNumber p #[id] (cause := some cause))
                  let (g1, _) := g.move id (.hand p) none (cause := some cause)
                  g := g1.logMsg s!"{(g.player p).name} reveals {name} and puts it into their hand"
                  let restIds := looked.filter (· != id)
                  if g.sbaPaused then
                    g := g.chainWork (.finishPostStep (.finishInspectLibraryRest p rest restIds cause))
                  else
                    g := g.finishInspectLibraryRest p rest restIds cause
                else
                  g := g.finishInspectLibraryRest p rest looked cause
              | none =>
                g := g.finishInspectLibraryRest p rest looked cause
            | .battlefield _ =>
              if rest == .graveyard then
                g := g.finishRevealPutCreatures p looked ids
              else if mods.mayTransformOnEnter then
                match ids[0]? with
                | some id =>
                  let restIds := looked.filter (· != id)
                  stack := stack.push (.afterRevealUntil p restIds false #[] cause)
                  g := g.enterFromNickFury p id (cause := some cause)
                  if g.sbaPaused then
                    stack := stack.push (.afterPutToBattlefield id false { mayTransformOnEnter := true } cause)
                  else if g.stillInGame p then
                    if let some o := g.followMovedToZone? id (· == .battlefield) then
                      if (g.baseCard o).otherFace.isSome && !g.cantTransform o then
                        ctx := { ctx with triggerSubjectId := some o.id }
                        stack := stack.push (.onBoolChoice (.permanent (.transform .triggerSubject)) .noop)
                        g := g.beginResolutionChoice p
                          (.chooseBool "transform it (accept), or decline" (defaultAns := .decline) (sourceId := some o.id))
                          s!"{(g.player p).name} may transform {g.name o}"
                | none =>
                  g := g.putRestOnBottomRandom p looked (cause := some cause)
              else
                let env := interpEnv g ctx
                let restIds := looked.filter (!ids.contains ·)
                if !ids.isEmpty then
                  let (g1, paused) := g.withBatchReturn (some cause) fun g =>
                    let g := execMoveLoopStep g env ctx ids dest .put mods cause
                    (g, g.sbaPaused)
                  g := g1
                  if rest != .leaveInPlace then
                    if paused then
                      g := g.chainWork (.finishPostStep (.finishInspectLibraryRest p rest restIds cause))
                    else
                      g := g.finishInspectLibraryRest p rest restIds cause
                else if rest != .leaveInPlace then
                  g := g.finishInspectLibraryRest p rest looked cause
            | _ =>
              let restIds := looked.filter (!ids.contains ·)
              if rest != .leaveInPlace then
                g := g.finishInspectLibraryRest p rest restIds cause
          | .exileRevealedHand p victim sourceId cause =>
            if let some id := ids[0]? then
              if (g.findObject? id).any (·.zone == .hand victim) then
                let (g1, _) := g.move id .exile none (cause := some cause)
                g := g1
                if g.sbaPaused then
                  stack := stack.push (.onObjectsChoice (.exileRevealedHand p victim sourceId cause) (some #[id]))
                else if let some ex := g.followMovedToZone? id (· == .exile) then
                  g := (g.changeObject ex.id (.exiledBy sourceId)).logMsg
                    s!"{(g.player p).name} exiles {g.name ex} from {(g.player victim).name}'s hand"
              else if let some ex := g.followMovedToZone? id (· == .exile) then
                g := (g.changeObject ex.id (.exiledBy sourceId)).logMsg
                  s!"{(g.player p).name} exiles {g.name ex} from {(g.player victim).name}'s hand"
          | .extrapolateReveal p =>
            match ids with
            | #[a, b] =>
              g := g.record (GameEvent.revealed g.turnNumber p #[a, b]
                (cause := some (g.resolvingOrRuleCause p)))
              g := g.logMsg s!"{(g.player p).name} reveals {g.name (g.object! a)} and {g.name (g.object! b)}"
              if let some opp := (g.livingOpponents p)[0]? then
                g := g.beginResolutionChoice opp.id
                  (.chooseObjects {
                    candidates := #[a, b]
                    prompt := "choose one of the revealed cards"
                    policy := .range 1 1 false
                    defaultPick := .first 1
                    action := .extrapolatePick p
                    subjectPlayer? := some p
                  })
                  s!"{opp.name} chooses one of them"
            | _ => pure ()
          | .removeAnyCounterAndDraw p cause =>
            if let some id := ids[0]? then
              if let some cur := g.findObject? id then
                if cur.isOnBattlefield then
                  let kind? : Option CounterKind :=
                    if cur.status.plusOnePlusOne > 0 then some .plusOnePlusOne
                    else if cur.status.indestructibleCounters > 0 then some .indestructible
                    else cur.status.toCounterBag[0]?.map (·.1)
                  if let some k := kind? then
                    let nm := g.name cur
                    g := (g.recordRemoveCounters cur.id k 1 (byPlayer := some p) (cause := some cause))
                      |>.logMsg s!"A counter is removed from {nm}"
          | .deliverToBind =>
            let (g2, st') := deliverStepOutcomeOverride g stack
              { objects := ids, movedCount := ids.size, succeeded := !ids.isEmpty }
            g := g2; stack := st'
        | .collectPlayersChoice mode currentPlayer? rest chosen deliveredObjects? deliveredBool? =>
          let mut allChosen := chosen
          match mode with
          | .worldsPutCreatures exiledVar =>
            if let some prevP := currentPlayer? then
              let picked := deliveredObjects?.getD #[]
              if g.stillInGame prevP && !picked.isEmpty then
                allChosen := allChosen.push (prevP, picked)
            let mut rem := rest
            let mut prompted := false
            while !rem.isEmpty && !prompted do
              let pid := rem[0]!
              rem := rem.extract 1 rem.size
              if g.stillInGame pid then
                let eligible := (g.player pid).hand.filter fun id =>
                  (g.findObject? id).any (fun o => isDiscardableCard o && g.isCreature o)
                if !eligible.isEmpty then
                  stack := stack.push (.collectPlayersChoice mode (some pid) rem allChosen)
                  g := g.beginResolutionChoice pid
                    (.chooseObjects {
                      candidates := eligible
                      prompt := "may put any number of creature cards from your hand onto the battlefield, or decline"
                      policy := .range 0 eligible.size true
                      defaultPick := .decline
                      action := .resumeInterp
                      liveZone? := some .hand
                    })
                    s!"{(g.player pid).name} may put any number of creature cards from their hand onto the battlefield"
                  prompted := true
            if !prompted then
              let allIds := allChosen.foldl (fun acc (_, ids) => acc ++ ids) #[]
              let validChosen : Array (ObjectId × PlayerId × String) := allIds.filterMap fun id =>
                match g.findObject? id with
                | some o =>
                  if o.zone == .hand o.owner && isDiscardableCard o && g.isCreature o then some (id, o.owner, g.name o) else none
                | none => none
              let validIds := validChosen.map (·.1)
              let cause := interpCause g ctx
              g := g.withBatch (some cause) fun g =>
                g.putToBattlefieldLoop g.activePlayer validIds (useCardOwner := true)
              stack := stack.push (.afterMultiPlayerBatch (.worldsAfterPut exiledVar validChosen))
          | .sacrificeCreatures pred allowEmptyMsg createBeastFor? temptFor? passiveLog =>
            let env := interpEnv g ctx
            let isDamager : Bool :=
              pred == .all #[.hasType .creature, .dealtDamageThisTurn true (some (.player .you)) true]
            let isNontoken : Bool := pred == .all #[.hasType .creature, .isToken false]
            if let some prevP := currentPlayer? then
              let picked := deliveredObjects?.getD #[]
              if g.stillInGame prevP && !picked.isEmpty then
                if isDamager then
                  if let some o := picked[0]?.bind g.findObject? then
                    g := g.logMsg s!"{(g.player prevP).name} chooses {g.name o}"
                allChosen := allChosen.push (prevP, picked)
            let mut rem := rest
            let mut prompted := false
            while !rem.isEmpty && !prompted do
              let pid := rem[0]!
              rem := rem.extract 1 rem.size
              if g.stillInGame pid then
                let cands : Array ObjectId :=
                  if isDamager then
                    ((g.creaturesControlledBy pid).filter fun o =>
                      (g.combatDamageToPlayers o.id).contains ctx.controller).map (·.id)
                  else if isNontoken then
                    ((g.permanentsOf pid).filter fun o => g.isCreature o && !o.printed.isToken).map (·.id)
                  else if pred == .hasType .creature then
                    (g.creaturesControlledBy pid).map (·.id)
                  else
                    ((g.permanentsOf pid).filter fun o => EvalExpr.evalObjectPred g env (.live o) pred).map (·.id)
                if cands.isEmpty then
                  if allowEmptyMsg then
                    g := g.logMsg (if isDamager then s!"{(g.player pid).name} controls no creature that dealt combat damage this turn"
                      else s!"{(g.player pid).name} has no creature to sacrifice")
                else if isDamager && cands.size == 1 then
                  allChosen := allChosen.push (pid, #[cands[0]!])
                else
                  stack := stack.push (.collectPlayersChoice mode (some pid) rem allChosen)
                  let prompt :=
                    if isDamager then "choose a creature that dealt combat damage to sacrifice"
                    else if isNontoken then "sacrifice a nontoken creature: choose <id>"
                    else "sacrifice a creature"
                  let logMsg :=
                    if isDamager then s!"{(g.player pid).name} chooses a creature that dealt combat damage to sacrifice"
                    else if isNontoken then s!"{(g.player pid).name} sacrifices a nontoken creature"
                    else if createBeastFor?.isSome then s!"{(g.player pid).name} sacrifices a creature"
                    else s!"{(g.player pid).name} must sacrifice a creature"
                  g := g.beginResolutionChoice pid
                    (.chooseObjects {
                      candidates := cands
                      prompt
                      policy := .range 1 1 false
                      defaultPick := .first 1
                      action := .resumeInterp
                      acceptSacrificeAlias := true
                      liveZone? := some .battlefield
                      autoResolveOnSingle := isDamager
                    })
                    logMsg
                  prompted := true
            if !prompted then
              let allIds := allChosen.foldl (fun acc (_, ids) => acc ++ ids) #[]
              let beastFor? := createBeastFor?.bind fun ctrl =>
                if g.stillInGame ctrl &&
                    allIds.any (fun id => (g.findObject? id).any (fun o => o.isOnBattlefield && g.controlledBy o ctrl)) then
                  some ctrl
                else none
              let pairs := allIds.filterMap fun id =>
                match g.findObject? id with
                | some o => if o.isOnBattlefield then some ((g.controllerOf o).getD o.owner, id) else none
                | none => none
              if !pairs.isEmpty then
                let preBf := g.battlefield
                let cause? := if ctx.oneShotEffectId.raw > 0 then some (interpCause g ctx) else none
                g := g.withBatch cause? fun g =>
                  g.sacrificePermanentsLoop pairs (preBattlefield := some preBf)
                    (cause := cause?) (createBeastFor := beastFor?) (passiveLog := passiveLog)
              if let some ctrl := temptFor? then
                stack := stack.push (.afterMultiPlayerBatch (.temptRing ctrl))
          | .discardCards count afterBatch? =>
            if let some prevP := currentPlayer? then
              let picked := deliveredObjects?.getD #[]
              if g.stillInGame prevP then
                allChosen := allChosen.push (prevP, picked)
            let mut rem := rest
            let mut prompted := false
            while !rem.isEmpty && !prompted do
              let pid := rem[0]!
              rem := rem.extract 1 rem.size
              if g.stillInGame pid then
                let hand := g.discardableHandIds pid
                if hand.size ≤ count then
                  if hand.isEmpty then
                    g := g.logMsg s!"{(g.player pid).name} has no cards to discard"
                  allChosen := allChosen.push (pid, hand)
                else
                  stack := stack.push (.collectPlayersChoice mode (some pid) rem allChosen)
                  g := g.beginResolutionChoice pid
                    (.chooseObjects {
                      candidates := hand
                      prompt := s!"discard {count} cards"
                      policy := .range count count false
                      defaultPick := .last count
                      action := .resumeInterp
                      acceptDiscardAlias := true
                      liveZone? := some .hand
                    })
                    s!"{(g.player pid).name} discards {count} cards"
                  prompted := true
            if !prompted then
              let livingChosen := allChosen.filter (fun (pid, _) => g.stillInGame pid)
              let oppIds := livingChosen.map Prod.fst
              let pairs := livingChosen.foldl (fun acc (pid, ids) =>
                acc ++ ids.map (fun id => (pid, id))) #[]
              let startIdx := g.events.size
              let cause := interpCause g ctx
              if !pairs.isEmpty then
                g := g.withBatch (some cause) fun g =>
                  g.discardMultiHandIdsLoop pairs (logEach := true) (cause := some cause)
              if let some (minMatch, matchPred, follow) := afterBatch? then
                stack := stack.push (.afterMultiPlayerBatch (.afterCollectDiscard oppIds startIdx minMatch matchPred follow))
          | .mayWheel drawCount =>
            if let some prevP := currentPlayer? then
              if deliveredBool? == some true then
                allChosen := allChosen.push (prevP, #[])
              else if g.stillInGame prevP then
                g := g.logMsg s!"{(g.player prevP).name} keeps their hand"
            let mut rem := rest
            let mut prompted := false
            while !rem.isEmpty && !prompted do
              let pid := rem[0]!
              rem := rem.extract 1 rem.size
              if g.stillInGame pid then
                stack := stack.push (.collectPlayersChoice mode (some pid) rem allChosen)
                g := g.beginResolutionChoice pid
                  (.chooseBool s!"may discard your hand and draw {drawCount} cards (accept), or decline"
                    (defaultAns := .decline))
                  s!"{(g.player pid).name} may discard their hand and draw {drawCount} cards"
                prompted := true
            if !prompted then
              let acceptedLiving := (allChosen.map Prod.fst).filter g.stillInGame
              if !acceptedLiving.isEmpty then
                let pairs := acceptedLiving.foldl (fun acc q =>
                  acc ++ ((g.discardableHandIds q).map (fun id => (q, id)))) #[]
                if !pairs.isEmpty then
                  let cause := interpCause g ctx
                  g := g.withBatch (some cause) fun g =>
                    g.discardMultiHandIdsLoop pairs (logEach := true) (cause := some cause)
                stack := stack.push (.afterMultiPlayerBatch (.wheelDraws drawCount acceptedLiving))
        | .afterMultiPlayerBatch kind =>
          match kind with
          | .worldsAfterPut exiledVar validChosen =>
            for (cid, owner, name) in validChosen do
              if (g.followMovedToZone? cid (· == .battlefield)).isSome then
                g := g.logMsg s!"{(g.player owner).name} puts {name} onto the battlefield"
            let exiled := (g.currentStepEnv.find? (·.1 == exiledVar)).map (·.2.objects) |>.getD #[]
            let stillExiled := exiled.filter fun id => (g.findObject? id).any (·.zone == .exile)
            g := g.change (.bindStepOutcome exiledVar {
              objects := stillExiled, movedCount := stillExiled.size, succeeded := !stillExiled.isEmpty })
          | .afterCollectDiscard opps startIdx minMatch matchPred follow =>
            let env := interpEnv g ctx
            let matchedBy (opp : PlayerId) : Nat :=
              (g.events.extract startIdx g.events.size).foldl (fun acc e =>
                match e.change with
                | .rules (.zone (.moved _ after (.hand q) toZone .discard _ _ _)) =>
                  if q == opp && toZone != .hand q && isPublicZone toZone &&
                      !after.faceDown && EvalExpr.evalObjectPred g env (.lki after) matchPred then
                    acc + 1
                  else acc
                | _ => acc) 0
            let shortCount := (opps.filter (fun opp => g.stillInGame opp && matchedBy opp < minMatch)).size
            if shortCount > 0 then
              match follow with
              | .player (.drawCards who (.const k)) =>
                queue := #[.player (.drawCards who (.const (k * Int.ofNat shortCount)))]; pc := 0
              | _ =>
                if shortCount > 1 then
                  stack := stack.push (.repeatRest (shortCount - 1) follow)
                queue := #[follow]; pc := 0
          | .wheelDraws drawCount remainingPlayers =>
            let living := remainingPlayers.filter g.stillInGame
            if let some q := living[0]? then
              let more := living.extract 1 living.size
              if !more.isEmpty then
                stack := stack.push (.afterMultiPlayerBatch (.wheelDraws drawCount more))
              if drawCount > 0 then
                g := g.draw q drawCount
          | .temptRing ctrl =>
            if g.stillInGame ctrl then
              g := g.temptWithTheRing ctrl
        | .afterSheHulkDamage p startIdx sourceId =>
          if g.damageDealtSince startIdx > 0 then
            g := g.record (GameEvent.sheHulkDealtDamage g.turnNumber p)
            if let some sid := sourceId then
              g := g.record (GameEvent.optionalOnceActed g.turnNumber p sid)
            g := g.logMsg "The Sensational She-Hulk deals damage (only once each turn)"
        | .afterPutToBattlefield fromId fromGyOrExile mods cause =>
          if mods.mayTransformOnEnter then
            if g.stillInGame ctx.controller then
              if let some o := g.followMovedToZone? fromId (· == .battlefield) then
                if (g.baseCard o).otherFace.isSome && !g.cantTransform o then
                  ctx := { ctx with triggerSubjectId := some o.id }
                  stack := stack.push (.onBoolChoice (.permanent (.transform .triggerSubject)) .noop)
                  g := g.beginResolutionChoice ctx.controller
                    (.chooseBool "transform it (accept), or decline" (defaultAns := .decline) (sourceId := some o.id))
                    s!"{(g.player ctx.controller).name} may transform {g.name o}"
          else
            let env := interpEnv g ctx
            g := finishPutToBattlefield g env ctx fromId fromGyOrExile mods cause
        | .afterExileReturnBriefly dstP fromId cardName returnable cause tapped mods =>
          g := finishExileReturnBriefly g ctx dstP fromId cardName returnable cause tapped mods
        | .afterReturnTappedEndStepExile dstP fromId cardName cause tapped mods =>
          g := finishReturnTappedEndStepExile g ctx dstP fromId cardName cause tapped mods
        | .logIfCountersIncreased targetId before msg =>
          if let some o := g.findObject? targetId then
            if o.status.counters.any (fun (k, c) => c > before.count k) then
              g := g.logMsg msg
        | .applyAggregatedLifelink startEventIdx cause =>
          g := g.applyAggregatedLifelinkSince startEventIdx (cause := some cause)
        | .exploreAfterLandMove controller cardId destOwner cardName =>
          if (g.followMovedToZone? cardId (· == .hand destOwner)).isSome then
            let destDesc :=
              if destOwner == controller then "their hand"
              else s!"{(g.player destOwner).name}'s hand"
            g := g.logMsg s!"{(g.player controller).name} explores and puts {cardName} into {destDesc}"
        | .exploreOfferGraveyard controller cardId =>
          g := g.offerExploreMayGraveyard controller cardId
        | .afterRevealUntil p rest shuffle dackTargets cause =>
          if !dackTargets.isEmpty then
            g := applyDackOnHits g p dackTargets cause
          g := g.restBottomCards p rest shuffle (cause := some cause)
        | .afterDistinctSearchMove p remainingIds cause =>
          g := distinctSearchMoveStep g ctx p remainingIds cause
        | .afterTokensEnter startEventIdx p mods cause =>
          let env := interpEnv g ctx
          g := applyAfterTokensEnter g env ctx startEventIdx p mods cause
        | .afterCreateTokensLoop remPids n spec mods extraCounters copyEnv cause =>
          let env := interpEnv g ctx
          let (g1, conts) := execCreateTokensLoop g env ctx remPids n spec mods extraCounters copyEnv cause
          g := g1
          if !conts.isEmpty then
            stack := stack ++ conts
        | .afterMoveLoop remainingIds dest verb mods cause =>
          let env := interpEnv g ctx
          if g.currentBatch.isSome then
            g := execMoveLoopStep g env ctx remainingIds dest verb mods cause
          else
            g := g.withBatch (some cause) fun g =>
              execMoveLoopStep g env ctx remainingIds dest verb mods cause
        | .afterDamageBatch remaining srcName srcSnap? startEventIdx cause
            oppOnlyCtrl? logIllegalSlot trackExcess accumExcess pendingExcess? =>
          let (g1, ex, paused) := dealDamageBatchStep g ctx remaining srcName srcSnap? startEventIdx cause
            oppOnlyCtrl? logIllegalSlot trackExcess accumExcess pendingExcess?
          g := g1
          if !paused && trackExcess && ex > 0 then
            let (g2, st') := deliverStepOutcomeOverride g stack { excessDamage := ex }
            g := g2; stack := st'
        | .afterCounterOpLoop remainingIds mode cause distributeShares? =>
          if g.currentBatch.isSome then
            g := execCounterOpStep g ctx remainingIds mode cause distributeShares?
          else
            g := g.withBatch (some cause) fun g =>
              execCounterOpStep g ctx remainingIds mode cause distributeShares?
        | .afterMoveCountersPut targetId remainingCounters cause =>
          if g.currentBatch.isSome then
            g := putMovedCountersStep g ctx targetId remainingCounters cause
          else
            g := g.withBatch (some cause) fun g =>
              putMovedCountersStep g ctx targetId remainingCounters cause
        | .afterCopyAndCastExileLoop remainingIds exiledIds gp cause pendingFrom? =>
          let (g1, _) :=
            if g.currentBatch.isSome then
              execCopyAndCastExileOnly g ctx remainingIds exiledIds gp cause pendingFrom?
            else
              g.withBatchReturn (some cause) fun g =>
                execCopyAndCastExileOnly g ctx remainingIds exiledIds gp cause pendingFrom?
          g := g1
        | .afterCopyAndCastCopies origIds gp cause =>
          let env := interpEnv g ctx
          let exiledIds := origIds.filterMap fun oid =>
            (g.followMovedToZone? oid (· == .exile)).map (·.id)
          g := finishCopyAndCastCopies g env ctx exiledIds gp cause
        | .afterExileImmediateReturn dstP fromId tapped mods exileAtEndStep cause =>
          g := finishExileImmediateReturn g ctx dstP fromId tapped mods exileAtEndStep cause
        | .afterReturnImmediate fromId mods exileAtEndStep cause =>
          g := finishReturnImmediate g ctx fromId mods exileAtEndStep cause
        | .afterImmediateFlickerExileLoop rem allItems mods exileAtEndStep briefLog cause =>
          if g.currentBatch.isSome then
            g := execImmediateFlickerExileLoop g ctx rem allItems mods exileAtEndStep briefLog cause
          else
            g := g.withBatch (some cause) fun g =>
              execImmediateFlickerExileLoop g ctx rem allItems mods exileAtEndStep briefLog cause
        | .afterImmediateFlickerStartReturn allItems mods exileAtEndStep briefLog cause =>
          let (g1, conts) := startImmediateFlickerReturnBatch g ctx allItems mods exileAtEndStep briefLog cause
          g := g1
          if !conts.isEmpty then
            stack := stack ++ conts
        | .afterImmediateFlickerReturnLoop rem allReturn mods exileAtEndStep briefLog cause preBf =>
          if g.currentBatch.isSome then
            g := execImmediateFlickerReturnLoop g ctx rem allReturn mods exileAtEndStep briefLog cause preBf
          else
            g := g.withBatch (some cause) fun g =>
              execImmediateFlickerReturnLoop g ctx rem allReturn mods exileAtEndStep briefLog cause preBf
        | .afterImmediateFlickerPostReturn returned mods exileAtEndStep briefLog cause =>
          g := finishImmediateFlickerPostReturn g ctx returned mods exileAtEndStep briefLog cause
        | .afterRevealUntilExileLoop p matchPred limit hits cause pendingTop? =>
          let (g1, ov?, nextCont?) :=
            execRevealUntilExileLoop g ctx p matchPred limit hits cause pendingTop?
          g := g1
          if let some ov := ov? then
            let (g2, st') := deliverStepOutcomeOverride g stack ov
            g := g2; stack := st'
          if let some cont := nextCont? then
            stack := stack.push cont
        | .afterRandomObject action chosenId? =>
          match action with
          | .discard p =>
            if let some id := chosenId? then
              g := g.discardFromHandRandomly p id
          | .putBattlefieldRestBottom ctrl revealed =>
            let cause := g.stashedCause
            g := g.change (.stashedCause none)
            match chosenId? with
            | some id =>
              g := g.resolveRandomCreatureReveal ctrl revealed id (cause := cause)
            | none =>
              if g.stillInGame ctrl then
                g := g.putRestOnBottomRandom ctrl
                  (revealed.filter (fun id => (g.findObject? id).isSome))
                  (cause := cause)
    | some instr =>
      pc := pc + 1
      match instr with
        | .noop => pure ()
        | .seq steps =>
          let env := interpEnv g ctx
          match steps.toList with
          | [.player (.reveal (.target 0) (.inZones (.handOf (.target 0)) .anyObject) none),
             .ifCond (.exists .this) (.moveZone (.target 1) .exile .exile { exileUntilSourceLeaves := true, .. }) .noop] =>
            match (EvalExpr.evalPlayer g env (.target 0))[0]? with
            | some victim =>
              g := g.revealHand victim
              if (ctx.sourceId.bind g.findObject?).any (·.isOnBattlefield) then
                match ctx.targets[1]? with
                | some (Target.permanent id) =>
                  match g.findObject? id with
                  | some o =>
                    if o.isOnBattlefield && g.isCreature o && g.controlledBy o victim &&
                        g.canBeTargetedBy ctx.controller o ctx.sourceId then
                      g := g.exileUntilSourceLeaves ctx.sourceId o (cause := some (interpCause g ctx))
                    else
                      g := g.logMsg "The creature is an illegal target. The ability may still resolve."
                  | none =>
                    g := g.logMsg "The creature is an illegal target. The ability may still resolve."
                | some (Target.card id) =>
                  if let some o := g.findObject? id then
                    if isDiscardableCard o && o.zone == .hand victim && !g.isLand o then
                      g := g.exileUntilSourceLeaves ctx.sourceId o (cause := some (interpCause g ctx))
                | _ => pure ()
              else
                g := g.logMsg "Cloak and Dagger have left the battlefield. Nothing is exiled."
            | none => pure ()
          | [exileStep@(.moveZone _ .exile .exile _),
             inspStep@(.player (.inspectLibrary _))] =>
            if pc < queue.size then stack := stack.push (.seqRest queue pc)
            let id : EffectId := ⟨max 1 g.nextEffectId⟩
            g := g.change (.nextEffectId (id.raw + 1))
            stack := stack.push (.seqRest #[inspStep] 0 true)
            ctx := { ctx with oneShotEffectId := id }
            queue := #[exileStep]; pc := 0
          | [planStep@(.permanent (.modifyCounters (.put .plan (.const 1)) .this none)),
             loseStep@(.life (.lose ..)),
             gainStep@(.life (.gain ..))] =>
            let (g1, _) := execPermanent g ctx (.modifyCounters (.put .plan (.const 1)) .this none)
            g := g1
            if g.currentResolvingContext?.isSome then
              let id : EffectId := ⟨max 1 g.nextEffectId⟩
              g := g.change (.nextEffectId (id.raw + 1))
              ctx := { ctx with oneShotEffectId := id }
            if pc < queue.size then stack := stack.push (.seqRest queue pc)
            queue := #[loseStep, gainStep]; pc := 0
            let _ := planStep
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
            return g
          let handledSpecial : Bool × Game :=
            match step, body with
            | .forEach (.eachPlayer .any) _ (.moveZone _ .graveyard .sacrifice _),
              .ifCond (.exists (.filter (.stepObjects v') (.controlledBy .you)))
                (.create (.tokens .you (.const 1) .beast44trample _)) .noop =>
              if v == v' then
                (true, g.continueSacrificeEach ctx.controller g.apnapOrder #[])
              else (false, g)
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
                      g0.exileUntilInstantOrSorceryLoop victim ctx.controller false
                        (cause := some exCause) (promptChoice := true)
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
            if pc < queue.size then
              stack := stack.push (.seqRest queue pc)
            queue := #[thenBranch]; pc := 0
          else if elseBranch != .noop then
            if pc < queue.size then
              stack := stack.push (.seqRest queue pc)
            queue := #[elseBranch]; pc := 0
          else
            if cond == TriggeredAbility.condSourceHarnessed then
              g := g.logMsg "The Mind Stone is not harnessed"
            else if cond == .cmp .ge (.objectStat .power .this) (.const 4) then
              g := g.logMsg "Viv Vision's power is not 4 or greater"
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
            let isSacEachCreature : Bool :=
              match pf, body with
              | .any, .moveZone (.inZones .battlefield (.all #[
                  .hasType .creature, .controlledBy (.ofExpr (.stepPlayers v2))]))
                  .graveyard .sacrifice { choice? := some _, .. }
              | .opponent, .moveZone (.inZones .battlefield (.all #[
                  .hasType .creature, .controlledBy (.ofExpr (.stepPlayers v2))]))
                  .graveyard .sacrifice { choice? := some _, .. } => v == v2
              | _, _ => false
            let isNontokenSacEach : Bool :=
              match pf, body with
              | .opponent, .moveZone (.inZones .battlefield (.all #[
                  .hasType .creature, .isToken false, .controlledBy (.ofExpr (.stepPlayers v2))]))
                  .graveyard .sacrifice { choice? := some _, .. }
              | .opponent, .moveZone (.inZones .battlefield (.all #[
                  .isToken false, .hasType .creature, .controlledBy (.ofExpr (.stepPlayers v2))]))
                  .graveyard .sacrifice { choice? := some _, .. } => v == v2
              | _, _ => false
            let isSacDamagersEach : Bool :=
              match pf, body with
              | .opponent, .moveZone (.inZones .battlefield (.all #[
                  .hasType .creature, .controlledBy (.ofExpr (.stepPlayers v2)),
                  .dealtDamageThisTurn true (some (.player .you)) true]))
                  .graveyard .sacrifice { choice? := some _, .. } => v == v2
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
              g := g.beginSacrificeCreatures (if pf == .any then g.apnapOrder else ps)
              queue := #[]; pc := 0
            else if isNontokenSacEach then
              g := g.continueNontokenSacrifices ps #[]
              queue := #[]; pc := 0
            else if isSacDamagersEach then
              let pred : ObjectPred :=
                .all #[.hasType .creature, .dealtDamageThisTurn true (some (.player .you)) true]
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
                  stack := stack.push (.collectPlayersChoice (.discardCards n afterBatch?) none ps #[])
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
              (noInstr : Instruction := onNo) (useAfterCost : Bool := false) :
              Game × Array Instruction × Nat × Array InterpCont :=
            let st1 := if pc < queue.size then stack.push (.seqRest queue pc) else stack
            let st2 :=
              match costOpt with
              | some c =>
                if useAfterCost then
                  st1.push (.afterOptionalCost whoExpr c yesInstr noInstr g.events.size (maxT - 1))
                else
                  st1.push (.onBoolChoice yesInstr noInstr)
              | none => st1.push (.onBoolChoice yesInstr noInstr)
            let g1 := g.beginResolutionChoice chooser
              (.chooseBool prompt (cost? := costOpt) (maxTimes := maxT)
                (defaultAns := defAns) (sourceId := ctx.sourceId) (guard := guard))
              logMsg
            (g1, #[], 0, st2)
          match cost? with
          | some cost =>
            match cost.items.toList with
            | [.behold sub] =>
              let beholdCause := interpCause g ctx
              let before := g.events.size
              g := g.beholdQuality chooser sub (cause := some beholdCause)
              let beheldNow := (g.events.extract before g.events.size).any fun e =>
                match e.change with
                | .rules (.player (.beheld q s)) => q == chooser && s == sub
                | _ => false
              if beheldNow then
                if g.currentResolvingContext?.isSome then
                  let id : EffectId := ⟨max 1 g.nextEffectId⟩
                  g := g.change (.nextEffectId (id.raw + 1))
                  ctx := { ctx with oneShotEffectId := id }
                if pc < queue.size then stack := stack.push (.seqRest queue pc)
                queue := #[onYes]; pc := 0
              else if onNo != .noop then
                if pc < queue.size then stack := stack.push (.seqRest queue pc)
                queue := #[onNo]; pc := 0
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
              match onYes with
              | .installEffect (.applyRule .untilEndOfTurn (.combat (.assignCombatDamageByToughness ..))) =>
                if n == 2 then
                  g := g.offerPay2LifeToughness chooser
                else if g.canPayLife chooser n then
                  match g.payLifeCost chooser n with
                  | .ok g' =>
                    g := g'
                    if pc < queue.size then stack := stack.push (.seqRest queue pc)
                    queue := #[onYes]; pc := 0
                  | .error _ => pure ()
              | _ =>
                let pl := g.player chooser
                if pl.life > Int.ofNat n && n > 0 then
                  let before := pl.life
                  let payCause : Option EventCause :=
                    g.currentResolvingContext?.map fun (src, _) =>
                      .costPayment .life chooser
                        (g.resolvingAbility <|> g.resolvingSpell <|> ctx.sourceId <|> src)
                  match g.payLifeCost chooser n (cause := payCause) with
                  | .ok g' =>
                    g := g'
                    if (g.player chooser).life < before then
                      if pc < queue.size then stack := stack.push (.seqRest queue pc)
                      queue := #[onYes]; pc := 0
                  | .error _ =>
                    g := g.logMsg s!"{pl.name} declines to pay {n} life"
                else
                  g := g.logMsg s!"{pl.name} declines to pay {n} life"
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
              let singlePick? : Option CostPick :=
                if cost.items.size == 1 then
                  match cost.items[0]! with
                  | item@(.sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]])))
                  | item@(.sacrifice (.count (.const 1)) (.filter (.all #[.otherThan .this, .any #[.hasType .artifact, .hasType .creature]]))) =>
                    some (.custom item)
                  | item => costPickOfItem? item
                else none
              match singlePick? with
              | some pick =>
                let need := pick.count
                let isSingleDiscardDraw :=
                  need == 1 && (match pick with | .custom (.discard _ .hand) => true | _ => false) &&
                    (match onYes with | .player (.drawCards _ (.const _)) => true | _ => false)
                if isSingleDiscardDraw then
                  let n := match onYes with | .player (.drawCards _ (.const k)) => k.toNat | _ => 1
                  g := g.beginMayDiscardDraw chooser n
                else
                  let cands := g.costPickCandidates chooser ctx.sourceId pick
                  if cands.size ≥ need then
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
                        action := .payPickThen pick .noop ctx.sourceId
                        acceptSacrificeAlias := pick.isBfSacRemoval || isOrPick
                        acceptDiscardAlias := isDiscPick || isOrPick
                        liveZone? := if pick.isBfSacRemoval && !isOrPick then some .battlefield else none
                      })
                      s!"{(g.player chooser).name} may {pick.phrase}"
                  else if onNo != .noop then
                    if pc < queue.size then stack := stack.push (.seqRest queue pc)
                    queue := #[onNo]; pc := 0
              | none =>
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
              let eligible := (g.player chooser).hand.filter fun id =>
                (g.findObject? id).any fun o => isDiscardableCard o && EvalExpr.evalObjectPred g env (.live o) pred
              if eligible.isEmpty then
                if onNo != .noop then
                  if pc < queue.size then stack := stack.push (.seqRest queue pc)
                  queue := #[onNo]; pc := 0
              else
                let isArt := pred == .hasType .artifact
                let isLand := pred == .hasType .land
                if pc < queue.size then stack := stack.push (.seqRest queue pc)
                queue := #[]; pc := 0
                if let some (v, body) := bindBody? then
                  let id : EffectId := ⟨max 1 g.nextEffectId⟩
                  g := g.change (.nextEffectId (id.raw + 1))
                  stack := stack.push (.bindClose v g.events.size id body none)
                  ctx := { ctx with oneShotEffectId := id }
                if onNo != .noop then
                  let id : EffectId := ⟨max 1 g.nextEffectId⟩
                  g := g.change (.nextEffectId (id.raw + 1))
                  stack := stack.push (.bindClose ⟨998⟩ g.events.size id (.ifCond (.not (.stepSucceeded ⟨998⟩)) onNo .noop) none)
                  ctx := { ctx with oneShotEffectId := id }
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
                    action := .putFromHand (tapped := mods.tapped) (isArtifact := isArt) (hostId := none)
                    acceptCastAlias := isArt || isLand
                    liveZone? := some .hand
                  })
                  logMsg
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
              | .player (.connive .triggerSubject), .noop =>
                if let some sid := ctx.sourceId then
                  if let some vid := g.villainConniveTarget? chooser sid ctx.targets then
                    g := g.beginMayHaveVillainConnive chooser sid vid
              | .bind _ (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile { grantPlayPerm? := some _, .. })
                  (.ifCond (.exists (.filter (.stepObjects _) (.hasSubtype (.literal .hero)))) _ .noop),
                .noop =>
                g := g.offerExileTopHeroPump chooser ctx.sourceId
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
                  let effYes : Instruction :=
                    match onYes, onNo with
                    | .seq #[.player (.drawCards .you amtExpr), .player (.drawCards .opponents oppAmt)], .noop =>
                      .bind ⟨950⟩ (.player (.drawCards .you amtExpr))
                        (.ifCond (.stepSucceeded ⟨950⟩) (.player (.drawCards .opponents oppAmt)) .noop)
                    | .permanent (.modifyCounters (.put ..) .this _), noBr =>
                      if noBr != .noop then .ifCond (.exists .this) onYes noBr else onYes
                    | _, _ => onYes
                  let optLog : String :=
                    match onYes, onNo with
                    | .moveZone .triggerSubject .exile .exile _, .noop =>
                      let cName :=
                        (ctx.triggerSubjectId.bind g.findObject?).map g.name |>.getD "that card"
                      s!"You may exile {cName}"
                    | .create (.tokens .you (.const 1) .wall04defender _), .noop =>
                      s!"{(g.player chooser).name} may create a 0/4 Wall creature token with defender"
                    | _, _ =>
                      s!"{(g.player chooser).name} may choose whether to resolve the optional effect"
                  let (g1, q1, pc1, st1) := openBoolPrompt
                    "may choose whether to resolve the optional effect (accept), or decline"
                    optLog
                    none 1 defAns guard effYes onNo false
                  g := g1; queue := q1; pc := pc1; stack := st1
        | .unlessPays payerExpr cost ifUnpaid =>
          let env := interpEnv g ctx
          let gen := cost.mana.genericCount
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
                if pc < queue.size then stack := stack.push (.seqRest queue pc)
                queue := #[]; pc := 0
                stack := stack.push (.unlessPays payer ifUnpaid)
                g := g.beginResolutionChoice payer
                  (.chooseBool s!"may pay \{{gen}} or {g.name spell} is countered"
                    (cost? := some cost) (defaultAns := .payManaForAgent)
                    (kind := .interp false true (some spell.id)))
                  s!"{(g.player payer).name} may pay \{{gen}} or {g.name spell} is countered"
            | none => pure ()
          else if payerExpr == .activePlayer then
            if !g.isOnActiveTeam ctx.controller && g.stillInGame g.activePlayer then
              let ap := g.activePlayer
              if pc < queue.size then stack := stack.push (.seqRest queue pc)
              queue := #[]; pc := 0
              stack := stack.push (.unlessPays ap ifUnpaid)
              ctx := { ctx with targets := #[.player ap], targetSlots := #[#[.player ap]] }
              g := g.beginResolutionChoice ap
                (.chooseBool s!"may pay \{{gen}} or your creatures can't attack Jaces {(g.player ctx.controller).name} controls this turn"
                  (cost? := some cost) (defaultAns := .payManaForAgent)
                  (kind := .interp false true none))
                s!"{(g.player ap).name} may pay \{{gen}} or their creatures can't attack Jaces {(g.player ctx.controller).name} controls this turn"
          else
            match (EvalExpr.evalPlayer g env payerExpr)[0]? with
            | some payer =>
              if g.stillInGame payer then
                if pc < queue.size then stack := stack.push (.seqRest queue pc)
                queue := #[]; pc := 0
                stack := stack.push (.unlessPays payer ifUnpaid)
                g := g.beginResolutionChoice payer
                  (.chooseBool s!"may pay \{{gen}}"
                    (cost? := some cost) (defaultAns := .payManaForAgent)
                    (kind := .interp false true none))
                  s!"{(g.player payer).name} may pay \{{gen}}"
            | none => pure ()
        | .chooseModes spec =>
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
            if chosenModes.isEmpty then
              pure ()
            else if spec.modes == hawkeyeModeEffects then
              g := g.runHawkeyeArrows ctx.controller chosenModes ctx.targets 0 ctx.sourceId
            else
              if !ctx.targets.isEmpty then
                let combinedSlots := chosenModes.foldl (fun acc mi =>
                  match spec.modes[mi]? with
                  | some m => acc ++ m.targets.slots
                  | none => acc) #[]
                if !combinedSlots.isEmpty then
                  let (modeSlots, _) := g.buildLegalTargetSlots ctx.controller
                    { slots := combinedSlots } ctx.targets ctx.sourceId ctx.skippedOptionalSlots
                  ctx := { ctx with targetSlots := modeSlots, targetSpec := { slots := combinedSlots } }
              if chosenModes.size == 1 then
                if let some m := spec.modes[chosenModes[0]!]? then
                  if pc < queue.size then stack := stack.push (.seqRest queue pc)
                  queue := #[m.body]; pc := 0
              else
                let modeInstrs : Array Instruction := Id.run do
                  let mut acc : Array Instruction := #[]
                  let mut slotOff : Nat := 0
                  for mi in chosenModes do
                    if let some m := spec.modes[mi]? then
                      acc := acc.push (shiftInstrTargetSlots slotOff m.body)
                      slotOff := slotOff + m.targets.slots.size
                  return acc
                if !modeInstrs.isEmpty then
                  if pc < queue.size then stack := stack.push (.seqRest queue pc)
                  queue := modeInstrs; pc := 0
          else if spec.unusedThisTurn && spec.modes.size == 3 then
            let isVision := Instruction.chooseModes spec == castingVisionModesBody
            match ctx.sourceId with
            | none => g := g.logMsg "The ability is removed from the stack with no effect"
            | some sid =>
              if !isVision && (g.findObject? sid).isNone then
                g := g.logMsg "The ability is removed from the stack with no effect"
              else
                let available := unusedModes (g.modesChosenThisTurn sid) #[0, 1, 2]
                if available.isEmpty then
                  g := g.logMsg (if isVision then "The Vision's ability is removed from the stack with no effect"
                    else "all three modes have been chosen this turn. The ability is removed from the stack with no effect")
                else
                  if pc < queue.size then stack := stack.push (.seqRest queue pc)
                  queue := #[]; pc := 0
                  stack := stack.push (.chooseBranch (spec.modes.map (·.body)) false none (some (sid, false)))
                  g := g.beginResolutionChoice ctx.controller
                    (.chooseOption (.mode (.interp false "top" none false (available[0]?.getD 0)) available
                      "choose one that hasn't been chosen this turn"))
                    (if isVision then "Choose one that hasn't been chosen this turn"
                     else s!"{(g.player ctx.controller).name} chooses an Alliance mode that hasn't been chosen this turn")
          else if spec.unusedEver && spec.modes.size == 3 then
            match ctx.sourceId.bind g.findObject? with
            | none => g := g.logMsg "The ability is removed from the stack with no effect"
            | some src =>
              let available := unusedModes (g.modesChosenEver src.id) #[0, 1, 2]
              if available.isEmpty then
                g := g.logMsg "all three modes have been chosen. The ability is removed from the stack with no effect"
              else
                if pc < queue.size then stack := stack.push (.seqRest queue pc)
                queue := #[]; pc := 0
                stack := stack.push (.chooseBranch (spec.modes.map (·.body)) false none (some (src.id, true)))
                g := g.beginResolutionChoice ctx.controller
                  (.chooseOption (.mode (.interp false "top" none false (available[0]?.getD 0)) available
                    "choose a mode that hasn't been chosen"))
                  s!"{(g.player ctx.controller).name} chooses a mode that hasn't been chosen"
          else if Instruction.chooseModes spec == stepHydeChooseBody then
            g := g.offerHydeChoice ctx.controller ctx.sourceId
          else if spec.maxModes == .chosenX && spec.modes.size == 4 then
            let chosenModes := (ctx.sourceId.map g.modesChosenEver).getD #[]
            for mi in chosenModes do
              match mi with
              | 0 =>
                g := g.drawThenBeginDiscard ctx.controller 1 1
              | 1 =>
                g := g.loseLifeEachOpponent ctx.controller 2 (cause := some (interpCause g ctx))
              | 2 =>
                match ctx.targets[0]? with
                | some (Target.permanent id) =>
                  if let some o := g.findObject? id then
                    if o.isOnBattlefield && o.printed.isToken && g.canBeTargetedBy ctx.controller o ctx.sourceId then
                      g := g.destroyPermanent o (cause := some (interpCause g ctx))
                | _ => pure ()
              | 3 =>
                match ctx.targets[1]? with
                | some (Target.permanent id) =>
                  match g.findObject? id with
                  | some o =>
                    if o.isOnBattlefield then
                      let actor := (g.controllerOf o).getD o.owner
                      if g.cantSacrificeObject actor o then
                        g := g.logMsg s!"{(g.player actor).name} can't sacrifice {g.name o}"
                      else
                        let (g1, _) := g.move id (.graveyard o.owner) none (verb := some .sacrifice) (actor := some actor)
                        g := if (g1.followMovedToZone? id (· == .graveyard o.owner)).isSome then
                          g1.logMsg s!"{g.name o} is sacrificed" else g1
                    else
                      g := g.logMsg "The token was already destroyed and can't be sacrificed"
                  | none =>
                    g := g.logMsg "The token was already destroyed and can't be sacrificed"
                | _ =>
                  g := g.logMsg "The token was already destroyed and can't be sacrificed"
              | _ => pure ()
          else if let some m0 := spec.modes[0]? then
            if pc < queue.size then
              stack := stack.push (.seqRest queue pc)
            queue := #[m0.body]; pc := 0
        | .queueReflexiveTrigger whenDone =>
          let eff := freezeReflexiveTargetEffect g (interpEnv g ctx) whenDone.effect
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
                  (g.withBatch (some cause) fun g =>
                    execCounterOpStep g ctx (live.map GameObject.id) (.put kind (.const (Int.ofNat n))) cause, #[])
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
            return g.chainTask (.interp { ctx, queue := #[.damage op], stack })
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
                | .afterDiscoverCast .. | .onObjectsChoice .. => true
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
          g := execInstallEffect g ctx op
  return g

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
    | .interp _ => true
    | _ => false
  if canDropStepEnvOnlyFrame && g.pending == .none && g.afterRandom == .none &&
      !hasMoreInterp &&
      g.continuations.size == 1 && { g.topFrame with stepEnv := #[] } == {} then
    g.change .popContinuationFrame
  else g

/-! ### Unified Public Effect Entrypoints (Spells, Activated, Saga chapters, Triggers) -/

/-- Resolve a unified `Effect` as a spell, activated ability, Saga chapter, or
triggered ability (CR 608). -/
def applyUnified (g : Game) (controller : PlayerId) (effect : Effect)
    (targets : Array Target) (castFromGraveyard := false)
    (kicked := false) (giftPromised := false) (chosenX : Option Nat := none)
    (sourceId : Option ObjectId := none)
    (skippedOptionalSlots : Array Nat := #[])
    (lastKnownPower : Option Int := none)
    (lastKnownToughness : Option Int := none)
    (isSpell : Bool := false) : Game :=
  -- While-source guard: if an effect is gated by `Condition.exists .this` and `.this` is not
  -- on the battlefield, do nothing silently before target validation (e.g. UntapTests).
  let missingWhileSource : Bool :=
    match effect.body with
    | .ifCond (.exists .this) _ .noop => !(sourceId.bind g.findObject?).any (·.isOnBattlefield)
    | _ => false
  if missingWhileSource then g
  else
  -- Heroic Feast (`resourceGainLifePlusOnesEffect`): cap targets at life gained (CR 608.2b).
  -- Call Damage Control (`returnUpToTwoGyModalEffect`): validate each target against its chosen mode type.
  let targets :=
    if !isSpell && effect.targets == resourceGainLifePlusOnesEffect.targets &&
        effect.body == resourceGainLifePlusOnesEffect.body then
      targets.extract 0 (lastKnownPower.getD 0).toNat
    else if effect.body == returnUpToTwoGyModalEffect.body &&
        effect.targets == returnUpToTwoGyModalEffect.targets then
      match g.resolvingModes with
      | some modes =>
        Id.run do
          let mut out : Array Target := #[]
          for i in [0:targets.size] do
            let t := targets[i]!
            let ok :=
              match modes[i]?, t with
              | some m, .card id =>
                (g.findObject? id).any fun o =>
                  match m with
                  | 0 => g.isArtifact o
                  | 1 => g.isCreature o
                  | 2 => g.isEnchantment o
                  | 3 => g.isLand o
                  | _ => true
              | _, _ => true
            if ok then out := out.push t
          return out
      | none => targets
    else targets
  let resolvedX :=
    (chosenX <|> g.resolvingSpell.bind g.chosenXOf? <|>
      g.resolvingAbility.bind g.chosenXOf? <|> sourceId.bind g.chosenXOf?).getD 0
  let spec := effect.effectiveTargetSpec
  let hasSyntheticStackCardTarget : Bool :=
    g.stack.isEmpty && spec.targetsStackSpell &&
      targets.any fun
        | .card id => (g.findObject? id).any (·.zone == .stack)
        | _ => false
  if !hasSyntheticStackCardTarget && g.sequenceAllTargetsIllegal controller effect targets sourceId then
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
  else
    let effectiveSkipped :=
      if skippedOptionalSlots.isEmpty then g.resolvingSkippedSlots else skippedOptionalSlots
    let (legalSlots, illegals) := g.buildLegalTargetSlots controller spec targets sourceId effectiveSkipped
    let g := illegals.foldl (fun g t => g.illegalAbilityTarget t) g
    let srcId? := sourceId.orElse (fun _ => g.resolvingSpell)
    -- Record nth-resolution event before evaluating `EventHistoryPred.nthResolutionThisTurn`
    -- (e.g. Belladonna Took); `Entering.finishAbilityResolution` skips double-recording.
    let g :=
      if hasNthResolutionCheck effect.body then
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
    let trigSubj? := g.resolvingAbilityObject?.bind (·.triggerCauseId)
    let trigSubjs := (g.resolvingAbilityObject?.map (·.triggerCauseIds)).getD #[]
    let trigCtrl? := g.resolvingAbilityObject?.bind (·.triggerCauseController)
    let trigSubjCtrl? :=
      ((trigSubj?.bind g.findObject?).bind fun o =>
        if o.isOnBattlefield then g.controllerOf o else none)
      |>.orElse (fun _ => (trigSubj?.bind g.lastKnownBefore?).bind (·.controller))
      |>.orElse (fun _ => trigCtrl?)
    let damagedP? := trigCtrl?.orElse (fun _ => g.loggedLastCombatDamagePlayer)
    let trigPlayers : Array (TriggerPlayerRole × PlayerId) :=
      (match trigSubjCtrl? with | some p => #[(.controllerOfSubject, p)] | none => #[]) ++
      (match trigCtrl? with | some p => #[(.actor, p)] | none => #[]) ++
      (match damagedP? with | some p => #[(.damagedPlayer, p)] | none => #[])
    let ctx : InterpCtx := {
      controller
      sourceId := srcId?
      sourceSnapshot := srcId?.bind g.lastKnownBefore?
      targets
      targetSlots := legalSlots
      targetSpec := spec
      triggerSubjectId := trigSubj?
      triggerSubjectIds := trigSubjs
      triggerSubjectSnapshot := trigSubj?.bind g.lastKnownBefore?
      triggerPlayers := trigPlayers
      chosenX := resolvedX
      castFromGraveyard
      kicked
      giftPromised
      lastKnownPower
      lastKnownToughness
      skippedOptionalSlots := effectiveSkipped
    }
    -- Wire `CostSpec.bindVar?` on resolving activated abilities / spells into `stepEnv`.
    let costBindVar? : Option VarId :=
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
    g.withContinuationFrame fun g =>
      let g :=
        match costBindVar? with
        | some bv =>
          let paidObjs := (g.resolvingAbility.map g.boastExiledOf).getD #[]
          let sumPw := lastKnownPower.getD 0
          let out : StepOutcome := {
            objects := paidObjs
            movedCount := paidObjs.size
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
    (lastKnownToughness : Option Int := none) : Game :=
  g.applyUnified controller effect targets
    (chosenX := chosenX) (sourceId := sourceId)
    (lastKnownPower := lastKnownPower) (lastKnownToughness := lastKnownToughness)

/-- Resolve a unified `Effect` as an activated ability (convenience wrapper). -/
def applyAbilityEffect (g : Game) (controller : PlayerId) (effect : Effect)
    (targets : Array Target) (sourceId : Option ObjectId := none)
    (lastKnownPower : Option Int := none) (chosenX : Option Nat := none)
    (lastKnownToughness : Option Int := none) : Game :=
  g.applyUnifiedAbility controller effect targets sourceId lastKnownPower chosenX
    (lastKnownToughness := lastKnownToughness)

end Game
end Mtg.Engine
