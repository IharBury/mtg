import Mtg.Engine.Game.Interpreter.MoveZoneHelpers
import Mtg.Engine.Game.ModeledTriggers
import Mtg.Engine.Game.ResolutionEffects

/-!
# Interpreter Action Family 8: `stack`

Stack manipulation actions (countering, copying spells/abilities, retargeting,
and free cast/play prompts).
-/

namespace Mtg.Engine
namespace Game

/-! ### Action Family 8: `stack` -/

/-- Pause-safe multi-spell `.counterStack` (`ifMatchingToBattlefield? = some pred`) loop
so a later matching spell does not move onto the battlefield while an earlier spell's
CR 616.1 ETB replacement pause is open (CR 616.1). -/
def execCounterStackMatchingLoopStep (g : Game) (ctx : InterpCtx)
    (remainingIds : Array ObjectId) (exileInstead ifPermCastFree : Bool)
    (pred : ObjectPred) (cause : EventCause) : Game × Array InterpCont := Id.run do
  let mut g := g
  for i in [0:remainingIds.size] do
    if g.sbaPaused then
      return (g, #[.afterCounterStackMatchingLoop (remainingIds.extract i remainingIds.size)
        exileInstead ifPermCastFree pred cause])
    let oid := remainingIds[i]!
    let rem := remainingIds.extract (i + 1) remainingIds.size
    if let some o := g.findObject? oid then
      if o.zone == .stack then
        let env := interpEnv g ctx
        let prevPending := g.pending
        if o.abilityEffect.isSome || o.triggeredAbility.isSome then
          g := g.counterStackSpell o.id (exilePermanent := exileInstead)
            (grantFreeCast := ifPermCastFree) (controller := some ctx.controller)
        else if (g.staticAbilities o).any (fun ab =>
            ab.anyRule fun _ r => match r with | .play (.spellCantBeCountered none) => true | _ => false) ||
            g.uncounterableThisCast o then
          g := g.logMsg s!"{g.name o} can't be countered"
        else if !o.isCopy && EvalExpr.evalObjectPred g env (.live o) pred then
          let name := g.name o
          let msg := s!"{name} is countered and put onto the battlefield under {(g.player ctx.controller).name}'s control"
          let (g1, _) := g.move o.id .battlefield (some ctx.controller)
            (verb := some .counter) (actor := some ctx.controller) (cause := some cause)
          g :=
            if g1.sbaPaused then
              g1.chainWork (.finishPostStep (.enteredBattlefieldSilent o.id false (some msg)))
            else
              match g1.followMovedToZone? o.id (· == .battlefield) with
              | some entered => (g1.logMsg msg).afterPermanentEnters entered
              | none => g1
        else
          g := g.counterStackSpell o.id (exilePermanent := exileInstead)
            (grantFreeCast := ifPermCastFree) (controller := some ctx.controller)
        if (g.sbaPaused || (g.pending != prevPending && g.pending != .none)) && !rem.isEmpty then
          return (g, #[.afterCounterStackMatchingLoop rem exileInstead ifPermCastFree pred cause])
  return (g, #[])

private def execStackNoPause (g : Game) (ctx : InterpCtx) (env : EvalEnv) (cause : EventCause)
    (op : StackOp) : Game :=
  match op with
  | .counterStack objsExpr exileInstead ifPermCastFree _ =>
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
        if spell.zone == .stack then
          let (g, copies) := (List.range copiesN).foldl (fun (acc : Game × Array ObjectId) _ =>
            let (g, cid?) := acc.1.copyStackSpellWithId spell ctx.controller (cause := some cause)
            match cid? with
            | some cid => (g, acc.2.push cid)
            | none => (g, acc.2)) (g, #[])
          let targeted := copies.any fun cid =>
            ((g.stackEntry? cid).map (!·.targets.isEmpty)).getD false
          if !mayNewTargets || copies.isEmpty || !targeted then g
          else
            g.beginResolutionChoice ctx.controller (.retargetStackObjects copies 0 #[] true)
              s!"{(g.player ctx.controller).name} may choose new targets for the copies"
        else if !spell.printed.isToken && spell.zone != .battlefield && spell.zone != .command then
          -- CR 707.12: Copying a card in a non-stack, non-battlefield zone creates castable
          -- card copies in that same zone (e.g. Infinite Diversity, Q, Stacking the Deck).
          let base := g.copiableValues spell
          g.withBatch (some cause) fun g =>
            (List.range copiesN).foldl (fun g _ =>
              let copyId : ObjectId := ⟨g.nextObjectId⟩
              let copyObj : GameObject := {
                id := copyId
                printed := { base with
                  isToken := false
                  otherFace := base.otherFace.map (fun f => { f with isToken := false }) }
                owner := ctx.controller
                controller := some ctx.controller
                zone := spell.zone
                timestamp := g.timestamp + 1
                isCopy := true
              }
              g.record (GameEvent.created g.turnNumber ctx.controller (g.snapshot copyObj) (cause := cause))) g
        else
          g.logMsg s!"{g.name spell} is no longer on the stack") g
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
    let liveObjs := ids.filterMap g.findObject?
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
          permSpec.filter?.all (evalCastFilter g env o) &&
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
      let hasCopies := liveObjs.any (·.isCopy)
      let isGySpec :=
        !hasCopies && !permSpec.freeCast && permSpec.exileOnResolveInstead &&
          !permSpec.payLifeInsteadOfMana && !permSpec.anyManaColor &&
          permSpec.extraGenericCost == 0 && !permSpec.landsAllowed &&
          permSpec.condition?.isNone && maxMv?.isNone &&
          (permSpec.maxCasts?.isNone || permSpec.maxCasts? == some 1) &&
          (match objsExpr with | .inZones zs _ => zs.zones == #[.graveyard] | _ => false) &&
          eligible.all (fun id => (g.findObject? id).any (fun o =>
            o.zone == .graveyard o.owner && isDiscardableCard o &&
              (g.isArtifact o || g.isInstantOrSorcery o)))
      let isHandInstSorc :=
        !hasCopies && permSpec.freeCast && permSpec.maxCasts?.isNone &&
          !permSpec.landsAllowed && !permSpec.exileOnResolveInstead &&
          !permSpec.payLifeInsteadOfMana && !permSpec.anyManaColor &&
          permSpec.extraGenericCost == 0 && permSpec.condition?.isNone &&
          beneficiary == ctx.controller &&
          (match objsExpr with
           | .inZones (.handOf .you) (.any #[.hasType .instant, .hasType .sorcery]) => true
           | _ => false)
      if permSpec.maxCasts? == some 0 || !g.stillInGame beneficiary then
        if hasCopies then g.ceaseExiledCopies (liveObjs.map (·.id)) else g
      else if isGySpec then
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
      else if isHandInstSorc then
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
      else
        offerResolutionCastOrPlay g env ctx liveObjs permSpec cause
          (ceaseCopiesOnFinish := hasCopies)
    else if !permSpec.freeCast && !permSpec.payLifeInsteadOfMana && permSpec.condition?.isNone &&
        permSpec.extraGenericCost == 0 && permSpec.anyManaColor &&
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
        g
  | .setChosenX objsExpr valExpr =>
    let newX := (EvalExpr.evalValue g env valExpr).toNat
    let objs := resolveLiveObjects g env objsExpr
    objs.foldl (fun g o =>
      if o.zone == .stack then
        (g.change (.object o.id (.chosenX (some newX))))
          |>.logMsg s!"The value of X for {g.name o} becomes {newX}"
      else g) g
  | .demonstrateCopy objsExpr =>
    let objs := resolveLiveObjects g env objsExpr
    match objs[0]? with
    | some spell =>
      if spell.zone == .stack then
        g.beginResolutionChoice ctx.controller
          (.chooseBool s!"may copy {g.name spell} (demonstrate), or decline"
            (kind := .demonstrateCopy spell.id))
          s!"{(g.player ctx.controller).name} may copy {g.name spell} (demonstrate)"
      else
        g.logMsg s!"{g.name spell} is no longer on the stack"
    | none => g

def execStackWithConts (g : Game) (ctx : InterpCtx) (op : StackOp) : Game × Array InterpCont :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  match op with
  | .counterStack objsExpr exileInstead ifPermCastFree (some pred) =>
    let objs := resolveLiveObjects g env objsExpr
    execCounterStackMatchingLoopStep g ctx (objs.map (·.id)) exileInstead ifPermCastFree pred cause
  | _ => (execStackNoPause g ctx env cause op, #[])

def execStack (g : Game) (ctx : InterpCtx) (op : StackOp) : Game :=
  let (g1, conts) := execStackWithConts g ctx op
  if conts.isEmpty then g1
  else g1.chainTask (.interp { ctx, queue := #[], stack := conts })

end Game
end Mtg.Engine
