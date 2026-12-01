import Mtg.Engine.Game.Interpreter.MoveZone

/-!
# Interpreter Action Family 8: `stack`

Stack manipulation actions (countering, copying spells/abilities, retargeting,
and free cast/play prompts).
-/

namespace Mtg.Engine
namespace Game

/-! ### Action Family 8: `stack` -/

def execStack (g : Game) (ctx : InterpCtx) (op : StackOp) : Game :=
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

end Game
end Mtg.Engine
