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

/-- Copy a single stack spell/ability or non-stack exiled/hand/graveyard card
(CR 707.10 / 707.12), returning the updated `Game` and any created stack-copy IDs
that have at least one target so callers copying multiple spells can open a single
combined `.retargetStackObjects` prompt. -/
def copySingleStackOrCardCollecting (g : Game) (copier : PlayerId) (spell : GameObject)
    (copiesN : Nat) (cause : EventCause) (nonlegendary : Bool := false)
    (enterMods? : Option EnterMods := none)
    (grantKeywordsToBoth : Array KeywordAbility := #[])
    (addTypes : Array CardType := #[]) : Game × Array ObjectId × Array ObjectId :=
  if copiesN == 0 then (g, #[], #[])
  else if spell.zone == .stack then
    let (g, copies) := (List.range copiesN).foldl (fun (acc : Game × Array ObjectId) _ =>
      let (g, cid?) := acc.1.copyStackSpellWithId spell copier (cause := some cause)
        (nonlegendary := nonlegendary) (enterMods? := enterMods?) (addTypes := addTypes)
      match cid? with
      | some cid => (g, acc.2.push cid)
      | none => (g, acc.2)) (g, #[])
    let g :=
      if grantKeywordsToBoth.isEmpty || copies.isEmpty then g
      else
        let grantTo (g : Game) (oid : ObjectId) : Game :=
          let nm := ((g.findObject? oid).map g.name).getD "spell"
          (g.createEffect (.layered (.objects #[oid])
            (.abilities { keywords := grantKeywordsToBoth } .none) .untilEndOfTurn)
            (cause := some cause)).logMsg
            s!"{nm} gains {KeywordAbility.joinedAnd grantKeywordsToBoth} until end of turn"
        let g := grantTo g spell.id
        copies.foldl grantTo g
    let targetedCopies := copies.filter fun cid =>
      ((g.stackEntry? cid).map (!·.targets.isEmpty)).getD false
    (g, copies, targetedCopies)
  else if !spell.printed.isToken && spell.zone != .battlefield && spell.zone != .command then
    -- CR 707.12: Copying a card in a non-stack, non-battlefield zone creates castable
    -- card copies in that same zone (e.g. Panoptic Mirror, Infinite Diversity, Q, Arcane Bombardment).
    let base0 := g.copiableValues spell
    let base :=
      if nonlegendary then
        { base0 with
          supertypes := base0.supertypes.filter (· != .legendary)
          otherFace := base0.otherFace.map fun f =>
            { f with supertypes := f.supertypes.filter (· != .legendary) } }
      else base0
    let (g1, createdIds) := g.withBatchReturn (some cause) fun g =>
      (List.range copiesN).foldl (fun (acc : Game × Array ObjectId) _ =>
        let (g, cids) := acc
        let copyId : ObjectId := ⟨g.nextObjectId⟩
        let copyObj : GameObject := {
          id := copyId
          printed := { base with
            isToken := false
            otherFace := base.otherFace.map (fun f => { f with isToken := false }) }
          owner := copier
          controller := some copier
          zone := spell.zone
          timestamp := g.timestamp + 1
          isCopy := true
        }
        (g.record (GameEvent.created g.turnNumber copier (g.snapshot copyObj) (cause := cause)),
          cids.push copyId)) (g, #[])
    (g1, createdIds, #[])
  else
    (g.logMsg s!"{g.name spell} is no longer on the stack", #[], #[])

/-- Copy a single stack spell/ability or non-stack exiled/hand/graveyard card
(CR 707.10 / 707.12). Used by both `StackOp.copyStackObject` and
`InterpObjectsAction.copyChosenLinkedCard` (Panoptic Mirror). -/
def copySingleStackOrCard (g : Game) (copier : PlayerId) (spell : GameObject)
    (copiesN : Nat) (mayNewTargets : Bool) (cause : EventCause)
    (nonlegendary : Bool := false) (enterMods? : Option EnterMods := none)
    (grantKeywordsToBoth : Array KeywordAbility := #[])
    (addTypes : Array CardType := #[]) : Game :=
  if copiesN == 0 || !g.stillInGame copier then g
  else
    let (g1, _, targetedCopies) :=
      copySingleStackOrCardCollecting g copier spell copiesN cause nonlegendary enterMods? grantKeywordsToBoth addTypes
    if !mayNewTargets || targetedCopies.isEmpty then g1
    else
      g1.beginResolutionChoice copier (.retargetStackObjects targetedCopies 0 #[] true)
        s!"{g1.playerName copier} may choose new targets for the copies"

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
    if let some oid := remainingIds[i]? then
      let rem := remainingIds.extract (i + 1) remainingIds.size
      if let some o := g.findObject? oid then
        if o.zone == .stack then
          let env := interpEnv g ctx
          let prevPending := g.pending
          if o.abilityEffect.isSome || o.triggeredAbility.isSome then
            g := g.counterStackSpell o.id (exilePermanent := exileInstead)
              (grantFreeCast := ifPermCastFree) (controller := some ctx.controller)
          else if g.isSpellUncounterable o then
            g := g.logMsg s!"{g.name o} can't be countered"
          else if !o.isCopy && EvalExpr.evalObjectPred g env (.live o) pred then
            let name := g.name o
            let msg := s!"{name} is countered and put onto the battlefield under {g.playerName ctx.controller}'s control"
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

/-- Push one copy of `spell` for each permanent ID in `targetIds` in order (first pushed
closest to the original on the stack, last pushed on top so it resolves first; CR 707.10 /
Agrus Kos ruling 15999). -/
def pushOrderedCopyTargets (g : Game) (spell : GameObject) (copier : PlayerId)
    (targetIds : Array ObjectId) (nonlegendary : Bool) (enterMods? : Option EnterMods)
    (cause : EventCause) : Game :=
  let origEntry? := g.lastKnownStackEntryOf? spell.id copier
  let origTargets := (origEntry?.map (·.targets)).getD #[]
  let origDiv := (origEntry?.map (·.dividedDamage)).getD #[]
  targetIds.foldl (fun g tid =>
    match (g.findObject? tid).filter (·.isOnBattlefield) with
    | none => g
    | some cand =>
      let (g, cid?) := g.copyStackSpellWithId spell copier (cause := some cause)
        (nonlegendary := nonlegendary) (enterMods? := enterMods?)
      match cid? with
      | some cid =>
        let copyTgts :=
          if origTargets.isEmpty then #[.permanent cand.id]
          else Array.replicate origTargets.size (.permanent cand.id)
        let g := g.setStackEntryTargets cid copyTgts origDiv
        g.logMsg s!"Copy of {g.name spell} targets {g.name cand}"
      | none => g) g

def execStackNoPause (g : Game) (ctx : InterpCtx) (env : EvalEnv) (cause : EventCause)
    (op : StackOp) : Game × Option StepOutcome :=
  match op with
  | .counterStack objsExpr exileInstead ifPermCastFree _ includeAbilities _ toHandInstead whileExiledMayCastFree =>
    let isZoneQuery := match objsExpr with | .inZones .. => true | _ => false
    let objs := (resolveLiveObjects g env objsExpr).filter fun o =>
      o.zone == .stack &&
        (!isZoneQuery || includeAbilities || (o.abilityEffect.isNone && o.triggeredAbility.isNone))
    let (g1, countered) := objs.foldl (fun (acc : Game × Array ObjectId) o =>
      let (g, ids) := acc
      match g.findObject? o.id with
      | none => (g, ids)
      | some cur =>
        if cur.zone != .stack then (g, ids)
        else
          let isAb := cur.abilityEffect.isSome || cur.triggeredAbility.isSome
          let canCounter := if isAb then !g.isAbilityUncounterable cur else !g.isSpellUncounterable cur
          let g' :=
            if whileExiledMayCastFree && !isAb && canCounter then
              let nm := g.name cur
              let (g1, _) := g.move cur.id .exile none
                (verb := some .counter) (actor := some ctx.controller) (cause := some cause)
              if g1.sbaPaused then
                g1.chainWork
                  (.counterStackSpell cur.id true true (some ctx.controller) (some cause) true nm false)
              else
                g1.finishCounterStackSpell cur.id true (some ctx.controller) cause nm
            else
              g.counterStackSpell cur.id (exilePermanent := exileInstead)
                (grantFreeCast := ifPermCastFree) (controller := some ctx.controller)
                (toHandInstead := toHandInstead)
          (g', if canCounter then ids.push cur.id else ids)) (g, #[])
    let hasAbility := objs.any fun o => o.abilityEffect.isSome || o.triggeredAbility.isSome
    let ov? : Option StepOutcome :=
      if includeAbilities || hasAbility then
        some { objects := countered, movedCount := countered.size, succeeded := !countered.isEmpty }
      else none
    (g1, ov?)
  | .copyStackObject objsExpr copiesExpr mayNewTargets copier? chooseOne nonlegendary enterMods? forEachOtherLegalTarget? _allowAbility grantKeywordsToBoth fixedTarget? radiateAllTargets addTypes =>
    let copiesN := (EvalExpr.evalValue g env copiesExpr).toNat
    if copiesN == 0 then (g, none)
    else
      match resolveLivingPlayerOpt g env copier? ctx.controller with
      | none => (g, none)
      | some copier =>
        let rawObjs := resolveLiveObjects g env objsExpr
        -- CR 707.10 / Frontline Heroism / Zada ruling: if the triggering spell left the stack
        -- (e.g. was countered) before the trigger resolves, still copy it using its LKI on the stack.
        let objs :=
          if !rawObjs.isEmpty || objsExpr != .triggerSubject then rawObjs
          else
            match ctx.triggerSubjectId.bind g.lastKnownBefore? with
            | some eo =>
              if eo.zone == .stack then #[Game.damageSourceObjectFromLki eo] else #[]
            | none => #[]
        let targets := if chooseOne then objs.extract 0 1 else objs
        if radiateAllTargets then
          -- Glimmervoid Basin / Radiate: copy the spell for each other permanent or player
          -- (or other legal target) that the spell could target, each copy targeting a different one.
          let g1 := targets.foldl (fun g spell =>
            if spell.zone != .stack then g
            else
              let origEntry? := g.lastKnownStackEntryOf? spell.id copier
              let origTargets := (origEntry?.map (·.targets)).getD #[]
              let origDiv := (origEntry?.map (·.dividedDamage)).getD #[]
              let spec := g.targetSpecOf spell
              let allLegal : Array Target :=
                match spec.slots[0]? with
                | some slot0 => g.legalTargetsForSlot copier slot0 (some spell.id) (some spell.id)
                | none => #[]
              let otherTargets := allLegal.filter fun t =>
                !origTargets.contains t &&
                  match origEntry? with
                  | some oe =>
                    match t with
                    | .permanent tid =>
                      (g.findObject? tid).any (g.canRetargetSpellToPermanent { oe with controller := copier } spell)
                    | .player pid => g.playerCanBeTargetedBy copier pid (some spell.id)
                    | .card _ => true
                  | none => true
              otherTargets.foldl (fun g tgt =>
                let (g, cid?) := g.copyStackSpellWithId spell copier (cause := some cause)
                  (nonlegendary := nonlegendary) (enterMods? := enterMods?)
                match cid? with
                | some cid =>
                  let copyTgts :=
                    if origTargets.isEmpty then #[tgt]
                    else Array.replicate origTargets.size tgt
                  let g := g.setStackEntryTargets cid copyTgts origDiv
                  g.logMsg s!"Copy of {g.name spell} targets {g.targetLogName tgt}"
                | none => g) g) g
          (g1, none)
        else
        match forEachOtherLegalTarget?, fixedTarget? with
        | some otherFilter, _ =>
          -- Mirrorwing Dragon / Zada: copy the spell once for each other matching permanent the spell
          -- could legally target, each copy targeting a different one of those permanents.
          let filterEnv : EvalEnv := { env with controller := copier }
          let g1 := targets.foldl (fun g spell =>
            if spell.zone != .stack then g
            else
              let origEntry? := g.lastKnownStackEntryOf? spell.id copier
              let origTargets := (origEntry?.map (·.targets)).getD #[]
              let spec := g.targetSpecOf spell
              let legalCand (c : GameObject) : Bool :=
                match origEntry? with
                | some oe =>
                  if oe.targets.isEmpty then
                    match spec.slots[0]? with
                    | some slot0 => (g.legalTargetsForSlot copier slot0 (some spell.id) (some spell.id)).contains (.permanent c.id)
                    | none => false
                  else
                    g.canRetargetSpellToPermanent { oe with controller := copier } spell c
                | none =>
                  match spec.slots[0]? with
                  | some slot0 => (g.legalTargetsForSlot copier slot0 (some spell.id) (some spell.id)).contains (.permanent c.id)
                  | none => false
              -- "each other Golem" (Precursor Golem) parses "other" as `.otherThan .this`,
              -- which would wrongly exclude Precursor Golem itself when the original spell
              -- targeted a different Golem; `!origTargets.contains (.permanent c.id)` already
              -- excludes the originally targeted permanent (including Mirrorwing Dragon / Zada).
              let effectivePred : ObjectPred :=
                match otherFilter.pred with
                | .otherThan .this => .anyObject
                | .all ps =>
                  let ps' := ps.filter (· != .otherThan .this)
                  match ps'.toList with
                  | [] => .anyObject
                  | [p] => p
                  | _ => .all ps'
                | p => p
              let effectiveOtherFilter : ObjectFilter := { otherFilter with pred := effectivePred }
              let otherCands := (resolveLiveObjects g filterEnv effectiveOtherFilter.toExpr).filter fun c =>
                c.isOnBattlefield &&
                  !origTargets.contains (.permanent c.id) &&
                  legalCand c
              let candIds := otherCands.map (·.id)
              if candIds.size ≥ 2 && g.pending == .none then
                -- CR 707.10 / Agrus Kos ruling 15999: controller chooses the order in which
                -- the copies are put onto the stack (last listed resolves first, keeping the
                -- original spell/ability underneath).
                g.beginResolutionChoice copier
                  (.orderObjects candIds .stack
                    s!"order targets for copies of {g.name spell} (last listed resolves first)"
                    (onTop := true)
                    (copyOrder? := some {
                      spellId := spell.id
                      copier
                      nonlegendary
                      enterMods?
                      cause
                    }))
                  s!"{g.playerName copier} chooses the order for copies of {g.name spell}"
              else
                g.pushOrderedCopyTargets spell copier candIds nonlegendary enterMods? cause) g
          (g1, none)
        | none, some ftExpr =>
          -- Frontline Heroism / Exterminator Magmarch: create the copy and force all of its
          -- targets to the fixed target object if it is on the battlefield and legal for every
          -- retargeted slot (ruling 9893 / CR 115.1 / 707.10c).
          let fixedTok? := (resolveLiveObjects g env ftExpr).find? (·.isOnBattlefield)
          let g1 := targets.foldl (fun g spell =>
            if spell.zone != .stack then g
            else
              (List.range copiesN).foldl (fun g _ =>
                let (g, cid?) := g.copyStackSpellWithId spell copier (cause := some cause)
                  (nonlegendary := nonlegendary) (enterMods? := enterMods?)
                match cid? with
                | some cid =>
                  let g :=
                    match fixedTok? with
                    | some tok =>
                      let copyEntry? := g.stackEntry? cid
                      let curTargets := (copyEntry?.map (·.targets)).getD #[]
                      let curDiv := (copyEntry?.map (·.dividedDamage)).getD #[]
                      let copyObj := (g.findObject? cid).getD spell
                      let spec := g.targetSpecOf copyObj
                      let tokLegal :=
                        match copyEntry? with
                        | some ce =>
                          if curTargets.isEmpty then
                            match spec.slots[0]? with
                            | some slot0 => (g.legalTargetsForSlot copier slot0 (some cid) (some cid)).contains (.permanent tok.id)
                            | none => true
                          else
                            g.canRetargetSpellToPermanent ce copyObj tok
                        | none => false
                      if tokLegal then
                        let newTgts :=
                          if curTargets.isEmpty then #[.permanent tok.id]
                          else Array.replicate curTargets.size (.permanent tok.id)
                        (g.setStackEntryTargets cid newTgts curDiv).logMsg
                          s!"Copy of {g.name spell} targets {g.name tok}"
                      else g
                    | none => g
                  if grantKeywordsToBoth.isEmpty then g
                  else
                    let grantTo (g : Game) (oid : ObjectId) : Game :=
                      let nm := ((g.findObject? oid).map g.name).getD "spell"
                      (g.createEffect (.layered (.objects #[oid])
                        (.abilities { keywords := grantKeywordsToBoth } .none) .untilEndOfTurn)
                        (cause := some cause)).logMsg
                        s!"{nm} gains {KeywordAbility.joinedAnd grantKeywordsToBoth} until end of turn"
                    grantTo (if (g.findObject? spell.id).any (·.zone == .stack) then grantTo g spell.id else g) cid
                | none => g) g) g
          (g1, none)
        | none, none =>
          let (g, allCopies, targetedCopies) := targets.foldl (fun (acc : Game × Array ObjectId × Array ObjectId) spell =>
            let (g1, allCs, tgtCs) := copySingleStackOrCardCollecting acc.1 copier spell copiesN cause nonlegendary enterMods? grantKeywordsToBoth addTypes
            (g1, acc.2.1 ++ allCs, acc.2.2 ++ tgtCs)) (g, #[], #[])
          let g1 :=
            if !mayNewTargets || targetedCopies.isEmpty then g
            else
              g.beginResolutionChoice copier (.retargetStackObjects targetedCopies 0 #[] true)
                s!"{g.playerName copier} may choose new targets for the copies"
          let out : StepOutcome := {
            objects := allCopies
            movedCount := allCopies.size
            createdCount := allCopies.size
            succeeded := !allCopies.isEmpty
          }
          (g1, some out)
  | .chooseNewTargets objsExpr optional none =>
    let g1 :=
      if !g.stillInGame ctx.controller then g
      else
        let mustChange := !optional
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
          | some spellId => g.offerSpellRetarget ctx.controller spellId 0 (mustChange := mustChange)
          | none => g
        else
          let targetedIds := objs.filterMap fun o =>
            if o.zone == .stack && ((g.stackEntry? o.id).map (!·.targets.isEmpty)).getD false then
              some o.id
            else none
          if h0 : 0 < targetedIds.size then
            if targetedIds.size == 1 then
              g.offerSpellRetarget ctx.controller (targetedIds[0]'h0) 0 (mustChange := mustChange)
            else
              let curStaged := (g.stackEntry? (targetedIds[0]'h0)).map (·.targets) |>.getD #[]
              let msg :=
                if mustChange then "Choose new targets for the spells"
                else "You may choose new targets for the spells"
              g.beginResolutionChoice ctx.controller
                (.retargetStackObjects targetedIds 0 curStaged (strictErrors := mustChange) (mustChange := mustChange))
                msg
          else g
    (g1, none)
  | .chooseNewTargets _ _ (some _) => (g, none)
  | .mayCastOrPlay objsExpr permSpec =>
    let g1 := Id.run do
      let isCastNowDirect :=
        permSpec.castNow && !permSpec.asFlashback && !permSpec.asHarmonize && !permSpec.copyAndCast
      let (candExpr, extraPred?) :=
        if isCastNowDirect then splitCastCandidateExpr objsExpr
        else (relaxSpellKindForCastFilterTransform.mapObjectExpr objsExpr, none)
      let ids0 := resolveObjectIds g env candExpr
      let ids :=
        if ids0.all (fun id => (g.findObject? id).isNone) && objsExpr == .this then
          match ctx.sourceId.bind (fun sid => g.followMovedToZone? sid (fun | .graveyard _ => true | _ => false)) with
          | some gyCard => #[gyCard.id]
          | none => ids0
        else ids0
      let liveObjs := ids.filterMap g.findObject?
      let beneficiary? := resolveLivingPlayerOpt g env permSpec.beneficiary? ctx.controller
      let maxMv? := permSpec.maxTotalManaValue?.map (fun v => (EvalExpr.evalValue g env v).toNat)
      let eligible := ids.filter fun id =>
        (g.findObject? id).any fun o =>
          isCastableObject o &&
            !(matchingCastFaces g env o none permSpec maxMv?).isEmpty
      if permSpec.asFlashback then
        eligible.foldl (fun g id =>
          match g.findObject? id with
          | some o =>
            if !isDiscardableCard o then g
            else
              let g' := g.createEffect (.flashbackUntilEot o.id permSpec.altCost?) (cause := some cause)
              match permSpec.altCost? with
              | some cs => g'.logMsg s!"{g.name o} gains flashback {cs.mana} until end of turn"
              | none => g'.logMsg s!"{g.name o} gains flashback until end of turn"
          | none => g) g
      else if permSpec.asHarmonize then
        eligible.foldl (fun g id =>
          match g.findObject? id with
          | some o =>
            if !isDiscardableCard o then g
            else
              (g.createEffect (.harmonizeUntilEot o.id) (cause := some cause)).logMsg
                s!"{g.name o} gains harmonize until end of turn"
          | none => g) g
      else if permSpec.copyAndCast then
        finishCopyAndCastCopies g env ctx ids permSpec cause
      else if permSpec.castNow then
        let hasCopies := liveObjs.any (·.isCopy)
        match beneficiary? with
        | none =>
          if hasCopies then g.ceaseExiledCopies (liveObjs.map (·.id)) else g
        | some beneficiary =>
        let lesserRefMv? : Option Nat :=
          permSpec.lesserMvThanObj?.bind fun refExpr =>
            (EvalExpr.evalObjects g env refExpr).findSome? fun
              | .live o => some (g.objectManaValue o)
              | .lki eo => some eo.manaValue
        let eligiblePairs : Array (GameObject × Array CastFaceKind) :=
          liveObjs.filterMap fun o =>
            let fs := matchingCastFaces g env o extraPred? permSpec maxMv? lesserRefMv? (allowCopies := hasCopies)
            if fs.isEmpty then none else some (o, fs)
        let eligibleNow := eligiblePairs.map (·.1.id)
        let needsFaceRestriction : Bool :=
          extraPred?.isSome || permSpec.filter?.isSome || permSpec.asAdventureOnly ||
            maxMv?.isSome || lesserRefMv?.isSome
        let allowedFaces : Option (Array (ObjectId × CastFaceKind)) :=
          if needsFaceRestriction then
            some (eligiblePairs.foldl (fun acc (o, fs) => fs.foldl (fun a fk => a.push (o.id, fk)) acc) #[])
          else none
        let faceIsGyArtInstSorc (o : GameObject) (fk : CastFaceKind) : Bool :=
          let evalO := Game.unmaskExiledForPlay o
          let bc := g.playBaseCard o
          match fk with
          | .front =>
            if bc.isSplitCard then
              let lf := bc.leftSplitCardDef
              lf.isArtifact || lf.isInstant || lf.isSorcery
            else g.isArtifact evalO || g.isInstantOrSorcery evalO
          | .splitRight =>
            bc.rightSplitCardDef?.any fun rf => rf.isArtifact || rf.isInstant || rf.isSorcery
          | .faceDown => false
          | .adventure => bc.adventure.any (fun a => a.toCardDef.isArtifact || a.toCardDef.isInstant || a.toCardDef.isSorcery)
          | .omen => bc.omenFace.any (fun om => om.toCardDef.isArtifact || om.toCardDef.isInstant || om.toCardDef.isSorcery)
          | .backFace => (g.modalBackFaceCardDef? o).any (fun bf => bf.isArtifact || bf.isInstant || bf.isSorcery)
          | .prototyped => (bc.prototypeSpec?.map fun (mc, pw, tw) => bc.prototypedCardDef mc pw tw).any (fun pf => pf.isArtifact || pf.isInstant || pf.isSorcery)
        let isGySpec :=
          !hasCopies && !permSpec.freeCast && permSpec.exileOnResolveInstead &&
            !permSpec.payLifeInsteadOfMana && !permSpec.anyManaColor && !permSpec.anyManaType &&
            permSpec.extraGenericCost == 0 && !permSpec.landsAllowed &&
            !permSpec.grantCreatureHasteAndEndStepSacrifice && !permSpec.asAdventureOnly &&
            permSpec.reduceGenericCost == 0 &&
            permSpec.condition?.isNone && maxMv?.isNone &&
            (permSpec.maxCasts?.isNone || permSpec.maxCasts? == some 1) &&
            (match objsExpr with | .inZones zs _ => zs.zones == #[.graveyard] | _ => false) &&
            eligiblePairs.all (fun (o, fs) =>
              o.zone == .graveyard o.owner && isDiscardableCard o &&
                fs.all (faceIsGyArtInstSorc o))
        let isHandInstSorc :=
          !hasCopies && permSpec.freeCast && permSpec.maxCasts?.isNone &&
            !permSpec.landsAllowed && !permSpec.exileOnResolveInstead &&
            !permSpec.payLifeInsteadOfMana && !permSpec.anyManaColor && !permSpec.anyManaType &&
            permSpec.extraGenericCost == 0 && permSpec.condition?.isNone &&
            !permSpec.grantCreatureHasteAndEndStepSacrifice && !permSpec.asAdventureOnly &&
            permSpec.reduceGenericCost == 0 &&
            beneficiary == ctx.controller &&
            (match objsExpr with
             | .inZones (.handOf .you) (.any #[.hasType .instant, .hasType .sorcery]) => true
             | _ => false)
        if permSpec.maxCasts? == some 0 then
          if hasCopies then g.ceaseExiledCopies (liveObjs.map (·.id)) else g
        else if isGySpec then
          if eligibleNow.isEmpty then
            g.logMsg s!"{g.playerName beneficiary} has no artifact, instant, or sorcery card in their graveyard to cast"
          else
            g.beginResolutionChoice beneficiary
              (.castDuringResolution {
                eligible := eligibleNow
                allowedFaces
                withoutPaying := false
                exileInstantSorceryInstead := true
                defaultTryCast := false
                agentTryCast := true
                filter := .fromGraveyardArtifactInstantOrSorcery
                prompt := "may cast an artifact, instant, or sorcery card from your graveyard, or decline"
              })
              s!"{g.playerName beneficiary} may cast an artifact, instant, or sorcery card from their graveyard"
        else if isHandInstSorc then
          let maxMv := maxMv?.getD 1000
          if eligibleNow.isEmpty then
            g.logMsg s!"{g.playerName beneficiary} has no instant or sorcery with mana value {maxMv} or less"
          else
            g.beginResolutionChoice beneficiary
              (.castDuringResolution {
                eligible := eligibleNow
                allowedFaces
                withoutPaying := true
                maxManaValue? := maxMv?.map Int.ofNat
                defaultTryCast := false
                agentTryCast := true
                filter := .fromHandInstantOrSorcery beneficiary
                prompt := s!"may cast an instant or sorcery spell with mana value {maxMv} or less from your hand without paying its mana cost, or decline"
              })
              s!"{g.playerName beneficiary} may cast an instant or sorcery spell with mana value {maxMv} or less without paying its mana cost"
        else
          if liveObjs.isEmpty then g
          else
            offerResolutionCastOrPlay g env ctx liveObjs permSpec cause
              (ceaseCopiesOnFinish := hasCopies)
              (extraPred? := extraPred?)
              (lesserRefMv? := lesserRefMv?)
      else
        match beneficiary? with
        | none => g
        | some beneficiary =>
        if !permSpec.freeCast && !permSpec.payLifeInsteadOfMana && permSpec.condition?.isNone &&
            permSpec.extraGenericCost == 0 && permSpec.reduceGenericCost == 0 &&
            permSpec.grantKeywords.isEmpty && permSpec.filter?.isNone &&
            (permSpec.anyManaColor || permSpec.anyManaType) &&
            !permSpec.landsAllowed && !permSpec.exileOnResolveInstead &&
            !permSpec.asAdventureOnly && !permSpec.grantCreatureHasteAndEndStepSacrifice &&
            permSpec.maxCasts? != some 0 && permSpec.maxTotalManaValue?.isNone &&
            eligible.size <= 1 && permSpec.duration == .untilEndOfTurn then
          g.grantWidowCast beneficiary eligible[0]? (cause := some cause)
        else if ids.isEmpty || permSpec.maxCasts? == some 0 then g
        else
          let (perm0, dur0) := resolvePlayPerm g env permSpec (beneficiaryOverride? := some beneficiary)
          let grantIds : Array ObjectId :=
            if permSpec.lesserMvThanOwnedCard then
              -- Triple Triad: you may play the card you own exiled this way and each other
              -- card exiled this way with lesser mana value than it.
              match liveObjs.find? (fun o => o.owner == ctx.controller) with
              | none => #[]
              | some ownCard =>
                let ownMv := g.objectManaValue ownCard
                eligible.filter fun id =>
                  (g.findObject? id).any fun o =>
                    o.owner == ctx.controller || g.objectManaValue o < ownMv
            else eligible
          let perm0 :=
            if permSpec.onePerNonlandCardType then
              { perm0 with onePerNonlandCardTypeGroup? := some (3000000000 + g.nextEffectId * 16) }
            else if permSpec.maxCasts? == some 1 && grantIds.size > 1 && perm0.onceSourceId?.isNone then
              { perm0 with onceSourceId? := some ⟨2000000000 + g.nextEffectId⟩ }
            else perm0
          grantIds.foldl (fun g id =>
            let inGy := (g.findObject? id).any (fun o => match o.zone with | .graveyard _ => true | _ => false)
            let perm1 := if inGy then { perm0 with fromGraveyard := true } else perm0
            let (perm, dur) : PlayPermission × EffectDuration :=
              match permSpec.duration with
              | .whileInZone _ .exile | .indefinite =>
                ({ perm1 with whileExiled := true }, EffectDuration.whileInZone id .exile)
              | _ => (perm1, dur0)
            let turnEnds :=
              match dur with
              | .untilEndOfNextTurnOf _ | .untilEndOfStepOnNextTurnOf _ _ => 2
              | .whileInZone _ .exile | .indefinite => 0
              | _ => 1
            g.createEffect (.playPermission id perm (turnEnds := turnEnds) (d := dur)) (cause := some cause)) g
    (g1, none)
  | .setChosenX objsExpr valExpr =>
    let newX := (EvalExpr.evalValue g env valExpr).toNat
    let objs := resolveLiveObjects g env objsExpr
    (objs.foldl (fun g o =>
      if o.zone == .stack then
        (g.change (.object o.id (.chosenX (some newX))))
          |>.logMsg s!"The value of X for {g.name o} becomes {newX}"
      else g) g, none)
  | .demonstrateCopy objsExpr =>
    let g1 :=
      if !g.stillInGame ctx.controller then g
      else
        let objs := resolveLiveObjects g env objsExpr
        match objs[0]? with
        | some spell =>
          if spell.zone == .stack then
            g.beginResolutionChoice ctx.controller
              (.chooseBool s!"may copy {g.name spell} (demonstrate), or decline"
                (kind := .demonstrateCopy spell.id))
              s!"{g.playerName ctx.controller} may copy {g.name spell} (demonstrate)"
          else
            g.logMsg s!"{g.name spell} is no longer on the stack"
        | none => g
    (g1, none)
  | .createNamedCopyAndMayCast options atRandom freeCast mustCast =>
    let g1 :=
      if !g.stillInGame ctx.controller || options.isEmpty then g
      else if atRandom || (options.size == 1 && (freeCast || mustCast)) then
        let chosenIdx : Nat :=
          if !atRandom || options.size ≤ 1 then 0
          else
            let h0 : UInt64 := (0x9e3779b97f4a7c15 ^^^ g.events.size.toUInt64 ^^^ g.nextObjectId.toUInt64 ^^^ g.timestamp.toUInt64) * 6364136223846793005 + 1442695040888963407
            (h0 % options.size.toUInt64).toNat
        match options[chosenIdx]? with
        | none => g
        | some chosen =>
          let copyId : ObjectId := ⟨g.nextObjectId⟩
          let copyObj : GameObject := {
            id := copyId
            printed := chosen.toCardDef
            owner := ctx.controller
            controller := some ctx.controller
            zone := .outside ctx.controller
            timestamp := g.timestamp + 1
            isCopy := true
          }
          let g0 := g.record (GameEvent.created g.turnNumber ctx.controller (g.snapshot copyObj) (cause := cause))
          let g0 := g0.logMsg s!"{g0.playerName ctx.controller} creates a copy of {chosen.name}"
          g0.change (.pending (.resolutionChoice ctx.controller (.castDuringResolution {
            eligible := #[copyId]
            withoutPaying := freeCast
            acceptSingle := true
            defaultTryCast := mustCast
            agentTryCast := true
            cleanup := .ceaseCopy
            prompt := if mustCast then s!"cast the copy of {chosen.name}"
              else s!"may cast the copy of {chosen.name} (accept/cast), or decline"
          })))
      else
        let srcId := ctx.sourceId.getD noSourceSentinelId
        let used : Array NamedCopyCard :=
          match ctx.sourceId.bind g.findObject? with
          | some o => o.status.chosenCopyNames
          | none =>
            -- CR 113.7a / Ruling 2468: if Garth left the battlefield before resolving,
            -- look up previously chosen names for this object instance from events.
            match ctx.sourceId with
            | none => #[]
            | some sid =>
              g.events.foldl (fun acc e =>
                match e.change with
                | .rules (.permanent (.chosenCopyName eo card)) =>
                  if eo.id == some sid && !acc.contains card then acc.push card else acc
                | _ => acc) #[]
        let remaining := options.filter (!used.contains ·)
        if remaining.isEmpty then
          g.logMsg s!"{g.playerName ctx.controller} has no remaining card names to choose for {g.effectSourceName ctx.sourceId}"
        else
          g.beginResolutionChoice ctx.controller
            (.chooseOption (.chooseNamedCopyCard srcId remaining))
            s!"{g.playerName ctx.controller} chooses a card name for {g.effectSourceName ctx.sourceId}"
    (g1, none)
  | .copySagaChapter sagaObj chapter =>
    let sagas := resolveLiveObjects g env sagaObj
    let g1 :=
      match sagas[0]? with
      | none => g
      | some saga =>
        let bc := g.baseCard saga
        let chapAb? := bc.triggeredAbilities.find? fun ab =>
          ab.chapterNumbers?.any (·.contains chapter)
        match chapAb? with
        | some ab =>
          let abId : ObjectId := ⟨g.nextObjectId⟩
          let abObj : GameObject := {
            id := abId
            printed := { name := s!"{bc.name} (Chapter {chapter} copy)" }
            owner := ctx.controller
            controller := some ctx.controller
            zone := .stack
            timestamp := g.timestamp + 1
            isCopy := true
            sourceId := some saga.id
            abilityEffect := some ab.effect
          }
          let g := g.record (GameEvent.created g.turnNumber ctx.controller (g.snapshot abObj) (cause := cause))
          let g := g.change (.pushStack { objectId := abId, controller := ctx.controller, targets := #[] })
          g.logMsg s!"{g.playerName ctx.controller} copies chapter {chapter} ability of {bc.name}"
        | none =>
          g.logMsg s!"{g.playerName ctx.controller} copies chapter {chapter} of {bc.name}"
    (g1, none)
  | .copyAllSpellsThenOtherAbilities =>
    -- Ulalek, Fused Atrocity (M3C): copy all spells you control on the stack first,
    -- then copy all other activated and triggered abilities you control (excluding the
    -- currently resolving ability itself), and allow choosing new targets for the copies.
    if !g.stillInGame ctx.controller then (g, none)
    else
      let selfResolvingId? := g.resolvingAbility <|> g.resolvingSpell
      let ctrlSpells : Array GameObject :=
        g.stack.filterMap fun se =>
          if se.controller == ctx.controller then
            (g.findObject? se.objectId).filter fun o =>
              o.zone == .stack && o.abilityEffect.isNone && o.triggeredAbility.isNone
          else none
      let ctrlAbilities : Array GameObject :=
        g.stack.filterMap fun se =>
          if se.controller == ctx.controller && some se.objectId != selfResolvingId? then
            (g.findObject? se.objectId).filter fun o =>
              o.zone == .stack && (o.abilityEffect.isSome || o.triggeredAbility.isSome)
          else none
      let (g1, spellCopies) := ctrlSpells.foldl (fun (acc : Game × Array ObjectId) sp =>
        let (gCur, _, cs) := copySingleStackOrCardCollecting acc.1 ctx.controller sp 1 cause
        (gCur, acc.2 ++ cs)) (g, #[])
      let (g2, allTargeted) := ctrlAbilities.foldl (fun (acc : Game × Array ObjectId) ab =>
        let (gCur, _, cs) := copySingleStackOrCardCollecting acc.1 ctx.controller ab 1 cause
        (gCur, acc.2 ++ cs)) (g1, spellCopies)
      let g3 :=
        if allTargeted.isEmpty then g2
        else
          g2.beginResolutionChoice ctx.controller (.retargetStackObjects allTargeted 0 #[] true)
            s!"{g2.playerName ctx.controller} may choose new targets for the copies"
      (g3, none)
  | .temptingOfferCopySpell _ | .copyForEachChosenTarget .. => (g, none)

def execStackWithConts (g : Game) (ctx : InterpCtx) (op : StackOp) :
    Game × Option StepOutcome × Array InterpCont :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  match op with
  | .counterStack objsExpr exileInstead ifPermCastFree (some pred) _ _ _ _ =>
    let objs := resolveLiveObjects g env objsExpr
    let (g1, cs) := execCounterStackMatchingLoopStep g ctx (objs.map (·.id)) exileInstead ifPermCastFree pred cause
    (g1, none, cs)
  | .counterStack objsExpr _ _ none includeAbilities true _ _ =>
    -- Transcendent Dragon (TDC ruling 6617): counter target spell; if countered this way,
    -- exile it instead of putting it into its owner's graveyard, and controller may cast it
    -- immediately without paying its mana cost (ignoring timing permissions).
    let isZoneQuery := match objsExpr with | .inZones .. => true | _ => false
    let objs := (resolveLiveObjects g env objsExpr).filter fun o =>
      o.zone == .stack &&
        (!isZoneQuery || includeAbilities || (o.abilityEffect.isNone && o.triggeredAbility.isNone))
    let (g1, exiledOrigIds) := objs.foldl (fun (acc : Game × Array ObjectId) o =>
      let (g, ids) := acc
      match g.findObject? o.id with
      | none => (g, ids)
      | some cur =>
        if cur.zone != .stack then (g, ids)
        else
          let isAb := cur.abilityEffect.isSome || cur.triggeredAbility.isSome
          if isAb then
            (g.counterStackSpell cur.id (controller := some ctx.controller), ids)
          else if g.isSpellUncounterable cur then
            (g.logMsg s!"{g.name cur} can't be countered", ids)
          else
            let nm := g.name cur
            let (g', _) := g.move cur.id .exile none
              (verb := some .counter) (actor := some ctx.controller) (cause := some cause)
            let g' :=
              if g'.sbaPaused then g'
              else if (g'.followMovedToZone? cur.id (· == .exile)).isSome then g'.logMsg s!"{nm} is exiled"
              else g'.logMsg s!"{nm} is countered"
            (g', ids.push cur.id)) (g, #[])
    let freeSpec : GrantPlayPermSpec := { freeCast := true, castNow := true, duration := .untilEndOfTurn }
    if exiledOrigIds.isEmpty then (g1, none, #[])
    else if g1.sbaPaused then
      (g1, none, #[.afterExileCastNow exiledOrigIds freeSpec cause])
    else
      let exiledCards := exiledOrigIds.foldl (fun acc oid =>
        acc ++ g1.followMovedAllToZone oid (· == .exile)) #[]
      if exiledCards.isEmpty then (g1, none, #[])
      else (offerResolutionCastOrPlay g1 env ctx exiledCards freeSpec cause, none, #[])
  | .copyStackObject objsExpr copiesExpr mayNewTargets copier? true nonlegendary enterMods? _ _ grantKeywordsToBoth _ _ addTypes =>
    let copiesN := (EvalExpr.evalValue g env copiesExpr).toNat
    if copiesN == 0 then (g, none, #[])
    else
      match resolveLivingPlayerOpt g env copier? ctx.controller with
      | none => (g, none, #[])
      | some copier =>
        let objs := resolveLiveObjects g env objsExpr
        if h0 : 0 < objs.size then
          if objs.size > 1 then
            let cands := objs.map (·.id)
            let g1 := g.beginResolutionChoice copier
              (.chooseObjects {
                candidates := cands
                prompt := "choose a card to copy"
                policy := .range 1 1 false
                defaultPick := .first 1
                action := .resumeInterp
              })
              s!"{g.playerName copier} chooses an exiled card to copy"
            (g1, none, #[.onObjectsChoice (.copyChosenLinkedCard copiesN mayNewTargets (some copier) cause nonlegendary enterMods?)])
          else
            (copySingleStackOrCard g copier (objs[0]'h0) copiesN mayNewTargets cause nonlegendary enterMods? grantKeywordsToBoth addTypes, none, #[])
        else (g, none, #[])
  | .chooseNewTargets objsExpr optional (some ftExpr) =>
    if !g.stillInGame ctx.controller then (g, none, #[])
    else
      match (resolveLiveObjects g env ftExpr)[0]? with
      | none => (g, none, #[])
      | some fixedPerm =>
        if !fixedPerm.isOnBattlefield then (g, none, #[])
        else
          let eligibleSpells := (resolveLiveObjects g env objsExpr).filter fun sp =>
            sp.zone == .stack &&
              match g.stackEntry? sp.id with
              | some se => !se.targets.isEmpty && g.canRetargetSpellToPermanent se sp fixedPerm
              | none => false
          if eligibleSpells.isEmpty then (g, none, #[])
          else if optional then
            let spName := (eligibleSpells[0]?.map g.name).getD "the spell"
            let g1 := g.beginResolutionChoice ctx.controller
              (.chooseBool s!"change the target of {spName} to {g.name fixedPerm}, or decline"
                (defaultAns := .acceptForAgent) (kind := .interp))
              s!"{g.playerName ctx.controller} may change the target of {spName} to {g.name fixedPerm}"
            (g1, none, #[.onBoolChoice (.stack (.chooseNewTargets objsExpr false (some ftExpr))) .noop])
          else
            let g1 := eligibleSpells.foldl (fun acc sp =>
              match acc.stackEntry? sp.id with
              | some se =>
                let newTgts := Array.replicate se.targets.size (.permanent fixedPerm.id)
                (acc.setStackEntryTargets sp.id newTgts se.dividedDamage).logMsg
                  s!"{acc.playerName ctx.controller} changes the target of {acc.name sp} to {acc.name fixedPerm}"
              | none => acc) g
            (g1, some { objects := eligibleSpells.map (·.id), succeeded := true }, #[])
  | .temptingOfferCopySpell tgtExpr =>
    -- Tempt with Mayhem (M3C): starting with the next opponent in APNAP order, each opponent
    -- may copy target instant/sorcery spell; then controller copies it 1 + accepted times.
    match (resolveLiveObjects g env tgtExpr).find? (·.zone == .stack) with
    | none => (g, none, #[])
    | some spell =>
      let opps := g.apnapOrder.filter (g.isLivingOpponentOf ctx.controller)
      (g, none, #[.ext (.temptingOfferCopySpellStep spell.id opps 0 0 cause none)])
  | .copyForEachChosenTarget spellExpr targetPred costPerTarget =>
    -- Feather, Radiant Arbiter (rulings 40, 68, 86, 93, 154, 171, 196, 201):
    -- choose any number of other legal creatures that spell could target and pay `costPerTarget`
    -- for each; copy that spell for each chosen creature, targeting that creature.
    if !g.stillInGame ctx.controller then (g, none, #[])
    else
      let rawSpells := resolveLiveObjects g env spellExpr
      let spell? : Option GameObject :=
        rawSpells[0]?.orElse fun _ =>
          if spellExpr == .triggerSubject then
            ctx.triggerSubjectId.bind g.lastKnownBefore? |>.bind fun eo =>
              if eo.zone == .stack then some (Game.damageSourceObjectFromLki eo) else none
          else none
      match spell? with
      | none => (g, none, #[])
      | some spell =>
        let origEntry? := g.lastKnownStackEntryOf? spell.id ctx.controller
        let origTargets := (origEntry?.map (·.targets)).getD #[]
        let spec := g.targetSpecOf spell
        let legalCand (c : GameObject) : Bool :=
          match origEntry? with
          | some oe =>
            if oe.targets.isEmpty then
              match spec.slots[0]? with
              | some slot0 => (g.legalTargetsForSlot ctx.controller slot0 (some spell.id) (some spell.id)).contains (.permanent c.id)
              | none => false
            else
              g.canRetargetSpellToPermanent { oe with controller := ctx.controller } spell c
          | none =>
            match spec.slots[0]? with
            | some slot0 => (g.legalTargetsForSlot ctx.controller slot0 (some spell.id) (some spell.id)).contains (.permanent c.id)
            | none => false
        let cands : Array ObjectId :=
          (g.battlefield.filter fun c =>
            EvalExpr.evalObjectPred g env (.live c) targetPred &&
              !origTargets.contains (.permanent c.id) &&
              legalCand c).map (·.id)
        if cands.isEmpty then (g, none, #[])
        else
          let g1 := g.beginResolutionChoice ctx.controller
            (.chooseObjects {
              candidates := cands
              prompt := s!"may choose any number of other creatures {g.name spell} could target (pay {costPerTarget.toInlinePhrase} for each), or decline"
              policy := .range 0 cands.size true
              defaultPick := .decline
              action := .copyForEachChosenTarget ctx.controller spell.id costPerTarget cause
              liveZone? := some .battlefield
            })
            s!"{g.playerName ctx.controller} may choose creatures to copy {g.name spell} onto"
          (g1, none, #[])
  | _ =>
    let (g1, ov?) := execStackNoPause g ctx env cause op
    (g1, ov?, #[])

def execStack (g : Game) (ctx : InterpCtx) (op : StackOp) : Game :=
  let (g1, _, conts) := execStackWithConts g ctx op
  if conts.isEmpty then g1
  else g1.chainTask (.interp { ctx, queue := #[], stack := conts })

end Game
end Mtg.Engine
