import Mtg.Engine.Game.TriggeredAbilities

/-!
# Spell resolution (CR 608)

Aura spells attaching as they resolve (CR 303.4), Adventure spells going
to exile (CR 716.3d), and `resolveTop` for the top of the stack.
-/

namespace Mtg.Engine
namespace Game

/-- CR 608.2b: an activated or triggered ability with targets whose targets are
all illegal doesn't resolve. Each announced target is checked against its own
non-skipped instance of “target”. -/
def abilityTargetsAllIllegal (g : Game) (controller : PlayerId) (obj : GameObject)
    (e : Option Effect) (t : Option TriggeredAbility)
    (targets : Array Target) (skippedOptionalSlots : Array Nat := #[]) : Bool :=
  let spec :=
    match e with
    | some eff => eff.effectiveTargetSpec
    | none =>
      match t with
      | some ab =>
        (g.expandEachOpponentEffect controller ab.effect (some obj.id) (sourceId := obj.sourceId)).effectiveTargetSpec
      | none => .none
  g.targetsAllIllegalForSpec controller spec targets
    (skippedOptionalSlots := skippedOptionalSlots)
    (sourceId := obj.sourceId)
    (stackSelfId := if obj.zone == .stack then some obj.id else none)

@[noinline] private def restoreDelayedStepEnv (g : Game)
    (entries : Array (VarId × StepOutcome))
    (triggerLkiObjects : Array (ObjectId × EventObject)) : Game :=
  let g := entries.foldl (fun acc (v, out) => acc.change (.bindStepOutcome v out)) g
  if triggerLkiObjects.isEmpty then g
  else g.modifyTopFrame fun f => { f with triggerLkiObjects := triggerLkiObjects }

@[noinline] private def resolveDelayedEndStepReturn (g : Game) (controller : PlayerId)
    (id : ObjectId) (tapped : Bool) (underController : Option PlayerId)
    (tappedIfPred? : Option ObjectPred) (enterCounters : Array (CounterKind × Nat))
    (ifEnteredUnderYourControl? : Option (ObjectId × CounterKind × Nat))
    (enterTransformed : Bool)
    (enterCountersIf : Array (ObjectPred × CounterKind × ValueExpr))
    (cause : EventCause) : Game :=
  match g.findObject? id with
  | none => g
  | some o =>
    if o.zone == .exile then
      let dstP := underController.getD o.owner
      if !g.stillInGame dstP || !g.stillInGame o.owner then
        g.logMsg s!"{g.name o} remains in its current zone (CR 800.4b)"
      else
        let isLand := g.isLand o
        let env : EvalEnv := { controller := controller }
        let enterTapped := tapped || tappedIfPred?.any fun pred =>
          EvalExpr.evalObjectPred g env (.live o) pred
        let condCtrs : Array (CounterKind × Nat) := enterCountersIf.filterMap fun (pred, ck, vExpr) =>
          if EvalExpr.evalObjectPred g env (.live o) pred then
            let n := (EvalExpr.evalValue g env vExpr).toNat
            if n > 0 then some (ck, n) else none
          else none
        let extraBag : CounterBag := (enterCounters ++ condCtrs).foldl (fun bag (k, n) => bag.add k n) #[]
        let (g', _) := g.putOntoBattlefield id dstP (tapped := enterTapped)
          (extraEntersWith := extraBag) (nightBack := enterTransformed) (cause := some cause)
        if g'.sbaPaused then
          g'.chainWork (.finishPostStep (.returnedBattlefieldEndStep id isLand))
        else
          match g'.followMovedToZone? id (· == .battlefield) with
          | some back =>
            let g' :=
              match back.attachedTo with
              | some hid =>
                let hostName := (g'.findObject? hid).map g'.name |>.getD "permanent"
                g'.logMsg s!"{g'.name back} returns to the battlefield attached to {hostName} (beginning of end step)"
              | none =>
                g'.logMsg s!"{g'.name back} returns to the battlefield (beginning of end step)"
            let g' :=
              match ifEnteredUnderYourControl? with
              | some (srcId, ck, n) =>
                if n > 0 && g'.controlledBy back controller then
                  match g'.findObject? srcId with
                  | some srcPerm =>
                    if srcPerm.isOnBattlefield then
                      (g'.addCounters srcPerm ck n (byPlayer := some controller) (cause := some cause))
                        |>.logMsg s!"{g'.playerName controller} puts {ck.countersPhrase n} on {g'.name srcPerm}"
                    else g'
                  | none => g'
                else g'
              | none => g'
            if g'.isLand back then g'.afterLandEnters back else g'.afterPermanentEnters back
          | none => g'
    else g

@[noinline] private def resolveDelayedExileOrSac (g : Game) (controller : PlayerId)
    (kind : DelayedTriggerKind) (cause : EventCause) : Game :=
  match kind with
  | .endStepExile id =>
    match g.findObject? id with
    | some o =>
      if o.isOnBattlefield && !g.cantSacrificeOrExileFromOwnTriggersRule controller o then
        let msg := s!"{g.name o} is exiled (beginning of end step)"
        let (g', _) := g.move id .exile none (cause := some cause)
        if g'.sbaPaused then
          g'.chainWork (.finishPostStep (.logExiledIfInExile id msg))
        else if (g'.followMovedToZone? id (· == .exile)).isSome then
          g'.logMsg msg
        else g'
      else g
    | none => g
  | .warpExile id =>
    match g.findObject? id with
    | some o =>
      if o.isOnBattlefield then
        let owner := o.owner
        let name := g.name o
        let (g', _) := g.move id .exile none (cause := some cause)
        if g'.sbaPaused then
          g'.chainWork (.finishPostStep (.finishWarpExile id owner name cause))
        else
          g'.finishWarpExile id owner name cause
      else g
    | none => g
  | .dashReturnToHand id =>
    match g.findObject? id with
    | some o =>
      if o.isOnBattlefield then
        let owner := o.owner
        let name := g.name o
        let (g', _) := g.move id (.hand owner) none (verb := some .returnToHand) (cause := some cause)
        g'.logMsg s!"{name} is returned to {g.playerName owner}'s hand (dash)"
      else g
    | none => g
  | .endStepDestroy id =>
    match g.findObject? id with
    | some o =>
      if o.isOnBattlefield then g.destroyPermanent o (cause := some cause) else g
    | none => g
  | .endStepSacrifice id =>
    match g.findObject? id with
    | some o =>
      if o.isOnBattlefield && g.controlledBy o controller &&
          !g.cantSacrificeObject controller o && !g.cantSacrificeOrExileFromOwnTriggersRule controller o then
        g.sacrificeToGraveyard o s!"{g.name o} is sacrificed" (cause := some cause)
      else g
    | none => g
  | .cleanupSacrifice id =>
    -- Necromancy: "the controller of the permanent it becomes sacrifices it at the beginning of the next cleanup step."
    match g.findObject? id with
    | some o =>
      if o.isOnBattlefield then
        let curCtrl := (g.controllerOf o).getD controller
        if !g.cantSacrificeObject curCtrl o && !g.cantSacrificeOrExileFromOwnTriggersRule curCtrl o then
          g.sacrificeToGraveyard o s!"{g.name o} is sacrificed (cleanup)" (cause := some cause)
        else g
      else g
    | none => g
  | .endStepSacrificeUnless id cond =>
    match g.findObject? id with
    | some o =>
      let env : EvalEnv := { controller, sourceId := some o.id }
      if o.isOnBattlefield && g.controlledBy o controller &&
          !g.cantSacrificeObject controller o && !g.cantSacrificeOrExileFromOwnTriggersRule controller o &&
          !EvalExpr.evalCondition g env cond then
        g.sacrificeToGraveyard o s!"{g.name o} is sacrificed" (cause := some cause)
      else g
    | none => g
  | .endStepExileUnless id cond srcId? =>
    match g.findObject? id with
    | some o =>
      -- LTR ruling 12974: evaluate `cond` only while the referenced source is still live on
      -- the battlefield; if the source already left (even as your Ring-bearer), exile the token.
      let keepCond : Bool :=
        match srcId?.bind g.findObject? with
        | some src =>
          src.isOnBattlefield &&
            EvalExpr.evalCondition g { controller, sourceId := some src.id } cond
        | none => false
      if o.isOnBattlefield && !keepCond && !g.cantSacrificeOrExileFromOwnTriggersRule controller o then
        let msg := s!"{g.name o} is exiled"
        let (g', _) := g.move id .exile none (cause := some cause)
        if g'.sbaPaused then
          g'.chainWork (.finishPostStep (.logExiledIfInExile id msg))
        else if (g'.followMovedToZone? id (· == .exile)).isSome then
          g'.logMsg msg
        else g'
      else g
    | none => g
  | .endOfCombatExile id =>
    match g.findObject? id with
    | some o =>
      if o.isOnBattlefield && !g.cantSacrificeOrExileFromOwnTriggersRule controller o then
        let msg := s!"{g.name o} is exiled (end of combat)"
        let (g', _) := g.move id .exile none (cause := some cause)
        if g'.sbaPaused then
          g'.chainWork (.finishPostStep (.logExiledIfInExile id msg))
        else if (g'.followMovedToZone? id (· == .exile)).isSome then
          g'.logMsg msg
        else g'
      else g
    | none => g
  | .endOfCombatSacrifice id =>
    match g.findObject? id with
    | some o =>
      if o.isOnBattlefield && g.controlledBy o controller &&
          !g.cantSacrificeObject controller o && !g.cantSacrificeOrExileFromOwnTriggersRule controller o then
        g.sacrificeToGraveyard o s!"{g.name o} is sacrificed (end of combat)" (cause := some cause)
      else g
    | none => g
  | .endStepGraveReturn id who =>
    match g.findObject? id with
    | some o =>
      if o.zone == .graveyard o.owner && isDiscardableCard o && g.stillInGame who then
        let isLand := g.isLand o
        let (g', _) := g.putOntoBattlefield id who (cause := some cause)
        if g'.sbaPaused then
          g'.chainWork (.finishPostStep (.returnedToBattlefield id isLand))
        else
          match g'.followMovedToZone? id (· == .battlefield) with
          | some back =>
            let g' :=
              match back.attachedTo with
              | some hid =>
                let hostName := (g'.findObject? hid).map g'.name |>.getD "permanent"
                g'.logMsg s!"{g'.name back} returns to the battlefield attached to {hostName}"
              | none =>
                g'.logMsg s!"{g'.name back} returns to the battlefield"
            if g'.isLand back then g'.afterLandEnters back else g'.afterPermanentEnters back
          | none => g'
      else g
    | none => g
  | _ => g

@[noinline] private def resolveDelayedCastOrCopy (g : Game) (controller : PlayerId)
    (kind : DelayedTriggerKind) (cause : EventCause) (causeId : Option ObjectId) : Game :=
  match kind with
  | .copyNextInstantSorceryThisTurn _ =>
    -- CR 707.10a / Mercurial Spelldancer ruling (15300): if the triggering spell was countered
    -- or otherwise left the stack before the delayed trigger resolves, still copy it using its
    -- last known information on the stack.
    let spell? : Option GameObject :=
      match causeId.bind g.findObject? with
      | some spell => if spell.zone == .stack then some spell else none
      | none =>
        causeId.bind g.lastKnownBefore? |>.bind fun eo =>
          if eo.zone == .stack then some (Game.damageSourceObjectFromLki eo) else none
    match spell? with
    | some spell =>
      let (g, copyId?) := g.copyStackSpellWithId spell controller (cause := some cause)
      match copyId? with
      | some copyId => g.offerSpellRetarget controller copyId 0
      | none => g
    | none => g
  | .reboundCast oid =>
    if !g.stillInGame controller then g
    else if g.castSpellsOnlyAsSorcery controller then
      g.logMsg s!"{g.playerName controller} can't cast spells while a spell or ability is resolving (sorcery-speed restriction)"
    else
      match g.findObject? oid with
      | some o =>
        if o.zone == .exile && isCastableObject o && !g.isLand o then
          g.beginResolutionChoice controller
            (.castDuringResolution (.exileCasts #[oid] 1))
            s!"{g.playerName controller} may cast {g.name o} from exile without paying its mana cost"
        else g
      | none => g
  | .paradigmCast cardName snapshot =>
    if !g.stillInGame controller then g
    else
      let copyId : ObjectId := ⟨g.nextObjectId⟩
      let copyObj : GameObject := {
        id := copyId
        printed := { snapshot with
          isToken := false
          otherFace := snapshot.otherFace.map (fun f => { f with isToken := false }) }
        owner := controller
        controller := some controller
        zone := .exile
        timestamp := g.timestamp + 1
        isCopy := true
      }
      let g := g.record (GameEvent.created g.turnNumber controller (g.snapshot copyObj) (cause := cause))
      g.beginResolutionChoice controller
        (.castDuringResolution {
          eligible := #[copyId]
          withoutPaying := true
          acceptSingle := true
          defaultTryCast := false
          agentTryCast := true
          ceaseCopiesOnFinish := true
          filter := .any
          prompt := s!"may cast the copy of {cardName} without paying its mana cost (accept/cast or decline)"
        })
        s!"{g.playerName controller} may cast a copy of {cardName} from exile without paying its mana cost (paradigm)"
  | .suspendCast oid =>
    if !g.stillInGame controller then g
    else if g.castSpellsOnlyAsSorcery controller then
      g.logMsg s!"{g.playerName controller} can't cast suspended spell while an ability is resolving (sorcery-speed restriction)"
    else
      match g.findObject? oid with
      | some o =>
        if o.zone == .exile && isCastableObject o && !g.isLand o then
          g.beginResolutionChoice controller
            (.castDuringResolution (.suspended oid))
            s!"{g.playerName controller} may cast suspended {g.name o} from exile without paying its mana cost (CR 702.62a)"
        else g
      | none => g
  | .miracleCast oid cost =>
    if !g.stillInGame controller then g
    else if g.castSpellsOnlyAsSorcery controller then
      g.logMsg s!"{g.playerName controller} can't cast miracle spell while an ability is resolving (sorcery-speed restriction)"
    else
      match g.findObject? oid with
      | some o =>
        if o.zone == .hand controller && isCastableObject o && !g.isLand o then
          g.beginResolutionChoice controller
            (.castDuringResolution {
              eligible := #[oid]
              withoutPaying := false
              altCostSpec? := some cost
              acceptSingle := true
              defaultTryCast := false
              prompt := s!"cast {g.name o} for its miracle cost ({cost.toNotation}) (accept), or decline"
            })
            s!"{g.playerName controller} may cast {g.name o} for its miracle cost ({cost.toNotation}) (CR 702.94a)"
        else g
      | none => g
  | .madnessCast oid costs =>
    if !g.stillInGame controller then g
    else
      match g.findObject? oid with
      | some o =>
        if o.zone != .exile then g
        else
          let owner := o.owner
          let moveToGy (g : Game) : Game :=
            let nm := g.name o
            let (g', _) := g.move oid (.graveyard owner) none (cause := some cause)
            g'.logMsg s!"{nm} is put into {g'.playerName owner}'s graveyard (madness, CR 702.35a)"
          if costs.isEmpty || !isCastableObject o || g.isLand o || g.castSpellsOnlyAsSorcery controller then
            moveToGy g
          else if h1 : costs.size = 1 then
            let cost := costs[0]'(by omega)
            g.beginResolutionChoice controller
              (.castDuringResolution {
                eligible := #[oid]
                withoutPaying := false
                altCostSpec? := some cost
                acceptSingle := true
                defaultTryCast := false
                madnessFallbackOwner? := some owner
                prompt := s!"cast {g.name o} for its madness cost ({cost.toNotation}) (accept), or decline"
              })
              s!"{g.playerName controller} may cast {g.name o} for its madness cost ({cost.toNotation}) (CR 702.35a)"
          else
            g.beginResolutionChoice controller
              (.chooseOption (.madnessCost oid costs owner cause))
              s!"{g.playerName controller} may cast {g.name o} for its madness cost (CR 702.35a)"
      | none => g
  | .siegeDefeated oid =>
    if !g.stillInGame controller then g
    else
      match g.findObject? oid with
      | some o =>
        if !o.isOnBattlefield then g
        else
          let nm := g.name o
          let (g', exId) := g.move oid .exile none (verb := some .exile) (actor := some controller) (cause := some cause)
          let g' := g'.logMsg s!"{nm} is exiled (Siege defeated, CR 310.12b)"
          if g'.castSpellsOnlyAsSorcery controller then g'
          else
            match g'.findObject? exId with
            | some exObj =>
              if exObj.zone == .exile && exObj.printed.otherFace.isSome && isCastableObject exObj then
                g'.beginResolutionChoice controller
                  (.castDuringResolution {
                    eligible := #[exId]
                    withoutPaying := true
                    castTransformed := true
                    acceptSingle := true
                    defaultTryCast := true
                    agentTryCast := true
                    prompt := s!"cast {nm} transformed without paying its mana cost (accept), or decline"
                  })
                  s!"{g'.playerName controller} may cast {nm} transformed without paying its mana cost (CR 310.12b)"
              else g'
            | none => g'
      | none => g
  | _ => g

@[noinline] private def resolveDelayedGeneric (g : Game) (controller : PlayerId)
    (pat : TriggerPattern) (eff : Effect) (capTgts : Array Target)
    (capSlots : Array (Array Target)) (cause : EventCause)
    (causeId sourceId : Option ObjectId) (targets : Array Target)
    (stepEnv : Array (VarId × StepOutcome))
    (triggerLkiObjects : Array (ObjectId × EventObject)) : Game :=
  if !g.stillInGame controller then g
  else
    -- CR 400.7c / 400.7e: when a look-back zone-change delayed trigger (e.g.
    -- "when that creature dies this turn") fires, follow the died object one hop
    -- into the public zone it entered so nested effects / delayed triggers can
    -- reference it there, without tracking past subsequent zone changes.
    let (effCapTgts, effCapSlots, effStepEnv) :=
      if pat.usesLookBack then
        match causeId.bind fun oid =>
            (g.followMovedToZone? oid (fun
              | .graveyard _ | .exile | .hand _ | .library _ => true
              | _ => false)).map (oid, ·) with
        | some (oldId, afterObj) =>
          let newTgt : Target :=
            if afterObj.isOnBattlefield then .permanent afterObj.id else .card afterObj.id
          let remapTgt : Target → Target
            | .permanent tid => if tid == oldId then newTgt else .permanent tid
            | .card tid => if tid == oldId then newTgt else .card tid
            | other => other
          let remapEnv : Array (VarId × StepOutcome) :=
            stepEnv.map fun (v, out) =>
              (v, { out with objects := out.objects.map fun id => if id == oldId then afterObj.id else id })
          (capTgts.map remapTgt, capSlots.map (·.map remapTgt), remapEnv)
        | none => (capTgts, capSlots, stepEnv)
      else (capTgts, capSlots, stepEnv)
    let (runTargets, presetSlots?) : Array Target × Option (Array (Array Target)) :=
      if !targets.isEmpty then (targets, none)
      else if !effCapSlots.isEmpty then (effCapTgts, some effCapSlots)
      else if !effCapTgts.isEmpty then (effCapTgts, some (effCapTgts.map fun t => #[t]))
      else (#[], none)
    let run (g : Game) : Game :=
      g.withContinuationFrame fun g =>
        let g := restoreDelayedStepEnv g effStepEnv triggerLkiObjects
        g.applyUnifiedAbility controller eff runTargets sourceId (presetTargetSlots? := presetSlots?)
    if g.currentBatch.isSome then run g
    else g.withBatch (some cause) run

/-- Resolve a CR 603.7 delayed triggered ability on the stack. -/
def resolveDelayedTrigger (g : Game) (controller : PlayerId) (kind : DelayedTriggerKind)
    (cause : EventCause) (causeId : Option ObjectId := none)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (stepEnv : Array (VarId × StepOutcome) := #[])
    (triggerLkiObjects : Array (ObjectId × EventObject) := #[]) : Game :=
  match kind with
  | .speedIncrease p =>
    if !g.stillInGame p then g
    else
      match (g.findPlayer? p).bind (·.speed) with
      | some s =>
        if s < 4 then
          let next := s + 1
          (g.record (GameEvent.speedSet g.turnNumber p next (cause := .gameRule .speedIncrease)))
            |>.logMsg s!"{g.playerName p}'s speed increases to {next} (CR 702.179d)"
        else g
      | none => g
  | .atNextStep _ eff | .onAttackThisTurn eff =>
    if !g.stillInGame controller then g
    else
      let run (g : Game) : Game :=
        g.withContinuationFrame fun g =>
          let g := restoreDelayedStepEnv g stepEnv triggerLkiObjects
          g.applyUnifiedAbility controller eff targets sourceId
      if g.currentBatch.isSome then run g
      else g.withBatch (some cause) run
  | .endStepReturn id tapped underController tappedIfPred? enterCounters ifEnteredUnderYourControl? enterTransformed enterCountersIf =>
    resolveDelayedEndStepReturn g controller id tapped underController tappedIfPred? enterCounters ifEnteredUnderYourControl? enterTransformed enterCountersIf cause
  | .devourerFirstUpkeep owner lookCount keepTopCount =>
    if !g.stillInGame owner then g
    else
      let eff : Effect := {
        body := .player (.inspectLibrary {
          source := .topCards .you (.const (Int.ofNat lookCount)) false
          action := .takeMatching .anyObject (.upTo (.const (Int.ofNat keepTopCount))) (.library .owner .top)
          rest := .exile
          chooser := .you
        })
      }
      let run (g : Game) : Game :=
        g.withContinuationFrame fun g =>
          g.applyUnifiedAbility owner eff #[] sourceId
      if g.currentBatch.isSome then run g
      else g.withBatch (some cause) run
  | .endStepReturnUnlessPays id cost tapped underController =>
    match g.findObject? id with
    | none => g
    | some o =>
      if o.zone != .exile then g
      else
        let dstP := underController.getD o.owner
        if !g.stillInGame dstP || !g.stillInGame o.owner then
          g.logMsg s!"{g.name o} remains in its current zone (CR 800.4b)"
        else
          let underSpec : DestOwnerSpec :=
            if underController == some controller then .controller else .owner
          let vid : VarId := ⟨stepEnv.size + 100⟩
          let eff : Effect := {
            body := .unlessPays .you cost
              (.moveZone (.stepObjects vid) (.battlefield underSpec) .put { tapped })
          }
          let envEntries := stepEnv.push (vid, { objects := #[id], succeeded := true })
          let run (g : Game) : Game :=
            g.withContinuationFrame fun g =>
              let g := restoreDelayedStepEnv g envEntries triggerLkiObjects
              g.applyUnifiedAbility controller eff #[] sourceId
          if g.currentBatch.isSome then run g
          else g.withBatch (some cause) run
  | .atOwnersNextDeclareAttackers id tapped attacking cantBeBlocked =>
    match g.findObject? id with
    | none => g
    | some o =>
      if o.zone != .exile then g
      else if !g.stillInGame o.owner then
        g.logMsg s!"{g.name o} remains in its current zone (CR 800.4b)"
      else
        let vid : VarId := ⟨stepEnv.size + 100⟩
        let vid2 : VarId := ⟨stepEnv.size + 101⟩
        let retI : Instruction :=
          .moveZone (.stepObjects vid) (.battlefield .owner) .put { tapped, attacking }
        let body : Instruction :=
          if cantBeBlocked then
            .bind vid2 retI (Instruction.cantBeBlocked (.stepObjects vid2) .untilEndOfCombat)
          else retI
        let eff : Effect := { body }
        let envEntries := stepEnv.push (vid, { objects := #[id], succeeded := true })
        let run (g : Game) : Game :=
          g.withContinuationFrame fun g =>
            let g := restoreDelayedStepEnv g envEntries triggerLkiObjects
            g.applyUnifiedAbility controller eff #[] sourceId
        if g.currentBatch.isSome then run g
        else g.withBatch (some cause) run
  | .endStepExile .. | .warpExile .. | .dashReturnToHand .. | .endStepDestroy .. | .endStepSacrifice .. | .cleanupSacrifice .. | .endStepSacrificeUnless .. | .endStepExileUnless ..
  | .endOfCombatExile .. | .endOfCombatSacrifice .. | .endStepGraveReturn .. =>
    resolveDelayedExileOrSac g controller kind cause
  | .copyNextInstantSorceryThisTurn .. | .reboundCast .. | .paradigmCast .. | .suspendCast .. | .miracleCast ..
  | .madnessCast .. | .siegeDefeated .. =>
    resolveDelayedCastOrCopy g controller kind cause causeId
  | .generic pat _ _ eff _ _ capTgts capSlots =>
    resolveDelayedGeneric g controller pat eff capTgts capSlots cause
      causeId sourceId targets stepEnv triggerLkiObjects

/-- Step through `modeEffects` in printed order (each with its own slice of
`remainingTargets`), pausing and chaining `.continueSpellModes` if any mode opens
a pending choice or `--norandom` request. -/
partial def runSpellModesAndEmpower (g : Game) (controller : PlayerId)
    (modeEffects : Array Effect) (remainingTargets : Array Target)
    (castFromGraveyard kicked giftPromised : Bool) (chosenX : Option Nat)
    (sourceId : Option ObjectId)
    (skippedOptionalSlots : Array Nat := #[])
    (lastKnownPower : Option Int := none)
    (lastKnownToughness : Option Int := none) : Game :=
  g.withTaskScope fun g =>
  match modeEffects[0]? with
  | none => g
  | some e =>
    let e := g.expandEachOpponentEffect controller e
      (if g.resolvingAbility.isSome then g.resolvingAbility else g.resolvingSpell)
      (sourceId := sourceId)
    let restModes := modeEffects.extract 1 modeEffects.size
    let modeSlots :=
      if !e.requiresTarget then 0
      else (modeTargetSpec e).totalPositions
    let curSkipped := skippedOptionalSlots.filter (· < modeSlots)
    let skippedHere := curSkipped.size
    let restSkipped :=
      skippedOptionalSlots.filterMap (fun s => if s >= modeSlots then some (s - modeSlots) else none)
    let n := Nat.min remainingTargets.size (modeSlots - skippedHere)
    let n := if restModes.isEmpty then remainingTargets.size else n
    let curTargets := remainingTargets.extract 0 n
    let restTargets := remainingTargets.extract n remainingTargets.size
    let g :=
      if g.continuations.isEmpty then g
      else g.change (.resolvingSkippedSlots curSkipped)
    let pendingBefore := g.pending
    let randomBefore := g.afterRandom
    let sbaBefore := g.scopedSbaFixpointCount
    let g :=
      if g.resolvingAbility.isSome then
        g.applyUnifiedAbility controller e curTargets sourceId lastKnownPower
          (chosenX := chosenX) (lastKnownToughness := lastKnownToughness)
      else
        g.applyUnified controller e curTargets
          (castFromGraveyard := castFromGraveyard)
          (kicked := kicked)
          (giftPromised := giftPromised)
          (chosenX := chosenX)
          (sourceId := sourceId)
          (lastKnownPower := lastKnownPower)
          (lastKnownToughness := lastKnownToughness)
    if restModes.isEmpty then g
    else if (g.pending != pendingBefore && g.pending != .none) ||
        (g.afterRandom != randomBefore && g.afterRandom != .none) ||
        g.scopedSbaFixpointCount > sbaBefore then
      g.chainWork
        (.continueSpellModes controller restModes restTargets
          castFromGraveyard kicked giftPromised chosenX sourceId
          restSkipped lastKnownPower lastKnownToughness)
    else
      g.runSpellModesAndEmpower controller restModes restTargets
        castFromGraveyard kicked giftPromised chosenX sourceId
        restSkipped lastKnownPower lastKnownToughness

@[noinline] private def runWithResolutionFrame (g : Game) (drain : TrampolineDrain)
    (frame : ContinuationFrame) (body : Game → Game) : Game :=
  let (g, stop, _) := g.withProtectedTaskPrefix fun g =>
    let g := g.change (.pushContinuationFrame frame)
    let g := g.pushTask (.driver .finishResolution)
    g.withFreshTaskScope fun g => (body g, ())
  drain g stop

@[noinline] private def fizzleAbilityOnStack (g : Game) (ctxSrc : Option ObjectId)
    (entry : StackEntry) (obj : GameObject) (intervening : Bool) : Game :=
  let g := g.withResolvingContext ctxSrc entry.controller fun g =>
    let g := g.record (GameEvent.removedOnResolution g.turnNumber (g.snapshot obj))
    if intervening then
      g.logMsg "The intervening condition is no longer true. The ability doesn't resolve."
    else
      let g := entry.targets.foldl (fun (g : Game) (tg : Target) => g.illegalAbilityTarget tg) g
      g.logMsg s!"{g.name obj} doesn't resolve because all its targets are illegal (CR 608.2b)"
  g.ceaseToExist obj.id (cause := some (.gameRule .abilityFinishedResolving))

@[noinline] private def resolveTopDelayedTrigger (g : Game) (drain : TrampolineDrain)
    (entry : StackEntry) (obj : GameObject) (ctxSrc : Option ObjectId)
    (resolvingModes? : Option (Array Nat))
    (dtKind : DelayedTriggerKind) (dtCause : EventCause) : Game :=
  let dtFizzles : Bool :=
    match dtKind with
    | .onAttackThisTurn eff | .atNextStep _ eff
    | .generic _ _ _ eff _ _ _ _ =>
      g.abilityTargetsAllIllegal entry.controller obj (some eff) none entry.targets
        entry.skippedOptionalSlots
    | _ => false
  let dtInterveningFails : Bool :=
    match dtKind with
    | .speedIncrease p =>
      match (g.findPlayer? p).bind (·.speed) with
      | some s => !(s < 4)
      | none => true
    | .generic _ _ (some cond) _ _ _ capTgts capSlots =>
      let mc : TriggerMatchCtx := {
        targets := if !entry.targets.isEmpty then entry.targets else capTgts
        targetSlots := if !entry.targets.isEmpty then #[] else capSlots
        stepEnv := entry.delayedStepEnv
      }
      let srcObj? := obj.sourceId.bind fun sid =>
        (g.findLiveSourceObject? sid).orElse fun _ =>
          (g.lastKnownBefore? sid).map (lkiEventObjectAsGameObject ·)
      let causeObj? := obj.triggerCauseId.bind fun cid =>
        (g.findObject? cid).orElse fun _ =>
          (g.lastKnownBefore? cid).map (lkiEventObjectAsGameObject ·)
      !g.evalTriggerCond entry.controller srcObj? causeObj? cond (matchCtx? := some mc)
        (causeController := obj.triggerCauseController)
    | _ => false
  if dtFizzles then
    fizzleAbilityOnStack g ctxSrc entry obj false
  else if dtInterveningFails then
    fizzleAbilityOnStack g ctxSrc entry obj true
  else
    let snap := g.snapshot obj
    runWithResolutionFrame g drain {
      resolvingContext := some (ctxSrc, entry.controller)
      resolvingAbility := some obj.id
      resolvingSkippedSlots := entry.skippedOptionalSlots
      resolvingModes := resolvingModes?
      stepEnv := entry.delayedStepEnv
      triggerLkiObjects := entry.triggerLkiObjects
      resolutionFinish := some (.ability obj.id snap entry.controller obj.sourceId) } fun g =>
        g.withBatch (some dtCause) (fun g =>
          g.resolveDelayedTrigger entry.controller dtKind dtCause obj.triggerCauseId obj.sourceId
            entry.targets entry.delayedStepEnv entry.triggerLkiObjects)

@[noinline] private def resolveTopAbilityEffect (g : Game) (drain : TrampolineDrain)
    (entry : StackEntry) (obj : GameObject) (ctxSrc : Option ObjectId)
    (resolvingModes? : Option (Array Nat)) (e0 : Effect) : Game :=
  let e := g.expandEachOpponentEffect entry.controller e0 (some obj.id) (sourceId := obj.sourceId)
  let runAbilityBody (g : Game) : Game :=
    let chosenX :=
      (g.chosenXOf? obj.id).orElse (fun _ =>
        obj.sourceId.bind (fun sid => (g.monstrosityXOf? sid).orElse (fun _ => g.chosenXOf? sid)))
    let trigModes := g.triggerModesOf obj
    if !entry.extraModes.isEmpty && !trigModes.isEmpty then
      let modeEffects :=
        ((entry.chosenMode.toArray ++ entry.extraModes).qsort (· < ·)).filterMap fun i =>
          trigModes[i]?
      g.runSpellModesAndEmpower entry.controller modeEffects entry.targets
        false false false chosenX obj.sourceId entry.skippedOptionalSlots
        entry.lastKnownPower entry.lastKnownToughness
    else
      g.applyUnifiedAbility entry.controller e entry.targets obj.sourceId
        entry.lastKnownPower chosenX (lastKnownToughness := entry.lastKnownToughness)
  let allIllegal :=
    g.abilityTargetsAllIllegal entry.controller obj (some e) obj.triggeredAbility entry.targets
      entry.skippedOptionalSlots
  if allIllegal then
    fizzleAbilityOnStack g ctxSrc entry obj false
  else
    let interveningFails :=
      match obj.triggeredAbility with
      | some t =>
        !obj.isReflexive &&
          !g.triggerInterveningHolds entry.controller t obj.sourceId
            entry.targets entry.lastKnownPower obj.triggerCauseId obj.triggerCauseStatus
      | none => false
    if interveningFails then
      fizzleAbilityOnStack g ctxSrc entry obj true
    else
      let snap := g.snapshot obj
      runWithResolutionFrame g drain {
        resolvingContext := some (ctxSrc, entry.controller)
        resolvingAbility := some obj.id
        resolvingDivision := entry.dividedDamage
        resolvingSkippedSlots := entry.skippedOptionalSlots
        resolvingModes := resolvingModes?
        stepEnv := entry.delayedStepEnv
        triggerLkiObjects := entry.triggerLkiObjects
        resolutionFinish := some (.ability obj.id snap entry.controller obj.sourceId) } runAbilityBody

@[noinline] private def resolveTopTriggeredAbility (g : Game) (drain : TrampolineDrain)
    (entry : StackEntry) (obj : GameObject) (ctxSrc : Option ObjectId)
    (resolvingModes? : Option (Array Nat)) (t : TriggeredAbility) : Game :=
  if g.abilityTargetsAllIllegal entry.controller obj none (some t) entry.targets
      entry.skippedOptionalSlots then
    fizzleAbilityOnStack g ctxSrc entry obj false
  else if !obj.isReflexive &&
      !g.triggerInterveningHolds entry.controller t obj.sourceId
        entry.targets entry.lastKnownPower obj.triggerCauseId obj.triggerCauseStatus then
    fizzleAbilityOnStack g ctxSrc entry obj true
  else
    let sagaChapter := t.chapterNumbers?.bind (·[0]?)
    let snap := g.snapshot obj
    let srcName := (g.name obj).replace "'s ability" ""
    runWithResolutionFrame g drain {
      resolvingContext := some (ctxSrc, entry.controller)
      resolvingAbility := some obj.id
      resolvingDivision := entry.dividedDamage
      resolvingSkippedSlots := entry.skippedOptionalSlots
      resolvingModes := resolvingModes?
      stepEnv := entry.delayedStepEnv
      triggerLkiObjects := entry.triggerLkiObjects
      resolutionFinish := some (.ability obj.id snap entry.controller obj.sourceId sagaChapter) } fun g =>
        let g :=
          if t.pattern == TriggerPattern.thisEnters &&
              t.interveningIf? == some (.castPred (.giftPromised .this)) &&
              (match t.effect.body with
               | .create (.tokens (.triggerPlayer .giftOpponent) ..)
               | .player (.drawCards (.triggerPlayer .giftOpponent) ..)
               | .turn (.extraTurn (.triggerPlayer .giftOpponent) ..) => true
               | _ => false) then
            match obj.sourceId.bind g.giftPromisedTo? with
            | some to =>
              -- CR 702.174c / Ruling 9412: record `gaveGift` upon trigger resolution even
              -- if `to` has left the game (CR 800.4); the gift effect itself no-ops when
              -- `.triggerPlayer .giftOpponent` evaluates to `#[]`.
              g.record (GameEvent.gaveGift g.turnNumber entry.controller to
                (cause := some (g.resolvingOrRuleCause entry.controller)))
            | none => g
          else g
        g.applyTriggeredAbility entry.controller t obj.sourceId
          entry.targets entry.dividedDamage entry.lastKnownPower entry.lastKnownToughness srcName

@[noinline] private def spellAuraTargetsAllIllegal (g : Game) (entry : StackEntry)
    (obj : GameObject) : Bool :=
  g.isAura obj && !entry.targets.isEmpty &&
    !entry.targets.any fun
      | Target.permanent tid =>
        match g.findObject? tid with
        | some host =>
          let effCtrl := (g.controllerOf obj).getD entry.controller
          let auraAsPerm := { obj with controller := some effCtrl }
          host.isOnBattlefield &&
            g.canBeTargetedBy effCtrl host (some obj.id) &&
            g.auraObjCanEnchant host auraAsPerm
        | none => false
      | Target.card tid =>
        match g.findObject? tid with
        | some host =>
          let effCtrl := (g.controllerOf obj).getD entry.controller
          let auraAsPerm := { obj with controller := some effCtrl }
          g.auraObjCanEnchant host auraAsPerm
        | none => false
      | Target.player pid =>
        let effCtrl := (g.controllerOf obj).getD entry.controller
        let auraAsPerm := { obj with controller := some effCtrl }
        g.playerCanBeTargetedBy effCtrl pid (some obj.id) &&
          g.auraObjCanEnchantPlayer pid auraAsPerm

@[noinline] private def overloadRewriteSpellEffect (isOverloaded : Bool) (eff : Effect) : Effect :=
  if !isOverloaded || eff.targets.slots.isEmpty then eff
  else
    let slotObjExpr (idx : Nat) : Option ObjectExpr :=
      match eff.targets.slots[idx]? with
      | some slot =>
        match slot.domain with
        | .object zs pred => some (.inZones zs pred)
        | _ => none
      | none => none
    let tr : AstTransform := {
      expr := {
        onObjectExpr := fun oe =>
          match oe with
          | .target i => (slotObjExpr i).getD oe
          | .allTargets =>
            let exprs := (List.range eff.targets.slots.size).toArray.filterMap slotObjExpr
            match exprs.toList with
            | [e] => e
            | _ :: _ => .union exprs
            | [] => oe
          | other => other
      }
    }
    { eff with targets := .none, body := tr.mapInstruction eff.body }

@[noinline] private def fizzleSpellOnStack (g : Game) (entry : StackEntry)
    (obj : GameObject) (auraTargetsAllIllegal : Bool) : Game :=
  let finishCause :=
    some (EventCause.gameRule
      (if auraTargetsAllIllegal then .permanentSpellResolved
       else .instantOrSorceryFinishedResolving))
  let g := g.record (GameEvent.removedOnResolution g.turnNumber (g.snapshot obj)
    (cause := finishCause))
  let g := entry.targets.foldl (fun g t => g.illegalAbilityTarget t) g
  let g := g.logMsg
    s!"{g.name obj} doesn't resolve because all its targets are illegal (CR 608.2b)"
  -- CR 702.34a / 702.180a / 702.127a / 702.133a: spells cast via Flashback, Harmonize, Aftermath, or Jump-start are exiled.
  let hasFlashback := g.castViaFlashback obj
  let hasHarmonize := g.castViaHarmonize obj
  let hasAftermath := g.castViaAftermath obj
  let hasJumpStart := g.castViaJumpStart obj
  if obj.isCopy then
    let copyMsg :=
      if auraTargetsAllIllegal then
        s!"{g.name obj} ceases to exist (illegal Aura target, CR 704.5e)"
      else
        s!"The copy of {g.name obj} ceases to exist (CR 704.5e)"
    (g.ceaseToExist obj.id (cause := some (.stateBased .copyOutsideStackOrBf))).logMsg copyMsg
  else if hasFlashback || hasHarmonize || hasAftermath || hasJumpStart then
    let tag :=
      if hasFlashback then "flashback"
      else if hasHarmonize then "harmonize"
      else if hasAftermath then "aftermath"
      else "jump-start"
    let msg := s!"{g.name obj} is exiled ({tag})"
    let (g, _) := g.move obj.id .exile none (cause := finishCause)
    if let .chooseReplacement .. := g.pending then
      g.chainWork (.finishPostStep (.logExiledIfInExile obj.id msg))
    else if (g.followMovedToZone? obj.id (· == .exile)).isSome then
      g.logMsg msg
    else g
  else if auraTargetsAllIllegal then
    g.moveToOwnerGraveyard obj s!"{g.name obj} goes to the graveyard (illegal Aura target)"
      (cause := finishCause)
  else
    -- An Adventure that doesn't resolve isn't exiled (ruling 5).
    let permName := (obj.adventurerCard.map (·.combinedName)).getD (g.name obj)
    g.moveToOwnerGraveyard obj s!"{permName} goes to the graveyard"
      (cause := finishCause)

@[noinline] private def resolveTopSpell (g : Game) (drain : TrampolineDrain)
    (entry : StackEntry) (obj : GameObject) (ctxSrc : Option ObjectId) : Game :=
  -- CR 112.2 / 613.1b: a Layer-2 control-changing effect on a stack spell (e.g. Commandeer)
  -- changes who controls the spell as it checks target legality, resolves, and enters.
  let effCtrl := (g.controllerOf obj).getD entry.controller
  let entry := { entry with controller := effCtrl }
  -- CR 608.2b / 608.3b: an instant, sorcery, or targeted Aura spell whose
  -- targets are all illegal doesn't resolve, so none of its effects happen
  -- (rulings 734 / 749). Each target is checked against its own non-skipped slot.
  let kicked := g.wasKicked obj.id
  let bargained := g.wasBargained obj.id
  let fromGy := g.castFromGraveyard obj.id
  let giftTo := g.giftPromisedTo? obj.id
  let chosenX := g.chosenXOf? obj.id
  let auraTargetsAllIllegal := spellAuraTargetsAllIllegal g entry obj
  -- CR 702.103e: If a bestowed Aura spell's target is illegal as it tries to resolve,
  -- it does not fizzle — its bestow effect ends and it resolves as an enchantment creature.
  let (g, obj, auraTargetsAllIllegal) :=
    if auraTargetsAllIllegal && obj.status.bestowed then
      let g := g.change (.object obj.id (.bestowed false))
      let obj' := (g.findObject? obj.id).getD { obj with status := { obj.status with bestowed := false } }
      (g.logMsg s!"{g.name obj'}'s target is illegal; it stops being an Aura and resolves as a creature (CR 702.103e)",
        obj', false)
    else (g, obj, auraTargetsAllIllegal)
  let allTargetsIllegal :=
    auraTargetsAllIllegal ||
      (g.isInstantOrSorcery obj && !entry.targets.isEmpty &&
        let baseEff? := g.spellEffectOf obj entry.chosenMode entry.extraModes
          (kicked := kicked) (giftPromised := giftTo.isSome) (bargained := bargained)
        let effSpecs : Array TargetSpec :=
          (baseEff?.map (·.effectiveTargetSpec)).toArray ++
            obj.splicedEffects.map (·.effectiveTargetSpec)
        if effSpecs.isEmpty then false
        else
          let combinedSpec : TargetSpec :=
            effSpecs.foldl (fun acc sp =>
              { slots := acc.slots ++ sp.slots
                crossSlotConstraints := acc.crossSlotConstraints ++ sp.crossSlotConstraints }) {}
          let activeSpec := g.pruneInactiveOnlyIfSpec entry.controller combinedSpec
            (some obj.id) (some obj.id)
          g.targetsAllIllegalForSpec entry.controller activeSpec entry.targets
            (skippedOptionalSlots := entry.skippedOptionalSlots)
            (sourceId := some obj.id)
            (stackSelfId := some obj.id))
  if allTargetsIllegal then
    fizzleSpellOnStack g entry obj auraTargetsAllIllegal
  else
    let snap := g.snapshot obj
    let chosenSpellModes : Array Nat :=
      if entry.extraModes.isEmpty then entry.chosenMode.toArray
      else (entry.chosenMode.toArray ++ entry.extraModes).qsort (· < ·)
    let isOverloaded := entry.overloaded || GameEvent.castOverloaded g.events obj.id
    let rawModeEffects : Array Effect :=
      if entry.extraModes.isEmpty then
        (g.spellEffectOf obj entry.chosenMode entry.extraModes
          (kicked := kicked) (giftPromised := giftTo.isSome) (bargained := bargained)).toArray
      else
        let evalModes := g.evalSpellModes entry.controller obj
        ((entry.chosenMode.toArray ++ entry.extraModes).qsort (· < ·)).filterMap (evalModes[·]?)
    let modeEffects : Array Effect :=
      (if isOverloaded then rawModeEffects.map (overloadRewriteSpellEffect isOverloaded) else rawModeEffects) ++
        obj.splicedEffects
    runWithResolutionFrame g drain {
      resolvingContext := some (ctxSrc, entry.controller)
      resolvingSpell := some obj.id
      resolvingModes := if chosenSpellModes.isEmpty then none else some chosenSpellModes
      resolvingSkippedSlots := entry.skippedOptionalSlots
      resolvingDivision := entry.dividedDamage
      resolutionFinish := some (.spell entry snap fromGy) } fun g =>
        -- CR 702.131a: Ascend on a resolving instant or sorcery spell is a spell ability.
        let g :=
          if g.isInstantOrSorcery obj && g.hasAscend obj then
            g.grantDesignationIfNeeded entry.controller (·.citysBlessing)
              (fun g p => g.permanentCount p ≥ 10) .citysBlessing "has the city's blessing"
          else g
        let g :=
          match giftTo, g.isInstantOrSorcery obj with
          | some to, true =>
            let kind : GiftKind :=
              (g.currentKeywords obj).findSome? (fun | .gift k => some k | _ => none)
                |>.getD .treasure
            g.givePromisedGift to kind (giver? := some entry.controller)
          | _, _ => g
        -- Several chosen modes resolve in printed order, each with the targets
        -- announced for its own instances of “target” (CR 700.2 / 608.2c).
        if g.pending != .none || g.afterRandom != .none then
          if !modeEffects.isEmpty then
            g.chainWork
              (.continueSpellModes entry.controller modeEffects entry.targets
                fromGy kicked giftTo.isSome chosenX (some obj.id)
                entry.skippedOptionalSlots entry.lastKnownPower entry.lastKnownToughness)
          else g
        else
          g.runSpellModesAndEmpower entry.controller modeEffects entry.targets
            fromGy kicked giftTo.isSome chosenX (some obj.id)
            entry.skippedOptionalSlots entry.lastKnownPower entry.lastKnownToughness

def resolveTopWith (g : Game) (drain : TrampolineDrain) : Game :=
  match g.stack.back? with
  | none => g
  | some entry =>
    match g.findObject? entry.objectId with
    | none => (g.change .popStack).logMsg "The spell left the stack unexpectedly"
    | some obj =>
      let isAbility :=
        entry.delayedTrigger.isSome || obj.abilityEffect.isSome || obj.triggeredAbility.isSome
      let ctxSrc :=
        if isAbility then obj.sourceId
        else obj.sourceId.orElse (fun _ => some obj.id)
      let resolvingModes? : Option (Array Nat) :=
        let ms := entry.chosenMode.toArray ++ entry.extraModes
        if ms.isEmpty then none else some ms
      if let some (dtKind, dtCause) := entry.delayedTrigger then
        resolveTopDelayedTrigger g drain entry obj ctxSrc resolvingModes? dtKind dtCause
      else if let some e0 := obj.abilityEffect then
        resolveTopAbilityEffect g drain entry obj ctxSrc resolvingModes? e0
      else if let some t := obj.triggeredAbility then
        resolveTopTriggeredAbility g drain entry obj ctxSrc resolvingModes? t
      else
        resolveTopSpell g drain entry obj ctxSrc

end Game
end Mtg.Engine
