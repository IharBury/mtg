import Mtg.Engine.Game.ResolutionHelpers

/-!
# Named resolution effects

Card-specific resolution helpers: casting during resolution (CR 608.2g),
countering spells (CR 701.6), exile-until-source-leaves (CR 610.3),
named tokens, extort, reflexive triggers (CR 603.12), and copy effects
(CR 707).
-/

namespace Mtg.Engine
namespace Game

/-- Put Palantír's influence counter when `target` is still a legal opponent.
`none` means the ability does nothing further: no scry, draw, or mill.
`some none` means `recordPutCounters` paused on `Pending.chooseReplacement`.
`some (some increased)` means the counter put completed synchronously and
`increased` is whether the influence total went up. -/
def putPalantirInfluence (g : Game) (sourceId : ObjectId) (target : Option PlayerId) :
    Game × Option (Option Bool) :=
  let refuse :=
    (g.logMsg
      "The target is no longer legal. No influence counter, scry, draw, or mill.",
     none)
  match target with
  | none => refuse
  | some pid =>
    if !g.stillInGame pid then refuse
    else
      match g.findObject? sourceId with
      | none => refuse
      | some src =>
        let ctrl := g.you src
        if !src.isOnBattlefield || !g.isLivingOpponentOf ctrl pid ||
            !g.playerCanBeTargetedBy ctrl pid (some sourceId) then refuse
        else
          let before := src.status.influence
          let g := g.recordPutCounters src.id .influence 1 (byPlayer := g.controllerOf src)
          if let .chooseReplacement .. := g.pending then
            (g, some none)
          else
            let after := ((g.findObject? sourceId).map (·.status.influence)).getD before
            let g :=
              if after > before then g.logMsg s!"{g.name src} gets an influence counter" else g
            (g, some (some (after > before)))

/-- True when `src` on the stack can't be copied — either an activated ability
whose rules text says "This ability can't be copied" (Gogo, Master of Mimicry)
or a spell with a static `.play (.spellCantBeCopied ..)` rule (CR 101.2). -/
def spellCantBeCopied (g : Game) (src : GameObject) : Bool :=
  src.abilityCantBeCopied ||
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        match r with
        | .play (.spellCantBeCopied pred?) =>
          let ctrl := (g.controllerOf src).getD src.owner
          let env : EvalEnv := { controller := ctrl, sourceId := some src.id }
          cond?.all (EvalExpr.evalCondition g env) &&
            pred?.all (fun p => EvalExpr.evalObjectPred g env (.live src) p)
        | _ => false

/-- Copy a spell on the stack, with its modes, targets, X, and paid optional
costs (CR 707.10), returning the new copy's `ObjectId` (if created). The copy
is not cast. -/
def copyStackSpellWithId (g : Game) (src : GameObject) (controller : PlayerId)
    (cause : Option EventCause := none) (nonlegendary : Bool := false)
    (enterMods? : Option EnterMods := none)
    (addTypes : Array CardType := #[]) : Game × Option ObjectId :=
  let dispName := if src.status.faceDown then "face-down spell" else g.name src
  if !g.stillInGame controller then
    (g.logMsg s!"A copy of {dispName} is not created (CR 800.4d)", none)
  else if g.spellCantBeCopied src then
    (g.logMsg s!"{dispName} can't be copied", none)
  else
    let copyId : ObjectId := ⟨g.nextObjectId⟩
    let baseSnap := g.snapshot src
    let applyCopyMod (c : CardDef) : CardDef :=
      let c1 :=
        if nonlegendary then
          { c with
            supertypes := c.supertypes.filter (· != .legendary)
            otherFace := c.otherFace.map fun f =>
              { f with supertypes := f.supertypes.filter (· != .legendary) } }
        else c
      if addTypes.isEmpty then c1
      else
        let mergedTypes := addTypes.foldl (fun acc t => if acc.contains t then acc else acc.push t) c1.types
        { c1 with types := mergedTypes }
    let copySnapTypes :=
      if addTypes.isEmpty then baseSnap.types
      else addTypes.foldl (fun acc t => if acc.contains t then acc else acc.push t) baseSnap.types
    let copySnap : EventObject :=
      if src.status.faceDown then
        let masked := g.copiableValues src
        let effMasked := if nonlegendary || !addTypes.isEmpty then applyCopyMod masked else masked
        { baseSnap with
          id := some copyId
          name := ""
          owner := controller
          controller := some controller
          zone := .stack
          supertypes := if nonlegendary then baseSnap.supertypes.filter (· != .legendary) else baseSnap.supertypes
          types := copySnapTypes
          isCopy := true
          isCommander := false
          printed := some effMasked
          copiable := some effMasked
          adventurerCard := none
          faceDown := true
        }
      else
        let effCard? : Option CardDef :=
          if nonlegendary || !addTypes.isEmpty then some (applyCopyMod (g.copiableValues src)) else none
        { baseSnap with
          id := some copyId
          owner := controller
          controller := some controller
          zone := .stack
          supertypes := if nonlegendary then baseSnap.supertypes.filter (· != .legendary) else baseSnap.supertypes
          types := copySnapTypes
          printed := effCard?.orElse (fun _ => baseSnap.printed)
          copiable := effCard?.orElse (fun _ => baseSnap.copiable)
          isCopy := true
          isCommander := false
        }
    let resolvedCause :=
      match cause with
      | some c => c
      | none =>
        g.resolveOptionalCause (g.resolvingOneShotCause controller (some src.id))
          (fallbackSrc := some src.id) (fallbackCtrl := some controller)
    let g := g.record (GameEvent.stackObjectCopied g.turnNumber src.id copySnap controller
      (cause := resolvedCause))
    let g :=
      match enterMods? with
      | some em =>
        let g := g.change (.object copyId (.spellCopyEnterMods (some em)))
        let g :=
          if !em.grantKeywordsIndefinite.isEmpty then
            g.createEffect (.layered (.objects #[copyId]) (.abilities { keywords := em.grantKeywordsIndefinite } .none) .indefinite)
              (cause := some resolvedCause)
          else g
        let g :=
          if !em.grantKeywordsUntilEot.isEmpty then
            g.createEffect (.layered (.objects #[copyId]) (.abilities { keywords := em.grantKeywordsUntilEot } .none) .untilEndOfTurn)
              (cause := some resolvedCause)
          else g
        match em.delayedAction? with
        | some .sacrificeAtEndStep =>
          let trig : TriggeredAbility :=
            { pattern := .stepEachEndStep, effect := { body := .moveZone .this .graveyard .sacrifice {} } }
          g.createEffect (.layered (.objects #[copyId]) (.abilities { triggeredAbilities := #[trig] } .none) .indefinite)
            (cause := some resolvedCause)
        | some .sacrificeAtYourEndStep =>
          let trig : TriggeredAbility :=
            { pattern := .stepYourEndStep, effect := { body := .moveZone .this .graveyard .sacrifice {} } }
          g.createEffect (.layered (.objects #[copyId]) (.abilities { triggeredAbilities := #[trig] } .none) .indefinite)
            (cause := some resolvedCause)
        | _ => g
      | none => g
    (g.logMsg s!"A copy of {dispName} is created", some copyId)

/-- Why `id` cannot be cast from a pending looked-at-library cast (Cosmic Cube / Aetherworks Marvel), if it cannot. -/
def mayCastFromLookedError (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (maxMv? : Option Int) (id : ObjectId) : Option String :=
  if !ids.contains id then
    some "That card is not among the cards you looked at"
  else if g.cantCastSpellsThisTurn p then
    some "You can't cast spells this turn (CR 101.2)"
  else if g.cantCastFromZoneByRule p .library then
    some "You can't cast spells from your library (CR 101.2)"
  else if g.splitSecondOnStack then
    some "A spell with split second is on the stack (CR 702.61a)"
  else if g.combatLocksNonManaAbilities then
    some "During combat, players can't cast spells (Yuriko, Blade of the Mighty)"
  else if g.opponentsCantCastOnActiveTurn p then
    some "Opponents can't cast spells during that player's turn"
  else
    match g.findObject? id with
    | none => some "There is no card to cast"
    | some o =>
      let bc := g.baseCard o
      let tcs := g.evalLayer3 o
      if o.zone != .library p then
        some s!"{g.name o} is no longer among the cards you looked at"
      else if !isCastableObject o then
        some s!"{g.name o} can't be cast"
      else if g.cantCastCardFromZone p o then
        some "You can't cast spells from your library (CR 101.2)"
      else if g.isLand o then
        some "A land cannot be cast"
      else if g.spellNameForbidden bc.name then
        some s!"Spells named {bc.name} can't be cast"
      else if !g.graveyardCastThresholdMet p o.id bc then
        some s!"{bc.name} cannot be cast right now"
      else if maxMv?.any (fun maxMv => (g.objectManaValue o : Int) > maxMv) then
        some s!"{g.name o}'s mana value is greater than the greatest power among attacking creatures you control"
      else if g.isAura o && !bc.allowsZeroTargets &&
          (g.legalAuraTargetsOf p o).isEmpty then
        some s!"{g.name o} requires a target to enchant"
      -- CR 601.2b–c / 115.1 / 734.1: a spell that can't announce a legal target (kicked
      -- or not) or a choosable mode can't be cast from among the looked-at cards.
      else if bc.isModal &&
          !bc.modes.any (fun e =>
            let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
            g.modeIsChoosable p m (some o.id)) &&
          !bc.allowsZeroTargets then
        some s!"{g.name o} has no legal target and can't be cast"
      else if !g.isAura o && !bc.isModal && bc.requiresTarget &&
          !bc.allowsZeroTargets &&
          !g.castFaceHasLegalTarget p bc tcs (some o.id) (allowOverload := false) (allowCleave := false) then
        some s!"{g.name o} has no legal target and can't be cast"
      -- CR 601.2b / 601.2h: a mandatory sacrifice additional cost must be payable.
      else g.mandatorySacrificeError? p o.id bc (g.name o)

/-- Look at the top `n` cards and wait for the controller to choose whether
to cast one (optionally with mana value at most `maxMv?`; Cosmic Cube / Aetherworks Marvel). -/
def beginMayCastFromLooked (g : Game) (p : PlayerId) (n : Nat) (maxMv? : Option Int) :
    Game :=
  if !g.stillInGame p then g
  else
    let lib := ((g.findPlayer? p).map (·.library)).getD #[]
    let take := min n lib.size
    let ids := lib.extract (lib.size - take) lib.size
    if ids.isEmpty then
      g.logMsg "No cards to look at"
    else
      let g := g.record (GameEvent.lookedAt g.turnNumber p ids
        (cause := some (g.resolvingOrRuleCause p)))
      let msg :=
        match maxMv? with
        | some maxMv =>
          s!"{g.playerName p} looks at the top {ids.size} cards. You may cast a spell from among them with mana value {maxMv} or less as this ability resolves"
        | none =>
          s!"{g.playerName p} looks at the top {ids.size} cards. You may cast a spell from among them without paying its mana cost as this ability resolves"
      g.beginResolutionChoice p
        (.castDuringResolution (.looked p ids maxMv?))
        msg

/-- Mill opponents without returning a reflexive-trigger flag, deferring across
any open `Pending.chooseReplacement` pause. -/
def millOpponentsOnly (g : Game) (opponents : Array PlayerId) (n : Nat)
    (cause : Option EventCause := none) : Game :=
  if g.sbaPaused then
    g.chainWork (.finishPostStep (.millOpponentsOnly opponents n cause))
  else
    g.withBatch cause fun g => Id.run do
      let mut g := g
      for h : i in [0:opponents.size] do
        let pid := opponents[i]'h.upper
        g := g.mill pid n (cause := cause)
        if g.sbaPaused then
          let rem := opponents.extract (i + 1) opponents.size
          if !rem.isEmpty then
            g := g.chainWork
              (.finishPostStep (.millOpponentsOnly rem n cause))
          return g
      return g

/-- Finish the post-move CR 610.3 link step of `exileUntilSourceLeaves` once
`g.move` to `.exile` completes. -/
def finishExileUntilSourceLeaves (g : Game) (sourceId : Option ObjectId)
    (fromId : ObjectId) : Game :=
  (g.followMovedAllWithOrigin fromId (· == .exile)).foldl (fun g (moved, fromZone) =>
    let g := g.changeObject moved.id (.returnToZone (some fromZone))
    let g :=
      match sourceId.bind g.findObject? with
      | some src => g.changeObject src.id (.pushLinkedExile moved.id)
      | none => g
    g.logMsg s!"{g.name moved} is exiled until the source leaves the battlefield") g

/-- Exile `o` until `source` leaves the battlefield, linking the new exile id
and storing the exiling one-shot `EventCause` for the return (CR 610.3). -/
def exileUntilSourceLeaves (g : Game) (sourceId : Option ObjectId) (o : GameObject)
    (cause : Option EventCause := none) : Game :=
  let fallbackCtrl :=
    (sourceId.bind g.findObject?).bind (fun src => (g.controllerOf src).orElse (fun _ => some src.owner))
  let (g, linkCause) :=
    match cause with
    | some c => (g, c)
    | none => g.allocDelayedCause fallbackCtrl sourceId
  let (g, _) := g.move o.id .exile none (cause := some linkCause)
  if g.sbaPaused then
    g.chainWork (.finishPostStep (.finishExileUntilSourceLeaves sourceId o.id))
  else
    g.finishExileUntilSourceLeaves sourceId o.id

/-- Return each exiled id in `remainingIds` simultaneously via
`Movement.runLinkedExileBatch` (CR 303.4f / 610.3 / 616.1). -/
def returnLinkedExileLoop (g : Game) (remainingIds : Array ObjectId)
    (cause : Option EventCause := none)
    (enteredFromIds : Array ObjectId := #[])
    (preBattlefield : Option (Array GameObject) := none)
    (pendingLog : Option (ObjectId × Zone) := none) : Game :=
  let g := g.runLinkedExileBatch remainingIds preBattlefield pendingLog enteredFromIds (cause := cause)
  if g.currentBatch.isNone && !g.sbaPaused then g.promptTriggerTargetsIfNeeded else g

/-- Current power of `sourceId` if it is still on the battlefield; otherwise
last-known power, falling back to the object's current power. -/
def sourcePowerAtResolution (g : Game) (sourceId : Option ObjectId)
    (lastKnownPower : Option Int := none) : Int :=
  let lkp := lastKnownPower.orElse (fun _ => sourceId.bind g.lastKnownPowerOf?)
  match sourceId.bind g.findObject? with
  | some o =>
    if o.isOnBattlefield then g.power o
    else lkp.getD (g.snapshotPower o)
  | none => lkp.getD (0 : Int)

/-- Top `count` cards of `p`'s library (last = current top). -/
def scryLookedIds (g : Game) (p : PlayerId) (count : Nat) : Array ObjectId :=
  let lib := ((g.findPlayer? p).map (·.library)).getD #[]
  let n := min count lib.size
  lib.extract (lib.size - n) lib.size

/-- Record `PlayerEvent.lookedAt` when `looked` is non-empty and log that `p`
looks at the top `n` cards of their library. -/
def logLookAtTop (g : Game) (p : PlayerId) (n : Nat)
    (looked : Array ObjectId := #[]) (sourceId : Option ObjectId := none) : Game :=
  let g :=
    if looked.isEmpty then g
    else g.record (GameEvent.lookedAt g.turnNumber p looked
      (cause := some (g.resolvingOrRuleCause p sourceId)))
  g.logMsg s!"{g.playerName p} looks at the top {n} cards"

/-- A stack object to stand for `sourceId` as an ability's source. -/
def abilitySourceFor (g : Game) (controller : PlayerId) (sourceId : Option ObjectId) : GameObject :=
  match sourceId with
  | some sid =>
    match g.findLiveSourceObject? sid with
    | some o => o
    | none =>
      match g.lastKnownBefore? sid with
      | some eo => damageSourceObjectFromLki eo
      | none =>
        { id := sid, printed := { name := "The ability", types := #[] }
          owner := controller, controller := some controller, zone := .battlefield }
  | none =>
    { id := noSourceSentinelId, printed := { name := "The ability", types := #[] }
      owner := controller, controller := some controller, zone := .battlefield }

/-- Queue a reflexive triggered ability (“When you do, …”) with `effect` via
`WaitingTrigger` + `recordReflexiveTrigger` (`TriggerQueueEvent.triggered`,
CR 603.3c–d / 603.12). Its targets are chosen when put on the stack. -/
def putReflexiveTrigger (g : Game) (controller : PlayerId) (sourceId : Option ObjectId)
    (effect : Effect) (deferToPriority : Bool := false)
    (causeIds : Array ObjectId := #[])
    (causeId : Option ObjectId := none)
    (lastKnownPower : Option Int := none)
    (lastKnownToughness : Option Int := none)
    (pattern : TriggerPattern := .thisEnters)
    (word : TriggerWord := .when)
    (delayedStepEnv : Array (VarId × StepOutcome) := #[])
    (causeController : Option PlayerId := none)
    (causePlayers : Array PlayerId := #[]) : Game :=
  if !g.stillInGame controller then g
  else
    let src := g.abilitySourceFor controller sourceId
    let marker : TriggeredAbility := { word, pattern, effect }
    let eventCause := g.resolveOptionalCause none (fallbackSrc := sourceId) (fallbackCtrl := some controller)
    let wt : WaitingTrigger := {
      controller
      source := src
      ability := marker
      pattern := pattern
      causeId := causeId
      causeIds := causeIds
      causeController := causeController
      causePlayers := causePlayers
      lastKnownPower := lastKnownPower
      lastKnownToughness := lastKnownToughness
      checked := true
      eventCause := eventCause
      delayedStepEnv := delayedStepEnv
      abilityEffect := some effect
      isReflexive := true
    }
    let g := g.recordReflexiveTrigger wt
    if deferToPriority || g.resolvingAbility.isSome || g.resolvingSpell.isSome || g.currentBatch.isSome then g
    else g.putTriggerBatch #[wt]

/-- Ask `caster` to cast up to `casts` of the exiled nonland cards. -/
def offerExileCasts (g : Game) (caster : PlayerId) (spells : Array ObjectId)
    (casts : Nat) : Game :=
  if !g.stillInGame caster then g
  else
    g.beginResolutionChoice caster
      (.castDuringResolution (.exileCasts spells casts))
      s!"{g.playerName caster} may cast up to {casts} spells from among the exiled cards without paying their mana costs"

/-- Apply one post-entry counter change to the permanent `id` (enters-with
effects and counters were already pre-seeded and recorded on arrival by
`Movement.move`, CR 122.6 / 614.1c). -/
def applyEnterMod (g : Game) (controller : PlayerId) (id : ObjectId)
    (mod : EnterMod)
    (cause : Option EventCause := none) : Game :=
  match g.findObject? id with
  | none => g
  | some o =>
    match mod with
    | .loseAllAbilities | .keywords _ | .additionalSubtype _ | .attacking
    | .manifest | .cloak | .assimilate | .onlyTreasureArtifact | .faceDown | .faceDownForest | .faceDownCyberman
    | .typeMod _ | .craftedWith _ | .onlyEnchantCreatures | .enchantRestriction _ => g
    | .counter .finality _ _ =>
      g.logMsg s!"{g.name o} gets a finality counter"
    | .counter .plusOnePlusOne _ true =>
      g.logMsg s!"{g.name o} enters with {plusOnePlusOneCountersPhrase o.status.plusOnePlusOne}"
    | .counter kind _ true =>
      g.logMsg s!"{g.name o} gets {kind.countersPhrase (o.status.counterCount kind)}"
    | .counter .plusOnePlusOne n false =>
      g.addPlusOnePlusOneTo o n (byPlayer := some controller) (cause := cause)
    | .counter kind n false =>
      g.addCounters o kind n (entersWith := false) (byPlayer := some controller) (cause := cause)

/-- Finish the post-entry modifications, logs, and enters-triggers for a card
that just entered the battlefield via `commitEnteringAttackItems`. Stops if an
`applyEnterMod` call opens `Pending.chooseReplacement` so the remaining mods and
`afterPermanentEnters` run only after the choice is resolved. Does nothing when
the card's entry was redirected off the battlefield. -/
def finishEnteringAttackCard (g : Game) (newId : ObjectId)
    (effectController : PlayerId) (cardName : String)
    (mods : List EnterMod)
    (logKind : EnteringAttackLog) (cause : Option EventCause := none) : Game :=
  match g.findObject? newId with
  | none => g
  | some cur =>
    if !cur.isOnBattlefield then g
    else
      match mods with
      | m :: rest =>
        let g := g.applyEnterMod effectController newId m (cause := cause)
        if g.sbaPaused then
          g.chainWork
            (.finishEnteringAttackCard (some newId) effectController cardName rest logKind cause)
        else
          g.finishEnteringAttackCard newId effectController cardName rest logKind (cause := cause)
      | [] =>
        match logKind with
        | .putOntoBattlefield =>
          let g := g.logMsg s!"{g.name cur} is put onto the battlefield"
          g.afterPermanentEnters cur
        | .grimReaper =>
          let enteredName := g.name cur
          let g := g.logMsg s!"{enteredName} gets a finality counter"
          g.afterPermanentEnters cur |>.logMsg s!"{enteredName} enters tapped and attacking"

/-- Run post-entry modifications, logs, and `afterPermanentEnters` for all
cards that entered the battlefield simultaneously in `commitEnteringAttackItems`. -/
partial def finishEnteringAttackCards (g : Game)
    (postEntries : Array (ObjectId × PlayerId × String × List EnterMod × EnteringAttackLog))
    (cause : Option EventCause := none) : Game :=
  match postEntries[0]? with
  | none => g
  | some (fromId, effectController, cardName, mods, logKind) =>
    let rest := postEntries.extract 1 postEntries.size
    match g.followMovedToZone? fromId (· == .battlefield) with
    | none => g.finishEnteringAttackCards rest cause
    | some enteredObj =>
      let g := g.finishEnteringAttackCard enteredObj.id effectController cardName mods logKind (cause := cause)
      if rest.isEmpty then g
      else if g.pending != .none then
        g.chainWork (.finishEnteringAttackCards rest cause)
      else
        g.finishEnteringAttackCards rest cause

/-- Create the tokens or put the cards in `chosen` onto the battlefield with
their chosen `AttackTarget`s in a single batch, moving all cards onto
`.battlefield` before running enters-with modifications and enters triggers
(CR 508.4 / 603.6a / ruling 181). -/
def commitEnteringAttackItems (g : Game)
    (chosen : Array (EnteringAttackItem × Option AttackTarget))
    (cause : Option EventCause := none)
    (resetRecent : Bool := true)
    (postEntries : Array (ObjectId × PlayerId × String × List EnterMod × EnteringAttackLog) := #[])
    (preBattlefield : Option (Array GameObject) := none) : Game :=
  let hasTokens := chosen.any (fun | (.token .., _) => true | _ => false)
  if hasTokens then
    match chosen[0]? with
    | some (EnteringAttackItem.token controller .., _) =>
      if !g.stillInGame controller then
        let g := if g.stagedAttackTokenBatches.isEmpty then g else g.change (.stagedAttackTokenBatches #[])
        let g := if resetRecent then g.change (.recentTokenIds #[]) else g
        g.logMsg "no token is created (CR 800.4b)"
      else
        let staged := g.stagedAttackTokenBatches
        let g := if staged.isEmpty then g else g.change (.stagedAttackTokenBatches #[])
        let g := if g.continuations.isEmpty && resetRecent then g.change (.pushContinuationFrame {}) else g
        let g := if resetRecent then g.change (.recentTokenIds #[]) else g
        (g.withFreshTaskScope fun g =>
          let g :=
            if !staged.isEmpty then
              let n := min staged.size chosen.size
              let finalBatches : Array ProposedTokenBatch := (Array.finRange n).map fun i =>
                let b := staged[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left staged.size chosen.size))
                let atkTgt := (chosen[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right staged.size chosen.size))).2
                { b with
                  attacking := atkTgt.isSome
                  attackingTarget := atkTgt }
              let startEventIdx := g.events.size
              let g :=
                g.withBatch cause fun g =>
                  (g.createTokenBatches finalBatches (recordRecent := true) (cause := cause)).1
              if let .chooseReplacement .. := g.pending then
                g.chainWork (.finishPostStep (.logCreatedTokensSummary controller startEventIdx))
              else
                g.logCreatedTokensSummary controller startEventIdx
            else
              let initialBatches : Array ProposedTokenBatch := chosen.filterMap fun (item, atkTgt) =>
                match item with
                | .token ctrl printed tapped _ =>
                  some {
                    controller := ctrl
                    printed
                    count := 1
                    tapped := tapped
                    attacking := atkTgt.isSome
                    attackingTarget := atkTgt
                    cause := cause
                  }
                | _ => none
              let (batches, applied, choice?) := g.replaceTokenBatchesChoice initialBatches
              match choice? with
              | some (chooser, choices) =>
                g.promptChooseReplacement chooser choices
                  (.commitEnteringAttackItems chosen cause false)
              | none =>
                let g := g.consumeReplacementOrder applied
                let expanded := expandTokenBatches batches
                let startEventIdx := g.events.size
                let g :=
                  g.withBatch cause fun g =>
                    (g.createTokenBatches expanded (recordRecent := true) (cause := cause)).1
                if let .chooseReplacement .. := g.pending then
                  g.chainWork (.finishPostStep (.logCreatedTokensSummary controller startEventIdx))
                else
                  g.logCreatedTokensSummary controller startEventIdx
          (g, ())).1
    | _ => g
  else
    let outerTaskDepth := g.tasks.size
    let g :=
      (g.withFreshTaskScope fun g =>
        let g :=
          g.withBatch cause fun g => Id.run do
            let preBf := preBattlefield.getD g.battlefield
            let mut g := g
            let mut entries := postEntries
            for h : i in [0:chosen.size] do
              let (item, atkTgt) := chosen[i]'h.upper
              match item with
              | .token .. => pure ()
              | .card cardId enteringController effectController tapped returnedAsArtifact extraEntersWith mods logKind _ nightBack overridePrinted meldCards? =>
                if let some o := g.findObject? cardId then
                  let (g', _) := g.putOntoBattlefield o.id enteringController (tapped := tapped)
                    (attacking := atkTgt.isSome) (attackingTarget := atkTgt)
                    (returnedAsArtifact := returnedAsArtifact)
                    (extraEntersWith := extraEntersWith)
                    (nightBack := nightBack)
                    (enterMods := mods.toArray)
                    (preBattlefield := some preBf)
                    (cause := cause)
                    (overridePrinted := overridePrinted)
                    (meldCards? := meldCards?)
                  let g' :=
                    match meldCards?, overridePrinted with
                    | some (srcCard, partnerCard), some meldedDef =>
                      g'.logMsg s!"{srcCard.name} and {partnerCard.name} meld into {meldedDef.name}"
                    | _, _ => g'
                  g := g'
                  entries := entries.push (o.id, effectController, (overridePrinted.map (·.name)).getD (g.name o), mods, logKind)
                  if let .chooseReplacement .. := g.pending then
                    let rem := chosen.extract (i + 1) chosen.size
                    if !rem.isEmpty then
                      g := g.chainWork
                        (.commitEnteringAttackItems rem cause false entries (some preBf))
                    else
                      g := g.chainWork
                        (.finishEnteringAttackCards entries cause)
                    return g
            return g.finishEnteringAttackCards entries cause
        (g, ())).1
    if g.currentBatch.isNone && g.pending == .none && g.tasks.size <= outerTaskDepth then
      g.promptTriggerTargetsIfNeeded
    else g

/-- Have each item's controller choose what it enters attacking when multiple
legal attack targets exist (`options.size > 1`), then create the tokens or put
the cards onto the battlefield already attacking their chosen targets (CR 508.4
/ ruling 181). When no item requires a choice, commits immediately. -/
def promptEnteringAttackItems (g : Game) (items : Array EnteringAttackItem)
    (cause : Option EventCause := none) : Game :=
  if items.isEmpty then g
  else
    let (rest, chosen) := advanceFixedEnteringAttackItems items #[]
    match rest[0]? with
    | some first =>
      let ctrl := first.controller
      let nm := g.enteringAttackItemName first
      g.beginResolutionChoice ctrl (.chooseEnteringAttackTarget rest chosen cause)
        s!"{g.playerName ctrl} chooses what {nm} enters attacking"
    | none =>
      g.commitEnteringAttackItems chosen cause

/-- Reveal `p`'s hand (Cloak and Dagger; MSH 132 / 225). -/
def revealHand (g : Game) (p : PlayerId) (recordEvent : Bool := true) : Game :=
  let hand := g.discardableHandIds p
  let g :=
    if recordEvent && !hand.isEmpty then
      g.record (GameEvent.revealed g.turnNumber p hand
        (cause := some (g.resolvingOrRuleCause p)))
    else g
  let names :=
    hand.foldl (fun acc id =>
      match g.findObject? id with
      | some o => if acc == "" then g.name o else s!"{acc}, {g.name o}"
      | none => acc) ""
  g.logMsg s!"{g.playerName p} reveals their hand ({names})"

/-- Cards in `p`'s hand that a “reveal your hand, you choose” effect may pick. -/
def revealedHandChoices (g : Game) (p : PlayerId) (permanentOnly : Bool) : Array ObjectId :=
  (((g.findPlayer? p).map (·.hand)).getD #[]).filter (fun id =>
    match g.findObject? id with
    | some o =>
      isDiscardableCard o && !g.isLand o && (!permanentOnly || g.isPermanentCard o)
    | none => false)

/-- `victim` reveals their hand and `chooser` picks a card for them to discard. -/
def beginRevealDiscard (g : Game) (chooser victim : PlayerId) (permanentOnly : Bool) : Game :=
  let g := g.revealHand victim
  let cands := g.revealedHandChoices victim permanentOnly
  if cands.isEmpty then
    let what := if permanentOnly then "nonland permanent card" else "nonland card"
    g.logMsg s!"{g.playerName victim} has no {what} to discard"
  else
    let what := if permanentOnly then "a nonland permanent card" else "a nonland card"
    g.beginResolutionChoice chooser
      (.chooseObjects {
        candidates := cands
        prompt := s!"choose {what} from {g.playerName victim}'s hand to discard"
        policy := .range 1 1 false
        defaultPick := .first 1
        action := .discardFromRevealedHand victim permanentOnly
        subjectPlayer? := some victim
        acceptDiscardAlias := true
      })
      s!"{g.playerName chooser} chooses a card from {g.playerName victim}'s hand"

/-- All CR 603.4 / 608.2a intervening-“if” conditions rechecked on trigger
resolution before pushing `resolutionFinish`. -/
def triggerInterveningHolds (g : Game) (controller : PlayerId)
    (ab : TriggeredAbility) (sourceId : Option ObjectId)
    (targets : Array Target := #[]) (_lastKnownPower : Option Int := none)
    (triggerCauseId : Option ObjectId := none)
    (triggerCauseStatus : Option Status := none) : Bool :=
  match ab.interveningIf? with
  | none => true
  | some (.exists (.filter .triggerSubject (.history (.firstCounterPutThisTurn _))))
  | some (.forAll .triggerSubject (.history (.firstCounterPutThisTurn _))) => true
  | some cond =>
    let src := sourceId.bind g.damageSourceById?
    let cid? :=
      triggerCauseId.orElse fun _ =>
        match targets[0]? with
        | some (Target.permanent id) | some (Target.card id) => some id
        | _ => none
    let cause :=
      match cid? with
      | none => none
      | some cid =>
        match g.damageSourceById? cid with
        | some o =>
          match triggerCauseStatus with
          | some st =>
            if o.isOnBattlefield then some o else some { o with status := st }
          | none => some o
        | none => none
    g.evalTriggerCondWithTargeting controller src cause cond (some Game.spellCouldTargetPerm)

end Game
end Mtg.Engine
