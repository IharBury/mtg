import Mtg.Engine.Game.Leaving.Permanent
import Mtg.Engine.Game.Triggers

/-!
# Cast and enters triggers (CR 601.2i / 603.6a)

Cast triggers, another-creature-enters triggers, counters added as a
permanent enters (CR 614.1c / 122.6), and everything that happens after a
permanent or land enters the battlefield.
-/

namespace Mtg.Engine
namespace Game

/-- Put “whenever you cast an instant or sorcery” triggers onto the stack
(CR 601.2i / 603.3). -/
def putCastTriggersOnStack (g : Game) (caster : PlayerId) (spell : GameObject) : Game :=
  let loggedOrigin? := Id.run do
    let mut idx := g.events.size
    while idx > 0 do
      idx := idx - 1
      let some ev := g.events[idx]? | continue
      match ev.change with
      | .rules (.cast (.proposed obj _ fz _)) =>
        if obj == spell.id then return some fz
      | .rules (.zone (.moved _ after fz .stack .cast ..)) =>
        if after.id == some spell.id then return some fz
      | _ => pure ()
    return none
  let fromZone :=
    match loggedOrigin? with
    | some fz => fz
    | none =>
      if g.castFromGraveyard spell.id then Zone.graveyard spell.owner
      else if g.castFromHand spell.id then Zone.hand spell.owner
      else Zone.exile
  let happened :=
    GameEvent.spellCast g.turnNumber caster
      { (g.snapshot spell) with
          manaValue := g.objectManaValue spell
          castDuringMainPhase := (g.step == .precombatMain || g.step == .postcombatMain) &&
            g.isOnActiveTeam caster }
      fromZone
  let castTargets := ((g.stackEntry? spell.id).map (·.targets)).getD #[]
  let g :=
    if !GameEvent.isUncastStackCopy g.events spell.id && g.targetsCommitCrime caster castTargets then
      g.withBatchCore (some (.gameRule .spellCast)) fun g =>
        (g.record happened).recordCrimeIfCommitted caster castTargets (.gameRule .spellCast)
    else
      g.record happened
  let g :=
    (g.nextSpellKeywordGrants caster).foldl (fun g (eid, pred, kw) =>
      let env : EvalEnv := { controller := caster, sourceId := some spell.id }
      if EvalExpr.evalObjectPred g env (.live spell) pred then
        -- CR 400.7a / 611.2a / 613.7b / 702.27a / 702.54 / 702.98 / 702.156: materialize next-spell
        -- ETB keyword grants (Bloodthirst, Unleash, Ravenous, Amplify) and Buyback grants onto the
        -- stack spell before expiring the one-shot grant, preserving the original creation timestamp.
        let g :=
          if KeywordAbility.isStackTransferableEtbKeyword kw || KeywordAbility.isBuyback kw then
            let (pos, effDur) :=
              match g.activeEffects.findIdx? (·.1 == eid) with
              | some idx =>
                let dur :=
                  match g.activeEffects[idx]? with
                  | some (_, .playerRule _ (.nextSpellHasKeyword ..) d) => d
                  | _ => .untilEndOfTurn
                (idx, dur)
              | none => (0, .untilEndOfTurn)
            let origTs := g.effectTimestamp eid pos
            let targetDur :=
              if KeywordAbility.isBuyback kw then .whileInZone spell.id .stack else effDur
            g.createEffect
              (.layered (.objects #[spell.id])
                (.abilities {
                  keywords := #[kw]
                  timestampOverride? := some origTs
                  sourceEffectId? := some eid
                } .none)
                targetDur)
              (cause := some (.gameRule .spellCast))
          else g
        g.expireEffectById eid (cause := some (.gameRule .spellCast))
      else g) g
  -- CR 400.7b / BLC ruling 9668 (Zinnia, Valley's Voice) / CR 702.27a: static spell-keyword grants
  -- worded "spells you cast gain <kw> as you cast them" (`gainAsYouCast := true`) lock onto the
  -- spell and persist even if the granting permanent leaves the battlefield; Buyback grants with
  -- `gainAsYouCast := false` also materialize onto the stack with `staticGrantPersist := false` so
  -- Layer-6 resolution checks see them while the grantor remains active and drop them if it leaves.
  let g :=
    let castGrants :=
      (g.staticSpellKeywordGrantsWithTs caster spell).filter
        (fun (_, kw, _, gainAsYouCast) =>
          (gainAsYouCast && KeywordAbility.isStackTransferableEtbKeyword kw) ||
            KeywordAbility.isBuyback kw)
    (castGrants.foldl (fun (g, srcCounts) (srcId, kw, ts, gainAsYouCast) =>
      let (offIdx, srcCounts') :=
        if KeywordAbility.isOffspring kw then
          let idx := (srcCounts.find? (·.1 == srcId)).map Prod.snd |>.getD 0
          let sc' :=
            if srcCounts.any (·.1 == srcId) then
              srcCounts.map fun (id, c) => if id == srcId then (id, c + 1) else (id, c)
            else srcCounts.push (srcId, 1)
          (idx, sc')
        else (0, srcCounts)
      let g' :=
        g.createEffect
          (.layered (.objects #[spell.id])
            (.abilities {
              keywords := #[kw]
              staticGrantSource? := some (srcId, caster)
              staticGrantIdx := offIdx
              staticGrantPersist := gainAsYouCast
              timestampOverride? := some ts
            } .none)
            (.whileInZone spell.id .stack))
          (cause := some (.gameRule .spellCast))
      (g', srcCounts')) (g, (#[] : Array (ObjectId × Nat)))).1
  match g.pendingFreeRGCreature with
  | some p =>
    if p == caster && g.isCreature spell &&
        ((g.colors spell).contains .red ||
          (g.colors spell).contains .green) then
      g.expireEffect (.pendingFreeRGCreatureThisTurn p) (cause := some (.gameRule .spellCast))
        |>.logMsg s!"World War Hulk's free-cast permission is used on {g.name spell}"
    else g
  | none => g

/-- CR 702.185a / 608.3g: When a permanent whose warp cost was paid enters the battlefield,
register the one-shot end-step delayed trigger that exiles it and lets its owner cast it
from exile on a later turn. -/
def registerWarpDelayedTriggerIfNeeded (g : Game) (o : GameObject) : Game :=
  if o.isOnBattlefield && GameEvent.castForWarp g.events o.id &&
      !g.delayedTriggers.any (fun dt => dt.kind == .warpExile o.id) then
    let ctrl := (g.controllerOf o).getD o.owner
    g.registerDelayedTrigger {
      controller := ctrl
      source := some o
      kind := .warpExile o.id
      cause := .gameRule .permanentSpellResolved
    }
  else g

/-- Finish a resolving Warp delayed exile trigger once `fromId` reaches exile: mark it
`warpedTurn := some g.turnNumber` (CR 702.185b) and grant its owner permission to cast it
from exile on any later turn (CR 702.185a). -/
def finishWarpExile (g : Game) (fromId : ObjectId) (owner : PlayerId) (name : String)
    (cause : EventCause) : Game :=
  match g.followMovedToZone? fromId (· == .exile) with
  | some exiled =>
    let g := g.change (.object exiled.id (.warpedTurn (some g.turnNumber)))
    let perm : PlayPermission :=
      { player := owner
        whileExiled := true
        landsAllowed := false
        afterTurn := some g.turnNumber
        fromWarp := true }
    let g := g.createEffect (.playPermission exiled.id perm 0 (.whileInZone exiled.id .exile))
      (cause := some cause)
    g.logMsg s!"{name} is exiled (warp; {g.playerName owner} may cast it from exile on a later turn)"
  | none => g

/-- Triggered ability granted by Strago and Relm
("At the beginning of the end step, sacrifice this creature."). -/
def endStepSacrificeThisTrigger : TriggeredAbility :=
  { word := .at
    pattern := .stepEachEndStep
    effect := { body := .moveZone .this .graveyard .sacrifice {} } }

/-- CR 608.3g / 702.152a: When a permanent whose blitz cost was paid enters the battlefield,
register the one-shot next-end-step sacrifice delayed trigger created by blitz's stack static
ability. Haste and the dies-draw trigger (`KeywordAbility.blitzDiesDrawTrigger`) come from
blitz's CR 702.152a battlefield static evaluated in Layer 6 (`evalLayer6Prepare`). -/
def registerBlitzDelayedTriggerIfNeeded (g : Game) (o : GameObject) : Game :=
  if o.isOnBattlefield && GameEvent.castForBlitz g.events o.id &&
      !g.delayedTriggers.any (fun dt => dt.kind == .endStepSacrifice o.id && dt.cause == .gameRule .permanentSpellResolved) then
    let ctrl := (g.controllerOf o).getD o.owner
    g.registerDelayedTrigger {
      controller := ctrl
      source := some o
      kind := .endStepSacrifice o.id
      cause := .gameRule .permanentSpellResolved
    }
  else g

/-- CR 608.3g / 702.109a: When a permanent whose dash cost was paid enters the battlefield,
register the one-shot next-end-step return-to-hand delayed trigger created by dash's stack static
ability. Haste comes from dash's CR 702.109a battlefield static evaluated in Layer 6. -/
def registerDashDelayedTriggerIfNeeded (g : Game) (o : GameObject) : Game :=
  if o.isOnBattlefield && GameEvent.castForDash g.events o.id &&
      !g.delayedTriggers.any (fun dt => dt.kind == .dashReturnToHand o.id) then
    let ctrl := (g.controllerOf o).getD o.owner
    g.registerDelayedTrigger {
      controller := ctrl
      source := some o
      kind := .dashReturnToHand o.id
      cause := .gameRule .permanentSpellResolved
    }
  else g

/-- CR 514.3a / 603.7 (Necromancy ruling 166): When a permanent cast at non-sorcery time via its
own flash-with-cleanup-sacrifice ability enters the battlefield, register a one-shot delayed
trigger for the beginning of the next cleanup step where its controller sacrifices it. -/
def registerCleanupSacrificeDelayedTriggerIfNeeded (g : Game) (o : GameObject) : Game :=
  if o.isOnBattlefield && GameEvent.castWithFlashSacrificeAtCleanup g.events o.id &&
      !g.delayedTriggers.any (fun dt => dt.kind == .cleanupSacrifice o.id) then
    let ctrl := (g.controllerOf o).getD o.owner
    g.registerDelayedTrigger {
      controller := ctrl
      source := some o
      kind := .cleanupSacrifice o.id
      cause := .gameRule .permanentSpellResolved
    }
  else g

/-- After a permanent enters, put its enters triggers and “another … enters”
triggers (CR 603.6a). -/
def afterPermanentEnters (g : Game) (o : GameObject) : Game :=
  let g := g.registerWarpDelayedTriggerIfNeeded o
  let g := g.registerBlitzDelayedTriggerIfNeeded o
  let g := g.registerDashDelayedTriggerIfNeeded o
  let g := g.registerCleanupSacrificeDelayedTriggerIfNeeded o
  let g := g.afterPermanentEntersInBatch o
  match g.findObject? o.id with
  | some cur =>
    if cur.isOnBattlefield && !g.enteringCausesNoTriggers cur && g.currentBatch.isNone then
      g.promptTriggerTargetsIfNeeded
    else g
  | none => g

/-- After a land enters, put its enters triggers, Elf-enters triggers, and landfall. -/
def afterLandEnters (g : Game) (land : GameObject) : Game :=
  g.afterPermanentEnters land

/-- Nick Fury power-up: put a Hero, Equipment, or Vehicle onto the battlefield.
A daybound front face enters back-face-up at night and cannot transform
(MSH 191). Otherwise it enters front-face-up; you may then transform a DFC
(MSH 192). Front-face enters abilities trigger in either case before the
optional transform. -/
def enterFromNickFury (g : Game) (controller : PlayerId) (id : ObjectId)
    (cause : Option EventCause := none) : Game :=
  match g.findObject? id with
  | none => g.logMsg "No card to put onto the battlefield"
  | some o =>
    let nightBack := g.isNight && (g.baseCard o).daybound && (g.baseCard o).otherFace.isSome
    let (g, newId) := g.putOntoBattlefield id controller (nightBack := nightBack) (cause := cause)
    if let .chooseReplacement .. := g.pending then
      g.chainWork (.afterLastPermanentEnters (some id))
    else
      match g.findObject? newId with
      | some entered =>
        if !entered.isOnBattlefield then g
        else
          let g :=
            if nightBack then
              g.logMsg s!"{g.name entered} enters back face up (night / daybound)"
            else g
          g.afterPermanentEnters entered
      | none => g

/-- Tom Bombadil is on the battlefield as a final chapter finishes resolving,
so his last ability triggers (ruling 74). -/
def finishSagaFinalChapter (g : Game) (controller : PlayerId)
    (snap : Option EventObject := none) (sourceId : Option ObjectId := none)
    (ability : Option TriggeredAbility := none) (alreadyResolved : Bool := false) : Game :=
  let g := g.logMsg "The final chapter ability is removed from the stack"
  let sagaSnap : EventObject :=
    match snap with
    | some s =>
      { s with subtypes := if s.subtypes.contains .saga then s.subtypes else s.subtypes.push .saga }
    | none =>
      { controller := some controller
        owner := controller
        zone := .stack
        subtypes := #[.saga] }
  let g :=
    if alreadyResolved then g
    else
      g.record (GameEvent.resolved g.turnNumber controller 0 sagaSnap
        (sourceId := sourceId) (ability := ability)
        (cause := some (.gameRule .abilityFinishedResolving)))
  match (g.permanentsOf controller).find? (fun o =>
    (g.staticAbilities o).any fun
      | .continuous (some (.cmp .ge (.aggregate .sum (.counterCount (some .lore)) _) _)) sc _ =>
        StaticAbility.isScopeSelf sc
      | _ => false) with
  | none => g
  | some tom => g.logMsg s!"{g.name tom}'s last ability triggers"

/-- Serra Paragon triggered ability granted to a land/permanent played from graveyard. -/
def serraParagonDieTrigger (gainLife : Nat) : TriggeredAbility :=
  { word := .when
    pattern := .zoneChange (.sameAs .this) .battlefield .graveyard
    effect := {
      body := .seq #[
        .moveZone .triggerSubject .exile .exile {},
        .life (.gain .you (.const gainLife))
      ]
    } }

/-- Evaluate additional enter-the-battlefield counters carried by `spellCopyEnterMods?`
(CR 614.1c, e.g. `Long List of the Ents`, `Communal Brewing`). -/
def evalSpellCopyEnterCounters (g : Game) (controller : PlayerId) (obj : GameObject)
    (mods? : Option EnterMods) : CounterBag :=
  match mods? with
  | none => #[]
  | some em =>
    if em.counters.isEmpty then #[]
    else
      let raw := em.counters.filterMap fun (k, ve) =>
        let n := (EvalExpr.evalValue g { controller, sourceId := some obj.id } ve).toNat
        if n > 0 then some (k, n) else none
      CounterBag.canonical raw

/-- Resolve an Aura spell, attaching it (CR 303.4 / 608.3c) or putting it into
the graveyard when its target is illegal (CR 608.2b / 608.3b / 702.103e). -/
def resolveAuraSpell (g : Game) (entry : StackEntry) (obj : GameObject) : Game :=
  let finishCause := some (EventCause.gameRule .permanentSpellResolved)
  let toGraveyard (g : Game) : Game :=
    if obj.status.bestowed then
      -- CR 702.103e: If a bestowed Aura spell's target is illegal on resolution, it stops being
      -- an Aura and enters the battlefield as an enchantment creature instead of going to graveyard.
      let g := g.change (.object obj.id (.bestowed false))
      let copyMods? := obj.spellCopyEnterMods?
      let copyCounters := g.evalSpellCopyEnterCounters entry.controller obj copyMods?
      let (g, newId) := g.putOntoBattlefield obj.id entry.controller
        (extraEntersWith := copyCounters)
        (verb := some .resolve) (actor := some entry.controller) (cause := finishCause)
      if let .chooseReplacement .. := g.pending then
        g.chainWork (.afterLastPermanentEnters (some obj.id))
      else
        match g.findObject? newId with
        | some o =>
          if o.isOnBattlefield then
            (g.logMsg s!"{g.name o} enters the battlefield as a creature (CR 702.103e)").afterPermanentEnters o
          else g
        | none => g
    else if obj.isCopy then
      (g.ceaseToExist obj.id (cause := some (.stateBased .copyOutsideStackOrBf))).logMsg
        s!"{g.name obj} ceases to exist (illegal Aura target, CR 704.5e)"
    else
      g.moveToOwnerGraveyard obj s!"{g.name obj} goes to the graveyard (illegal Aura target)"
        (cause := finishCause)
  if entry.targets.isEmpty then
    -- CR 303.4f,g,i: untargeted Aura spell or copy attaches via `.asEntersAttachAura`.
    let (g, newId) := g.putOntoBattlefield obj.id entry.controller
      (verb := some .resolve) (actor := some entry.controller) (cause := finishCause)
    if let .chooseReplacement .. := g.pending then
      g.chainWork (.afterLastPermanentEnters (some obj.id))
    else
      match g.findObject? newId with
      | some o =>
        if o.isOnBattlefield then
          let g :=
            match o.attachedTo.bind g.findObject? with
            | some host => g.logMsg s!"{g.name o} enters the battlefield attached to {g.name host}"
            | none => g.logMsg s!"{g.name o} enters the battlefield"
          g.afterPermanentEnters o
        else g
      | none => g
  else
  match entry.targets[0]? with
  | some (Target.permanent hostId) | some (Target.card hostId) =>
    match g.findObject? hostId with
    | some host =>
      let effCtrl := (g.controllerOf obj).getD entry.controller
      let auraAsPerm := { obj with controller := some effCtrl }
      let targetLegal :=
        entry.targets.isEmpty || !host.isOnBattlefield ||
          g.canBeTargetedBy entry.controller host (some obj.id)
      if targetLegal && g.auraObjCanEnchant host auraAsPerm then
        let hostName := g.name host
        let (g, newId) := g.putOntoBattlefield obj.id entry.controller
          (attachedTo := some host.id) (verb := some .resolve) (actor := some entry.controller)
          (cause := finishCause)
        if let .chooseReplacement .. := g.pending then
          g.chainWork
            (.afterLastPermanentEnters (some obj.id) (attachedToHost := some host.id))
        else
          match g.findObject? newId with
          | some o =>
            if o.isOnBattlefield then
              let g := g.logMsg s!"{g.name o} enters the battlefield attached to {hostName}"
              g.afterPermanentEnters o
            else g
          | none => g
      else
        toGraveyard g
    | none => toGraveyard g
  | some (Target.player hostP) =>
    let effCtrl := (g.controllerOf obj).getD entry.controller
    let auraAsPerm := { obj with controller := some effCtrl }
    if g.playerCanBeTargetedBy entry.controller hostP (some obj.id) &&
        g.auraObjCanEnchantPlayer hostP auraAsPerm then
      let hostName := (g.playerName hostP)
      let (g, newId) := g.putOntoBattlefield obj.id entry.controller
        (attachedToPlayer := some hostP) (verb := some .resolve) (actor := some entry.controller)
        (cause := finishCause)
      if let .chooseReplacement .. := g.pending then
        g.chainWork (.afterLastPermanentEnters (some obj.id))
      else
        match g.findObject? newId with
        | some o =>
          if o.isOnBattlefield then
            let g := g.logMsg s!"{g.name o} enters the battlefield attached to {hostName}"
            g.afterPermanentEnters o
          else g
        | none => g
    else
      toGraveyard g
  | none => toGraveyard g

/-- Apply enter-the-battlefield modifiers carried by a permanent spell copy on the stack
(CR 400.7a / 707.10f, e.g. Choreographed Sparks granting haste and an end-step sacrifice trigger). -/
def applySpellCopyEnterMods (g : Game) (o : GameObject)
    (mods? : Option EnterMods) (cause : EventCause) : Game :=
  match mods? with
  | none => g
  | some em =>
    let g :=
      if !em.grantKeywordsIndefinite.isEmpty then
        g.createEffect (.layered (.objects #[o.id]) (.abilities { keywords := em.grantKeywordsIndefinite } .none) .indefinite)
          (cause := some cause)
      else g
    let g :=
      if !em.grantKeywordsUntilEot.isEmpty then
        g.createEffect (.layered (.objects #[o.id]) (.abilities { keywords := em.grantKeywordsUntilEot } .none) .untilEndOfTurn)
          (cause := some cause)
      else g
    match em.delayedAction? with
    | some .sacrificeAtEndStep =>
      let trig : TriggeredAbility :=
        { pattern := .stepEachEndStep, effect := { body := .moveZone .this .graveyard .sacrifice {} } }
      g.createEffect (.layered (.objects #[o.id]) (.abilities { triggeredAbilities := #[trig] } .none) .indefinite)
        (cause := some cause)
    | some .sacrificeAtYourEndStep =>
      let trig : TriggeredAbility :=
        { pattern := .stepYourEndStep, effect := { body := .moveZone .this .graveyard .sacrifice {} } }
      g.createEffect (.layered (.objects #[o.id]) (.abilities { triggeredAbilities := #[trig] } .none) .indefinite)
        (cause := some cause)
    | _ => g

/-- Resolve a mutating creature spell (CR 702.140b–d / 731.2): if its target is
still a legal non-Human creature with the same owner as the spell on the battlefield,
prompt whether to put it on top of (0) or under (1) that creature; otherwise it
resolves onto the battlefield normally as a creature without mutating (CR 702.140b). -/
def resolveMutateSpell (g : Game) (entry : StackEntry) (obj : GameObject) : Game :=
  let finishCause := some (EventCause.gameRule .permanentSpellResolved)
  let legalTarget? : Option GameObject :=
    match entry.targets[0]? with
    | some (Target.permanent tid) =>
      match g.findObject? tid with
      | some tgt =>
        if tgt.isOnBattlefield && g.isCreature tgt && !g.hasSubtype tgt .human &&
            tgt.owner == obj.owner &&
            g.canBeTargetedBy entry.controller tgt (some obj.id) then
          some tgt
        else none
      | none => none
    | _ => none
  match legalTarget? with
  | some tgt =>
    g.beginResolutionChoice entry.controller
      (.chooseOption (.mutateOverOrUnder obj.id tgt.id))
      s!"{g.playerName entry.controller} chooses whether to put {g.name obj} on top of (0) or under (1) {g.name tgt} (CR 702.140c)"
  | none =>
    let copyMods? := obj.spellCopyEnterMods?
    let copyCounters := g.evalSpellCopyEnterCounters entry.controller obj copyMods?
    let g := g.logMsg s!"{g.name obj}'s mutate target is illegal; it resolves onto the battlefield as a creature (CR 702.140b)"
    let (g, newId) := g.putOntoBattlefield obj.id entry.controller
      (tapped := copyMods?.any (·.tapped))
      (extraEntersWith := copyCounters)
      (verb := some .resolve) (actor := some entry.controller) (cause := finishCause)
    if let .chooseReplacement .. := g.pending then
      g.chainWork (.afterLastPermanentEnters (some obj.id) (copyMods? := copyMods?))
    else
      match g.findObject? newId with
      | some o =>
        if o.isOnBattlefield then
          let g := g.applySpellCopyEnterMods o copyMods? (.gameRule .permanentSpellResolved)
          (g.logMsg s!"{g.name o} enters the battlefield").afterPermanentEnters o
        else g
      | none => g

/-- Resolve an Adventure: apply its effect, then exile the card and grant
permission to cast the permanent (CR 716.3d). A copy of an Adventure spell was
not cast as an Adventure (CR 707.10), so under CR 608.2n it is put into its
owner's graveyard on resolution and then ceases to exist via CR 704.5e SBA. -/
def resolveAdventureSpell (g : Game) (entry : StackEntry) (obj : GameObject) : Game :=
  if obj.isCopy then
    g.moveToOwnerGraveyard obj s!"The copy of {g.name obj} goes to the graveyard"
      (verb := some .resolve) (actor := some entry.controller)
      (cause := some (.gameRule .instantOrSorceryFinishedResolving))
  else
    let finishCause := some (EventCause.gameRule .adventureSpellResolved)
    let (g, _) := g.move obj.id .exile none
      (verb := some .resolve) (actor := some entry.controller) (cause := finishCause)
    if let .chooseReplacement .. := g.pending then
      g.chainWork
        (.finishPostStep (.grantAdventureExilePermission entry.controller obj.id finishCause))
    else
      match g.followMovedToZone? obj.id (· == .exile) with
      | some o =>
        if !g.stillInGame entry.controller then
          g.logMsg s!"{g.name o} is exiled"
        else
          let g := g.createEffect (.playPermission o.id {
              player := entry.controller
              fromAdventure := true
              landsAllowed := true })
            (cause := finishCause)
          g.logMsg
            s!"{g.name o} is exiled. {g.playerName entry.controller} may cast it for as long as it remains exiled (CR 716.3d)"
      | none => g

/-- Resolve an Omen spell (CR 721.3c–d / Gatherer ruling 6198): shuffle it into its
owner's library instead of putting it into its owner's graveyard. Copies of Omen spells
are also Omen spells (CR 721.3c), take the same `.library obj.owner` zone move and
`shuffleLibrary` path during resolution (CR 721.3d), and then cease to exist during the
subsequent CR 704.5e state-based action sweep. -/
def resolveOmenSpell (g : Game) (entry : StackEntry) (obj : GameObject) : Game :=
  let finishCause := some (EventCause.gameRule .omenSpellResolved)
  let permName :=
    if obj.isCopy then s!"The copy of {g.name obj}"
    else (obj.adventurerCard.map (·.combinedName)).getD (g.name obj)
  let (g, newId) := g.move obj.id (.library obj.owner) none
    (verb := some .resolve) (actor := some entry.controller) (cause := finishCause)
  match g.findObject? newId with
  | some o =>
    if o.zone == .library obj.owner then
      let g := g.shuffleLibrary obj.owner
      g.logMsg s!"{permName} is shuffled into {g.playerName obj.owner}'s library (CR 721.3d)"
    else g
  | none => g

/-- Complete the post-`ceaseToExist` CR 608.2n / 715.4 step of `.ability` resolution
(either immediately in `finishOneResolution` or after a `sbaPaused` replacement
choice finishes via `PostStep.finishAbilityResolution`). -/
def finishAbilityResolutionTail (g : Game) (snap : EventObject) (controller : PlayerId)
    (sourceId : Option ObjectId) (sagaChapter : Option Nat)
    (ab? : Option TriggeredAbility) (alreadyResolved : Bool) : Game :=
  let finalSagaPlayer? :=
    match sagaChapter, sourceId.bind g.findObject? with
    | some n, some src =>
      if src.isOnBattlefield && g.hasSubtype src .saga then
        let finalCh := g.finalChapterNumber src
        match g.controllerOf src with
        | some p =>
          if finalCh > 0 && n == finalCh then some p else none
        | none => none
      else none
    | _, _ => none
  match finalSagaPlayer? with
  | some p =>
    g.finishSagaFinalChapter p (snap := some snap) (sourceId := sourceId)
      (ability := ab?) (alreadyResolved := alreadyResolved)
  | none =>
    if alreadyResolved then g
    else
      g.record (GameEvent.resolved g.turnNumber controller 0 snap
        (sourceId := sourceId) (ability := ab?)
        (cause := some (.gameRule .abilityFinishedResolving)))

/-- Perform the final CR 608.2n / 608.2p / 608.3 stack-exit and `StackObjectEvent.resolved`
step for one finished `ResolutionFinish`. -/
def finishOneResolution (g : Game) (fin : ResolutionFinish) : Game :=
  match fin with
  | .ability objId snap controller sourceId sagaChapter =>
    let ab? := (g.findObject? objId).bind (·.triggeredAbility)
    let alreadyResolved := g.events.any fun e =>
      e.turn == g.turnNumber &&
        match e.change with
        | .rules (.stackObject (.resolved eo ..)) => eo.id == some objId
        | _ => false
    let g :=
      match g.findObject? objId with
      | some (cur : GameObject) =>
        if cur.zone == Zone.stack then
          g.ceaseToExist objId (cause := some (.gameRule .abilityFinishedResolving))
        else g
      | none =>
        if g.stack.any (·.objectId == objId) then
          g.change (.removeStackEntry objId)
        else g
    if g.sbaPaused then
      g.chainWork
        (.finishPostStep (.finishAbilityResolution snap controller sourceId sagaChapter ab? alreadyResolved))
    else
      g.finishAbilityResolutionTail snap controller sourceId sagaChapter ab? alreadyResolved
  | .spell entry snap _fromGy =>
    match g.findObject? entry.objectId with
    | none =>
      let g :=
        if g.stack.any (·.objectId == entry.objectId) then
          g.change (.removeStackEntry entry.objectId)
        else g
      g.record (GameEvent.resolved g.turnNumber entry.controller 0 snap
        (cause := some (.gameRule .instantOrSorceryFinishedResolving)))
    | some (obj : GameObject) =>
      if obj.zone != Zone.stack then
        let g :=
          if g.stack.any (·.objectId == entry.objectId) then
            g.change (.removeStackEntry entry.objectId)
          else g
        g.record (GameEvent.resolved g.turnNumber entry.controller 0 snap
          (cause := some (.gameRule .instantOrSorceryFinishedResolving)))
      else
        let finishCause : EventCause :=
          if obj.isAdventureSpell && !obj.isCopy then .gameRule .adventureSpellResolved
          else if obj.isOmenSpell then .gameRule .omenSpellResolved
          else if g.isAura obj || (g.isPermanentCard obj && !g.isLand obj) then
            .gameRule .permanentSpellResolved
          else .gameRule .instantOrSorceryFinishedResolving
        -- CR 702.34a / 702.180a: only a spell actually cast via Flashback or Harmonize is exiled; a non-Flashback
        -- graveyard cast (Bilbo's `mayCastFromGraveyard`) goes to the graveyard as usual.
        let hasFlashback := g.castViaFlashback obj
        let hasHarmonize := g.castViaHarmonize obj
        let hasAftermath := g.castViaAftermath obj
        let hasJumpStart := g.castViaJumpStart obj
        -- CR 702.192a: Paradigm spell abilities — on first resolution of a spell you control
        -- with this name, install the recurring precombat-main delayed trigger, then exile this spell.
        let hasParadigm := (g.currentKeywords obj).contains (.simple (.mechanic .paradigm))
        let g :=
          if hasParadigm then
            let cardName := (g.copiableValues obj).name
            let alreadyResolvedByCtrl :=
              (g.findPlayer? entry.controller).any (·.paradigmResolvedNames.contains cardName) ||
                g.events.any fun e =>
                  match e.change with
                  | .rules (.stackObject (.resolved eo 0 none none)) =>
                    eo.controller == some entry.controller && eo.name == cardName && !eo.types.isEmpty
                  | _ => false
            if !cardName.isEmpty && !alreadyResolvedByCtrl then
              let snapshot := { g.copiableValues obj with
                isToken := false
                otherFace := (g.copiableValues obj).otherFace.map (fun f => { f with isToken := false }) }
              let g := g.change (.player entry.controller (.addParadigmResolvedName cardName))
              (g.registerDelayedTrigger {
                controller := entry.controller
                source := some obj
                kind := .paradigmCast cardName snapshot
                cause := finishCause
              }).logMsg s!"{cardName} establishes a paradigm for {g.playerName entry.controller} (CR 702.192a)"
            else g
          else g
        let hasActiveBuyback := g.hasBuyback obj && GameEvent.wasBuybackPaid g.events obj.id
        let g :=
          if obj.isAdventureSpell && !hasActiveBuyback then
            g.resolveAdventureSpell entry obj
          else if obj.isOmenSpell && !hasActiveBuyback then
            g.resolveOmenSpell entry obj
          else if g.isAura obj && !g.isInstantOrSorcery obj then
            g.resolveAuraSpell entry obj
          else if GameEvent.castWithMutate g.events obj.id && !g.isInstantOrSorcery obj then
            g.resolveMutateSpell entry obj
          else if g.isPermanentCard obj && !g.isLand obj && !g.isInstantOrSorcery obj then
            let copyMods? := obj.spellCopyEnterMods?
            let copyCounters := g.evalSpellCopyEnterCounters entry.controller obj copyMods?
            let sneak := g.sneakPaid obj.id
            let sneakWhom := g.sneakAttackWhom? obj.id
            let sneakTarget :=
              if sneak then
                (g.sneakAttackTarget? obj.id).orElse (fun _ => sneakWhom.map AttackTarget.player)
              else none
            let (g, newId) := g.putOntoBattlefield obj.id entry.controller
              (tapped := sneak || copyMods?.any (·.tapped))
              (attacking := sneak)
              (attackingTarget := sneakTarget)
              (extraEntersWith := copyCounters)
              (verb := some .resolve)
              (actor := some entry.controller)
              (cause := some finishCause)
            if let .chooseReplacement .. := g.pending then
              g.chainWork (.afterLastPermanentEnters (some obj.id) (copyMods? := copyMods?))
            else
              match g.findObject? newId with
              | some o =>
                if o.isOnBattlefield then
                  let g := g.applySpellCopyEnterMods o copyMods? finishCause
                  let g :=
                    match o.attachedTo.bind g.findObject? with
                    | some host => g.logMsg s!"{g.name o} enters the battlefield attached to {g.name host}"
                    | none => g.logMsg s!"{g.name o} enters the battlefield"
                  g.afterPermanentEnters o
                else g
              | none => g
          else if !obj.isCopy && !obj.printed.isToken && obj.zone == .stack &&
              (g.currentKeywords obj).contains (.simple (.mechanic .cipher)) &&
              !(g.creaturesControlledBy entry.controller).isEmpty then
            -- CR 702.99a / OTC rulings 10943, 10959, 11040, 11072: Cipher's spell ability lets you
            -- exile this spell card encoded on a creature you control as it resolves (before any
            -- graveyard/exile replacement applies).
            let cipherCands := (g.creaturesControlledBy entry.controller).map (·.id)
            g.beginResolutionChoice entry.controller
              (.chooseObjects {
                candidates := cipherCands
                prompt := s!"may exile {g.name obj} encoded on a creature you control (cipher), or decline"
                policy := .range 0 1 true
                defaultPick := .first 1
                action := .cipherEncode obj.id finishCause
                liveZone? := some .battlefield
              })
              s!"{g.playerName entry.controller} may exile {g.name obj} encoded on a creature they control (cipher)"
          else if hasParadigm then
            -- CR 702.192a: Paradigm's second spell ability is the one-shot instruction "Exile this spell."
            let objName := g.name obj
            let (g, _) := g.move obj.id .exile none
              (verb := some .resolve) (actor := some entry.controller) (cause := some finishCause)
            if let .chooseReplacement .. := g.pending then
              g.chainWork
                (.finishPostStep (.logExiledIfInExile obj.id s!"{objName} is exiled (paradigm)"))
            else if (g.followMovedToZone? obj.id (· == .exile)).isSome then
              g.logMsg s!"{objName} is exiled (paradigm)"
            else g
          else if (hasFlashback || hasHarmonize || hasAftermath || hasJumpStart) && !hasActiveBuyback then
            let objName := g.name obj
            let tag :=
              if hasFlashback then "flashback"
              else if hasHarmonize then "harmonize"
              else if hasAftermath then "aftermath"
              else "jump-start"
            let (g, _) := g.move obj.id .exile none
              (verb := some .resolve) (actor := some entry.controller) (cause := some finishCause)
            if let .chooseReplacement .. := g.pending then
              g.chainWork
                (.finishPostStep (.logExiledIfInExile obj.id s!"{objName} is exiled ({tag})"))
            else if (g.followMovedToZone? obj.id (· == .exile)).isSome then
              g.logMsg s!"{objName} is exiled ({tag})"
            else g
          else
            g.moveToOwnerGraveyard obj s!"{g.name obj} goes to the graveyard"
              (verb := some .resolve) (actor := some entry.controller) (cause := some finishCause)
        if g.pending == .none && g.afterRandom == .none then
          g.record (GameEvent.resolved g.turnNumber entry.controller 0 snap
            (cause := some finishCause))
        else
          g.change (.pendingResolvedEvent (some (snap, entry.controller, finishCause)))

/-- Reopen a deferred `pendingMayCastFromExile` or `pendingFreeCopies` stash on
`topFrame` once any intervening `Pending` prompt and `proposedSpell` have
cleared (CR 704.5e / 707.10a / 800.4a). -/
partial def reopenDeferredExileCasts (g : Game) : Game :=
  let g : Game := g.reopenPendingMayCastFromExile
  g.reopenPendingFreeCopies

/-- True when `g.tasks` still has non-driver work, an active interpreter frame,
or an SBA fixpoint pending ahead of resolution cleanup. -/
private def hasBlockingResolutionTasks (g : Game) : Bool :=
  g.tasks.any fun
    | .work _ | .interp _ | .sbaFixpoint _ => true
    | .proposalScope .. | .driver _ => false

/-- Drain completed `ContinuationFrame`s once all `Pending`, `afterRandom`, and
batch continuations have finished, running deferred CR 608.2n / 608.2p / 608.3
stack-exit actions and popping frames back to `#[]`. -/
private partial def completeActiveResolutionsLoop (g : Game) : Game :=
  if !g.over && (g.pending != .none || g.afterRandom != .none || g.currentBatch.isSome ||
      g.hasBlockingResolutionTasks ||
      (g.proposedSpell.isNone &&
        (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome))) then g
  else
    match g.continuations.back? with
    | none =>
      if g.over then
        Id.run do
          let mut g := g
          if g.pending != .none then
            g := g.change (.pending .none)
          if g.afterRandom != .none then
            g := g.change (.afterRandom .none)
          if g.proposedSpell.isSome then
            g := g.change (.proposedSpell none)
          while g.hasProposalScope do
            g := g.change .clearProposalScope
          if !g.tasks.isEmpty then
            g := g.change (.setTasks #[])
          return g
      else g.promptTriggerTargetsIfNeeded
    | some top =>
      if g.over then
        -- Game ended during resolution (CR 104.1): clean up any resolving stack
        -- entry and drain `g.continuations` without running further game actions.
        let g :=
          match top.resolutionFinish with
          | some (.ability objId ..) =>
            let g :=
              if g.stack.any (·.objectId == objId) then
                g.change (.removeStackEntry objId)
              else g
            match g.findObject? objId with
            | some (o : GameObject) =>
              if o.zone == Zone.stack then
                g.ceaseToExist objId (cause := some (.gameRule .abilityFinishedResolving))
                  (reconcileControl := false)
              else g
            | none => g
          | some (.spell entry ..) =>
            if g.stack.any (·.objectId == entry.objectId) then
              g.change (.removeStackEntry entry.objectId)
            else g
          | none => g
        completeActiveResolutionsLoop (g.change .popContinuationFrame)
      else if let some (snap, ctrl, fc) := top.pendingResolvedEvent then
        let g := (g.change (.pendingResolvedEvent none)).record
          (GameEvent.resolved g.turnNumber ctrl 0 snap (cause := some fc))
        completeActiveResolutionsLoop (g.change .popContinuationFrame)
      else if let some fin := top.resolutionFinish then
        let g := g.changes #[
          .resolutionFinish none,
          .resolvingSpell none,
          .resolvingAbility none,
          .resolvingDivision #[]]
        let g := g.finishOneResolution fin
        if g.pending != .none || g.afterRandom != .none || g.currentBatch.isSome ||
            g.hasBlockingResolutionTasks ||
            (g.proposedSpell.isNone &&
              (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome)) then g
        else completeActiveResolutionsLoop (g.change .popContinuationFrame)
      else
        completeActiveResolutionsLoop (g.change .popContinuationFrame)

def completeActiveResolutions (g : Game) : Game :=
  if !g.over && (g.pending != .none || g.afterRandom != .none || g.currentBatch.isSome ||
      g.hasBlockingResolutionTasks ||
      (g.proposedSpell.isNone &&
        (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome))) then g
  else
    match g.continuations.back? with
    | none =>
      if g.over then completeActiveResolutionsLoop g
      else g.promptTriggerTargetsIfNeeded
    | some _ => completeActiveResolutionsLoop g

/-- Trampoline step for `ControlDriver.finishResolution` (CR 117.3b / 608.2n /
608.2p / 608.3): reopen deferred exile/free-copy casts once active prompts and
proposals clear, drain completed `ContinuationFrame`s, and ensure an enclosing
priority driver exists when resolution completes. -/
def stepFinishResolution (g : Game) : Game :=
  if g.over then
    g.completeActiveResolutions
  else if g.pending != .none || g.afterRandom != .none then
    g.chainTask (.driver .finishResolution)
  else if g.proposedSpell.isNone &&
      (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome) then
    let g := g.reopenDeferredExileCasts
    if g.over then g.completeActiveResolutions
    else g.chainTask (.driver .finishResolution)
  else
    let g := g.completeActiveResolutions
    if g.over then g
    else if !g.continuations.isEmpty ||
        (g.proposedSpell.isNone &&
          (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome)) then
      g.chainTask (.driver .finishResolution)
    else g

/-- CR 603.8: Queue state-triggered abilities (`TriggerPattern.stateCondition`) whose
condition currently holds and that are not already on the stack or waiting to be put
on the stack (e.g. Nine Lives). -/
def queueStateTriggers (g : Game) : Game := Id.run do
  let mut g := g
  for o in g.battlefield do
    if let some ctrl := g.controllerOf o then
      if g.stillInGame ctrl then
        let env : EvalEnv := { controller := ctrl, sourceId := some o.id }
        for ab in g.triggeredAbilities o do
          for (atomicPat, whenConds) in ab.pattern.flattenDisjuncts do
            match atomicPat with
            | .stateCondition cond =>
              let alreadyOnStack := g.stack.any fun se =>
                (g.findObject? se.objectId).any fun so =>
                  so.sourceId == some o.id && so.triggeredAbility == some ab
              let alreadyWaiting := g.waitingTriggers.any fun wt =>
                wt.source.id == o.id && wt.ability == ab
              if !alreadyOnStack && !alreadyWaiting &&
                  whenConds.all (EvalExpr.evalCondition g env) &&
                  EvalExpr.evalCondition g env cond then
                let wt : WaitingTrigger := {
                  controller := ctrl
                  source := o
                  ability := ab
                  pattern := atomicPat
                }
                g := g.change (.waitingTriggers (g.waitingTriggers.push wt))
            | _ => pure ()
  return g

/-- Trampoline step for `ControlDriver.receivePriority` (CR 117.3 / 603.3b /
704.3): complete active resolutions, run SBAs via `.sbaFixpoint`, stack waiting
triggers in APNAP order, recheck SBAs, and grant priority to `p` once idle. -/
def stepReceivePriority (g : Game) (p : PlayerId) (stage : PriorityStage) : Game :=
  let p := g.priorityInstead p
  if g.over then
    g.completeActiveResolutions
  else if g.pending != .none || g.afterRandom != .none then
    g.chainTask (.driver (.receivePriority p stage))
  else
    match stage with
    | .full =>
      if g.proposedSpell.isNone &&
          (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome) then
        let g := g.reopenDeferredExileCasts
        if g.over then g.completeActiveResolutions
        else g.chainTask (.driver (.receivePriority (g.priorityInstead p) .full))
      else
        let g := g.completeActiveResolutions
        let p := g.priorityInstead p
        if g.over then g
        else if g.pending != .none || g.afterRandom != .none || !g.continuations.isEmpty then
          g.chainTask (.driver (.receivePriority p .full))
        else if g.triggerNeedingTargets.isSome then
          (g.chainTask (.driver (.receivePriority p .full))).promptTriggerTargetsIfNeeded
        else
          let g := g.chainTask (.sbaFixpoint {})
          g.chainTask (.driver (.receivePriority p .afterSba))
    | .afterSba | .stackingTriggers =>
      let g := g.queueStateTriggers
      if g.triggerNeedingTargets.isSome then
        (g.chainTask (.driver (.receivePriority p stage))).promptTriggerTargetsIfNeeded
      else
      match g.nextTriggerStackingPlayer? with
      | none =>
        if g.waitingTriggers.isEmpty then
          if stage == .afterSba then
            g.changes #[.priority p, .consecutivePasses 0]
          else
            -- Finished this CR 603.3b pass; recheck SBAs and any new triggers.
            g.chainTask (.driver (.receivePriority p .full))
        else
          let g := g.putTriggerBatch g.currentTriggerBatch
          let p := g.priorityInstead p
          if g.over then g.completeActiveResolutions
          else g.chainTask (.driver (.receivePriority p .full))
      | some q =>
        let mine := g.waitingTriggersOf q
        let allIdentical :=
          match mine[0]? with
          | none => true
          | some first =>
            mine.size ≤ 1 ||
              mine.all (fun w =>
                w.source.id == first.source.id &&
                  w.ability == first.ability &&
                  w.pattern == first.pattern &&
                  w.causeId == first.causeId &&
                  w.causeIds == first.causeIds &&
                  w.causeController == first.causeController &&
                  w.lastKnownPower == first.lastKnownPower &&
                  w.lastKnownToughness == first.lastKnownToughness &&
                  w.delayedTrigger == first.delayedTrigger &&
                  w.abilityEffect == first.abilityEffect &&
                  w.isReflexive == first.isReflexive)
        if allIdentical || mine.all (·.ordered) then
          let g := g.putTriggerBatch mine
          let p := g.priorityInstead p
          if g.over then g.completeActiveResolutions
          else g.chainTask (.driver (.receivePriority p .stackingTriggers))
        else
          let g := g.chainTask (.driver (.receivePriority p .stackingTriggers))
          (g.change (.pending (.chooseTriggerToStack q))).logMsg
            s!"{g.playerName q} chooses the order of triggered abilities (CR 603.3b)"

/-- CR 704.3 / 603.3b: finish any completed active resolutions, check state-based
actions, put waiting triggers on the stack in APNAP order, recheck SBAs, and
grant priority to `p`. `recheckSba` is false while still placing the current
CR 603.3b batch. -/
def receivePriorityWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (recheckSba := true) : Game :=
  let p := g.priorityInstead p
  let stage : PriorityStage := if recheckSba then .full else .stackingTriggers
  if g.over then g.completeActiveResolutions
  else if g.pending != .none || g.afterRandom != .none then
    if g.hasControlOwner then g
    else g.insertBottomDriver (.receivePriority p stage)
  else
    let base := g.tasks.size
    let g := drain (g.pushTask (.driver (.receivePriority p stage))) base
    if g.over && !g.suppressInteractiveReplay then g.completeActiveResolutions else g

/-- Run `putCountersCore` on `oid` with post-replacement log `logKind`. -/
def putCountersDeferredLog (g : Game) (oid : ObjectId) (kind : CounterKind)
    (n : Nat) (byPlayer : Option PlayerId) (logKind : PutCounterLog)
    (cause : Option EventCause := none) : Game :=
  g.putCountersCore oid kind n (byPlayer := byPlayer) (cause := cause) (log? := some logKind)

/-- CR 701.39a / CR 101.4 / CR 800.4a,d: Phase 2 of Bolster — simultaneously put `n`
`+1 / +1` counters on every chosen creature still on the battlefield (inside a single
batch when multiple creatures are bolstered). A creature whose chooser left the game
under CR 800.4a but that remains on the battlefield (e.g., returned to its owner when
control effects ended) still receives the counters and remains in `StepOutcome.objects`
(CR 701.39a / 608.2c / 609.3), attributing the counter placement via `Game.counterPutter`
so the departed player is not recorded as the putter (CR 800.4d). When `n == 0`, no
counter event is emitted and no `"one or more"` counter replacements or triggers apply
(CR 122.6 / 614.1), while chosen creatures are still returned in `StepOutcome.objects`.
If any counter placement pauses on non-commuting CR 616.1 replacements, `putCountersCore`
automatically chains subsequent `WorkStep.putCounters` inside the open batch before
`WorkStep.closeBatch`. -/
def stepBolsterPut (g : Game) (chosen : Array (PlayerId × ObjectId)) (n : Nat)
    (cause : EventCause) : Game × StepOutcome :=
  let liveChosen := chosen.filter fun (_, cid) =>
    (g.findObject? cid).any (·.isOnBattlefield)
  let bolstered := liveChosen.map Prod.snd
  let ov : StepOutcome := { objects := bolstered, succeeded := !bolstered.isEmpty }
  if liveChosen.isEmpty || n == 0 then
    (g, ov)
  else
    let runPuts (g : Game) : Game :=
      liveChosen.foldl (fun acc (p, cid) =>
        let putter? :=
          if acc.stillInGame p then some p
          else
            ((acc.counterPutter none).filter acc.stillInGame).orElse fun _ =>
              ((acc.findObject? cid).bind (acc.controllerOf ·)).filter acc.stillInGame
        let logKind :=
          match putter? with
          | some q => PutCounterLog.playerPutsOn q
          | none => .isPutOn
        acc.putCountersDeferredLog cid .plusOnePlusOne n putter? logKind
          (cause := some cause)) g
    let g' :=
      if liveChosen.size > 1 && g.currentBatch.isNone then
        g.withBatch (some cause) runPuts
      else
        runPuts g
    (g', ov)

/-- CR 701.39a / CR 101.4: Phase 1 of Bolster — step through living players in
`remainingPlayers` in APNAP order, letting each player who controls at least one creature
choose a creature they control with the least toughness (or tied for least toughness).
Once all players have chosen, `stepBolsterPut` applies all `+1 / +1` counter placements
simultaneously. -/
def stepBolsterChoose (g : Game) (remainingPlayers : Array PlayerId) (n : Nat)
    (cause : EventCause) (chosen : Array (PlayerId × ObjectId) := #[]) :
    Game × Option StepOutcome := Id.run do
  let mut chosen := chosen
  for i in [0:remainingPlayers.size] do
    if let some p := remainingPlayers[i]? then
      if g.stillInGame p then
        let tail := remainingPlayers.extract (i + 1) remainingPlayers.size
        let tied := g.leastToughnessCreatures p
        if !tied.isEmpty then
          if h1 : tied.size = 1 then
            chosen := chosen.push (p, (tied[0]'(by omega)).id)
          else
            let cands := tied.map (·.id)
            let g1 := g.beginResolutionChoice p
              (.chooseObjects {
                candidates := cands
                prompt := s!"choose a creature you control with the least toughness to bolster {n}"
                policy := .range 1 1 false
                defaultPick := .first 1
                action := .chooseBolsterTarget p n cause tail chosen
                liveZone? := some .battlefield
              })
              s!"{g.playerName p} chooses a creature with the least toughness to bolster {n}"
            return (g1, none)
  let (g', ov) := g.stepBolsterPut chosen n cause
  return (g', some ov)

/-- Whether some counter kind on `oid` now exceeds its count in `before`, i.e.
counters were actually placed after replacements (CR 122.1 / 614.6). -/
def countersIncreasedSince (g : Game) (oid : ObjectId) (before : CounterBag) : Bool :=
  match g.findObject? oid with
  | none => false
  | some o =>
    o.status.toCounterBag.any fun (k, n) =>
      n > ((before.find? (·.1 == k)).map (·.2)).getD 0

/-- Log `msg` only when `countersIncreasedSince oid before` (CR 122.1 / 614.6). -/
def logIfCountersIncreased (g : Game) (oid : ObjectId) (before : CounterBag)
    (msg : String) : Game :=
  if g.countersIncreasedSince oid before then g.logMsg msg else g

/-- Unified two-pass simultaneous battlefield entry runner (`WorkStep.enterBattlefieldBatch`),
shared by `LibrarySearch.placeSearchedBatch` and `Choices.putToBattlefieldLoop`.
Moves all `remainingIds` onto `.battlefield` against shared `preBattlefield` (CR 303.4f /
608.2c), then runs entry logs, optional haste, and `afterPermanentEnters` on each entered
object, pausing cleanly across CR 616.1 / 704.5j choices. -/
def enterBattlefieldBatch (g : Game) (controller : PlayerId)
    (remainingIds : Array ObjectId)
    (entered : Array (ObjectId × String) := #[])
    (useCardOwner : Bool := false) (haste : Bool := false)
    (tapped : Bool := false) (onlyFoodArtifact : Bool := false)
    (entryLog : PutBattlefieldEntryLog := .none)
    (extraEntersWith : CounterBag := #[])
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (pauseOnAnyPending : Bool := false) : Game := Id.run do
  let isPaused (gCur : Game) : Bool :=
    if pauseOnAnyPending then gCur.sbaPaused || gCur.pending != .none else gCur.sbaPaused
  if isPaused g then
    return g.chainWork
      (.enterBattlefieldBatch controller remainingIds entered
        useCardOwner haste tapped onlyFoodArtifact entryLog extraEntersWith
        cause preBattlefield pauseOnAnyPending)
  let preBf := preBattlefield.getD g.battlefield
  let mut g := g
  let mut enteredAcc := entered
  for i in [0:remainingIds.size] do
    let some id := remainingIds[i]? | continue
    match g.findObject? id with
    | none => pure ()
    | some o =>
      if onlyFoodArtifact && (o.zone != .graveyard o.owner || !isDiscardableCard o) then
        pure ()
      else
        let name := g.name o
        let ctrl := if useCardOwner then o.owner else controller
        let coIds := remainingIds.extract i remainingIds.size
        let (g', _) :=
          if onlyFoodArtifact then
            g.move id .battlefield (some ctrl)
              (summoningSick := true) (applyHope := false)
              (onlyFoodArtifact := true) (preBattlefield := some preBf) (cause := cause)
              (coEnteringIds := coIds)
          else
            g.putOntoBattlefield id ctrl (tapped := tapped)
              (extraEntersWith := extraEntersWith)
              (preBattlefield := some preBf) (cause := cause)
              (coEnteringIds := coIds)
        g := g'
        enteredAcc := enteredAcc.push (id, name)
        if isPaused g then
          let rem := remainingIds.extract (i + 1) remainingIds.size
          return g.chainWork
            (.enterBattlefieldBatch controller rem enteredAcc
              useCardOwner haste tapped onlyFoodArtifact entryLog extraEntersWith
              cause (some preBf) pauseOnAnyPending)
  for j in [0:enteredAcc.size] do
    let some (fromId, origName) := enteredAcc[j]? | continue
    match g.followMovedToZone? fromId (· == .battlefield) with
    | none => pure ()
    | some enteredObj =>
      match entryLog with
      | .none => pure ()
      | .enters => g := g.logMsg s!"{g.name enteredObj} enters the battlefield"
      | .entersTapped => g := g.logMsg s!"{g.name enteredObj} enters tapped"
      | .playerPuts p =>
        let phrase := if tapped then " onto the battlefield tapped" else " onto the battlefield"
        g := g.logMsg s!"{g.playerName p} puts {origName}{phrase}"
      if haste then
        g := g.createEffect (.keywordsUntilEot enteredObj.id #[Keyword.haste]) (cause := cause)
      if onlyFoodArtifact then
        if let some cur := g.findObject? enteredObj.id then
          g := g.logMsg s!"{g.name cur} returns as a Food artifact"
      if let some cur := g.findObject? enteredObj.id then
        if cur.isOnBattlefield then
          g := g.afterPermanentEnters cur
      if isPaused g then
        let remEntered := enteredAcc.extract (j + 1) enteredAcc.size
        if !remEntered.isEmpty then
          g := g.chainWork
            (.enterBattlefieldBatch controller #[] remEntered
              useCardOwner haste tapped onlyFoodArtifact entryLog extraEntersWith
              cause (some preBf) pauseOnAnyPending)
        return g
  return g

/-- Pause-safe loop returning cards exiled with "until an opponent becomes the
monarch" (Palace Jailer, CR 610.3 / 616.1) one at a time, suspending across
`g.sbaPaused` and running `afterPermanentEnters` for each card only once its
battlefield entry completes. -/
def returnExiledOnOpponentMonarchLoop (g : Game)
    (remaining : Array (EffectId × ObjectId))
    (cause : Option EventCause := none)
    (pendingReturn : Option (ObjectId × String) := none) : Game := Id.run do
  if g.sbaPaused then
    return g.chainWork (.returnExiledOnOpponentMonarchLoop remaining cause pendingReturn)
  let mut g := g
  if let some (prevExiledId, prevName) := pendingReturn then
    if let some ent := g.followMovedToZone? prevExiledId (· == .battlefield) then
      if ent.isOnBattlefield then
        g := (g.logMsg s!"{prevName} returns to the battlefield").afterPermanentEnters ent
        if g.sbaPaused then
          if !remaining.isEmpty then
            return g.chainWork (.returnExiledOnOpponentMonarchLoop remaining cause none)
          return g
  for i in [0:remaining.size] do
    let some (eid, exiledId) := remaining[i]? | continue
    let rem := remaining.extract (i + 1) remaining.size
    g := g.expireEffectById eid (cause := cause)
    if let some o := g.findObject? exiledId then
      if o.zone == .exile && !o.printed.isToken && g.stillInGame o.owner then
        let oName := g.name o
        let (g1, _) := g.putOntoBattlefield exiledId o.owner (cause := cause)
        g := g1
        if g.sbaPaused then
          return g.chainWork (.returnExiledOnOpponentMonarchLoop rem cause (some (exiledId, oName)))
        if let some ent := g.followMovedToZone? exiledId (· == .battlefield) then
          if ent.isOnBattlefield then
            g := (g.logMsg s!"{oName} returns to the battlefield").afterPermanentEnters ent
            if g.sbaPaused then
              if !rem.isEmpty then
                return g.chainWork (.returnExiledOnOpponentMonarchLoop rem cause none)
              return g
  return g

/-- Return cards exiled with "until an opponent becomes the monarch" (Palace Jailer, CR 610.3)
immediately when `newMonarch` becomes the monarch if `newMonarch` is an opponent of the exiler,
and expire any `.whilePlayerIsMonarch q` continuous effects or delayed triggers where `q != newMonarch`
(e.g. Garland, Royal Kidnapper). -/
def returnExiledOnOpponentMonarch (g : Game) (newMonarch : PlayerId)
    (cause : Option EventCause := none) : Game :=
  let g :=
    let pre := g
    let g := g.expireEffectSet (fun _ _ e =>
      match e.duration with
      | .whilePlayerIsMonarch q => q != newMonarch
      | _ => false) {
      cause := cause
      preState? := some pre
      includePhasedOut := true
      openBatch := g.currentBatch.isNone
      reconcileControl := true
      reconcileIfEmpty := false
      flushLinkedExile := false
      controlLogStyle := .revertsTo
      expireRemaining := false
    }
    let expiredDts := g.delayedTriggers.filter fun dt =>
      match dt.kind with
      | .generic _ _ _ _ _ (.whilePlayerIsMonarch q) _ _ => q != newMonarch
      | _ => false
    expiredDts.foldl (fun acc dt =>
      acc.record (GameEvent.delayedTriggerExpired acc.turnNumber dt (cause.getD (.gameRule .continuousEffect)))) g
  let matching : Array (EffectId × ObjectId) := g.activeEffects.filterMap fun (eid, e) =>
    match e with
    | .gameRule (.returnOnOpponentMonarch exiledId exiler) d =>
      if newMonarch != exiler && !g.areTeammates newMonarch exiler && g.durationActive d then
        some (eid, exiledId)
      else none
    | _ => none
  if matching.isEmpty then g
  else g.returnExiledOnOpponentMonarchLoop matching cause

end Game
end Mtg.Engine
