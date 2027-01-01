import Mtg.Engine.Game.TriggerMatch.Patterns
import Mtg.Engine.Game.Layers.CombatQueries
import Mtg.Engine.Game.Layers.Snapshot

/-!
# Two-Pass Trigger Matching & Deduplication (`Game.TriggerMatch.Match`)

`queueTriggerAb`, `TriggerDedupState`, `matchBuiltinAndDelayedTriggers`, and
CR 603.10a–f two-pass `matchTriggers`.
-/

namespace Mtg.Engine
namespace Game

/-- Queue one matched trigger onto `(waiting, firedSources)`, checking CR 800.4d,
CR 603.2 `whenCond?`, CR 603.4 `interveningIf?`, CR 603.2h per-turn caps,
CR 603.2d `extraTriggerCopies`, and Windcrag Siege Mardu attack doubling. -/
@[noinline] private def queueTriggerAb (post : Game) (board : Game) (controller : PlayerId)
    (source : GameObject) (ab : TriggeredAbility) (matchedPat : TriggerPattern)
    (whenConds : Array Condition := #[])
    (lastKnownPower : Option Int := none) (lastKnownToughness : Option Int := none)
    (cause : Option GameObject := none) (causeController : Option PlayerId := none)
    (causePlayers : Array PlayerId := #[])
    (causeVotes : Array (PlayerId × VoteChoice) := #[])
    (causeCounters : CounterBag := #[])
    (eventCause : Option EventCause := none) (causeIds : Array ObjectId := #[])
    (causeEv? : Option GameEvent := none)
    (delayedStepEnv : Array (VarId × StepOutcome) := #[])
    (triggerLkiObjects : Array (ObjectId × EventObject) := #[])
    (grantorId? : Option ObjectId := none)
    (causedByAttack : Bool := false)
    (causeAttachmentId? : Option ObjectId := none)
    (matchedDamagePackets : Array DamagePacket := #[])
    (w : Array WaitingTrigger) (fs : Array (ObjectId × Option ObjectId × TriggeredAbility)) :
    Array WaitingTrigger × Array (ObjectId × Option ObjectId × TriggeredAbility) :=
  if !post.stillInGame controller then (w, fs)
  else if ab.isManaAbility &&
      (match matchedPat with
       | .activateAbility _ _ (.tappedForMana _ _ requireTap) _ _ _ _ _ _ => requireTap
       | .activateAbility _ _ .manaAbility _ _ _ _ _ _ => true
       | _ => false) then (w, fs)
  else if !whenConds.all (board.evalTriggerCondWithTargeting controller (some source) cause ·
      (some Game.spellCouldTargetPerm) (causeController := causeController)) then (w, fs)
  else if !board.triggerConditionHolds controller ab cause (some source)
      (causeController := causeController) then (w, fs)
  else if ab.onceEachTurn &&
      (post.loggedTriggeredThisTurn source.id ab grantorId? ||
        fs.any (fun (sid, gid?, a) => sid == source.id && gid? == grantorId? && a == ab)) then (w, fs)
  else if ab.onceEver &&
      (post.loggedTriggeredEver source.id ab grantorId? ||
        fs.any (fun (sid, gid?, a) => sid == source.id && gid? == grantorId? && a == ab)) then (w, fs)
  else if ab.optionalOnceEachTurn && post.optionalOnceUsedThisTurn source.id then (w, fs)
  else
    let turnLimitMax? : Option Nat :=
      match ab.limit with
      | .timesEachTurn n => some n
      | _ => none
    let usedThisTurn :=
      match turnLimitMax? with
      | some _ =>
        post.loggedTriggeredCountThisTurn source.id ab grantorId? +
          (fs.filter (fun (sid, gid?, a) => sid == source.id && gid? == grantorId? && a == ab)).size
      | none => 0
    if turnLimitMax?.any (fun lim => usedThisTurn ≥ lim) then (w, fs)
    else
    let copies0 := board.extraTriggerCopies controller source (causeEv? := causeEv?)
      (matchedPat? := some matchedPat) (matchedDamagePackets := matchedDamagePackets) + 1
    let copies :=
      match turnLimitMax? with
      | some lim => min copies0 (lim - usedThisTurn)
      | none => copies0
    if copies == 0 then (w, fs)
    else
    let fs :=
      if ab.onceEachTurn || ab.onceEver then fs.push (source.id, grantorId?, ab)
      else if turnLimitMax?.isSome then fs ++ Array.replicate copies (source.id, grantorId?, ab)
      else fs
    let curSource :=
      if source.isLkiSnapshot || board.findObject? source.id == some source then source
      else
        ((post.findObject? source.id).filter fun o =>
          !(o.zone == .battlefield && o.status.phasedOut && !source.status.phasedOut)).getD source
    let wt : WaitingTrigger :=
      { controller, source := curSource, ability := ab, pattern := matchedPat,
        lastKnownPower, lastKnownToughness,
        causeId := cause.map (·.id), causeIds, causeAttachmentId?, cause, causeController, causePlayers,
        causeVotes, causeCounters,
        delayedStepEnv, triggerLkiObjects,
        grantorId?, causedByAttack,
        checked := true, eventCause }
    (w ++ Array.replicate copies wt, fs)

/-- Per-`(source, occurrenceIndex, ability)` deduplication state shared across
`.or` disjuncts (both delayed `.generic` triggers and the CR 603.10a–f look-back
vs. non-look-back passes) so CR 603.2c single-event deduplication and CR 700.1
`BatchGrouping` (`oncePerBatch`, `perPlayerInBatch`, `perSourceInBatch`) share
one implementation. -/
private structure TriggerDedupState where
  matchedEventIdxs : Array Nat := #[]
  firedOnce : Bool := false
  firedPlayers : Array PlayerId := #[]
  firedSources : Array ObjectId := #[]
deriving Inhabited

private def TriggerDedupState.isDup (st : TriggerDedupState) (grouping : BatchGrouping)
    (h : TriggerMatchPayload) : Bool :=
  let hitPlayer? := h.groupPlayer?.orElse (fun _ => h.causeController)
  let hitSource? := h.groupSourceId?.orElse (fun _ => h.cause.map (·.id))
  match grouping with
  | .oncePerBatch => st.firedOnce
  | .perPlayerInBatch =>
    match hitPlayer? with
    | some pid => st.firedPlayers.contains pid
    | none => st.matchedEventIdxs.contains h.eventIdx && h.overrideAbility.isNone
  | .perSourceInBatch =>
    match hitSource? with
    | some sid => st.firedSources.contains sid
    | none => st.matchedEventIdxs.contains h.eventIdx && h.overrideAbility.isNone
  | .perOccurrence | .counterThreshold .. =>
    st.matchedEventIdxs.contains h.eventIdx && h.overrideAbility.isNone

private def TriggerDedupState.record (st : TriggerDedupState)
    (h : TriggerMatchPayload) : TriggerDedupState :=
  let hitPlayer? := h.groupPlayer?.orElse (fun _ => h.causeController)
  let hitSource? := h.groupSourceId?.orElse (fun _ => h.cause.map (·.id))
  let idxs :=
    if st.matchedEventIdxs.contains h.eventIdx then st.matchedEventIdxs
    else st.matchedEventIdxs.push h.eventIdx
  let pls :=
    match hitPlayer? with
    | some pid =>
      if st.firedPlayers.contains pid then st.firedPlayers else st.firedPlayers.push pid
    | none => st.firedPlayers
  let srcs :=
    match hitSource? with
    | some sid =>
      if st.firedSources.contains sid then st.firedSources else st.firedSources.push sid
    | none => st.firedSources
  { matchedEventIdxs := idxs, firedOnce := true, firedPlayers := pls, firedSources := srcs }

private def TriggerDedupState.merge (st other : TriggerDedupState) : TriggerDedupState :=
  if !other.firedOnce then st
  else
    let idxs := other.matchedEventIdxs.foldl (fun acc x => if acc.contains x then acc else acc.push x) st.matchedEventIdxs
    let pls := other.firedPlayers.foldl (fun acc x => if acc.contains x then acc else acc.push x) st.firedPlayers
    let srcs := other.firedSources.foldl (fun acc x => if acc.contains x then acc else acc.push x) st.firedSources
    { matchedEventIdxs := idxs, firedOnce := true, firedPlayers := pls, firedSources := srcs }

/-- Built-in keyword, rule, reflexive, and delayed triggers that are not printed
entries in `CardDef.triggeredAbilities` (Monarch CR 726, Ward CR 702.21,
Cascade CR 702.85, Extort CR 702.101, Photon Blast Barrage copy-self, Bolg
reflexive sacrifice CR 603.12, and `post.delayedTriggers` CR 603.7). -/
@[noinline] private def matchBuiltinAndDelayedTriggers (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (mask : BatchEventMask)
    (controlLostList : Array (GameObject × PlayerId))
    (w : Array WaitingTrigger) (fs : Array (ObjectId × Option ObjectId × TriggeredAbility)) :
    Array WaitingTrigger × Array (ObjectId × Option ObjectId × TriggeredAbility) := Id.run do
  let mut waiting := w
  let mut firedSources := fs
  let queueWardsFor (actor : PlayerId) (stackObj : GameObject) (perms : Array GameObject)
      (w : Array WaitingTrigger) (fs : Array (ObjectId × Option ObjectId × TriggeredAbility)) :
      Array WaitingTrigger × Array (ObjectId × Option ObjectId × TriggeredAbility) :=
    perms.foldl (fun (w, fs) o =>
      match post.controllerOf o with
      | some c =>
        if o.isOnBattlefield && c != actor && !post.areTeammates c actor && !post.ignoresHexproofAndWard o then
          (post.wardCostsOn o).foldl (fun (w, fs) cost =>
            let ab := TriggeredAbility.onWard cost
            queueTriggerAb post post c o ab ab.pattern
              (cause := some stackObj) (causeController := some actor) (w := w) (fs := fs)) (w, fs)
        else (w, fs)
      | none => (w, fs)) (w, fs)
  -- Inherent monarch combat-damage trigger (CR 726.2–3 / 113.8 / 800.4a,d).
  if mask.hasDamage then
    if let some monarchPl := post.players.find? (fun pl => pl.isMonarch && post.stillInGame pl.id) then
      let attackers : Array (Option GameObject × Option ObjectId × PlayerId) :=
        batch.foldl (fun acc e =>
          match e.change with
          | .rules (.damage (.dealt pkts)) =>
            pkts.foldl (fun acc pkt =>
              if pkt.combat && pkt.amount > 0 && pkt.recipient == .player monarchPl.id then
                let srcPost? := pkt.source.id.bind post.findObject?
                let srcPre? := pkt.source.id.bind pre.findObject?
                let srcObj? : Option GameObject :=
                  match srcPost? with
                  | some so => if so.isOnBattlefield then some so else srcPre?.orElse (fun _ => some so)
                  | none => srcPre?
                let wasCreature :=
                  pkt.source.creature ||
                    (pkt.source.types.isEmpty &&
                      match srcPost?, srcPre? with
                      | some so, _ =>
                        if so.isOnBattlefield then post.isCreature so else srcPre?.any pre.isCreature
                      | none, some so => pre.isCreature so
                      | none, none => false)
                let ctrl? : Option PlayerId :=
                  pkt.source.controller.orElse fun _ =>
                    match srcPost? with
                    | some so =>
                      if so.isOnBattlefield then post.controllerOf so else srcPre?.bind pre.controllerOf
                    | none => srcPre?.bind pre.controllerOf
                match wasCreature, ctrl? with
                | true, some attCtrl =>
                  let sid? := (srcObj?.map (·.id)).orElse (fun _ => pkt.source.id)
                  if sid?.isSome && acc.any (fun (_, prevSid?, _) => prevSid? == sid?) then acc
                  else acc.push (srcObj?, sid?, attCtrl)
                | _, _ => acc
              else acc) acc
          | _ => acc) #[]
      if !attackers.isEmpty then
        let src : GameObject :=
          { printed := { name := "The monarch", types := #[] }
            id := noSourceSentinelId, owner := monarchPl.id,
            controller := some monarchPl.id, zone := .command }
        let ab : TriggeredAbility :=
          TriggeredAbility.ofPattern .combatDamageToYou
            (.player (.setStatus (.triggerPlayer .controllerOfSubject) .monarch))
        for (srcObj?, sid?, attCtrl) in attackers do
          waiting := waiting.push
            { controller := monarchPl.id, source := src, ability := ab,
              pattern := .combatDamageToYou,
              causeId := sid?, cause := srcObj?, causeController := some attCtrl,
              checked := true }
  -- CR 701.54c: The Ring emblem triggered abilities (stages 2, 3, and 4).
  -- Stage 2: "Whenever your Ring-bearer attacks, draw a card, then discard a card."
  if mask.hasAttack then
    for pl in post.players do
      if post.stillInGame pl.id && pl.theRingAbilities ≥ 2 then
        if let some rbId := pl.ringBearerId then
          let attacked := batch.any fun e =>
            match e.change with
            | .rules (.combat (.attackersDeclared _ decls)) =>
              decls.any (fun (eo, _) => eo.id == some rbId)
            | _ => false
          if attacked then
            let ringSrc : GameObject :=
              { printed := { name := "The Ring", types := #[] }
                id := noSourceSentinelId, owner := pl.id,
                controller := some pl.id, zone := .command }
            let lootBody : Instruction := .seq #[
              .player (.drawCards .you (.const 1)),
              .moveZone (.inZones .yourHand .anyObject) .graveyard .discard
                { choice? := some { chooser := .player .you, count := .exact (.const 1) } }
            ]
            let ab : TriggeredAbility := TriggeredAbility.ofPattern (.attacks (.sameAs .this)) lootBody
            waiting := waiting.push
              { controller := pl.id, source := ringSrc, ability := ab,
                pattern := ab.pattern, causeId := some rbId,
                cause := post.findObject? rbId, causeController := some pl.id,
                checked := true }
  -- Stage 3: "Whenever your Ring-bearer becomes blocked by a creature, that creature's controller sacrifices it at end of combat."
  if mask.hasBecameBlocked || mask.hasAddedBlockers then
    for pl in post.players do
      if post.stillInGame pl.id && pl.theRingAbilities ≥ 3 then
        let preRbId? := (pre.findPlayer? pl.id).bind (·.ringBearerId)
        let isPlRingBearer (atkId? : Option ObjectId) : Bool :=
          atkId?.isSome && (atkId? == pl.ringBearerId || atkId? == preRbId?)
        let blockerIds : Array ObjectId := batch.foldl (fun acc e =>
          match e.change with
          | .rules (.combat (.becameBlocked atk blks _)) =>
            if isPlRingBearer atk.id then acc ++ blks else acc
          | .rules (.combat (.addedBlockers atk blks _ _ _)) =>
            if isPlRingBearer atk.id then acc ++ blks else acc
          | _ => acc) #[]
        if !blockerIds.isEmpty then
          let ringSrc : GameObject :=
            { printed := { name := "The Ring", types := #[] }
              id := noSourceSentinelId, owner := pl.id,
              controller := some pl.id, zone := .command }
          let sacDelayedBody : Instruction :=
            .installEffect (.createDelayedTrigger {
              pattern := .stepBegins .endOfCombat (.player .any)
              duration := .untilEndOfCombat
              oneShot := true
              effect := {
                body := .moveZone (.stepObjects ⟨0⟩) .graveyard .sacrifice
                  { choice? := some { chooser := .player (.controllerOf (.stepObjects ⟨0⟩)), count := .exact (.const 1) } }
              }
            })
          let ab : TriggeredAbility :=
            TriggeredAbility.ofPattern (.becomesBlockedBy (.sameAs .this) (.hasType .creature)) sacDelayedBody
          for blkId in blockerIds do
            waiting := waiting.push
              { controller := pl.id, source := ringSrc, ability := ab,
                pattern := ab.pattern, causeId := some blkId,
                cause := post.findObject? blkId,
                delayedStepEnv := #[(⟨0⟩, { objects := #[blkId] })],
                checked := true }
  -- Stage 4: "Whenever your Ring-bearer deals combat damage to a player, each opponent loses 3 life."
  if mask.hasDamage then
    for pl in post.players do
      if post.stillInGame pl.id && pl.theRingAbilities ≥ 4 then
        let preRbId? := (pre.findPlayer? pl.id).bind (·.ringBearerId)
        let isPlRingBearer (srcId? : Option ObjectId) : Bool :=
          srcId?.isSome && (srcId? == pl.ringBearerId || srcId? == preRbId?)
        let damagedPlayers : Array PlayerId := batch.foldl (fun acc e =>
          match e.change with
          | .rules (.damage (.dealt pkts)) =>
            pkts.foldl (fun a pkt =>
              if pkt.combat && pkt.amount > 0 && isPlRingBearer pkt.source.id then
                match pkt.recipient with
                | .player q => if a.contains q then a else a.push q
                | _ => a
              else a) acc
          | _ => acc) #[]
        if !damagedPlayers.isEmpty then
          let ringSrc : GameObject :=
            { printed := { name := "The Ring", types := #[] }
              id := noSourceSentinelId, owner := pl.id,
              controller := some pl.id, zone := .command }
          let ab : TriggeredAbility :=
            TriggeredAbility.ofPattern (.damageDealt (.sameAs .this) (.player .any) true)
              (.life (.lose .opponents (.const 3)))
          for q in damagedPlayers do
            waiting := waiting.push
              { controller := pl.id, source := ringSrc, ability := ab,
                pattern := ab.pattern, causeController := some q,
                checked := true }
  -- Inherent Start your engines! speed-increase trigger (CR 702.179d):
  -- "Whenever one or more opponents lose life during your turn, if your speed is less
  -- than 4, your speed increases by 1. This ability triggers only once each turn."
  if mask.hasLifeLoss then
    let ap := post.activePlayer
    if post.stillInGame ap then
      if let some curSp := (post.findPlayer? ap).bind (·.speed) then
        if curSp ≥ 1 && curSp < 4 then
          let oppLostLife := batch.any fun ev =>
            match ev.change with
            | .rules (.life (.lost p amt _ _)) =>
              amt > 0 && p != ap && !post.areTeammates p ap
            | _ => false
          let (lo, hi) := post.turnEventRange post.turnNumber
          let alreadyIncreasedOrQueued := Id.run do
            for i in [lo:hi] do
              let some ev := post.events[i]? | continue
              match ev.change with
              | .rules (.player (.speedSet q _)) =>
                if q == ap && ev.cause? == some (.gameRule .speedIncrease) then return true
              | .rules (.triggerQueue (.putOnStack _ _ ctrl spec)) =>
                if ctrl == ap &&
                    (spec.delayedTrigger.map Prod.fst == some (.speedIncrease ap)) then
                  return true
              | _ => pure ()
            if post.waitingTriggers.any (fun wt =>
                wt.controller == ap && wt.delayedTrigger.map Prod.fst == some (.speedIncrease ap)) then
              return true
            return waiting.any (fun wt =>
              wt.controller == ap && wt.delayedTrigger.map Prod.fst == some (.speedIncrease ap))
          if oppLostLife && !alreadyIncreasedOrQueued then
            let src : GameObject :=
              { printed := { name := "Start your engines!", types := #[] }
                id := noSourceSentinelId, owner := ap,
                controller := some ap, zone := .command }
            let pat : TriggerPattern := .loseLife .opponent
            let ab : TriggeredAbility := TriggeredAbility.mkTrigger pat { body := .noop }
            waiting := waiting.push
              { controller := ap, source := src, ability := ab,
                pattern := pat,
                eventCause := some (.gameRule .speedIncrease),
                delayedTrigger := some (.speedIncrease ap, .gameRule .speedIncrease),
                checked := true }
  for e in batch do
    match e.change with
    | .rules (.permanent (.counters (.object eo) .time (.removed n) _)) =>
      if n > 0 then
        match eo.id.bind post.findObject? with
        | some o =>
          let hadTime :=
            (eo.id.bind pre.findObject?).any (·.status.time > 0) || eo.counters.count .time > 0
          if o.zone == .exile && !o.status.faceDown && o.status.time == 0 && hadTime &&
              (post.evalLayer6Fast o).kw.any (fun | .suspend _ _ => true | _ => false) &&
              post.stillInGame o.owner then
            let suspendPat : TriggerPattern :=
              .whenCond (.stepBegins .upkeep (.player .you))
                (.cmp .eq (.counterCount (some .time) .this) (.const 0))
            let ab : TriggeredAbility := TriggeredAbility.mkTrigger suspendPat { body := .noop }
            waiting := waiting.push
              { controller := o.owner, source := o, ability := ab,
                pattern := suspendPat,
                eventCause := e.cause?,
                delayedTrigger := some (.suspendCast o.id, e.cause?.getD (.gameRule .spellCast)),
                checked := true }
        | none => pure ()
    | .rules (.permanent (.counters (.object eo) .defense (.removed n) _)) =>
      if n > 0 then
        match eo.id.bind post.findObject? with
        | some o =>
          let hadDefense :=
            (eo.id.bind pre.findObject?).any (·.status.defenseCounters > 0) || eo.counters.count .defense > 0
          let ctrl := (post.controllerOf o).getD o.owner
          if o.isOnBattlefield && !o.status.faceDown && post.isBattle o && post.hasSubtype o .siege &&
              o.status.defenseCounters == 0 && hadDefense && post.stillInGame ctrl then
            let siegePat : TriggerPattern := .lastCounterRemoved .defense (.sameAs .this)
            let ab : TriggeredAbility := TriggeredAbility.mkTrigger siegePat { body := .noop }
            waiting := waiting.push
              { controller := ctrl, source := o, ability := ab,
                pattern := siegePat,
                eventCause := e.cause?,
                delayedTrigger := some (.siegeDefeated o.id, e.cause?.getD (.gameRule .spellCast)),
                checked := true }
        | none => pure ()
    | .rules (.turn (.stepBegan step _)) =>
      match step with
      | .upkeep =>
        if post.isSharedTurnFirstSeat then
          for dt in post.delayedTriggers do
            if post.stillInGame dt.controller then
              match dt.kind with
              | .atNextStep .upkeep eff =>
                let src := dt.source.getD
                  { printed := { name := "Delayed Trigger", types := #[] }
                    id := noSourceSentinelId, owner := dt.controller,
                    controller := some dt.controller, zone := .command }
                let ab : TriggeredAbility := TriggeredAbility.mkTrigger .stepEachUpkeep eff
                waiting := waiting.push
                  { controller := dt.controller, source := src, ability := ab,
                    pattern := .stepEachUpkeep, eventCause := some dt.cause,
                    delayedTrigger := some (dt.kind, dt.cause),
                    delayedStepEnv := dt.stepEnv, checked := true,
                    sourceTransformCount? := dt.source.map (·.transformCount) }
              | .reboundCast oid =>
                if post.isOnActiveTeam dt.controller then
                  let src := (post.findObject? oid).orElse (fun _ => dt.source) |>.getD
                    { printed := { name := "Rebound", types := #[.sorcery] }
                      id := noSourceSentinelId, owner := dt.controller,
                      controller := some dt.controller, zone := .exile }
                  let pat : TriggerPattern := .stepBegins .upkeep (.player .you)
                  let ab : TriggeredAbility := TriggeredAbility.mkTrigger pat { body := .noop }
                  waiting := waiting.push
                    { controller := dt.controller, source := src, ability := ab,
                      pattern := pat, eventCause := some dt.cause,
                      delayedTrigger := some (dt.kind, dt.cause), checked := true,
                      sourceTransformCount? := dt.source.map (·.transformCount) }
              | .devourerFirstUpkeep owner _ _ =>
                if post.isOnActiveTeam owner then
                  let src := dt.source.getD
                    { printed := { name := "Devourer of Destiny", types := #[.creature] }
                      id := noSourceSentinelId, owner := owner,
                      controller := some owner, zone := .hand owner }
                  let pat : TriggerPattern := .stepBegins .upkeep (.player .you)
                  let ab : TriggeredAbility := TriggeredAbility.mkTrigger pat { body := .noop }
                  waiting := waiting.push
                    { controller := owner, source := src, ability := ab,
                      pattern := pat, eventCause := some dt.cause,
                      delayedTrigger := some (dt.kind, dt.cause), checked := true,
                      sourceTransformCount? := dt.source.map (·.transformCount) }
              | _ => pure ()
      | .end =>
        if post.isSharedTurnFinalSeat then
          -- Inherent monarch end-step draw trigger (CR 726.2 / 113.8 / 805.4).
          if let some monarchPl := post.players.find? (fun pl => pl.isMonarch && post.stillInGame pl.id) then
            if post.isOnActiveTeam monarchPl.id then
              let src : GameObject :=
                { printed := { name := "The monarch", types := #[] }
                  id := noSourceSentinelId, owner := monarchPl.id,
                  controller := some monarchPl.id, zone := .command }
              let ab : TriggeredAbility :=
                TriggeredAbility.ofPattern .stepYourEndStep
                  (Instruction.drawFixed 1 .you)
              waiting := waiting.push
                { controller := monarchPl.id, source := src, ability := ab,
                  pattern := .stepYourEndStep, checked := true }
          for dt in post.delayedTriggers do
            if post.stillInGame dt.controller then
              match dt.kind with
              | .endStepReturn .. | .endStepReturnUnlessPays ..
              | .endStepExile _ | .warpExile _ | .dashReturnToHand _ | .endStepDestroy _ | .endStepSacrifice _
              | .endStepSacrificeUnless _ _ | .endStepExileUnless _ _ _
              | .endStepGraveReturn _ _ | .atNextStep .end _ =>
                let obj? : Option GameObject :=
                  match dt.kind with
                  | .endStepReturn oid _ _ _ _ _ _ _ | .endStepReturnUnlessPays oid _ _ _
                  | .endStepExile oid | .warpExile oid | .dashReturnToHand oid | .endStepDestroy oid | .endStepSacrifice oid
                  | .endStepSacrificeUnless oid _ | .endStepExileUnless oid _ _
                  | .endStepGraveReturn oid _ => post.findObject? oid
                  | _ => none
                let src := (dt.source.orElse (fun _ => obj?)).getD
                  { printed := { name := "Delayed Trigger", types := #[] }
                    id := noSourceSentinelId, owner := dt.controller,
                    controller := some dt.controller, zone := .exile }
                let eff : Effect :=
                  match dt.kind with
                  | .atNextStep .end e => e
                  | _ => { body := .noop }
                let ab : TriggeredAbility :=
                  TriggeredAbility.mkTrigger .stepEachEndStep eff
                waiting := waiting.push
                  { controller := dt.controller, source := src, ability := ab,
                    pattern := .stepEachEndStep, eventCause := some dt.cause,
                    delayedTrigger := some (dt.kind, dt.cause),
                    delayedStepEnv := dt.stepEnv, checked := true,
                    sourceTransformCount? := dt.source.map (·.transformCount) }
              | _ => pure ()
      | .endOfCombat =>
        for dt in post.delayedTriggers do
          if post.stillInGame dt.controller then
            match dt.kind with
            | .endOfCombatExile oid | .endOfCombatSacrifice oid =>
              let obj? := post.findObject? oid
              let src := (dt.source.orElse (fun _ => obj?)).getD
                { printed := { name := "Delayed Trigger", types := #[] }
                  id := noSourceSentinelId, owner := dt.controller,
                  controller := some dt.controller, zone := .exile }
              let pat : TriggerPattern := .stepBegins .endOfCombat (.player .any)
              let ab : TriggeredAbility := TriggeredAbility.mkTrigger pat { body := .noop }
              waiting := waiting.push
                { controller := dt.controller, source := src, ability := ab,
                  pattern := pat, eventCause := some dt.cause,
                  delayedTrigger := some (dt.kind, dt.cause), checked := true,
                  sourceTransformCount? := dt.source.map (·.transformCount) }
            | .atNextStep .endOfCombat eff =>
              let src := dt.source.getD
                { printed := { name := "Delayed Trigger", types := #[] }
                  id := noSourceSentinelId, owner := dt.controller,
                  controller := some dt.controller, zone := .command }
              let pat : TriggerPattern := .stepBegins .endOfCombat (.player .any)
              let ab : TriggeredAbility := TriggeredAbility.mkTrigger pat eff
              waiting := waiting.push
                { controller := dt.controller, source := src, ability := ab,
                  pattern := pat, eventCause := some dt.cause,
                  delayedTrigger := some (dt.kind, dt.cause),
                  delayedStepEnv := dt.stepEnv, checked := true,
                  sourceTransformCount? := dt.source.map (·.transformCount) }
            | _ => pure ()
      | .cleanup =>
        for dt in post.delayedTriggers do
          if post.stillInGame dt.controller then
            match dt.kind with
            | .cleanupSacrifice oid =>
              let obj? := post.findObject? oid
              let src := (dt.source.orElse (fun _ => obj?)).getD
                { printed := { name := "Delayed Trigger", types := #[] }
                  id := noSourceSentinelId, owner := dt.controller,
                  controller := some dt.controller, zone := .exile }
              let pat : TriggerPattern := .stepBegins .cleanup (.player .any)
              let ab : TriggeredAbility := TriggeredAbility.mkTrigger pat { body := .noop }
              let trigCtrl := (obj?.bind post.controllerOf).getD dt.controller
              waiting := waiting.push
                { controller := trigCtrl, source := src, ability := ab,
                  pattern := pat, eventCause := some dt.cause,
                  delayedTrigger := some (dt.kind, dt.cause), checked := true,
                  sourceTransformCount? := dt.source.map (·.transformCount) }
            | .atNextStep .cleanup eff =>
              let src := dt.source.getD
                { printed := { name := "Delayed Trigger", types := #[] }
                  id := noSourceSentinelId, owner := dt.controller,
                  controller := some dt.controller, zone := .command }
              let pat : TriggerPattern := .stepBegins .cleanup (.player .any)
              let ab : TriggeredAbility := TriggeredAbility.mkTrigger pat eff
              waiting := waiting.push
                { controller := dt.controller, source := src, ability := ab,
                  pattern := pat, eventCause := some dt.cause,
                  delayedTrigger := some (dt.kind, dt.cause),
                  delayedStepEnv := dt.stepEnv, checked := true,
                  sourceTransformCount? := dt.source.map (·.transformCount) }
            | _ => pure ()
      | .precombatMain =>
        -- Inherent Radiation triggered ability (CR 729.1 / 805.4):
        -- "At the beginning of your precombat main phase, if you have any rad counters,
        -- mill that many cards. For each nonland card milled this way, you lose 1 life
        -- and a rad counter."
        if post.isSharedTurnFirstSeat then
          for pl in post.players do
            if post.stillInGame pl.id && post.isOnActiveTeam pl.id && pl.counterCount .rad > 0 then
              let src : GameObject :=
                { printed := { name := "Radiation", types := #[] }
                  id := noSourceSentinelId, owner := pl.id,
                  controller := some pl.id, zone := .command }
              let pat : TriggerPattern := .stepBegins .precombatMain (.player .you)
              let intIf : Condition := .cmp .ge (.playerMetric (.counterCount .rad) .you) (.const 1)
              let ab : TriggeredAbility :=
                TriggeredAbility.mkTrigger pat { body := .player .resolveRadiation } (interveningIf? := some intIf)
              waiting := waiting.push
                { controller := pl.id, source := src, ability := ab,
                  pattern := pat,
                  eventCause := some (.gameRule .radiation),
                  checked := true }
        for dt in post.delayedTriggers do
          if post.stillInGame dt.controller then
            match dt.kind with
            | .paradigmCast _ snapshot =>
              if post.isSharedTurnFirstSeat && post.isOnActiveTeam dt.controller then
                let src := dt.source.getD
                  { printed := snapshot
                    id := noSourceSentinelId, owner := dt.controller,
                    controller := some dt.controller, zone := .exile }
                let pat : TriggerPattern := .stepBegins .precombatMain (.player .you)
                let ab : TriggeredAbility := TriggeredAbility.mkTrigger pat { body := .noop }
                waiting := waiting.push
                  { controller := dt.controller, source := src, ability := ab,
                    pattern := pat, eventCause := some dt.cause,
                    delayedTrigger := some (dt.kind, dt.cause), checked := true,
                    sourceTransformCount? := dt.source.map (·.transformCount) }
            | .atNextStep .precombatMain eff =>
              let src := dt.source.getD
                { printed := { name := "Delayed Trigger", types := #[] }
                  id := noSourceSentinelId, owner := dt.controller,
                  controller := some dt.controller, zone := .command }
              let pat : TriggerPattern := .stepBegins .precombatMain (.player .any)
              let ab : TriggeredAbility := TriggeredAbility.mkTrigger pat eff
              waiting := waiting.push
                { controller := dt.controller, source := src, ability := ab,
                  pattern := pat, eventCause := some dt.cause,
                  delayedTrigger := some (dt.kind, dt.cause),
                  delayedStepEnv := dt.stepEnv, checked := true,
                  sourceTransformCount? := dt.source.map (·.transformCount) }
            | _ => pure ()
      | otherStep =>
        for dt in post.delayedTriggers do
          if post.stillInGame dt.controller then
            if let .atNextStep targetStep eff := dt.kind then
              if targetStep == otherStep then
                let src := dt.source.getD
                  { printed := { name := "Delayed Trigger", types := #[] }
                    id := noSourceSentinelId, owner := dt.controller,
                    controller := some dt.controller, zone := .command }
                let pat : TriggerPattern := .stepBegins otherStep (.player .any)
                let ab : TriggeredAbility := TriggeredAbility.mkTrigger pat eff
                waiting := waiting.push
                  { controller := dt.controller, source := src, ability := ab,
                    pattern := pat, eventCause := some dt.cause,
                    delayedTrigger := some (dt.kind, dt.cause),
                    delayedStepEnv := dt.stepEnv, checked := true,
                    sourceTransformCount? := dt.source.map (·.transformCount) }
    | .rules (.combat (.attackersDeclared activePlayer decls)) =>
      let attackers := (decls.filterMap (·.1.id)).filterMap post.findObject?
      if !attackers.isEmpty then
        for m in post.teamMembers activePlayer do
          if post.stillInGame m && attackers.any (post.controlledBy · m) then
            for dt in post.delayedTriggers do
              if let .onAttackThisTurn eff := dt.kind then
                if dt.controller == m && post.stillInGame dt.controller then
                  let src := dt.source.getD
                    { printed := { name := "Delayed Trigger", types := #[] }
                      id := noSourceSentinelId, owner := m, controller := some m, zone := .command }
                  let ab : TriggeredAbility :=
                    TriggeredAbility.mkTrigger .youAttack eff (grouping := .oncePerBatch)
                  waiting := waiting.push
                    { controller := m, source := src,
                      ability := ab, pattern := .youAttack,
                      eventCause := some dt.cause,
                      delayedTrigger := some (dt.kind, dt.cause),
                      delayedStepEnv := dt.stepEnv, checked := true,
                      sourceTransformCount? := dt.source.map (·.transformCount) }
    | .rules (.cast (.spellCast spellSnap caster _)) =>
      if !(spellSnap.name.isEmpty && !spellSnap.faceDown) then
        let castObj := findTriggerEventObj post spellSnap
        let targets := ((post.stackEntry? castObj.id).map (·.targets)).getD #[]
        let uniquePerm := uniquePermTargetsOn post targets
        let grantedKws := post.staticSpellKeywordGrants caster castObj ++ post.matchingNextSpellKeywords caster castObj
        -- Cascade (CR 702.85a–b, including statically granted cascade such as Quandrix, the Proof)
        for _ in [0:KeywordAbility.cascadeCount (post.currentKeywords castObj ++ grantedKws)] do
          let (w, fs) :=
            queueTriggerAb post post caster castObj .onCastCascade .thisCast
              (w := waiting) (fs := firedSources)
          waiting := w; firedSources := fs
        -- Casualty N (CR 702.153a–b): each paid casualty instance triggers separately.
        let casCount := GameEvent.timesCasualty post.events castObj.id
        if casCount > 0 && !GameEvent.isUncastStackCopy post.events castObj.id then
          let casAb : TriggeredAbility := {
            word := .when
            pattern := .castSpell .you (.sameAs .this)
            activeZones := #[.stack]
            effect := { body := .stack (.copyStackObject .this (.const 1) true) }
          }
          for _ in [0:casCount] do
            let (w, fs) :=
              queueTriggerAb post post caster castObj casAb casAb.pattern
                (w := waiting) (fs := firedSources)
            waiting := w; firedSources := fs
        -- Conspire (CR 702.78a–b): each paid conspire instance triggers separately.
        let conspCount := GameEvent.timesConspire post.events castObj.id
        if conspCount > 0 && !GameEvent.isUncastStackCopy post.events castObj.id then
          let conspAb : TriggeredAbility := {
            word := .when
            pattern := .castSpell .you (.sameAs .this)
            activeZones := #[.stack]
            effect := { body := .stack (.copyStackObject .this (.const 1) true) }
          }
          for _ in [0:conspCount] do
            let (w, fs) :=
              queueTriggerAb post post caster castObj conspAb conspAb.pattern
                (w := waiting) (fs := firedSources)
            waiting := w; firedSources := fs
        -- Granted spell-keyword cast triggers (e.g. Hugh granting replicate {2}{U}, Prismari granting storm).
        -- Skip `.simple .cascade` because every granted cascade instance was already queued above via `KeywordAbility.cascadeCount`.
        for kw in grantedKws do
          if kw != .simple .cascade then
            for ab in (KeywordAbility.expand kw).triggeredAbilities do
              if ab.activeZones.contains .stack &&
                  ab.interveningIf?.all (fun c => post.evalStaticCondFull castObj caster c) then
                let (w, fs) :=
                  queueTriggerAb post post caster castObj ab ab.pattern
                    (w := waiting) (fs := firedSources)
                waiting := w; firedSources := fs
        -- Ward (CR 702.21a)
        let (w, fs) := queueWardsFor caster castObj uniquePerm waiting firedSources
        waiting := w; firedSources := fs
        -- Delayed spell-copy triggers (CR 603.7)
        let isUncastCopy := GameEvent.isUncastStackCopy post.events castObj.id
        let mvCast := spellSnap.manaValue
        if !isUncastCopy && post.isInstantOrSorcery castObj then
          for dt in post.delayedTriggers do
            if dt.controller == caster && post.stillInGame dt.controller then
              match dt.kind with
              | .copyNextInstantSorceryThisTurn maxMvSource? =>
                let mvOk : Bool :=
                  match maxMvSource? with
                  | none => true
                  | some (srcId?, fallbackPw) =>
                    let maxPw : Int :=
                      match srcId? with
                      | some lid =>
                        match post.findObject? lid with
                        | some o =>
                          if o.isOnBattlefield then post.power o
                          else ((post.lastKnownBefore? lid).bind (·.power)).getD fallbackPw
                        | none => ((post.lastKnownBefore? lid).bind (·.power)).getD fallbackPw
                      | none => fallbackPw
                    (mvCast : Int) ≤ maxPw
                if mvOk then
                  let srcId? := maxMvSource?.bind Prod.fst
                  let src := (srcId?.bind post.findObject?).orElse (fun _ => dt.source) |>.getD
                    { printed := { name := "Delayed Trigger", types := #[] }
                      id := srcId?.getD noSourceSentinelId, owner := dt.controller,
                      controller := some dt.controller, zone := .exile }
                  let ab : TriggeredAbility :=
                    TriggeredAbility.mkTrigger .youCastInstantOrSorcery
                      { body := .stack (.copyStackObject .triggerSubject (.const 1) true) }
                  waiting := waiting.push
                    { controller := dt.controller, source := src, ability := ab,
                      pattern := .youCastInstantOrSorcery,
                      cause := some castObj, causeId := some castObj.id,
                      eventCause := some dt.cause,
                      delayedTrigger := some (dt.kind, dt.cause),
                      delayedStepEnv := dt.stepEnv, checked := true,
                      sourceTransformCount? := dt.source.map (·.transformCount) }
              | _ => pure ()
        -- Extort (CR 702.101a–b)
        for o in post.permanentsOf caster do
          let extortCnt := KeywordAbility.countSimple (post.currentKeywords o) .extort
          if extortCnt > 0 then
            let extortAbs := (KeywordAbility.expand (.simple .extort)).triggeredAbilities
            for _ in [0:extortCnt] do
              for extortAb in extortAbs do
                let (w, fs) :=
                  queueTriggerAb post post caster o extortAb .youCastSpell
                    (w := waiting) (fs := firedSources)
                waiting := w; firedSources := fs
    | .rules (.cast (.abilityActivated abilityId _ ctrl (.nonMana ..))) =>
      let targets := ((post.stackEntry? abilityId).map (·.targets)).getD #[]
      if let some abObj := post.findObject? abilityId then
        let (w, fs) := queueWardsFor ctrl abObj (uniquePermTargetsOn post targets) waiting firedSources
        waiting := w; firedSources := fs
    | .rules (.cast (.targeted ..)) =>
      if let some (actor, some obj, _, _, permTgts) := extractTargetingInfo pre post e then
        let (w, fs) := queueWardsFor actor obj permTgts waiting firedSources
        waiting := w; firedSources := fs
    | _ => pure ()
  -- General pattern-driven CR 603.7 delayed triggered abilities (`.generic`),
  -- including look-back triggers (such as `.controlLost` on Stolen Uniform) whose
  -- duration expired in the same simultaneous batch (CR 514.2 / 603.10d).
  let expiredLookBack : Array DelayedTrigger :=
    batch.filterMap fun ev =>
      match ev.change with
      | .rules (.delayedTrigger (.expired dt)) =>
        if !post.delayedTriggers.contains dt &&
            (match dt.kind with
             | .generic pat .. => pat.flattenDisjuncts.any (fun (ap, _) => ap.usesLookBack)
             | _ => false) then
          some dt
        else none
      | _ => none
  let candidateDts : Array DelayedTrigger :=
    if expiredLookBack.isEmpty then post.delayedTriggers
    else post.delayedTriggers ++ expiredLookBack
  for dt in candidateDts do
    if post.stillInGame dt.controller && dt.minTriggerTurn.all (· <= post.turnNumber) &&
        dt.maxTriggerTurn.all (post.turnNumber <= ·) then
      if let .generic pat grp intIf? eff oneShot expiry capTgts capSlots := dt.kind then
        let expiryOk : Bool :=
          match expiry with
          | .whilePlayerHasCounter q k =>
            pre.stillInGame q && (pre.findPlayer? q).any (fun pl => decide (pl.counterCount k > 0))
          | .whilePlayerIsMonarch q =>
            pre.stillInGame q && (pre.findPlayer? q).any (·.isMonarch)
          | _ => true
        if expiryOk then
        let mc : TriggerMatchCtx :=
          { targets := capTgts, targetSlots := capSlots, stepEnv := dt.stepEnv }
        let defaultSrc : GameObject :=
          { printed := { name := "Delayed Trigger", types := #[] }
            id := noSourceSentinelId, owner := dt.controller,
            controller := some dt.controller, zone := .command }
        let ab : TriggeredAbility :=
          TriggeredAbility.mkTrigger pat eff (grouping := grp) (interveningIf? := intIf?)
        let disjuncts := pat.flattenDisjuncts
        let isMultiDisj := disjuncts.size > 1
        let mut st : TriggerDedupState := {}
        for (atomicPat, whenConds) in disjuncts do
          let isTapForManaAtomic : Bool :=
            ab.isManaAbility &&
              (match atomicPat with
               | .activateAbility _ _ (.tappedForMana _ _ requireTap) _ _ _ _ _ _ => requireTap
               | .activateAbility _ _ .manaAbility _ _ _ _ _ _ => true
               | _ => false)
          if !isTapForManaAtomic && (!oneShot || !st.firedOnce) && patternCouldMatchMask mask atomicPat then
            let board : Game := if atomicPat.usesLookBack then pre else post
            let src : GameObject :=
              (dt.source.bind fun o =>
                (board.findLiveSourceObject? o.id).orElse (fun _ => some o)).getD defaultSrc
            let hits :=
              matchAtomicPattern pre post batch board src dt.controller ab atomicPat
                controlLostList (matchCtx? := some mc)
            let mut disjSt : TriggerDedupState := {}
            for h in hits do
              if !oneShot || !(st.firedOnce || disjSt.firedOnce) then
                let dupForOr := isMultiDisj && st.isDup grp h
                if !dupForOr then
                  let whenOk := whenConds.all (board.evalTriggerCond dt.controller (some src) h.cause ·
                    (matchCtx? := some mc) (causeController := h.causeController))
                  let intIfOk := intIf?.all (board.evalTriggerCond dt.controller (some src) h.cause ·
                    (matchCtx? := some mc) (causeController := h.causeController))
                  if whenOk && intIfOk then
                    let lkiSnaps : Array (ObjectId × EventObject) :=
                      match atomicPat, h.causeController with
                      | .playerAction _ .losesGame _ _, some lostP =>
                        (pre.permanentsOf lostP).map fun o => (o.id, pre.snapshot o)
                      | _, _ => #[]
                    waiting := waiting.push
                      { controller := dt.controller
                        source := src
                        ability := h.overrideAbility.getD ab
                        pattern := atomicPat
                        lastKnownPower := h.lastKnownPower
                        lastKnownToughness := h.lastKnownToughness
                        causeId := h.cause.map (·.id)
                        causeIds := h.causeIds
                        causeAttachmentId? := h.causeAttachmentId?
                        cause := h.cause
                        causeController := h.causeController
                        causePlayers := h.causePlayers
                        causeVotes := h.causeVotes
                        causeCounters := h.eventCounters
                        eventCause := some dt.cause
                        delayedTrigger := some (dt.kind, dt.cause)
                        delayedStepEnv := dt.stepEnv
                        triggerLkiObjects := lkiSnaps
                        checked := true
                        sourceTransformCount? := dt.source.map (·.transformCount) }
                    disjSt := disjSt.record h
            if disjSt.firedOnce then
              st := st.merge disjSt
  return (waiting, firedSources)

/-- True when static ability `ab` can grant triggered abilities, trigger-expanding keywords,
or nested static abilities (used as a sound over-approximation to avoid calling `evalLayer6`
on objects that cannot have matching triggers). -/
private def staticMayGrantTrigOrKw : StaticAbility → Bool
  | .continuous _ _ mod =>
    modAnyLeaf (fun
      | .grantTriggered trs => !trs.isEmpty
      | .grantKeywords ks _ => !ks.isEmpty
      | .grantStatic sas => !sas.isEmpty
      | .shareKeywordsFrom _ tags => !tags.isEmpty
      | _ => false) mod
  | _ => false

/-- Summary of active Layer 1/6 trigger/keyword/static grants on a board, separating
object-scoped grants (`grantedObjIds`, e.g. an animated Great Hall of the Biblioplex)
from board-wide battlefield or non-battlefield grants so one object-scoped effect does
not force `evalLayer6Fast` across every card in graveyards, exile, hands, and battlefield. -/
private structure TriggerGrantSummary where
  broadBf : Bool := false
  broadNonBf : Bool := false
  grantedObjIds : Array ObjectId := #[]

private def TriggerGrantSummary.merge (a b : TriggerGrantSummary) : TriggerGrantSummary :=
  { broadBf := a.broadBf || b.broadBf
    broadNonBf := a.broadNonBf || b.broadNonBf
    grantedObjIds :=
      if a.grantedObjIds.isEmpty then b.grantedObjIds
      else if b.grantedObjIds.isEmpty then a.grantedObjIds
      else b.grantedObjIds.foldl (fun acc id => if acc.contains id then acc else acc.push id) a.grantedObjIds }

private def TriggerGrantSummary.affectsNonBf (s : TriggerGrantSummary) (oid : ObjectId) : Bool :=
  s.broadNonBf || s.grantedObjIds.contains oid

private def TriggerGrantSummary.affectsBf (s : TriggerGrantSummary) (oid : ObjectId) : Bool :=
  s.broadBf || s.grantedObjIds.contains oid

private def staticMayGrantTrigOrKwNonBf : StaticAbility → Bool
  | .continuous _ sc mod =>
    (sc.zones.zones.any (· != .battlefield)) &&
      modAnyLeaf (fun
        | .grantTriggered trs => !trs.isEmpty
        | .grantKeywords ks _ => !ks.isEmpty
        | .grantStatic sas => !sas.isEmpty
        | .shareKeywordsFrom _ tags => !tags.isEmpty
        | _ => false) mod
  | _ => false

/-- Summarize active Layer 1 copy effects, Layer 6 trigger/keyword/static grants, and blitz casts
on `board`, distinguishing object-scoped `.objects ids` effects from broad grants. -/
private def summarizeTriggerGrants (board : Game) (ls : LayerSummary) : TriggerGrantSummary := Id.run do
  if ls.hasCopy then
    return { broadBf := true, broadNonBf := true }
  let mut broadBf :=
    board.stateIndex.indexedEventsSize != board.events.size || board.stateIndex.hasBlitzCast
  let mut broadNonBf := false
  let mut objIds : Array ObjectId := #[]
  if ls.hasAbilities then
    for (_, s) in board.activeEffects do
      match s with
      | .layered sc (.abilities add _) d =>
        if (!add.triggeredAbilities.isEmpty || !add.keywords.isEmpty || !add.staticAbilities.isEmpty) &&
            board.durationActive d then
          match sc with
          | .objects ids =>
            for id in ids do
              if !objIds.contains id then objIds := objIds.push id
          | .creaturesControlledBy _ | .creaturesWithout _ | .permanentsOfSubtype _ _ =>
            broadBf := true
          | .chooseColorCommander _ =>
            broadBf := true; broadNonBf := true
      | _ => pure ()
  if !broadBf || !broadNonBf then
    let ix := board.stateIndex
    let checkBfSrc (src : GameObject) (bBf bNonBf : Bool) : Bool × Bool :=
      if src.status.faceDown || src.printed.staticAbilities.isEmpty then (bBf, bNonBf)
      else
        let bBf' := bBf || src.printed.staticAbilities.any staticMayGrantTrigOrKw
        let bNonBf' := bNonBf || src.printed.staticAbilities.any staticMayGrantTrigOrKwNonBf
        (bBf', bNonBf')
    if ix.objCount == board.objects.size then
      for id in ix.battlefieldIds do
        if let some src := board.findObject? id then
          if src.isOnBattlefield then
            let (b1, b2) := checkBfSrc src broadBf broadNonBf
            broadBf := b1; broadNonBf := b2
            if broadBf && broadNonBf then break
    else
      for src in board.objects do
        if src.isOnBattlefield then
          let (b1, b2) := checkBfSrc src broadBf broadNonBf
          broadBf := b1; broadNonBf := b2
          if broadBf && broadNonBf then break
  if !broadBf || !broadNonBf then
    for emb in board.zoneObjects .command do
      if !emb.printed.staticAbilities.isEmpty then
        if !broadBf && emb.printed.staticAbilities.any staticMayGrantTrigOrKw then
          broadBf := true
        if !broadNonBf && emb.printed.staticAbilities.any staticMayGrantTrigOrKwNonBf then
          broadNonBf := true
  if !broadBf then
    for pl in board.players do
      if broadBf then break
      for oid in pl.graveyard do
        if let some gy := board.findObject? oid then
          if !gy.printed.staticAbilities.isEmpty &&
              gy.printed.staticAbilities.any (fun ab =>
                isGraveyardActiveL6Static ab && staticMayGrantTrigOrKw ab) then
            broadBf := true
            break
  return { broadBf := broadBf, broadNonBf := broadNonBf, grantedObjIds := objIds }

/-- Sound O(1) pre-filter for non-battlefield objects when `!boardMayGrantTriggers board ls`:
returns `false` only when `o` is guaranteed to have no triggered ability active in `zk`. -/
private def nonBfMayHaveTriggerInZone (board : Game) (o : GameObject) (zk : ZoneKind) : Bool :=
  if isFaceDownMasked o then false
  else
    let bc := board.fastBaseCard false o
    bc.triggeredAbilities.any (·.activeZones.contains zk) ||
      (!bc.keywords.isEmpty && (expandedKeywordTriggers bc.keywords).any (·.activeZones.contains zk)) ||
      (!bc.staticAbilities.isEmpty && bc.staticAbilities.any staticMayGrantTrigOrKw) ||
      o.status.counterCount .decayed > 0

/-- Sound O(1) pre-filter for battlefield permanents when `!boardMayGrantTriggers board ls && !ls.hasText`:
returns `false` only when no triggered ability on `src` could possibly match `(mask, lookBackPass)`. -/
private def bfPermMayMatchTriggerMask (board : Game) (src : GameObject)
    (mask : BatchEventMask) (lookBackPass : Bool) : Bool :=
  if src.status.faceDown || !src.mergedUnder.isEmpty || src.status.counterCount .decayed > 0 then true
  else if !lookBackPass && mask.hasZoneEnter &&
      (board.stateIndex.indexedEventsSize != board.events.size || board.stateIndex.hasEvokeCast) then
    true
  else
    let bc := board.fastBaseCard false src
    if !bc.staticAbilities.isEmpty && bc.staticAbilities.any staticMayGrantTrigOrKw then true
    else
      let trigMatches (ab : TriggeredAbility) : Bool :=
        !ab.isManaSpentCastScry &&
          ab.pattern.flattenDisjuncts.any fun (atomicPat, _) =>
            atomicPat.usesLookBack == lookBackPass && patternCouldMatchMask mask atomicPat
      bc.triggeredAbilities.any trigMatches ||
        (!bc.keywords.isEmpty && (
          (!lookBackPass && mask.hasCast && bc.keywords.any (· == Keyword.prowess)) ||
          (!lookBackPass && mask.hasZoneEnter && bc.keywords.any (fun
            | .counted .backup _ | .offspring _ => true | _ => false)) ||
          (!lookBackPass && mask.hasStep && bc.keywords.any (fun
            | .impending .. => true | _ => false)) ||
          (expandedKeywordTriggers bc.keywords).any trigMatches))

/-- Collect candidate `(source, controller, boardForSrc, wasDiscardedFromHand)` tuples
for one pass (`lookBackPass = true` on `pre`, `false` on `post`). -/
@[noinline] private def collectTriggerCandidates (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (lookBackPass : Bool)
    (grants : TriggerGrantSummary) :
    Array (GameObject × PlayerId × Game × Bool) := Id.run do
  let board : Game := if lookBackPass then pre else post
  let mut out : Array (GameObject × PlayerId × Game × Bool) := #[]
  let mut seen : Array ObjectId := #[]
  let addCand (o : GameObject) (ctrl : PlayerId) (b : Game) (fromDisc : Bool := false)
      (acc : Array (GameObject × PlayerId × Game × Bool)) (s : Array ObjectId) :=
    if !post.stillInGame ctrl || s.contains o.id then (acc, s)
    else (acc.push (o, ctrl, b, fromDisc), s.push o.id)
  -- 1. Live battlefield permanents + emblems/commanders + active non-battlefield zones
  for o in board.objects do
    match o.zone with
    | .battlefield =>
      if !o.status.phasedOut then
        if let some ctrl := board.controllerOf o then
          let (o', s') := addCand o ctrl board false out seen
          out := o'; seen := s'
    | .command =>
      if isCommandActiveCard o (board.baseCard o) then
        let ctrl := (board.controllerOf o).getD o.owner
        let (o', s') := addCand o ctrl board false out seen
        out := o'; seen := s'
      else if !o.status.faceDown &&
          (grants.affectsNonBf o.id || nonBfMayHaveTriggerInZone board o .command) &&
          (board.triggeredAbilities o).any (·.activeZones.contains .command) then
        let (o', s') := addCand o o.owner board false out seen
        out := o'; seen := s'
    | .stack =>
      if (grants.affectsNonBf o.id || nonBfMayHaveTriggerInZone board o .stack) &&
          (board.triggeredAbilities o).any (·.activeZones.contains .stack) then
        let ctrl :=
          (board.controllerOf o).orElse (fun _ =>
            (board.stackEntry? o.id).map (·.controller)) |>.orElse
              (fun _ => o.controller) |>.getD o.owner
        let (o', s') := addCand o ctrl board false out seen
        out := o'; seen := s'
    | .graveyard p =>
      if (grants.affectsNonBf o.id || nonBfMayHaveTriggerInZone board o .graveyard) &&
          (board.triggeredAbilities o).any (·.activeZones.contains .graveyard) then
        let (o', s') := addCand o p board false out seen
        out := o'; seen := s'
    | .exile =>
      if (grants.affectsNonBf o.id || nonBfMayHaveTriggerInZone board o .exile) &&
          (board.triggeredAbilities o).any (·.activeZones.contains .exile) then
        let ctrl := o.controller.getD o.owner
        let (o', s') := addCand o ctrl board false out seen
        out := o'; seen := s'
    | .hand p =>
      if (grants.affectsNonBf o.id || nonBfMayHaveTriggerInZone board o .hand) &&
          (board.triggeredAbilities o).any (·.activeZones.contains .hand) then
        let (o', s') := addCand o p board false out seen
        out := o'; seen := s'
    | .library _ | .ante | .outside _ => pure ()
  -- 2. Ephemeral batch snapshots for objects that changed zones during `batch`
  if lookBackPass then
    for e in batch do
      match e.change with
      | .rules (.zone (.moved before _ .battlefield toZ ..)) =>
        if toZ != .battlefield && !before.phasedOut then
          let bObj := findTriggerEventObj pre before
          let ctrl := (before.controller.orElse (fun _ => pre.controllerOf bObj)).getD before.owner
          let (o', s') := addCand bObj ctrl pre false out seen
          out := o'; seen := s'
      | .rules (.zone (.moved before _ .stack toZ verb _ _ _ _)) =>
        if toZ != .stack && (verb == .counter || verb == .resolve) then
          let bObj := findTriggerEventObj pre before
          let ctrl :=
            (before.controller.orElse (fun _ => pre.controllerOf bObj)).orElse
              (fun _ => (pre.stackEntry? bObj.id).map (·.controller)) |>.getD before.owner
          if (pre.triggeredAbilities bObj).any (·.activeZones.contains .stack) then
            let (o', s') := addCand bObj ctrl pre false out seen
            out := o'; seen := s'
      | .rules (.zone (.ceasedToExist snap)) =>
        if snap.zone == .battlefield && !snap.phasedOut then
          let bObj := findTriggerEventObj pre snap
          let ctrl := (snap.controller.orElse (fun _ => pre.controllerOf bObj)).getD snap.owner
          let (o', s') := addCand bObj ctrl pre false out seen
          out := o'; seen := s'
      | _ => pure ()
  else
    for eIdx in [0:batch.size] do
      let some e := batch[eIdx]? | continue
      for (eo, _, n, _) in e.countersPutInEvent do
        if n > 0 && eo.zone == .battlefield && !eo.phasedOut && !eo.faceDown && isFullEventSnapshot eo then
          let obj := damageSourceObjectFromLki eo
          let ctrl := eo.controller.getD eo.owner
          let (o', s') := addCand obj ctrl post false out seen
          out := o'; seen := s'
      match e.change with
      | .rules (.zone (.created obj ctrl)) =>
        if obj.zone == .battlefield && !obj.phasedOut then
          let enterCtrl := obj.controller.getD ctrl
          let entered := findTriggerEventObj post { obj with controller := some enterCtrl }
          let (o', s') := addCand entered enterCtrl post false out seen
          out := o'; seen := s'
      | .rules (.zone (.moved before after fromZ toZ verb _ _ _)) =>
        if fromZ != .battlefield && toZ == .battlefield && !after.phasedOut then
          let entered := findTriggerEventObj post after
          let p := (after.controller.orElse (fun _ => post.controllerOf entered)).getD entered.owner
          let (o', s') := addCand entered p post false out seen
          out := o'; seen := s'
        match fromZ with
        | .hand handP =>
          if toZ != .hand handP && verb == .discard then
            let beforeObj := findTriggerEventObj pre before
            let afterObj := findTriggerEventObj post after
            if (post.triggeredAbilities afterObj).any (·.activeZones.contains .hand) ||
                (pre.triggeredAbilities beforeObj).any (·.activeZones.contains .hand) then
              -- Allow discarded-from-hand card even if already seen in graveyard (with `fromDisc := true`)
              out := out.push (afterObj, handP, post, true)
        | _ => pure ()
      | .rules (.damage (.dealt pkts)) =>
        for pkt in pkts do
          if pkt.amount > 0 then
            let ds := resolveTriggerDamageSrc pre post pkt.source
            let dsCtrl := pkt.source.controller.orElse (fun _ => post.controllerOf ds) |>.getD ds.owner
            let dsBoard := if (post.findObject? ds.id).any (·.isOnBattlefield) then post else pre
            let (o', s') := addCand ds dsCtrl dsBoard false out seen
            out := o'; seen := s'
            match pkt.recipient with
            | .permanent recSnap =>
              let ro := findTriggerEventObj post recSnap
              let roCtrl := (post.controllerOf ro).orElse (fun _ => recSnap.controller) |>.getD ro.owner
              let (o', s') := addCand ro roCtrl post false out seen
              out := o'; seen := s'
            | _ => pure ()
      | .rules (.permanent (.tapped obj _ _)) =>
        if !obj.phasedOut then
          let tObj := findTriggerEventObj post obj
          -- CR 603.2e / 400.7: `becomesTapped` is NOT a look-back trigger; if the tapped permanent
          -- also left the battlefield in the same batch (taking a new ObjectId so `post.findObject?`
          -- is `none` while `pre.findObject?` was `some`), its own trigger is absent on `post`.
          let stillLiveOrSynthetic :=
            match obj.id with
            | none => true
            | some oid =>
              match post.findObject? oid with
              | some live => live.isOnBattlefield
              | none => (pre.findObject? oid).isNone
          if stillLiveOrSynthetic then
            if let some p := (post.controllerOf tObj).orElse (fun _ => obj.controller) then
              let (o', s') := addCand tObj p post false out seen
              out := o'; seen := s'
          -- Equipment attached to `tObj` on `pre` that unattached/left AFTER the tap in `batch`
          let postLiveEqs := (post.attachmentsOf tObj).filter (·.isOnBattlefield)
          let detachedBeforeTap (eqId : ObjectId) : Bool :=
            (batch.extract 0 eIdx).any fun prevEv =>
              match prevEv.change with
              | .rules (.permanent (.unattached att _)) => att.id == some eqId
              | .rules (.permanent (.attached att newHost _)) =>
                att.id == some eqId && newHost != tObj.id
              | .rules (.permanent (.phasedOut b _)) => b.id == some eqId
              | .rules (.zone (.moved b _ .battlefield toZ ..)) =>
                b.id == some eqId && toZ != .battlefield
              | .rules (.zone (.ceasedToExist b)) => b.id == some eqId
              | _ => false
          for eq in (pre.attachmentsOf tObj).filter (·.isOnBattlefield) do
            if !postLiveEqs.any (·.id == eq.id) && !detachedBeforeTap eq.id && pre.isEquipment eq then
              if let some eqCtrl := pre.controllerOf eq then
                let (o', s') := addCand eq eqCtrl pre false out seen
                out := o'; seen := s'
      | .rules (.player (.chaosEnsued _ (some onlyPid))) =>
        if let some po := post.findObject? onlyPid then
          if po.zone == .command then
            let (o', s') := addCand po post.planarController post false out seen
            out := o'; seen := s'
      | _ => pure ()
  return out

/-- Match all triggered abilities over a committed batch of simultaneous rules
events (CR 603.2 / 603.2c / 603.10 / 603.10a–f / 700.1 / 715.2b). Look-back
disjuncts (`TriggerPattern.usesLookBack`) consult `pre`; all other disjuncts
consult `post` (CR 603.10). -/
def matchTriggers (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) : Array WaitingTrigger :=
  if batch.isEmpty then #[]
  else Id.run do
    -- Detect CR 603.10d control losses once across `pre.battlefield`.
    let controlLostList : Array (GameObject × PlayerId) :=
      pre.battlefield.filterMap fun o =>
        match pre.controllerOf o with
        | some oldCtrl =>
          match post.findObject? o.id with
          | some cur =>
            if cur.isOnBattlefield && post.controllerOf cur != some oldCtrl then
              some (o, oldCtrl)
            else none
          | none => none
        | none => none
    let mask := BatchEventMask.ofBatch batch (!controlLostList.isEmpty)
    let mut waiting : Array WaitingTrigger := #[]
    let mut firedSources : Array (ObjectId × Option ObjectId × TriggeredAbility) := #[]
    let mut dedupStates : Array ((ObjectId × Nat × TriggeredAbility) × TriggerDedupState) := #[]
    let preLs := pre.layerSummary
    let postLs := post.layerSummary
    let preGrants := summarizeTriggerGrants pre preLs
    let postGrants := summarizeTriggerGrants post postLs
    let bothGrants := preGrants.merge postGrants
    let runPass (lookBackPass : Bool)
        (w0 : Array WaitingTrigger)
        (fs0 : Array (ObjectId × Option ObjectId × TriggeredAbility))
        (ds0 : Array ((ObjectId × Nat × TriggeredAbility) × TriggerDedupState)) :
        Array WaitingTrigger × Array (ObjectId × Option ObjectId × TriggeredAbility) ×
          Array ((ObjectId × Nat × TriggeredAbility) × TriggerDedupState) := Id.run do
      let mut w := w0
      let mut fs := fs0
      let mut ds := ds0
      let passGrants := if lookBackPass then preGrants else bothGrants
      let passHasText := if lookBackPass then preLs.hasText else (preLs.hasText || postLs.hasText)
      let cands := collectTriggerCandidates pre post batch lookBackPass
        (if lookBackPass then preGrants else postGrants)
      for (src, ctrl, srcBoard, fromDisc) in cands do
        let skipEval : Bool :=
          !fromDisc && src.isOnBattlefield && !passGrants.affectsBf src.id && !passHasText &&
            !bfPermMayMatchTriggerMask srcBoard src mask lookBackPass
        if skipEval then continue
        let baseAbs :=
          if fromDisc then
            srcBoard.triggeredAbilitiesWithMeta { src with zone := .hand ctrl }
          else srcBoard.triggeredAbilitiesWithMeta src
        let abs :=
          if !lookBackPass && mask.hasCast && src.isOnBattlefield then
            baseAbs ++ (srcBoard.prowessTriggers src).map (·, #[], none)
          else baseAbs
        if !abs.isEmpty then
          let srcBc := srcBoard.baseCard src
          let isEmblem := src.zone == .command && srcBc.types.isEmpty
          let isSaulviniaChaosPlane :=
            src.zone == .command && srcBc.types.contains .plane &&
              batch.any fun ev =>
                match ev.change with
                | .rules (.player (.chaosEnsued _ (some pid))) => pid == src.id
                | _ => false
          let isFaceUpCommandCard :=
            (src.zone == .command && !src.status.faceDown &&
              (srcBc.types.contains .scheme || srcBc.types.contains .plane || srcBc.types.contains .phenomenon)) ||
            isSaulviniaChaosPlane
          let srcZoneKind : ZoneKind := if isEmblem then .battlefield else src.zone.kind
          let mut seenAbCounts : Array (TriggeredAbility × Nat) := #[]
          for (ab, boundEnv, grantorId?) in abs do
            let mut occIdx : Nat := 0
            let curSeen := seenAbCounts
            match h : curSeen.findIdx? (fun (a, _) => a == ab) with
            | some idx =>
              have hi : idx < curSeen.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
              let (_, c) := curSeen[idx]'hi
              seenAbCounts := curSeen.set idx (ab, c + 1) hi
              occIdx := c
            | none =>
              seenAbCounts := curSeen.push (ab, 1)
            -- Path of Ancestry's mana-spent cast trigger is evaluated by `Casting.lean`
            -- via `ancestryManaSpentOn` (CR 106.6 / 608.2h).
            if !ab.isManaSpentCastScry then
              let zoneOk :=
                if fromDisc then ab.activeZones.contains .hand
                else if isFaceUpCommandCard then
                  ab.activeZones.contains .command || ab.activeZones.contains .battlefield
                else ab.activeZones.contains srcZoneKind
              if zoneOk then
                let disjuncts := ab.pattern.flattenDisjuncts
                let isMultiDisj := disjuncts.size > 1
                let key : ObjectId × Nat × TriggeredAbility := (src.id, occIdx, ab)
                let mut st : TriggerDedupState :=
                  if !isMultiDisj then {}
                  else
                    match ds.find? (fun (k, _) => k == key) with
                    | some (_, s) => s
                    | none => {}
                let mut stDirty := false
                for (atomicPat, whenConds) in disjuncts do
                  if atomicPat.usesLookBack == lookBackPass && patternCouldMatchMask mask atomicPat then
                    let hits :=
                      matchAtomicPattern pre post batch srcBoard src ctrl ab atomicPat controlLostList
                    let mut disjSt : TriggerDedupState := {}
                    for h in hits do
                      let dupForOr := isMultiDisj && st.isDup ab.grouping h
                      if !dupForOr then
                        let abToQueue := h.overrideAbility.getD ab
                        let prevLen := w.size
                        let lkiSnaps : Array (ObjectId × EventObject) :=
                          match atomicPat, h.causeController with
                          | .playerAction _ .losesGame _ _, some lostP =>
                            (pre.permanentsOf lostP).map fun o => (o.id, pre.snapshot o)
                          | _, _ => #[]
                        let isAttackTrigger : Bool :=
                          match atomicPat with
                          | .attacks .. | .attacksWithGreaterPower .. => true
                          | _ => false
                        let (w', fs') :=
                          queueTriggerAb post srcBoard ctrl src abToQueue atomicPat whenConds
                            (lastKnownPower := h.lastKnownPower)
                            (lastKnownToughness := h.lastKnownToughness)
                            (cause := h.cause)
                            (causeController := h.causeController)
                            (causePlayers := h.causePlayers)
                            (causeVotes := h.causeVotes)
                            (causeCounters := h.eventCounters)
                            (eventCause := h.eventCause)
                            (causeIds := h.causeIds)
                            (causeEv? := batch[h.eventIdx]?)
                            (delayedStepEnv := boundEnv)
                            (triggerLkiObjects := lkiSnaps)
                            (grantorId? := grantorId?)
                            (causedByAttack := isAttackTrigger)
                            (causeAttachmentId? := h.causeAttachmentId?)
                            (matchedDamagePackets := h.matchedDamagePackets)
                            (w := w) (fs := fs)
                        w := w'; fs := fs'
                        if w.size > prevLen && isMultiDisj then
                          disjSt := disjSt.record h
                    if disjSt.firedOnce && isMultiDisj then
                      st := st.merge disjSt
                      stDirty := true
                if stDirty && isMultiDisj then
                  let curDs := ds
                  match h : curDs.findIdx? (fun (k, _) => k == key) with
                  | some idx =>
                    have hi : idx < curDs.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
                    ds := curDs.set idx (key, st) hi
                  | none => ds := curDs.push (key, st)
      return (w, fs, ds)
    -- Pass A: CR 603.10a–f look-back disjuncts evaluated against `pre`.
    let (wA, fsA, dsA) := runPass true waiting firedSources dedupStates
    waiting := wA; firedSources := fsA; dedupStates := dsA
    -- Pass B: Non-look-back disjuncts evaluated against `post`.
    let (wB, fsB, _) := runPass false waiting firedSources dedupStates
    waiting := wB; firedSources := fsB
    -- Built-in keyword, rule, reflexive, and delayed triggers.
    let (wC, _) := matchBuiltinAndDelayedTriggers pre post batch mask controlLostList waiting firedSources
    return wC

end Game
end Mtg.Engine
