import Mtg.Engine.Game.Leaving

/-!
# State-based actions (CR 704)

APNAP order (CR 101.4), the legend rule and its choice prompt
(CR 704.5j), and the state-based-action sweep `checkSBA` (CR 704.5).
-/

namespace Mtg.Engine
namespace Game

/-- Alias of `apnapPlayers` (CR 101.4). -/
def apnapOrder (g : Game) : Array PlayerId :=
  g.apnapPlayers

/-- Legendary permanents `p` currently controls. -/
def legendaryPermanentsOf (g : Game) (p : PlayerId) : Array GameObject :=
  (g.permanentsOf p).filter (g.treatedAsLegendary)

/-- All legend-rule groups that need a choice (CR 704.5j / 201.2a): two or
more legendary permanents with the same name controlled by the same player,
taking players in APNAP order. When `onlyIds` is supplied, restricts candidate
permanents to those present at the start of the SBA pass (CR 704.3). -/
def legendRuleGroups (g : Game)
    (onlyIds : Option (Array ObjectId) := none) :
    Array (PlayerId × String × Array ObjectId) :=
  Id.run do
    let mut out : Array (PlayerId × String × Array ObjectId) := #[]
    for p in g.apnapPlayers.filter (fun p => !g.legendRuleOffThisTurn p) do
      let legs := (g.legendaryPermanentsOf p).filter (fun o =>
        match onlyIds with
        | some ids => ids.contains o.id
        | none => true)
      let mut seen : Array String := #[]
      for o in legs do
        let nm := g.name o
        if !seen.contains nm then
          seen := seen.push nm
          let group := legs.filter (fun x => g.name x == nm)
          if group.size ≥ 2 then
            out := out.push (p, nm, group.map (·.id))
    return out

/-- True while a player must choose which legendary permanent to keep. -/
def legendChoicePending? (g : Game) : Bool :=
  match g.pending with
  | .chooseLegend .. => true
  | _ => false

/-- True when `controller` controls a permanent saying planeswalkers they
control aren't put into graveyards for having 0 loyalty (Sanctum Lurker, CR 704.5i). -/
def planeswalkersSurviveZeroLoyalty (g : Game) (controller : Option PlayerId) : Bool :=
  match controller with
  | none => false
  | some p =>
    (g.permanentsOf p).any (fun o =>
      let env : EvalEnv := { controller := p, sourceId := some o.id }
      (g.staticAbilities o).any fun ab =>
        ab.anyRule fun cond? r =>
          match r with
          | .game (.planeswalkersSurviveZeroLoyalty _) =>
            cond?.all (EvalExpr.evalCondition g env)
          | _ => false)

/-- Default legend-rule choice: the copy that entered most recently. -/
def defaultLegendToKeep (g : Game) (ids : Array ObjectId) : ObjectId :=
  ids.foldl (fun best id =>
    match g.findObject? best, g.findObject? id with
    | some a, some b => if b.timestamp ≥ a.timestamp then id else best
    | _, some _ => id
    | _, none => best) (ids[0]!)

/-- Reconstruct the pre-batch board state when `o.id` already existed on the
battlefield at the start of an enclosing simultaneous batch (CR 608.2c / 701.8b). -/
private def preBatchDestroyCheck (g : Game) (o : GameObject) : Game × GameObject :=
  if g.currentBatch.isSome && !g.openBatch.objects.isEmpty then
    let preG : Game :=
      { g with
        objects := g.openBatch.objects
        players := g.openBatch.players
        activeEffects := g.openBatch.effects
        stack := g.openBatch.stack }
    match preG.findObject? o.id with
    | some preO =>
      if preO.isOnBattlefield then (preG, preO) else (g, o)
    | none => (g, o)
  else (g, o)

/-- Destroy a permanent (CR 701.8). Indestructible permanents aren't destroyed
(CR 702.12b). A shield counter replaces destruction with removing a
shield counter via the CR 616.1 replacement loop (CR 122.1c / 614.6). If it
would die this turn under an exile replacement, `move` sends it to exile instead
of the graveyard (CR 614.1). -/
def destroyPermanent (g : Game) (o : GameObject)
    (cause : Option EventCause := none)
    (preBattlefield : Option (Array GameObject) := none)
    (reason : Option String := none) : Game :=
  if g.sbaPaused then
    g.chainWork (.destroyPermanent o.id cause preBattlefield reason)
  else
  let (checkG, checkO) := g.preBatchDestroyCheck o
  if checkG.hasIndestructible checkO then
    g.logMsg s!"{g.name o} is indestructible and isn't destroyed"
  else
  let ctrl := g.controllerOf o
  let affected := ctrl.getD o.owner
  let mutSpecs : Array ReplacementSpec := Id.run do
    let mut s : Array ReplacementSpec := #[]
    if o.status.shield > 0 then
      s := s.push {
        id := { kind := .shieldCounterDestroy, object := some o.id }
        source := some o.id
        controller := ctrl
        affectedPlayer := affected
        kind := .shieldCounterDestroy o.id
      }
    if let some k := g.saveFromDestroyCounterKind? o then
      s := s.push {
        id := { kind := .saveFromDestroyRemoveCounters k, object := some o.id }
        source := some o.id
        controller := ctrl
        affectedPlayer := affected
        kind := .saveFromDestroyRemoveCounters o.id k
      }
    for (_, eff) in g.activeEffects do
      match eff with
      | .replacement spec d =>
        if g.durationActive d then
          match spec.kind with
          | .shieldCounterDestroy tid =>
            if tid == o.id && o.status.shield > 0 then
              s := s.push { spec with affectedPlayer := affected }
          | .saveFromDestroyRemoveCounters tid k =>
            if tid == o.id && o.status.counterCount k > 0 then
              s := s.push { spec with affectedPlayer := affected }
          | _ => pure ()
      | _ => pure ()
    return s
  let pairs := mutSpecs.map fun s => ((ReplacementOrPrevention.replacement s).toCandidate, ())
  let res :=
    g.runReplacementLoopPure (none : Option ReplacementId)
      (fun _ => pairs)
      (fun _ chosen _ => some chosen.id)
      (maxSteps := 1)
  match res.choice?, res.state with
  | some (chooser, choices), _ =>
    g.promptChooseReplacement chooser choices
      (.destroyPermanent o.id cause preBattlefield reason)
  | none, some chosenId =>
    let g := g.consumeReplacementOrder #[chosenId]
    let cause' := g.wrapReplacedCause chosenId cause ctrl
    let finalCause := g.resolveOptionalCause cause' (fallbackCtrl := ctrl)
    let oName := g.name o
    let (remKind, remAll, healDmg, remMsg) : CounterKind × Bool × Bool × String :=
      match chosenId.kind with
      | .saveFromDestroyRemoveCounters k =>
        (k, true, true, s!"All {k.oracleName} counters are removed from {oName} and all damage is healed instead of destroying it")
      | _ =>
        (.shield, false, false, s!"A shield counter is removed from {oName} instead of destroying it")
    let remAmt := if remAll then o.status.counterCount remKind else 1
    let g := g.recordRemoveCounters o.id remKind remAmt (byPlayer := ctrl) (noActor := ctrl.isNone)
      (cause := some finalCause)
    let g :=
      if healDmg then
        g.record (GameEvent.damageMarkedCleared g.turnNumber #[o.id] (cause := finalCause))
      else g
    g.logMsg remMsg
  | none, none =>
    g.moveToOwnerGraveyard o (reason.getD s!"{g.name o} is destroyed") (verb := some .destroy)
      (preBattlefield := preBattlefield) (cause := cause)

/-- Execute the remaining permanent-removal and unattachment actions of a
single CR 704.3 state-based action pass inside the currently open batch using
conditions captured at the start of the pass (`.dyingCreatures` = dying creatures,
`.planeswalkersAndLegend` = 0-loyalty planeswalkers + legend rule + tokens/copies
outside valid zones, `.finalChapterSagas` = final-chapter Sagas,
`.illegalAttachments` = illegal Auras + illegal Equipment/creature attachments),
chaining `.finishSbaSweep` if a graveyard move pauses on
`Pending.chooseReplacement`. -/
def finishSbaSweep (g : Game) (moves : Array SbaGraveyardMove)
    (preBf : Array GameObject) (stage : SbaSweepStage)
    (pwMoves : Array SbaGraveyardMove := #[])
    (sagaMoves : Array SbaGraveyardMove := #[])
    (tokensOutsideBf : Array ObjectId := #[])
    (copiesOutside : Array ObjectId := #[])
    (illegalAuras : Array ObjectId := #[])
    (illegalEquips : Array (ObjectId × ObjectId) := #[])
    (illegalCreatureAtts : Array (ObjectId × ObjectId) := #[])
    (legendGroups : Array (PlayerId × String × Array ObjectId) := #[])
    (changedIn : Bool := false) :
    Game × (Bool × Bool) := Id.run do
  let mut g := g
  let mut changed := changedIn
  let isCounterStage := match stage with | .counterAnnihilation _ => true | _ => false
  if let .counterAnnihilation startIdx := stage then
    -- CR 704.5q: +1/+1 and -1/-1 counters on one permanent are removed in pairs.
    for i in [startIdx:preBf.size] do
      let o := preBf[i]!
      match g.findObject? o.id with
      | some curBefore =>
        if curBefore.isOnBattlefield then
          let k := Nat.min curBefore.status.plusOnePlusOne curBefore.status.minusOneMinusOne
          if k > 0 then
            let oName0 := g.name curBefore
            let cause := EventCause.stateBased .counterAnnihilation
            g := g.recordRemoveCountersMulti o.id #[(.plusOnePlusOne, k), (.minusOneMinusOne, k)]
              (noActor := true) (cause := some cause)
            let oName :=
              match g.findObject? o.id with
              | some cur => if cur.isOnBattlefield then g.name cur else oName0
              | none => oName0
            g := g.logMsg s!"{k} +1/+1 and -1/-1 counter pair(s) are removed from {oName}"
            changed := true
            if g.sbaPaused then
              return (g.chainWork (.finishSbaSweep moves preBf (.counterAnnihilation (i + 1))
                pwMoves sagaMoves tokensOutsideBf copiesOutside illegalAuras
                illegalEquips illegalCreatureAtts legendGroups), (true, true))
      | none => pure ()
  if isCounterStage || stage == .dyingCreatures then
    for i in [0:moves.size] do
      let m := moves[i]!
      match g.findObject? m.objectId with
      | some o =>
        if o.isOnBattlefield then
          if m.verb == some .destroy then
            g := g.destroyPermanent o (cause := some (.stateBased m.sba))
              (preBattlefield := some preBf) (reason := some m.reason)
          else
            g := g.moveToOwnerGraveyard o m.reason (verb := m.verb) (actor := m.actor)
              (preBattlefield := some preBf)
              (cause := some (.stateBased m.sba))
          changed := true
          if let .chooseReplacement _ _ := g.pending then
            let rem := moves.extract (i + 1) moves.size
            return (g.chainWork (.finishSbaSweep rem preBf .dyingCreatures
              pwMoves sagaMoves tokensOutsideBf copiesOutside illegalAuras
              illegalEquips illegalCreatureAtts legendGroups), (true, true))
      | none => pure ()
    g := g.change .sbaChecked
  if isCounterStage || stage == .dyingCreatures || stage == .planeswalkersAndLegend then
    -- Planeswalkers with 0 loyalty captured at start of pass (CR 704.5i).
    let pwList : Array SbaGraveyardMove :=
      if stage == .planeswalkersAndLegend then moves else pwMoves
    for i in [0:pwList.size] do
      let m := pwList[i]!
      match g.findObject? m.objectId with
      | some o =>
        if o.isOnBattlefield then
          g := g.moveToOwnerGraveyard o m.reason (verb := m.verb) (actor := m.actor)
            (preBattlefield := some preBf)
            (cause := some (.stateBased m.sba))
          changed := true
          if let .chooseReplacement _ _ := g.pending then
            let rem := pwList.extract (i + 1) pwList.size
            return (g.chainWork (.finishSbaSweep rem preBf .planeswalkersAndLegend
              #[] sagaMoves tokensOutsideBf copiesOutside illegalAuras
              illegalEquips illegalCreatureAtts legendGroups), (true, true))
      | none => pure ()
    -- Legend rule (CR 704.5j): groups captured at the start of the pass before
    -- `playerLost`, CR 704.5q counter annihilation, `dyingCreatures`, and `pwMoves`
    -- (CR 704.3 / 704.8 / 800.4a). Pause so a living controller chooses one to
    -- keep, chaining the rest of this SBA pass so `keepLegend` finishes the pass
    -- in the same batch before Pass 2 runs (CR 704.3 / 603.2c).
    for gi in [0:legendGroups.size] do
      let (p, name, rawIds) := legendGroups[gi]!
      if !(g.player p).leftTheGame then
        let ids := g.validLegendChoiceIds p name rawIds (requireStillInGame := false)
        if ids.size ≥ 2 then
          let restGroups := legendGroups.extract (gi + 1) legendGroups.size
          if g.stillInGame p then
            g := g.change (.pending (.chooseLegend p name ids))
            g := g.logMsg
              s!"{(g.player p).name} chooses which {name} to keep (legend rule, CR 704.5j)"
            g := g.chainWork (.finishSbaSweep #[] preBf .planeswalkersAndLegend
              #[] sagaMoves tokensOutsideBf copiesOutside illegalAuras
              illegalEquips illegalCreatureAtts restGroups)
            return (g, (true, true))
          else
            let keptId := g.defaultLegendToKeep ids
            let others := ids.filter (· != keptId)
            if let some kept := g.findObject? keptId then
              g := g.logMsg s!"{(g.player p).name} keeps {g.name kept} (legend rule, CR 704.5j)"
            for oi in [0:others.size] do
              let other := others[oi]!
              match g.findObject? other with
              | some o =>
                if (g.validLegendChoiceIds p name rawIds (requireStillInGame := false)).contains o.id then
                  g := g.moveToOwnerGraveyard o
                    s!"{g.name o} is put into its owner's graveyard (legend rule, CR 704.5j)"
                    (preBattlefield := some preBf)
                    (cause := some (.stateBased .legendRule))
                  changed := true
                  if let .chooseReplacement _ _ := g.pending then
                    let remOthers := others.extract (oi + 1) others.size
                    let tail := WorkStep.finishSbaSweep #[] preBf .planeswalkersAndLegend
                      #[] sagaMoves tokensOutsideBf copiesOutside illegalAuras
                      illegalEquips illegalCreatureAtts restGroups
                    if !remOthers.isEmpty then
                      g := g.chainWork (.moveSimultaneousToGraveyard remOthers (some preBf)
                        (some (.stateBased .legendRule)))
                    return (g.chainWork tail, (true, true))
              | none => pure ()
  if isCounterStage || stage == .dyingCreatures || stage == .planeswalkersAndLegend ||
      stage == .tokensOutside then
    -- Tokens in zones other than the battlefield at start of pass cease to exist (CR 704.5d).
    for ti in [0:tokensOutsideBf.size] do
      let tid := tokensOutsideBf[ti]!
      match g.findObject? tid with
      | some o =>
        if o.printed.isToken && o.zone != .battlefield then
          let oName := g.name o
          g := g.ceaseToExist o.id (cause := some (.stateBased .tokenOutsideBattlefield))
          g := g.logMsg s!"{oName} ceases to exist (token left the battlefield)"
          changed := true
          if g.sbaPaused then
            let remToks := tokensOutsideBf.extract (ti + 1) tokensOutsideBf.size
            return (g.chainWork (.finishSbaSweep #[] preBf .tokensOutside
              #[] sagaMoves remToks copiesOutside illegalAuras
              illegalEquips illegalCreatureAtts #[]), (true, true))
      | none => pure ()
  if isCounterStage || stage == .dyingCreatures || stage == .planeswalkersAndLegend ||
      stage == .tokensOutside || stage == .copiesOutside then
    -- Non-token copies outside stack and battlefield at start of pass cease to exist (CR 704.5e;
    -- FRA ruling 736 exempts a prepared creature's associated spell copy in exile).
    for ci in [0:copiesOutside.size] do
      let cid := copiesOutside[ci]!
      match g.findObject? cid with
      | some o =>
        if o.isCopy && !o.printed.isToken && o.zone != .stack && o.zone != .battlefield &&
            !(o.zone == .exile &&
              (g.playPermissionEntriesOf o.id).any (fun (_, _, perm, _) => perm.prepareSource.isSome)) then
          let oName := g.name o
          g := g.ceaseToExist o.id (cause := some (.stateBased .copyOutsideStackOrBf))
          g := g.logMsg s!"{oName} ceases to exist (copy outside stack or battlefield, CR 704.5e)"
          changed := true
          if g.sbaPaused then
            let remCopies := copiesOutside.extract (ci + 1) copiesOutside.size
            return (g.chainWork (.finishSbaSweep #[] preBf .copiesOutside
              #[] sagaMoves #[] remCopies illegalAuras
              illegalEquips illegalCreatureAtts #[]), (true, true))
      | none => pure ()
  if stage != .illegalAttachments then
    -- Saga with lore at or past its final chapter and no chapter on the
    -- stack captured at start of pass is sacrificed (CR 715.4 / 704.5s).
    let sagaList : Array SbaGraveyardMove :=
      if stage == .finalChapterSagas then moves else sagaMoves
    for i in [0:sagaList.size] do
      let m := sagaList[i]!
      match g.findObject? m.objectId with
      | some o =>
        if o.isOnBattlefield then
          g := g.moveToOwnerGraveyard o m.reason (verb := m.verb) (actor := m.actor)
            (preBattlefield := some preBf)
            (cause := some (.stateBased m.sba))
          changed := true
          if let .chooseReplacement _ _ := g.pending then
            let rem := sagaList.extract (i + 1) sagaList.size
            return (g.chainWork (.finishSbaSweep rem preBf .finalChapterSagas
              #[] #[] #[] #[] illegalAuras illegalEquips illegalCreatureAtts #[]), (true, true))
      | none => pure ()
  do
    -- Unattached or illegally attached Auras captured at start of pass (CR 704.5m).
    let auraList : Array SbaGraveyardMove :=
      if stage == .illegalAttachments then moves
      else
        illegalAuras.filterMap (fun aid =>
          match g.findObject? aid with
          | some o =>
            if o.isOnBattlefield then
              some {
                objectId := o.id
                reason := s!"{g.name o} is put into its owner's graveyard (CR 704.5m)"
                sba := .illegalAura
              }
            else none
          | none => none)
    for i in [0:auraList.size] do
      let m := auraList[i]!
      match g.findObject? m.objectId with
      | some o =>
        if o.isOnBattlefield then
          g := g.moveToOwnerGraveyard o m.reason (verb := m.verb) (actor := m.actor)
            (preBattlefield := some preBf)
            (cause := some (.stateBased m.sba))
          changed := true
          if let .chooseReplacement _ _ := g.pending then
            let rem := auraList.extract (i + 1) auraList.size
            return (g.chainWork (.finishSbaSweep rem preBf .illegalAttachments
              #[] #[] #[] #[] #[] illegalEquips illegalCreatureAtts #[]), (true, true))
      | none => pure ()
  -- Illegally attached Equipment captured at start of pass (CR 704.5n / 702.16d).
  for (eqId, hostId) in illegalEquips do
    match g.findObject? eqId with
    | some o =>
      if o.isOnBattlefield && o.attachedTo == some hostId then
        g := g.record (GameEvent.unattached g.turnNumber (g.snapshot o) hostId
          (cause := .stateBased .illegalEquipmentOrFortification))
        g := g.logMsg s!"{g.name o} becomes unattached (CR 704.5n)"
        changed := true
    | none => pure ()
  -- Creatures, battles, or non-Aura/non-Equipment permanents attached to an object (CR 704.5p).
  for (attId, hostId) in illegalCreatureAtts do
    match g.findObject? attId with
    | some o =>
      if o.isOnBattlefield && o.attachedTo == some hostId then
        g := g.record (GameEvent.unattached g.turnNumber (g.snapshot o) hostId
          (cause := .stateBased .illegalCreatureAttachment))
        g := g.logMsg s!"{g.name o} becomes unattached (CR 704.5p)"
        changed := true
    | none => pure ()
  match g.decideGameIfFinished with
  | some finished => return (finished, (true, true))
  | none => return (g, (changed, false))

/-- Validate `Pending.chooseLegend` against `validLegendChoiceIds` and
`preBatchLegendSnapshotValid`, narrowing stale candidate lists or clearing an
invalidated `< 2`-candidate prompt. Returns `(g, returnEarly, clearedInvalidLegend)`
(CR 704.3 / 704.5j / 704.8). -/
def normalizePendingLegendChoice (g : Game) : Game × Bool × Bool :=
  match g.pending with
  | .chooseLegend p name ids =>
    let still := g.validLegendChoiceIds p name ids
    if still.size ≥ 2 then
      let g :=
        if still != ids then
          g.change (.pending (.chooseLegend p name still))
        else g
      (g, true, false)
    else
      (g.change (.pending .none), false, true)
  | _ => (g, false, false)

/-- Perform a single simultaneous CR 704.5 state-based action pass inside a
batch without chaining `.sbaFixpoint` or running `leavePlayersWhoLostCore`.
Returns `(g, didAnyAction)`. -/
def runSingleSbaPass (g : Game) : Game × Bool :=
  if g.over || g.sbaPaused then (g, false)
  else
    let (g, (changed, _paused)) := g.withBatchReturn none fun g => Id.run do
      let mut g := g
      let mut changed := false
      if let .chooseReplacement _ _ := g.pending then
        return (g, (changed, true))
      -- Capture all applicable CR 704.5 state-based actions simultaneously
      -- against the start-of-pass state BEFORE recording `GameEvent.playerLost`
      -- or applying CR 704.5q counter annihilation so a player losing in this
      -- pass does not alter battlefield control or continuous effects mid-pass
      -- (CR 704.3 / 800.4a), simultaneous 0-toughness death LKI retains its
      -- pre-annihilation counters, and Pass 1 does not sweep newly dead tokens
      -- or newly unattached Auras/Equipment until Pass 2 (CR 704.3 / 704.8).
      let preBf := g.battlefield
      let victims : Array SbaGraveyardMove :=
        preBf.filterMap (fun o =>
          if !g.isCreature o then none
          else
            let t := g.toughness o
            if t ≤ 0 then
              some {
                objectId := o.id
                reason := s!"{g.name o} dies (toughness {t})"
                verb := some .put
                sba := .zeroOrLessToughness
              }
            else if o.status.damage ≥ t && !g.hasIndestructible o then
              some {
                objectId := o.id
                reason := s!"{g.name o} dies from lethal damage"
                verb := some .destroy
                sba := .lethalDamage
              }
            else if g.deathtouchDealtSinceLastSba o.id && !g.hasIndestructible o then
              some {
                objectId := o.id
                reason := s!"{g.name o} dies from deathtouch"
                verb := some .destroy
                sba := .deathtouchDamage
              }
            else none)
      let pwMoves : Array SbaGraveyardMove :=
        preBf.filterMap (fun o =>
          if g.isPlaneswalker o && o.status.loyaltyCounters == 0 &&
              !g.planeswalkersSurviveZeroLoyalty (g.controllerOf o) then
            some {
              objectId := o.id
              reason := s!"{g.name o} is put into its owner's graveyard (0 loyalty, CR 704.5i)"
              sba := .zeroLoyalty
            }
          else none)
      let legendGroups : Array (PlayerId × String × Array ObjectId) :=
        g.legendRuleGroups (some (preBf.map (·.id)))
      let tokensOutsideBf : Array ObjectId :=
        g.objects.filterMap (fun o =>
          if o.printed.isToken && o.zone != .battlefield then some o.id else none)
      let copiesOutside : Array ObjectId :=
        g.objects.filterMap (fun o =>
          if o.isCopy && !o.printed.isToken && o.zone != .stack && o.zone != .battlefield &&
              !(o.zone == .exile &&
                (g.playPermissionEntriesOf o.id).any (fun (_, _, perm, _) => perm.prepareSource.isSome)) then
            some o.id
          else none)
      let sagaMoves : Array SbaGraveyardMove :=
        preBf.filterMap (fun o =>
          if g.hasSubtype o .saga then
            let finalCh := g.finalChapterNumber o
            match g.controllerOf o with
            | some ctrl =>
              if finalCh > 0 && o.status.lore ≥ finalCh &&
                  !g.sagaChapterPending o.id then
                some {
                  objectId := o.id
                  reason := s!"{g.name o} is sacrificed (CR 715.4)"
                  verb := some .sacrifice
                  actor := some ctrl
                  sba := .sagaFinalChapter
                }
              else none
            | none => none
          else none)
      let illegalAuras : Array ObjectId :=
        preBf.filterMap (fun o =>
          if !g.isAura o then none
          else
            let legal :=
              match o.attachedTo.bind g.findObject? with
              | some host => g.auraObjCanEnchant host o
              | none => false
            if !legal then some o.id else none)
      let illegalEquips : Array (ObjectId × ObjectId) :=
        preBf.filterMap (fun o =>
          if !g.isEquipment o then none
          else
            match o.attachedTo with
            | none => none
            | some hostId =>
              let legal :=
                match g.findObject? hostId with
                | some host =>
                  host.isOnBattlefield && g.isCreature host && !g.protectedFrom host o
                | none => false
              if !legal then some (o.id, hostId) else none)
      let illegalCreatureAtts : Array (ObjectId × ObjectId) :=
        preBf.filterMap (fun o =>
          match o.attachedTo with
          | none => none
          | some hostId =>
            if g.isCreature o || g.isBattle o || (!g.isAura o && !g.isEquipment o) then
              some (o.id, hostId)
            else none)
      -- Players losing (CR 704.5a–c / 704.6a–b / 810.8a,c,d / 810.11). They
      -- leave after this SBA pass if the game continues (CR 800.4 / 800.4a).
      let hasCantLose (g : Game) (pid : PlayerId) : Bool :=
        g.objects.any fun o =>
          (o.isOnBattlefield || o.zone == .command) &&
            let srcCtrl := (g.controllerOf o).getD o.owner
            g.stillInGame srcCtrl &&
              let env : EvalEnv := { controller := srcCtrl, sourceId := some o.id }
              (g.staticAbilities o).any fun ab =>
                ab.anyRule fun cond? r =>
                  match r with
                  | .player (.cantLoseGame who) =>
                    cond?.all (EvalExpr.evalCondition g env) &&
                      EvalExpr.matchesPlayerFilter g env who pid
                  | _ => false
      for pl in g.players do
        let curPl := g.player pl.id
        if g.stillInGame pl.id then
          let shielded :=
            hasCantLose g pl.id ||
              g.livingPlayers.any (fun mate =>
                g.areTeammates pl.id mate.id && hasCantLose g mate.id)
          if shielded then
            pure ()
          else
            let team := g.teamMembers pl.id
            let poisonThreshold :=
              if team.size ≤ 1 then 10 else 10 + 5 * (team.size - 1)
            let poisonLoss := g.teamPoison pl.id ≥ poisonThreshold
            let loss? : Option (LossReason × StateBasedAction) :=
              if curPl.life ≤ 0 && !g.dontLoseForZeroLife pl.id then some (.lifeZeroOrLess, .lifeZeroOrLess)
              else if g.drewFromEmpty pl.id then some (.decked, .drewFromEmpty)
              else if poisonLoss then some (.poison, .tenPoison)
              else none
            match loss? with
            | none => pure ()
            | some (lossReason, sbaKind) =>
              g := g.record (GameEvent.playerLost g.turnNumber pl.id lossReason
                (cause := some (.stateBased sbaKind)))
              let detail :=
                match lossReason with
                | .lifeZeroOrLess => s!"life total {curPl.life}"
                | .decked => "drew from empty library"
                | .poison => "poison"
                | _ => "state-based action"
              g := g.logMsg s!"{curPl.name} loses the game ({detail})"
              for mate in g.players do
                if mate.id != pl.id && g.stillInGame mate.id && g.areTeammates pl.id mate.id then
                  g := g.record (GameEvent.playerLost g.turnNumber mate.id lossReason
                    (cause := some (.stateBased sbaKind)))
                  g := g.logMsg s!"{mate.name} loses the game (teammate lost; CR 810.8a)"
              changed := true
      match g.decideGameIfFinished with
      | some finished => return (finished, (true, true))
      | none => pure ()
      return g.finishSbaSweep victims preBf (.counterAnnihilation 0) pwMoves sagaMoves tokensOutsideBf
        copiesOutside illegalAuras illegalEquips illegalCreatureAtts legendGroups
        (changedIn := changed)
    (g, changed || g.sbaPaused)

private def chainSbaFixpoint (g : Game) (st : SbaFixpointState) : Game :=
  match g.currentBatch with
  | some (curBid, _) =>
    match g.indexBelowCloseBatch? curBid with
    | some cbIdx =>
      let idx :=
        match g.taskInsertBase with
        | some b => min cbIdx b
        | none => cbIdx
      let g' := g.change (.insertTask idx (.sbaFixpoint st))
      match g.taskInsertBase with
      | some b => if idx == b then { g' with taskInsertBase := some (b + 1) } else g'
      | none => g'
    | none => g.chainTask (.sbaFixpoint st)
  | none => g.chainTask (.sbaFixpoint st)

private def popSubsumedBareSbaFixpoint (g : Game) (hadOpenBatch : Bool) : Game :=
  if hadOpenBatch && g.currentBatch.isNone && !g.sbaPaused && g.pending == .none then
    match g.tasks.back? with
    | some (.sbaFixpoint st') =>
      if st'.savedPending.isNone && st'.departed.isEmpty && !st'.rewindProposal && !st'.forCleanup then
        g.change .popTask
      else g
    | _ => g
  else g

/-- Run the idempotent CR 704.3 / 800.4a SBA + player-departure fixpoint
synchronously until it ends the game, pauses on a pending choice, or reaches
fixpoint. Does NOT push `.sbaFixpoint` on pause and does NOT call
`restoreSavedPostLeave` at fixpoint — callers (`stepSbaFixpoint`,
`stepConcedeTail`, `checkSBACountedWithLeaves`) decide what frame to chain on
pause and how to finish at fixpoint. Returns `(g, stOut, reachedFixpoint)`. -/
partial def runSbaFixpointCore (g : Game) (st : SbaFixpointState) :
    Game × SbaFixpointState × Bool :=
  if g.over then (g, st, true)
  else
    let (g, returnEarly, clearedInvalidLegend) := g.normalizePendingLegendChoice
    let st := { st with didSba := st.didSba || clearedInvalidLegend }
    if returnEarly || g.sbaPaused then
      (g, st, false)
    else
      let flushSaved? := if clearedInvalidLegend then none else st.savedPending
      let prevBatch := g.currentBatch
      let prevEvSize := g.events.size
      let g := g.flushDismissedPausedBatch flushSaved? (hasDeferredRewind := st.rewindProposal)
      let g := popSubsumedBareSbaFixpoint g prevBatch.isSome
      let didFlush := g.currentBatch != prevBatch || g.events.size != prevEvSize
      let st := { st with didSba := st.didSba || didFlush }
      if g.over then (g, st, true)
      else if g.sbaPaused then (g, st, false)
      else if st.rewindProposal &&
          (g.currentBatch.isNone || g.isPreProposalCheckpointBatch) then
        let (g', s') := g.applyDeferredProposalRewind st.savedPending st.departed
        let st' := { st with savedPending := s', rewindProposal := false }
        if g'.over then (g', st', true)
        else if g'.sbaPaused then (g', st', false)
        else g'.runSbaFixpointCore st'
      else if g.pending != .none then
        let moreWork := st.savedPending.isSome || st.rewindProposal || st.forCleanup ||
          g.players.any (fun r => r.lost && !r.leftTheGame)
        (g, st, !moreWork)
      else
        let hasPendingLosers := g.players.any (fun r => r.lost && !r.leftTheGame)
        let skipForOpenResolvingBatch :=
          g.currentBatch.isSome && !g.openBatchAwaitedPausePrompt
        let (g, didSba) :=
          if hasPendingLosers || skipForOpenResolvingBatch then (g, false)
          else g.runSingleSbaPass
        let st := { st with didSba := st.didSba || didSba }
        if g.over then (g, st, true)
        else if g.sbaPaused then (g, st, false)
        else if g.pending != .none then
          let moreWork := st.savedPending.isSome || st.rewindProposal || st.forCleanup ||
            g.players.any (fun r => r.lost && !r.leftTheGame)
          (g, st, !moreWork)
        else
          let leftBefore := (g.players.filter (·.leftTheGame)).size
          let (g, saved?, departed, rewindProposal) :=
            g.leavePlayersWhoLostCore st.savedPending st.departed st.rewindProposal
              (flushDismissed := false)
          let anyLeft := (g.players.filter (·.leftTheGame)).size > leftBefore
          let st := { st with
            didSba := st.didSba || anyLeft
            savedPending := saved?
            departed := departed
            rewindProposal := rewindProposal }
          let g := if anyLeft && !departed.isEmpty then g.appendDepartedManyToTasks departed else g
          if g.over then (g, st, true)
          else if g.sbaPaused then (g, st, false)
          else if g.pending != .none then
            let moreWork := st.savedPending.isSome || st.rewindProposal || st.forCleanup ||
              g.players.any (fun r => r.lost && !r.leftTheGame)
            (g, st, !moreWork)
          else if didSba || anyLeft || hasPendingLosers then
            g.runSbaFixpointCore st
          else
            (g, st, true)

/-- Trampoline step for `TaskFrame.sbaFixpoint` (CR 704.3 / 800.4a / 514.3a). -/
def stepSbaFixpoint (g : Game) (st : SbaFixpointState) : Game :=
  let (g, stOut, done) := g.runSbaFixpointCore st
  if g.over then g
  else if !done then
    g.chainSbaFixpoint stOut
  else
    let g :=
      if stOut.forCleanup then
        g.chainTask (.driver (.turnStep (.postSbaCleanup stOut.didSba)))
      else g
    if stOut.deferRestore then g
    else
      g.restoreSavedPostLeave stOut.savedPending
        (departed := stOut.departed) (rewindProposal := stOut.rewindProposal)

/-- Repeat `runSingleSbaPass` and `leavePlayersWhoLostCore` until neither
performs an action or the game ends / pauses on a pending choice, chaining
`TaskFrame.sbaFixpoint` on pause and restoring any deferred saved pending
decision once at fixpoint (CR 704.3 / 800.4a). -/
def checkSBACountedWithLeaves (g : Game)
    (savedIn : Option Pending := none)
    (departedIn : Array PlayerId := #[])
    (rewindProposalIn : Bool := false) : Game × Bool × Array PlayerId :=
  if g.over then (g, false, departedIn)
  else
    let (g, returnEarly, clearedInvalidLegend) := g.normalizePendingLegendChoice
    let hasDeferred := savedIn.isSome || !departedIn.isEmpty || rewindProposalIn
    if returnEarly || g.sbaPaused then
      if hasDeferred then
        let g := g.chainSbaFixpoint {
          didSba := clearedInvalidLegend
          savedPending := savedIn
          departed := departedIn
          rewindProposal := rewindProposalIn }
        (g, clearedInvalidLegend, departedIn)
      else
        (g, false, departedIn)
    else
      let (g, (stOut, done)) := g.withTaskScopeReturn fun g =>
        let hadBatch := g.currentBatch.isSome
        let g :=
          if clearedInvalidLegend then
            let g := g.flushDismissedPausedBatch none (hasDeferredRewind := rewindProposalIn)
            popSubsumedBareSbaFixpoint g hadBatch
          else g
        let initSt : SbaFixpointState := {
          didSba := clearedInvalidLegend
          savedPending := savedIn
          departed := departedIn
          rewindProposal := rewindProposalIn }
        let (g, stOut, done) :=
          if g.over then (g, initSt, true)
          else if g.sbaPaused then (g, initSt, false)
          else g.runSbaFixpointCore initSt
        let g :=
          if !g.over && !done then g.chainSbaFixpoint stOut
          else g
        (g, (stOut, done))
      if g.over || !done then (g, stOut.didSba, stOut.departed)
      else
        let g := g.restoreSavedPostLeave stOut.savedPending
          (departed := stOut.departed) (rewindProposal := stOut.rewindProposal)
        (g, stOut.didSba, stOut.departed)

/-- Perform a single pass of state-based actions and return `(g, didAnyAction)` (CR 704.3).
Use `checkSBACountedWithLeaves` / `checkSBA` for the full SBA + player-departure fixpoint. -/
def checkSBACounted (g : Game) : Game × Bool :=
  if g.over then (g, false)
  else
    let (g, returnEarly, clearedInvalidLegend) := g.normalizePendingLegendChoice
    if returnEarly || g.sbaPaused then (g, clearedInvalidLegend)
    else
      let g :=
        if clearedInvalidLegend then g.flushDismissedPausedBatch none false
        else g
      if g.over || g.sbaPaused then (g, clearedInvalidLegend)
      else
        let (g, didSba) := g.runSingleSbaPass
        (g, didSba || clearedInvalidLegend)

def checkSBA (g : Game) : Game :=
  (g.checkSBACountedWithLeaves).1

/-- Triggered abilities waiting to be put onto the stack (CR 603.3 / 603.3b,
514.3a). All triggered abilities wait until a player would receive priority. -/
def hasWaitingTriggers (g : Game) : Bool :=
  !g.waitingTriggers.isEmpty

end Game
end Mtg.Engine
