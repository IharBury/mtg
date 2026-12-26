import Mtg.Engine.Game.Leaving.PlayerLeave

/-!
# State-based actions (CR 704)

APNAP order (CR 101.4), the legend rule and its choice prompt
(CR 704.5j), and the state-based-action sweep `checkSBA` (CR 704.5).
-/

namespace Mtg.Engine
namespace Game

/-- Legendary permanents `p` currently controls. -/
def legendaryPermanentsOf (g : Game) (p : PlayerId) : Array GameObject :=
  (g.permanentsOf p).filter (g.treatedAsLegendary)

/-- True when a static `StaticGameRule.legendRuleDisabled` exempts permanent `o`
controlled by `p` from the legend rule (CR 704.5j, e.g. Council of Reeds). -/
def legendRuleExemptForObject (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  g.battlefieldAndEmblems.any fun src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    let env : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
    (g.staticAbilities src).any fun ab =>
      ab.anyRule fun cond? r =>
        match r with
        | .game (.legendRuleDisabled who scope?) =>
          EvalExpr.matchesPlayerFilter g env who p &&
            cond?.all (EvalExpr.evalCondition g env) &&
            scope?.all (EvalExpr.evalObjectPred g env (.live o))
        | _ => false

def legendGroupsForPlayer (g : Game) (p : PlayerId) (legs : Array GameObject) :
    Array (PlayerId × String × Array ObjectId) :=
  (legs.foldl (fun acc o =>
    (g.effectiveNames o).foldl (fun (seen, out) nm =>
      if nm.isEmpty || seen.contains nm then (seen, out)
      else
        let rawGroup := legs.filter (fun x => g.hasName x nm)
        if rawGroup.size < 2 then (seen.push nm, out)
        else
          let group := rawGroup.filter (fun x => !g.legendRuleExemptForObject p x)
          let ids := group.map (·.id)
          let out' :=
            if group.size ≥ 2 && !out.any (fun e => e.2.2 == ids) then out.push (p, nm, ids)
            else out
          (seen.push nm, out')) acc) (#[], #[])).2

/-- All legend-rule groups that need a choice (CR 704.5j / 201.2a): two or
more legendary permanents with the same name controlled by the same player,
taking players in APNAP order. When `onlyIds` is supplied, restricts candidate
permanents to those present at the start of the SBA pass (CR 704.3). -/
def legendRuleGroups (g : Game)
    (onlyIds : Option (Array ObjectId) := none) :
    Array (PlayerId × String × Array ObjectId) :=
  (g.apnapPlayers.filter (fun p => !g.legendRuleOffThisTurn p)).foldl (fun out p =>
    let legs := (g.legendaryPermanentsOf p).filter (fun o =>
      match onlyIds with
      | some ids => ids.contains o.id
      | none => true)
    if legs.size < 2 then out
    else out ++ legendGroupsForPlayer g p legs) #[]

/-- True while a player must choose which legendary permanent to keep. -/
def legendChoicePending? (g : Game) : Bool :=
  match g.pending with
  | .chooseLegend .. => true
  | _ => false

/-- Phased-in battlefield permanents in `preBf` that have the `world` supertype
after Layer 4 evaluation (CR 205.4f / 704.5k / 702.26b). -/
def worldPermanents (g : Game) (preBf : Array GameObject) : Array GameObject :=
  preBf.filter fun o => o.isOnBattlefield && g.hasSupertype o .world

/-- Permanents in `worlds` put into their owners' graveyards under the CR 704.5k
world rule: if two or more permanents have the `world` supertype, all except the
unique permanent that has had the `world` supertype for the shortest amount of time
(largest `worldSupertypeTimestamp`) are selected; if two or more tie for the
shortest amount of time, all are selected. -/
def worldRuleVictims (g : Game) (worlds : Array GameObject) : Array GameObject :=
  if h : worlds.size < 2 then #[]
  else
    let firstTs := g.worldSupertypeTimestamp (worlds[0]'(by omega))
    let maxTs := worlds.foldl (fun acc o => Game.maxTs acc (g.worldSupertypeTimestamp o)) firstTs
    let newestCount := worlds.foldl (fun acc o =>
      if g.worldSupertypeTimestamp o == maxTs then acc + 1 else acc) 0
    if newestCount == 1 then
      worlds.filter (fun o => g.worldSupertypeTimestamp o != maxTs)
    else
      worlds

/-- CR 704.5k world-rule SBA graveyard moves computed against the start-of-pass
battlefield `preBf` (CR 205.4f / 704.3 / 704.5k / 704.8). -/
def worldRuleMoves (g : Game) (preBf : Array GameObject) : Array SbaGraveyardMove :=
  (g.worldRuleVictims (g.worldPermanents preBf)).map fun o =>
    { objectId := o.id
      reason := s!"{g.name o} is put into its owner's graveyard (world rule, CR 704.5k)"
      sba := .worldRule }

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
def defaultLegendToKeep (g : Game) (ids : Array ObjectId) (h : 0 < ids.size) : ObjectId :=
  ids.foldl (fun best id =>
    match g.findObject? best, g.findObject? id with
    | some a, some b => if b.timestamp ≥ a.timestamp then id else best
    | _, some _ => id
    | _, none => best) (ids[0]'h)

/-- Execute the remaining permanent-removal and unattachment actions of a
single CR 704.3 state-based action pass inside the currently open batch using
conditions captured at the start of the pass (`.dyingCreatures` = dying creatures,
`.planeswalkersAndLegend` = 0-loyalty planeswalkers + legend rule,
`.worldRule` = world rule CR 704.5k, `.tokensOutside` / `.copiesOutside` =
tokens/copies outside valid zones, `.finalChapterSagas` = final-chapter Sagas,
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
    (illegalPlayerAtts : Array (ObjectId × PlayerId × StateBasedAction) := #[])
    (legendGroups : Array (PlayerId × String × Array ObjectId) := #[])
    (worldMoves : Array SbaGraveyardMove := #[])
    (changedIn : Bool := false)
    (phenomenonMoves : Array ObjectId := #[]) :
    Game × (Bool × Bool) := Id.run do
  let mut g := g
  let mut changed := changedIn
  let isAnnihilStage := match stage with | .counterAnnihilation _ => true | _ => false
  let isCounterLimitStage := match stage with | .counterLimit _ => true | _ => false
  let isCounterStage := isAnnihilStage || isCounterLimitStage
  if let .counterAnnihilation startIdx := stage then
    -- CR 704.5q: +1/+1 and -1/-1 counters on one permanent are removed in pairs.
    for i in [startIdx:preBf.size] do
      if let some o := preBf[i]? then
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
                  illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves), (true, true))
        | none => pure ()
  if isCounterStage then
    -- CR 122.4 / 704.5r: If a permanent with an ability that says it can't have more than N
    -- counters of a certain kind on it has more than N counters of that kind on it, all but N
    -- of those counters are removed from it.
    let limitStart := match stage with | .counterLimit startIdx => startIdx | _ => 0
    for i in [limitStart:preBf.size] do
      if let some o := preBf[i]? then
        match g.findObject? o.id with
        | some curBefore =>
          if curBefore.isOnBattlefield then
            let removals := g.counterLimitRemovalsOf curBefore
            if !removals.isEmpty then
              let oName0 := g.name curBefore
              let cause := EventCause.stateBased .counterLimit
              g := g.recordRemoveCountersMulti o.id removals
                (noActor := true) (cause := some cause)
              let oName :=
                match g.findObject? o.id with
                | some cur => if cur.isOnBattlefield then g.name cur else oName0
                | none => oName0
              for (k, excess) in removals do
                g := g.logMsg s!"{excess} {k.oracleName} counter(s) removed from {oName} (CR 704.5r)"
              changed := true
              if g.sbaPaused then
                return (g.chainWork (.finishSbaSweep moves preBf (.counterLimit (i + 1))
                  pwMoves sagaMoves tokensOutsideBf copiesOutside illegalAuras
                  illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves), (true, true))
        | none => pure ()
  if isCounterStage || stage == .dyingCreatures then
    for i in [0:moves.size] do
      if let some m := moves[i]? then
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
                illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves), (true, true))
        | none => pure ()
    g := g.change .sbaChecked
  if isCounterStage || stage == .dyingCreatures || stage == .planeswalkersAndLegend then
    -- Planeswalkers with 0 loyalty captured at start of pass (CR 704.5i).
    let pwList : Array SbaGraveyardMove :=
      if stage == .planeswalkersAndLegend then moves else pwMoves
    for i in [0:pwList.size] do
      if let some m := pwList[i]? then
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
                illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves), (true, true))
        | none => pure ()
    -- Legend rule (CR 704.5j): groups captured at the start of the pass before
    -- `playerLost`, CR 704.5q counter annihilation, `dyingCreatures`, and `pwMoves`
    -- (CR 704.3 / 704.8 / 800.4a). Pause so a living controller chooses one to
    -- keep, chaining the rest of this SBA pass so `keepLegend` finishes the pass
    -- in the same batch before Pass 2 runs (CR 704.3 / 603.2c).
    for gi in [0:legendGroups.size] do
      if let some (p, name, rawIds) := legendGroups[gi]? then
        if (g.findPlayer? p).any (!·.leftTheGame) then
          let ids := g.validLegendChoiceIds p name rawIds (requireStillInGame := false)
          if hge : ids.size ≥ 2 then
            let restGroups := legendGroups.extract (gi + 1) legendGroups.size
            if g.stillInGame p then
              g := g.change (.pending (.chooseLegend p name ids))
              g := g.logMsg
                s!"{g.playerName p} chooses which {name} to keep (legend rule, CR 704.5j)"
              g := g.chainWork (.finishSbaSweep #[] preBf .planeswalkersAndLegend
                #[] sagaMoves tokensOutsideBf copiesOutside illegalAuras
                illegalEquips illegalCreatureAtts illegalPlayerAtts restGroups worldMoves)
              return (g, (true, true))
            else
              let keptId := g.defaultLegendToKeep ids (by omega)
              let others := ids.filter (· != keptId)
              if let some kept := g.findObject? keptId then
                g := g.logMsg s!"{g.playerName p} keeps {g.name kept} (legend rule, CR 704.5j)"
              for oi in [0:others.size] do
                if let some other := others[oi]? then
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
                          illegalEquips illegalCreatureAtts illegalPlayerAtts restGroups worldMoves
                        if !remOthers.isEmpty then
                          g := g.chainWork (.moveSimultaneousToGraveyard remOthers (some preBf)
                            (some (.stateBased .legendRule)))
                        return (g.chainWork tail, (true, true))
                  | none => pure ()
  if isCounterStage || stage == .dyingCreatures || stage == .planeswalkersAndLegend ||
      stage == .worldRule then
    -- World rule (CR 704.5k / 205.4f): put all world permanents captured at start of pass
    -- except the unique shortest-time permanent (or all on a tie) into their owners' graveyards.
    let worldList : Array SbaGraveyardMove :=
      if stage == .worldRule then moves else worldMoves
    for i in [0:worldList.size] do
      if let some m := worldList[i]? then
        match g.findObject? m.objectId with
        | some o =>
          if o.isOnBattlefield then
            g := g.moveToOwnerGraveyard o m.reason (verb := m.verb) (actor := m.actor)
              (preBattlefield := some preBf)
              (cause := some (.stateBased m.sba))
            changed := true
            if let .chooseReplacement _ _ := g.pending then
              let rem := worldList.extract (i + 1) worldList.size
              return (g.chainWork (.finishSbaSweep rem preBf .worldRule
                #[] sagaMoves tokensOutsideBf copiesOutside illegalAuras
                illegalEquips illegalCreatureAtts illegalPlayerAtts #[]), (true, true))
        | none => pure ()
  if isCounterStage || stage == .dyingCreatures || stage == .planeswalkersAndLegend ||
      stage == .worldRule || stage == .tokensOutside then
    -- Tokens in zones other than the battlefield at start of pass cease to exist (CR 704.5d).
    for ti in [0:tokensOutsideBf.size] do
      if let some tid := tokensOutsideBf[ti]? then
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
                illegalEquips illegalCreatureAtts illegalPlayerAtts #[]), (true, true))
        | none => pure ()
  if isCounterStage || stage == .dyingCreatures || stage == .planeswalkersAndLegend ||
      stage == .worldRule || stage == .tokensOutside || stage == .copiesOutside then
    -- Non-token copies outside stack and battlefield at start of pass cease to exist (CR 704.5e;
    -- FRA ruling 736 exempts a prepared creature's associated spell copy in exile).
    for ci in [0:copiesOutside.size] do
      if let some cid := copiesOutside[ci]? then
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
                illegalEquips illegalCreatureAtts illegalPlayerAtts #[]), (true, true))
        | none => pure ()
  if stage != .illegalAttachments then
    -- Saga with lore at or past its final chapter and no chapter on the
    -- stack captured at start of pass is sacrificed (CR 715.4 / 704.5s).
    let sagaList : Array SbaGraveyardMove :=
      if stage == .finalChapterSagas then moves else sagaMoves
    for i in [0:sagaList.size] do
      if let some m := sagaList[i]? then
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
                #[] #[] #[] #[] illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts #[]), (true, true))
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
      if let some m := auraList[i]? then
        match g.findObject? m.objectId with
        | some o =>
          if o.isOnBattlefield then
            if o.status.bestowed then
              -- CR 702.103f / 704.5m: an illegally attached bestowed Aura becomes unattached and
              -- turns back into an enchantment creature instead of going to its owner's graveyard.
              match o.attachedTo with
              | some hostId =>
                let preUn := g
                g := g.record (GameEvent.unattached g.turnNumber (g.snapshot o) hostId
                  (cause := .stateBased .illegalAura))
                g := g.expireWhileAttachedEffects o.id none
                  (cause := some (.stateBased .illegalAura)) (preState? := some preUn)
              | none =>
                g := g.change (.object o.id (.bestowed false))
              g := g.logMsg s!"{g.name o} becomes unattached and is a creature again (CR 702.103f)"
              changed := true
            else
              g := g.moveToOwnerGraveyard o m.reason (verb := m.verb) (actor := m.actor)
                (preBattlefield := some preBf)
                (cause := some (.stateBased m.sba))
              changed := true
              if let .chooseReplacement _ _ := g.pending then
                let rem := auraList.extract (i + 1) auraList.size
                return (g.chainWork (.finishSbaSweep rem preBf .illegalAttachments
                  #[] #[] #[] #[] #[] illegalEquips illegalCreatureAtts illegalPlayerAtts #[]), (true, true))
        | none => pure ()
  -- Illegally attached Equipment or Fortifications captured at start of pass (CR 704.5n / 301.5c / 301.6 / 702.16d).
  for (eqId, hostId) in illegalEquips do
    match g.findObject? eqId with
    | some o =>
      if o.isOnBattlefield && o.attachedTo == some hostId then
        let preUn := g
        g := g.record (GameEvent.unattached g.turnNumber (g.snapshot o) hostId
          (cause := .stateBased .illegalEquipmentOrFortification))
        g := g.expireWhileAttachedEffects o.id none
          (cause := some (.stateBased .illegalEquipmentOrFortification)) (preState? := some preUn)
        g := g.logMsg s!"{g.name o} becomes unattached (CR 704.5n)"
        changed := true
    | none => pure ()
  -- Creatures, battles, or non-Aura/non-Equipment/non-Fortification permanents attached to an object (CR 704.5p).
  for (attId, hostId) in illegalCreatureAtts do
    match g.findObject? attId with
    | some o =>
      if o.isOnBattlefield && o.attachedTo == some hostId then
        let preUn := g
        g := g.record (GameEvent.unattached g.turnNumber (g.snapshot o) hostId
          (cause := .stateBased .illegalCreatureAttachment))
        g := g.expireWhileAttachedEffects o.id none
          (cause := some (.stateBased .illegalCreatureAttachment)) (preState? := some preUn)
        g := g.logMsg s!"{g.name o} becomes unattached (CR 704.5p)"
        changed := true
    | none => pure ()
  -- Equipment/Fortifications (CR 704.5n) and creatures/battles/non-Auras (CR 704.5p) attached to a player.
  for (attId, attachedP, sba) in illegalPlayerAtts do
    match g.findObject? attId with
    | some o =>
      if o.isOnBattlefield && o.attachedToPlayer == some attachedP then
        let preUn := g
        g := g.record (GameEvent.unattachedFromPlayer g.turnNumber (g.snapshot o) attachedP
          (cause := .stateBased sba))
        g := g.expireWhileAttachedEffects o.id none
          (cause := some (.stateBased sba)) (preState? := some preUn)
        let crLabel :=
          if sba == .illegalEquipmentOrFortification then "CR 704.5n" else "CR 704.5p"
        g := g.logMsg s!"{g.name o} becomes unattached ({crLabel})"
        changed := true
    | none => pure ()
  -- CR 704.6f / 312.7: If a phenomenon card is face up in the command zone and its
  -- encounter triggered ability has already triggered and isn't on the stack (and isn't
  -- waiting to be put on the stack), the planar controller planeswalks away from it (CR 901.11a).
  if !phenomenonMoves.isEmpty && g.pending == .none then
    let stillFaceUpPhen? := phenomenonMoves.findSome? fun pid =>
      match g.findObject? pid with
      | some o =>
        if o.zone == .command && !o.status.faceDown &&
            (g.baseCard o).types.contains .phenomenon &&
            !g.phenomenonTriggerPending o.id then
          some o
        else none
      | none => none
    if let some phen := stillFaceUpPhen? then
      let planarCtrl :=
        if g.stillInGame g.activePlayer then g.activePlayer
        else (g.controllerOf phen).getD phen.owner
      let (g', _) := g.planeswalk planarCtrl (cause := some (.stateBased .phenomenonDeparture))
      g := g'
      changed := true
      if g.pending != .none then
        return (g, (true, true))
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

/-- CR 702.95e (Soulbond): unpair any permanent that is no longer a creature or whose partner
left the battlefield, stopped being a creature, or is no longer controlled by the player who
controlled the soulbond ability as it resolved (`pairedController`). -/
def sbaApplySoulbondUnpair (preBf : Array GameObject) (g : Game) (changed : Bool) : Game × Bool :=
  preBf.foldl (fun (g, changed) o =>
    match o.status.pairedWith with
    | none => (g, changed)
    | some pid =>
      match g.findObject? o.id with
      | some cur =>
        if cur.status.pairedWith == some pid then
          let partnerOk :=
            cur.isOnBattlefield && g.isCreature cur &&
              match g.findObject? pid with
              | some partner =>
                partner.isOnBattlefield && g.isCreature partner &&
                  partner.status.pairedWith == some cur.id &&
                  match cur.status.pairedController with
                  | some pairCtrl =>
                    g.controllerOf cur == some pairCtrl && g.controllerOf partner == some pairCtrl
                  | none => g.controllerOf cur == g.controllerOf partner
              | none => false
          if !partnerOk then
            (g.record (GameEvent.unpaired g.turnNumber cur.id pid (cause := .gameRule .continuousEffect)), true)
          else (g, changed)
        else (g, changed)
      | none => (g, changed)) (g, changed)

/-- CR 704.5x–y (310.9a / 310.11 / 310.12a): Battles with no living protector (704.5x,
only when no creatures are attacking it) or an illegal living protector (704.5y, immediately
even in combat) choose or receive a legal protector (a living opponent for Sieges per 310.12a,
or the battle's controller for non-Siege battles per 310.9a). -/
def sbaApplySiegeProtectors (preBf : Array GameObject)
    (g : Game) (changed : Bool) : Game × Bool :=
  let mayHaveBattle :=
    g.layerSummary.hasCopy || g.layerSummary.hasType ||
      preBf.any (fun o => o.printed.types.contains .battle)
  if !mayHaveBattle then (g, changed)
  else
    preBf.foldl (fun (g, changed) o =>
      if g.sbaPaused then (g, changed)
      else
        match g.findObject? o.id with
        | some cur =>
          let isSiege := g.hasSubtype cur .siege
          let dyingZeroDef :=
            cur.status.defenseCounters == 0 && !(isSiege && g.siegeTriggeredAbilityPending cur.id)
          if !cur.isOnBattlefield || !g.isBattle cur || dyingZeroDef then (g, changed)
          else
            let ctrl := (g.controllerOf cur).getD cur.owner
            let protAlive :=
              match cur.status.protector with
              | some prot => g.stillInGame prot
              | none => false
            let protLegal :=
              match cur.status.protector with
              | some prot =>
                g.stillInGame prot &&
                  (if isSiege then g.isLivingOpponentOf ctrl prot else prot == ctrl)
              | none => false
            if protLegal || (!protAlive && g.battleIsBeingAttacked cur.id) then (g, changed)
            else if isSiege then
              let crLabel := if protAlive then "CR 704.5y" else "CR 704.5x"
              let opps := g.livingOpponents ctrl
              if h1 : opps.size = 1 then
                let prot := (opps[0]'(by omega)).id
                let g := g.record (GameEvent.protectorChanged g.turnNumber (g.snapshot cur) (some prot)
                  (cause := .stateBased .illegalBattleProtector))
                (g.logMsg s!"{g.playerName prot} becomes the protector of {g.name cur} ({crLabel})", true)
              else if opps.size > 1 then
                let g := g.beginResolutionChoice ctrl
                  (.chooseOption (.siegeProtector cur.id (opps.map (·.id)) (.stateBased .illegalBattleProtector)))
                  s!"{g.playerName ctrl} chooses a new protector for {g.name cur} ({crLabel})"
                (g, true)
              else (g, changed)
            else if g.stillInGame ctrl then
              let crLabel := if protAlive then "CR 704.5y" else "CR 704.5x"
              let g := g.record (GameEvent.protectorChanged g.turnNumber (g.snapshot cur) (some ctrl)
                (cause := .stateBased .illegalBattleProtector))
              (g.logMsg s!"{g.playerName ctrl} becomes the protector of {g.name cur} ({crLabel})", true)
            else (g, changed)
        | none => (g, changed)) (g, changed)

/-- CR 704.5aa (Start your engines!): a player with no speed who controls a
permanent with start your engines! gets speed 1. -/
def sbaApplyStartYourEngines (preBf : Array GameObject) (g : Game) (changed : Bool) :
    Game × Bool :=
  let ls := g.layerSummary
  let staticGrantsSye (ab : StaticAbility) : Bool :=
    match ab with
    | .continuous _ _ mod =>
      modAnyLeaf (fun
        | .grantKeywords ks _ => ks.contains .startYourEngines
        | _ => false) mod
    | _ => false
  let mayHaveSye : Bool :=
    ls.hasCopy ||
    (ls.hasAbilities && g.activeEffects.any (fun (_, s) =>
      match s with
      | .layered _ (.abilities add _) d =>
        g.durationActive d &&
          (add.keywords.contains .startYourEngines ||
            add.staticAbilities.any (staticDirectlyOrTransitivelyMatches staticGrantsSye 4))
      | _ => false)) ||
    preBf.any (fun o =>
      (o.isLkiSnapshot || !o.status.faceDown) &&
        (o.printed.keywords.contains .startYourEngines ||
          (!o.printed.staticAbilities.isEmpty &&
            o.printed.staticAbilities.any (staticDirectlyOrTransitivelyMatches staticGrantsSye 4)))) ||
    g.battlefield.any (fun src =>
      !src.status.faceDown && !src.printed.staticAbilities.isEmpty &&
        src.printed.staticAbilities.any (staticDirectlyOrTransitivelyMatches staticGrantsSye 4)) ||
    (g.zoneObjects .command).any (fun emb =>
      !emb.printed.staticAbilities.isEmpty && emb.printed.types.isEmpty &&
        emb.printed.staticAbilities.any (staticDirectlyOrTransitivelyMatches staticGrantsSye 4)) ||
    g.players.any (fun pl =>
      pl.graveyard.any (fun oid =>
        match g.findObject? oid with
        | some gyObj =>
          !gyObj.printed.staticAbilities.isEmpty &&
            gyObj.printed.staticAbilities.any (staticDirectlyOrTransitivelyMatches staticGrantsSye 4)
        | none => false))
  if !mayHaveSye then (g, changed)
  else
    g.players.foldl (fun (g, changed) pl =>
      match g.findPlayer? pl.id with
      | none => (g, changed)
      | some curPl =>
        if g.stillInGame pl.id && curPl.speed.isNone then
          let hasSye := preBf.any fun o =>
            g.controlledBy o pl.id &&
              KeywordAbility.hasTag (g.currentKeywords o) (.param .startYourEngines)
          if hasSye then
            let g := g.record (GameEvent.speedSet g.turnNumber pl.id 1
              (cause := .stateBased .startYourEngines))
            let g := g.logMsg s!"{curPl.name}'s speed becomes 1 (Start your engines!, CR 704.5aa)"
            (g, true)
          else (g, changed)
        else (g, changed)) (g, changed)

/-- CR 704.5a–c / 704.6a–b / 810.8a,c,d / 810.11: mark losing players (and their
Two-Headed Giant teammates) during a simultaneous SBA pass. -/
def sbaApplyPlayerLosses (g : Game) (changed : Bool) : Game × Bool :=
  let hasCantLoseObj (g : Game) (pid : PlayerId) (o : GameObject) : Bool :=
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
  let hasCantLose (g : Game) (pid : PlayerId) : Bool :=
    g.playerCantLoseByRule pid ||
      g.battlefield.any (hasCantLoseObj g pid) ||
      (g.zoneObjects .command).any (hasCantLoseObj g pid)
  g.players.foldl (fun (g, changed) pl =>
    match g.findPlayer? pl.id with
    | none => (g, changed)
    | some curPl =>
      if !g.stillInGame pl.id then (g, changed)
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
        | none => (g, changed)
        | some (lossReason, sbaKind) =>
          let shielded :=
            hasCantLose g pl.id ||
              g.livingPlayers.any (fun mate =>
                g.areTeammates pl.id mate.id && hasCantLose g mate.id)
          if shielded then (g, changed)
          else
            let g := g.record (GameEvent.playerLost g.turnNumber pl.id lossReason
              (cause := some (.stateBased sbaKind)))
            let detail :=
              match lossReason with
              | .lifeZeroOrLess => s!"life total {curPl.life}"
              | .decked => "drew from empty library"
              | .poison => "poison"
              | _ => "state-based action"
            let g := g.logMsg s!"{curPl.name} loses the game ({detail})"
            let g := g.players.foldl (fun g mate =>
              if mate.id != pl.id && g.stillInGame mate.id && g.areTeammates pl.id mate.id then
                let g := g.record (GameEvent.playerLost g.turnNumber mate.id lossReason
                  (cause := some (.stateBased sbaKind)))
                g.logMsg s!"{mate.name} loses the game (teammate lost; CR 810.8a)"
              else g) g
            (g, true)) (g, changed)

/-- Whether an Aura `o` on the battlefield is legally attached to a host object or
player for CR 704.5m / 702.103f state-based actions. A phased-out host is treated as
though it does not exist (CR 702.26b), so `auraObjCanEnchant` returns `false`. -/
def sbaAuraAttachmentLegal (g : Game) (o : GameObject) : Bool :=
  if let some host := o.attachedTo.bind g.findObject? then
    g.auraObjCanEnchant host o
  else if let some attachedP := o.attachedToPlayer then
    g.auraObjCanEnchantPlayer attachedP o
  else false

/-- Whether an Equipment or Fortification `o` attached to `hostId` is legally attached
for CR 704.5n state-based actions. A phased-out host has `host.isOnBattlefield = false`
(CR 702.26b), so `sbaEquipOrFortAttachmentLegal` returns `false`. -/
def sbaEquipOrFortAttachmentLegal (g : Game) (o : GameObject)
    (isEquip isFort : Bool) (hostId : ObjectId) : Bool :=
  match g.findObject? hostId with
  | some host =>
    host.isOnBattlefield && host.id != o.id && !g.protectedFrom host o &&
      (!isEquip || g.isCreature host) && (!isFort || g.isLand host)
  | none => false

/-- Callback-parameterized single CR 704.5 state-based action pass inside an
atomic event batch, abstracting `flushQueuedLinkedExile` and `finishSbaSweep`
so single-step `CoreInv` preservation can be proved assumption-guarantee. -/
def runSingleSbaPassWith (g : Game)
    (flushLinkedExile : Game → Game)
    (runSweep : Game → Array SbaGraveyardMove → Array GameObject →
      Array SbaGraveyardMove → Array SbaGraveyardMove → Array ObjectId →
      Array ObjectId → Array ObjectId → Array (ObjectId × ObjectId) →
      Array (ObjectId × ObjectId) → Array (ObjectId × PlayerId × StateBasedAction) →
      Array (PlayerId × String × Array ObjectId) →
      Array SbaGraveyardMove →
      Bool → Game × (Bool × Bool)) : Game × Bool :=
  if g.over || g.sbaPaused then (g, false)
  else
    let (g, (changed, _paused)) := g.withBatchCoreReturn none fun g =>
      match g.pending with
      | .chooseReplacement _ _ => (g, (false, true))
      | _ =>
      -- Capture all applicable CR 704.5 state-based actions simultaneously
      -- against the start-of-pass state BEFORE recording `GameEvent.playerLost`
      -- or applying CR 704.5q counter annihilation so a player losing in this
      -- pass does not alter battlefield control or continuous effects mid-pass
      -- (CR 704.3 / 800.4a), simultaneous 0-toughness death LKI retains its
      -- pre-annihilation counters, and Pass 1 does not sweep newly dead tokens
      -- or newly unattached Auras/Equipment until Pass 2 (CR 704.3 / 704.8).
      let preBf := g.battlefield
      let ls := g.layerSummary
      let hasTypesEff := ls.hasType && g.activeEffects.any (fun (_, s) =>
        match s with
        | .layered _ (.types ..) d => g.durationActive d
        | _ => false)
      let staticMayChangeL4 (ab : StaticAbility) : Bool :=
        match ab with
        | .continuous _ _ mod =>
          modAnyLeaf (fun
            | .modifyTypes _ | .addAllCreatureTypes | .addChosenCreatureType
            | .setChosenBasicLandType | .loseAllLandTypes
            | .addAllBasicLandTypes | .addAllLandTypes => true
            | .grantStatic sas => !sas.isEmpty
            | _ => false) mod
        | _ => false
      let boardHasL4Static :=
        ls.hasGrantedStaticAbilities ||
        preBf.any (fun src =>
          !src.status.faceDown && !src.printed.staticAbilities.isEmpty &&
            src.printed.staticAbilities.any staticMayChangeL4) ||
        (g.zoneObjects .command).any (fun emb =>
          !emb.printed.staticAbilities.isEmpty && emb.printed.types.isEmpty &&
            emb.printed.staticAbilities.any staticMayChangeL4)
      let simpleL4Global := !hasTypesEff && !boardHasL4Static && !ls.hasCopy && !ls.hasText
      let preBfL4 : Array (GameObject × Array CardType × Array CardSubtype) :=
        preBf.map fun o =>
          if simpleL4Global && o.isOnBattlefield && !o.isLkiSnapshot &&
              !o.status.faceDown && !isBestowAura o && o.status.chosenCardType.isNone &&
              !o.printed.hasSimpleKeyword .changeling &&
              !o.printed.hasSimpleKeyword (.mechanic .livingMetal) &&
              !(o.attachedTo.isSome && o.printed.hasReconfigure) &&
              !o.printed.staticAbilities.any (fun | .characteristicDefining _ => true | _ => false) then
            let ts := o.printed.types
            let subs :=
              if ts.contains .creature || ts.contains .kindred then o.printed.subtypes
              else o.printed.subtypes.filter CardSubtype.isNoncreature
            (o, ts, subs)
          else
            let l4 := g.evalLayer4Full o (some ls)
            (o, l4.types, l4.subtypes)
      let victims : Array SbaGraveyardMove :=
        preBf.filterMap (fun o =>
          if !g.isCreature o then none
          else
            let t := g.toughness o
            let lethalStat := g.lethalDamageStat o
            if t ≤ 0 then
              some {
                objectId := o.id
                reason := s!"{g.name o} dies (toughness {t})"
                verb := some .put
                sba := .zeroOrLessToughness
              }
            else if o.status.damage > 0 && o.status.damage ≥ lethalStat && !g.hasIndestructible o then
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
        preBfL4.filterMap (fun (o, ts, subs) =>
          if ts.contains .planeswalker && o.status.loyaltyCounters == 0 &&
              !g.planeswalkersSurviveZeroLoyalty (g.controllerOf o) then
            some {
              objectId := o.id
              reason := s!"{g.name o} is put into its owner's graveyard (0 loyalty, CR 704.5i)"
              sba := .zeroLoyalty
            }
          else if ts.contains .battle && subs.contains .siege && o.status.defenseCounters == 0 &&
              !g.siegeTriggeredAbilityPending o.id then
            some {
              objectId := o.id
              reason := s!"{g.name o} is put into its owner's graveyard (0 defense, CR 704.5v)"
              sba := .siegeCompleted
            }
          else if ts.contains .battle && !subs.contains .siege && o.status.defenseCounters == 0 then
            some {
              objectId := o.id
              reason := s!"{g.name o} is put into its owner's graveyard (0 defense, CR 704.5w)"
              sba := .zeroDefenseBattle
            }
          else if ts.contains .battle && subs.contains .siege then
            let ctrl := (g.controllerOf o).getD o.owner
            let protAlive :=
              match o.status.protector with
              | some prot => g.stillInGame prot
              | none => false
            let protOk :=
              match o.status.protector with
              | some prot => g.stillInGame prot && g.isLivingOpponentOf ctrl prot
              | none => false
            if !protOk && (protAlive || !g.battleIsBeingAttacked o.id) &&
                (g.livingOpponents ctrl).isEmpty then
              let crLabel := if protAlive then "CR 704.5y" else "CR 704.5x"
              some {
                objectId := o.id
                reason := s!"{g.name o} is put into its owner's graveyard (no legal protector, {crLabel} / 310.11)"
                sba := .illegalBattleProtector
              }
            else none
          else none)
      let legendGroups : Array (PlayerId × String × Array ObjectId) :=
        g.legendRuleGroups (some (preBf.map (·.id)))
      let worldMoves : Array SbaGraveyardMove :=
        g.worldRuleMoves preBf
      let (tokensOutsideBf, copiesOutside) : Array ObjectId × Array ObjectId :=
        g.objects.foldl (fun (toks, copies) o =>
          let toks' :=
            if o.printed.isToken && o.zone != .battlefield then toks.push o.id else toks
          let copies' :=
            if o.isCopy && !o.printed.isToken && o.zone != .stack && o.zone != .battlefield &&
                !(o.zone == .exile &&
                  (g.playPermissionEntriesOf o.id).any (fun (_, _, perm, _) => perm.prepareSource.isSome)) then
              copies.push o.id
            else copies
          (toks', copies')) (#[], #[])
      let sagaMoves : Array SbaGraveyardMove :=
        preBfL4.filterMap (fun (o, _, subs) =>
          if subs.contains .saga then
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
      let illegalAuras0 : Array ObjectId :=
        preBfL4.filterMap (fun (o, ts, subs) =>
          if !(ts.contains .enchantment && subs.contains .aura) then none
          else if !g.sbaAuraAttachmentLegal o then some o.id else none)
      -- CR 704.5z (Role tokens): if a permanent has more than one Role attached to it
      -- controlled by the same player, put all except the one with the latest timestamp
      -- into their owners' graveyards.
      let supersededRoles : Array ObjectId := Id.run do
        let mut out : Array ObjectId := #[]
        let roles := preBfL4.filterMap fun (o, ts, subs) =>
          if ts.contains .enchantment && subs.contains .aura && subs.contains .role &&
              o.attachedTo.isSome && !illegalAuras0.contains o.id then
            some o
          else none
        for r in roles do
          if let (some hostId, some ctrl) := (r.attachedTo, g.controllerOf r) then
            let sameGroup := roles.filter fun r2 =>
              r2.attachedTo == some hostId && g.controllerOf r2 == some ctrl
            if sameGroup.size > 1 then
              let maxTs := sameGroup.foldl (fun acc r2 => max acc r2.timestamp) 0
              let latestId := (sameGroup.find? (fun r2 => r2.timestamp == maxTs)).map (·.id)
              if latestId != some r.id && !out.contains r.id then
                out := out.push r.id
        return out
      let illegalAuras : Array ObjectId := illegalAuras0 ++ supersededRoles
      let illegalEquips : Array (ObjectId × ObjectId) :=
        preBfL4.filterMap (fun (o, ts, subs) =>
          let isEquip := ts.contains .artifact && subs.contains .equipment
          let isFort := ts.contains .artifact && subs.contains .fortification
          if !isEquip && !isFort then none
          else
            match o.attachedTo with
            | none => none
            | some hostId =>
              if !g.sbaEquipOrFortAttachmentLegal o isEquip isFort hostId then
                some (o.id, hostId)
              else none)
      let illegalCreatureAtts : Array (ObjectId × ObjectId) :=
        preBfL4.filterMap (fun (o, ts, subs) =>
          match o.attachedTo with
          | none => none
          | some hostId =>
            let isAura := ts.contains .enchantment && subs.contains .aura
            let isEquip := ts.contains .artifact && subs.contains .equipment
            let isFort := ts.contains .artifact && subs.contains .fortification
            if ts.contains .creature || ts.contains .battle || (!isAura && !isEquip && !isFort) then
              some (o.id, hostId)
            else none)
      let illegalPlayerAtts : Array (ObjectId × PlayerId × StateBasedAction) :=
        preBfL4.filterMap (fun (o, ts, subs) =>
          match o.attachedToPlayer with
          | none => none
          | some attachedP =>
            let isAura := ts.contains .enchantment && subs.contains .aura
            let isEquip := ts.contains .artifact && subs.contains .equipment
            let isFort := ts.contains .artifact && subs.contains .fortification
            if ts.contains .creature || ts.contains .battle then
              some (o.id, attachedP, .illegalCreatureAttachment)
            else if isAura then
              none
            else if isEquip || isFort then
              some (o.id, attachedP, .illegalEquipmentOrFortification)
            else
              some (o.id, attachedP, .illegalCreatureAttachment))
      let (g, changed) := sbaApplySoulbondUnpair preBf g false
      let (g, changed) := sbaApplySiegeProtectors preBf g changed
      let (g, changed) := sbaApplyStartYourEngines preBf g changed
      let (g, changed) := sbaApplyPlayerLosses g changed
      match g.decideGameIfFinished with
      | some finished => (finished, (true, true))
      | none =>
        if g.pending != .none then (g, (changed, true))
        else
          runSweep g victims preBf pwMoves sagaMoves tokensOutsideBf
            copiesOutside illegalAuras illegalEquips illegalCreatureAtts
            illegalPlayerAtts legendGroups worldMoves changed
    let g := flushLinkedExile g
    (g, changed || g.sbaPaused)

/-- Perform a single simultaneous CR 704.5 state-based action pass inside a
batch without chaining `.sbaFixpoint` or running `leavePlayersWhoLostCore`.
Returns `(g, didAnyAction)`. -/
def runSingleSbaPass (g : Game) : Game × Bool :=
  g.runSingleSbaPassWith
    (fun g => if g.currentBatch.isSome || g.queuedLinkedExile.isEmpty then g else g.flushQueuedLinkedExile)
    (fun g victims preBf pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves changed =>
      let cmds := g.zoneObjects .command
      let phenomenonMoves : Array ObjectId :=
        if cmds.isEmpty then #[]
        else
          cmds.filterMap fun o =>
            if !o.status.faceDown && (g.baseCard o).types.contains .phenomenon &&
                !g.phenomenonTriggerPending o.id then
              some o.id
            else none
      g.finishSbaSweep victims preBf (.counterAnnihilation 0) pwMoves sagaMoves
        tokensOutsideBf copiesOutside illegalAuras illegalEquips illegalCreatureAtts
        illegalPlayerAtts legendGroups worldMoves (changedIn := changed)
        (phenomenonMoves := phenomenonMoves))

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

/-- Single pass of `runSbaFixpointCoreWith`, parameterized by a `continueLoop`
callback so the non-looping fixpoint path (zero SBAs, zero player losses, no
deferred proposal rewind) reduces transparently without unfolding `partial def`. -/
def runSbaFixpointStepWith (g : Game) (drain : TrampolineDrain) (st : SbaFixpointState)
    (continueLoop : Game → SbaFixpointState → Game × SbaFixpointState × Bool) :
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
      let g := g.flushDismissedPausedBatchWith drain flushSaved? (hasDeferredRewind := st.rewindProposal)
      let g := if prevBatch.isSome then popSubsumedBareSbaFixpoint g true else g
      let didFlush := g.currentBatch != prevBatch || g.events.size != prevEvSize
      let st := { st with didSba := st.didSba || didFlush }
      if g.over then (g, st, true)
      else if g.sbaPaused then (g, st, false)
      else if st.rewindProposal &&
          (g.currentBatch.isNone || g.isPreProposalCheckpointBatch) then
        let (g', s') := g.applyDeferredProposalRewindWith drain st.savedPending st.departed
        let st' := { st with savedPending := s', rewindProposal := false }
        if g'.over then (g', st', true)
        else if g'.sbaPaused then (g', st', false)
        else continueLoop g' st'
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
            g.leavePlayersWhoLostCoreWith drain st.savedPending st.departed st.rewindProposal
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
            continueLoop g st
          else
            (g, st, true)

private partial def runSbaFixpointCoreLoopWith (g : Game) (drain : TrampolineDrain) (st : SbaFixpointState) :
    Game × SbaFixpointState × Bool :=
  g.runSbaFixpointStepWith drain st (fun g' st' => g'.runSbaFixpointCoreLoopWith drain st')

/-- Run the idempotent CR 704.3 / 800.4a SBA + player-departure fixpoint
synchronously until it ends the game, pauses on a pending choice, or reaches
fixpoint. Does NOT push `.sbaFixpoint` on pause and does NOT call
`restoreSavedPostLeave` at fixpoint — callers (`stepSbaFixpoint`,
`stepConcedeTail`, `checkSBACountedWithLeaves`) decide what frame to chain on
pause and how to finish at fixpoint. Returns `(g, stOut, reachedFixpoint)`. -/
def runSbaFixpointCoreWith (g : Game) (drain : TrampolineDrain) (st : SbaFixpointState) :
    Game × SbaFixpointState × Bool :=
  g.runSbaFixpointStepWith drain st (fun g' st' => g'.runSbaFixpointCoreLoopWith drain st')

/-- Trampoline step for `TaskFrame.sbaFixpoint` (CR 704.3 / 800.4a / 514.3a). -/
def stepSbaFixpointWith (g : Game) (drain : TrampolineDrain) (st : SbaFixpointState) : Game :=
  let (g, stOut, done) := g.runSbaFixpointCoreWith drain st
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
      g.restoreSavedPostLeaveWith drain stOut.savedPending
        (departed := stOut.departed) (rewindProposal := stOut.rewindProposal)

/-- Repeat `runSingleSbaPass` and `leavePlayersWhoLostCoreWith` until neither
performs an action or the game ends / pauses on a pending choice, chaining
`TaskFrame.sbaFixpoint` on pause and restoring any deferred saved pending
decision once at fixpoint (CR 704.3 / 800.4a). -/
def checkSBACountedWithLeavesWith (g : Game) (drain : TrampolineDrain)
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
            let g := g.flushDismissedPausedBatchWith drain none (hasDeferredRewind := rewindProposalIn)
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
          else g.runSbaFixpointCoreWith drain initSt
        let g :=
          if !g.over && !done then g.chainSbaFixpoint stOut
          else g
        (g, (stOut, done))
      if g.over || !done then (g, stOut.didSba, stOut.departed)
      else
        let g := g.restoreSavedPostLeaveWith drain stOut.savedPending
          (departed := stOut.departed) (rewindProposal := stOut.rewindProposal)
        (g, stOut.didSba, stOut.departed)

/-- Perform a single pass of state-based actions and return `(g, didAnyAction)` (CR 704.3).
Use `checkSBACountedWithLeavesWith` / `checkSBAWith` for the full SBA + player-departure fixpoint. -/
def checkSBACountedWith (g : Game) (drain : TrampolineDrain) : Game × Bool :=
  if g.over then (g, false)
  else
    let (g, returnEarly, clearedInvalidLegend) := g.normalizePendingLegendChoice
    if returnEarly || g.sbaPaused then (g, clearedInvalidLegend)
    else
      let g :=
        if clearedInvalidLegend then g.flushDismissedPausedBatchWith drain none false
        else g
      if g.over || g.sbaPaused then (g, clearedInvalidLegend)
      else
        let (g, didSba) := g.runSingleSbaPass
        (g, didSba || clearedInvalidLegend)

def checkSBAWith (g : Game) (drain : TrampolineDrain) : Game :=
  (g.checkSBACountedWithLeavesWith drain).1

end Game
end Mtg.Engine
