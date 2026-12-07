import Mtg.Engine.Game.Layers.EvalExprViews

/-!
# Core Mutual Pure Expression Evaluators (`Layers.EvalExprCore`)

Core `CharacteristicOps`-parameterized `mutual` player, object-predicate,
object-set, and value evaluators built over `Layers.EvalExprViews`.
-/

namespace Mtg.Engine
namespace EvalExpr

/-! ### Core Unified Mutual Evaluators -/

/-- Check whether player `p` satisfies `PlayerRelation` relative to `env.controller` (CR 102 / 810). -/
private def matchesPlayerRelation (st : Game) (env : EvalEnv)
    (rel : PlayerRelation) (p : PlayerId) (allowLost : Bool := false) : Bool :=
  if !allowLost && !st.stillInGame p then false
  else
    match rel with
    | .you => p == env.controller
    | .opponent =>
      if allowLost then !st.areTeammates env.controller p
      else st.isLivingOpponentOf env.controller p
    | .teammate => st.areTeammates env.controller p
    | .anyPlayer => true

/-- Evaluate `PlayerExpr.defendingPlayer` under `ops` (CR 508.5 / 805.10). -/
private def evalDefendingPlayer (ops : CharacteristicOps) (g : Game) (env : EvalEnv) :
    Array PlayerId :=
  let st := boardState g env
  let defOfView (v : ObjectView) : Option PlayerId :=
    match v with
    | .live o =>
      let isAtk := o.status.attacking || o.lkiLayer6.any (·.attacking)
      if (o.isOnBattlefield || o.isLkiSnapshot) && isAtk then some (st.defendingPlayerOf o)
      else none
    | .lki eo =>
      if !eo.attacking then none
      else
        match eo.attackingTarget with
        | some (.player dp) => some dp
        | some (.planeswalker pwId) | some (.battle pwId) =>
          ((st.findLiveSourceObject? pwId).bind st.controllerOf).orElse
            (fun _ => (st.lastKnownBefore? pwId).bind (·.controller))
        | none => some (st.defendingPlayerOf (Game.damageSourceObjectFromLki eo))
  let attackerDef? : Option PlayerId :=
    (sourceViewWith? ops g env).bind fun srcView =>
      let fromHost :=
        (viewAttachedTo? srcView).bind (resolveObjectView? g env) |>.bind defOfView
      fromHost.orElse fun _ => defOfView srcView
  match attackerDef? with
  | some dp => if st.stillInGame dp then #[dp] else #[]
  | none =>
    let defs := st.defendingPlayers
    if !defs.isEmpty then defs
    else if st.isLivingOpponentOf st.activePlayer st.defendingPlayer then #[st.defendingPlayer] else #[]

private theorem objectFilter_toExpr_sizeOf (f : ObjectFilter) :
    sizeOf f.toExpr = sizeOf f := by
  cases f
  simp [ObjectFilter.toExpr]

private def collectLkiAttachmentsForHosts (ops : CharacteristicOps) (st : Game)
    (restrictOwner : Bool) (owners : Array PlayerId)
    (hostIds : Array ObjectId) : Array EventObject × Array ObjectId := Id.run do
  let mut attsOut : Array EventObject := #[]
  let mut idsOut : Array ObjectId := #[]
  for hid in hostIds do
    if !(st.findObject? hid).any (·.isOnBattlefield) then
      if let some atts := st.departedOrPhasedOutAttachments? hid then
        for att in atts do
          if (!restrictOwner || owners.contains att.owner) &&
              ops.ok (Game.lkiEventObjectAsGameObject att) then
            if !attsOut.any (fun prev => prev.id == att.id && att.id.isSome) then
              attsOut := attsOut.push att
            if let some aid := att.id then
              if !idsOut.contains aid then
                idsOut := idsOut.push aid
  return (attsOut, idsOut)

private def collectInZonesCandidates (ops : CharacteristicOps) (st : Game) (env : EvalEnv)
    (zones : Array ZoneKind) (restrictOwner : Bool) (owners : Array PlayerId)
    (allowPhased : Bool) (lkiAtts : Array EventObject) (lkiAttIds : Array ObjectId) :
    Array ObjectView × Bool := Id.run do
  let ownerOk (o : GameObject) : Bool := !restrictOwner || owners.contains o.owner
  let mut acc : Array ObjectView := #[]
  let mut lkiAdded := false
  for zk in zones do
    match zk with
    | .battlefield =>
      let lkiEnvBf : Array (ObjectId × EventObject) :=
        env.lkiObjects.filter fun (_, eo) =>
          eo.zone == .battlefield && (!eo.phasedOut || allowPhased) &&
            (!restrictOwner || owners.contains eo.owner) &&
            ops.ok (Game.lkiEventObjectAsGameObject eo)
      let bf := if allowPhased then st.zoneObjects .battlefield else st.battlefield
      for o in bf do
        if ops.ok o && ownerOk o &&
            !(o.attachedTo.isNone && lkiAttIds.contains o.id) &&
            !lkiEnvBf.any (·.1 == o.id) then
          acc := acc.push (.live o)
      if !lkiAtts.isEmpty then
        lkiAdded := true
        for att in lkiAtts do
          acc := acc.push (.lki att)
      if !lkiEnvBf.isEmpty then
        lkiAdded := true
        for (_, eo) in lkiEnvBf do
          acc := acc.push (.lki eo)
    | .stack =>
      for o in st.zoneObjects .stack do
        if ownerOk o then acc := acc.push (.live o)
    | .exile =>
      for o in st.zoneObjects .exile do
        if ownerOk o then acc := acc.push (.live o)
    | .command =>
      for o in st.zoneObjects .command do
        if ownerOk o then acc := acc.push (.live o)
    | .ante =>
      for o in st.zoneObjects .ante do
        if ownerOk o then acc := acc.push (.live o)
    | .library =>
      for p in owners do
        for oid in (st.player p).library do
          if let some o := st.findObject? oid then acc := acc.push (.live o)
    | .hand =>
      for p in owners do
        for oid in (st.player p).hand do
          if let some o := st.findObject? oid then
            if Game.isDiscardableCard o then acc := acc.push (.live o)
    | .graveyard =>
      for p in owners do
        for oid in (st.player p).graveyard do
          if let some o := st.findObject? oid then
            if Game.isDiscardableCard o then acc := acc.push (.live o)
    | .outside =>
      let outs := st.zoneObjects .outside
      if !outs.isEmpty then
        for p in owners do
          for o in outs do
            if o.zone == .outside p then acc := acc.push (.live o)
  return (acc, lkiAdded)

private def collectTopOfLibrary (st : Game) (owners : Array PlayerId) (n : Nat) :
    Array ObjectView := Id.run do
  let mut out : Array ObjectView := #[]
  for p in owners do
    let lib := (st.player p).library
    let takeN := min n lib.size
    for h : k in [0:takeN] do
      have hk : k < takeN := h.upper
      have hle : takeN ≤ lib.size := Nat.min_le_right n lib.size
      let idx := lib.size - 1 - k
      if let some o := st.findObject? (lib[idx]'(by omega)) then
        out := out.push (.live o)
  return out

private def evalCostPaidObjects (ops : CharacteristicOps) (g st : Game) (env : EvalEnv) :
    Array ObjectView :=
  if !env.costPaidObjects.isEmpty then
    dedupViews (env.costPaidObjects.filterMap (resolveObjectView? g env))
  else if ops.sourceObj?.isSome then #[]
  else
    let matchIds : Array ObjectId := Id.run do
      let mut ms : Array ObjectId := #[]
      if let some sid := env.sourceId then
        ms := pushUnique ms sid
        ms := pushUnique ms (GameEvent.stackSpellIdOf st.events sid)
      if let some aid := st.resolvingAbility then
        ms := pushUnique ms aid
      return ms
    if matchIds.isEmpty then #[]
    else
      let ids : Array ObjectId := st.events.foldl (fun acc e =>
        match e.cause?, e.change with
        | some (.costPayment _ _ (some forObj)), .rules (.zone (.moved before after ..)) =>
          if matchIds.contains forObj then
            match after.id.orElse (fun _ => before.id) with
            | some oid => pushUnique acc oid
            | none => acc
          else acc
        | some (.costPayment .tap _ (some forObj)), .rules (.permanent (.tapped eo _)) =>
          if matchIds.contains forObj then
            match eo.id with
            | some oid => pushUnique acc oid
            | none => acc
          else acc
        | _, _ => acc) #[]
      dedupViews (ids.filterMap (resolveObjectView? g env))

private def countMaxControlledByPlayer (ops : CharacteristicOps) (st : Game)
    (ps : Array PlayerId) (bf : Array GameObject)
    (matchesPred : GameObject → Bool) : Int :=
  if bf.isEmpty then 0
  else Id.run do
    let mut counts : { a : Array Nat // a.size = ps.size } :=
      ⟨Array.replicate ps.size 0, Array.size_replicate⟩
    for o in bf do
      if ops.ok o then
        if let some ctrl := st.controllerOf o then
          match hpi : ps.findIdx? (· == ctrl) with
          | some pi =>
            if matchesPred o then
              have hlt : pi < counts.1.size := by
                rw [counts.2]
                exact (Array.findIdx?_eq_some_iff_getElem.mp hpi).1
              counts := ⟨counts.1.set pi (counts.1[pi] + 1) hlt, by simp [counts.2]⟩
          | none => pure ()
    return Int.ofNat (counts.1.foldl max 0)

private def countSacrificedWith (st : Game) (env : EvalEnv)
    (pids : Array PlayerId) (excludeCostPaid : Bool)
    (matchesPred : Nat → EventObject → Bool) : Int :=
  let (lo, hi) := st.turnEventRange st.turnNumber
  let hi' := min hi st.events.size
  let matchIds : Array ObjectId := Id.run do
    let mut ms : Array ObjectId := #[]
    if let some sid := env.sourceId then
      ms := pushUnique ms sid
      ms := pushUnique ms (GameEvent.stackSpellIdOf st.events sid)
    if let some prop := st.proposedSpell then
      ms := pushUnique ms prop.spellId
    return ms
  let count : Nat := Id.run do
    let mut n := 0
    for h : i in [lo:hi'] do
      let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
      if e.turn == st.turnNumber then
        match e.change with
        | .rules (.zone (.moved before _ .battlefield _ .sacrifice actor? _ _)) =>
          let actorOk :=
            match actor? with
            | some p => pids.contains p
            | none => before.controller.any pids.contains
          let isOwnCostPaid :=
            excludeCostPaid &&
              (match e.cause? with
               | some (.costPayment _ _ (some forObj)) => matchIds.contains forObj
               | _ => false) ||
              (excludeCostPaid && before.id.any env.costPaidObjects.contains)
          if actorOk && !isOwnCostPaid && matchesPred i before then
            n := n + 1
        | _ => pure ()
    return n
  Int.ofNat count

@[noinline] private def evalObjectKindPredWith (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (st : Game) (v : ObjectView) (k : ObjectCategory) : Bool :=
  match k with
  | .card => viewIsCard st v
  | .permanentCard => viewIsPermanentCard st v
  | .spell => viewIsSpell st v
  | .modalSpell => viewIsModalSpell st v
  | .singleTargetSpell =>
    viewIsSpell st v &&
      match v.id? with
      | some oid =>
        match st.stack.find? (·.objectId == oid) with
        | some entry => entry.targets.size == 1
        | none =>
          match GameEvent.lastKnownTargetsOf? st.events oid with
          | some ts => ts.size == 1
          | none => false
      | none => false
  | .noAbilities =>
    match v with
    | .live o =>
      match ops.hasNoAbilities? with
      | some f => f st o
      | none =>
        let bc := st.baseCard o
        Game.isFaceDownMasked o ||
          (bc.keywords.isEmpty && bc.activatedAbilities.isEmpty &&
            bc.triggeredAbilities.isEmpty && bc.staticAbilities.isEmpty)
    | .lki eo =>
      match eo.copiable.orElse (fun _ => eo.printed) with
      | some bc =>
        bc.keywords.isEmpty && bc.activatedAbilities.isEmpty &&
          bc.triggeredAbilities.isEmpty && bc.staticAbilities.isEmpty
      | none => false
  | .hasManaAbility =>
    match v with
    | .live o =>
      match ops.hasManaAbility? with
      | some f => f st o
      | none =>
        (st.baseCard o).allActivatedAbilities.any (·.isManaAbility) ||
          (o.isOnBattlefield && (st.subtypes o).any (fun s => s.basicLandManaColor?.isSome))
    | .lki eo =>
      match eo.copiable.orElse (fun _ => eo.printed) with
      | some bc => bc.allActivatedAbilities.any (·.isManaAbility)
      | none => false
  | .ofChosenCardType =>
    match (sourceViewWith? ops g env).bind viewChosenCardType? with
    | some ct => (viewTypes st v).contains ct
    | none => false

mutual

/-- Evaluate `PlayerPred` on a specific player `p` under `ops`. -/
def evalPlayerPredWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (p : PlayerId) (pred : PlayerPred) (allowLost : Bool := false) : Bool :=
  let st := boardState g env
  if !allowLost && !st.stillInGame p then false
  else
    let pl := st.player p
    match pred with
    | .any => true
    | .all ps => ps.attach.all (fun ⟨p', _⟩ => evalPlayerPredWith ops g env p p' allowLost)
    | .anyOf ps => ps.attach.any (fun ⟨p', _⟩ => evalPlayerPredWith ops g env p p' allowLost)
    | .not inner => !evalPlayerPredWith ops g env p inner allowLost
    | .hasDesignation .citysBlessing => pl.citysBlessing
    | .hasDesignation .enduringStory => pl.enduringStory
    | .isMonarch => pl.isMonarch
    | .isActivePlayer => st.activePlayer == p
    | .isDefendingPlayer => (evalDefendingPlayer ops g env).contains p
    | .metric m op rhs =>
      op.eval (evalPlayerMetricSingleWith ops g env m p) (evalValueWith ops g env rhs)
    | .controls filter minCount =>
      have _ : sizeOf filter.toExpr = sizeOf filter := objectFilter_toExpr_sizeOf filter
      let need := evalValueWith ops g env minCount
      let subEnv := { env with controller := p }
      let controlled := (evalObjectsWith ops g subEnv filter.toExpr).filter fun v =>
        viewController? st v == some p
      Int.ofNat controlled.size ≥ need
    | .isSeat idx => p.idx == idx
    | .thatPlayer =>
      match env.triggerPlayers.find? (·.1 == .actor) with
      | some (_, tp) => p == tp
      | none => true
    | .matchesExpr who => (evalPlayerWith ops g env who).contains p
    | .controlsMoreThan other pred =>
      let countFor (q : PlayerId) : Nat :=
        let subEnv := { env with controller := q }
        let objs := evalInZonesWith ops g subEnv #[.battlefield] false (st.players.map (·.id)) pred
          (fun v =>
            match viewController? st v with
            | some ctrl =>
              let allowL := match v with | .lki _ => true | .live _ => false
              (allowL || st.stillInGame ctrl) && ctrl == q
            | none => false)
        objs.size
      let myCnt := countFor p
      let others := evalPlayerWith ops g env other
      !others.isEmpty && others.all fun q => myCnt > countFor q
termination_by 3 * sizeOf pred + 1

/-- Whether living player `p` (or a departed player when `allowLost` is set for
LKI permanent queries) satisfies `pf` under `(ops, env)`. -/
def matchesPlayerFilterWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pf : PlayerFilter) (p : PlayerId) (allowLost : Bool := false) : Bool :=
  let st := boardState g env
  match pf with
  | { relation := rel, pred := ppred } =>
    (allowLost || st.stillInGame p) &&
      matchesPlayerRelation st env rel p allowLost &&
      evalPlayerPredWith ops g env p ppred allowLost
termination_by 3 * sizeOf pf

/-- Evaluate a `PlayerFilter` to living players in APNAP turn order (CR 101.4 / 800.4). -/
def evalPlayerFilterWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pf : PlayerFilter) : Array PlayerId :=
  let st := boardState g env
  match pf with
  | { relation := rel, pred := ppred } =>
    let ordered := st.playersInOrderFrom st.activePlayer (fun pl => st.stillInGame pl.id)
    ordered.filter fun p =>
      matchesPlayerRelation st env rel p && evalPlayerPredWith ops g env p ppred
termination_by 3 * sizeOf pf

/-- Evaluate a `PlayerExpr` to zero, one, or more `PlayerId`s under `ops`. -/
def evalPlayerWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : PlayerExpr) : Array PlayerId :=
  let st := boardState g env
  match expr with
  | .you => if st.stillInGame env.controller then #[env.controller] else #[]
  | .activePlayer => if st.stillInGame st.activePlayer then #[st.activePlayer] else #[]
  | .defendingPlayer => evalDefendingPlayer ops g env
  | .monarch =>
    let ordered := st.playersInOrderFrom st.activePlayer (fun pl => st.stillInGame pl.id)
    ordered.filter fun p => (st.player p).isMonarch
  | .target slot =>
    (env.targetSlots[slot]?.getD #[]).filterMap fun
      | .player p => if st.stillInGame p then some p else none
      | .permanent _ | .card _ => none
  | .controllerOf obj =>
    (evalObjectsWith ops g env obj).foldl (fun acc v =>
      match viewController? st v with
      | some p => pushUnique acc p
      | none => acc) #[]
  | .ownerOf obj =>
    (evalObjectsWith ops g env obj).foldl (fun acc v => pushUnique acc v.owner) #[]
  | .triggerPlayer role =>
    let found := env.triggerPlayers.foldl (fun acc (r, p) =>
      if r == role then pushUnique acc p else acc) #[]
    if !found.isEmpty then found
    else
      match role with
      | .controllerOfSubject =>
        (resolveRefViewsWith ops g env .triggerSubject).foldl (fun acc v =>
          match viewController? st v with
          | some p => pushUnique acc p
          | none => acc) #[]
      | .ownerOfSubject =>
        (resolveRefViewsWith ops g env .triggerSubject).foldl (fun acc v => pushUnique acc v.owner) #[]
      | .giftOpponent =>
        match env.sourceId.bind (GameEvent.giftPromisedTo? st.events) with
        | some p => if st.stillInGame p then #[p] else #[]
        | none =>
          match st.proposedSpell.bind (·.giftTo) with
          | some p => if st.stillInGame p then #[p] else #[]
          | none => #[]
      | .assistingPlayer =>
        let subjId? := env.triggerSubjectId.orElse (fun _ => env.sourceId)
        match subjId?.bind (fun oid => manaSpentByAnotherPlayer? st.events oid) with
        | some p => if st.stillInGame p then #[p] else #[]
        | none => #[]
      | _ => #[]
  | .stepPlayers v =>
    (env.stepOutcome? v).map (·.players) |>.getD #[]
  | .stepSecondaryPlayers v =>
    (env.stepOutcome? v).map (·.secondaryPlayers) |>.getD #[]
  | .matching rel pred =>
    let ordered := st.playersInOrderFrom st.activePlayer (fun pl => st.stillInGame pl.id)
    ordered.filter fun p =>
      matchesPlayerRelation st env rel p && evalPlayerPredWith ops g env p pred
  | .chosenBy _ _ filter =>
    let legal := evalPlayerFilterWith ops g env filter
    env.chosenPlayers.filter legal.contains
  | .randomPlayer filter =>
    let legal := evalPlayerFilterWith ops g env filter
    if ops.allRandomPlayers then legal
    else if hne : 0 < legal.size then
      let chosen := env.chosenPlayers.filter legal.contains
      if !chosen.isEmpty then chosen
      else #[legal[st.events.size % legal.size]'(Nat.mod_lt st.events.size hne)]
    else #[]
  | .enchantedPlayer =>
    match (sourceViewWith? ops g env).bind viewAttachedToPlayer? with
    | some p => if st.stillInGame p then #[p] else #[]
    | none => #[]
termination_by 3 * sizeOf expr + 1

/-- Evaluate a `CombatRolePred` against `v` (CR 506 / 508 / 509). -/
private def evalCombatRoleWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (role : CombatRolePred) : Bool :=
  let st := boardState g env
  match v with
  | .live o =>
    let isAtk := o.status.attacking || o.lkiLayer6.any (·.attacking)
    match role with
    | .attacking => isAtk
    | .attackingPlayer who =>
      if !isAtk then false
      else
        let ps := evalPlayerWith ops g env who
        match o.status.attackingTarget with
        | some (.player p) => ps.contains p
        | _ => false
    | .attackingAlone =>
      if o.isLkiSnapshot then (o.lkiLayer6.map (·.attackingAlone)).getD false
      else
        isAtk &&
          (st.battlefield.filter (fun x => x.status.attacking)).size == 1
    | .blocking => !o.status.blocking.isEmpty
    | .blockingObject atkExpr =>
      let atkIds := (evalObjectsWith ops g env atkExpr).filterMap ObjectView.id?
      o.status.blocking.any atkIds.contains
    | .blocked => isAtk && o.status.blocked
    | .unblocked => isAtk && !o.status.blocked
  | .lki eo =>
    match role with
    | .attacking => eo.attacking
    | .attackingPlayer who =>
      if !eo.attacking then false
      else
        let ps := evalPlayerWith ops g env who
        match eo.attackingTarget with
        | some (.player p) => ps.contains p
        | _ => false
    | .attackingAlone => eo.attackingAlone
    | .blocking => eo.blocking
    | .blockingObject atkExpr =>
      let atkIds := (evalObjectsWith ops g env atkExpr).filterMap ObjectView.id?
      eo.blockingIds.any atkIds.contains
    | .blocked => eo.attacking && eo.blocked
    | .unblocked => eo.attacking && !eo.blocked
termination_by 3 * sizeOf role

def buildHoistedPredCtx (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pred : ObjectPred) : HoistedPredCtx :=
  let res := collectHoistableRefs pred #[] #[]
  have hhosts : ∀ h ∈ res.2, sizeOf h < sizeOf pred := fun h hh =>
    (collectHoistableRefs_hosts_sizeOf_lt pred #[] #[] h hh).resolve_left (by simp)
  { sameAsRefs := res.1.map (fun r => (r, resolveRefIdsWith ops g env r))
    attachedHostIds := res.2.attach.map (fun ⟨h, hh⟩ =>
      have _ : sizeOf h < sizeOf pred := hhosts h hh
      (h, (evalObjectsWith ops g env h).filterMap ObjectView.id?)) }
termination_by 3 * sizeOf pred

@[noinline] private def evalObjectRelationPredWith (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (st : Game) (v : ObjectView) (pred : ObjectPred)
    (hoist : HoistedPredCtx) : Bool :=
  match pred with
  | .attachedTo hostExpr =>
    let hostIds :=
      match hoist.attachedHostIds.find? (·.1 == hostExpr) with
      | some (_, cached) => cached
      | none => (evalObjectsWith ops g env hostExpr).filterMap ObjectView.id?
    match viewAttachedTo? v with
    | some hid => hostIds.contains hid
    | none =>
      match v with
      | .live o =>
        if !o.isLkiSnapshot || o.id == noSourceSentinelId then false
        else
          hostIds.any fun hid =>
            !(st.findObject? hid).any (·.isOnBattlefield) &&
              (st.departedOrPhasedOutAttachments? hid).any (fun atts =>
                atts.any (·.id == some o.id))
      | .lki eo =>
        match eo.id with
        | none => false
        | some attId =>
          hostIds.any fun hid =>
            !(st.findObject? hid).any (·.isOnBattlefield) &&
              (st.departedOrPhasedOutAttachments? hid).any (fun atts =>
                atts.any (·.id == some attId))
  | .attachedToPlayer pf =>
    match viewAttachedToPlayer? v with
    | some p => matchesPlayerFilterWith ops g env pf p
    | none => false
  | .hasAttachment { zones := { zones := attZones, owner := attOwner }, pred := attPred } =>
    let attFilter : ObjectFilter := { zones := { zones := attZones, owner := attOwner }, pred := attPred }
    have _ : sizeOf ({ zones := { zones := attZones, owner := attOwner }, pred := attPred } : ObjectFilter).toExpr <
        1 + (1 + (1 + sizeOf attZones + sizeOf attOwner) + sizeOf attPred) := by
      rw [objectFilter_toExpr_sizeOf]; simp +arith
    match v.id? with
    | none => false
    | some oid =>
      if (evalObjectsWith ops g env attFilter.toExpr).any (fun att => viewAttachedTo? att == some oid) then
        true
      else if (st.findObject? oid).any (·.isOnBattlefield) then
        false
      else if !attZones.contains .battlefield then
        false
      else
        match st.departedOrPhasedOutAttachments? oid with
        | none => false
        | some atts =>
          match attOwner with
          | .any =>
            atts.any fun att =>
              ops.ok (Game.lkiEventObjectAsGameObject att) &&
                evalObjectPredWith ops g env (.lki att) attPred
          | .matching pf =>
            let owners := evalPlayerFilterWith ops g env pf
            atts.any fun att =>
              ops.ok (Game.lkiEventObjectAsGameObject att) &&
                owners.contains att.owner &&
                evalObjectPredWith ops g env (.lki att) attPred
          | .ofPlayer pe =>
            let owners := evalPlayerWith ops g env pe
            atts.any fun att =>
              ops.ok (Game.lkiEventObjectAsGameObject att) &&
                owners.contains att.owner &&
                evalObjectPredWith ops g env (.lki att) attPred
  | .targets tgtExpr =>
    match v.id? with
    | none => false
    | some oid =>
      let tgts? : Option (Array Target) :=
        match st.stack.find? (·.objectId == oid) with
        | some entry => some entry.targets
        | none =>
          if oid == noSourceSentinelId then none
          else GameEvent.lastKnownTargetsOf? st.events oid
      match tgts? with
      | none => false
      | some tgts =>
        match tgtExpr with
        | .object oe =>
          let ids := (evalObjectsWith ops g env oe).filterMap ObjectView.id?
          tgts.any fun
            | .permanent id | .card id => ids.contains id
            | .player _ => false
        | .player pe =>
          let pids := evalPlayerWith ops g env pe
          tgts.any fun
            | .player p => pids.contains p
            | .permanent _ | .card _ => false
        | .either oe pe =>
          let ids := (evalObjectsWith ops g env oe).filterMap ObjectView.id?
          (tgts.any fun
            | .permanent id | .card id => ids.contains id
            | .player _ => false) ||
          (let pids := evalPlayerWith ops g env pe
           tgts.any fun
            | .player p => pids.contains p
            | .permanent _ | .card _ => false)
  | .shares ch withExpr =>
    let others := evalObjectsWith ops g env withExpr
    if others.isEmpty then false
    else
      match ch with
      | .color =>
        let myCols := viewColorsWith ops st v
        others.any fun other =>
          let oCols := viewColorsWith ops st other
          Color.all.any fun c => myCols.contains c && oCols.contains c
      | .cardType =>
        let myTypes := viewTypes st v
        others.any fun other =>
          let oTypes := viewTypes st other
          myTypes.any oTypes.contains
      | .creatureType =>
        let mySubs := viewSubtypes st v
        others.any fun other =>
          let oSubs := viewSubtypes st other
          mySubs.any fun s => s.isCreatureType && oSubs.contains s
      | .subtype =>
        let mySubs := viewSubtypes st v
        others.any fun other =>
          let oSubs := viewSubtypes st other
          mySubs.any oSubs.contains
      | .name =>
        -- CR 201.2a: nameless face-down permanents have no name and never share a name.
        let myName := viewName st v
        !myName.isEmpty && others.any fun other => viewName st other == myName
  | _ => false
termination_by 3 * sizeOf pred

@[noinline] private def evalObjectHistoryPredWith (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (st : Game) (v : ObjectView) (hp : ObjectHistoryPred) : Bool :=
  match hp with
  | .enteredThisTurn =>
    match v.id? with
    | some oid =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.objectEntered st.events st.turnNumber oid lo hi
    | none => false
  | .attackedThisTurn =>
    match v.id? with
    | some oid => st.declaredAsAttackerThisTurn oid
    | none => false
  | .dealtDamageThisTurn combatOnly rec? thisTurnOnly =>
    match v.id? with
    | none => false
    | some oid =>
      let recMatches (r : DamageRecipient) : Bool :=
        match rec? with
        | none | some .any => true
        | some (.player pf) =>
          match r with
          | .player p => matchesPlayerFilterWith ops g env pf p
          | _ => false
        | some (.object { pred := fpred, .. }) =>
          match r with
          | .permanent eo | .battle eo => evalObjectPredWith ops g env (.lki eo) fpred
          | .player _ => false
        | some (.playerOrObject pf { pred := fpred, .. }) =>
          match r with
          | .player p => matchesPlayerFilterWith ops g env pf p
          | .permanent eo | .battle eo => evalObjectPredWith ops g env (.lki eo) fpred
      if thisTurnOnly then
        let (lo, hi) := st.turnEventRange st.turnNumber
        GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
          match e.change with
          | .rules (.damage (.dealt pkts)) =>
            pkts.any fun pkt =>
              pkt.amount > 0 && pkt.source.id == some oid &&
                (!combatOnly || pkt.combat) && recMatches pkt.recipient
          | _ => false) lo hi
      else
        st.events.foldl (fun dealt e =>
          match e.change with
          | .rules (.zone (.moved _ after _ .battlefield ..)) =>
            if after.id == some oid then false else dealt
          | .rules (.zone (.created obj _)) =>
            if obj.zone == .battlefield && obj.id == some oid then false else dealt
          | .rules (.damage (.dealt pkts)) =>
            dealt || pkts.any fun pkt =>
              pkt.amount > 0 && pkt.source.id == some oid &&
                (!combatOnly || pkt.combat) && recMatches pkt.recipient
          | _ => dealt) false
  | .wasDealtDamageThisTurn =>
    let liveDamaged :=
      match v with
      | .live o => !o.isLkiSnapshot && o.status.damage > 0
      | .lki _ => false
    liveDamaged ||
      match v.id? with
      | none => false
      | some oid =>
        let (lo, hi) := st.turnEventRange st.turnNumber
        GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
          match e.change with
          | .rules (.damage (.dealt pkts)) =>
            pkts.any fun pkt =>
              pkt.amount > 0 &&
                match pkt.recipient with
                | .permanent eo | .battle eo => eo.id == some oid
                | .player _ => false
          | _ => false) lo hi
  | .wasDealtDamageByThisThisTurn =>
    match v.id?, (ops.sourceObj?.map (·.id)).orElse (fun _ => env.sourceId) with
    | some oid, some srcId =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.wasDealtDamageByThisTurn st.events st.turnNumber srcId oid lo hi
    | _, _ => false
  | .receivedCounterThisTurn kind? byPlayer? =>
    match v.id? with
    | none => false
    | some oid =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
        e.countersPutInEvent.any fun (eo, kind, n, actor?) =>
          eo.id == some oid && n > 0 &&
            (match kind? with | none => true | some k => kind == k) &&
            (match byPlayer? with
             | none => true
             | some pf =>
               match actor? with
               | some p => matchesPlayerFilterWith ops g env pf p
               | none =>
                 match eo.controller with
                 | some c => matchesPlayerFilterWith ops g env pf c
                 | none => true)) lo hi
  | .putIntoGraveyardFromBattlefieldThisTurn =>
    match v.id? with
    | none => false
    | some oid =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
        match e.change with
        | .rules (.zone (.moved _ after .battlefield (.graveyard _) _ _ _ _)) =>
          after.id == some oid
        | _ => false) lo hi
  | .putIntoGraveyardFromAnywhereThisTurn =>
    match v.id? with
    | none => false
    | some oid =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
        match e.change with
        | .rules (.zone (.moved _ after fromZ (.graveyard _) _ _ _ _)) =>
          after.id == some oid &&
            (match fromZ with | .graveyard _ => false | _ => true)
        | _ => false) lo hi
  | .putIntoGraveyardFromLibraryThisTurn =>
    match v.id? with
    | none => false
    | some oid =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
        match e.change with
        | .rules (.zone (.moved _ after (.library _) (.graveyard _) _ _ _ _)) =>
          after.id == some oid
        | _ => false) lo hi
  | .enteredFrom zk yourZone =>
    match v.id? with
    | none => false
    | some oid =>
      let owner? := if yourZone then some env.controller else none
      st.events.any fun e =>
        match e.change with
        | .rules (.zone (.moved _ after fromZ .battlefield _ _ _ _)) =>
          after.id == some oid && zoneMatchesKindAndOwner fromZ zk owner?
        | _ => false
  | .drawnThisTurn =>
    match v.id? with
    | none => false
    | some oid =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
        match e.change with
        | .rules (.zone (.moved _ after (.library _) (.hand _) (.draw _ _) _ _ _)) =>
          after.id == some oid
        | _ => false) lo hi
termination_by 3 * sizeOf hp + 2

/-- Evaluate `ObjectPred` on an `ObjectView` (live or LKI) under `ops`. -/
def evalObjectPredWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (pred : ObjectPred) (hoist : HoistedPredCtx := {}) : Bool :=
  let st := boardState g env
  match hpred : pred with
  | .all ps => ps.attach.all (fun ⟨q, _⟩ => evalObjectPredWith ops g env v q hoist)
  | .any ps => ps.attach.any (fun ⟨q, _⟩ => evalObjectPredWith ops g env v q hoist)
  | .not inner => !evalObjectPredWith ops g env v inner hoist
  | .hasType t => (viewTypes st v).contains t
  | .hasSupertype s => (viewSupertypes st v).contains s
  | .hasSubtype (.literal sub) => viewHasSubtype st v sub
  | .hasSubtype .chosenOnSource =>
    match (sourceViewWith? ops g env).bind viewChosenSubtype? with
    | some sub => viewHasSubtype st v sub
    | none => false
  | .hasSubtype (.fromStep sv) =>
    match (env.stepOutcome? sv).bind (·.chosenSubtype?) with
    | some sub => viewHasSubtype st v sub
    | none => false
  | .hasColor (.literal c) => (viewColorsWith ops st v).contains c
  | .hasColor .chosenOnSource =>
    match (sourceViewWith? ops g env).bind viewChosenColor? with
    | some c => (viewColorsWith ops st v).contains c
    | none => false
  | .hasColor (.fromStep sv) =>
    match (env.stepOutcome? sv).bind (·.chosenColor?) with
    | some c => (viewColorsWith ops st v).contains c
    | none => false
  | .hasColor .commanderIdentity =>
    let pl := st.player env.controller
    if !pl.hasCommander then false
    else
      let cols := viewColorsWith ops st v
      Color.all.any fun c => pl.commanderColorIdentity.contains c && cols.contains c
  | .colorCount op n => op.eval (Int.ofNat (viewColorsWith ops st v).count) (Int.ofNat n)
  | .named (.literal nm) => viewName st v == nm
  | .named .chosenOnSource =>
    match (sourceViewWith? ops g env).bind viewChosenName? with
    | some nm => viewName st v == nm
    | none => false
  | .hasKeyword kw => viewHasKeywordWith ops st v kw
  | .stat kind op rhs =>
    match viewStatWith? ops st v kind with
    | some lhs => op.eval lhs (evalValueWith ops g env rhs)
    | none => false
  | .statParity kind parity =>
    match viewStatWith? ops st v kind with
    | none => false
    | some val =>
      let isOdd := val.natAbs % 2 == 1
      match parity with
      | .odd => isOdd
      | .even => !isOdd
      | .chosenOnSource =>
        match (sourceViewWith? ops g env).bind viewChosenOdd? with
        | some wantOdd => isOdd == wantOdd
        | none => false
      | .fromStep sv =>
        match (env.stepOutcome? sv).bind (·.chosenParity?) with
        | some wantOdd => isOdd == wantOdd
        | none => false
  | .isToken want => viewIsToken v == want
  | .isFaceDown want => viewIsFaceDown v == want
  | .isCopy want => viewIsCopy st v == want
  | .isCommander => viewIsCommander v
  | .isKind k => evalObjectKindPredWith ops g env st v k
  | .tapped want => viewTapped v == want
  | .phasedOut want => viewPhasedOut v == want
  | .combatRole role => evalCombatRoleWith ops g env v role
  | .hasDesignation tag => viewHasDesignation st v tag
  | .counterCount k? op rhs =>
    op.eval (Int.ofNat (viewCounterCount v k?)) (evalValueWith ops g env rhs)
  | .sameAs ref =>
    match v.id? with
    | some oid =>
      let ids :=
        match hoist.sameAsRefs.find? (·.1 == ref) with
        | some (_, cached) => cached
        | none => resolveRefIdsWith ops g env ref
      ids.contains oid
    | none => false
  | .otherThan ref =>
    match v.id? with
    | some oid =>
      let ids :=
        match hoist.sameAsRefs.find? (·.1 == ref) with
        | some (_, cached) => cached
        | none => resolveRefIdsWith ops g env ref
      !ids.contains oid
    | none => true
  | .controlledBy pf =>
    match viewController? st v with
    | some ctrl =>
      let allowLost := match v with | .lki _ => true | .live _ => false
      matchesPlayerFilterWith ops g env pf ctrl (allowLost := allowLost)
    | none => false
  | .ownedBy pf =>
    let allowLost := match v with | .lki _ => true | .live _ => false
    matchesPlayerFilterWith ops g env pf v.owner (allowLost := allowLost)
  | .attachedTo _ | .attachedToPlayer _ | .hasAttachment _ | .targets _ | .shares _ _ =>
    have _ := congrArg sizeOf hpred
    evalObjectRelationPredWith ops g env st v pred hoist
  | .wasCast =>
    match v.id? with
    | some oid => GameEvent.wasCast st.events oid (viewIsCopy st v)
    | none => false
  | .castFrom zk =>
    match v.id? with
    | some oid => objectCastFrom st.events oid zk (viewIsCopy st v)
    | none => false
  | .history hp => evalObjectHistoryPredWith ops g env st v hp
  | .chosenAnchorIs anchor =>
    viewChosenAnchor? v == some anchor
termination_by 3 * sizeOf pred + 1

private def evalInZonesWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (zones : Array ZoneKind) (restrictOwner : Bool) (owners : Array PlayerId)
    (pred : ObjectPred) (extraFilter : ObjectView → Bool) : Array ObjectView :=
  let st := boardState g env
  let allowPhased := predMentionsPhasedOut pred
  let attHostExprs :=
    if !allowPhased && zones.contains .battlefield then attachedToHostExprs pred else #[]
  have hattHost : ∀ h ∈ attHostExprs, sizeOf h < sizeOf pred := by
    intro h hh
    unfold attHostExprs at hh
    split at hh
    · exact attachedToHostExprs_sizeOf_lt pred h hh
    · simp at hh
  let preHoist? : Option HoistedPredCtx :=
    if !attHostExprs.isEmpty then some (buildHoistedPredCtx ops g env pred) else none
  let (lkiAtts, lkiAttIds) : Array EventObject × Array ObjectId :=
    if attHostExprs.isEmpty then (#[], #[])
    else
      let hostIds : Array ObjectId :=
        attHostExprs.attach.foldl (fun acc ⟨hostExpr, hmem⟩ =>
          have _ : sizeOf hostExpr < sizeOf pred := hattHost hostExpr hmem
          let hids :=
            match preHoist?.bind (fun h => h.attachedHostIds.find? (·.1 == hostExpr)) with
            | some (_, cached) => cached
            | none => (evalObjectsWith ops g env hostExpr).filterMap ObjectView.id?
          acc ++ hids) #[]
      collectLkiAttachmentsForHosts ops st restrictOwner owners hostIds
  let (candidates, hasLki) :=
    collectInZonesCandidates ops st env zones restrictOwner owners allowPhased lkiAtts lkiAttIds
  if candidates.isEmpty then #[]
  else
    let hoist : HoistedPredCtx :=
      match preHoist? with
      | some h => h
      | none =>
        if candidates.size >= 2 && predHasHoistableRefs pred then
          buildHoistedPredCtx ops g env pred
        else {}
    let filtered := candidates.filter (fun v => evalObjectPredWith ops g env v pred hoist && extraFilter v)
    if !hasLki && zones.size == 1 && (!restrictOwner || owners.size ≤ 1) then filtered
    else dedupViews filtered
termination_by 3 * sizeOf pred + 2

/-- Evaluate an `ObjectExpr` to an ordered array of `ObjectView`s (live or LKI) under `ops`. -/
def evalObjectsWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : ObjectExpr) : Array ObjectView :=
  let st := boardState g env
  match expr with
  | .this => resolveRefViewsWith ops g env .this
  | .target slot => resolveRefViewsWith ops g env (.target slot)
  | .attachedHost => resolveRefViewsWith ops g env .attachedHost
  | .triggerSubject => resolveRefViewsWith ops g env .triggerSubject
  | .stepObjects v => resolveRefViewsWith ops g env (.stepVar v)
  | .inZones { zones := zks, owner := .any } pred =>
    evalInZonesWith ops g env zks false (st.players.map (·.id)) pred (fun _ => true)
  | .inZones { zones := zks, owner := .matching pf } pred =>
    evalInZonesWith ops g env zks true (evalPlayerFilterWith ops g env pf) pred (fun _ => true)
  | .inZones { zones := zks, owner := .ofPlayer pe } pred =>
    evalInZonesWith ops g env zks true (evalPlayerWith ops g env pe) pred (fun _ => true)
  | .topOfLibrary ownerExpr countExpr =>
    let n := (evalValueWith ops g env countExpr).toNat
    if n == 0 then #[]
    else collectTopOfLibrary st (evalPlayerWith ops g env ownerExpr) n
  | .extremum dir metric amongExpr =>
    let pairs := (evalObjectsWith ops g env amongExpr).filterMap fun v =>
      (viewStatWith? ops st v metric).map (v, ·)
    match pairs[0]? with
    | none => #[]
    | some (_, firstVal) =>
      let best := pairs.foldl (fun acc (_, x) =>
        match dir with
        | .max => Max.max acc x
        | .min => Min.min acc x) firstVal
      (pairs.filter (·.2 == best)).map Prod.fst
  | .union es =>
    dedupViews (es.attach.foldl (fun acc ⟨e, _⟩ => acc ++ evalObjectsWith ops g env e) #[])
  | .diff lhs rhs =>
    let rIds := (evalObjectsWith ops g env rhs).filterMap ObjectView.id?
    (evalObjectsWith ops g env lhs).filter fun v =>
      match v.id? with
      | some oid => !rIds.contains oid
      | none => true
  | .allTargets =>
    dedupViews (env.targetSlots.foldl (fun acc slot =>
      slot.foldl (fun a t =>
        match t with
        | .permanent oid | .card oid =>
          match resolveObjectView? g env oid with
          | some v => a.push v
          | none => a
        | .player _ => a) acc) #[])
  | .linkedExile srcExpr =>
    let srcs := evalObjectsWith ops g env srcExpr
    let raw := dedupViews (srcs.foldl (fun acc sv =>
      match sv.id? with
      | none => acc
      | some sid =>
        (st.allLinkedExilesOf sid).foldl (fun a eid =>
          match st.findObject? eid with
          | some eo => if eo.zone == .exile then a.push (.live eo) else a
          | none => a) acc) #[])
    if !raw.isEmpty then raw
    else if srcExpr == .this then
      match env.stepOutcome? ⟨0⟩ with
      | some out =>
        dedupViews (out.objects.foldl (fun a eid =>
          match st.findObject? eid with
          | some eo => if eo.zone == .exile then a.push (.live eo) else a
          | none => a) #[])
      | none => #[]
    else #[]
  | .linkedObjects srcExpr =>
    let srcs := evalObjectsWith ops g env srcExpr
    dedupViews (srcs.foldl (fun acc sv =>
      match sv.id? with
      | none => acc
      | some sid =>
        (st.allLinkedObjectsOf sid).foldl (fun a lid =>
          match st.findObject? lid with
          | some lo => if lo.isOnBattlefield then a.push (.live lo) else a
          | none => a) acc) #[])
  | .costPaidObjects => evalCostPaidObjects ops g st env
  | .targetsOf stackObj =>
    let objs := evalObjectsWith ops g env stackObj
    dedupViews (objs.foldl (fun acc sv =>
      match sv.id? with
      | none => acc
      | some oid =>
        let tgts : Array Target :=
          match st.stack.find? (·.objectId == oid) with
          | some entry => entry.targets
          | none =>
            if oid == noSourceSentinelId then #[]
            else (GameEvent.lastKnownTargetsOf? st.events oid).getD #[]
        tgts.foldl (fun a t =>
          match t with
          | .permanent tid | .card tid =>
            match resolveObjectView? g env tid with
            | some v => a.push v
            | none => a
          | .player _ => a) acc) #[])
  | .filter inner pred =>
    let xs := evalObjectsWith ops g env inner
    if xs.isEmpty then #[]
    else
      let hoist :=
        if xs.size >= 2 && predHasHoistableRefs pred then buildHoistedPredCtx ops g env pred
        else {}
      xs.filter (fun v => evalObjectPredWith ops g env v pred hoist)
termination_by 3 * sizeOf expr + 1

/-- Evaluate a `ValueExpr` to an `Int` under `ops` (CR 107.1–2 / 608.2h). -/
def evalValueWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : ValueExpr) : Int :=
  let st := boardState g env
  match expr with
  | .const n => n
  | .chosenX =>
    if ops.lazyChosenX then
      match ops.sourceObj? with
      | some src =>
        if src.isLkiSnapshot then Int.ofNat (src.chosenX.getD 0)
        else Int.ofNat ((src.chosenX.orElse (fun _ => GameEvent.chosenXOf? st.events src.id)).getD 0)
      | none => Int.ofNat env.chosenX
    else Int.ofNat env.chosenX
  | .chosenNumberOnSource =>
    ((resolveRefViewsWith ops g env .this)[0]?.bind viewChosenNumber?).getD 0
  | .eventAmount => env.eventAmount
  | .targetCount =>
    Int.ofNat (env.targetSlots.foldl (fun acc slot => acc + slot.size) 0)
  | .objectStat kind objExpr =>
    match (evalObjectsWith ops g env objExpr)[0]? with
    | some v => (viewStatWith? ops st v kind).getD 0
    | none => 0
  | .counterCount kind? objExpr =>
    match (evalObjectsWith ops g env objExpr)[0]? with
    | some v => Int.ofNat (viewCounterCount v kind?)
    | none => 0
  | .aggregate op metric objsExpr =>
    let views := evalObjectsWith ops g env objsExpr
    match op, metric with
    | .count, _ => Int.ofNat views.size
    | .countDistinct, .name =>
      let uniq := views.foldl (fun acc v =>
        let nm := viewName st v
        if nm.isEmpty || acc.contains nm then acc else acc.push nm) (#[] : Array String)
      Int.ofNat uniq.size
    | _, _ =>
      let vals : Array Int := views.filterMap fun v =>
        match metric with
        | .one => some 1
        | .name => if (viewName st v).isEmpty then none else some 1
        | .stat sk => viewStatWith? ops st v sk
        | .counterCount k? => some (Int.ofNat (viewCounterCount v k?))
        | .colorCount => some (Int.ofNat (viewColorsWith ops st v).count)
      match op with
      | .sum => vals.foldl (· + ·) 0
      | .max =>
        match vals[0]? with
        | none => 0
        | some v0 => vals.foldl Max.max v0
      | .min =>
        match vals[0]? with
        | none => 0
        | some v0 => vals.foldl Min.min v0
      | .countDistinct =>
        let uniq := vals.foldl pushUnique #[]
        Int.ofNat uniq.size
      | .count => Int.ofNat views.size
  | .basicLandTypeCount objsExpr =>
    let views := evalObjectsWith ops g env objsExpr
    let basics : Array CardSubtype := #[.plains, .island, .swamp, .mountain, .forest]
    Int.ofNat (basics.filter (fun b => views.any fun v => viewHasSubtype st v b)).size
  | .cardTypeCount objsExpr =>
    let views := evalObjectsWith ops g env objsExpr
    let seen := views.foldl (fun acc v =>
      (viewTypes st v).foldl pushUnique acc) #[]
    Int.ofNat seen.size
  | .subtypeCount cat objsExpr =>
    let views := evalObjectsWith ops g env objsExpr
    let seen := views.foldl (fun acc v =>
      (viewSubtypes st v).foldl (fun a sub =>
        if cat.matchesSubtype sub then pushUnique a sub else a) acc) #[]
    Int.ofNat seen.size
  | .colorCountAmong objsExpr =>
    let views := evalObjectsWith ops g env objsExpr
    let mask := views.foldl (fun acc v => ColorSet.union acc (viewColorsWith ops st v)) ColorSet.empty
    Int.ofNat mask.count
  | .playerMetric m whoExpr =>
    (evalPlayerWith ops g env whoExpr).foldl (fun acc p => acc + evalPlayerMetricSingleWith ops g env m p) 0
  | .maxControlled who pred =>
    let ps := evalPlayerFilterWith ops g env who
    if ps.isEmpty then 0
    else
      let allowPhased := predMentionsPhasedOut pred
      let bf := if allowPhased then st.zoneObjects .battlefield else st.battlefield
      if bf.isEmpty then 0
      else
        let hoist :=
          if bf.size >= 2 && predHasHoistableRefs pred then buildHoistedPredCtx ops g env pred
          else {}
        countMaxControlledByPlayer ops st ps bf (fun o =>
          evalObjectPredWith ops g env (.live o) pred hoist)
  | .manaSymbols cols objsExpr =>
    let views := evalObjectsWith ops g env objsExpr
    let total : Nat := views.foldl (fun acc v =>
      let mc := viewManaCost st v
      acc + mc.symbolsIncludingColors cols) 0
    Int.ofNat total
  | .manaSpent objsExpr distinctColors =>
    let oid? :=
      ((evalObjectsWith ops g env objsExpr)[0]?.bind ObjectView.id?).orElse fun _ =>
        match objsExpr with
        | .triggerSubject => env.triggerSubjectId
        | .this => env.sourceId
        | _ => none
    match oid? with
    | some oid =>
      let units := manaUnitsSpentOn st.events oid
      if distinctColors then
        let cols := units.foldl (fun acc u =>
          match u.mana with
          | .colored c => pushUnique acc c
          | .colorless => acc) #[]
        Int.ofNat cols.size
      else
        Int.ofNat units.size
    | none => 0
  | .castCount kind objsExpr =>
    let oid? :=
      ((evalObjectsWith ops g env objsExpr)[0]?.bind ObjectView.id?).orElse fun _ =>
        match objsExpr with
        | .triggerSubject => env.triggerSubjectId
        | .this => env.sourceId
        | _ => none
    match oid? with
    | none => 0
    | some oid =>
      let n : Nat :=
        match kind with
        | .kicked =>
          let fromEv := GameEvent.timesKicked st.events oid
          if fromEv > 0 then fromEv
          else match st.proposedSpell with
            | some prop => if prop.spellId == oid then max prop.timesKicked (if prop.kicked then 1 else 0) else 0
            | none => 0
        | .squad =>
          let fromEv := GameEvent.timesSquad st.events oid
          if fromEv > 0 then fromEv
          else match st.proposedSpell with
            | some prop => if prop.spellId == oid then prop.timesSquad else 0
            | none => 0
        | .replicate =>
          let fromEv := GameEvent.timesReplicate st.events oid
          if fromEv > 0 then fromEv
          else match st.proposedSpell with
            | some prop => if prop.spellId == oid then prop.timesReplicate else 0
            | none => 0
        | .modesChosen =>
          match st.stack.find? (·.objectId == oid) with
          | some e =>
            let cnt := e.chosenMode.toArray.size + e.extraModes.size
            if cnt > 0 then cnt else GameEvent.modesChosenCount st.events oid
          | none => GameEvent.modesChosenCount st.events oid
        | .storm =>
          let (lo, hi) := st.turnEventRange st.turnNumber
          let spellId := GameEvent.stackSpellIdOf st.events oid
          GameEvent.spellsCastBefore st.events st.turnNumber (some spellId) lo hi
      Int.ofNat n
  | .stepMetric m v =>
    match env.stepOutcome? v with
    | none => 0
    | some out =>
      match m with
      | .movedCount => Int.ofNat out.movedCount
      | .maxMovedPerPlayer => Int.ofNat out.maxMovedPerPlayer
      | .createdCount => Int.ofNat out.createdCount
      | .damageDealt => Int.ofNat out.damageDealt
      | .excessDamage => Int.ofNat out.excessDamage
      | .lifeChanged => out.lifeChanged
      | .countersChanged => out.countersChanged
      | .sumPower => out.sumPower
      | .chosenNumber => out.chosenNumber
      | .dieResult => Int.ofNat out.dieResult
      | .oddCount => Int.ofNat out.oddCount
      | .evenCount => Int.ofNat out.evenCount
  | .countSacrificedThisTurn who pred excludeCostPaid =>
    let pids := evalPlayerWith ops g env who
    if pids.isEmpty then 0
    else
      countSacrificedWith st env pids excludeCostPaid (fun i before =>
        evalObjectPredWith ops g { env with eventIdx? := some i } (.lki before) pred)
  | .binary op a b => op.eval (evalValueWith ops g env a) (evalValueWith ops g env b)
termination_by 3 * sizeOf expr + 1

end


end EvalExpr
end Mtg.Engine
