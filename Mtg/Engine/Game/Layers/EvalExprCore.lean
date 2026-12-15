import Mtg.Engine.Game.Layers.EvalExprViews

/-!
# Core Mutual Pure Expression Evaluators (`Layers.EvalExprCore`)

Core `CharacteristicOps`-parameterized `mutual` player, object-predicate,
object-set, and value evaluators built over `Layers.EvalExprViews`.
Non-recursive leaf arms and post-processing helpers live in `@[noinline]`
definitions outside the well-founded `mutual` block so Lean's match compiler
does not emit wide dependent splitters across `ObjectPred`, `ObjectHistoryPred`,
`ObjectExpr`, `PlayerPred`, `PlayerExpr`, and `ValueExpr`.
-/

namespace Mtg.Engine
namespace EvalExpr

/-! ### Non-Recursive Leaf & Post-Processing Helpers (Outside `mutual`) -/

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
    | .yourTeam => p == env.controller || st.areTeammates env.controller p
    | .anyPlayer => true

/-- Three-way outcome when resolving an attacking creature's CR 508.5 defending player:
distinguishes "not an attacking creature" (eligible for board-wide fallback) from
"attacking creature with no defending player" (CR 506.4c / 800.4a: must return `#[]`). -/
private inductive AttackerDefendingResult where
  | notAttacker
  | noDefendingPlayer
  | defending (p : PlayerId)

private def isCombatBoundary : RulesEvent → Bool
  | .turn (.stepBegan .beginningOfCombat _)
  | .turn (.phaseBegan .combat)
  | .turn (.turnBegan _ _) => true
  | _ => false

/-- Find the event index where `aid` became an attacking creature in the current combat
phase at or before `beforeIdx` (`attackersDeclared` or `becameAttacking`). -/
private def findAttackStartThisCombatBefore (evs : Array GameEvent) (aid : ObjectId)
    (beforeIdx : Nat) : Option Nat :=
  let rec go (idx : Nat) (h : idx ≤ evs.size) : Option Nat :=
    match idx with
    | 0 => none
    | idx' + 1 =>
      match evs[idx']'(by omega) with
      | .rules _ e _ _ =>
        if isCombatBoundary e then none
        else
          match e with
          | .combat (.attackersDeclared _ decls) =>
            if decls.any (fun (eo, _) => eo.id == some aid) then some idx'
            else go idx' (by omega)
          | .combat (.becameAttacking eo _) =>
            if eo.id == some aid then some idx'
            else go idx' (by omega)
          | _ => go idx' (by omega)
      | .engine .. => go idx' (by omega)
  go (min beforeIdx evs.size) (Nat.min_le_right _ _)

/-- True when `id` left combat (removed from combat, phased out, or moved/ceased off the
battlefield) strictly after `afterIdx?` (the event where the attacker began attacking it)
and strictly before `beforeIdx` within the current combat phase, optionally excluding
events in the same simultaneous `BatchId`. -/
private def leftCombatInWindow (evs : Array GameEvent) (id : ObjectId)
    (afterIdx? : Option Nat) (beforeIdx : Nat) (exclBatch? : Option BatchId := none) : Bool :=
  let rec go (idx : Nat) (h : idx ≤ evs.size) : Bool :=
    match idx with
    | 0 => false
    | idx' + 1 =>
      if afterIdx?.any (fun s => idx' ≤ s) then false
      else
        match evs[idx']'(by omega) with
        | .rules _ e _ batch =>
          if isCombatBoundary e then false
          else
            let matched : Bool :=
              match e with
              | .combat (.removedFromCombat snap) => snap.id == some id
              | .permanent (.phasedOut snap _) => snap.id == some id
              | .zone (.moved before _ .battlefield toZone _ _ _ _) =>
                before.id == some id && toZone != .battlefield
              | .zone (.ceasedToExist before) =>
                before.id == some id && before.zone == .battlefield
              | _ => false
            if matched && exclBatch?.all (fun b => batch != some b) then true
            else go idx' (by omega)
        | .engine .. => go idx' (by omega)
  go (min beforeIdx evs.size) (Nat.min_le_right _ _)

/-- Find the most recent event in the current combat phase where `aid` ceased to be an
attacking creature (removed from combat, phased out, or left the battlefield while
attacking), returning `(eventIdx, eventBatch?, preRemovalSnapshot)`. -/
private def findLastAttackDepartureThisCombat (evs : Array GameEvent) (aid : ObjectId) :
    Option (Nat × Option BatchId × EventObject) :=
  let rec go (idx : Nat) (h : idx ≤ evs.size) : Option (Nat × Option BatchId × EventObject) :=
    match idx with
    | 0 => none
    | idx' + 1 =>
      match evs[idx']'(by omega) with
      | .rules _ e _ batch =>
        if isCombatBoundary e then none
        else
          match e with
          | .combat (.removedFromCombat snap) =>
            if snap.id == some aid && snap.attacking then some (idx', batch, snap)
            else go idx' (by omega)
          | .zone (.moved before _ .battlefield toZone _ _ _ _) =>
            if before.id == some aid && toZone != .battlefield && before.attacking then
              some (idx', batch, before)
            else go idx' (by omega)
          | .zone (.ceasedToExist before) =>
            if before.id == some aid && before.zone == .battlefield && before.attacking then
              some (idx', batch, before)
            else go idx' (by omega)
          | .permanent (.phasedOut snap _) =>
            if snap.id == some aid && snap.attacking then some (idx', batch, snap)
            else go idx' (by omega)
          | _ => go idx' (by omega)
      | .engine .. => go idx' (by omega)
  go evs.size (Nat.le_refl _)

/-- CR 506.4c / 508.5 (first sentence): defending player for a creature (`atkId?`) currently
attacking `tgt` on the battlefield. If the attacked player left the game or the attacked
planeswalker/battle left combat after this creature began attacking it, there is no
defending player (`.noDefendingPlayer`). -/
private def liveAttackTargetDefending (st : Game) (atkId? : Option ObjectId) (atkCtrl : PlayerId)
    (tgt : AttackTarget) : AttackerDefendingResult :=
  let atkStart? := atkId?.bind (findAttackStartThisCombatBefore st.events · st.events.size)
  match tgt with
  | .player p =>
    if st.stillInGame p then .defending p else .noDefendingPlayer
  | .planeswalker pwId =>
    if leftCombatInWindow st.events pwId atkStart? st.events.size then
      .noDefendingPlayer
    else
      match st.findObject? pwId with
      | some pw =>
        if pw.isOnBattlefield && st.isPlaneswalker pw then
          match st.controllerOf pw with
          | some dp => if st.isLivingOpponentOf atkCtrl dp then .defending dp else .noDefendingPlayer
          | none => .noDefendingPlayer
        else .noDefendingPlayer
      | none => .noDefendingPlayer
  | .battle bId =>
    if leftCombatInWindow st.events bId atkStart? st.events.size then
      .noDefendingPlayer
    else
      match st.findObject? bId with
      | some b =>
        if b.isOnBattlefield && st.isBattle b then
          match b.status.protector.orElse (fun _ => st.controllerOf b) with
          | some dp => if st.isLivingOpponentOf atkCtrl dp then .defending dp else .noDefendingPlayer
          | none => .noDefendingPlayer
        else .noDefendingPlayer
      | none => .noDefendingPlayer

/-- CR 506.4c / 508.5 (second sentence) / 310.9d / 608.2h: defending player for a creature (`aid`)
that was removed from combat (or left the battlefield) at `atkEndIdx`. If the attacked
planeswalker/battle had ALREADY left combat after `aid` began attacking it and before
`atkEndIdx` (outside `atkBatch?`), the creature was attacking nothing before its removal
(`.noDefendingPlayer`); otherwise resolve that planeswalker's current controller (or LKI
controller if it left the battlefield or phased out afterward) or that battle's current
protector (falling back to controller, or LKI protector / controller if it left the
battlefield or phased out afterward) without filtering out the active player or teammates. -/
private def departedAttackTargetDefending (st : Game) (aid : ObjectId) (atkEndIdx : Nat)
    (atkBatch? : Option BatchId) (atkSnap : EventObject) : AttackerDefendingResult :=
  let atkStart? := findAttackStartThisCombatBefore st.events aid atkEndIdx
  match atkSnap.attackingTarget with
  | none => .noDefendingPlayer
  | some (.player p) =>
    if st.stillInGame p then .defending p else .noDefendingPlayer
  | some (.planeswalker pwId) =>
    if leftCombatInWindow st.events pwId atkStart? atkEndIdx atkBatch? then
      .noDefendingPlayer
    else
      let dp? : Option PlayerId :=
        match st.findObject? pwId with
        | some pw =>
          if pw.isOnBattlefield then st.controllerOf pw
          else (st.lastKnownBefore? pwId).bind (·.controller)
        | none => (st.lastKnownBefore? pwId).bind (·.controller)
      match dp? with
      | some dp => if st.stillInGame dp then .defending dp else .noDefendingPlayer
      | none => .noDefendingPlayer
  | some (.battle bId) =>
    if leftCombatInWindow st.events bId atkStart? atkEndIdx atkBatch? then
      .noDefendingPlayer
    else
      let dp? : Option PlayerId :=
        match st.findObject? bId with
        | some b =>
          if b.isOnBattlefield then b.status.protector.orElse (fun _ => st.controllerOf b)
          else (st.lastKnownBefore? bId).bind (fun eo => eo.protector.orElse (fun _ => eo.controller))
        | none => (st.lastKnownBefore? bId).bind (fun eo => eo.protector.orElse (fun _ => eo.controller))
      match dp? with
      | some dp => if st.stillInGame dp then .defending dp else .noDefendingPlayer
      | none => .noDefendingPlayer

/-- Resolve an `ObjectView`'s CR 506.4c / 508.5 defending player. -/
private def defOfObjectView (st : Game) (v : ObjectView) : AttackerDefendingResult :=
  match v with
  | .live o =>
    if o.isOnBattlefield && o.status.attacking then
      let ctrl := (st.controllerOf o).getD o.owner
      match o.status.attackingTarget with
      | some tgt => liveAttackTargetDefending st (some o.id) ctrl tgt
      | none => .noDefendingPlayer
    else if o.isLkiSnapshot && o.lkiLayer6.any (·.attacking) then
      match findLastAttackDepartureThisCombat st.events o.id with
      | some (atkEndIdx, atkBatch?, atkSnap) =>
        departedAttackTargetDefending st o.id atkEndIdx atkBatch? atkSnap
      | none =>
        let ctrl := (st.controllerOf o).getD o.owner
        match o.status.attackingTarget with
        | some tgt => liveAttackTargetDefending st (some o.id) ctrl tgt
        | none => .defending (st.defendingPlayerOf o)
    else
      match findLastAttackDepartureThisCombat st.events o.id with
      | some (atkEndIdx, atkBatch?, atkSnap) =>
        departedAttackTargetDefending st o.id atkEndIdx atkBatch? atkSnap
      | none => .notAttacker
  | .lki eo =>
    match eo.id.bind (fun aid => (findLastAttackDepartureThisCombat st.events aid).map (aid, ·)) with
    | some (aid, atkEndIdx, atkBatch?, atkSnap) =>
      departedAttackTargetDefending st aid atkEndIdx atkBatch? atkSnap
    | none =>
      if !eo.attacking then .notAttacker
      else
        let ctrl := eo.controller.getD eo.owner
        match eo.attackingTarget with
        | some tgt => liveAttackTargetDefending st eo.id ctrl tgt
        | none => .defending (st.defendingPlayerOf (Game.damageSourceObjectFromLki eo))

/-- Evaluate `PlayerExpr.defendingPlayer` under `ops` (CR 506.4c / 508.5 / 805.10). -/
private def evalDefendingPlayer (ops : CharacteristicOps) (g : Game) (env : EvalEnv) :
    Array PlayerId :=
  let st := boardState g env
  let attackerDef : AttackerDefendingResult :=
    match sourceViewWith? ops g env with
    | some srcView =>
      let fromHost :=
        match (viewAttachedTo? srcView).bind (resolveObjectView? g env) with
        | some hostView => defOfObjectView st hostView
        | none => .notAttacker
      match fromHost with
      | .notAttacker => defOfObjectView st srcView
      | other => other
    | none =>
      match env.sourceId.bind (fun aid => (findLastAttackDepartureThisCombat st.events aid).map (aid, ·)) with
      | some (aid, atkEndIdx, atkBatch?, atkSnap) =>
        departedAttackTargetDefending st aid atkEndIdx atkBatch? atkSnap
      | none => .notAttacker
  match attackerDef with
  | .defending dp => if st.stillInGame dp then #[dp] else #[]
  | .noDefendingPlayer => #[]
  | .notAttacker =>
    let defs := st.defendingPlayers
    if !defs.isEmpty then defs
    else if st.isLivingOpponentOf st.activePlayer st.defendingPlayer then #[st.defendingPlayer] else #[]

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
        if let some pl := st.findPlayer? p then
          for oid in pl.library do
            if let some o := st.findObject? oid then acc := acc.push (.live o)
    | .hand =>
      for p in owners do
        if let some pl := st.findPlayer? p then
          for oid in pl.hand do
            if let some o := st.findObject? oid then
              if Game.isDiscardableCard o then acc := acc.push (.live o)
    | .graveyard =>
      for p in owners do
        if let some pl := st.findPlayer? p then
          for oid in pl.graveyard do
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
    if let some pl := st.findPlayer? p then
      let lib := pl.library
      let takeN := min n lib.size
      for h : k in [0:takeN] do
        have hk : k < takeN := h.upper
        have hle : takeN ≤ lib.size := Nat.min_le_right n lib.size
        let idx := lib.size - 1 - k
        if let some o := st.findObject? (lib[idx]'(by omega)) then
          out := out.push (.live o)
  return out

private def collectBottomOfLibrary (st : Game) (owners : Array PlayerId) (n : Nat) :
    Array ObjectView := Id.run do
  let mut out : Array ObjectView := #[]
  for p in owners do
    if let some pl := st.findPlayer? p then
      let lib := pl.library
      let takeN := min n lib.size
      for h : k in [0:takeN] do
        have hk : k < takeN := h.upper
        have hle : takeN ≤ lib.size := Nat.min_le_right n lib.size
        if let some o := st.findObject? (lib[k]'(by omega)) then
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
      -- CR 707.10 / SOA ruling 3883: a copy of a spell or activated ability on
      -- the stack inherits choices made while paying its costs (such as a
      -- sacrificed creature), which are logged against the original stack id.
      let mut changed := true
      while changed do
        changed := false
        for e in st.events do
          match e.change with
          | .rules (.stackObject (.copied orig copySnap _)) =>
            if copySnap.id.any ms.contains && !ms.contains orig then
              ms := ms.push orig
              changed := true
          | _ => pure ()
      return ms
    if matchIds.isEmpty then #[]
    else
      let (nonTapViews, tapViews) : Array ObjectView × Array ObjectView :=
        st.events.foldl (fun (nonTap, taps) e =>
          match e.cause?, e.change with
          | some (.costPayment _ _ (some forObj)), .rules (.zone (.moved before after fromZ ..)) =>
            if matchIds.contains forObj then
              if fromZ == .battlefield then
                -- CR 400.7: objects moved from the battlefield as a cost (sacrifice, web-slinging
                -- bounce, etc.) are inspected using last known battlefield characteristics.
                (nonTap.push (.lki before), taps)
              else
                match after.id.orElse (fun _ => before.id) with
                | some oid =>
                  match resolveObjectView? g env oid with
                  | some v => (nonTap.push v, taps)
                  | none => (nonTap, taps)
                | none => (nonTap, taps)
            else (nonTap, taps)
          | some (.costPayment .tap _ (some forObj)), .rules (.permanent (.tapped eo _))
          | some (.costPayment .crew _ (some forObj)), .rules (.permanent (.tapped eo _))
          | some (.costPayment .saddle _ (some forObj)), .rules (.permanent (.tapped eo _)) =>
            if matchIds.contains forObj then
              match eo.id.bind (resolveObjectView? g env) with
              | some v => (nonTap, taps.push v)
              | none => (nonTap, taps)
            else (nonTap, taps)
          | some (.costPayment .unattach _ (some forObj)), .rules (.permanent (.unattached eo _)) =>
            if matchIds.contains forObj then
              match eo.id.bind (resolveObjectView? g env) with
              | some v => (nonTap.push v, taps)
              | none => (nonTap, taps)
            else (nonTap, taps)
          | _, .rules (.cast (.announced obj _ _ costs)) =>
            if matchIds.contains obj then
              let nonTap' := costs.foldl (fun a c =>
                match c with
                | .chosenObject cid | .behold cid =>
                  match resolveObjectView? g env cid with
                  | some v => a.push v
                  | none => a
                | _ => a) nonTap
              (nonTap', taps)
            else (nonTap, taps)
          | _, _ => (nonTap, taps)) (#[], #[])
      if !nonTapViews.isEmpty then
        -- When objects were moved/unattached/chosen as costs (e.g. `{T}, Sacrifice one or more
        -- artifacts` on Radiant Lotus), keep every such object including `self` and omit `{T}`
        -- self-tap noise.
        dedupViews nonTapViews
      else
        let deduped := dedupViews tapViews
        let nonSelf := deduped.filter (fun v => v.id? != env.sourceId)
        if nonSelf.isEmpty then deduped else nonSelf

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
        -- CR 713.8: sacrificing a melded permanent counts as one permanent sacrificed.
        | .rules (.zone (.moved before _ .battlefield _ .sacrifice actor? _ _ false)) =>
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

private def countTurnEventsWith (st : Game) (kind : TurnEventCountKind)
    (pids : Array PlayerId) (anyPlayer : Bool)
    (matchesPred : Nat → EventObject → Bool) : Int :=
  let (lo, hi) := st.turnEventRange st.turnNumber
  let hi' := min hi st.events.size
  let matchesCtrl (p? : Option PlayerId) : Bool :=
    match p? with
    | some p => pids.contains p
    | none => anyPlayer
  let count : Nat := Id.run do
    let mut n := 0
    let mut seenAttackIds : Array ObjectId := #[]
    for h : i in [lo:hi'] do
      let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
      if e.turn == st.turnNumber then
        match kind, e.change with
        | .enteredBattlefield, .rules (.zone (.moved _ after fromZ .battlefield _ _ _ _)) =>
          if fromZ != .battlefield && !after.phasedOut &&
              matchesCtrl after.controller && matchesPred i after then
            n := n + 1
        | .enteredBattlefield, .rules (.zone (.created obj ctrl)) =>
          if obj.zone == .battlefield && !obj.phasedOut &&
              pids.contains (obj.controller.getD ctrl) && matchesPred i obj then
            n := n + 1
        | .died, .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _)) =>
          if !before.phasedOut && matchesCtrl before.controller && matchesPred i before then
            n := n + 1
        | .attacked, .rules (.combat (.attackersDeclared _ decls)) =>
          for (eo, _) in decls do
            if !eo.phasedOut && matchesCtrl eo.controller && matchesPred i eo then
              match eo.id with
              | some oid =>
                if !seenAttackIds.contains oid then
                  seenAttackIds := seenAttackIds.push oid
                  n := n + 1
              | none => n := n + 1
        | .createdTokens, .rules (.zone (.created obj ctrl)) =>
          if obj.zone == .battlefield && !obj.phasedOut && obj.token &&
              pids.contains (obj.controller.getD ctrl) && matchesPred i obj then
            n := n + 1
        | .putIntoGraveyardFromHandOrLibrary, .rules (.zone (.moved _ after fromZ (.graveyard gyOwner) _ _ _ _)) =>
          let fromOwnHandOrLib :=
            match fromZ with
            | .hand p | .library p => p == gyOwner
            | _ => false
          if fromOwnHandOrLib && pids.contains gyOwner && matchesPred i after then
            n := n + 1
        | _, _ => pure ()
    return n
  Int.ofNat count

@[noinline] private def evalPlayerPredLeaf (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (st : Game) (p : PlayerId) (pred : PlayerPred) : Bool :=
  match pred with
  | .any => true
  | .hasDesignation .citysBlessing => (st.findPlayer? p).any (·.citysBlessing)
  | .hasDesignation .enduringStory => (st.findPlayer? p).any (·.enduringStory)
  | .hasDesignation .initiative => (st.findPlayer? p).any (·.hasInitiative)
  | .isStartingPlayer => st.startingPlayer == p
  | .isWayBehind =>
    match st.findPlayer? p with
    | none => false
    | some pl =>
      let myCreatures := st.battlefield.foldl (fun acc o =>
        if st.controllerOf o == some p && (viewTypes st (.live o)).contains .creature then acc + 1 else acc) 0
      (st.livingOpponents p).any fun opp =>
        opp.life ≥ pl.life + 10 ||
        opp.hand.size ≥ pl.hand.size + 3 ||
        (st.battlefield.foldl (fun acc o =>
          if st.controllerOf o == some opp.id && (viewTypes st (.live o)).contains .creature then acc + 1 else acc) 0) ≥ myCreatures + 3
  | .isAfraidOfYou =>
    let isScary (eo : EventObject) : Bool :=
      eo.faceDown || eo.types.contains .enchantment ||
      (eo.subtypes.any fun s => s.englishName == "Horror" || s.englishName == "Nightmare")
    let (lo, hi) := st.turnEventRange st.turnNumber
    GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
      match e.change with
      | .rules (.zone (.moved _ after _ .battlefield _)) =>
        after.controller == some env.controller && isScary after
      | .rules (.combat (.attackersDeclared atkP decls)) =>
        atkP == env.controller && decls.any fun (eo, tgt) =>
          tgt == .player p && isScary eo
      | _ => false) lo hi
  | .isMonarch => (st.findPlayer? p).any (·.isMonarch)
  | .isActivePlayer => st.activePlayer == p
  | .isDefendingPlayer => (evalDefendingPlayer ops g env).contains p
  | .isChosenPlayer =>
    ((sourceViewWith? ops g env).bind viewChosenPlayer?) == some p
  | .isSeat idx => p.idx == idx
  | .thatPlayer =>
    match env.triggerPlayers.find? (·.1 == .actor) with
    | some (_, tp) => p == tp
    | none => true
  | .highestSpeedStrict =>
    let living := st.livingPlayers
    match st.findPlayer? p with
    | some pl =>
      living.any (·.id == p) &&
        living.all fun q => q.id == p || pl.speedValue > q.speedValue
    | none => false
  | .mostLife =>
    let living := st.livingPlayers
    match st.findPlayer? p with
    | some pl => living.any (·.id == p) && living.all fun q => pl.life ≥ q.life
    | none => false
  | .mostLifeAmongOpponents =>
    let opps := st.livingOpponents env.controller
    match st.findPlayer? p with
    | some pl => opps.any (·.id == p) && opps.all fun q => pl.life ≥ q.life
    | none => false
  | .moreLifeThanAnotherOpponent =>
    let opps := st.livingOpponents env.controller
    match st.findPlayer? p with
    | some pl => opps.any (·.id == p) && opps.any fun q => q.id != p && pl.life > q.life
    | none => false
  | .lifeLeHalfStarting =>
    match st.findPlayer? p with
    | some pl => pl.life * 2 ≤ pl.startingLife
    | none => false
  | .hasFullParty =>
    -- CR 700.8b: exact 16-state bitmask DP over distinct creatures controlled by `p`
    -- (bit 0 = Cleric, bit 1 = Rogue, bit 2 = Warrior, bit 3 = Wizard).
    Id.run do
      let mut dp : UInt32 := 1
      for o in st.battlefield do
        if st.controllerOf o == some p then
          let v := ObjectView.live o
          if (viewTypes st v).contains .creature then
            let mut next := dp
            if viewHasSubtype st v .cleric then
              for m in [0:16] do
                if ((dp >>> m.toUInt32) &&& 1) != 0 && (m &&& 1) == 0 then
                  next := next ||| (1 <<< (m ||| 1).toUInt32)
            if viewHasSubtype st v .rogue then
              for m in [0:16] do
                if ((dp >>> m.toUInt32) &&& 1) != 0 && (m &&& 2) == 0 then
                  next := next ||| (1 <<< (m ||| 2).toUInt32)
            if viewHasSubtype st v .warrior then
              for m in [0:16] do
                if ((dp >>> m.toUInt32) &&& 1) != 0 && (m &&& 4) == 0 then
                  next := next ||| (1 <<< (m ||| 4).toUInt32)
            if viewHasSubtype st v .wizard then
              for m in [0:16] do
                if ((dp >>> m.toUInt32) &&& 1) != 0 && (m &&& 8) == 0 then
                  next := next ||| (1 <<< (m ||| 8).toUInt32)
            dp := next
            if ((dp >>> 15) &&& 1) != 0 then return true
      return ((dp >>> 15) &&& 1) != 0
  | .notAttackedByThisLastCombat =>
    match (sourceViewWith? ops g env).bind ObjectView.id? with
    | none => true
    | some sid =>
      Id.run do
        let mut activePl : PlayerId := st.startingPlayer
        let mut inCtrlCombat : Bool := false
        let mut curCombatAttacked : Array PlayerId := #[]
        let mut lastFinishedAttacked : Array PlayerId := #[]
        for e in st.events do
          match e.change with
          | .rules (.turn (.turnBegan q _)) =>
            if inCtrlCombat then
              lastFinishedAttacked := curCombatAttacked
              curCombatAttacked := #[]
              inCtrlCombat := false
            activePl := q
          | .rules (.turn (.phaseBegan .combat)) =>
            if inCtrlCombat then
              lastFinishedAttacked := curCombatAttacked
              curCombatAttacked := #[]
            inCtrlCombat := activePl == env.controller
          | .rules (.turn (.phaseEnded .combat)) =>
            if inCtrlCombat then
              lastFinishedAttacked := curCombatAttacked
              curCombatAttacked := #[]
              inCtrlCombat := false
          | .rules (.combat (.attackersDeclared attackerP decls)) =>
            if attackerP == env.controller then
              for (eo, tgt) in decls do
                if eo.id == some sid then
                  match tgt with
                  | .player d =>
                    if inCtrlCombat then
                      curCombatAttacked := pushUnique curCombatAttacked d
                    else if e.turn < st.turnNumber then
                      lastFinishedAttacked := pushUnique lastFinishedAttacked d
                  | _ => pure ()
          | .rules (.combat (.becameAttacking eo tgt)) =>
            if inCtrlCombat && eo.id == some sid then
              match tgt with
              | .player d => curCombatAttacked := pushUnique curCombatAttacked d
              | _ => pure ()
          | _ => pure ()
        let relevant :=
          if st.step.phase == .combat && st.activePlayer == env.controller then
            lastFinishedAttacked
          else if inCtrlCombat then
            curCombatAttacked
          else
            lastFinishedAttacked
        return !relevant.contains p
  | _ => false

@[noinline] private def evalPlayerLeaf (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (st : Game) (expr : PlayerExpr) : Array PlayerId :=
  match expr with
  | .you => if st.stillInGame env.controller then #[env.controller] else #[]
  | .activePlayer => if st.stillInGame st.activePlayer then #[st.activePlayer] else #[]
  | .defendingPlayer => evalDefendingPlayer ops g env
  | .monarch =>
    let ordered := st.playersInOrderFrom st.activePlayer (fun pl => st.stillInGame pl.id)
    ordered.filter fun p => (st.findPlayer? p).any (·.isMonarch)
  | .target slot =>
    (env.targetSlots[slot]?.getD #[]).filterMap fun
      | .player p => if st.stillInGame p then some p else none
      | .permanent _ | .card _ => none
  | .targetOrController slot =>
    (env.targetSlots[slot]?.getD #[]).filterMap fun
      | .player p => if st.stillInGame p then some p else none
      | .permanent oid | .card oid =>
        match (st.findObject? oid).bind (st.controllerOf ·) with
        | some p => if st.stillInGame p then some p else none
        | none => none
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
      | .defendingPlayer =>
        let fromSubj : AttackerDefendingResult :=
          (resolveRefViewsWith ops g env .triggerSubject).foldl (fun (acc : AttackerDefendingResult) v =>
            match acc with
            | .notAttacker => defOfObjectView st v
            | other => other) .notAttacker
        match fromSubj with
        | .defending dp => if st.stillInGame dp then #[dp] else #[]
        | .noDefendingPlayer => #[]
        | .notAttacker =>
          match env.triggerPlayers.find? (·.1 == .actor) with
          | some (_, p) => if st.stillInGame p then #[p] else #[]
          | none => evalDefendingPlayer ops g env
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
  | .enchantedPlayer =>
    match (sourceViewWith? ops g env).bind viewAttachedToPlayer? with
    | some p => if st.stillInGame p then #[p] else #[]
    | none => #[]
  | _ => #[]

private def collectControllersOfViews (st : Game) (views : Array ObjectView) : Array PlayerId :=
  views.foldl (fun acc v =>
    let ctrl? : Option PlayerId :=
      (viewController? st v).orElse fun _ =>
        -- CR 608.2h: off-battlefield/exiled objects moved from the battlefield (e.g. Winds of Abandon,
        -- including commanders moved to the command zone) use their last-known battlefield controller.
        match v.id? with
        | some oid =>
          (st.events.findSomeRev? fun e =>
            match e.change with
            | .rules (.zone (.moved before after ..)) =>
              if after.id == some oid || before.id == some oid then before.controller else none
            | _ => none).orElse fun _ => some v.owner
        | none => some v.owner
    match ctrl? with
    | some p => pushUnique acc p
    | none => acc) #[]

private def collectOwnersOfViews (views : Array ObjectView) : Array PlayerId :=
  views.foldl (fun acc v => pushUnique acc v.owner) #[]

private def pickRandomFromLegal (ops : CharacteristicOps) (st : Game) (env : EvalEnv)
    (legal : Array PlayerId) : Array PlayerId :=
  if ops.allRandomPlayers then legal
  else if hne : 0 < legal.size then
    let chosen := env.chosenPlayers.filter legal.contains
    if !chosen.isEmpty then chosen
    else #[legal[st.events.size % legal.size]'(Nat.mod_lt st.events.size hne)]
  else #[]

@[noinline] private def evalCombatRoleLeaf (st : Game) (v : ObjectView)
    (role : CombatRolePred) : Bool :=
  match v with
  | .live o =>
    let isAtk := o.status.attacking || o.lkiLayer6.any (·.attacking)
    match role with
    | .attacking => isAtk
    | .attackingAlone =>
      if o.isLkiSnapshot then (o.lkiLayer6.map (·.attackingAlone)).getD false
      else
        isAtk &&
          (st.battlefield.filter (fun x => x.status.attacking)).size == 1
    | .blocking => !o.status.blocking.isEmpty
    | .blocked => isAtk && o.status.blocked
    | .unblocked => isAtk && !o.status.blocked
    | _ => false
  | .lki eo =>
    match role with
    | .attacking => eo.attacking
    | .attackingAlone => eo.attackingAlone
    | .blocking => eo.blocking
    | .blocked => eo.attacking && eo.blocked
    | .unblocked => eo.attacking && !eo.blocked
    | _ => false

private def viewAttackingPlayerTarget? : ObjectView → Option PlayerId
  | .live o =>
    if o.status.attacking || o.lkiLayer6.any (·.attacking) then
      match o.status.attackingTarget with
      | some (.player p) => some p
      | _ => none
    else none
  | .lki eo =>
    if eo.attacking then
      match eo.attackingTarget with
      | some (.player p) => some p
      | _ => none
    else none

private def viewAttackingPlayerOrPwController? (st : Game) : ObjectView → Option PlayerId
  | .live o =>
    if o.status.attacking || o.lkiLayer6.any (·.attacking) then
      match o.status.attackingTarget with
      | some (.player p) => some p
      | some (.planeswalker pwId) =>
        ((st.findLiveSourceObject? pwId).bind st.controllerOf).orElse
          (fun _ => (st.lastKnownBefore? pwId).bind (·.controller))
      | _ => none
    else none
  | .lki eo =>
    if eo.attacking then
      match eo.attackingTarget with
      | some (.player p) => some p
      | some (.planeswalker pwId) =>
        ((st.findLiveSourceObject? pwId).bind st.controllerOf).orElse
          (fun _ => (st.lastKnownBefore? pwId).bind (·.controller))
      | _ => none
    else none

private def viewBlockingAnyIn (v : ObjectView) (atkIds : Array ObjectId) : Bool :=
  match v with
  | .live o => o.status.blocking.any atkIds.contains
  | .lki eo => eo.blockingIds.any atkIds.contains

@[noinline] private def evalObjectKindPredWith (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (st : Game) (v : ObjectView) (k : ObjectCategory) : Bool :=
  match k with
  | .card => viewIsCard st v
  | .warpedInExile =>
    match v with
    | .live o => o.zone == .exile && o.status.warpedTurn.isSome
    | .lki eo => eo.zone == .exile && eo.warpedTurn.isSome
  | .permanentCard => viewIsPermanentCard st v
  | .spell => viewIsSpell st v
  | .stackAbility =>
    match v with
    | .live o => o.zone == .stack && (o.abilityEffect.isSome || o.triggeredAbility.isSome)
    | .lki eo => eo.zone == .stack && !viewIsSpell st v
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
  | .hasNonManaActivatedAbility =>
    match v with
    | .live o =>
      !Game.isFaceDownMasked o && (st.baseCard o).allActivatedAbilities.any (!·.isManaAbility)
    | .lki eo =>
      match eo.copiable.orElse (fun _ => eo.printed) with
      | some bc => bc.allActivatedAbilities.any (!·.isManaAbility)
      | none => false
  | .hasNonKeywordAbility =>
    match v with
    | .live o =>
      !Game.isFaceDownMasked o &&
        let bc := st.baseCard o
        !bc.activatedAbilities.isEmpty || !bc.triggeredAbilities.isEmpty || !bc.staticAbilities.isEmpty
    | .lki eo =>
      match eo.copiable.orElse (fun _ => eo.printed) with
      | some bc =>
        !bc.activatedAbilities.isEmpty || !bc.triggeredAbilities.isEmpty || !bc.staticAbilities.isEmpty
      | none => false
  | .hasSacrificeAddColorless =>
    let hasSacC (bc : CardDef) : Bool :=
      bc.allActivatedAbilities.any fun ab =>
        ab.cost == CostSpec.ofItem (.sacrifice (.exact 1) .self) &&
          ab.effect.body == .player (.addMana .you { spec := .fixed #[.colorless] })
    match v with
    | .live o => !Game.isFaceDownMasked o && hasSacC (st.baseCard o)
    | .lki eo => (eo.copiable.orElse (fun _ => eo.printed)).any hasSacC
  | .familiar =>
    (viewTypes st v).contains .creature && (viewSubtypes st v).any (fun s => s.englishName == "Familiar")
  | .ofChosenCardType =>
    match (sourceViewWith? ops g env).bind viewChosenCardType? with
    | some ct => (viewTypes st v).contains ct
    | none => false
  | .hasXInManaCost =>
    (viewManaCost st v).containsX
  | .exiledWithSource =>
    v.zone == .exile &&
      match (ops.sourceObj?.map (·.id)).orElse (fun _ => env.sourceId), v.id? with
      | some sid, some oid =>
        (match v with | .live o => o.exiledBy == some sid | .lki _ => false) ||
          (st.allLinkedExilesOf sid).contains oid
      | _, _ => false
  | .lastChosenBySource =>
    v.zone == .exile &&
      match (ops.sourceObj?.map (·.id)).orElse (fun _ => env.sourceId), v.id? with
      | some sid, some oid =>
        (st.allLinkedObjectsOf sid).contains oid &&
          ((match v with | .live o => o.exiledBy == some sid | .lki _ => false) ||
            (st.allLinkedExilesOf sid).contains oid)
      | _, _ => false
  | .damageSource =>
    -- CR 120.7: A player choosing a source of damage may choose a permanent;
    -- a spell on the stack; an object referred to by an object on the stack,
    -- by a waiting prevention or replacement effect, or by a waiting delayed
    -- triggered ability; or a face-up object in the command zone.
    match v with
    | .lki _ => false
    | .live o =>
      if o.isOnBattlefield then true
      else if o.zone == .stack && o.abilityEffect.isNone && o.triggeredAbility.isNone then true
      else if o.zone == .command && !o.status.faceDown then true
      else
        let oid := o.id
        let prevMovedFrom? : Option ObjectId :=
          st.events.findSomeRev? fun e =>
            match e.change with
            | .rules (.zone (.moved before after _ toZone ..)) =>
              if after.id == some oid && toZone == o.zone then before.id else none
            | _ => none
        let refersTo (refId : ObjectId) : Bool :=
          refId == oid || prevMovedFrom? == some refId
        let referredByStack : Bool := st.stack.any fun se =>
          se.targets.any (fun | .permanent tid | .card tid => refersTo tid | _ => false) ||
            (st.findObject? se.objectId).any fun so =>
              so.sourceId.any refersTo || so.triggerCauseId.any refersTo ||
                so.triggerCauseIds.any refersTo
        let referredByReplOrPrev : Bool := st.activeEffects.any fun (_, ce) =>
          match ce with
          | .prevention p d =>
            st.durationActive d &&
              (p.source.any refersTo || p.id.object.any refersTo || p.id.grantor.any refersTo ||
                match p.kind with
                | .preventAllDamageFromSource s => refersTo s
                | .preventDamageToPlayerWith _ _ _ _ chosenSrc? _ _ => chosenSrc?.any refersTo
                | _ => false)
          | .replacement r d =>
            st.durationActive d &&
              (r.source.any refersTo || r.id.object.any refersTo || r.id.grantor.any refersTo)
          | _ => false
        let referredByDelayed : Bool := st.delayedTriggers.any fun dt =>
          dt.source.any (fun s => refersTo s.id) ||
            dt.stepEnv.any (fun (_, out) => out.objects.any refersTo) ||
            match dt.kind with
            | .endStepReturn id .. | .endStepReturnUnlessPays id ..
            | .endStepExile id | .endStepDestroy id | .endStepSacrifice id
            | .endStepSacrificeUnless id _ | .endOfCombatExile id | .endOfCombatSacrifice id
            | .endStepGraveReturn id _ | .atOwnersNextDeclareAttackers id .. | .reboundCast id | .suspendCast id | .miracleCast id _
            | .madnessCast id _ | .siegeDefeated id =>
              refersTo id
            | .generic _ _ _ _ _ _ capTgts _ =>
              capTgts.any fun | .permanent tid | .card tid => refersTo tid | _ => false
            | _ => false
        referredByStack || referredByReplOrPrev || referredByDelayed

@[noinline] private def evalObjectPredLeaf (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (st : Game) (v : ObjectView) (hoist : HoistedPredCtx)
    (pred : ObjectPred) : Bool :=
  match pred with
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
    match st.findPlayer? env.controller with
    | none => false
    | some pl =>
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
  | .counterParity kind? parity =>
    let cnt := viewCounterCount v kind?
    let isOdd := cnt % 2 == 1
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
  | .greatestStatAmongControllers kind allBattlefield scopeType =>
    match viewStatWith? ops st v kind, viewController? st v with
    | some candStat, ctrl? =>
      if !allBattlefield && ctrl?.isNone then false
      else
        !st.battlefield.any fun o =>
          ops.ok o && (allBattlefield || st.controllerOf o == ctrl?) &&
            (viewTypes st (.live o)).contains scopeType &&
            match viewStatWith? ops st (.live o) kind with
            | some oStat => oStat > candStat
            | none => false
    | none, _ => false
  | .isToken want => viewIsToken v == want
  | .isFaceDown want => viewIsFaceDown v == want
  | .isCopy want => viewIsCopy st v == want
  | .isCommander => viewIsCommander v
  | .isKind k => evalObjectKindPredWith ops g env st v k
  | .tapped want => viewTapped v == want
  | .phasedOut want => viewPhasedOut v == want
  | .hasDesignation tag => viewHasDesignation st v tag
  | .isModified =>
    match v with
    | .live o =>
      if o.isLkiSnapshot then
        !o.status.counters.isEmpty
      else
        o.isOnBattlefield &&
          (!o.status.counters.isEmpty ||
            let oCtrl := st.controllerOf o
            st.battlefield.any fun att =>
              att.attachedTo == some o.id &&
                let attV := ObjectView.live att
                ((viewTypes st attV).contains .artifact && viewHasSubtype st attV .equipment) ||
                ((viewTypes st attV).contains .enchantment && viewHasSubtype st attV .aura &&
                  oCtrl.isSome && st.controllerOf att == oCtrl))
    | .lki eo => eo.modified || !eo.counters.isEmpty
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
  | .isPaired =>
    match v with
    | .live o =>
      match o.status.pairedWith with
      | some pid =>
        o.isOnBattlefield && (viewTypes st (.live o)).contains .creature &&
          match st.findObject? pid with
          | some partner =>
            partner.isOnBattlefield && partner.status.pairedWith == some o.id &&
              (viewTypes st (.live partner)).contains .creature &&
              match o.status.pairedController with
              | some pc => st.controllerOf o == some pc && st.controllerOf partner == some pc
              | none => st.controllerOf o == st.controllerOf partner
          | none => false
      | none => false
    | .lki eo => eo.pairedWith.isSome
  | .pairedWith ref =>
    match v with
    | .live o =>
      match o.status.pairedWith with
      | some pid =>
        o.isOnBattlefield && (viewTypes st (.live o)).contains .creature &&
          (resolveRefIdsWith ops g env ref).contains pid &&
          match st.findObject? pid with
          | some partner =>
            partner.isOnBattlefield && partner.status.pairedWith == some o.id &&
              (viewTypes st (.live partner)).contains .creature &&
              match o.status.pairedController with
              | some pc => st.controllerOf o == some pc && st.controllerOf partner == some pc
              | none => st.controllerOf o == st.controllerOf partner
          | none => false
      | none => false
    | .lki eo =>
      match eo.pairedWith with
      | some pid => (resolveRefIdsWith ops g env ref).contains pid
      | none => false
  | .wasCast =>
    match v.id? with
    | some oid => GameEvent.wasCast st.events oid (viewIsCopy st v)
    | none => false
  | .castFrom zk =>
    match v with
    | .live o =>
      if o.zone != .stack && o.zone != .battlefield then o.zone.kind == zk
      else objectCastFrom st.events o.id zk (viewIsCopy st v)
    | .lki eo =>
      match eo.id with
      | some oid => objectCastFrom st.events oid zk (viewIsCopy st v)
      | none => false
  | .chosenAnchorIs anchor =>
    viewChosenAnchor? v == some anchor
  | .manaCostOneOf costs =>
    costs.contains (viewManaCost st v)
  | .hasSubtypeOnBuddyList =>
    match st.findPlayer? env.controller with
    | some pl => (viewSubtypes st v).any pl.buddyList.contains
    | none => false
  | .adjacentTo ref =>
    match v with
    | .live o =>
      if !o.isOnBattlefield then false
      else
        let oCtrl := st.controllerOf o
        let myCreatures := st.battlefield.filter fun c =>
          st.controllerOf c == oCtrl && (viewTypes st (.live c)).contains .creature
        let refIds := resolveRefIdsWith ops g env ref
        match myCreatures.findIdx? (·.id == o.id) with
        | none => false
        | some idx =>
          (if idx > 0 then (myCreatures[idx - 1]?).any (fun c => refIds.contains c.id) else false) ||
          (myCreatures[idx + 1]?).any (fun c => refIds.contains c.id)
    | .lki _ => false
  | .hostedAt ref =>
    match v with
    | .live o => o.status.hostedAt.any (resolveRefIdsWith ops g env ref).contains
    | .lki _ => false
  | _ => false

@[noinline] private def evalAttachedToHostIds (st : Game) (v : ObjectView)
    (hostIds : Array ObjectId) : Bool :=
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

private def departedAttachmentsFor? (st : Game) (oid : ObjectId)
    (attZones : Array ZoneKind) : Option (Array EventObject) :=
  if (st.findObject? oid).any (·.isOnBattlefield) || !attZones.contains .battlefield then none
  else st.departedOrPhasedOutAttachments? oid

private def objectTargetsOf? (st : Game) (v : ObjectView) : Option (Array Target) :=
  match v.id? with
  | none => none
  | some oid =>
    match st.stack.find? (·.objectId == oid) with
    | some entry => some entry.targets
    | none =>
      if oid == noSourceSentinelId then none
      else GameEvent.lastKnownTargetsOf? st.events oid

private def targetsContainObjectIds (tgts : Array Target) (ids : Array ObjectId) : Bool :=
  tgts.any fun
    | .permanent id | .card id => ids.contains id
    | .player _ => false

private def targetsContainPlayerIds (tgts : Array Target) (pids : Array PlayerId) : Bool :=
  tgts.any fun
    | .player p => pids.contains p
    | .permanent _ | .card _ => false

@[noinline] private def evalSharesWith (ops : CharacteristicOps) (st : Game)
    (v : ObjectView) (ch : SharedCharacteristic) (others : Array ObjectView) : Bool :=
  if others.isEmpty then false
  else
    match ch with
    | .color =>
      let myCols := viewColorsWith ops st v
      others.any fun other =>
        myCols.sharesColor (viewColorsWith ops st other)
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
    | .landType =>
      let mySubs := viewSubtypes st v
      others.any fun other =>
        let oSubs := viewSubtypes st other
        mySubs.any fun s => s.kind == .land && oSubs.contains s
    | .subtype =>
      let mySubs := viewSubtypes st v
      others.any fun other =>
        let oSubs := viewSubtypes st other
        mySubs.any oSubs.contains
    | .name =>
      -- CR 201.2a: nameless face-down permanents have no name and never share a name.
      let myName := viewName st v
      !myName.isEmpty && others.any fun other => viewName st other == myName

@[noinline] private def evalObjectHistoryPredLeaf (ops : CharacteristicOps)
    (env : EvalEnv) (st : Game) (v : ObjectView) (hp : ObjectHistoryPred) : Bool :=
  match hp with
  | .enteredThisTurn =>
    match v.id? with
    | some oid =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.objectEntered st.events st.turnNumber oid lo hi
    | none => false
  | .playedFromHand =>
    match v.id? with
    | some oid =>
      st.events.any fun e =>
        match e.change with
        | .rules (.zone (.moved before after (.hand _) .battlefield _)) =>
          after.id == some oid && before.types.contains .land
        | _ => false
    | none => false
  | .attackedThisTurn =>
    match v.id? with
    | some oid => st.declaredAsAttackerThisTurn oid
    | none => false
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
  | .putIntoGraveyardFromBattlefieldThisTurn =>
    match v.id? with
    | none => false
    | some oid =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
        match e.change with
        | .rules (.zone (.moved _ after .battlefield (.graveyard _) ..)) =>
          after.id == some oid
        | _ => false) lo hi
  | .putIntoGraveyardFromAnywhereThisTurn =>
    match v.id? with
    | none => false
    | some oid =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
        match e.change with
        | .rules (.zone (.moved _ after fromZ (.graveyard _) ..)) =>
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
        | .rules (.zone (.moved _ after (.library _) (.graveyard _) ..)) =>
          after.id == some oid
        | _ => false) lo hi
  | .putIntoGraveyardFromOtherThanBattlefieldThisTurn =>
    match v.id? with
    | none => false
    | some oid =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
        match e.change with
        | .rules (.zone (.moved _ after fromZ (.graveyard _) ..)) =>
          after.id == some oid && fromZ != .battlefield &&
            (match fromZ with | .graveyard _ => false | _ => true)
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
  | .discardedThisTurn =>
    match v.id? with
    | none => false
    | some oid =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
        match e.change with
        | .rules (.zone (.moved _ after (.hand _) _ .discard _ _ _)) =>
          after.id == some oid
        | _ => false) lo hi
  | _ => false

@[noinline] private def evalDealtDamageThisTurnCore (st : Game) (v : ObjectView)
    (combatOnly thisTurnOnly : Bool) (recMatches : DamageRecipient → Bool) : Bool :=
  match v.id? with
  | none => false
  | some oid =>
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

@[noinline] private def evalReceivedCounterThisTurnCore (st : Game) (v : ObjectView)
    (kind? : Option CounterKind) (playerMatches? : Option (PlayerId → Bool)) : Bool :=
  match v.id? with
  | none => false
  | some oid =>
    let (lo, hi) := st.turnEventRange st.turnNumber
    GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
      e.countersPutInEvent.any fun (eo, kind, n, actor?) =>
        eo.id == some oid && n > 0 &&
          (match kind? with | none => true | some k => kind == k) &&
          (match playerMatches? with
           | none => true
           | some matchesPl =>
             match actor? with
             | some p => matchesPl p
             | none =>
               match eo.controller with
               | some c => matchesPl c
               | none => true)) lo hi

/-- Whether counters have been put on `v` at most once this turn (Stalwart Successor).
Counts distinct counter-put events on `oid` during the current turn (treating `<= 1` as
first-time when evaluated right after the triggering counter placement). -/
@[noinline] private def evalFirstCounterPutThisTurnCore (st : Game) (v : ObjectView) : Bool :=
  match v.id? with
  | none => false
  | some oid =>
    let (lo, hi) := st.turnEventRange st.turnNumber
    let hi' := min hi st.events.size
    Id.run do
      let mut cnt : Nat := 0
      for h : i in [lo:hi'] do
        let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
        if e.turn == st.turnNumber then
          if e.countersPutInEvent.any (fun (eo, _, n, _) => eo.id == some oid && n > 0) then
            cnt := cnt + 1
            if cnt > 1 then return false
      return cnt == 1

@[noinline] private def evalObjectsLeaf (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (st : Game) (expr : ObjectExpr) : Array ObjectView :=
  match expr with
  | .this => resolveRefViewsWith ops g env .this
  | .grantor =>
    match env.grantorId? with
    | some gid =>
      match resolveObjectView? g env gid with
      | some v => #[v]
      | none => #[]
    | none => #[]
  | .target slot => resolveRefViewsWith ops g env (.target slot)
  | .attachedHost => resolveRefViewsWith ops g env .attachedHost
  | .triggerSubject => resolveRefViewsWith ops g env .triggerSubject
  | .stepObjects v => resolveRefViewsWith ops g env (.stepVar v)
  | .allTargets =>
    dedupViews (env.targetSlots.foldl (fun acc slot =>
      slot.foldl (fun a t =>
        match t with
        | .permanent oid | .card oid =>
          match resolveObjectView? g env oid with
          | some v => a.push v
          | none => a
        | .player _ => a) acc) #[])
  | .costPaidObjects => evalCostPaidObjects ops g st env
  | .convokedByThis =>
    let spellId? :=
      (env.sourceId.orElse (fun _ => env.sourceSnapshot.bind (·.id))).map
        (GameEvent.stackSpellIdOf st.events)
    match spellId? with
    | none => #[]
    | some sid =>
      let tappedIds : Array ObjectId := st.events.foldl (fun acc e =>
        match e.change, e.cause? with
        | .rules (.permanent (.tapped tappedObj)), some (.costPayment .convoke _ forObj) =>
          if forObj == some sid then
            match tappedObj.id with
            | some oid => pushUnique acc oid
            | none => acc
          else acc
        | _, _ => acc) #[]
      tappedIds.filterMap fun oid =>
        match st.findObject? oid with
        | some o => if o.isOnBattlefield then some (.live o) else none
        | none => none
  | .candidate =>
    match ops.candidateView? with
    | some cv => #[cv]
    | none => #[]
  | _ => #[]

@[noinline] private def evalExtremumViews (ops : CharacteristicOps) (st : Game)
    (dir : ExtremumDir) (metric : StatKind) (views : Array ObjectView) : Array ObjectView :=
  let pairs := views.filterMap fun v => (viewStatWith? ops st v metric).map (v, ·)
  match pairs[0]? with
  | none => #[]
  | some (_, firstVal) =>
    let best := pairs.foldl (fun acc (_, x) =>
      match dir with
      | .max => Max.max acc x
      | .min => Min.min acc x) firstVal
    (pairs.filter (·.2 == best)).map Prod.fst

private def evalDiffViews (lhs rhs : Array ObjectView) : Array ObjectView :=
  let rIds := rhs.filterMap ObjectView.id?
  lhs.filter fun v =>
    match v.id? with
    | some oid => !rIds.contains oid
    | none => true

@[noinline] private def evalLinkedExileViews (st : Game) (env : EvalEnv)
    (srcs : Array ObjectView) (isThis : Bool) : Array ObjectView :=
  let raw := dedupViews (srcs.foldl (fun acc sv =>
    match sv.id? with
    | none => acc
    | some sid =>
      (st.allLinkedExilesOf sid).foldl (fun a eid =>
        match st.findObject? eid with
        | some eo => if eo.zone == .exile then a.push (.live eo) else a
        | none => a) acc) #[])
  if !raw.isEmpty then raw
  else if isThis then
    match env.stepOutcome? ⟨0⟩ with
    | some out =>
      dedupViews (out.objects.foldl (fun a eid =>
        match st.findObject? eid with
        | some eo => if eo.zone == .exile then a.push (.live eo) else a
        | none => a) #[])
    | none => #[]
  else #[]

@[noinline] private def evalLinkedObjectsViews (st : Game) (srcs : Array ObjectView) :
    Array ObjectView :=
  dedupViews (srcs.foldl (fun acc sv =>
    match sv.id? with
    | none => acc
    | some sid =>
      (st.allLinkedObjectsOf sid).foldl (fun a lid =>
        match st.findObject? lid with
        | some lo => if lo.isOnBattlefield then a.push (.live lo) else a
        | none => a) acc) #[])

@[noinline] private def evalTargetsOfViews (g st : Game) (env : EvalEnv)
    (objs : Array ObjectView) : Array ObjectView :=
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

@[noinline] private def evalValueLeaf (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (st : Game) (expr : ValueExpr) : Int :=
  match expr with
  | .const n => n
  | .chosenX =>
    if ops.lazyChosenX then
      match ops.sourceObj? with
      | some src =>
        if src.isLkiSnapshot && src.zone == .stack then
          Int.ofNat ((src.chosenX.orElse (fun _ => src.status.monstrosityX)).getD 0)
        else
          Int.ofNat ((src.chosenX.orElse (fun _ =>
            src.status.monstrosityX.orElse (fun _ => GameEvent.chosenXOf? st.events src.id))).getD 0)
      | none => Int.ofNat env.chosenX
    else Int.ofNat env.chosenX
  | .chosenNumberOnSource =>
    ((resolveRefViewsWith ops g env .this)[0]?.bind viewChosenNumber?).getD 0
  | .castTimeGreatestPower =>
    let fromSrc :=
      (ops.sourceObj?.bind (·.castTimeMaxPower)).orElse fun _ =>
        (env.sourceId.bind (fun sid => (st.findObject? sid).bind (·.castTimeMaxPower))).orElse fun _ =>
          env.sourceSnapshot.bind (·.castTimeMaxPower)
    match fromSrc with
    | some p => p
    | none =>
      -- CR 601.2d (`Monstrous Onslaught`): while dividing damage during casting (before
      -- completion freezes `castTimeMaxPower`), evaluate the live greatest power among
      -- creatures `env.controller` controls (minimum 0).
      match st.proposedSpell with
      | some prop =>
        if env.sourceId == some prop.spellId || (ops.sourceObj?.map (·.id)) == some prop.spellId then
          st.battlefield.foldl (fun acc o =>
            if ops.ok o && st.controllerOf o == some env.controller &&
                (viewTypes st (.live o)).contains .creature then
              max acc ((viewStatWith? ops st (.live o) .power).getD 0)
            else acc) 0
        else 0
      | none => 0
  | .eventAmount => env.eventAmount
  | .targetCount =>
    Int.ofNat (env.targetSlots.foldl (fun acc slot => acc + slot.size) 0)
  | .stepMetric m v =>
    match env.stepOutcome? v with
    | none => 0
    | some out =>
      match m with
      | .movedCount => Int.ofNat out.movedCount
      | .movedCardsCount => Int.ofNat (out.movedCardsCount?.getD 0)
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
      | .headsCount => Int.ofNat out.headsCount
      | .clashWon => if out.clashWon then 1 else 0
      | .controllerLifeLost => out.controllerLifeLost
      | .distinctPlayersAffected => Int.ofNat out.players.size
      | .powerDiff =>
        let st := boardState g env
        let powers : Array Int := out.objects.filterMap fun oid =>
          (resolveObjectView? st env oid).bind fun v => viewStatWith? ops st v .power
        if h2 : powers.size ≥ 2 then
          Int.ofNat (powers[0] - powers[1]).natAbs
        else 0
  | _ => 0

private def evalObjectStatViews (ops : CharacteristicOps) (st : Game)
    (kind : StatKind) (views : Array ObjectView) : Int :=
  match views[0]? with
  | some v => (viewStatWith? ops st v kind).getD 0
  | none => 0

private def evalCounterCountViews (kind? : Option CounterKind) (views : Array ObjectView) : Int :=
  match views[0]? with
  | some v => Int.ofNat (viewCounterCount v kind?)
  | none => 0

private def evalCounterKindCountViews (views : Array ObjectView) : Int :=
  let uniq := views.foldl (fun acc v =>
    let bag : CounterBag :=
      match v with
      | .live o => o.status.counters
      | .lki eo => eo.counters
    bag.foldl (fun a (k, n) => if n > 0 && !a.contains k then a.push k else a) acc)
    (#[] : Array CounterKind)
  Int.ofNat uniq.size

@[noinline] private def evalAggregateViews (ops : CharacteristicOps) (st : Game)
    (op : AggOp) (metric : ObjectMetric) (views : Array ObjectView) : Int :=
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
      | .timesAttackedThisTurn =>
        match v.id? with
        | none => some 0
        | some oid =>
          let (lo, hi) := st.turnEventRange st.turnNumber
          let cnt : Nat := Id.run do
            let mut n : Nat := 0
            for i in [lo : hi] do
              if h : i < st.events.size then
                match st.events[i].change with
                | .rules (.combat (.attackersDeclared _ decls)) =>
                  if decls.any (fun (eo, _) => eo.id == some oid) then n := n + 1
                | _ => pure ()
            return n
          some (Int.ofNat cnt)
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

private def evalBasicLandTypeCount (st : Game) (views : Array ObjectView) : Int :=
  let basics : Array CardSubtype := #[.plains, .island, .swamp, .mountain, .forest]
  Int.ofNat (basics.filter (fun b => views.any fun v => viewHasSubtype st v b)).size

/-- Largest number of objects among `views` that share the same non-empty name
(CR 201.2 / Mechanized Production). -/
private def evalMaxSameNameCount (st : Game) (views : Array ObjectView) : Int := Id.run do
  let mut counts : Array (String × Nat) := #[]
  for v in views do
    let nm := viewName st v
    if !nm.isEmpty then
      match counts.findIdx? (·.1 == nm) with
      | some i =>
        if hi : i < counts.size then
          counts := counts.set i (nm, counts[i].2 + 1) hi
      | none =>
        counts := counts.push (nm, 1)
  let best := counts.foldl (fun acc (_, c) => max acc c) 0
  return Int.ofNat best

/-- Largest number of objects among `views` that share at least one creature subtype
(White Lotus Tile, CR 205.3m). -/
private def evalMaxSharingCreatureType (st : Game) (views : Array ObjectView) : Int := Id.run do
  let mut counts : Array (CardSubtype × Nat) := #[]
  for v in views do
    let subs := (viewSubtypes st v).foldl (fun acc sub =>
      if !sub.isNoncreature then pushUnique acc sub else acc) (#[] : Array CardSubtype)
    for sub in subs do
      match counts.findIdx? (·.1 == sub) with
      | some i =>
        if hi : i < counts.size then
          counts := counts.set i (sub, counts[i].2 + 1) hi
      | none =>
        counts := counts.push (sub, 1)
  let best := counts.foldl (fun acc (_, c) => max acc c) 0
  return Int.ofNat best

private def evalCardTypeCount (st : Game) (views : Array ObjectView) : Int :=
  let seen := views.foldl (fun acc v => (viewTypes st v).foldl pushUnique acc) #[]
  Int.ofNat seen.size

private def evalSubtypeCount (st : Game) (cat : SubtypeCategory) (views : Array ObjectView) : Int :=
  let seen := views.foldl (fun acc v =>
    (viewSubtypes st v).foldl (fun a sub =>
      if cat.matchesSubtype sub then pushUnique a sub else a) acc) #[]
  Int.ofNat seen.size

private def evalNoncreatureSubtypeCount (st : Game) (views : Array ObjectView) : Int :=
  let seen := views.foldl (fun acc v =>
    (viewSubtypes st v).foldl (fun a sub =>
      if sub.isNoncreature then pushUnique a sub else a) acc) #[]
  Int.ofNat seen.size

private def evalColorCountAmong (ops : CharacteristicOps) (st : Game)
    (views : Array ObjectView) : Int :=
  let mask := views.foldl (fun acc v => ColorSet.union acc (viewColorsWith ops st v)) ColorSet.empty
  Int.ofNat mask.count

private def evalManaSymbols (st : Game) (cols : ColorSet) (views : Array ObjectView) : Int :=
  let total : Nat := views.foldl (fun acc v =>
    let mc := viewManaCost st v
    acc + mc.symbolsIncludingColors cols) 0
  Int.ofNat total

@[noinline] private def evalManaSpentViews (st : Game) (env : EvalEnv)
    (views : Array ObjectView) (objsExpr : ObjectExpr) (distinctColors : Bool)
    (fromArtifactOnly : Bool := false) : Int :=
  let oid? :=
    (views[0]?.bind ObjectView.id?).orElse fun _ =>
      match objsExpr with
      | .triggerSubject => env.triggerSubjectId
      | .this => env.sourceId
      | _ => none
  match oid? with
  | some oid =>
    let units0 := manaUnitsSpentOn st.events oid
    let units := if fromArtifactOnly then units0.filter (·.fromArtifact) else units0
    if distinctColors then
      let cols := units.foldl (fun acc u =>
        match u.mana with
        | .colored c => pushUnique acc c
        | .colorless => acc) #[]
      Int.ofNat cols.size
    else
      Int.ofNat units.size
  | none => 0

@[noinline] private def evalCastCountViews (st : Game) (env : EvalEnv)
    (views : Array ObjectView) (objsExpr : ObjectExpr) (kind : CastCountKind) : Int :=
  let oid? :=
    (views[0]?.bind ObjectView.id?).orElse fun _ =>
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
      | .casualty =>
        let fromEv := GameEvent.timesCasualty st.events oid
        if fromEv > 0 then fromEv
        else match st.proposedSpell with
          | some prop => if prop.spellId == oid then prop.timesCasualty else 0
          | none => 0
      | .conspire =>
        let fromEv := GameEvent.timesConspire st.events oid
        if fromEv > 0 then fromEv
        else match st.proposedSpell with
          | some prop => if prop.spellId == oid then prop.timesConspire else 0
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

private def objectExprSingleObj? : ObjectExpr → Option ObjectExpr
  | .extremum _ _ amongExpr => some amongExpr
  | .linkedExile srcExpr => some srcExpr
  | .linkedObjects srcExpr => some srcExpr
  | .targetsOf stackObj => some stackObj
  | _ => none

@[noinline] private def evalObjectsFromSingleObj (ops : CharacteristicOps) (g st : Game)
    (env : EvalEnv) (expr : ObjectExpr) (views : Array ObjectView) : Array ObjectView :=
  match expr with
  | .extremum dir metric _ => evalExtremumViews ops st dir metric views
  | .linkedExile srcExpr => evalLinkedExileViews st env views (srcExpr == .this)
  | .linkedObjects _ => evalLinkedObjectsViews st views
  | .targetsOf _ => evalTargetsOfViews g st env views
  | _ => #[]

private def valueExprSingleObj? : ValueExpr → Option ObjectExpr
  | .objectStat _ e | .objectBaseStat _ e | .counterCount _ e | .counterKindCount e
  | .aggregate _ _ e | .basicLandTypeCount e | .distinctManaValueCount e | .maxSameNameCount e
  | .maxSharingCreatureType e
  | .cardTypeCount e | .subtypeCount _ e | .noncreatureSubtypeCount e | .colorCountAmong e
  | .manaSymbols _ e | .manaSpent e _ _ | .castCount _ e | .spellChosenX e
  | .targetCountOf e => some e
  | _ => none

/-- For a bound step/cost object that left the battlefield to another zone,
return its last-known battlefield `EventObject` snapshot (CR 608.2h). -/
private def lkiBeforeLeavingBattlefield (st : Game) (v : ObjectView) : ObjectView :=
  let (oid?, offBf) :=
    match v with
    | .live o => (some o.id, !o.isOnBattlefield)
    | .lki eo => (eo.id, eo.zone != Zone.battlefield)
  if !offBf then v
  else
    match oid? with
    | none => v
    | some oid =>
      match st.events.findSomeRev? (fun (e : GameEvent) =>
          match e.change with
          | .rules (.zone (.moved before after .battlefield dest ..)) =>
            if after.id == some oid && dest != Zone.battlefield then some before else none
          | _ => none) with
      | some before => .lki before
      | none => v

private def objectExprUsesMovedLki : ObjectExpr → Bool
  | .stepObjects _ | .costPaidObjects => true
  | _ => false

@[noinline] private def evalValueFromObjViews (ops : CharacteristicOps) (st : Game)
    (env : EvalEnv) (expr : ValueExpr) (views : Array ObjectView) : Int :=
  match expr with
  | .objectStat kind objExpr =>
    let statViews :=
      if objectExprUsesMovedLki objExpr && (kind == .power || kind == .toughness) then
        views.map (lkiBeforeLeavingBattlefield st)
      else views
    evalObjectStatViews ops st kind statViews
  | .objectBaseStat kind _ =>
    match views[0]? with
    | some v => (viewBaseStatWith? ops st v kind).getD 0
    | none => 0
  | .counterCount kind? objExpr =>
    let ctrViews :=
      if (objExpr == .this && env.sourceSnapshot.any (·.zone == .battlefield)) ||
          objectExprUsesMovedLki objExpr then
        views.map fun v =>
          let v1 := lkiBeforeLeavingBattlefield st v
          match v1 with
          | .live o =>
            if !o.isOnBattlefield && objExpr == .this then
              (env.sourceSnapshot.map ObjectView.lki).getD v1
            else v1
          | .lki _ => v1
      else views
    evalCounterCountViews kind? ctrViews
  | .counterKindCount objExpr =>
    let ctrViews :=
      if (objExpr == .this && env.sourceSnapshot.any (·.zone == .battlefield)) ||
          objectExprUsesMovedLki objExpr then
        views.map fun v =>
          let v1 := lkiBeforeLeavingBattlefield st v
          match v1 with
          | .live o =>
            if !o.isOnBattlefield && objExpr == .this then
              (env.sourceSnapshot.map ObjectView.lki).getD v1
            else v1
          | .lki _ => v1
      else views
    evalCounterKindCountViews ctrViews
  | .aggregate op metric objExpr =>
    let aggViews :=
      if objectExprUsesMovedLki objExpr && (metric == .stat .power || metric == .stat .toughness) then
        views.map (lkiBeforeLeavingBattlefield st)
      else views
    evalAggregateViews ops st op metric aggViews
  | .basicLandTypeCount _ => evalBasicLandTypeCount st views
  | .distinctManaValueCount _ =>
    let mvs := views.foldl (fun acc v =>
      match viewStatWith? ops st v .manaValue with
      | some mv => if acc.contains mv then acc else acc.push mv
      | none => acc) #[]
    Int.ofNat mvs.size
  | .maxSameNameCount _ => evalMaxSameNameCount st views
  | .maxSharingCreatureType _ => evalMaxSharingCreatureType st views
  | .cardTypeCount _ => evalCardTypeCount st views
  | .subtypeCount cat _ => evalSubtypeCount st cat views
  | .noncreatureSubtypeCount _ => evalNoncreatureSubtypeCount st views
  | .colorCountAmong _ => evalColorCountAmong ops st views
  | .manaSymbols cols _ => evalManaSymbols st cols views
  | .manaSpent objsExpr distinctColors fromArtifactOnly =>
    evalManaSpentViews st env views objsExpr distinctColors fromArtifactOnly
  | .castCount kind objsExpr => evalCastCountViews st env views objsExpr kind
  | .spellChosenX _ =>
    match (views[0]? : Option ObjectView) with
    | some (.live o) =>
      Int.ofNat ((o.chosenX.orElse (fun _ => GameEvent.chosenXOf? st.events o.id)).getD 0)
    | some (.lki eo) =>
      Int.ofNat ((eo.chosenX.orElse (fun _ => eo.id.bind (GameEvent.chosenXOf? st.events))).getD 0)
    | none => 0
  | .targetCountOf _ =>
    match (views[0]? : Option ObjectView) with
    | some v => Int.ofNat ((objectTargetsOf? st v).map (·.size) |>.getD 0)
    | none => 0
  | _ => 0

/-! ### Core Unified Mutual Evaluators (Structural Fuel) -/

mutual

private def evalPlayerPredFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (p : PlayerId) (pred : PlayerPred) (allowLost : Bool := false) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    let st := boardState g env
    if !allowLost && !st.stillInGame p then false
    else
      match pred with
      | .all ps => ps.all (fun p' => evalPlayerPredFuel ops g env p p' allowLost fuel)
      | .anyOf ps => ps.any (fun p' => evalPlayerPredFuel ops g env p p' allowLost fuel)
      | .not inner => !evalPlayerPredFuel ops g env p inner allowLost fuel
      | .metric m op rhs =>
        op.eval (evalPlayerMetricSingleWith ops g env m p) (evalValueFuel ops g env rhs fuel)
      | .controls filter minCount =>
        let need := evalValueFuel ops g env minCount fuel
        let subEnv := { env with controller := p }
        let controlled := (evalObjectsFuel ops g subEnv filter.toExpr fuel).filter fun v =>
          viewController? st v == some p
        Int.ofNat controlled.size ≥ need
      | .matchesExpr who => (evalPlayerFuel ops g env who fuel).contains p
      | .isOpponentOf other =>
        let others := evalPlayerFuel ops g env other fuel
        !others.isEmpty && others.all fun q => p != q && !st.areTeammates p q
      | .controlsMoreThan other pred =>
        let countFor (q : PlayerId) : Nat :=
          let subEnv := { env with controller := q }
          let objs := evalInZonesFuel ops g subEnv #[.battlefield] false (st.players.map (·.id)) pred
            (fun v =>
              match viewController? st v with
              | some ctrl => (!v.isLive || st.stillInGame ctrl) && ctrl == q
              | none => false) fuel
          objs.size
        let myCnt := countFor p
        let others := evalPlayerFuel ops g env other fuel
        !others.isEmpty && others.all fun q => myCnt > countFor q
      | .wasDealtDamageThisTurn combatOnly sourcePred? =>
        let (lo, hi) := st.turnEventRange st.turnNumber
        GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
          match e.change with
          | .rules (.damage (.dealt pkts)) =>
            pkts.any fun pkt =>
              pkt.amount > 0 &&
                (!combatOnly || pkt.combat) &&
                (match pkt.recipient with | .player q => q == p | _ => false) &&
                (match sourcePred? with
                 | none => true
                 | some sp => evalObjectPredFuel ops g env (.lki pkt.source) sp {} fuel)
          | _ => false) lo hi
      | other => evalPlayerPredLeaf ops g env st p other

private def matchesPlayerFilterFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pf : PlayerFilter) (p : PlayerId) (allowLost : Bool := false) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    let st := boardState g env
    (allowLost || st.stillInGame p) &&
      matchesPlayerRelation st env pf.relation p allowLost &&
      evalPlayerPredFuel ops g env p pf.pred allowLost fuel

private def evalPlayerFilterFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pf : PlayerFilter) : Nat → Array PlayerId
  | 0 => #[]
  | fuel + 1 =>
    let st := boardState g env
    let ordered := st.playersInOrderFrom st.activePlayer (fun pl => st.stillInGame pl.id)
    ordered.filter fun p =>
      matchesPlayerRelation st env pf.relation p && evalPlayerPredFuel ops g env p pf.pred false fuel

private def evalPlayerFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : PlayerExpr) : Nat → Array PlayerId
  | 0 => #[]
  | fuel + 1 =>
    let st := boardState g env
    match expr with
    | .controllerOf obj => collectControllersOfViews st (evalObjectsFuel ops g env obj fuel)
    | .ownerOf obj => collectOwnersOfViews (evalObjectsFuel ops g env obj fuel)
    | .matching rel pred =>
      let ordered := st.playersInOrderFrom st.activePlayer (fun pl => st.stillInGame pl.id)
      ordered.filter fun p =>
        matchesPlayerRelation st env rel p && evalPlayerPredFuel ops g env p pred false fuel
    | .chosenBy _ _ filter =>
      let legal := evalPlayerFilterFuel ops g env filter fuel
      env.chosenPlayers.filter legal.contains
    | .randomPlayer filter =>
      pickRandomFromLegal ops st env (evalPlayerFilterFuel ops g env filter fuel)
    | other => evalPlayerLeaf ops g env st other

private def evalCombatRoleFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (st : Game) (v : ObjectView) (role : CombatRolePred) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    match role with
    | .attackingPlayer who =>
      match viewAttackingPlayerTarget? v with
      | some dp => (evalPlayerFuel ops g env who fuel).contains dp
      | none => false
    | .attackingPlayerOrPlaneswalker who =>
      match viewAttackingPlayerOrPwController? st v with
      | some dp => (evalPlayerFuel ops g env who fuel).contains dp
      | none => false
    | .blockingObject atkExpr =>
      -- CR 506.4 / 509.1g: once an attacking creature leaves combat (or leaves the
      -- battlefield / phases out), blockers' retained `status.blocking` entries keep them
      -- "blocking creatures" (CR 509.1g) without still counting as blocking that attacker
      -- (matching `CombatQueries.blockersOf`).
      let liveAtkIds := (evalObjectsFuel ops g env atkExpr fuel).filterMap fun av =>
        if evalCombatRoleLeaf st av .attacking then
          match av with
          | .live o => if o.isOnBattlefield || o.isLkiSnapshot then some o.id else none
          | .lki eo => eo.id
        else none
      viewBlockingAnyIn v liveAtkIds
    | .blockedByObject blkExpr =>
      match v.id? with
      | none => false
      | some atkId =>
        evalCombatRoleLeaf st v .attacking &&
          (evalObjectsFuel ops g env blkExpr fuel).any fun bv =>
            viewBlockingAnyIn bv #[atkId]
    | other => evalCombatRoleLeaf st v other

private def buildHoistedPredCtxFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pred : ObjectPred) : Nat → HoistedPredCtx
  | 0 => {}
  | fuel + 1 =>
    let res := collectHoistableRefs pred #[] #[]
    { sameAsRefs := res.1.map (fun r => (r, resolveRefIdsWith ops g env r))
      attachedHostIds := res.2.map (fun h =>
        (h, (evalObjectsFuel ops g env h fuel).filterMap ObjectView.id?)) }

@[noinline] private def evalHasAttachmentPredFuel (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (st : Game) (v : ObjectView) (attFilter : ObjectFilter) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    match v.id? with
    | none => false
    | some oid =>
      if (evalObjectsFuel ops g env attFilter.toExpr fuel).any (fun att => viewAttachedTo? att == some oid) then
        true
      else
        match departedAttachmentsFor? st oid attFilter.zones.zones with
        | none => false
        | some atts =>
          match attFilter.zones.owner with
          | .any =>
            atts.any fun att =>
              ops.ok (Game.lkiEventObjectAsGameObject att) &&
                evalObjectPredFuel ops g env (.lki att) attFilter.pred {} fuel
          | .matching pf =>
            let owners := evalPlayerFilterFuel ops g env pf fuel
            atts.any fun att =>
              ops.ok (Game.lkiEventObjectAsGameObject att) &&
                owners.contains att.owner &&
                evalObjectPredFuel ops g env (.lki att) attFilter.pred {} fuel
          | .ofPlayer pe =>
            let owners := evalPlayerFuel ops g env pe fuel
            atts.any fun att =>
              ops.ok (Game.lkiEventObjectAsGameObject att) &&
                owners.contains att.owner &&
                evalObjectPredFuel ops g env (.lki att) attFilter.pred {} fuel

@[noinline] private def evalTargetsPredFuel (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (st : Game) (v : ObjectView) (tgtExpr : ObjectOrPlayerExpr) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    match objectTargetsOf? st v with
    | none => false
    | some tgts =>
      match tgtExpr with
      | .object oe =>
        targetsContainObjectIds tgts ((evalObjectsFuel ops g env oe fuel).filterMap ObjectView.id?)
      | .player pe =>
        targetsContainPlayerIds tgts (evalPlayerFuel ops g env pe fuel)
      | .either oe pe =>
        targetsContainObjectIds tgts ((evalObjectsFuel ops g env oe fuel).filterMap ObjectView.id?) ||
          targetsContainPlayerIds tgts (evalPlayerFuel ops g env pe fuel)

@[noinline] private def evalObjectHistoryPredFuel (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (st : Game) (v : ObjectView) (hp : ObjectHistoryPred) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    match hp with
    | .dealtDamageThisTurn combatOnly rec? thisTurnOnly =>
      let recMatches (r : DamageRecipient) : Bool :=
        match rec? with
        | none | some .any => true
        | some (.player pf) =>
          match r with
          | .player p => matchesPlayerFilterFuel ops g env pf p false fuel
          | _ => false
        | some (.object { pred := fpred, .. }) =>
          match r with
          | .permanent eo | .battle eo => evalObjectPredFuel ops g env (.lki eo) fpred {} fuel
          | .player _ => false
        | some (.playerOrObject pf { pred := fpred, .. }) =>
          match r with
          | .player p => matchesPlayerFilterFuel ops g env pf p false fuel
          | .permanent eo | .battle eo => evalObjectPredFuel ops g env (.lki eo) fpred {} fuel
      evalDealtDamageThisTurnCore st v combatOnly thisTurnOnly recMatches
    | .receivedCounterThisTurn kind? byPlayer? =>
      let playerMatches? : Option (PlayerId → Bool) :=
        match byPlayer? with
        | none => none
        | some pf => some (fun p => matchesPlayerFilterFuel ops g env pf p false fuel)
      evalReceivedCounterThisTurnCore st v kind? playerMatches?
    | .firstCounterPutThisTurn =>
      evalFirstCounterPutThisTurnCore st v
    | .crewedThisTurn vehicleExpr =>
      match v.id? with
      | none => false
      | some oid =>
        let vehicleIds := (evalObjectsFuel ops g env vehicleExpr fuel).filterMap ObjectView.id?
        if vehicleIds.isEmpty then false
        else
          let (lo, hi) := st.turnEventRange st.turnNumber
          let hi' := min hi st.events.size
          let crewAbilityIds : Array ObjectId := Id.run do
            let mut acc : Array ObjectId := #[]
            for h : i in [lo:hi'] do
              let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
              if e.turn == st.turnNumber then
                match e.change with
                | .rules (.cast (.abilityActivated aid srcSnap _ _)) =>
                  if srcSnap.id.any vehicleIds.contains then
                    acc := pushUnique acc aid
                | _ => pure ()
            return acc
          GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
            match e.change, e.cause? with
            | .rules (.permanent (.tapped eo _)), some (.costPayment .crew _ (some forObj)) =>
              eo.id == some oid && (vehicleIds.contains forObj || crewAbilityIds.contains forObj)
            | _, _ => false) lo hi
    | .wasCrewedByThisTurn crewerExpr =>
      match v.id? with
      | none => false
      | some oid =>
        let crewerIds := (evalObjectsFuel ops g env crewerExpr fuel).filterMap ObjectView.id?
        if crewerIds.isEmpty then false
        else
          let (lo, hi) := st.turnEventRange st.turnNumber
          let hi' := min hi st.events.size
          let crewAbilityIds : Array ObjectId := Id.run do
            let mut acc : Array ObjectId := #[]
            for h : i in [lo:hi'] do
              let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
              if e.turn == st.turnNumber then
                match e.change with
                | .rules (.cast (.abilityActivated aid srcSnap _ _)) =>
                  if srcSnap.id == some oid then
                    acc := pushUnique acc aid
                | _ => pure ()
            return acc
          GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
            match e.change, e.cause? with
            | .rules (.permanent (.tapped eo _)), some (.costPayment .crew _ (some forObj)) =>
              eo.id.any crewerIds.contains && (forObj == oid || crewAbilityIds.contains forObj)
            | _, _ => false) lo hi
    | other => evalObjectHistoryPredLeaf ops env st v other

private def evalObjectPredFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (pred : ObjectPred) (hoist : HoistedPredCtx := {}) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    let st := boardState g env
    match pred with
    | .all ps => ps.all (fun q => evalObjectPredFuel ops g env v q hoist fuel)
    | .any ps => ps.any (fun q => evalObjectPredFuel ops g env v q hoist fuel)
    | .not inner => !evalObjectPredFuel ops g env v inner hoist fuel
    | .stat kind op rhs baseOnly =>
      let lhs? := if baseOnly then viewBaseStatWith? ops st v kind else viewStatWith? ops st v kind
      match lhs? with
      | some lhs => op.eval lhs (evalValueFuel { ops with candidateView? := some v } g env rhs fuel)
      | none => false
    | .combatRole role => evalCombatRoleFuel ops g env st v role fuel
    | .counterCount k? op rhs =>
      op.eval (Int.ofNat (viewCounterCount v k?)) (evalValueFuel ops g env rhs fuel)
    | .controlledBy pf =>
      match viewController? st v with
      | some ctrl => matchesPlayerFilterFuel ops g env pf ctrl (!v.isLive) fuel
      | none => false
    | .ownedBy pf =>
      matchesPlayerFilterFuel ops g env pf v.owner (!v.isLive) fuel
    | .attachedTo hostExpr wasAttachedToLki =>
      let hostIds :=
        match hoist.attachedHostIds.find? (·.1 == hostExpr) with
        | some (_, cached) => cached
        | none => (evalObjectsFuel ops g env hostExpr fuel).filterMap ObjectView.id?
      evalAttachedToHostIds st v hostIds ||
        (wasAttachedToLki &&
          match v.id? with
          | some vid =>
            hostIds.any fun hid =>
              (st.departedOrPhasedOutAttachments? hid).any fun atts =>
                atts.any (·.id == some vid)
          | none => false)
    | .attachedToPlayer pf =>
      match viewAttachedToPlayer? v with
      | some p => matchesPlayerFilterFuel ops g env pf p false fuel
      | none => false
    | .hasAttachment f => evalHasAttachmentPredFuel ops g env st v f fuel
    | .targets tgtExpr => evalTargetsPredFuel ops g env st v tgtExpr fuel
    | .shares ch withExpr =>
      let rawOthers := evalObjectsFuel ops g env withExpr fuel
      let others :=
        if objectExprUsesMovedLki withExpr then rawOthers.map (lkiBeforeLeavingBattlefield st)
        else rawOthers
      evalSharesWith ops st v ch others
    | .history hp => evalObjectHistoryPredFuel ops g env st v hp fuel
    | .unlessBracketRemoved idx inner =>
      let removed :=
        match sourceViewWith? ops g env with
        | some (.live so) => so.status.removedCleaveBrackets.contains idx
        | _ => false
      if removed then true else evalObjectPredFuel ops g env v inner hoist fuel
    | other => evalObjectPredLeaf ops g env st v hoist other

private def evalInZonesFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (zones : Array ZoneKind) (restrictOwner : Bool) (owners : Array PlayerId)
    (pred : ObjectPred) (extraFilter : ObjectView → Bool) : Nat → Array ObjectView
  | 0 => #[]
  | fuel + 1 =>
    let st := boardState g env
    let allowPhased := predMentionsPhasedOut pred
    let attHostExprs :=
      if !allowPhased && zones.contains .battlefield then attachedToHostExprs pred else #[]
    let preHoist? : Option HoistedPredCtx :=
      if !attHostExprs.isEmpty then some (buildHoistedPredCtxFuel ops g env pred fuel) else none
    let (lkiAtts, lkiAttIds) : Array EventObject × Array ObjectId :=
      if attHostExprs.isEmpty then (#[], #[])
      else
        let hostIds : Array ObjectId :=
          attHostExprs.foldl (fun acc hostExpr =>
            let hids :=
              match preHoist?.bind (fun h => h.attachedHostIds.find? (·.1 == hostExpr)) with
              | some (_, cached) => cached
              | none => (evalObjectsFuel ops g env hostExpr fuel).filterMap ObjectView.id?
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
            buildHoistedPredCtxFuel ops g env pred fuel
          else {}
      let filtered := candidates.filter (fun v => evalObjectPredFuel ops g env v pred hoist fuel && extraFilter v)
      if !hasLki && zones.size == 1 && (!restrictOwner || owners.size ≤ 1) then filtered
      else dedupViews filtered

private def evalObjectsFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : ObjectExpr) : Nat → Array ObjectView
  | 0 => #[]
  | fuel + 1 =>
    let st := boardState g env
    match objectExprSingleObj? expr with
    | some sub => evalObjectsFromSingleObj ops g st env expr (evalObjectsFuel ops g env sub fuel)
    | none =>
      match expr with
      | .inZones { zones := zks, owner := .any } pred =>
        evalInZonesFuel ops g env zks false (st.players.map (·.id)) pred (fun _ => true) fuel
      | .inZones { zones := zks, owner := .matching pf } pred =>
        evalInZonesFuel ops g env zks true (evalPlayerFilterFuel ops g env pf fuel) pred (fun _ => true) fuel
      | .inZones { zones := zks, owner := .ofPlayer pe } pred =>
        evalInZonesFuel ops g env zks true (evalPlayerFuel ops g env pe fuel) pred (fun _ => true) fuel
      | .topOfLibrary ownerExpr countExpr =>
        let n := (evalValueFuel ops g env countExpr fuel).toNat
        if n == 0 then #[]
        else collectTopOfLibrary st (evalPlayerFuel ops g env ownerExpr fuel) n
      | .bottomOfLibrary ownerExpr countExpr =>
        let n := (evalValueFuel ops g env countExpr fuel).toNat
        if n == 0 then #[]
        else collectBottomOfLibrary st (evalPlayerFuel ops g env ownerExpr fuel) n
      | .triggerBand =>
        let trigViews := resolveRefViewsWith ops g env .triggerSubject
        let bandIds : Array Nat := trigViews.filterMap fun
          | .live o => o.status.bandingGroup
          | .lki _ => none
        if bandIds.isEmpty then trigViews
        else
          st.battlefield.filterMap fun o =>
            if o.status.attacking && o.status.bandingGroup.any bandIds.contains then some (.live o) else none
      | .union es =>
        dedupViews (es.foldl (fun acc e => acc ++ evalObjectsFuel ops g env e fuel) #[])
      | .diff lhs rhs =>
        evalDiffViews (evalObjectsFuel ops g env lhs fuel) (evalObjectsFuel ops g env rhs fuel)
      | .spellsCastThisTurn pf beforeTriggerSubject =>
        let ps := evalPlayerFilterFuel ops g env pf fuel
        if ps.isEmpty then #[]
        else
          let (lo, hi) := st.turnEventRange st.turnNumber
          let stopId? : Option ObjectId :=
            if beforeTriggerSubject then
              env.triggerSubjectId.map (GameEvent.stackSpellIdOf st.events)
            else none
          let hi' := min hi st.events.size
          let raw : Array ObjectView := Id.run do
            let mut acc : Array ObjectView := #[]
            for h : i in [lo:hi'] do
              let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
              if e.turn == st.turnNumber then
                match e.change with
                | .rules (.cast (.spellCast spellSnap q _)) =>
                  if stopId?.isSome && spellSnap.id == stopId? then
                    return acc
                  if ps.contains q then
                    acc := acc.push (.lki spellSnap)
                | _ => pure ()
            return acc
          dedupViews raw
      | .filter inner pred =>
        let xs := evalObjectsFuel ops g env inner fuel
        if xs.isEmpty then #[]
        else
          let hoist :=
            if xs.size >= 2 && predHasHoistableRefs pred then buildHoistedPredCtxFuel ops g env pred fuel
            else {}
          xs.filter (fun v => evalObjectPredFuel ops g env v pred hoist fuel)
      | other => evalObjectsLeaf ops g env st other

private def evalValueFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : ValueExpr) : Nat → Int
  | 0 => 0
  | fuel + 1 =>
    let st := boardState g env
    match valueExprSingleObj? expr with
    | some objExpr => evalValueFromObjViews ops st env expr (evalObjectsFuel ops g env objExpr fuel)
    | none =>
      match expr with
      | .playerMetric m whoExpr =>
        (evalPlayerFuel ops g env whoExpr fuel).foldl
          (fun acc p => acc + evalPlayerMetricSingleWith ops g env m p) 0
      | .maxControlled who pred =>
        let ps := evalPlayerFilterFuel ops g env who fuel
        if ps.isEmpty then 0
        else
          let allowPhased := predMentionsPhasedOut pred
          let bf := if allowPhased then st.zoneObjects .battlefield else st.battlefield
          if bf.isEmpty then 0
          else
            let hoist :=
              if bf.size >= 2 && predHasHoistableRefs pred then buildHoistedPredCtxFuel ops g env pred fuel
              else {}
            countMaxControlledByPlayer ops st ps bf (fun o =>
              evalObjectPredFuel ops g env (.live o) pred hoist fuel)
      | .countSacrificedThisTurn who pred excludeCostPaid =>
        let pids := evalPlayerFuel ops g env who fuel
        if pids.isEmpty then 0
        else
          countSacrificedWith st env pids excludeCostPaid (fun i before =>
            evalObjectPredFuel ops g { env with eventIdx? := some i } (.lki before) pred {} fuel)
      | .countTurnEvents kind who pred =>
        let pids : Array PlayerId :=
          if who.pred == .any then
            st.players.filterMap fun pl =>
              let relOk :=
                match who.relation with
                | .you => pl.id == env.controller
                | .opponent => pl.id != env.controller && !st.areTeammates env.controller pl.id
                | .teammate => st.areTeammates env.controller pl.id
                | .yourTeam => pl.id == env.controller || st.areTeammates env.controller pl.id
                | .anyPlayer => true
              if relOk then some pl.id else none
          else evalPlayerFilterFuel ops g env who fuel
        if pids.isEmpty then 0
        else
          countTurnEventsWith st kind pids (who == .any) (fun i snap =>
            evalObjectPredFuel ops g { env with eventIdx? := some i } (.lki snap) pred {} fuel)
      | .binary op a b => op.eval (evalValueFuel ops g env a fuel) (evalValueFuel ops g env b fuel)
      | other => evalValueLeaf ops g env st other

end

/-! ### Public Entry Points (Structural AST-Depth Fuel) -/

/-- Structural recursion depth bound for pure expression evaluation.
Fuel decreases strictly with AST nesting depth (never with battlefield size,
player count, or event count), so any realistic or deeply nested card AST
terminates long before reaching zero while eliminating well-founded `PSum`
packing and `.attach` overhead. -/
private def defaultEvalFuel : Nat := 4096

/-- Evaluate `PlayerPred` on a specific player `p` under `ops`. -/
def evalPlayerPredWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (p : PlayerId) (pred : PlayerPred) (allowLost : Bool := false) : Bool :=
  evalPlayerPredFuel ops g env p pred allowLost defaultEvalFuel

/-- Whether living player `p` (or a departed player when `allowLost` is set for
LKI permanent queries) satisfies `pf` under `(ops, env)`. -/
def matchesPlayerFilterWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pf : PlayerFilter) (p : PlayerId) (allowLost : Bool := false) : Bool :=
  matchesPlayerFilterFuel ops g env pf p allowLost defaultEvalFuel

/-- Evaluate a `PlayerFilter` to living players in APNAP turn order (CR 101.4 / 800.4). -/
def evalPlayerFilterWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pf : PlayerFilter) : Array PlayerId :=
  evalPlayerFilterFuel ops g env pf defaultEvalFuel

/-- Evaluate a `PlayerExpr` to zero, one, or more `PlayerId`s under `ops`. -/
def evalPlayerWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : PlayerExpr) : Array PlayerId :=
  evalPlayerFuel ops g env expr defaultEvalFuel

/-- Pre-evaluate hoistable `sameAs`/`otherThan` and `attachedTo` subexpressions of `pred`. -/
def buildHoistedPredCtx (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pred : ObjectPred) : HoistedPredCtx :=
  buildHoistedPredCtxFuel ops g env pred defaultEvalFuel

/-- Evaluate `ObjectPred` on an `ObjectView` (live or LKI) under `ops`. -/
def evalObjectPredWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (pred : ObjectPred) (hoist : HoistedPredCtx := {}) : Bool :=
  evalObjectPredFuel ops g env v pred hoist defaultEvalFuel

/-- Evaluate an `ObjectExpr` to an ordered array of `ObjectView`s (live or LKI) under `ops`. -/
def evalObjectsWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : ObjectExpr) : Array ObjectView :=
  evalObjectsFuel ops g env expr defaultEvalFuel

/-- Evaluate a `ValueExpr` to an `Int` under `ops` (CR 107.1–2 / 608.2h). -/
def evalValueWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : ValueExpr) : Int :=
  evalValueFuel ops g env expr defaultEvalFuel

/-- CR 702.125a–b / CR 102.2–3: Evaluating `ValueExpr.playerMetric .opponentsCount .you`
without a look-back state override yields `Int.ofNat (g.livingOpponents env.controller).size`
when `env.controller` is still in the game, and `0` otherwise. -/
theorem evalValueWith_playerMetric_opponentsCount_you (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (hlb : env.lookBackState? = none) :
    evalValueWith ops g env (.playerMetric .opponentsCount .you) =
      if g.stillInGame env.controller then Int.ofNat (g.livingOpponents env.controller).size
      else 0 := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change (evalPlayerFuel ops g env .you 4095).foldl
      (fun acc p => acc + evalPlayerMetricSingleWith ops g env .opponentsCount p) 0 = _
  rw [evalPlayerFuel.eq_def]
  change (evalPlayerLeaf ops g env (boardState g env) .you).foldl
      (fun acc p => acc + evalPlayerMetricSingleWith ops g env .opponentsCount p) 0 = _
  have hst : boardState g env = g := by simp [boardState, hlb]
  rw [hst]
  unfold evalPlayerLeaf
  dsimp only
  cases hlive : g.stillInGame env.controller with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    rw [← Array.foldl_toList]
    simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
    unfold evalPlayerMetricSingleWith
    simp [hst]

/-- CR 702.41a: Evaluating `ValueExpr.aggregate .count .one objExpr` always produces a
non-negative integer count `Int.ofNat n`. -/
theorem evalValueWith_aggregate_count_nonneg (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (objExpr : ObjectExpr) :
    0 ≤ evalValueWith ops g env (.aggregate .count .one objExpr) := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change 0 ≤ evalValueFromObjViews ops (boardState g env) env
    (.aggregate .count .one objExpr) (evalObjectsFuel ops g env objExpr 4095)
  unfold evalValueFromObjViews evalAggregateViews
  exact Int.natCast_nonneg _

private theorem array_forIn_push_live (bf : Array GameObject) (init : Array ObjectView) :
    (ForIn.forIn (m := Id) bf init fun o acc =>
      pure (ForInStep.yield (acc.push (ObjectView.live o)))) =
      init ++ bf.map ObjectView.live := by
  have h : ∀ (xs : List GameObject) (acc : Array ObjectView),
      (ForIn.forIn (m := Id) xs acc fun o a =>
        pure (ForInStep.yield (a.push (ObjectView.live o)))) =
        acc ++ (xs.map ObjectView.live).toArray := by
    intro xs
    induction xs with
    | nil => intro acc; simp [ForIn.forIn, Pure.pure]
    | cons x rest ih =>
      intro acc
      rw [List.forIn_cons]
      change (ForIn.forIn (m := Id) rest (acc.push (ObjectView.live x)) fun o a =>
        pure (ForInStep.yield (a.push (ObjectView.live o)))) = _
      rw [ih]
      apply Array.ext'
      simp
  rw [← Array.forIn_toList]
  have h0 := h bf.toList init
  rw [h0]
  apply Array.ext'
  simp

private theorem collectInZonesCandidates_battlefield_clean (ops : CharacteristicOps)
    (st : Game) (env : EvalEnv) (owners : Array PlayerId)
    (hlki : env.lkiObjects = #[]) (hok : ∀ o, ops.ok o = true) :
    collectInZonesCandidates ops st env #[.battlefield] false owners false #[] #[] =
      (st.battlefield.map ObjectView.live, false) := by
  unfold collectInZonesCandidates
  rw [hlki]
  have hflt : ((#[] : Array (ObjectId × EventObject)).filter fun x =>
      x.2.zone == .battlefield && (!x.2.phasedOut || false) &&
        (!false || owners.contains x.2.owner) &&
        ops.ok (Game.lkiEventObjectAsGameObject x.2)) = #[] := rfl
  simp only [Id.run, Bool.not_false, Bool.true_or, Bool.false_eq_true,
    ↓reduceIte, Array.isEmpty_empty, Bool.not_true]
  rw [← Array.forIn_toList, List.toList_toArray, List.forIn_cons]
  dsimp only [Bind.bind, Pure.pure]
  have hbody : ∀ (o : GameObject) (acc : Array ObjectView),
      (if (ops.ok o && !(o.attachedTo.isNone && (#[] : Array ObjectId).contains o.id) &&
          !((#[] : Array (ObjectId × EventObject)).filter fun x =>
            x.2.zone == .battlefield && (!x.2.phasedOut || false) &&
              (!false || owners.contains x.2.owner) &&
              ops.ok (Game.lkiEventObjectAsGameObject x.2)).any (·.1 == o.id)) = true then
        pure (ForInStep.yield (acc.push (ObjectView.live o)))
      else pure (ForInStep.yield acc) : Id (ForInStep (Array ObjectView))) =
      pure (ForInStep.yield (acc.push (ObjectView.live o))) := fun o acc => by
    have hc : (#[] : Array ObjectId).contains o.id = false := by simp
    rw [hflt]
    simp [hok o, hc]
  have hloop : (ForIn.forIn (m := Id) st.battlefield (#[] : Array ObjectView) fun o acc =>
      if (ops.ok o && !(o.attachedTo.isNone && (#[] : Array ObjectId).contains o.id) &&
          !((#[] : Array (ObjectId × EventObject)).filter fun x =>
            x.2.zone == .battlefield && (!x.2.phasedOut || false) &&
              (!false || owners.contains x.2.owner) &&
              ops.ok (Game.lkiEventObjectAsGameObject x.2)).any (·.1 == o.id)) = true then
        pure (ForInStep.yield (acc.push (ObjectView.live o)))
      else pure (ForInStep.yield acc)) =
      st.battlefield.map ObjectView.live := by
    have hfun : (fun (o : GameObject) (acc : Array ObjectView) =>
        (if (ops.ok o && !(o.attachedTo.isNone && (#[] : Array ObjectId).contains o.id) &&
            !((#[] : Array (ObjectId × EventObject)).filter fun x =>
              x.2.zone == .battlefield && (!x.2.phasedOut || false) &&
                (!false || owners.contains x.2.owner) &&
                ops.ok (Game.lkiEventObjectAsGameObject x.2)).any (·.1 == o.id)) = true then
          pure (ForInStep.yield (acc.push (ObjectView.live o)))
        else pure (ForInStep.yield acc) : Id (ForInStep (Array ObjectView)))) =
        (fun o acc => pure (ForInStep.yield (acc.push (ObjectView.live o)))) := by
      funext o acc; exact hbody o acc
    rw [hfun, array_forIn_push_live]
    simp
  simp only [Bool.and_true, List.forIn_nil]
  have hloop2 : (ForIn.forIn (m := Id) st.battlefield (#[] : Array ObjectView) fun o acc =>
      if (ops.ok o && !(o.attachedTo.isNone && (#[] : Array ObjectId).contains o.id) &&
          !(#[] : Array (ObjectId × EventObject)).any (·.1 == o.id)) = true then
        pure (ForInStep.yield (acc.push (ObjectView.live o)))
      else pure (ForInStep.yield acc)) =
      st.battlefield.map ObjectView.live := by
    rw [hflt] at hloop
    exact hloop
  change ((ForIn.forIn (m := Id) st.battlefield (#[] : Array ObjectView) fun o acc =>
      if (ops.ok o && !(o.attachedTo.isNone && (#[] : Array ObjectId).contains o.id) &&
          !(#[] : Array (ObjectId × EventObject)).any (·.1 == o.id)) = true then
        pure (ForInStep.yield (acc.push (ObjectView.live o)))
      else pure (ForInStep.yield acc)), false) = _
  rw [hloop2]

private theorem evalValueWith_aggregate_count_battlefield_pred (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (pred : ObjectPred)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true)
    (hph : predMentionsPhasedOut pred = false)
    (hatt : attachedToHostExprs pred = #[])
    (hhoist : predHasHoistableRefs pred = false) :
    evalValueWith ops g env (.aggregate .count .one (.inZones .battlefield pred)) =
      Int.ofNat (g.battlefield.filter (fun o =>
        evalObjectPredFuel ops g env (.live o) pred {} 4093)).size := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change evalValueFromObjViews ops (boardState g env) env
      (.aggregate .count .one (.inZones .battlefield pred))
      (evalObjectsFuel ops g env (.inZones .battlefield pred) 4095) = _
  unfold evalValueFromObjViews evalAggregateViews
  dsimp only
  have hst : boardState g env = g := by simp [boardState, hlb]
  rw [evalObjectsFuel.eq_def]
  change Int.ofNat (evalInZonesFuel ops g env #[.battlefield] false
    ((boardState g env).players.map (·.id)) pred (fun _ => true) 4094).size = _
  rw [evalInZonesFuel.eq_def]
  dsimp only
  have hcb : (#[ZoneKind.battlefield].contains ZoneKind.battlefield) = true := by simp; rfl
  rw [hst, hph, hcb, hatt, hhoist]
  simp only [Bool.not_false, Bool.true_and, ↓reduceIte, Array.isEmpty_empty,
    collectInZonesCandidates_battlefield_clean ops g env _ hlki hok,
    Bool.and_false, Bool.false_eq_true]
  cases hbf : (g.battlefield.map ObjectView.live).isEmpty with
  | true =>
    have hempty : g.battlefield.map ObjectView.live = #[] := Array.isEmpty_iff.mp hbf
    have hsz0 : g.battlefield.size = 0 := by
      have h1 := congrArg Array.size hempty
      simpa using h1
    have hbf0 : g.battlefield = #[] := Array.eq_empty_of_size_eq_zero hsz0
    simp [hbf0]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.true_or, Bool.not_true]
    have hsz : (#[ZoneKind.battlefield].size == 1) = true := rfl
    simp only [hsz, ↓reduceIte]
    congr 1
    rw [Array.filter_map, Array.size_map]
    rfl

private theorem playerId_beq_self_ev (p : PlayerId) : (p == p) = true := by
  cases p; rename_i i; change (i == i) = true; exact beq_self_eq_true i

private theorem playerId_beq_false_of_ne_ev {a b : PlayerId} (h : a ≠ b) : (a == b) = false := by
  cases a; cases b; rename_i i j
  have hij : i ≠ j := fun heq => h (congrArg PlayerId.mk heq)
  change (i == j) = false
  exact beq_false_of_ne hij

private theorem evalObjectPredFuel_controlledBy_you (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (o : GameObject) (hoist : HoistedPredCtx) (fuel : Nat)
    (hlb : env.lookBackState? = none) :
    evalObjectPredFuel ops g env (.live o) (.controlledBy .you) hoist (fuel + 3) =
      (g.stillInGame env.controller && g.controllerOf o == some env.controller) := by
  have hst : boardState g env = g := by simp [boardState, hlb]
  rw [evalObjectPredFuel.eq_def]
  dsimp only [viewController?]
  rw [hst]
  cases hc : g.controllerOf o with
  | none =>
    have hnone : ((none : Option PlayerId) == some env.controller) = false := rfl
    simp [hnone]
  | some ctrl =>
    dsimp only
    rw [matchesPlayerFilterFuel.eq_def]
    dsimp only [ObjectView.isLive, Bool.not_true, Bool.false_or, PlayerFilter.you]
    rw [hst]
    rw [evalPlayerPredFuel.eq_def]
    dsimp only
    rw [hst]
    have hleaf : evalPlayerPredLeaf ops g env g ctrl PlayerPred.any = true := rfl
    rw [hleaf]
    unfold matchesPlayerRelation
    cases hctrl : g.stillInGame ctrl with
    | false =>
      by_cases heq : ctrl = env.controller
      · subst heq; simp [hctrl]
      · have hne : (some ctrl == some env.controller) = false := by
          change (ctrl == env.controller) = false
          exact playerId_beq_false_of_ne_ev heq
        simp [hne]
    | true =>
      by_cases heq : ctrl = env.controller
      · subst heq
        have hself : (env.controller == env.controller) = true := playerId_beq_self_ev env.controller
        have hsomeself : (some env.controller == some env.controller) = true := hself
        simp [hself, hsomeself, hctrl]
      · have hne1 : (ctrl == env.controller) = false := playerId_beq_false_of_ne_ev heq
        have hne2 : (some ctrl == some env.controller) = false := hne1
        simp [hne1, hne2]

private theorem evalObjectPredFuel_all_two (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (v : ObjectView) (p1 p2 : ObjectPred)
    (hoist : HoistedPredCtx) (fuel : Nat) :
    evalObjectPredFuel ops g env v (.all #[p1, p2]) hoist (fuel + 1) =
      (evalObjectPredFuel ops g env v p1 hoist fuel &&
        evalObjectPredFuel ops g env v p2 hoist fuel) := by
  rw [evalObjectPredFuel.eq_def]
  simp only [← Array.all_toList, List.all_cons, List.all_nil, Bool.and_true]

private theorem evalObjectPredFuel_all_three (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (v : ObjectView) (p1 p2 p3 : ObjectPred)
    (hoist : HoistedPredCtx) (fuel : Nat) :
    evalObjectPredFuel ops g env v (.all #[p1, p2, p3]) hoist (fuel + 1) =
      (evalObjectPredFuel ops g env v p1 hoist fuel &&
        evalObjectPredFuel ops g env v p2 hoist fuel &&
        evalObjectPredFuel ops g env v p3 hoist fuel) := by
  rw [evalObjectPredFuel.eq_def]
  simp only [← Array.all_toList, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

private theorem predMentionsPhasedOut_all_two (p1 p2 : ObjectPred)
    (h1 : predMentionsPhasedOut p1 = false) (h2 : predMentionsPhasedOut p2 = false) :
    predMentionsPhasedOut (.all #[p1, p2]) = false := by
  rw [predMentionsPhasedOut]
  simp [h1, h2]

private theorem attachedToHostExprs_all_two (p1 p2 : ObjectPred)
    (h1 : attachedToHostExprs p1 = #[]) (h2 : attachedToHostExprs p2 = #[]) :
    attachedToHostExprs (.all #[p1, p2]) = #[] := by
  rw [attachedToHostExprs]
  simp [h1, h2]

private theorem predHasHoistableRefs_all_two (p1 p2 : ObjectPred)
    (h1 : predHasHoistableRefs p1 = false) (h2 : predHasHoistableRefs p2 = false) :
    predHasHoistableRefs (.all #[p1, p2]) = false := by
  rw [predHasHoistableRefs]
  simp [h1, h2]

private theorem predMentionsPhasedOut_controlledBy_you :
    predMentionsPhasedOut (.controlledBy .you) = false := by
  rw [predMentionsPhasedOut.eq_def]

private theorem attachedToHostExprs_controlledBy_you :
    attachedToHostExprs (.controlledBy .you) = #[] := by
  rw [attachedToHostExprs.eq_def]

private theorem predHasHoistableRefs_controlledBy_you :
    predHasHoistableRefs (.controlledBy .you) = false := by
  rw [predHasHoistableRefs.eq_def]

/-- CR 702.41a: Evaluating `Affinity for [card type]` (e.g., artifacts, creatures, planeswalkers)
counts the exact number of phased-in battlefield permanents of type `ct` controlled by the
living caster `env.controller`. -/
theorem evalValueWith_aggregate_count_battlefield_hasType_you (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (ct : CardType)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) :
    evalValueWith ops g env
        (.aggregate .count .one (.inZones .battlefield (.all #[.hasType ct, .controlledBy .you]))) =
      Int.ofNat (g.battlefield.filter (fun o =>
        (g.types o).contains ct &&
          (g.stillInGame env.controller && g.controllerOf o == some env.controller))).size := by
  have hph : predMentionsPhasedOut (.all #[.hasType ct, .controlledBy .you]) = false :=
    predMentionsPhasedOut_all_two _ _ (by rw [predMentionsPhasedOut.eq_def])
      predMentionsPhasedOut_controlledBy_you
  have hatt : attachedToHostExprs (.all #[.hasType ct, .controlledBy .you]) = #[] :=
    attachedToHostExprs_all_two _ _ (by rw [attachedToHostExprs.eq_def])
      attachedToHostExprs_controlledBy_you
  have hhoist : predHasHoistableRefs (.all #[.hasType ct, .controlledBy .you]) = false :=
    predHasHoistableRefs_all_two _ _ (by rw [predHasHoistableRefs.eq_def])
      predHasHoistableRefs_controlledBy_you
  rw [evalValueWith_aggregate_count_battlefield_pred ops g env _ hlb hlki hok hph hatt hhoist]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasType ct, .controlledBy .you]) {} 4093) =
      (fun o => (g.types o).contains ct &&
        (g.stillInGame env.controller && g.controllerOf o == some env.controller)) := by
    funext o
    rw [evalObjectPredFuel_all_two ops g env (.live o) (.hasType ct) (.controlledBy .you) {} 4092,
      evalObjectPredFuel_controlledBy_you ops g env o {} 4089 hlb]
    rw [evalObjectPredFuel.eq_def]
    simp [evalObjectPredLeaf, viewTypes, hst]
  rw [hfn]

/-- CR 702.41a: Evaluating `Affinity for [subtype]` (e.g., Islands, Plains, Elves, Birds, Towns,
Auras) counts the exact number of phased-in battlefield permanents with subtype `sub` controlled
by the living caster `env.controller`. -/
theorem evalValueWith_aggregate_count_battlefield_hasSubtype_you (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (sub : CardSubtype)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) :
    evalValueWith ops g env
        (.aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal sub), .controlledBy .you]))) =
      Int.ofNat (g.battlefield.filter (fun o =>
        g.hasSubtype o sub &&
          (g.stillInGame env.controller && g.controllerOf o == some env.controller))).size := by
  have hph : predMentionsPhasedOut (.all #[.hasSubtype (.literal sub), .controlledBy .you]) = false :=
    predMentionsPhasedOut_all_two _ _ (by rw [predMentionsPhasedOut.eq_def])
      predMentionsPhasedOut_controlledBy_you
  have hatt : attachedToHostExprs (.all #[.hasSubtype (.literal sub), .controlledBy .you]) = #[] :=
    attachedToHostExprs_all_two _ _ (by rw [attachedToHostExprs.eq_def])
      attachedToHostExprs_controlledBy_you
  have hhoist : predHasHoistableRefs (.all #[.hasSubtype (.literal sub), .controlledBy .you]) = false :=
    predHasHoistableRefs_all_two _ _ (by rw [predHasHoistableRefs.eq_def])
      predHasHoistableRefs_controlledBy_you
  rw [evalValueWith_aggregate_count_battlefield_pred ops g env _ hlb hlki hok hph hatt hhoist]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasSubtype (.literal sub), .controlledBy .you]) {} 4093) =
      (fun o => g.hasSubtype o sub &&
        (g.stillInGame env.controller && g.controllerOf o == some env.controller)) := by
    funext o
    rw [evalObjectPredFuel_all_two ops g env (.live o) (.hasSubtype (.literal sub)) (.controlledBy .you) {} 4092,
      evalObjectPredFuel_controlledBy_you ops g env o {} 4089 hlb]
    rw [evalObjectPredFuel.eq_def]
    simp [evalObjectPredLeaf, viewHasSubtype, hst]
  rw [hfn]

/-- CR 702.41a: Evaluating compound two-type Affinity (e.g., `Affinity for artifact creatures`)
counts the exact number of phased-in battlefield permanents having both `ct1` and `ct2`
controlled by the living caster `env.controller`. -/
theorem evalValueWith_aggregate_count_battlefield_twoTypes_you (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (ct1 ct2 : CardType)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) :
    evalValueWith ops g env
        (.aggregate .count .one (.inZones .battlefield (.all #[.hasType ct1, .hasType ct2, .controlledBy .you]))) =
      Int.ofNat (g.battlefield.filter (fun o =>
        (g.types o).contains ct1 && (g.types o).contains ct2 &&
          (g.stillInGame env.controller && g.controllerOf o == some env.controller))).size := by
  have hph : predMentionsPhasedOut (.all #[.hasType ct1, .hasType ct2, .controlledBy .you]) = false := by
    rw [predMentionsPhasedOut]
    have h1 : predMentionsPhasedOut (.hasType ct1) = false := by rw [predMentionsPhasedOut.eq_def]
    have h2 : predMentionsPhasedOut (.hasType ct2) = false := by rw [predMentionsPhasedOut.eq_def]
    simp [h1, h2, predMentionsPhasedOut_controlledBy_you]
  have hatt : attachedToHostExprs (.all #[.hasType ct1, .hasType ct2, .controlledBy .you]) = #[] := by
    rw [attachedToHostExprs]
    have h1 : attachedToHostExprs (.hasType ct1) = #[] := by rw [attachedToHostExprs.eq_def]
    have h2 : attachedToHostExprs (.hasType ct2) = #[] := by rw [attachedToHostExprs.eq_def]
    simp [h1, h2, attachedToHostExprs_controlledBy_you]
  have hhoist : predHasHoistableRefs (.all #[.hasType ct1, .hasType ct2, .controlledBy .you]) = false := by
    rw [predHasHoistableRefs]
    have h1 : predHasHoistableRefs (.hasType ct1) = false := by rw [predHasHoistableRefs.eq_def]
    have h2 : predHasHoistableRefs (.hasType ct2) = false := by rw [predHasHoistableRefs.eq_def]
    simp [h1, h2, predHasHoistableRefs_controlledBy_you]
  rw [evalValueWith_aggregate_count_battlefield_pred ops g env _ hlb hlki hok hph hatt hhoist]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasType ct1, .hasType ct2, .controlledBy .you]) {} 4093) =
      (fun o => (g.types o).contains ct1 && (g.types o).contains ct2 &&
        (g.stillInGame env.controller && g.controllerOf o == some env.controller)) := by
    funext o
    rw [evalObjectPredFuel_all_three ops g env (.live o) (.hasType ct1) (.hasType ct2) (.controlledBy .you) {} 4092,
      evalObjectPredFuel_controlledBy_you ops g env o {} 4089 hlb]
    have ht1 : evalObjectPredFuel ops g env (.live o) (.hasType ct1) {} 4092 = (g.types o).contains ct1 := by
      rw [evalObjectPredFuel.eq_def]; simp [evalObjectPredLeaf, viewTypes, hst]
    have ht2 : evalObjectPredFuel ops g env (.live o) (.hasType ct2) {} 4092 = (g.types o).contains ct2 := by
      rw [evalObjectPredFuel.eq_def]; simp [evalObjectPredLeaf, viewTypes, hst]
    rw [ht1, ht2]
  rw [hfn]

/-- CR 702.41a: Evaluating `Affinity for [supertype]` counts the exact number of phased-in
battlefield permanents with supertype `sup` controlled by the living caster `env.controller`. -/
theorem evalValueWith_aggregate_count_battlefield_hasSupertype_you (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (sup : Supertype)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) :
    evalValueWith ops g env
        (.aggregate .count .one (.inZones .battlefield (.all #[.hasSupertype sup, .controlledBy .you]))) =
      Int.ofNat (g.battlefield.filter (fun o =>
        (g.supertypes o).contains sup &&
          (g.stillInGame env.controller && g.controllerOf o == some env.controller))).size := by
  have hph : predMentionsPhasedOut (.all #[.hasSupertype sup, .controlledBy .you]) = false :=
    predMentionsPhasedOut_all_two _ _ (by rw [predMentionsPhasedOut.eq_def])
      predMentionsPhasedOut_controlledBy_you
  have hatt : attachedToHostExprs (.all #[.hasSupertype sup, .controlledBy .you]) = #[] :=
    attachedToHostExprs_all_two _ _ (by rw [attachedToHostExprs.eq_def])
      attachedToHostExprs_controlledBy_you
  have hhoist : predHasHoistableRefs (.all #[.hasSupertype sup, .controlledBy .you]) = false :=
    predHasHoistableRefs_all_two _ _ (by rw [predHasHoistableRefs.eq_def])
      predHasHoistableRefs_controlledBy_you
  rw [evalValueWith_aggregate_count_battlefield_pred ops g env _ hlb hlki hok hph hatt hhoist]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasSupertype sup, .controlledBy .you]) {} 4093) =
      (fun o => (g.supertypes o).contains sup &&
        (g.stillInGame env.controller && g.controllerOf o == some env.controller)) := by
    funext o
    rw [evalObjectPredFuel_all_two ops g env (.live o) (.hasSupertype sup) (.controlledBy .you) {} 4092,
      evalObjectPredFuel_controlledBy_you ops g env o {} 4089 hlb]
    rw [evalObjectPredFuel.eq_def]
    simp [evalObjectPredLeaf, viewSupertypes, hst]
  rw [hfn]

/-- CR 702.41a: Evaluating `Affinity for [color]` counts the exact number of phased-in
battlefield permanents of color `c` controlled by the living caster `env.controller`. -/
theorem evalValueWith_aggregate_count_battlefield_hasColor_you (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (c : Color)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) :
    evalValueWith ops g env
        (.aggregate .count .one (.inZones .battlefield (.all #[.hasColor (.literal c), .controlledBy .you]))) =
      Int.ofNat (g.battlefield.filter (fun o =>
        (viewColorsWith ops g (.live o)).contains c &&
          (g.stillInGame env.controller && g.controllerOf o == some env.controller))).size := by
  have hph : predMentionsPhasedOut (.all #[.hasColor (.literal c), .controlledBy .you]) = false :=
    predMentionsPhasedOut_all_two _ _ (by rw [predMentionsPhasedOut.eq_def])
      predMentionsPhasedOut_controlledBy_you
  have hatt : attachedToHostExprs (.all #[.hasColor (.literal c), .controlledBy .you]) = #[] :=
    attachedToHostExprs_all_two _ _ (by rw [attachedToHostExprs.eq_def])
      attachedToHostExprs_controlledBy_you
  have hhoist : predHasHoistableRefs (.all #[.hasColor (.literal c), .controlledBy .you]) = false :=
    predHasHoistableRefs_all_two _ _ (by rw [predHasHoistableRefs.eq_def])
      predHasHoistableRefs_controlledBy_you
  rw [evalValueWith_aggregate_count_battlefield_pred ops g env _ hlb hlki hok hph hatt hhoist]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasColor (.literal c), .controlledBy .you]) {} 4093) =
      (fun o => (viewColorsWith ops g (.live o)).contains c &&
        (g.stillInGame env.controller && g.controllerOf o == some env.controller)) := by
    funext o
    rw [evalObjectPredFuel_all_two ops g env (.live o) (.hasColor (.literal c)) (.controlledBy .you) {} 4092,
      evalObjectPredFuel_controlledBy_you ops g env o {} 4089 hlb]
    rw [evalObjectPredFuel.eq_def]
    simp [evalObjectPredLeaf, hst]
  rw [hfn]

private theorem array_filter_size_le_of_imp {α : Type} (xs : Array α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) :
    (xs.filter p).size ≤ (xs.filter q).size := by
  rw [← Array.length_toList, Array.toList_filter, ← Array.length_toList, Array.toList_filter]
  induction xs.toList with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons]
    cases hp : p x with
    | false =>
      cases q x <;> simp <;> omega
    | true =>
      have hq : q x = true := h x hp
      simp [hq]
      omega

/-- CR 702.41a / CR 109.5 / CR 110.1 / CR 702.26b: For any non-phased, non-hoistable battlefield
predicate `basePred`, evaluating `Affinity for [basePred]` counts at most the phased-in
battlefield permanents controlled by the living caster `env.controller` (so non-battlefield
cards, phased-out permanents, and opponents' or teammates' permanents are never counted). -/
theorem evalValueWith_aggregate_count_battlefield_controlledBy_you_le (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (basePred : ObjectPred)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true)
    (hph : predMentionsPhasedOut basePred = false)
    (hatt : attachedToHostExprs basePred = #[])
    (hhoist : predHasHoistableRefs basePred = false) :
    (evalValueWith ops g env
        (.aggregate .count .one (.inZones .battlefield (.all #[basePred, .controlledBy .you])))).toNat ≤
      (g.battlefield.filter (fun o =>
        g.stillInGame env.controller && g.controllerOf o == some env.controller)).size := by
  have hph' := predMentionsPhasedOut_all_two basePred (.controlledBy .you) hph
    predMentionsPhasedOut_controlledBy_you
  have hatt' := attachedToHostExprs_all_two basePred (.controlledBy .you) hatt
    attachedToHostExprs_controlledBy_you
  have hhoist' := predHasHoistableRefs_all_two basePred (.controlledBy .you) hhoist
    predHasHoistableRefs_controlledBy_you
  rw [evalValueWith_aggregate_count_battlefield_pred ops g env _ hlb hlki hok hph' hatt' hhoist']
  change (g.battlefield.filter (fun o =>
      evalObjectPredFuel ops g env (.live o) (.all #[basePred, .controlledBy .you]) {} 4093)).size ≤ _
  apply array_filter_size_le_of_imp
  intro o ho
  rw [evalObjectPredFuel_all_two ops g env (.live o) basePred (.controlledBy .you) {} 4092,
    evalObjectPredFuel_controlledBy_you ops g env o {} 4089 hlb] at ho
  exact (Bool.and_eq_true _ _).mp ho |>.2

/-- CR 702.41a / CR 110.1: On an empty battlefield (`g.battlefield = #[]`), any non-phased
non-attached battlefield Affinity count evaluates to `0` (regardless of cards in hands,
libraries, graveyards, exile, stack, or command zone). -/
theorem evalValueWith_aggregate_count_battlefield_empty (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (pred : ObjectPred)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true)
    (hph : predMentionsPhasedOut pred = false)
    (hatt : attachedToHostExprs pred = #[])
    (hbf : g.battlefield = #[]) :
    evalValueWith ops g env (.aggregate .count .one (.inZones .battlefield pred)) = 0 := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change evalValueFromObjViews ops (boardState g env) env
      (.aggregate .count .one (.inZones .battlefield pred))
      (evalObjectsFuel ops g env (.inZones .battlefield pred) 4095) = 0
  unfold evalValueFromObjViews evalAggregateViews
  dsimp only
  have hst : boardState g env = g := by simp [boardState, hlb]
  rw [evalObjectsFuel.eq_def]
  change Int.ofNat (evalInZonesFuel ops g env #[.battlefield] false
    ((boardState g env).players.map (·.id)) pred (fun _ => true) 4094).size = 0
  rw [evalInZonesFuel.eq_def]
  dsimp only
  have hcb : (#[ZoneKind.battlefield].contains ZoneKind.battlefield) = true := by simp; rfl
  rw [hst, hph, hcb, hatt]
  simp only [Bool.not_false, Bool.true_and, ↓reduceIte, Array.isEmpty_empty,
    collectInZonesCandidates_battlefield_clean ops g env _ hlki hok, hbf]
  simp

/-- CR 702.70a: Evaluating `PlayerExpr.triggerPlayer .damagedPlayer` returns the
deduplicated list of players recorded under role `.damagedPlayer` in `env.triggerPlayers` (and `#[]`
when none are recorded). -/
theorem evalPlayerWith_triggerPlayer_damagedPlayer (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) :
    evalPlayerWith ops g env (.triggerPlayer .damagedPlayer) =
      env.triggerPlayers.foldl (fun acc (r, p) =>
        if r == .damagedPlayer then pushUnique acc p else acc) #[] := by
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) (.triggerPlayer .damagedPlayer) = _
  unfold evalPlayerLeaf
  dsimp only
  split
  · rfl
  · rename_i h
    have hemp : (env.triggerPlayers.foldl (fun acc (r, p) =>
        if r == .damagedPlayer then pushUnique acc p else acc) #[]).isEmpty = true := by
      cases hc : (env.triggerPlayers.foldl (fun acc (r, p) =>
          if r == .damagedPlayer then pushUnique acc p else acc) #[]).isEmpty with
      | true => rfl
      | false => simp [hc] at h
    exact (Array.isEmpty_iff.mp hemp).symm

/-- CR 702.70a: Matching `PlayerFilter.any` (`{ relation := .anyPlayer, pred := .any }`)
reduces directly to `allowLost || (boardState g env).stillInGame p`. -/
theorem matchesPlayerFilterWith_any (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (p : PlayerId) (allowLost : Bool := false) :
    matchesPlayerFilterWith ops g env .any p allowLost =
      (allowLost || (boardState g env).stillInGame p) := by
  unfold matchesPlayerFilterWith defaultEvalFuel
  rw [matchesPlayerFilterFuel.eq_def]
  change ((allowLost || (boardState g env).stillInGame p) &&
    matchesPlayerRelation (boardState g env) env .anyPlayer p allowLost &&
    evalPlayerPredFuel ops g env p .any allowLost 4095) = _
  have hpred : evalPlayerPredFuel ops g env p .any allowLost 4095 =
      (if !allowLost && !(boardState g env).stillInGame p then false else true) := by
    rw [evalPlayerPredFuel.eq_def]
    rfl
  rw [hpred]
  unfold matchesPlayerRelation
  cases allowLost <;> cases h : (boardState g env).stillInGame p <;> simp

/-- CR 701.64b: Evaluating `ObjectPred.hasDesignation .harnessed` reads the permanent's
`status.harnessed` flag on live objects and `eo.harnessed` on LKI snapshots, letting other
spells and abilities identify harnessed permanents. -/
theorem evalObjectPredWith_hasDesignation_harnessed (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (v : ObjectView) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env v (.hasDesignation .harnessed) hoist =
      match v with
      | .live o => o.status.harnessed
      | .lki eo => eo.harnessed := by
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change evalObjectPredLeaf ops g env (boardState g env) v hoist (.hasDesignation .harnessed) = _
  unfold evalObjectPredLeaf viewHasDesignation
  cases v <;> rfl

/-- Evaluating `ObjectExpr.this` under `evalObjectsWith` delegates directly to
`resolveRefViewsWith ops g env .this`. -/
theorem evalObjectsWith_this (ops : CharacteristicOps) (g : Game) (env : EvalEnv) :
    evalObjectsWith ops g env .this = resolveRefViewsWith ops g env .this := by
  unfold evalObjectsWith defaultEvalFuel
  rw [evalObjectsFuel.eq_def]
  rfl

private theorem findAttackStartThisCombatBefore_go_lt (evs : Array GameEvent) (aid : ObjectId) :
    ∀ (idx : Nat) (h : idx ≤ evs.size) (s : Nat),
      findAttackStartThisCombatBefore.go evs aid idx h = some s → s < idx := by
  intro idx
  induction idx with
  | zero => intro _ _ hs; cases hs
  | succ idx' ih =>
    intro h s hs
    rw [findAttackStartThisCombatBefore.go.eq_def] at hs
    dsimp only at hs
    split at hs
    · split at hs
      · cases hs
      · split at hs
        · split at hs
          · injection hs with hEq; subst hEq; omega
          · exact Nat.lt_trans (ih (by omega) s hs) (Nat.lt_succ_self idx')
        · split at hs
          · injection hs with hEq; subst hEq; omega
          · exact Nat.lt_trans (ih (by omega) s hs) (Nat.lt_succ_self idx')
        · exact Nat.lt_trans (ih (by omega) s hs) (Nat.lt_succ_self idx')
    · exact Nat.lt_trans (ih (by omega) s hs) (Nat.lt_succ_self idx')

private theorem findAttackStartThisCombatBefore_push_removedFromCombat_lt
    (evs : Array GameEvent) (turn : Nat) (snap : EventObject) (cause : EventCause)
    (batch : Option BatchId) (aid : ObjectId) (s : Nat)
    (hs : findAttackStartThisCombatBefore
        (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch))
        aid (evs.size + 1) = some s) :
    s < evs.size := by
  unfold findAttackStartThisCombatBefore at hs
  have hmin : min (evs.size + 1) (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch)).size =
      evs.size + 1 := by simp
  have hgo : findAttackStartThisCombatBefore.go
      (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch))
      aid (evs.size + 1) (by simp) = some s := by
    simpa [hmin] using hs
  rw [findAttackStartThisCombatBefore.go.eq_def] at hgo
  have hlast : (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch))[evs.size]'(by simp) =
      .rules turn (.combat (.removedFromCombat snap)) cause batch := by
    simp
  simp only [hlast, isCombatBoundary, Bool.false_eq_true, ↓reduceIte] at hgo
  exact findAttackStartThisCombatBefore_go_lt _ aid evs.size (by simp) s hgo

private theorem leftCombatInWindow_push_removedFromCombat (evs : Array GameEvent)
    (turn : Nat) (snap : EventObject) (cause : EventCause) (batch : Option BatchId)
    (id : ObjectId) (atkStart? : Option Nat)
    (hsnap : snap.id = some id)
    (hlt : ∀ s, atkStart? = some s → s < evs.size) :
    leftCombatInWindow
      (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch))
      id atkStart? (evs.size + 1) none = true := by
  unfold leftCombatInWindow
  have hmin : min (evs.size + 1) (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch)).size =
      evs.size + 1 := by simp
  change leftCombatInWindow.go _ id atkStart? none _ _ = true
  have hgo : leftCombatInWindow.go
      (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch))
      id atkStart? none (evs.size + 1) (by simp) = true := by
    rw [leftCombatInWindow.go.eq_def]
    have hany : atkStart?.any (fun s => decide (evs.size ≤ s)) = false := by
      cases hatk : atkStart? with
      | none => rfl
      | some s =>
        have hs := hlt s hatk
        simp only [Option.any_some, decide_eq_false_iff_not]
        omega
    have hlast : (evs.push (.rules turn (.combat (.removedFromCombat snap)) cause batch))[evs.size]'(by simp) =
        .rules turn (.combat (.removedFromCombat snap)) cause batch := by
      simp
    have hbeq : (snap.id == some id) = true := by
      rw [hsnap]
      cases id with
      | mk raw => exact Nat.beq_refl raw
    simp only [hany, Bool.false_eq_true, ↓reduceIte, hlast, isCombatBoundary, hbeq,
      Option.all_none, Bool.and_self]
  simpa [hmin] using hgo

private theorem findLastAttackDepartureThisCombat_push_removedFromCombat
    (evs : Array GameEvent) (turn : Nat) (atkSnap : EventObject) (cause : EventCause)
    (batch : Option BatchId) (aid : ObjectId)
    (hid : atkSnap.id = some aid) (hatk : atkSnap.attacking = true) :
    findLastAttackDepartureThisCombat
      (evs.push (.rules turn (.combat (.removedFromCombat atkSnap)) cause batch)) aid =
      some (evs.size, batch, atkSnap) := by
  unfold findLastAttackDepartureThisCombat
  have hgo : findLastAttackDepartureThisCombat.go
      (evs.push (.rules turn (.combat (.removedFromCombat atkSnap)) cause batch))
      aid (evs.size + 1) (by simp) = some (evs.size, batch, atkSnap) := by
    rw [findLastAttackDepartureThisCombat.go.eq_def]
    have hlast : (evs.push (.rules turn (.combat (.removedFromCombat atkSnap)) cause batch))[evs.size]'(by simp) =
        .rules turn (.combat (.removedFromCombat atkSnap)) cause batch := by
      simp
    have hbeq : (atkSnap.id == some aid) = true := by
      rw [hid]
      cases aid with
      | mk raw => exact Nat.beq_refl raw
    simp only [hlast, isCombatBoundary, Bool.false_eq_true, ↓reduceIte, hbeq, hatk, Bool.and_self]
  simpa [Array.size_push] using hgo

private theorem findLastAttackDepartureThisCombat_push_leftBattlefield
    (evs : Array GameEvent) (turn : Nat) (atkSnap after : EventObject) (toZ : Zone)
    (verb : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition)
    (cause : EventCause) (batch : Option BatchId) (aid : ObjectId)
    (hid : atkSnap.id = some aid) (hatk : atkSnap.attacking = true) (hne : toZ ≠ .battlefield) :
    findLastAttackDepartureThisCombat
      (evs.push (.rules turn (.zone (.moved atkSnap after .battlefield toZ verb actor entersWith libPos false)) cause batch)) aid =
      some (evs.size, batch, atkSnap) := by
  unfold findLastAttackDepartureThisCombat
  have hgo : findLastAttackDepartureThisCombat.go
      (evs.push (.rules turn (.zone (.moved atkSnap after .battlefield toZ verb actor entersWith libPos false)) cause batch))
      aid (evs.size + 1) (by simp) = some (evs.size, batch, atkSnap) := by
    rw [findLastAttackDepartureThisCombat.go.eq_def]
    have hlast : (evs.push (.rules turn (.zone (.moved atkSnap after .battlefield toZ verb actor entersWith libPos false)) cause batch))[evs.size]'(by simp) =
        .rules turn (.zone (.moved atkSnap after .battlefield toZ verb actor entersWith libPos false)) cause batch := by
      simp
    have hbeq : (atkSnap.id == some aid) = true := by
      rw [hid]
      cases aid with
      | mk raw => exact Nat.beq_refl raw
    have htoZ : (toZ != Zone.battlefield) = true := by
      cases toZ <;> first | exact absurd rfl hne | rfl
    simp only [hlast, isCombatBoundary, Bool.false_eq_true, ↓reduceIte, hbeq, htoZ, hatk, Bool.and_self]
  simpa [Array.size_push] using hgo

/-- CR 506.2 / CR 508.5 / CR 800.4a: For an unattached live creature on the battlefield currently
attacking player `d`, `evalPlayerWith ops g env .defendingPlayer` evaluates to `#[d]` when `d` is
still in the game, and to `#[]` when `d` has left the game. -/
theorem evalPlayerWith_defendingPlayer_live_player (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid : ObjectId) (src : GameObject) (d : PlayerId)
    (hsrcObj : ops.sourceObj? = none)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none) (htgt : src.status.attackingTarget = some (.player d)) :
    evalPlayerWith ops g env .defendingPlayer =
      if g.stillInGame d then #[d] else #[] := by
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) .defendingPlayer = _
  unfold evalPlayerLeaf evalDefendingPlayer sourceViewWith? resolveObjectView? boardState
  simp only [hsrcObj, hlki, hlb, hsid, hlive, Option.getD_none, Array.find?_empty, Option.map_none,
    viewAttachedTo?, hunatt, Option.bind_none, defOfObjectView, hbf, hatk, Bool.and_self,
    ↓reduceIte, htgt, liveAttackTargetDefending]
  cases hliveD : g.stillInGame d <;> simp [hliveD]

/-- CR 506.2 / CR 508.5: For an unattached live creature on the battlefield attacking a live
battlefield planeswalker `pw` (with no prior combat departures in `g.events = #[]`) controlled by
a living opponent `dp`, `evalPlayerWith ops g env .defendingPlayer` evaluates to `#[dp]`. -/
theorem evalPlayerWith_defendingPlayer_live_planeswalker (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid pwId : ObjectId) (src pw : GameObject) (dp : PlayerId)
    (hsrcObj : ops.sourceObj? = none)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.planeswalker pwId))
    (hevs : g.events = #[])
    (hpwFind : g.findObject? pwId = some pw) (hpwBf : pw.isOnBattlefield = true)
    (hpwType : g.isPlaneswalker pw = true) (hpwCtrl : g.controllerOf pw = some dp)
    (hopp : g.isLivingOpponentOf ((g.controllerOf src).getD src.owner) dp = true)
    (hdpLive : g.stillInGame dp = true) :
    evalPlayerWith ops g env .defendingPlayer = #[dp] := by
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) .defendingPlayer = _
  unfold evalPlayerLeaf evalDefendingPlayer sourceViewWith? resolveObjectView? boardState
  simp only [hsrcObj, hlki, hlb, hsid, hlive, Option.getD_none, Array.find?_empty, Option.map_none,
    viewAttachedTo?, hunatt, Option.bind_none, defOfObjectView, hbf, hatk, Bool.and_self,
    ↓reduceIte, htgt, liveAttackTargetDefending, hevs, Array.size_empty]
  have hlc : leftCombatInWindow #[] pwId
      ((some src.id).bind (findAttackStartThisCombatBefore #[] · 0)) 0 = false := rfl
  simp only [hlc, Bool.false_eq_true, ↓reduceIte, hpwFind, hpwBf, hpwType, Bool.and_self,
    hpwCtrl, hopp, hdpLive]

/-- CR 506.4c / CR 508.5: When the planeswalker being attacked by a live creature on the
battlefield is removed from combat (recorded as `.removedFromCombat pwSnap` at the end of
`g.events`) while the attacker remains in combat, there is no defending player (`#[]`). -/
theorem evalPlayerWith_defendingPlayer_live_planeswalker_removed (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid pwId : ObjectId) (src : GameObject)
    (evs : Array GameEvent) (turn : Nat) (pwSnap : EventObject)
    (cause : EventCause) (batch : Option BatchId)
    (hsrcObj : ops.sourceObj? = none)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.planeswalker pwId))
    (hevs : g.events = evs.push (.rules turn (.combat (.removedFromCombat pwSnap)) cause batch))
    (hpwSnap : pwSnap.id = some pwId) :
    evalPlayerWith ops g env .defendingPlayer = #[] := by
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) .defendingPlayer = _
  unfold evalPlayerLeaf evalDefendingPlayer sourceViewWith? resolveObjectView? boardState
  simp only [hsrcObj, hlki, hlb, hsid, hlive, Option.getD_none, Array.find?_empty, Option.map_none,
    viewAttachedTo?, hunatt, Option.bind_none, defOfObjectView, hbf, hatk, Bool.and_self,
    ↓reduceIte, htgt, liveAttackTargetDefending, hevs, Array.size_push]
  have hlc : leftCombatInWindow
      (evs.push (.rules turn (.combat (.removedFromCombat pwSnap)) cause batch))
      pwId
      ((some src.id).bind (findAttackStartThisCombatBefore
        (evs.push (.rules turn (.combat (.removedFromCombat pwSnap)) cause batch)) · (evs.size + 1)))
      (evs.size + 1) none = true :=
    leftCombatInWindow_push_removedFromCombat evs turn pwSnap cause batch pwId _ hpwSnap
      (fun s hs => findAttackStartThisCombatBefore_push_removedFromCombat_lt
        evs turn pwSnap cause batch src.id s hs)
  simp only [hlc, ↓reduceIte]

/-- CR 310.9d / CR 506.2 / CR 508.5: For an unattached live creature on the battlefield attacking a
live battlefield battle `b` (with no prior combat departures in `g.events = #[]`) whose protector
(or controller fallback) is living opponent `dp`, `evalPlayerWith ops g env .defendingPlayer`
evaluates to `#[dp]`. -/
theorem evalPlayerWith_defendingPlayer_live_battle (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid bId : ObjectId) (src b : GameObject) (dp : PlayerId)
    (hsrcObj : ops.sourceObj? = none)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.battle bId))
    (hevs : g.events = #[])
    (hbFind : g.findObject? bId = some b) (hbBf : b.isOnBattlefield = true)
    (hbType : g.isBattle b = true)
    (hbProt : b.status.protector.orElse (fun _ => g.controllerOf b) = some dp)
    (hopp : g.isLivingOpponentOf ((g.controllerOf src).getD src.owner) dp = true)
    (hdpLive : g.stillInGame dp = true) :
    evalPlayerWith ops g env .defendingPlayer = #[dp] := by
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) .defendingPlayer = _
  unfold evalPlayerLeaf evalDefendingPlayer sourceViewWith? resolveObjectView? boardState
  simp only [hsrcObj, hlki, hlb, hsid, hlive, Option.getD_none, Array.find?_empty, Option.map_none,
    viewAttachedTo?, hunatt, Option.bind_none, defOfObjectView, hbf, hatk, Bool.and_self,
    ↓reduceIte, htgt, liveAttackTargetDefending, hevs, Array.size_empty]
  have hlc : leftCombatInWindow #[] bId
      ((some src.id).bind (findAttackStartThisCombatBefore #[] · 0)) 0 = false := rfl
  simp only [hlc, Bool.false_eq_true, ↓reduceIte, hbFind, hbBf, hbType, Bool.and_self,
    hbProt, hopp, hdpLive]

/-- CR 310.9d / CR 506.4c / CR 508.5: When the battle being attacked by a live creature on the
battlefield is removed from combat (recorded as `.removedFromCombat bSnap` at the end of
`g.events`) while the attacker remains in combat, there is no defending player (`#[]`). -/
theorem evalPlayerWith_defendingPlayer_live_battle_removed (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid bId : ObjectId) (src : GameObject)
    (evs : Array GameEvent) (turn : Nat) (bSnap : EventObject)
    (cause : EventCause) (batch : Option BatchId)
    (hsrcObj : ops.sourceObj? = none)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true)
    (hunatt : src.attachedTo = none)
    (htgt : src.status.attackingTarget = some (.battle bId))
    (hevs : g.events = evs.push (.rules turn (.combat (.removedFromCombat bSnap)) cause batch))
    (hbSnap : bSnap.id = some bId) :
    evalPlayerWith ops g env .defendingPlayer = #[] := by
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) .defendingPlayer = _
  unfold evalPlayerLeaf evalDefendingPlayer sourceViewWith? resolveObjectView? boardState
  simp only [hsrcObj, hlki, hlb, hsid, hlive, Option.getD_none, Array.find?_empty, Option.map_none,
    viewAttachedTo?, hunatt, Option.bind_none, defOfObjectView, hbf, hatk, Bool.and_self,
    ↓reduceIte, htgt, liveAttackTargetDefending, hevs, Array.size_push]
  have hlc : leftCombatInWindow
      (evs.push (.rules turn (.combat (.removedFromCombat bSnap)) cause batch))
      bId
      ((some src.id).bind (findAttackStartThisCombatBefore
        (evs.push (.rules turn (.combat (.removedFromCombat bSnap)) cause batch)) · (evs.size + 1)))
      (evs.size + 1) none = true :=
    leftCombatInWindow_push_removedFromCombat evs turn bSnap cause batch bId _ hbSnap
      (fun s hs => findAttackStartThisCombatBefore_push_removedFromCombat_lt
        evs turn bSnap cause batch src.id s hs)
  simp only [hlc, ↓reduceIte]

/-- CR 113.7a / CR 506.4 / CR 508.5 (second sentence) / CR 800.4a: When an unattached attacking
creature was removed from combat (`src.status.attacking = false`, with `.removedFromCombat atkSnap`
recorded at the end of `g.events` carrying `atkSnap.attackingTarget = some (.player d)`),
`evalPlayerWith ops g env .defendingPlayer` still resolves to `#[d]` if `d` is still in the game
(and `#[]` if `d` has left the game). -/
theorem evalPlayerWith_defendingPlayer_removedFromCombat_player (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid : ObjectId) (src : GameObject) (d : PlayerId)
    (evs : Array GameEvent) (turn : Nat) (atkSnap : EventObject)
    (cause : EventCause) (batch : Option BatchId)
    (hsrcObj : ops.sourceObj? = none)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hsrcId : src.id = sid) (hnotAtk : src.status.attacking = false)
    (hnotLki : src.isLkiSnapshot = false) (hunatt : src.attachedTo = none)
    (hevs : g.events = evs.push (.rules turn (.combat (.removedFromCombat atkSnap)) cause batch))
    (hsnapId : atkSnap.id = some sid) (hsnapAtk : atkSnap.attacking = true)
    (hsnapTgt : atkSnap.attackingTarget = some (.player d)) :
    evalPlayerWith ops g env .defendingPlayer =
      if g.stillInGame d then #[d] else #[] := by
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) .defendingPlayer = _
  unfold evalPlayerLeaf evalDefendingPlayer sourceViewWith? resolveObjectView? boardState
  simp only [hsrcObj, hlki, hlb, hsid, hlive, Option.getD_none, Array.find?_empty, Option.map_none,
    viewAttachedTo?, hunatt, Option.bind_none, defOfObjectView, hnotAtk, Bool.and_false,
    hnotLki, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsrcId, hevs,
    findLastAttackDepartureThisCombat_push_removedFromCombat evs turn atkSnap cause batch sid hsnapId hsnapAtk,
    departedAttackTargetDefending, hsnapTgt]
  cases hliveD : g.stillInGame d <;> simp [hliveD]

/-- CR 113.7a / CR 400.7 / CR 508.5 (second sentence) / CR 608.2h / CR 800.4a: When an attacking
creature left the battlefield before resolution (`g.findLiveSourceObject? sid = none`, with a
primary battlefield-leaving `ZoneEvent.moved atkSnap ... .battlefield toZ ...` at the end of
`g.events` carrying `atkSnap.attackingTarget = some (.player d)`, and any LKI view preserving
`id = some sid` and `attachedTo = none`), `evalPlayerWith ops g env .defendingPlayer` still
resolves to `#[d]` if `d` is still in the game (and `#[]` if `d` has left the game). -/
theorem evalPlayerWith_defendingPlayer_leftBattlefield_player (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid : ObjectId) (d : PlayerId)
    (evs : Array GameEvent) (turn : Nat) (atkSnap after : EventObject) (toZ : Zone)
    (verb : ZoneVerb) (actor : Option PlayerId) (entersWith : CounterBag)
    (libPos : Option LibraryPosition)
    (cause : EventCause) (batch : Option BatchId)
    (hsrcObj : ops.sourceObj? = none)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hnone : g.findLiveSourceObject? sid = none)
    (hlkiSnap : ∀ eo, env.lkiOf? sid = some eo ∨ g.lastKnownBefore? sid = some eo →
      eo.id = some sid ∧ eo.attachedTo = none)
    (hevs : g.events = evs.push
      (.rules turn (.zone (.moved atkSnap after .battlefield toZ verb actor entersWith libPos false)) cause batch))
    (hsnapId : atkSnap.id = some sid) (hsnapAtk : atkSnap.attacking = true)
    (htoZ : toZ ≠ .battlefield)
    (hsnapTgt : atkSnap.attackingTarget = some (.player d)) :
    evalPlayerWith ops g env .defendingPlayer =
      if g.stillInGame d then #[d] else #[] := by
  have hdep := findLastAttackDepartureThisCombat_push_leftBattlefield
    evs turn atkSnap after toZ verb actor entersWith libPos cause batch sid hsnapId hsnapAtk htoZ
  unfold evalPlayerWith defaultEvalFuel
  rw [evalPlayerFuel.eq_def]
  change evalPlayerLeaf ops g env (boardState g env) .defendingPlayer = _
  unfold evalPlayerLeaf evalDefendingPlayer sourceViewWith? resolveObjectView? boardState
  simp only [hsrcObj, hlki, hlb, hsid, hnone, Option.getD_none, Array.find?_empty, Option.map_none]
  cases hlki1 : env.lkiOf? sid with
  | some eo =>
    rcases hlkiSnap eo (Or.inl hlki1) with ⟨heoId, heoAtt⟩
    simp only [viewAttachedTo?, heoAtt, Option.bind_none, defOfObjectView, heoId, Option.bind_some,
      hevs, hdep, Option.map_some, departedAttackTargetDefending, hsnapTgt]
    cases hliveD : g.stillInGame d <;> simp [hliveD]
  | none =>
    cases hlki2 : g.lastKnownBefore? sid with
    | some eo =>
      rcases hlkiSnap eo (Or.inr hlki2) with ⟨heoId, heoAtt⟩
      simp only [Option.map_some, viewAttachedTo?, heoAtt, Option.bind_none, defOfObjectView,
        heoId, Option.bind_some, hevs, hdep, departedAttackTargetDefending, hsnapTgt]
      cases hliveD : g.stillInGame d <;> simp [hliveD]
    | none =>
      simp only [Option.map_none, Option.bind_some, hevs, hdep, Option.map_some,
        departedAttackTargetDefending, hsnapTgt]
      cases hliveD : g.stillInGame d <;> simp [hliveD]

private theorem evalValueFuel_aggregate_count_battlefield_pred (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (pred : ObjectPred) (fuel : Nat)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true)
    (hph : predMentionsPhasedOut pred = false)
    (hatt : attachedToHostExprs pred = #[])
    (hhoist : predHasHoistableRefs pred = false) :
    evalValueFuel ops g env (.aggregate .count .one (.inZones .battlefield pred)) (fuel + 3) =
      Int.ofNat (g.battlefield.filter (fun o =>
        evalObjectPredFuel ops g env (.live o) pred {} fuel)).size := by
  rw [evalValueFuel.eq_def]
  change evalValueFromObjViews ops (boardState g env) env
      (.aggregate .count .one (.inZones .battlefield pred))
      (evalObjectsFuel ops g env (.inZones .battlefield pred) (fuel + 2)) = _
  unfold evalValueFromObjViews evalAggregateViews
  dsimp only
  have hst : boardState g env = g := by simp [boardState, hlb]
  rw [evalObjectsFuel.eq_def]
  change Int.ofNat (evalInZonesFuel ops g env #[.battlefield] false
    ((boardState g env).players.map (·.id)) pred (fun _ => true) (fuel + 1)).size = _
  rw [evalInZonesFuel.eq_def]
  dsimp only
  have hcb : (#[ZoneKind.battlefield].contains ZoneKind.battlefield) = true := by simp; rfl
  rw [hst, hph, hcb, hatt, hhoist]
  simp only [Bool.not_false, Bool.true_and, ↓reduceIte, Array.isEmpty_empty,
    collectInZonesCandidates_battlefield_clean ops g env _ hlki hok,
    Bool.and_false, Bool.false_eq_true]
  cases hbf : (g.battlefield.map ObjectView.live).isEmpty with
  | true =>
    have hempty : g.battlefield.map ObjectView.live = #[] := Array.isEmpty_iff.mp hbf
    have hsz0 : g.battlefield.size = 0 := by
      have h1 := congrArg Array.size hempty
      simpa using h1
    have hbf0 : g.battlefield = #[] := Array.eq_empty_of_size_eq_zero hsz0
    simp [hbf0]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.true_or, Bool.not_true]
    have hsz : (#[ZoneKind.battlefield].size == 1) = true := rfl
    simp only [hsz, ↓reduceIte]
    congr 1
    rw [Array.filter_map, Array.size_map]
    rfl

private theorem predMentionsPhasedOut_rampage_pred :
    predMentionsPhasedOut (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) = false :=
  predMentionsPhasedOut_all_two _ _
    (by rw [predMentionsPhasedOut.eq_def])
    (by rw [predMentionsPhasedOut.eq_def])

private theorem attachedToHostExprs_rampage_pred :
    attachedToHostExprs (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) = #[] :=
  attachedToHostExprs_all_two _ _
    (by rw [attachedToHostExprs.eq_def])
    (by rw [attachedToHostExprs.eq_def])

private theorem predHasHoistableRefs_rampage_pred :
    predHasHoistableRefs (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) = false :=
  predHasHoistableRefs_all_two _ _
    (by rw [predHasHoistableRefs.eq_def])
    (by rw [predHasHoistableRefs.eq_def])

private theorem evalValueWith_rampage_bonus_unfold (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (n : Nat) :
    evalValueWith ops g env
      (.binary .mul (.const (Int.ofNat n))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) =
      Int.ofNat n * Max.max (0 : Int)
        (evalValueFuel ops g env
          (.aggregate .count .one
            (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)]))) 4093 - 1) := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change ArithOp.mul.eval
    (evalValueFuel ops g env (.const (Int.ofNat n)) 4095)
    (evalValueFuel ops g env
      (.binary .max (.const 0)
        (.binary .sub
          (.aggregate .count .one
            (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
          (.const 1))) 4095) = _
  have hcN : evalValueFuel ops g env (.const (Int.ofNat n)) 4095 = Int.ofNat n := by
    rw [evalValueFuel.eq_def]; rfl
  rw [hcN, evalValueFuel.eq_def]
  change ArithOp.mul.eval (Int.ofNat n)
    (ArithOp.max.eval
      (evalValueFuel ops g env (.const 0) 4094)
      (evalValueFuel ops g env
        (.binary .sub
          (.aggregate .count .one
            (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
          (.const 1)) 4094)) = _
  have hc0 : evalValueFuel ops g env (.const 0) 4094 = 0 := by
    rw [evalValueFuel.eq_def]; rfl
  rw [hc0, evalValueFuel.eq_def]
  change ArithOp.mul.eval (Int.ofNat n)
    (ArithOp.max.eval 0
      (ArithOp.sub.eval
        (evalValueFuel ops g env
          (.aggregate .count .one
            (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)]))) 4093)
        (evalValueFuel ops g env (.const 1) 4093))) = _
  have hc1 : evalValueFuel ops g env (.const 1) 4093 = 1 := by
    rw [evalValueFuel.eq_def]; rfl
  rw [hc1]
  rfl

private theorem objectId_beq_comm_ev (a b : ObjectId) : (a == b) = (b == a) := by
  cases a; cases b; rename_i i j
  change (i == j) = (j == i)
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun heq => h heq.symm
    simp [beq_false_of_ne h, beq_false_of_ne h']

private theorem viewBlockingAnyIn_singleton_ev (o : GameObject) (aid : ObjectId) :
    viewBlockingAnyIn (.live o) #[aid] = o.status.blocking.contains aid := by
  unfold viewBlockingAnyIn Array.contains
  dsimp only
  have hfn : (fun a => (#[aid] : Array ObjectId).any (fun x => a == x)) = (fun a => aid == a) := by
    funext a
    rw [← Array.any_toList]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    exact objectId_beq_comm_ev a aid
  change o.status.blocking.any (fun a => (#[aid] : Array ObjectId).any (fun x => a == x)) =
    o.status.blocking.any (fun x => aid == x)
  rw [hfn]

private theorem viewBlockingAnyIn_empty_ev (o : GameObject) :
    viewBlockingAnyIn (.live o) #[] = false := by
  unfold viewBlockingAnyIn
  dsimp only
  have hfn : (#[] : Array ObjectId).contains = (fun _ => false) := by
    funext x
    simp [Array.contains]
  rw [hfn]
  simp only [← Array.any_toList]
  induction o.status.blocking.toList with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- CR 702.23a: `Rampage 0` unconditionally evaluates its P/T bonus to `0` regardless of game state
or blocker count. -/
theorem evalValueWith_rampage_bonus_zero (ops : CharacteristicOps) (g : Game) (env : EvalEnv) :
    evalValueWith ops g env
      (.binary .mul (.const (Int.ofNat 0))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) = 0 := by
  rw [evalValueWith_rampage_bonus_unfold]
  simp

/-- CR 702.23a–b: A Rampage `N` bonus is always non-negative (`≥ 0`), clamping at `0` whenever fewer
than two creatures are blocking `this`. -/
theorem evalValueWith_rampage_bonus_nonneg (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (n : Nat) :
    0 ≤ evalValueWith ops g env
      (.binary .mul (.const (Int.ofNat n))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) := by
  rw [evalValueWith_rampage_bonus_unfold]
  exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.le_max_left 0 _)

/-- CR 702.23a–b / CR 110.1 / CR 509.1g / CR 702.26b: When the Rampage source `src` is live and
attacking on the battlefield, evaluating the Rampage `N` bonus counts the exact number of phased-in
battlefield creatures blocking `src.id` (`(g.types o).contains .creature && o.status.blocking.contains src.id`)
and computes `Int.ofNat n * Max.max 0 (Int.ofNat count - 1)`. -/
theorem evalValueWith_rampage_bonus_live_attacking (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid : ObjectId) (src : GameObject) (n : Nat)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) (hsrcObj : ops.sourceObj? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) (hatk : src.status.attacking = true) :
    evalValueWith ops g env
      (.binary .mul (.const (Int.ofNat n))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) =
      Int.ofNat n * Max.max (0 : Int)
        (Int.ofNat (g.battlefield.filter (fun o =>
          (g.types o).contains .creature && o.status.blocking.contains src.id)).size - 1) := by
  rw [evalValueWith_rampage_bonus_unfold]
  rw [evalValueFuel_aggregate_count_battlefield_pred ops g env _ 4090 hlb hlki hok
    predMentionsPhasedOut_rampage_pred attachedToHostExprs_rampage_pred
    predHasHoistableRefs_rampage_pred]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hthis : evalObjectsFuel ops g env .this 4087 = #[.live src] := by
    rw [evalObjectsFuel.eq_def]
    change resolveRefViewsWith ops g env .this = #[.live src]
    unfold resolveRefViewsWith resolveObjectView?
    simp [hsrcObj, hsid, hst, hlive, hlki]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) {} 4090) =
      (fun o => (g.types o).contains .creature && o.status.blocking.contains src.id) := by
    funext o
    rw [evalObjectPredFuel_all_two ops g env (.live o)
      (.hasType .creature) (.combatRole (.blockingObject .this)) {} 4089]
    have ht : evalObjectPredFuel ops g env (.live o) (.hasType .creature) {} 4089 =
        (g.types o).contains .creature := by
      rw [evalObjectPredFuel.eq_def]; simp [evalObjectPredLeaf, viewTypes, hst]
    have hblk : evalObjectPredFuel ops g env (.live o)
        (.combatRole (.blockingObject .this)) {} 4089 =
        o.status.blocking.contains src.id := by
      rw [evalObjectPredFuel.eq_def]
      change evalCombatRoleFuel ops g env (boardState g env) (.live o) (.blockingObject .this) 4088 = _
      rw [hst, evalCombatRoleFuel.eq_def]
      dsimp only
      rw [hthis]
      have hfm : (#[ObjectView.live src].filterMap fun av =>
          if evalCombatRoleLeaf g av .attacking then
            match av with
            | .live a => if a.isOnBattlefield || a.isLkiSnapshot then some a.id else none
            | .lki eo => eo.id
          else none) = #[src.id] := by
        simp [evalCombatRoleLeaf, hatk, hbf]
      rw [hfm, viewBlockingAnyIn_singleton_ev]
    rw [ht, hblk]
  rw [hfn]

/-- CR 702.23a–b / CR 506.4 / CR 509.1g: When the Rampage source `src` has been removed from combat
(`src.status.attacking = false`, `src.lkiLayer6 = none`) while remaining on the battlefield, no
creature counts as blocking `src` even if blockers still retain `src.id` in `status.blocking`, so
the Rampage `N` bonus evaluates to `0`. -/
theorem evalValueWith_rampage_bonus_not_attacking (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid : ObjectId) (src : GameObject) (n : Nat)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) (hsrcObj : ops.sourceObj? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hnotAtk : src.status.attacking = false) (hnoLki : src.lkiLayer6 = none) :
    evalValueWith ops g env
      (.binary .mul (.const (Int.ofNat n))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) = 0 := by
  rw [evalValueWith_rampage_bonus_unfold]
  rw [evalValueFuel_aggregate_count_battlefield_pred ops g env _ 4090 hlb hlki hok
    predMentionsPhasedOut_rampage_pred attachedToHostExprs_rampage_pred
    predHasHoistableRefs_rampage_pred]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hthis : evalObjectsFuel ops g env .this 4087 = #[.live src] := by
    rw [evalObjectsFuel.eq_def]
    change resolveRefViewsWith ops g env .this = #[.live src]
    unfold resolveRefViewsWith resolveObjectView?
    simp [hsrcObj, hsid, hst, hlive, hlki]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) {} 4090) =
      (fun _ => false) := by
    funext o
    rw [evalObjectPredFuel_all_two ops g env (.live o)
      (.hasType .creature) (.combatRole (.blockingObject .this)) {} 4089]
    have hblk : evalObjectPredFuel ops g env (.live o)
        (.combatRole (.blockingObject .this)) {} 4089 = false := by
      rw [evalObjectPredFuel.eq_def]
      change evalCombatRoleFuel ops g env (boardState g env) (.live o) (.blockingObject .this) 4088 = false
      rw [hst, evalCombatRoleFuel.eq_def]
      dsimp only
      rw [hthis]
      have hfm : (#[ObjectView.live src].filterMap fun av =>
          if evalCombatRoleLeaf g av .attacking then
            match av with
            | .live a => if a.isOnBattlefield || a.isLkiSnapshot then some a.id else none
            | .lki eo => eo.id
          else none) = #[] := by
        simp [evalCombatRoleLeaf, hnotAtk, hnoLki]
      rw [hfm, viewBlockingAnyIn_empty_ev]
    rw [hblk, Bool.and_false]
  rw [hfn]
  have hflt : (g.battlefield.filter (fun _ => false)).size = 0 := by
    rw [← Array.length_toList, Array.toList_filter]
    induction g.battlefield.toList with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [hflt]
  have hmax : Max.max (0 : Int) ((Int.ofNat 0) - 1) = 0 := by decide
  rw [hmax, Int.mul_zero]

/-- CR 702.23a–b / CR 702.26b / CR 400.7: When `src` is not on the battlefield (e.g., phased out or
in another zone with `src.isLkiSnapshot = false`), no creature counts as blocking `src`, so the
Rampage `N` bonus evaluates to `0`. -/
theorem evalValueWith_rampage_bonus_not_on_battlefield (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid : ObjectId) (src : GameObject) (n : Nat)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) (hsrcObj : ops.sourceObj? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src)
    (hnotBf : src.isOnBattlefield = false) (hnotLki : src.isLkiSnapshot = false) :
    evalValueWith ops g env
      (.binary .mul (.const (Int.ofNat n))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) = 0 := by
  rw [evalValueWith_rampage_bonus_unfold]
  rw [evalValueFuel_aggregate_count_battlefield_pred ops g env _ 4090 hlb hlki hok
    predMentionsPhasedOut_rampage_pred attachedToHostExprs_rampage_pred
    predHasHoistableRefs_rampage_pred]
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hthis : evalObjectsFuel ops g env .this 4087 = #[.live src] := by
    rw [evalObjectsFuel.eq_def]
    change resolveRefViewsWith ops g env .this = #[.live src]
    unfold resolveRefViewsWith resolveObjectView?
    simp [hsrcObj, hsid, hst, hlive, hlki]
  have hfn : (fun o => evalObjectPredFuel ops g env (.live o)
      (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) {} 4090) =
      (fun _ => false) := by
    funext o
    rw [evalObjectPredFuel_all_two ops g env (.live o)
      (.hasType .creature) (.combatRole (.blockingObject .this)) {} 4089]
    have hblk : evalObjectPredFuel ops g env (.live o)
        (.combatRole (.blockingObject .this)) {} 4089 = false := by
      rw [evalObjectPredFuel.eq_def]
      change evalCombatRoleFuel ops g env (boardState g env) (.live o) (.blockingObject .this) 4088 = false
      rw [hst, evalCombatRoleFuel.eq_def]
      dsimp only
      rw [hthis]
      have hfm : (#[ObjectView.live src].filterMap fun av =>
          if evalCombatRoleLeaf g av .attacking then
            match av with
            | .live a => if a.isOnBattlefield || a.isLkiSnapshot then some a.id else none
            | .lki eo => eo.id
          else none) = #[] := by
        cases h : evalCombatRoleLeaf g (.live src) .attacking <;>
          simp [h, hnotBf, hnotLki]
      rw [hfm, viewBlockingAnyIn_empty_ev]
    rw [hblk, Bool.and_false]
  rw [hfn]
  have hflt : (g.battlefield.filter (fun _ => false)).size = 0 := by
    rw [← Array.length_toList, Array.toList_filter]
    induction g.battlefield.toList with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [hflt]
  have hmax : Max.max (0 : Int) ((Int.ofNat 0) - 1) = 0 := by decide
  rw [hmax, Int.mul_zero]

/-- `candidateView?` has no effect on Rampage's blocking-creature bonus expression (which uses
only `.this`, never `.candidate`). -/
theorem evalValueWith_rampage_bonus_candidateView (ops : CharacteristicOps)
    (cv : Option ObjectView) (g : Game) (env : EvalEnv) (n : Nat)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) :
    evalValueWith { ops with candidateView? := cv } g env
      (.binary .mul (.const (Int.ofNat n))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) =
    evalValueWith ops g env
      (.binary .mul (.const (Int.ofNat n))
        (.binary .max (.const 0)
          (.binary .sub
            (.aggregate .count .one
              (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)])))
            (.const 1)))) := by
  rw [evalValueWith_rampage_bonus_unfold, evalValueWith_rampage_bonus_unfold]
  rw [evalValueFuel_aggregate_count_battlefield_pred { ops with candidateView? := cv } g env _ 4090 hlb hlki hok
    predMentionsPhasedOut_rampage_pred attachedToHostExprs_rampage_pred predHasHoistableRefs_rampage_pred]
  rw [evalValueFuel_aggregate_count_battlefield_pred ops g env _ 4090 hlb hlki hok
    predMentionsPhasedOut_rampage_pred attachedToHostExprs_rampage_pred predHasHoistableRefs_rampage_pred]
  have hfn :
      (fun o => evalObjectPredFuel { ops with candidateView? := cv } g env (.live o)
        (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) {} 4090) =
      (fun o => evalObjectPredFuel ops g env (.live o)
        (.all #[.hasType .creature, .combatRole (.blockingObject .this)]) {} 4090) := by
    funext o
    rw [evalObjectPredFuel_all_two, evalObjectPredFuel_all_two]
    have ht : evalObjectPredFuel { ops with candidateView? := cv } g env (.live o) (.hasType .creature) {} 4089 =
        evalObjectPredFuel ops g env (.live o) (.hasType .creature) {} 4089 := by
      rw [evalObjectPredFuel.eq_def, evalObjectPredFuel.eq_def]; rfl
    have hblk : evalObjectPredFuel { ops with candidateView? := cv } g env (.live o) (.combatRole (.blockingObject .this)) {} 4089 =
        evalObjectPredFuel ops g env (.live o) (.combatRole (.blockingObject .this)) {} 4089 := by
      rw [evalObjectPredFuel.eq_def, evalObjectPredFuel.eq_def]
      change evalCombatRoleFuel { ops with candidateView? := cv } g env (boardState g env) (.live o) (.blockingObject .this) 4088 =
        evalCombatRoleFuel ops g env (boardState g env) (.live o) (.blockingObject .this) 4088
      rw [evalCombatRoleFuel.eq_def, evalCombatRoleFuel.eq_def]
      dsimp only
      have hthis : evalObjectsFuel { ops with candidateView? := cv } g env .this 4087 =
          evalObjectsFuel ops g env .this 4087 := by
        rw [evalObjectsFuel.eq_def, evalObjectsFuel.eq_def]; rfl
      rw [hthis]
    rw [ht, hblk]
  rw [hfn]

private theorem predMentionsPhasedOut_battleCry_pred :
    predMentionsPhasedOut
      (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking]) = false := by
  rw [predMentionsPhasedOut]
  have h1 : predMentionsPhasedOut (.otherThan .this) = false := by rw [predMentionsPhasedOut.eq_def]
  have h2 : predMentionsPhasedOut (.hasType .creature) = false := by rw [predMentionsPhasedOut.eq_def]
  have h3 : predMentionsPhasedOut (.combatRole .attacking) = false := by rw [predMentionsPhasedOut.eq_def]
  simp [h1, h2, h3]

private theorem attachedToHostExprs_battleCry_pred :
    attachedToHostExprs
      (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking]) = #[] := by
  rw [attachedToHostExprs]
  have h1 : attachedToHostExprs (.otherThan .this) = #[] := by rw [attachedToHostExprs.eq_def]
  have h2 : attachedToHostExprs (.hasType .creature) = #[] := by rw [attachedToHostExprs.eq_def]
  have h3 : attachedToHostExprs (.combatRole .attacking) = #[] := by rw [attachedToHostExprs.eq_def]
  simp [h1, h2, h3]

private theorem collectHoistableRefs_battleCry_pred :
    collectHoistableRefs
      (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking]) #[] #[] =
      (#[.this], #[]) := by
  rw [collectHoistableRefs]
  have h1 : collectHoistableRefs (.otherThan .this) #[] #[] = (#[.this], #[]) := by
    rw [collectHoistableRefs]; simp [pushUnique]
  have h2 : collectHoistableRefs (.hasType .creature) #[.this] #[] = (#[.this], #[]) := by
    rw [collectHoistableRefs.eq_def]
  have h3 : collectHoistableRefs (.combatRole .attacking) #[.this] #[] = (#[.this], #[]) := by
    rw [collectHoistableRefs.eq_def]
  simp [h1, h2, h3]

private theorem evalObjectPredFuel_battleCry_pred_hoist (ops : CharacteristicOps)
    (g : Game) (env : EvalEnv) (o : GameObject) (hoist : HoistedPredCtx) (fuel : Nat)
    (hlb : env.lookBackState? = none)
    (hcache : (match hoist.sameAsRefs.find? (·.1 == .this) with
      | some (_, cached) => cached
      | none => resolveRefIdsWith ops g env .this) = resolveRefIdsWith ops g env .this) :
    evalObjectPredFuel ops g env (.live o)
      (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking]) hoist (fuel + 3) =
      (!(resolveRefIdsWith ops g env .this).contains o.id &&
        (g.types o).contains .creature &&
        (o.status.attacking || o.lkiLayer6.any (·.attacking))) := by
  have hst : boardState g env = g := by simp [boardState, hlb]
  rw [evalObjectPredFuel_all_three ops g env (.live o)
    (.otherThan .this) (.hasType .creature) (.combatRole .attacking) hoist (fuel + 2)]
  have h1 : evalObjectPredFuel ops g env (.live o) (.otherThan .this) hoist (fuel + 2) =
      !(resolveRefIdsWith ops g env .this).contains o.id := by
    rw [evalObjectPredFuel.eq_def]
    change evalObjectPredLeaf ops g env (boardState g env) (.live o) hoist (.otherThan .this) = _
    unfold evalObjectPredLeaf
    dsimp only [ObjectView.id?]
    rw [hcache]
  have h2 : evalObjectPredFuel ops g env (.live o) (.hasType .creature) hoist (fuel + 2) =
      (g.types o).contains .creature := by
    rw [evalObjectPredFuel.eq_def]
    simp [evalObjectPredLeaf, viewTypes, hst]
  have h3 : evalObjectPredFuel ops g env (.live o) (.combatRole .attacking) hoist (fuel + 2) =
      (o.status.attacking || o.lkiLayer6.any (·.attacking)) := by
    rw [evalObjectPredFuel.eq_def]
    change evalCombatRoleFuel ops g env (boardState g env) (.live o) .attacking (fuel + 1) = _
    rw [evalCombatRoleFuel.eq_def]
    rfl
  rw [h1, h2, h3]

/-- CR 702.91a / CR 110.1 / CR 611.2c / CR 702.26b: Evaluating Battle cry's affected-creature
expression `.inZones .battlefield (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking])`
returns the exact array of phased-in battlefield creatures currently attacking whose `ObjectId` is
not in `resolveRefIdsWith ops g env .this` (independent of whether `hoist` is populated). -/
theorem evalObjectsWith_battleCry_affected (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true) :
    evalObjectsWith ops g env
        (.inZones .battlefield (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking])) =
      (g.battlefield.filter (fun o =>
        !(resolveRefIdsWith ops g env .this).contains o.id &&
          (g.types o).contains .creature &&
          (o.status.attacking || o.lkiLayer6.any (·.attacking)))).map ObjectView.live := by
  unfold evalObjectsWith defaultEvalFuel
  have hst : boardState g env = g := by simp [boardState, hlb]
  rw [evalObjectsFuel.eq_def]
  change evalInZonesFuel ops g env #[.battlefield] false ((boardState g env).players.map (·.id))
    (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking]) (fun _ => true) 4095 = _
  rw [evalInZonesFuel.eq_def]
  dsimp only
  have hcb : (#[ZoneKind.battlefield].contains ZoneKind.battlefield) = true := by simp; rfl
  rw [hst, predMentionsPhasedOut_battleCry_pred, hcb, attachedToHostExprs_battleCry_pred]
  simp only [Bool.not_false, Bool.true_and, ↓reduceIte, Array.isEmpty_empty,
    collectInZonesCandidates_battlefield_clean ops g env _ hlki hok]
  cases hbf : (g.battlefield.map ObjectView.live).isEmpty with
  | true =>
    have hempty : g.battlefield.map ObjectView.live = #[] := Array.isEmpty_iff.mp hbf
    have hsz0 : g.battlefield.size = 0 := by
      have h1 := congrArg Array.size hempty
      simpa using h1
    have hbf0 : g.battlefield = #[] := Array.eq_empty_of_size_eq_zero hsz0
    simp [hbf0]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.true_or, Bool.not_true]
    have hsz : (#[ZoneKind.battlefield].size == 1) = true := rfl
    simp only [hsz, ↓reduceIte]
    rw [Array.filter_map]
    congr 1
    congr 1
    funext o
    split
    · apply evalObjectPredFuel_battleCry_pred_hoist ops g env o _ 4091 hlb
      rw [buildHoistedPredCtxFuel.eq_def]
      dsimp only
      rw [collectHoistableRefs_battleCry_pred]
      have hbeq : (ObjectRef.this == ObjectRef.this) = true := rfl
      have hmap : Array.map (fun r => (r, resolveRefIdsWith ops g env r)) #[ObjectRef.this] =
          #[(ObjectRef.this, resolveRefIdsWith ops g env ObjectRef.this)] := by
        simp
      have hfind : (#[(ObjectRef.this, resolveRefIdsWith ops g env .this)].find?
          (fun x => x.1 == ObjectRef.this)) =
          some (.this, resolveRefIdsWith ops g env .this) := by
        simp [Array.find?, hbeq]
      dsimp only
      rw [hmap, hfind]
    · apply evalObjectPredFuel_battleCry_pred_hoist ops g env o {} 4091 hlb
      simp [Array.find?]

/-- CR 702.91a / CR 110.1 / CR 113.7a / CR 400.7 / CR 611.2c / CR 702.26b: When `ops.sourceObj? = none`
and `env.sourceId = some sid` (as in trigger-resolution `interpEnv`), Battle cry's affected-creature
expression evaluates to every phased-in battlefield creature currently attacking with `o.id != sid`,
whether `sid` is still on the battlefield, removed from combat, phased out, or has departed. -/
theorem evalObjectsWith_battleCry_affected_sourceId (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (sid : ObjectId)
    (hlb : env.lookBackState? = none) (hlki : env.lkiObjects = #[])
    (hok : ∀ o, ops.ok o = true)
    (hsrcObj : ops.sourceObj? = none) (hsid : env.sourceId = some sid) :
    evalObjectsWith ops g env
        (.inZones .battlefield (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking])) =
      (g.battlefield.filter (fun o =>
        o.id != sid &&
          (g.types o).contains .creature &&
          (o.status.attacking || o.lkiLayer6.any (·.attacking)))).map ObjectView.live := by
  rw [evalObjectsWith_battleCry_affected ops g env hlb hlki hok]
  have href : resolveRefIdsWith ops g env .this = #[sid] := by
    unfold resolveRefIdsWith
    simp [hsrcObj, hsid]
  rw [href]
  congr 1
  congr 1
  funext o
  have hmem : (!((#[sid] : Array ObjectId).contains o.id)) = (o.id != sid) := by
    simp only [Array.contains, ← Array.any_toList, List.any_cons, List.any_nil, Bool.or_false, bne]
  rw [hmem]

end EvalExpr
end Mtg.Engine
