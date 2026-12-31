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
def matchesPlayerRelation (st : Game) (env : EvalEnv)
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

def isCombatBoundary : RulesEvent → Bool
  | .turn (.stepBegan .beginningOfCombat _)
  | .turn (.phaseBegan .combat)
  | .turn (.turnBegan _ _) => true
  | _ => false

/-- Find the event index where `aid` became an attacking creature in the current combat
phase at or before `beforeIdx` (`attackersDeclared` or `becameAttacking`). -/
def findAttackStartThisCombatBefore (evs : Array GameEvent) (aid : ObjectId)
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
def leftCombatInWindow (evs : Array GameEvent) (id : ObjectId)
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
def findLastAttackDepartureThisCombat (evs : Array GameEvent) (aid : ObjectId) :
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
def liveAttackTargetDefending (st : Game) (atkId? : Option ObjectId) (atkCtrl : PlayerId)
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
def departedAttackTargetDefending (st : Game) (aid : ObjectId) (atkEndIdx : Nat)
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
def defOfObjectView (st : Game) (v : ObjectView) : AttackerDefendingResult :=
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
def evalDefendingPlayer (ops : CharacteristicOps) (g : Game) (env : EvalEnv) :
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

def collectInZonesCandidates (ops : CharacteristicOps) (st : Game) (env : EvalEnv)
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
        if ownerOk o then
          if o.status.faceDown then
            -- CR 406.3a: A card exiled face down has no characteristics (no name, card types,
            -- supertypes, subtypes, colors, mana cost, P/T, or abilities), while remaining
            -- an exiled card with its owner, counters, and zone status.
            acc := acc.push (.lki {
              id := some o.id
              owner := o.owner
              controller := o.controller
              zone := .exile
              faceDown := true
              warpedTurn := o.status.warpedTurn
              counters := o.status.toCounterBag
              token := o.printed.isToken
              isCopy := o.isCopy
              isCommander := o.isCommander
            })
          else
            acc := acc.push (.live o)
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

def collectTopOfLibrary (st : Game) (owners : Array PlayerId) (n : Nat) :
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

private def evalCostPaidObjects (ops : CharacteristicOps) (g st : Game) (env : EvalEnv)
    (discardOnly : Bool := false) (exileOnly : Bool := false) : Array ObjectView :=
  if !discardOnly && !exileOnly && !env.costPaidObjects.isEmpty then
    dedupViews (env.costPaidObjects.filterMap fun oid =>
      -- CR 400.7 / 608.2h: a spell exiled from the stack as a cost (e.g. Synthesis Pod)
      -- must be inspected using its pre-exile stack LKI snapshot so chosen X is preserved.
      match st.events.reverse.findSome? (fun e =>
        match e.cause?.map EventCause.unreplaced, e.change with
        | some (.costPayment .exile _ _), .rules (.zone (.moved before after .stack .exile ..)) =>
          if after.id == some oid then some (.lki before) else none
        | _, _ => none) with
      | some v => some v
      | none => resolveObjectView? g env oid)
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
          match e.cause?.map EventCause.unreplaced, e.change with
          | some (.costPayment kind _ (some forObj)), .rules (.zone (.moved before after fromZ ..)) =>
            if (!discardOnly || kind == .discard) && (!exileOnly || kind == .exile) && matchIds.contains forObj then
              if fromZ == .battlefield || fromZ == .stack then
                -- CR 400.7 / 608.2h: objects moved from the battlefield or stack as a cost
                -- (sacrifice, bounce, exiling a spell on the stack such as Synthesis Pod) are
                -- inspected using last known battlefield/stack characteristics (preserving X).
                (nonTap.push (.lki before), taps)
              else
                match after.id.orElse (fun _ => before.id) with
                | some oid =>
                  match resolveObjectView? g env oid with
                  | some v => (nonTap.push v, taps)
                  | none => (nonTap.push (.lki after), taps)
                | none => (nonTap.push (.lki after), taps)
            else (nonTap, taps)
          | some (.costPayment .tap _ (some forObj)), .rules (.permanent (.tapped eo _ _))
          | some (.costPayment .crew _ (some forObj)), .rules (.permanent (.tapped eo _ _))
          | some (.costPayment .saddle _ (some forObj)), .rules (.permanent (.tapped eo _ _)) =>
            if !discardOnly && !exileOnly && matchIds.contains forObj then
              match eo.id.bind (resolveObjectView? g env) with
              | some v => (nonTap, taps.push v)
              | none => (nonTap, taps)
            else (nonTap, taps)
          | some (.costPayment .unattach _ (some forObj)), .rules (.permanent (.unattached eo _)) =>
            if !discardOnly && !exileOnly && matchIds.contains forObj then
              match eo.id.bind (resolveObjectView? g env) with
              | some v => (nonTap.push v, taps)
              | none => (nonTap, taps)
            else (nonTap, taps)
          | _, .rules (.cast (.announced obj _ _ costs)) =>
            if !discardOnly && !exileOnly && matchIds.contains obj then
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
      if discardOnly || exileOnly || !nonTapViews.isEmpty then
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

def countTurnEventsWith (st : Game) (kind : TurnEventCountKind)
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
    let mut seenDmgSrcIds : Array ObjectId := #[]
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
        | .died, .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _ false)) =>
          if !before.phasedOut && matchesCtrl before.controller && matchesPred i before then
            n := n + 1
        | .leftBattlefield, .rules (.zone (.moved before _ .battlefield toZ _ _ _ _ false)) =>
          if toZ != .battlefield && !before.phasedOut && matchesCtrl before.controller && matchesPred i before then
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
        | .exiledFromBattlefield, .rules (.zone (.moved before _ .battlefield .exile _ _ _ _ false)) =>
          if !before.phasedOut && matchesCtrl before.controller && matchesPred i before then
            n := n + 1
        | .distinctDamageSources, .rules (.damage (.dealt pkts)) =>
          for pkt in pkts do
            if pkt.amount > 0 && matchesCtrl (pkt.source.controller.orElse (fun _ => some pkt.source.owner)) &&
                matchesPred i pkt.source then
              match pkt.source.id with
              | some oid =>
                if !seenDmgSrcIds.contains oid then
                  seenDmgSrcIds := seenDmgSrcIds.push oid
                  n := n + 1
              | none => n := n + 1
        | .cardPutIntoGraveyardFromAnywhere, .rules (.zone (.moved before after fromZ (.graveyard gyOwner) _ _ _ _ _)) =>
          let fromNonGy := match fromZ with | .graveyard _ => false | _ => true
          if fromNonGy && !before.token && !after.token && !after.isCopy &&
              pids.contains gyOwner && matchesPred i after then
            n := n + 1
        | .cardPutIntoGraveyardFromOtherThanBattlefield, .rules (.zone (.moved before after fromZ (.graveyard gyOwner) _ _ _ _ _)) =>
          let fromOther := match fromZ with | .graveyard _ | .battlefield => false | _ => true
          if fromOther && !before.token && !after.token && !after.isCopy &&
              pids.contains gyOwner && matchesPred i after then
            n := n + 1
        | _, _ => pure ()
    return n
  Int.ofNat count

@[noinline] def evalPlayerPredLeaf (ops : CharacteristicOps) (g : Game)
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
  | .beingAttacked =>
    st.battlefield.any fun a => a.status.attacking && a.status.attackingTarget == some (.player p)
  | .isChosenPlayer =>
    match sourceViewWith? ops g env with
    | some sv => viewChosenPlayer? sv == some p || viewSecondChosenPlayer? sv == some p
    | none => false
  | .isSecretChosenPlayer =>
    ((sourceViewWith? ops g env).bind viewChosenPlayer?) == some p
  | .isSeat idx => p.idx == idx
  | .thatPlayer =>
    match env.triggerPlayers.find? (·.1 == .actor) <|> env.triggerPlayers.find? (·.1 == .damagedPlayer) with
    | some (_, tp) => p == tp
    | none => true
  | .highestSpeedStrict =>
    let living := st.livingPlayers
    match st.findPlayer? p with
    | some pl =>
      living.any (·.id == p) &&
        living.all fun q => q.id == p || pl.speedValue > q.speedValue
    | none => false
  | .strictlyMostLife =>
    let living := st.livingPlayers
    match st.findPlayer? p with
    | some pl =>
      living.any (·.id == p) &&
        living.all fun q => q.id == p || pl.life > q.life
    | none => false
  | .castOrPutNontokenDuringLastTurn =>
    st.playerCastOrPutNontokenDuringLastTurn p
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
  | .lifeLeHalfStarting strict =>
    match st.findPlayer? p with
    | some pl => if strict then pl.life * 2 < pl.startingLife else pl.life * 2 ≤ pl.startingLife
    | none => false
  | .hasFullParty =>
    -- CR 700.8c: A player has a full party iff there are four creatures in that player's party.
    st.hasFullParty p
  | .attackedYouThisTurn =>
    -- CR 508.1k / LTR ruling 12829 (*Faramir, Prince of Ithilien*): only creatures declared as
    -- attackers targeting YOU directly (NOT planeswalkers you control, NOT battles, NOT entered attacking).
    let (lo, hi) := st.turnEventRange st.turnNumber
    let hi' := min hi st.events.size
    Id.run do
      for h : i in [lo:hi'] do
        let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
        if e.turn == st.turnNumber then
          match e.change with
          | .rules (.combat (.attackersDeclared atkP decls)) =>
            if atkP == p && decls.any (fun (_, tgt) => tgt == .player env.controller) then
              return true
          | _ => pure ()
      return false
  | .attackedYouOrPlaneswalkerThisTurn =>
    -- CR 508.1k (Sandswirl Wanderglyph): only creatures declared as attackers targeting you or a
    -- planeswalker you controlled at declaration time (NOT battles, NOT creatures that entered attacking).
    let (lo, hi) := st.turnEventRange st.turnNumber
    let hi' := min hi st.events.size
    Id.run do
      for h : i in [lo:hi'] do
        let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
        if e.turn == st.turnNumber then
          match e.change with
          | .rules (.combat (.attackersDeclared atkP decls)) =>
            if atkP == p && decls.any (fun (atkEo, tgt) =>
                match tgt with
                | .player q => q == env.controller
                | .planeswalker pwId =>
                  match atkEo.attackingDefendingPlayer? with
                  | some defP => defP == env.controller
                  | none => st.objectControllerAt? pwId i == some env.controller
                | .battle _ => false) then
              return true
          | _ => pure ()
      return false
  | .notAttackedByThisLastCombat =>
    match (sourceViewWith? ops g env).bind ObjectView.id? with
    | none => true
    | some sid =>
      Id.run do
        let mut activePl : PlayerId := st.startingPlayer
        let mut inCtrlCombat : Bool := false
        let mut curCombatAttacked : Array PlayerId := #[]
        let mut lastFinishedAttacked : Array PlayerId := #[]
        for e in st.currentGameEvents do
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
  | .attackingYouDirectly =>
    st.battlefield.any fun a =>
      a.status.attacking &&
        a.status.attackingTarget == some (.player env.controller) &&
        st.controllerOf a == some p
  | .votedForYourChoice =>
    let myChoices : Array VoteChoice := env.triggerVotes.filterMap fun (v, c) =>
      if v == env.controller then some c else none
    env.triggerVotes.any fun (v, c) => v == p && myChoices.contains c
  | .votedAgainstYourChoice =>
    let myChoices : Array VoteChoice := env.triggerVotes.filterMap fun (v, c) =>
      if v == env.controller then some c else none
    env.triggerVotes.any fun (v, c) => v == p && !myChoices.contains c
  | .lastChoseAnchor anchor =>
    (st.findPlayer? p).any (fun pl => pl.lastChosenAnchor == some anchor)
  | _ => false

@[noinline] def evalPlayerLeaf (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (st : Game) (expr : PlayerExpr) : Array PlayerId :=
  match expr with
  | .you => if st.stillInGame env.controller then #[env.controller] else #[]
  | .activePlayer => if st.stillInGame st.activePlayer then #[st.activePlayer] else #[]
  | .attackingPlayer =>
    let team := st.players.filterMap fun pl =>
      if st.stillInGame pl.id && st.isOnActiveTeam pl.id then some pl.id else none
    if !team.isEmpty then team
    else if st.stillInGame st.activePlayer then #[st.activePlayer]
    else #[]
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
  | .allTargets =>
    env.targetSlots.foldl (fun acc slot =>
      slot.foldl (fun a t =>
        match t with
        | .player p => if st.stillInGame p then pushUnique a p else a
        | .permanent _ | .card _ => a) acc) #[]
  | .otherChosenPlayer =>
    match sourceViewWith? ops g env with
    | some sv =>
      match viewChosenPlayer? sv, viewSecondChosenPlayer? sv with
      | some p1, some p2 =>
        let damaged? :=
          (env.triggerPlayers.find? (·.1 == .damagedPlayer)).map Prod.snd
            <|> (env.triggerPlayers.find? (·.1 == .actor)).map Prod.snd
        match damaged? with
        | some dp =>
          if dp == p1 then if st.stillInGame p2 then #[p2] else #[]
          else if dp == p2 then if st.stillInGame p1 then #[p1] else #[]
          else #[]
        | none => #[]
      | _, _ => #[]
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

@[noinline] def evalCombatRoleLeaf (st : Game) (v : ObjectView)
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
    | .blockingAlone =>
      !o.status.blocking.isEmpty &&
        (st.battlefield.filter (fun x => !x.status.blocking.isEmpty)).size == 1
    | .blocked => isAtk && o.status.blocked
    | .unblocked => isAtk && !o.status.blocked
    | .attackingBattle =>
      isAtk && match o.status.attackingTarget with | some (.battle _) => true | _ => false
    | _ => false
  | .lki eo =>
    match role with
    | .attacking => eo.attacking
    | .attackingAlone => eo.attackingAlone
    | .blocking => eo.blocking
    | .blockingAlone =>
      eo.blocking &&
        (st.battlefield.filter (fun x => !x.status.blocking.isEmpty && some x.id != eo.id)).isEmpty
    | .blocked => eo.attacking && eo.blocked
    | .unblocked => eo.attacking && !eo.blocked
    | .attackingBattle =>
      eo.attacking && match eo.attackingTarget with | some (.battle _) => true | _ => false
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

def viewBlockingAnyIn (v : ObjectView) (atkIds : Array ObjectId) : Bool :=
  match v with
  | .live o => o.status.blocking.any atkIds.contains
  | .lki eo => eo.blockingIds.any atkIds.contains

@[noinline] private def evalObjectKindPredWith (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (st : Game) (v : ObjectView) (k : ObjectCategory) : Bool :=
  match k with
  | .card => viewIsCard st v
  | .doubleFaced =>
    match v with
    | .live o => o.printed.otherFace.isSome
    | .lki eo => eo.printed.any (·.otherFace.isSome)
  | .warpedInExile =>
    match v with
    | .live o => o.zone == .exile && o.status.warpedTurn.isSome
    | .lki eo => eo.zone == .exile && eo.warpedTurn.isSome
  | .transformed =>
    match v with
    | .live o => o.status.transformed && !o.printed.isModalDfc && o.meldCards.isNone
    | .lki eo => eo.transformed && !eo.printed.any (·.isModalDfc)
  | .suspended =>
    let hasSusp := viewHasKeywordWith ops st v (.param .suspend)
    match v with
    | .live o => o.zone == .exile && o.status.counterCount .time > 0 && hasSusp
    | .lki eo => eo.zone == .exile && CounterBag.count eo.counters .time > 0 && hasSusp
  | .foretold =>
    match v with
    | .live o => o.zone == .exile && o.status.faceDown && o.status.foretoldTurn.isSome
    | .lki eo => eo.zone == .exile && eo.faceDown && eo.printed.isSome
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
  | .hasAnotherActivatedAbility =>
    match v with
    | .live o =>
      match ops.hasAnotherActivatedAbility? with
      | some f => f st o
      | none =>
        !Game.isFaceDownMasked o && (st.baseCard o).allActivatedAbilities.size ≥ 2
    | .lki eo =>
      match eo.copiable.orElse (fun _ => eo.printed) with
      | some bc => bc.allActivatedAbilities.size ≥ 2
      | none => false
  | .hasTapActivatedAbility =>
    match v with
    | .live o =>
      match ops.hasTapActivatedAbility? with
      | some f => f st o
      | none =>
        !Game.isFaceDownMasked o &&
          ((st.baseCard o).allActivatedAbilities.any (fun ab => ab.cost.items.contains .tapSelf) ||
            (o.isOnBattlefield && (st.subtypes o).any (fun s => s.basicLandManaColor?.isSome)))
    | .lki eo =>
      match eo.copiable.orElse (fun _ => eo.printed) with
      | some bc => bc.allActivatedAbilities.any (fun ab => ab.cost.items.contains .tapSelf)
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
  | .outlaw =>
    -- CR 700.12a / CR 612.2: Outlaws are Assassins, Mercenaries, Pirates, Rogues, and Warlocks.
    let subs := viewSubtypes st v
    subs.any fun s =>
      s == .assassin || s == .mercenary || s == .pirate || s == .rogue || s == .warlock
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
        (match v with
         | .live o => o.exiledBy == some sid
         | .lki eo => (eo.id.bind st.findObject?).any (·.exiledBy == some sid)) ||
          (st.allLinkedExilesOf sid).contains oid
      | _, _ => false
  | .lastChosenBySource =>
    v.zone == .exile &&
      match (ops.sourceObj?.map (·.id)).orElse (fun _ => env.sourceId), v.id? with
      | some sid, some oid =>
        (st.allLinkedObjectsOf sid).contains oid &&
          ((match v with
            | .live o => o.exiledBy == some sid
            | .lki eo => (eo.id.bind st.findObject?).any (·.exiledBy == some sid)) ||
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
                | .preventAllDamageFromSource s _ => refersTo s
                | .preventDamageToPlayerWith _ _ _ _ chosenSrc? _ _ _ => chosenSrc?.any refersTo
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
            | .endStepExile id | .endStepDestroy id | .endStepSacrifice id | .cleanupSacrifice id
            | .endStepSacrificeUnless id _ | .endOfCombatExile id | .endOfCombatSacrifice id
            | .endStepGraveReturn id _ | .atOwnersNextDeclareAttackers id .. | .reboundCast id | .suspendCast id | .miracleCast id _
            | .madnessCast id _ | .siegeDefeated id =>
              refersTo id
            | .endStepExileUnless id _ srcId? =>
              refersTo id || srcId?.any refersTo
            | .generic _ _ _ _ _ _ capTgts _ =>
              capTgts.any fun | .permanent tid | .card tid => refersTo tid | _ => false
            | _ => false
        referredByStack || referredByReplOrPrev || referredByDelayed
  | .nameless => (viewNames st v).isEmpty

@[noinline] def evalObjectPredLeaf (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (st : Game) (v : ObjectView) (hoist : HoistedPredCtx)
    (pred : ObjectPred) : Bool :=
  match pred with
  | .hasType t => (viewTypes st v).contains t
  | .hasCardTypeFromStep sv =>
    match (env.stepOutcome? sv).bind (·.chosenCardType?) with
    | some ct => (viewTypes st v).contains ct
    | none => false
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
  | .hasSubtype (.anyFromStep sv) =>
    match env.stepOutcome? sv with
    | some so => so.chosenSubtypes.any (viewHasSubtype st v)
    | none => false
  | .matchesChosenLandOrNonland sv =>
    match (env.stepOutcome? sv).bind (·.chosenLandOrNonland?) with
    | some wantLand => (viewTypes st v).contains .land == wantLand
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
  | .cardTypeCount op n =>
    let distinctTypes := (viewTypes st v).foldl pushUnique #[]
    op.eval (Int.ofNat distinctTypes.size) (Int.ofNat n)
  | .named (.literal nm) => !nm.isEmpty && (viewNames st v).contains nm
  | .named .chosenOnSource =>
    let chosen? :=
      ((sourceViewWith? ops g env).bind viewChosenName?)
        <|> ((st.resolvingAbility.orElse fun _ => st.resolvingSpell).bind fun sid =>
          (st.findObject? sid).bind (·.status.chosenName))
        <|> (env.stepEnv.reverse.findSome? fun (_, ov) => ov.chosenName?)
    match chosen? with
    | some nm => !nm.isEmpty && (viewNames st v).contains nm
    | none => false
  | .named .anyChosenOnSource =>
    match sourceViewWith? ops g env with
    | some (.live src) =>
      let nms := viewNames st v
      src.status.chosenName.any (fun nm => !nm.isEmpty && nms.contains nm) ||
        src.status.chosenNames.any (fun nm => !nm.isEmpty && nms.contains nm)
    | some (.lki eo) =>
      let nms := viewNames st v
      eo.chosenName.any (fun nm => !nm.isEmpty && nms.contains nm)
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
  | .hasActivatedAbility =>
    match v with
    | .live o =>
      match ops.hasActivatedAbility? with
      | some f => f st o
      | none =>
        !Game.isFaceDownMasked o &&
          (!(st.baseCard o).allActivatedAbilities.isEmpty ||
            (st.baseCard o).subtypes.any (fun s => s.basicLandManaColor?.isSome) ||
            (o.isOnBattlefield && (st.subtypes o).any (fun s => s.basicLandManaColor?.isSome)))
    | .lki eo =>
      match eo.copiable.orElse (fun _ => eo.printed) with
      | some bc => !bc.allActivatedAbilities.isEmpty || bc.subtypes.any (fun s => s.basicLandManaColor?.isSome)
      | none => false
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
      let isStackSelf :=
        match v, ref with
        | .lki eo, .this =>
          eo.zone == .stack && ids.any (fun sid => GameEvent.stackSpellIdOf st.events sid == oid)
        | _, _ => false
      !ids.contains oid && !isStackSelf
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
  | .inZone zk => v.zone.kind == zk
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
  | .hasNonbasicLandType =>
    (viewSubtypes st v).any CardSubtype.isNonbasicLandType
  | .hasAdventure =>
    match v with
    | .live o => (st.baseCard o).adventure.isSome && !o.isAdventureSpell
    | .lki eo => eo.printed.any (fun c => c.adventure.isSome) && !eo.subtypes.contains .adventure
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
    (v : ObjectView) (ch : SharedCharacteristic) (others : Array ObjectView)
    (withAll : Bool := false) : Bool :=
  if others.isEmpty then false
  else
    let check (pred : ObjectView → Bool) : Bool :=
      if withAll then others.all pred else others.any pred
    match ch with
    | .color =>
      let myCols := viewColorsWith ops st v
      check fun other =>
        myCols.sharesColor (viewColorsWith ops st other)
    | .cardType =>
      let myTypes := viewTypes st v
      check fun other =>
        let oTypes := viewTypes st other
        myTypes.any oTypes.contains
    | .permanentType =>
      let isPermType : CardType → Bool
        | .artifact | .battle | .creature | .enchantment | .land | .planeswalker => true
        | _ => false
      let myTypes := (viewTypes st v).filter isPermType
      check fun other =>
        let oTypes := viewTypes st other
        myTypes.any oTypes.contains
    | .creatureType =>
      let mySubs := viewSubtypes st v
      check fun other =>
        let oSubs := viewSubtypes st other
        mySubs.any fun s => s.isCreatureType && oSubs.contains s
    | .landType =>
      let mySubs := viewSubtypes st v
      check fun other =>
        let oSubs := viewSubtypes st other
        mySubs.any fun s => s.kind == .land && oSubs.contains s
    | .subtype =>
      let mySubs := viewSubtypes st v
      check fun other =>
        let oSubs := viewSubtypes st other
        mySubs.any oSubs.contains
    | .name =>
      -- CR 201.2a / 709.4a / 709.5: nameless face-down permanents and fully-locked Rooms have no name
      -- and never share a name; a Room with two unlocked doors has both half names.
      let myNames := viewNames st v
      !myNames.isEmpty && check fun other =>
        let oNames := viewNames st other
        myNames.any fun nm => !nm.isEmpty && oNames.contains nm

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
      st.currentGameEvents.any fun e =>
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
  | .wasDealtExcessDamageThisTurn =>
    match v.id? with
    | none => false
    | some oid =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
        match e.change with
        | .rules (.damage (.dealt pkts)) =>
          pkts.any fun pkt =>
            pkt.excess > 0 &&
              match pkt.recipient with
              | .permanent eo | .battle eo => eo.id == some oid
              | .player _ => false
        | _ => false) lo hi
  | .activatedThisTurn =>
    match v.id? with
    | none => false
    | some oid => v.zone == .battlefield && st.wasActivatedThisTurn oid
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
        | .rules (.zone (.moved before after .battlefield (.graveyard _) ..)) =>
          -- CR 702.26b: a phased-out permanent is treated as though it does not exist,
          -- so moving it out of the battlefield does not count as dying / being put into
          -- a graveyard from the battlefield (CR 700.4), whereas both halves of a melded
          -- permanent (CR 713.8) were put into the graveyard from the battlefield.
          !before.phasedOut && after.id == some oid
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
  | .turnedFaceUpThisTurn =>
    match v.id? with
    | none => false
    | some oid =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.wasTurnedFaceUpThisTurn st.events st.turnNumber oid lo hi
  | .surveilledIntoGraveyardThisTurn =>
    match v.id? with
    | none => false
    | some oid =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.wasSurveilledIntoGraveyardThisTurn st.events st.turnNumber env.controller oid lo hi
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
      st.currentGameEvents.any fun e =>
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
  | .milledThisTurn =>
    match v.id? with
    | none => false
    | some oid =>
      let (lo, hi) := st.turnEventRange st.turnNumber
      GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
        match e.change with
        | .rules (.zone (.moved _ after (.library _) _ .mill _ _ _)) =>
          after.id == some oid
        | _ => false) lo hi
  | .enlistedThisCombat =>
    match v with
    | .live o =>
      if o.status.enlistedThisCombat then true
      else
        let (lo, hi) := st.turnEventRange st.turnNumber
        Id.run do
          let mut enlisted := false
          for i in [lo:hi] do
            let some e := st.events[i]? | continue
            match e.change with
            | .rules (.turn (.phaseBegan .combat)) | .rules (.turn (.phaseEnded .combat)) =>
              enlisted := false
            | .engine (.object oid (.enlistedThisCombat b)) =>
              if oid == o.id then enlisted := b
            | _ => pure ()
          return enlisted
    | .lki eo =>
      match eo.id with
      | none => false
      | some oid =>
        let (lo, hi) := st.turnEventRange st.turnNumber
        Id.run do
          let mut enlisted := false
          for i in [lo:hi] do
            let some e := st.events[i]? | continue
            match e.change with
            | .rules (.turn (.phaseBegan .combat)) | .rules (.turn (.phaseEnded .combat)) =>
              enlisted := false
            | .engine (.object id (.enlistedThisCombat b)) =>
              if id == oid then enlisted := b
            | _ => pure ()
          return enlisted
  | .enteredByThisAbility =>
    match v.id?, (ops.sourceObj?.map (·.id)).orElse (fun _ => env.sourceId) with
    | some oid, some srcId =>
      let rec causeFromSource : EventCause → Bool
        | .oneShotEffect _ (some s) => s == srcId
        | .replaced _ orig => causeFromSource orig
        | _ => false
      st.currentGameEvents.any fun e =>
        match e.change, e.cause? with
        | .rules (.zone (.moved _ after fromZ .battlefield ..)), some c =>
          fromZ != .battlefield && after.id == some oid && causeFromSource c
        | .rules (.zone (.created eo _)), some c =>
          eo.zone == .battlefield && eo.id == some oid && causeFromSource c
        | _, _ => false
    | _, _ => false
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
      st.currentGameEvents.foldl (fun dealt e =>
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
@[noinline] private def evalFirstCounterPutThisTurnCore (st : Game) (v : ObjectView)
    (kind? : Option CounterKind := none) : Bool :=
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
          if e.countersPutInEvent.any (fun (eo, k, n, _) =>
              eo.id == some oid && n > 0 && kind?.all (· == k)) then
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
  | .tokenCreator boundId? =>
    match boundId? with
    | some raw =>
      match st.findObject? ⟨raw⟩ with
      | some co => if co.isOnBattlefield then #[.live co] else #[]
      | none => #[]
    | none => #[]
  | .target slot | .outerTarget slot => resolveRefViewsWith ops g env (.target slot)
  | .attachedHost => resolveRefViewsWith ops g env .attachedHost
  | .triggerSubject => resolveRefViewsWith ops g env .triggerSubject
  | .triggerAttachment =>
    match env.triggerAttachmentId? with
    | some aid =>
      match resolveObjectView? g env aid with
      | some v => #[v]
      | none => #[]
    | none => #[]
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
  | .costPaidDiscards => evalCostPaidObjects ops g st env (discardOnly := true)
  | .costPaidExiled => evalCostPaidObjects ops g st env (exileOnly := true)
  | .convokedByThis =>
    let spellId? :=
      (env.sourceId.orElse (fun _ => env.sourceSnapshot.bind (·.id))).map
        (GameEvent.stackSpellIdOf st.events)
    match spellId? with
    | none => #[]
    | some sid =>
      let tappedPairs : Array (ObjectId × EventObject) := st.events.foldl (fun acc e =>
        match e.change, e.cause? with
        | .rules (.permanent (.tapped tappedObj _ _)), some (.costPayment .convoke _ forObj) =>
          if forObj == some sid then
            match tappedObj.id with
            | some oid => if acc.any (·.1 == oid) then acc else acc.push (oid, tappedObj)
            | none => acc
          else acc
        | _, _ => acc) #[]
      tappedPairs.map fun (oid, tappedSnap) =>
        match st.findObject? oid with
        | some o => if o.isOnBattlefield then .live o else .lki tappedSnap
        | none => .lki tappedSnap
  | .candidate =>
    match ops.candidateView? with
    | some cv => #[cv]
    | none => #[]
  | .manifestDreadGraveyard =>
    (resolveRefViewsWith ops g env .triggerSubject).filter fun
      | .live o => o.zone == .graveyard o.owner
      | .lki _ => false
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

@[noinline] private def evalCraftedWithViews (st : Game) (srcs : Array ObjectView) :
    Array ObjectView :=
  dedupViews (srcs.foldl (fun acc sv =>
    let ids :=
      match sv with
      | .live o => o.status.craftedWith
      | .lki eo => eo.craftedWith
    ids.foldl (fun a cid =>
      match st.findObject? cid with
      | some eo => if eo.zone == .exile && !eo.printed.isToken then a.push (.live eo) else a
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
  | .etbLifePaidOnSource =>
    Int.ofNat (((resolveRefViewsWith ops g env .this)[0]?.bind viewEtbLifePaid?).getD 0)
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
      | .revealedCardsCount => Int.ofNat out.revealedCount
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
      | .rolledSixCount => Int.ofNat out.rolledSixCount
      | .matchingManaValueCount => Int.ofNat out.matchingManaValueCount
      | .movedFromHandCount => Int.ofNat out.movedFromHandCount
      | .movedToGraveyardCount => Int.ofNat out.movedToGraveyardCount
      | .putOnTopCount => Int.ofNat out.putOnTopCount
      | .optACount => Int.ofNat out.optACount
      | .optBCount => Int.ofNat out.optBCount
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
  | .playersWhoLostCount =>
    Int.ofNat (st.players.filter (·.lost)).size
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

@[noinline] def evalAggregateViews (ops : CharacteristicOps) (st : Game)
    (op : AggOp) (metric : ObjectMetric) (views : Array ObjectView) : Int :=
  match op, metric with
  | .count, _ => Int.ofNat views.size
  | .countDistinct, .name =>
    let uniq := views.foldl (fun acc v =>
      (viewNames st v).foldl (fun a nm =>
        if nm.isEmpty || a.contains nm then a else a.push nm) acc) (#[] : Array String)
    Int.ofNat uniq.size
  | _, _ =>
    let vals : Array Int := views.filterMap fun v =>
      match metric with
      | .one => some 1
      | .name => if (viewNames st v).isEmpty then none else some 1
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
(CR 201.2a / 709.4a / 709.5 / Mechanized Production). -/
private def evalMaxSameNameCount (st : Game) (views : Array ObjectView) : Int := Id.run do
  let mut counts : Array (String × Nat) := #[]
  for v in views do
    let mut objSeen : Array String := #[]
    for nm in viewNames st v do
      if !nm.isEmpty && !objSeen.contains nm then
        objSeen := objSeen.push nm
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

private def evalPermanentTypeCount (st : Game) (views : Array ObjectView) : Int :=
  let seen := views.foldl (fun acc v =>
    (viewTypes st v).foldl (fun a ct => if ct.isPermanentType then pushUnique a ct else a) acc) #[]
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

@[noinline] private def evalManaSpentViews (ops : CharacteristicOps) (g st : Game) (env : EvalEnv)
    (views : Array ObjectView) (objsExpr : ObjectExpr) (distinctColors : Bool)
    (fromArtifactOnly : Bool := false) (fromSubtype? : Option SubtypeRef := none)
    (fromCreatureOnly : Bool := false) (ofColor? : Option ColorRef := none) : Int :=
  let oids0 := views.filterMap ObjectView.id?
  let oids : Array ObjectId :=
    if !oids0.isEmpty then oids0
    else
      match objsExpr with
      | .triggerSubject =>
        if !env.triggerSubjectIds.isEmpty then env.triggerSubjectIds
        else match env.triggerSubjectId with | some oid => #[oid] | none => #[]
      | .this => match env.sourceId with | some oid => #[oid] | none => #[]
      | _ => #[]
  let isResolvingActivatedAb : Bool :=
    match objsExpr, st.resolvingAbility with
    | .this, some abId =>
      (st.findObject? abId).any (fun o => o.abilityEffect.isSome && o.triggeredAbility.isNone)
    | _, _ => false
  let units0 :=
    if isResolvingActivatedAb then
      match st.resolvingAbility with
      | some abId => manaUnitsSpentOnActivation st.events abId
      | none => #[]
    else
      oids.foldl (fun acc oid => acc ++ manaUnitsSpentOn st.events oid) #[]
  let units0b := if fromCreatureOnly then units0.filter (·.fromCreature) else units0
  let units1 := if fromArtifactOnly then units0b.filter (·.fromArtifact) else units0b
  let units2 : Array ManaUnit :=
    match fromSubtype? with
    | none => units1
    | some (.literal sub) =>
      units1.filter fun u => u.sourceSubtypes.contains sub || (sub == CardSubtype.treasure && u.fromTreasure)
    | some .chosenOnSource =>
      match (sourceViewWith? ops g env).bind viewChosenSubtype? with
      | some sub =>
        units1.filter fun u => u.sourceSubtypes.contains sub || (sub == CardSubtype.treasure && u.fromTreasure)
      | none => #[]
    | some (.fromStep sv) =>
      match (env.stepOutcome? sv).bind (·.chosenSubtype?) with
      | some sub =>
        units1.filter fun u => u.sourceSubtypes.contains sub || (sub == CardSubtype.treasure && u.fromTreasure)
      | none => #[]
    | some (.anyFromStep sv) =>
      let subs := ((env.stepOutcome? sv).map (·.chosenSubtypes)).getD #[]
      units1.filter fun u => subs.any fun sub => u.sourceSubtypes.contains sub || (sub == CardSubtype.treasure && u.fromTreasure)
  let units : Array ManaUnit :=
    match ofColor? with
    | none => units2
    | some (.literal c) => units2.filter fun u => u.mana == .colored c
    | some .chosenOnSource =>
      match (sourceViewWith? ops g env).bind viewChosenColor? with
      | some c => units2.filter fun u => u.mana == .colored c
      | none => #[]
    | some (.fromStep sv) =>
      match (env.stepOutcome? sv).bind (·.chosenColor?) with
      | some c => units2.filter fun u => u.mana == .colored c
      | none => #[]
    | some .commanderIdentity => units2
  if distinctColors then
    let cols := units.foldl (fun acc u =>
      match u.mana with
      | .colored c => pushUnique acc c
      | .colorless => acc) #[]
    Int.ofNat cols.size
  else
    Int.ofNat units.size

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
      | .offspring =>
        let fromEv := GameEvent.timesOffspring st.events oid
        if fromEv > 0 then fromEv
        else match st.proposedSpell with
          | some prop => if prop.spellId == oid then prop.timesOffspring else 0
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
  | .craftedWith srcExpr => some srcExpr
  | .targetsOf stackObj => some stackObj
  | _ => none

@[noinline] private def evalObjectsFromSingleObj (ops : CharacteristicOps) (g st : Game)
    (env : EvalEnv) (expr : ObjectExpr) (views : Array ObjectView) : Array ObjectView :=
  match expr with
  | .extremum dir metric _ => evalExtremumViews ops st dir metric views
  | .linkedExile srcExpr => evalLinkedExileViews st env views (srcExpr == .this)
  | .linkedObjects _ => evalLinkedObjectsViews st views
  | .craftedWith _ => evalCraftedWithViews st views
  | .targetsOf _ => evalTargetsOfViews g st env views
  | _ => #[]

private def valueExprSingleObj? : ValueExpr → Option ObjectExpr
  | .objectStat _ e | .objectBaseStat _ e | .counterCount _ e | .counterKindCount e
  | .aggregate _ _ e | .basicLandTypeCount e | .distinctManaValueCount e | .maxSameNameCount e
  | .maxSharingCreatureType e
  | .cardTypeCount e | .permanentTypeCount e | .subtypeCount _ e | .noncreatureSubtypeCount e | .colorCountAmong e
  | .chosenColorsMatchingCount e
  | .distinctExactTwoColorPairs e
  | .manaSymbols _ e _ | .manaSpent e _ _ _ _ _ | .castCount _ e | .spellChosenX e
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

private def predChecksMovedLki : ObjectPred → Bool
  | .controlledBy _ | .isToken _ => true
  | .hasSubtype (.literal s) => s == .aura
  | .stat .manaValue _ _ _ => true
  | .all ps | .any ps => ps.any predChecksMovedLki
  | .not p | .unlessBracketRemoved _ p => predChecksMovedLki p
  | _ => false

private def objectExprUsesMovedLki : ObjectExpr → Bool
  | .stepObjects _ | .costPaidObjects | .costPaidDiscards | .costPaidExiled => true
  | .filter inner _ => objectExprUsesMovedLki inner
  | _ => false

private def objExprFiltersMovedLki : ObjectExpr → Bool
  | .filter inner pred =>
    (objectExprUsesMovedLki inner && predChecksMovedLki pred) || objExprFiltersMovedLki inner
  | _ => false

@[noinline] def evalValueFromObjViews (ops : CharacteristicOps) (st : Game)
    (env : EvalEnv) (expr : ValueExpr) (views : Array ObjectView) : Int :=
  match expr with
  | .objectStat kind objExpr =>
    let statViews :=
      if objectExprUsesMovedLki objExpr && (kind == .power || kind == .toughness || kind == .manaValue) then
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
      if objectExprUsesMovedLki objExpr &&
          (metric == .stat .power || metric == .stat .toughness) then
        dedupViews (views.map (lkiBeforeLeavingBattlefield st))
      else if metric == .one && objExprFiltersMovedLki objExpr then
        dedupViews (views.map (lkiBeforeLeavingBattlefield st))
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
  | .permanentTypeCount _ => evalPermanentTypeCount st views
  | .subtypeCount cat _ => evalSubtypeCount st cat views
  | .noncreatureSubtypeCount _ => evalNoncreatureSubtypeCount st views
  | .colorCountAmong _ => evalColorCountAmong ops st views
  | .chosenColorsMatchingCount _ =>
    let chosen : ColorSet :=
      match ops.sourceObj?.orElse (fun _ => env.sourceId.bind st.findObject?) with
      | some src => src.status.chosenColors
      | none => ColorSet.empty
    if chosen.isColorless then 0
    else
      match (views[0]? : Option ObjectView) with
      | some v =>
        let cols := viewColorsWith ops st v
        Int.ofNat (Color.all.foldl (fun n c => if chosen.contains c && cols.contains c then n + 1 else n) 0)
      | none => 0
  | .distinctExactTwoColorPairs _ =>
    let pairs := views.foldl (fun acc v =>
      let cs := viewColorsWith ops st v
      if cs.count == 2 && !acc.contains cs then acc.push cs else acc) (#[] : Array ColorSet)
    Int.ofNat pairs.size
  | .manaSymbols cols _ fromStepColor? =>
    let effCols :=
      match fromStepColor?.bind (fun v => (env.stepOutcome? v).bind (·.chosenColor?)) with
      | some c => ColorSet.singleton c
      | none => cols
    evalManaSymbols st effCols views
  | .manaSpent objsExpr distinctColors fromArtifactOnly fromSubtype? fromCreatureOnly ofColor? =>
    evalManaSpentViews ops st st env views objsExpr distinctColors fromArtifactOnly fromSubtype? fromCreatureOnly ofColor?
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

/-! ### Cast-Context Predicate Evaluator & Core Unified Mutual Evaluators (Structural Fuel) -/

/-- Evaluate a `CastContextPred` against `boardState g env` under `ops` (CR 400.7d / 707.10). -/
def evalCastPredWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pred : CastContextPred) : Bool :=
  let st := boardState g env
  let evalObj (ref : ObjectRef) (f : ObjectId → Bool) : Bool :=
    (resolveRefIdsWith ops g env ref).any f
  match pred with
  | .wasKicked ref =>
    evalObj ref fun oid =>
      GameEvent.wasKicked st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.kicked
         | none => false)
  | .wasBargained ref =>
    evalObj ref fun oid =>
      GameEvent.wasBargained st.events oid ||
        (match st.proposedSpell with
         | some prop => (prop.spellId == oid || prop.original.id == oid) && prop.bargained
         | none => false)
  | .wasKickedWith cost ref =>
    evalObj ref fun oid =>
      GameEvent.wasKickedWith st.events oid cost ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.kickedCosts.contains cost
         | none => false)
  | .giftPromised ref =>
    evalObj ref fun oid =>
      GameEvent.giftPromised st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.giftTo.isSome
         | none => false)
  | .impendingPaid ref => evalObj ref (GameEvent.castForImpending st.events)
  | .teamworkPaid ref =>
    evalObj ref fun oid =>
      GameEvent.teamwork st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.teamworkPaid
         | none => false)
  | .sneakPaid ref thisTurn =>
    evalObj ref fun oid =>
      if thisTurn then GameEvent.sneakPaidOnTurn st.events oid st.turnNumber
      else (GameEvent.sneakAttackTarget? st.events oid).isSome
  | .beamMeUpPaid ref =>
    evalObj ref fun oid =>
      GameEvent.beamMeUpPaid st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.beamMeUpCreature.isSome
         | none => false)
  | .evokePaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForEvoke st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .evoke
         | none => false)
  | .warpPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForWarp st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .warp
         | none => false)
  | .blitzPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForBlitz st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .blitz
         | none => false)
  | .dashPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForDash st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .dash
         | none => false)
  | .escapePaid ref =>
    let objEscaped (o : GameObject) : Bool :=
      !o.isCopy &&
        (o.status.escaped ||
          GameEvent.castForEscape st.events o.id (isCopy := false) ||
          (match st.proposedSpell with
           | some prop =>
             prop.spellId == o.id && prop.chosenAltCast == some .escape &&
               prop.original.zone.kind == .graveyard
           | none => false))
    match ref, ops.sourceObj? with
    | .this, some src => objEscaped src
    | _, _ =>
      evalObj ref fun oid =>
        match st.findObject? oid with
        | some o => objEscaped o
        | none =>
          match env.sourceSnapshot with
          | some eo =>
            if eo.id == some oid then
              !eo.isCopy && (eo.escaped || GameEvent.castForEscape st.events oid (isCopy := false))
            else
              let lki? := GameEvent.lastKnownBefore? st.events oid
              !(lki?.any (·.isCopy)) &&
                (lki?.any (·.escaped) || GameEvent.castForEscape st.events oid (isCopy := false))
          | none =>
            let lki? := GameEvent.lastKnownBefore? st.events oid
            !(lki?.any (·.isCopy)) &&
              (lki?.any (·.escaped) || GameEvent.castForEscape st.events oid (isCopy := false))
  | .flashbackPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castWithFlashback st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.flashbackCostAnnounced
         | none => false)
  | .harmonizePaid ref =>
    evalObj ref fun oid =>
      GameEvent.castWithHarmonize st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.harmonizeCostSpec?.isSome
         | none => false)
  | .freerunningPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForFreerunning st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .freerunning
         | none => false)
  | .surgePaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForSurge st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .surge
         | none => false)
  | .controlledSubtypeWhenCast sub ref =>
    evalObj ref fun oid =>
      match st.findObject? oid with
      | some o => o.castTimeControlledSubtypes.contains sub
      | none =>
        match GameEvent.lastKnownBefore? st.events oid with
        | some eo => eo.castTimeControlledSubtypes.contains sub
        | none => false
  | .prowlPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForProwl st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .prowl
         | none => false)
  | .emergePaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForEmerge st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .emerge
         | none => false)
  | .jumpStartPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castWithJumpStart st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.needsJumpStartDiscard
         | none => false)
  | .mayhemPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForMayhem st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.chosenAltCast == some .mayhem
         | none => false)
  | .madnessPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForMadness st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.madnessCast
         | none => false)
  | .webSlingingPaid ref =>
    evalObj ref fun oid =>
      GameEvent.castForWebSlinging st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && (prop.chosenAltCast == some .webSlinging || prop.webSlingingAnnounced)
         | none => false)
  | .offspringPaid ref =>
    evalObj ref fun oid =>
      GameEvent.timesOffspring st.events oid > 0 ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.timesOffspring > 0
         | none => false)
  | .wasForetold ref =>
    (resolveRefViewsWith ops g env ref).any fun v =>
      match v.id? with
      | some oid => GameEvent.wasCastForetold st.events oid (viewIsCopy st v)
      | none => false
  | .castFrom zk ref yourZone =>
    let owner? := if yourZone then some env.controller else none
    (resolveRefViewsWith ops g env ref).any fun v =>
      match v.id? with
      | some oid => objectCastFrom st.events oid zk (viewIsCopy st v) owner?
      | none => false
  | .castDuringYourMainPhase ref =>
    (resolveRefViewsWith ops g env ref).any fun v =>
      match v.id? with
      | some oid =>
        if viewIsCopy st v then false
        else
          GameEvent.castDuringControllersMainPhase st.events oid false ||
            (match st.proposedSpell with
             | some prop =>
               prop.spellId == oid && (st.step == .precombatMain || st.step == .postcombatMain) &&
                 st.isOnActiveTeam prop.caster
             | none => false)
      | none => false
  | .selfAltCostPaid ref =>
    evalObj ref (GameEvent.wasSelfAltCostPaid st.events)
  | .manaSpentMatches mp ref =>
    evalObj ref fun oid =>
      let units := manaUnitsSpentOn st.events oid
      match mp with
      | .fromTreasure =>
        let sid := GameEvent.stackSpellIdOf st.events oid
        !GameEvent.isUncastStackCopy st.events sid && GameEvent.wasCast st.events oid &&
          GameEvent.treasureManaSpentOn st.events sid
      | .fromSnow =>
        let sid := GameEvent.stackSpellIdOf st.events oid
        !GameEvent.isUncastStackCopy st.events sid && GameEvent.wasCast st.events oid &&
          units.any (·.fromSnow)
      | .fromSource =>
        let sid? := (ops.sourceObj?.map (·.id)).orElse (fun _ => env.sourceId)
        match sid? with
        | some sid => units.any (·.source == some sid)
        | none => false
      | .ofColor c => units.any (·.mana == .colored c)
      | .amount op n => op.eval (Int.ofNat units.size) (Int.ofNat n)
      | .colorCount op n =>
        let cols := units.foldl (fun acc u =>
          match u.mana with
          | .colored c => pushUnique acc c
          | .colorless => acc) #[]
        op.eval (Int.ofNat cols.size) (Int.ofNat n)
      | .withRider r => units.any (·.hasRider r)
      | .byAnotherPlayer => (manaSpentByAnotherPlayer? st.events oid).isSome
      | .manaTypes reqs =>
        let sid := GameEvent.stackSpellIdOf st.events oid
        if GameEvent.isUncastStackCopy st.events sid || !GameEvent.wasCast st.events oid then false
        else
          let countIn (xs : Array ManaType) (mt : ManaType) : Nat :=
            xs.foldl (fun acc m => if m == mt then acc + 1 else acc) 0
          let avail := units.map (·.mana)
          #[ManaType.colored .white, .colored .blue, .colored .black,
            .colored .red, .colored .green, .colorless].all fun mt =>
            countIn avail mt ≥ countIn reqs mt
  | .hasXInManaCost ref =>
    (resolveRefViewsWith ops g env ref).any fun v => (viewManaCost st v).containsX
  | .additionalCostPaid ref =>
    evalObj ref fun oid =>
      GameEvent.additionalCostPaid st.events oid ||
        (match st.proposedSpell with
         | some prop =>
           (prop.spellId == oid || prop.original.id == oid) &&
             (prop.needsBehold.isSome || prop.needsBlight > 0 ||
              prop.needsCollectEvidence.isSome ||
              prop.needsChooseTypeBehold > 0 || prop.timesConspire > 0 ||
              prop.additionalGeneric > 0 ||
              prop.needsSacrificeOther || prop.needsDiscardCard ||
              prop.needsJumpStartDiscard ||
              !prop.additionalSacrificeIds.isEmpty || prop.kicked ||
              prop.giftTo.isSome || prop.teamworkPaid)
         | none => false)
  | .beheld sub ref =>
    evalObj ref fun oid =>
      GameEvent.beheldFor st.events oid sub ||
        (match st.proposedSpell with
         | some prop => (prop.spellId == oid || prop.original.id == oid) && prop.needsBehold == some sub
         | none => false)
  | .castByYouFromOtherThanHand ref =>
    (resolveRefViewsWith ops g env ref).any fun v =>
      match v.id? with
      | some oid => GameEvent.castByFromOtherThanHand st.events oid env.controller (viewIsCopy st v)
      | none => false
  | .cleaveBracketRemoved idx ref =>
    (resolveRefViewsWith ops g env ref).any fun
      | .live o =>
        o.status.removedCleaveBrackets.contains idx ||
          GameEvent.castWithCleave st.events o.id ||
          (match st.proposedSpell with
           | some prop => prop.spellId == o.id && prop.cleaved
           | none => false)
      | .lki eo => eo.id.any (GameEvent.castWithCleave st.events)

mutual

def evalPlayerPredFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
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
      | .controlsMost pred =>
        let countFor (q : PlayerId) : Nat :=
          let subEnv := { env with controller := q }
          let objs := evalInZonesFuel ops g subEnv #[.battlefield] false (st.players.map (·.id)) pred
            (fun v =>
              match viewController? st v with
              | some ctrl => (!v.isLive || st.stillInGame ctrl) && ctrl == q
              | none => false) fuel
          objs.size
        let myCnt := countFor p
        let living := st.livingPlayers
        living.any (·.id == p) && living.all fun q => myCnt ≥ countFor q.id
      | .wasDealtDamageThisTurn combatOnly sourcePred? minDistinct =>
        let (lo, hi) := st.turnEventRange st.turnNumber
        if minDistinct ≤ 1 then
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
        else
          let hiBound := min hi st.events.size
          let distinctSrcs : Array ObjectId := Id.run do
            let mut seen : Array ObjectId := #[]
            for h : i in [lo:hiBound] do
              let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))
              if e.turn == st.turnNumber then
                match e.change with
                | .rules (.damage (.dealt pkts)) =>
                  for pkt in pkts do
                    if pkt.amount > 0 &&
                        (!combatOnly || pkt.combat) &&
                        (match pkt.recipient with | .player q => q == p | _ => false) &&
                        (match sourcePred? with
                         | none => true
                         | some sp => evalObjectPredFuel ops g env (.lki pkt.source) sp {} fuel) then
                      if let some sid := pkt.source.id then
                        if !seen.contains sid then seen := seen.push sid
                | _ => pure ()
            return seen
          distinctSrcs.size ≥ minDistinct
      | .wasDealtCombatDamageThisGameBy sourcePred =>
        st.currentGameEvents.any fun e =>
          match e.change with
          | .rules (.damage (.dealt pkts)) =>
            pkts.any fun pkt =>
              pkt.amount > 0 && pkt.combat &&
                (match pkt.recipient with | .player q => q == p | _ => false) &&
                evalObjectPredFuel ops g env (.lki pkt.source) sourcePred {} fuel
          | _ => false
      | other => evalPlayerPredLeaf ops g env st p other

def matchesPlayerFilterFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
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

def evalPlayerFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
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
    | .playerToRight who =>
      (evalPlayerFuel ops g env who fuel).foldl (fun acc (p : PlayerId) =>
        let n := st.players.size
        let ordered : Array PlayerId := Id.run do
          let mut res : Array PlayerId := #[]
          for h : k in [0:n] do
            have hk : k < n := h.upper
            have hq : (p.idx + k) % n < st.players.size := Nat.mod_lt _ (by omega)
            let q : PlayerId := ⟨(p.idx + k) % n⟩
            if st.stillInGame q then res := res.push q
          return res
        match ordered.back? with
        | some r => pushUnique acc r
        | none => acc) #[]
    | .playerToLeft who =>
      (evalPlayerFuel ops g env who fuel).foldl (fun acc (p : PlayerId) =>
        let n := st.players.size
        let ordered : Array PlayerId := Id.run do
          let mut res : Array PlayerId := #[]
          for h : k in [0:n] do
            have hk : k < n := h.upper
            have hq : (p.idx + k) % n < st.players.size := Nat.mod_lt _ (by omega)
            let q : PlayerId := ⟨(p.idx + k) % n⟩
            if st.stillInGame q then res := res.push q
          return res
        match ordered[1]?.orElse (fun _ => ordered[0]?) with
        | some l => pushUnique acc l
        | none => acc) #[]
    | other => evalPlayerLeaf ops g env st other

def evalCombatRoleFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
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

def buildHoistedPredCtxFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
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
        | some .ownerOfSource =>
          match r with
          | .player p =>
            match v with
            | .live o => o.owner == p
            | .lki eo => eo.owner == p
          | _ => false
      evalDealtDamageThisTurnCore st v combatOnly thisTurnOnly recMatches
    | .receivedCounterThisTurn kind? byPlayer? =>
      let playerMatches? : Option (PlayerId → Bool) :=
        match byPlayer? with
        | none => none
        | some pf => some (fun p => matchesPlayerFilterFuel ops g env pf p false fuel)
      evalReceivedCounterThisTurnCore st v kind? playerMatches?
    | .firstCounterPutThisTurn kind? =>
      evalFirstCounterPutThisTurnCore st v kind?
    | .attackedBattleThisTurn =>
      match v.id? with
      | none => false
      | some oid =>
        let (lo, hi) := st.turnEventRange st.turnNumber
        let hi' := min hi st.events.size
        Id.run do
          for h : i in [lo:hi'] do
            let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
            if e.turn == st.turnNumber then
              match e.change with
              | .rules (.combat (.attackersDeclared _ decls)) =>
                if decls.any (fun (eo, tgt) => eo.id == some oid && match tgt with | .battle _ => true | _ => false) then
                  return true
              | _ => pure ()
          return false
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
            | .rules (.permanent (.tapped eo _ _)), some (.costPayment .crew _ (some forObj)) =>
              eo.id == some oid && (vehicleIds.contains forObj || crewAbilityIds.contains forObj)
            | _, _ => false) lo hi
    | .wasCrewedByMatchingThisTurn crewerPred =>
      match v.id? with
      | none => false
      | some oid =>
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
          | .rules (.permanent (.tapped eo _ _)), some (.costPayment .crew _ (some forObj)) =>
            (forObj == oid || crewAbilityIds.contains forObj) &&
              evalObjectPredFuel ops g env (.lki eo) crewerPred {} fuel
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
            | .rules (.permanent (.tapped eo _ _)), some (.costPayment .crew _ (some forObj)) =>
              eo.id.any crewerIds.contains && (forObj == oid || crewAbilityIds.contains forObj)
            | _, _ => false) lo hi
    | .saddledThisTurn mountExpr =>
      match v.id? with
      | none => false
      | some oid =>
        let mountIds := (evalObjectsFuel ops g env mountExpr fuel).filterMap ObjectView.id?
        if mountIds.isEmpty then false
        else
          let (lo, hi) := st.turnEventRange st.turnNumber
          let hi' := min hi st.events.size
          let saddleAbilityIds : Array ObjectId := Id.run do
            let mut acc : Array ObjectId := #[]
            for h : i in [lo:hi'] do
              let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
              if e.turn == st.turnNumber then
                match e.change with
                | .rules (.cast (.abilityActivated aid srcSnap _ _)) =>
                  if srcSnap.id.any mountIds.contains then
                    acc := pushUnique acc aid
                | _ => pure ()
            return acc
          GameEvent.anyTurnRange st.events st.turnNumber (fun e =>
            match e.change, e.cause? with
            | .rules (.permanent (.tapped eo _ _)), some (.costPayment .saddle _ (some forObj)) =>
              eo.id == some oid && (mountIds.contains forObj || saddleAbilityIds.contains forObj)
            | _, _ => false) lo hi
    | .wasDealtDamageByMatchingThisTurn srcPred =>
      match v.id? with
      | none => false
      | some oid =>
        let (lo, hi) := st.turnEventRange st.turnNumber
        let hi' := min hi st.events.size
        Id.run do
          for h : i in [lo:hi'] do
            let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
            if e.turn == st.turnNumber then
              match e.change with
              | .rules (.damage (.dealt pkts)) =>
                if pkts.any (fun pkt =>
                    pkt.amount > 0 &&
                      (match pkt.recipient with
                       | .permanent eo | .battle eo => eo.id == some oid
                       | _ => false) &&
                      evalObjectPredFuel ops g { env with eventIdx? := some i } (.lki pkt.source) srcPred {} fuel) then
                  return true
              | _ => pure ()
          return false
    | .blockedOrBlockedByMatchingThisTurn otherPred =>
      match v.id? with
      | none => false
      | some oid =>
        let (lo, hi) := st.turnEventRange st.turnNumber
        let hi' := min hi st.events.size
        Id.run do
          for h : i in [lo:hi'] do
            let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
            if e.turn == st.turnNumber then
              match e.change with
              | .rules (.combat (.blockersDeclared _ decls)) =>
                -- Check blocker's block-time LKI snapshot (`blkEo`) when `oid` was the blocked attacker
                -- (LTR rulings 12994–12995: only cares about characteristics at the moment of blocking).
                if decls.any (fun (blkEo, atkId) =>
                    atkId == oid && evalObjectPredFuel ops g { env with eventIdx? := some i } (.lki blkEo) otherPred {} fuel) then
                  return true
              | .rules (.combat (.becameBlocked atkEo blkIds blkSnaps))
              | .rules (.combat (.addedBlockers atkEo blkIds _ _ blkSnaps)) =>
                -- Check BOTH directions against block-time LKI snapshots (`atkEo` and `blkSnaps`),
                -- covering both declared blockers and effects that put blockers onto the battlefield
                -- blocking an unblocked (`becameBlocked`) or already-blocked (`addedBlockers`) attacker
                -- (LTR rulings 12994–12995).
                if (atkEo.id == some oid &&
                    blkSnaps.any (fun blkEo => evalObjectPredFuel ops g { env with eventIdx? := some i } (.lki blkEo) otherPred {} fuel)) ||
                   (blkIds.contains oid &&
                    evalObjectPredFuel ops g { env with eventIdx? := some i } (.lki atkEo) otherPred {} fuel) then
                  return true
              | _ => pure ()
          return false
    | other => evalObjectHistoryPredLeaf ops env st v other

def evalObjectPredFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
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
      let useDepartedLki := wasAttachedToLki ||
        (hostExpr == .triggerSubject && !hostIds.isEmpty &&
          hostIds.all fun hid => !(st.findObject? hid).any (·.isOnBattlefield))
      evalAttachedToHostIds st v hostIds ||
        (useDepartedLki &&
          match v.id? with
          | some vid =>
            let priorBfId? : Option ObjectId :=
              if v.zone == .battlefield then none
              else st.events.findSomeRev? fun ev =>
                match ev.change with
                | .rules (.zone (.moved before after .battlefield toZ ..)) =>
                  if toZ != .battlefield && after.id == some vid then before.id else none
                | _ => none
            hostIds.any fun hid =>
              (st.departedOrPhasedOutAttachments? hid).any fun atts =>
                atts.any fun att =>
                  att.id == some vid || (priorBfId?.isSome && att.id == priorBfId?)
          | none => false)
    | .attachedToPlayer pf =>
      match viewAttachedToPlayer? v with
      | some p => matchesPlayerFilterFuel ops g env pf p false fuel
      | none => false
    | .protectedBy pf =>
      let prot? : Option PlayerId :=
        match v with
        | .live o => o.status.protector
        | .lki eo => eo.protector
      match prot? with
      | some p => matchesPlayerFilterFuel ops g env pf p false fuel
      | none => false
    | .hasAttachment f => evalHasAttachmentPredFuel ops g env st v f fuel
    | .targets tgtExpr => evalTargetsPredFuel ops g env st v tgtExpr fuel
    | .shares ch withExpr withAll =>
      let ops' := if ops.candidateView?.isNone then { ops with candidateView? := some v } else ops
      let rawOthers := evalObjectsFuel ops' g env withExpr fuel
      let others :=
        if objectExprUsesMovedLki withExpr then rawOthers.map (lkiBeforeLeavingBattlefield st)
        else rawOthers
      evalSharesWith ops' st v ch others withAll
    | .history hp => evalObjectHistoryPredFuel ops g env st v hp fuel
    | .unlessBracketRemoved idx inner =>
      let removed : Bool :=
        match sourceViewWith? ops g env with
        | some (.live so) =>
          so.status.removedCleaveBrackets.contains idx ||
            GameEvent.castWithCleave st.events so.id ||
            (match st.proposedSpell with
             | some prop => prop.spellId == so.id && prop.cleaved
             | none => false)
        | some (.lki eo) =>
          eo.id.any (GameEvent.castWithCleave st.events)
        | none =>
          env.sourceId.any fun sid =>
            GameEvent.castWithCleave st.events sid ||
              (match st.proposedSpell with
               | some prop => prop.spellId == sid && prop.cleaved
               | none => false)
      if removed then true else evalObjectPredFuel ops g env v inner hoist fuel
    | .couldBeTargetedByTriggerSpell otherOpponentOnly =>
      match v with
      | .lki _ => false
      | .live cand =>
        if !cand.isOnBattlefield || cand.status.phasedOut then false
        else
          let spellView? : Option ObjectView :=
            match env.triggerSubjectId with
            | some sid =>
              match st.findObject? sid with
              | some so =>
                if so.zone == .stack then some (.live so)
                else (env.triggerSubjectSnapshot.map ObjectView.lki).orElse fun _ => some (.live so)
              | none => env.triggerSubjectSnapshot.map ObjectView.lki
            | none => (ops.triggerSubjectObj?.map ObjectView.live).orElse fun _ => env.triggerSubjectSnapshot.map ObjectView.lki
          match spellView?, ops.spellCouldTargetPerm? with
          | some spellV, some check => check st env spellV cand otherOpponentOnly
          | _, _ => false
    | other => evalObjectPredLeaf ops g env st v hoist other

def evalInZonesFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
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

def evalObjectsFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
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
      | .sourceOf subExpr =>
        -- CR 113.7a / Tishana's Tidebinder: resolve a stack ability object (even after it has
        -- just been countered and ceased to exist) to its source permanent currently on the battlefield.
        let stackIds : Array ObjectId :=
          let raw := (evalObjectsFuel ops g env subExpr fuel).filterMap ObjectView.id?
          if !raw.isEmpty then raw
          else
            match subExpr with
            | .target slot =>
              (env.targetSlots[slot]?.getD #[]).filterMap fun
                | .permanent oid | .card oid => some oid
                | .player _ => none
            | .triggerSubject => match env.triggerSubjectId with | some sid => #[sid] | none => #[]
            | _ => #[]
        let rec findAbilitySourceId : Nat → ObjectId → Option ObjectId
          | 0, _ => none
          | fuel' + 1, curId =>
            ((st.findObject? curId).bind (·.sourceId)).orElse fun _ =>
              let direct? := st.events.findSomeRev? fun e =>
                match e.change with
                | .rules (.cast (.abilityActivated aid srcSnap _ _)) =>
                  if aid == curId then srcSnap.id else none
                | .rules (.triggerQueue (.putOnStack aid srcSnap _ spec)) =>
                  if aid == curId then spec.sourceId.orElse (fun _ => srcSnap.id) else none
                | _ => none
              direct?.orElse fun _ =>
                match st.events.findSomeRev? (fun e =>
                  match e.change with
                  | .rules (.stackObject (.copied origId copySnap _)) =>
                    if copySnap.id == some curId then some origId else none
                  | _ => none) with
                | some origId =>
                  if origId == curId then none else findAbilitySourceId fuel' origId
                | none => none
        let srcIds : Array ObjectId := stackIds.foldl (fun acc abId =>
          match findAbilitySourceId (st.events.size + 1) abId with
          | some sid => pushUnique acc sid
          | none => acc) #[]
        srcIds.filterMap fun sid =>
          match st.findObject? sid with
          | some o => if ops.ok o && o.isOnBattlefield then some (.live o) else none
          | none => none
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
      | .sacrificedThisTurn pf =>
        let ps := evalPlayerFilterFuel ops g env pf fuel
        if ps.isEmpty then #[]
        else
          let (lo, hi) := st.turnEventRange st.turnNumber
          let hi' := min hi st.events.size
          let raw : Array ObjectView := Id.run do
            let mut acc : Array ObjectView := #[]
            for h : i in [lo:hi'] do
              let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
              if e.turn == st.turnNumber then
                match e.change with
                | .rules (.zone (.moved before _ .battlefield _ .sacrifice actor? _ _ false)) =>
                  let sacBy := actor?.orElse (fun _ => before.controller) |>.getD before.owner
                  if ps.contains sacBy then
                    acc := acc.push (.lki before)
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
          let useMovedLki := objectExprUsesMovedLki inner && predChecksMovedLki pred
          xs.filter fun v =>
            let v' := if useMovedLki then lkiBeforeLeavingBattlefield st v else v
            evalObjectPredFuel ops g env v' pred hoist fuel
      | other => evalObjectsLeaf ops g env st other

def evalValueFuel (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : ValueExpr) : Nat → Int
  | 0 => 0
  | fuel + 1 =>
    let st := boardState g env
    match valueExprSingleObj? expr with
    | some objExpr => evalValueFromObjViews ops st env expr (evalObjectsFuel ops g env objExpr fuel)
    | none =>
      match expr with
      | .playerMetric m whoExpr =>
        let pids : Array PlayerId :=
          match m, whoExpr with
          | .lifeLostThisTurn, .matching .opponent .any =>
            -- Neheb, the Eternal ruling 73: include opponents who lost life this turn even if they
            -- subsequently lost or left the game before postcombat main phase.
            st.players.filterMap fun (pl : Player) =>
              if pl.id != env.controller && !st.areTeammates env.controller pl.id then some pl.id else none
          | _, _ => evalPlayerFuel ops g env whoExpr fuel
        pids.foldl
          (fun acc p => acc + evalPlayerMetricSingleWith ops g env m p) 0
      | .maxPlayerMetric m pf =>
        let ps := evalPlayerFilterFuel ops g env pf fuel
        match ps[0]? with
        | none => 0
        | some p0 =>
          let v0 := evalPlayerMetricSingleWith ops g env m p0
          ps.foldl (fun acc p => max acc (evalPlayerMetricSingleWith ops g env m p)) v0
      | .ifCastPred pred thenVal elseVal =>
        if evalCastPredWith ops g env pred then evalValueFuel ops g env thenVal fuel
        else evalValueFuel ops g env elseVal fuel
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
          match who.pred with
          | .any =>
            st.players.filterMap fun pl =>
              let relOk :=
                match who.relation with
                | .you => pl.id == env.controller
                | .opponent => pl.id != env.controller && !st.areTeammates env.controller pl.id
                | .teammate => st.areTeammates env.controller pl.id
                | .yourTeam => pl.id == env.controller || st.areTeammates env.controller pl.id
                | .anyPlayer => true
              if relOk then some pl.id else none
          | _ => evalPlayerFilterFuel ops g env who fuel
        if pids.isEmpty then 0
        else
          let anyPlayer : Bool :=
            match who with
            | ⟨.anyPlayer, .any⟩ => true
            | _ => false
          countTurnEventsWith st kind pids anyPlayer (fun i snap =>
            evalObjectPredFuel ops g { env with eventIdx? := some i } (.lki snap) pred {} fuel)
      | .unlockedDoorCount who =>
        let ps := evalPlayerFilterFuel ops g env who fuel
        if ps.isEmpty then 0
        else
          let cnt : Nat := st.battlefield.foldl (fun acc o =>
            if ops.ok o && !o.status.faceDown && (st.controllerOf o).any ps.contains &&
                (st.copiableValues o).isRoomCard then
              acc + (if o.status.leftDoorUnlocked then 1 else 0) +
                    (if o.status.rightDoorUnlocked then 1 else 0)
            else acc) 0
          Int.ofNat cnt
      | .distinctUnlockedDoorNames who =>
        let ps := evalPlayerFilterFuel ops g env who fuel
        if ps.isEmpty then 0
        else
          let seen : Array String := st.battlefield.foldl (fun acc o =>
            if ops.ok o && !o.status.faceDown && (st.controllerOf o).any ps.contains &&
                (st.copiableValues o).isRoomCard then
              let nms := (st.copiableValues o).roomUnlockedNames o.status.leftDoorUnlocked o.status.rightDoorUnlocked
              nms.foldl (fun a nm => if nm.isEmpty || a.contains nm then a else a.push nm) acc
            else acc) #[]
          Int.ofNat seen.size
      | .damageDealtToThisTurn recExpr =>
        let rawViews := evalObjectsFuel ops g env recExpr fuel
        let rawRecIds := rawViews.foldl (fun acc v =>
          let acc := match v.id? with | some oid => pushUnique acc oid | none => acc
          match (lkiBeforeLeavingBattlefield st v).id? with
          | some bid => pushUnique acc bid
          | none => acc) #[]
        let recIds : Array ObjectId :=
          if !rawRecIds.isEmpty then rawRecIds
          else if recExpr == .triggerSubject then
            let ids0 := match env.triggerSubjectId with | some sid => #[sid] | none => #[]
            match env.triggerSubjectSnapshot.bind (·.id) with
            | some sid => pushUnique ids0 sid
            | none => ids0
          else if recExpr == .this then
            let ids0 := match env.sourceId with | some sid => #[sid] | none => #[]
            match env.sourceSnapshot.bind (·.id) with
            | some sid => pushUnique ids0 sid
            | none => ids0
          else #[]
        if recIds.isEmpty then 0
        else
          let (lo, hi) := st.turnEventRange st.turnNumber
          let total : Nat := GameEvent.foldTurnRange st.events st.turnNumber 0 (fun acc e =>
            match e.change with
            | .rules (.damage (.dealt pkts)) =>
              pkts.foldl (fun a pkt =>
                let recOk :=
                  match pkt.recipient with
                  | .permanent eo | .battle eo => eo.id.any recIds.contains
                  | .player _ => false
                if pkt.amount > 0 && recOk then a + pkt.amount else a) acc
            | _ => acc) lo hi
          Int.ofNat total
      | .damageDealtToByPlayerThisTurn recExpr byCtrlExpr =>
        let rawRecIds := (evalObjectsFuel ops g env recExpr fuel).filterMap ObjectView.id?
        let recIds : Array ObjectId :=
          if !rawRecIds.isEmpty then rawRecIds
          else if recExpr == .this then
            match env.sourceId with | some sid => #[sid] | none => #[]
          else #[]
        let pids := evalPlayerFuel ops g env byCtrlExpr fuel
        if recIds.isEmpty || pids.isEmpty then 0
        else
          let (lo, hi) := st.turnEventRange st.turnNumber
          let total : Nat := GameEvent.foldTurnRange st.events st.turnNumber 0 (fun acc e =>
            match e.change with
            | .rules (.damage (.dealt pkts)) =>
              pkts.foldl (fun a pkt =>
                let recOk :=
                  match pkt.recipient with
                  | .permanent eo | .battle eo => eo.id.any recIds.contains
                  | .player _ => false
                let srcCtrlOk :=
                  match pkt.source.controller with
                  | some c => pids.contains c
                  | none => pids.contains pkt.source.owner
                if pkt.amount > 0 && recOk && srcCtrlOk then a + pkt.amount else a) acc
            | _ => acc) lo hi
          Int.ofNat total
      | .excessDamageDealtThisTurn recExpr =>
        let rawRecIds := (evalObjectsFuel ops g env recExpr fuel).filterMap ObjectView.id?
        let recIds : Array ObjectId :=
          if !rawRecIds.isEmpty then rawRecIds
          else if recExpr == .triggerSubject then
            match env.triggerSubjectId with | some sid => #[sid] | none => #[]
          else if recExpr == .this then
            match env.sourceId with | some sid => #[sid] | none => #[]
          else #[]
        if recIds.isEmpty then 0
        else
          let (lo, hi) := st.turnEventRange st.turnNumber
          let total : Nat := GameEvent.foldTurnRange st.events st.turnNumber 0 (fun acc e =>
            match e.change with
            | .rules (.damage (.dealt pkts)) =>
              pkts.foldl (fun a pkt =>
                let recOk :=
                  match pkt.recipient with
                  | .permanent eo | .battle eo => eo.id.any recIds.contains
                  | .player _ => false
                if pkt.excess > 0 && recOk then a + pkt.excess else a) acc
            | _ => acc) lo hi
          Int.ofNat total
      | .damageDealtBySourcesThisTurn who sourcePred combatOnly noncombatOnly =>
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
          let (lo, hi) := st.turnEventRange st.turnNumber
          let hi' := min hi st.events.size
          let total : Nat := Id.run do
            let mut sum : Nat := 0
            for h : i in [lo:hi'] do
              let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
              if e.turn == st.turnNumber then
                match e.change with
                | .rules (.damage (.dealt pkts)) =>
                  for pkt in pkts do
                    let modeOk := (!combatOnly || pkt.combat) && (!noncombatOnly || !pkt.combat)
                    let srcCtrl := pkt.source.controller.getD pkt.source.owner
                    if pkt.amount > 0 && modeOk && pids.contains srcCtrl &&
                        evalObjectPredFuel ops g { env with eventIdx? := some i } (.lki pkt.source) sourcePred {} fuel then
                      sum := sum + pkt.amount
                | _ => pure ()
            return sum
          Int.ofNat total
      | .sumPowerDiedThisTurn pred =>
        let (lo, hi) := st.turnEventRange st.turnNumber
        let hi' := min hi st.events.size
        Id.run do
          let mut total : Int := 0
          for h : i in [lo:hi'] do
            let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
            if e.turn == st.turnNumber then
              match e.change with
              | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _ false)) =>
                if !before.phasedOut &&
                    evalObjectPredFuel ops g { env with eventIdx? := some i } (.lki before) pred {} fuel then
                  total := total + before.power.getD 0
              | _ => pure ()
          return total
      | .countersPutThisTurn who kind? pred =>
        let pids := evalPlayerFilterFuel ops g env who fuel
        if pids.isEmpty then 0
        else
          let (lo, hi) := st.turnEventRange st.turnNumber
          let hi' := min hi st.events.size
          let total : Nat := Id.run do
            let mut sum : Nat := 0
            for h : i in [lo:hi'] do
              let e := st.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi st.events.size))
              if e.turn == st.turnNumber then
                for (eo, k, n, actor?) in e.countersPutInEvent do
                  if n > 0 && kind?.all (· == k) then
                    let effActor? :=
                      actor?.orElse (fun _ => e.cause?.bind EventCause.actor?)
                        |>.orElse (fun _ => eo.controller)
                    if effActor?.any pids.contains &&
                        evalObjectPredFuel ops g { env with eventIdx? := some i } (.lki eo) pred {} fuel then
                      sum := sum + n
            return sum
          Int.ofNat total
      | .cycledNamedCountThisGame who nameRef =>
        let pids := evalPlayerFuel ops g env who fuel
        let targetNames : Array String :=
          match nameRef with
          | .literal nm => if nm.isEmpty then #[] else #[nm]
          | .chosenOnSource =>
            match (resolveRefViewsWith ops g env .this)[0]?.bind viewChosenName? with
            | some nm => if nm.isEmpty then #[] else #[nm]
            | none => #[]
          | .anyChosenOnSource =>
            match ((resolveRefViewsWith ops g env .this)[0]? : Option ObjectView) with
            | some (.live o) => o.status.chosenNames.filter (!·.isEmpty)
            | some (.lki eo) =>
              match eo.chosenName with
              | some nm => if nm.isEmpty then #[] else #[nm]
              | none => #[]
            | none => #[]
        if pids.isEmpty || targetNames.isEmpty then 0
        else
          Int.ofNat (targetNames.foldl (fun acc nm =>
            acc + GameEvent.cycledNamedCountThisGame st.currentGameEvents pids nm) 0)
      | .binary op a b => op.eval (evalValueFuel ops g env a fuel) (evalValueFuel ops g env b fuel)
      | other => evalValueLeaf ops g env st other

end

/-! ### Public Entry Points (Structural AST-Depth Fuel) -/

/-- Structural recursion depth bound for pure expression evaluation.
Fuel decreases strictly with AST nesting depth (never with battlefield size,
player count, or event count), so any realistic or deeply nested card AST
terminates long before reaching zero while eliminating well-founded `PSum`
packing and `.attach` overhead. -/
def defaultEvalFuel : Nat := 4096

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

/-- CR 700.10: Evaluating `ObjectPred.history .activatedThisTurn` with fuel ≥ 2
reduces directly to checking that `v` is on the battlefield with an `ObjectId`
satisfying `(boardState g env).wasActivatedThisTurn`. -/
theorem evalObjectPredFuel_activatedThisTurn (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (hoist : HoistedPredCtx) (fuel : Nat) :
    evalObjectPredFuel ops g env v (.history .activatedThisTurn) hoist (fuel + 2) =
      match v.id? with
      | some oid => v.zone == .battlefield && (boardState g env).wasActivatedThisTurn oid
      | none => false := by
  simp only [evalObjectPredFuel, evalObjectHistoryPredFuel, evalObjectHistoryPredLeaf]
  cases v.id? <;> rfl

/-- Evaluate an `ObjectExpr` to an ordered array of `ObjectView`s (live or LKI) under `ops`. -/
def evalObjectsWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : ObjectExpr) : Array ObjectView :=
  evalObjectsFuel ops g env expr defaultEvalFuel

/-- Evaluate a `ValueExpr` to an `Int` under `ops` (CR 107.1–2 / 608.2h). -/
def evalValueWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : ValueExpr) : Int :=
  evalValueFuel ops g env expr defaultEvalFuel

end EvalExpr
end Mtg.Engine
