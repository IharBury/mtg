import Mtg.Engine.Game.State

/-!
# CR 613 Layers 1–4, Play Permissions, and Event-Log Queries

Copy effects and face-down status (Layer 1, CR 613.1a / 707–708), control
effects (Layer 2, CR 613.1b), text-changing effects (Layer 3, CR 612 / 613.1c),
type-changing effects and CR 305.7 basic-land stripping (Layer 4, CR 613.1d),
base Layer-5 color computation, play permissions, LKI/attachment look-back
helpers, and shared face CDA evaluation.
-/

namespace Mtg.Engine
namespace Game

-- Layer 1: Copy effects and face-down status (CR 613.1a / 613.2 / 613.7 / 613.8)

private structure Layer1Entry where
  idx : Nat
  eid : EffectId
  ts : Nat × Nat
  scope : ObjectScope
  card : CardDef
deriving Inhabited

private def isOneShotEffectCause : EventCause → Bool
  | .oneShotEffect .. => true
  | .replaced _ orig => isOneShotEffectCause orig
  | _ => false

/-- `(createdIdx, cause)` recorded on `ContinuousEffectEvent.created` for `eid` (CR 611.2b–c). -/
def effectCreatedInfo? (g : Game) (eid : EffectId) : Option (Nat × EventCause) :=
  let ix := g.stateIndex
  match ix.effectCreatedIdx? eid with
  | some i =>
    if h : i < g.events.size then
      match g.events[i] with
      | .rules _ (.continuousEffect (.created id _)) cause _ =>
        if id == eid then some (i, cause) else none
      | _ => none
    else none
  | none =>
    if ix.indexedEventsSize == g.events.size then none
    else Id.run do
      for rev in [0:g.events.size] do
        let i := g.events.size - 1 - rev
        match g.events[i]! with
        | .rules _ (.continuousEffect (.created id _)) cause _ =>
          if id == eid then return some (i, cause)
        | _ => pure ()
      return none

/-- Pre-event `EventObject` snapshot recorded for `oid` on `ch`, if any (CR 113.7a). -/
private def eventObjectPreSnapshotOf? (ch : GameChange) (oid : ObjectId) : Option EventObject :=
  match ch with
  | .rules (.permanent (.counters (.object eo) ..))
  | .rules (.permanent (.tapped eo _))
  | .rules (.permanent (.untapped eo))
  | .rules (.permanent (.phasedOut eo _))
  | .rules (.permanent (.phasedIn eo _))
  | .rules (.permanent (.transformed eo _))
  | .rules (.permanent (.turnedFaceUp eo))
  | .rules (.permanent (.turnedFaceDown eo))
  | .rules (.permanent (.attached eo _ _))
  | .rules (.permanent (.unattached eo _))
  | .rules (.permanent (.designation eo _ _))
  | .rules (.combat (.becameAttacking eo _))
  | .rules (.combat (.becameBlocked eo _))
  | .rules (.combat (.remainedUnblocked eo))
  | .rules (.combat (.removedFromCombat eo))
  | .rules (.cast (.spellCast eo ..))
  | .rules (.cast (.abilityActivated _ eo ..))
  | .rules (.triggerQueue (.triggered eo ..))
  | .rules (.triggerQueue (.putOnStack _ eo ..))
  | .rules (.stackObject (.resolved eo ..))
  | .rules (.stackObject (.removedOnResolution eo))
  | .rules (.zone (.ceasedToExist eo)) =>
    if eo.id == some oid then some eo else none
  | .rules (.zone (.moved before _ ..)) =>
    if before.id == some oid then some before else none
  | .rules (.combat (.attackersDeclared _ decls)) =>
    decls.findSome? (fun (eo, _) => if eo.id == some oid then some eo else none)
  | .rules (.combat (.blockersDeclared _ decls)) =>
    decls.findSome? (fun (eo, _) => if eo.id == some oid then some eo else none)
  | .rules (.damage (.dealt pkts)) =>
    (pkts.findSome? fun pkt =>
      match pkt.recipient with
      | .permanent eo | .battle eo => if eo.id == some oid then some eo else none
      | .player _ => none).orElse fun _ =>
      pkts.findSome? (fun pkt => if pkt.source.id == some oid then some pkt.source else none)
  | .rules (.damage (.prevented src rec _)) =>
    match rec with
    | .permanent eo | .battle eo =>
      if eo.id == some oid then some eo
      else if src.id == some oid then some src
      else none
    | .player _ =>
      if src.id == some oid then some src else none
  | _ => none

private def abilitySourceLiveAt (g : Game) (evIdx : Nat) (eo : EventObject)
    (oid : ObjectId) : Bool := Id.run do
  if eo.id != some oid then return false
  match eo.zone with
  | .outside _ => return false
  | _ => pure ()
  if eo.zone == .battlefield && eo.name.isEmpty && eo.types.isEmpty &&
      eo.printed.isNone && !eo.faceDown then
    return false
  let mut b := min evIdx g.events.size
  while b > 0 do
    b := b - 1
    match g.events[b]!.change with
    | .rules (.zone (.ceasedToExist x)) =>
      if x.id == some oid then return false
    | .rules (.zone (.moved before after _ toZ ..)) =>
      if after.id == some oid then return toZ == eo.zone
      if before.id == some oid then return false
    | .rules (.zone (.created x _)) =>
      if x.id == some oid then return x.zone == eo.zone
    | .engine (.materializeObject obj _ _) =>
      if obj.id == oid then return obj.zone == eo.zone
    | .rules (.cast (.proposed obj ..)) =>
      if obj == oid then return eo.zone == .stack
    | .rules (.triggerQueue (.putOnStack stObj src ..)) =>
      if stObj == oid && src.id != some oid then return eo.zone == .stack
    | .rules (.cast (.abilityActivated ab src _ (.nonMana ..))) =>
      if ab == oid && src.id != some oid then return eo.zone == .stack
    | .rules (.stackObject (.copied orig copy _)) =>
      if copy.id == some oid && copy.id != some orig then return eo.zone == .stack
    | _ => pure ()
  for k in [evIdx + 1 : g.events.size] do
    match g.events[k]!.change with
    | .rules (.zone (.ceasedToExist x)) =>
      if x.id == some oid then return x.zone == eo.zone
    | .rules (.zone (.moved before after fromZ ..)) =>
      if before.id == some oid then return fromZ == eo.zone
      if after.id == some oid then return false
    | .rules (.zone (.created x _)) =>
      if x.id == some oid then return false
    | .engine (.materializeObject obj _ isInitial) =>
      if obj.id == oid then
        return !isInitial
    | _ => pure ()
  return (g.findObject? oid).any (fun cur => cur.zone == eo.zone)

private def eventObjectIsLiveSubject (g : Game) (evIdx : Nat) (ch : GameChange)
    (oid : ObjectId) : Bool :=
  match ch with
  | .rules (.permanent (.designation eo .ringBearer false)) =>
    abilitySourceLiveAt g evIdx eo oid
  | .rules (.permanent _)
  | .rules (.combat _)
  | .rules (.cast (.spellCast ..)) => true
  | .rules (.stackObject (.resolved eo ..))
  | .rules (.stackObject (.removedOnResolution eo)) =>
    abilitySourceLiveAt g evIdx eo oid
  | .rules (.stackObject _) => true
  | .rules (.cast (.abilityActivated _ eo ..)) => abilitySourceLiveAt g evIdx eo oid
  | .rules (.damage (.dealt pkts)) =>
    pkts.any fun pkt =>
      match pkt.recipient with
      | .permanent eo | .battle eo => eo.id == some oid
      | .player _ => false
  | .rules (.damage (.prevented _ rec _)) =>
    match rec with
    | .permanent eo | .battle eo => eo.id == some oid
    | .player _ => false
  | _ => false

def objectZoneAndPhasedOutAt? (g : Game) (oid : ObjectId) (evIdx : Nat) :
    Option (Zone × Bool) :=
  let bound := min evIdx g.events.size
  Id.run do
    let mut seenPhased? : Option Bool := none
    for rev in [0:bound] do
      let i := bound - 1 - rev
      match g.events[i]!.change with
      | .rules (.permanent (.phasedOut eo _)) =>
        if eo.id == some oid && seenPhased?.isNone then seenPhased? := some true
      | .rules (.permanent (.phasedIn eo _)) =>
        if eo.id == some oid && seenPhased?.isNone then seenPhased? := some false
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some oid then return none
      | .rules (.zone (.moved before after _ toZone ..)) =>
        if after.id == some oid then
          return some (toZone, toZone == .battlefield && seenPhased?.getD after.phasedOut)
        if before.id == some oid then return none
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then
          return some (eo.zone, eo.zone == .battlefield && seenPhased?.getD eo.phasedOut)
      | .engine (.materializeObject obj _ _) =>
        if obj.id == oid then
          return some (obj.zone, obj.zone == .battlefield && seenPhased?.getD obj.status.phasedOut)
      | _ => pure ()
    if let some ph := seenPhased? then
      return some (.battlefield, ph)
    let mut cur? : Option (Zone × Bool) :=
      (g.findObject? oid).map fun obj => (obj.zone, obj.zone == .battlefield && obj.status.phasedOut)
    for rev in [0 : g.events.size - bound] do
      let i := g.events.size - 1 - rev
      let ch := g.events[i]!.change
      match ch with
      | .rules (.permanent (.phasedOut eo _)) =>
        if eo.id == some oid then cur? := some (.battlefield, false)
      | .rules (.permanent (.phasedIn eo _)) =>
        if eo.id == some oid then cur? := some (.battlefield, true)
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some oid then
          cur? := some (eo.zone, eo.zone == .battlefield && eo.phasedOut)
      | .rules (.zone (.moved before after fromZone _ ..)) =>
        if before.id == some oid then
          cur? := some (fromZone, fromZone == .battlefield && before.phasedOut)
        else if after.id == some oid then
          cur? := none
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then
          cur? := none
      | .engine (.materializeObject obj _ isInitial) =>
        if obj.id == oid && isInitial then
          cur? := none
      | _ =>
        if eventObjectIsLiveSubject g i ch oid then
          if let some eo := eventObjectPreSnapshotOf? ch oid then
            cur? := some (eo.zone, eo.zone == .battlefield && eo.phasedOut)
    return cur?

/-- Whether `o` was phased out on the battlefield immediately before event
`evIdx` in `g.events` (CR 611.2b–c / 702.26b,e). -/
def objectWasPhasedOutAt (g : Game) (o : GameObject) (evIdx : Nat) : Bool :=
  (g.objectZoneAndPhasedOutAt? o.id evIdx).any (fun (z, ph) => z == .battlefield && ph)

/-- Latest `PermanentEvent.phasedOut` (or phased-out `.materializeObject` /
arrival) index for `o` in `g.events` when currently phased out (CR 702.26b,e). -/
def latestPhaseOutIdxOf? (g : Game) (o : GameObject) : Option Nat :=
  if o.status.phasedOut then o.status.phasedOutEventIdx.filter (· < g.events.size) else none

def objectCounterCountAt (g : Game) (oid : ObjectId) (k : CounterKind)
    (evIdx : Nat) : Nat :=
  let bound := min evIdx g.events.size
  Id.run do
    let mut count? : Option Nat := none
    let mut departed : Bool := false
    for i in [0:bound] do
      let ch := g.events[i]!.change
      match ch with
      | .rules (.permanent (.counters (.object eo) k' (.put n) _)) =>
        if eo.id == some oid then
          let base := count?.getD (eo.counters.count k)
          count? := some (if k' == k then base + n else base)
          departed := false
      | .rules (.permanent (.counters (.object eo) k' (.removed n) _)) =>
        if eo.id == some oid then
          let base := count?.getD (eo.counters.count k)
          count? := some (if k' == k then base - n else base)
          departed := false
      | .rules (.zone (.moved before after _ _ _ _ entersWith _)) =>
        if before.id == some oid && after.id != some oid then
          count? := some 0
          departed := true
        if after.id == some oid then
          count? := some (max (after.counters.count k) (entersWith.count k))
          departed := false
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then
          count? := some (eo.counters.count k)
          departed := false
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some oid then
          count? := some 0
          departed := true
      | .rules (.cast (.announced obj _ _ costs)) =>
        if obj == oid && k == .time then
          if let some n := costs.findSome? (fun | .impending n => some n | _ => none) then
            count? := some n
            departed := false
      | .engine (.materializeObject obj _ _) =>
        if obj.id == oid then
          count? := some (obj.status.counters.count k)
          departed := false
      | _ =>
        if count?.isNone then
          if let some eo := eventObjectPreSnapshotOf? ch oid then
            if !departed && eventObjectIsLiveSubject g i ch oid then
              count? := some (eo.counters.count k)
    if let some c := count? then
      return c
    for i in [bound : g.events.size] do
      let ch := g.events[i]!.change
      match ch with
      | .rules (.zone (.moved before after ..)) =>
        if before.id == some oid then return before.counters.count k
        else if after.id == some oid then return 0
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then return 0
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some oid then return eo.counters.count k
      | .rules (.cast (.announced obj _ _ costs)) =>
        if obj == oid && k == .time &&
            costs.any (fun | .impending _ => true | _ => false) then
          return 0
      | .engine (.materializeObject obj _ isInitial) =>
        if obj.id == oid && isInitial then
          return 0
      | _ =>
        if eventObjectIsLiveSubject g i ch oid then
          if let some eo := eventObjectPreSnapshotOf? ch oid then
            return eo.counters.count k
    return ((g.findObject? oid).map (·.status.counters.count k)).getD 0

private def durationActiveAt (g : Game) (d : EffectDuration) (evIdx : Nat) : Bool :=
  match d with
  | .whileSourceOnBattlefield src =>
    (g.objectZoneAndPhasedOutAt? src evIdx).any (fun (z, ph) => z == .battlefield && !ph)
  | .whileTapped src =>
    (g.objectZoneAndPhasedOutAt? src evIdx).any (fun (z, ph) => z == .battlefield && !ph) &&
      ((g.findObject? src).any (·.status.tapped))
  | .untilSourceLeaves src =>
    (g.objectZoneAndPhasedOutAt? src evIdx).any (fun (z, _) => z == .battlefield)
  | .whileSourceHasCounter src k =>
    (g.objectZoneAndPhasedOutAt? src evIdx).any (fun (z, ph) => z == .battlefield && !ph) &&
      g.objectCounterCountAt src k evIdx > 0
  | .whileControlledBy src ctrl =>
    (g.objectZoneAndPhasedOutAt? src evIdx).any (fun (z, ph) => (z == .battlefield && !ph) || z == .stack) &&
      g.durationActive (.whileControlledBy src ctrl)
  | .whileInZone oid z =>
    (g.objectZoneAndPhasedOutAt? oid evIdx).any (fun (z', _) => z' == z)
  | _ => true

def durationActiveContinuouslySince (g : Game) (d : EffectDuration) (pIdx : Nat) : Bool :=
  if !g.durationActiveAt d pIdx then false
  else
    let start := min pIdx g.events.size
    match d with
    | .whileSourceOnBattlefield src =>
      Id.run do
        for i in [start : g.events.size] do
          match g.events[i]!.change with
          | .rules (.permanent (.phasedOut eo _)) =>
            if eo.id == some src then return false
          | .rules (.zone (.ceasedToExist eo)) =>
            if eo.id == some src then return false
          | .rules (.zone (.moved before ..)) =>
            if before.id == some src then return false
          | .engine (.materializeObject obj _ _) =>
            if obj.id == src && (obj.zone != .battlefield || obj.status.phasedOut) then
              return false
          | _ => pure ()
        return g.durationActive d
    | .whileTapped src =>
      Id.run do
        for i in [start : g.events.size] do
          match g.events[i]!.change with
          | .rules (.permanent (.untapped eo)) =>
            if eo.id == some src then return false
          | .rules (.permanent (.phasedOut eo _)) =>
            if eo.id == some src then return false
          | .rules (.zone (.ceasedToExist eo)) =>
            if eo.id == some src then return false
          | .rules (.zone (.moved before ..)) =>
            if before.id == some src then return false
          | .engine (.materializeObject obj _ _) =>
            if obj.id == src && (obj.zone != .battlefield || obj.status.phasedOut || !obj.status.tapped) then
              return false
          | _ => pure ()
        return g.durationActive d
    | .untilSourceLeaves src =>
      Id.run do
        for i in [start : g.events.size] do
          match g.events[i]!.change with
          | .rules (.zone (.ceasedToExist eo)) =>
            if eo.id == some src then return false
          | .rules (.zone (.moved before ..)) =>
            if before.id == some src then return false
          | .engine (.materializeObject obj _ _) =>
            if obj.id == src && obj.zone != .battlefield then
              return false
          | _ => pure ()
        return g.durationActive d
    | .whileSourceHasCounter src k =>
      Id.run do
        let mut cnt := g.objectCounterCountAt src k start
        if cnt == 0 then return false
        for i in [start : g.events.size] do
          match g.events[i]!.change with
          | .rules (.permanent (.phasedOut eo _)) =>
            if eo.id == some src then return false
          | .rules (.zone (.ceasedToExist eo)) =>
            if eo.id == some src then return false
          | .rules (.zone (.moved before ..)) =>
            if before.id == some src then return false
          | .rules (.permanent (.counters (.object eo) k' (.put n) _)) =>
            if eo.id == some src && k' == k then
              cnt := cnt + n
          | .rules (.permanent (.counters (.object eo) k' (.removed n) _)) =>
            if eo.id == some src && k' == k then
              cnt := cnt - n
              if cnt == 0 then return false
          | .engine (.materializeObject obj _ _) =>
            if obj.id == src then
              if obj.zone != .battlefield || obj.status.phasedOut then return false
              cnt := obj.status.counters.count k
              if cnt == 0 then return false
          | _ => pure ()
        return g.durationActive d
    | .whileInZone oid z =>
      Id.run do
        for i in [start : g.events.size] do
          match g.events[i]!.change with
          | .rules (.zone (.ceasedToExist eo)) =>
            if eo.id == some oid then return false
          | .rules (.zone (.moved before after _ toZone ..)) =>
            if before.id == some oid && !(after.id == some oid && toZone == z) then
              return false
          | .engine (.materializeObject obj _ _) =>
            if obj.id == oid && obj.zone != z then
              return false
          | _ => pure ()
        return g.durationActive d
    | _ => g.durationActive d

/-- Whether continuous effect `(eid, sc, d)` is eligible to affect `o` under
CR 611.2b–c resolving-effect scope lock-in (Layers 1–7) and, when `phaseOutIdx?`
is supplied (Layers 1–2 while `o.status.phasedOut`), continuous active duration
across `[pIdx .. now]` (CR 611.3a / 702.26b,d,e,f). -/
def effectPhasingAllows (g : Game) (o : GameObject) (eid : EffectId)
    (sc : ObjectScope) (d : EffectDuration)
    (phaseOutIdx? : Option Nat := none)
    (ignoreDuration : Bool := false) : Bool :=
  let isExplicitObjects := match sc with | .objects _ => true | _ => false
  if isExplicitObjects && phaseOutIdx?.isNone then true
  else
    let contActive (pIdx : Nat) : Bool :=
      ignoreDuration || d.isTimedResolvingDuration || g.durationActiveContinuouslySince d pIdx
    match g.effectCreatedInfo? eid with
    | none =>
      match phaseOutIdx? with
      | none => true
      | some pIdx => contActive pIdx
    | some (createdIdx, createdCause) =>
      let isLocked := d.isTimedResolvingDuration || isOneShotEffectCause createdCause
      let lockOk := isExplicitObjects || !isLocked || !g.objectWasPhasedOutAt o createdIdx
      let curPhaseOutOk :=
        match phaseOutIdx? with
        | none => true
        | some pIdx => createdIdx < pIdx && contActive pIdx
      lockOk && curPhaseOutOk

/-- Pure AST helper: true when `tm` sets land subtypes exclusively to basic land types (CR 305.7). -/
private def typeModIsBasicLandSet (tm : TypeSetMod) : Bool :=
  tm.mode == .set &&
    let landSubs := tm.subtypes.filter (fun sub => sub.kind == .land && !tm.removeSubtypes.contains sub)
    !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType

/-- Pure AST helper: true when any leaf of `ContinuousModification` satisfies `pred`. -/
partial def modAnyLeaf (pred : ContinuousModification → Bool) :
    ContinuousModification → Bool
  | .all ms => ms.any (modAnyLeaf pred)
  | m => pred m

/-- Pure AST helper: true when `ab` directly or transitively sets a basic land type (CR 305.7). -/
def staticIsBasicLandSet : Nat → StaticAbility → Bool
  | 0, _ => false
  | fuel + 1, .continuous _ _ mod =>
    modAnyLeaf (fun
      | .modifyTypes tm => typeModIsBasicLandSet tm
      | .grantStatic sas => sas.any (staticIsBasicLandSet fuel)
      | _ => false) mod
  | _, _ => false

/-- Cheap single-pass summary over `g.activeEffects` covering CR 613 Layers 1–7 so
layer evaluators and `Game.snapshot` skip inactive effect layers without rescanning
`g.activeEffects`. -/
structure LayerSummary where
  hasCopy : Bool := false
  hasControl : Bool := false
  hasText : Bool := false
  hasType : Bool := false
  hasColor : Bool := false
  hasAbilities : Bool := false
  hasAbilityRemovalAll : Bool := false
  hasStaticAbilities : Bool := false
  hasGrantedStaticAbilities : Bool := false
  hasCwAbilities : Bool := false
  hasIronFist : Bool := false
  hasColorlessGrant : Bool := false
  hasBasicLandSet : Bool := false
  hasPtSet : Bool := false
  hasPtModify : Bool := false
  hasPtSwitch : Bool := false
deriving Inhabited, BEq

/-- Compute `LayerSummary` over `g.activeEffects` in one pass ($O(1)$ when empty). -/
def layerSummary (g : Game) : LayerSummary :=
  if g.activeEffects.isEmpty then {}
  else Id.run do
    let mut ls : LayerSummary := {}
    for (_, s) in g.activeEffects do
      match s with
      | .layered sc eff _ =>
        match eff with
        | .copy _ => ls := { ls with hasCopy := true }
        | .control _ => ls := { ls with hasControl := true }
        | .text _ => ls := { ls with hasText := true }
        | .types mode _ subs _ _ remSubs _ =>
          let isBasicSet :=
            mode == .set &&
              let landSubs := subs.filter (fun sub => sub.kind == .land && !remSubs.contains sub)
              !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType
          ls := { ls with hasType := true, hasBasicLandSet := ls.hasBasicLandSet || isBasicSet }
        | .colors .. => ls := { ls with hasColor := true }
        | .abilities add rem =>
          let hasGrantStat := !add.staticAbilities.isEmpty
          let isRemAll := rem == .all
          let hasStat := isRemAll || hasGrantStat
          let hasBasic := add.staticAbilities.any (staticIsBasicLandSet 3)
          let isCw := match sc with | .creaturesWithout _ => true | _ => false
          ls := { ls with
            hasAbilities := true
            hasAbilityRemovalAll := ls.hasAbilityRemovalAll || isRemAll
            hasStaticAbilities := ls.hasStaticAbilities || hasStat
            hasGrantedStaticAbilities := ls.hasGrantedStaticAbilities || hasGrantStat
            hasCwAbilities := ls.hasCwAbilities || isCw
            hasIronFist := ls.hasIronFist || add.ironFistTapGrants > 0
            hasBasicLandSet := ls.hasBasicLandSet || hasBasic }
        | .ptSet .. | .ptCda .cardsInHandPower =>
          ls := { ls with hasPtSet := true }
        | .ptModify .. | .ptCda .pumpPerArtifact =>
          ls := { ls with hasPtModify := true }
        | .ptSwitch =>
          ls := { ls with hasPtSwitch := true }
      | .permission _ (.colorlessGrant ..) _ =>
        ls := { ls with hasColorlessGrant := true }
      | _ => pure ()
    return ls

/-- Initial Layer 2 controller of `o` before active `LayerEffect.control` effects,
used internally by Layer 1 and Layer 2 (CR 110.2 / 613.1a–b / 800.4a). -/
private def initialControllerOf (g : Game) (o : GameObject) : Option PlayerId :=
  if o.zone != .battlefield then o.controller
  else
    let playerAlive (p : PlayerId) : Bool :=
      if p.idx < g.players.size then !(g.player p).leftTheGame
      else true
    let defP := (o.defaultController.orElse (fun _ => o.controller)).getD o.owner
    if playerAlive defP then some defP else none

/-- Unified Layer 1a copy-effect evaluator returning the ordered
`(EffectId, CardDef, timestamp)` chain applied to `o` in CR 613.7 timestamp and
CR 613.8 dependency order (CR 613.2a / 707.2). -/
private def evalLayer1CopyChain (g : Game) (o : GameObject)
    (ignoreDurationFor : Array EffectId := #[]) : Array (EffectId × CardDef × (Nat × Nat)) :=
  if o.isLkiSnapshot || !g.layerSummary.hasCopy then #[]
  else
    let initCtrl := g.initialControllerOf o
    let phaseOutIdx? :=
      if o.status.phasedOut then some ((g.latestPhaseOutIdxOf? o).getD 0) else none
    let scopeMatchesL1 (cur : CardDef) (sc : ObjectScope) : Bool :=
      match sc with
      | .objects ids => ids.contains o.id
      | .creaturesControlledBy p =>
        o.isBattlefieldObject && initCtrl == some p && cur.types.contains .creature
      | .creaturesWithout kw =>
        o.isBattlefieldObject && cur.types.contains .creature &&
          kw.any (fun k => !cur.keywords.contains k)
      | .permanentsOfSubtype p s =>
        o.isBattlefieldObject && initCtrl == some p &&
          ((CardSubtype.ofSubtypes cur.subtypes).contains s ||
            (cur.hasSimpleKeyword .changeling &&
              (cur.types.contains .creature || cur.types.contains .kindred) && !s.isNoncreature))
    Id.run do
      let mut raw : Array Layer1Entry := #[]
      for pos in [0:g.activeEffects.size] do
        let (eid, s) := g.activeEffects[pos]!
        match s with
        | .layered sc (.copy card) d =>
          let ig := !ignoreDurationFor.isEmpty && ignoreDurationFor.contains eid
          if (ig || g.durationActive d) &&
              g.effectPhasingAllows o eid sc d (phaseOutIdx? := phaseOutIdx?) (ignoreDuration := ig) then
            raw := raw.push {
              idx := raw.size
              eid := eid
              ts := g.effectTimestamp eid pos
              scope := sc
              card := card
            }
        | _ => pure ()
      if raw.isEmpty then return #[]
      let sorted :=
        if raw.size < 2 then raw
        else raw.qsort fun a b =>
          if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
          else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
          else a.idx < b.idx
      let mut rem := sorted
      let mut cur := o.printed
      let mut applied : Array (EffectId × CardDef × (Nat × Nat)) := #[]
      for _ in [0:sorted.size] do
        let applicable := rem.filter (fun e => scopeMatchesL1 cur e.scope)
        if applicable.isEmpty then break
        let dependsOn (a b : Layer1Entry) : Bool :=
          a.idx != b.idx &&
            scopeMatchesL1 cur a.scope != scopeMatchesL1 b.card a.scope
        let chosen :=
          (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD applicable[0]!
        cur := chosen.card
        applied := applied.push (chosen.eid, chosen.card, chosen.ts)
        rem := rem.filter (fun e => e.idx != chosen.idx)
      return applied

/-- Ordered `(EffectId, CardDef)` chain of active Layer 1a copy effects applied
to `o` in CR 613.7 timestamp and CR 613.8 dependency order (CR 613.2a / 707.2). -/
def activeLayer1CopyChain (g : Game) (o : GameObject)
    (ignoreDurationFor : Array EffectId := #[]) : Array (EffectId × CardDef) :=
  (g.evalLayer1CopyChain o ignoreDurationFor).map fun (eid, card, _) => (eid, card)

/-- Layer 1a copiable values of `o` before Layer 1b face-down masking, paired with
the CR 613.7a base ability timestamp (`max(objectEntryTimestamp,
lastCopyEffectTimestamp)`) (CR 613.2a / 702.37e). Used only where rules look past
face-down status (such as reading a face-down permanent's morph cost). -/
def unmaskedCopiableValuesWithTs (g : Game) (o : GameObject) : CardDef × (Nat × Nat) :=
  let objTs := g.objectEntryTimestamp o
  if o.isLkiSnapshot || !g.layerSummary.hasCopy then (o.printed, objTs)
  else
    (g.evalLayer1CopyChain o).foldl (fun (_, curTs) (_, card, ts) => (card, maxTs curTs ts))
      (o.printed, objTs)

/-- Layer 1a copiable values of `o` before Layer 1b face-down masking (CR 613.2a / 702.37e). -/
def unmaskedCopiableValues (g : Game) (o : GameObject) : CardDef :=
  if o.isLkiSnapshot || !g.layerSummary.hasCopy then o.printed
  else
    match (g.evalLayer1CopyChain o).back? with
    | some (_, card, _) => card
    | none => o.printed

/-- Whether `o` is face down in a zone where CR 708.2 masks its characteristics
as a 2/2 colorless nameless creature (battlefield or stack only). -/
@[inline] def isFaceDownMasked (o : GameObject) : Bool :=
  o.status.faceDown && (o.zone == .battlefield || o.zone == .stack)

/-- Layer 1 copiable values of `o` after both Layer 1a copy effects and Layer 1b
face-down status (CR 613.2a–c / 707.2 / 708.2), paired with the CR 613.7a base
timestamp. -/
def copiableValuesWithTs (g : Game) (o : GameObject) : CardDef × (Nat × Nat) :=
  if isFaceDownMasked o then
    ({ name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) },
     g.objectEntryTimestamp o)
  else if o.isLkiSnapshot then (o.printed, g.objectEntryTimestamp o)
  else
    g.unmaskedCopiableValuesWithTs o

/-- Layer 1 copiable values of `o` after Layer 1a copy effects and Layer 1b
face-down status (CR 613.2a–c / 707.2 / 708.2). -/
def copiableValues (g : Game) (o : GameObject) : CardDef :=
  if isFaceDownMasked o then
    { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }
  else if o.isLkiSnapshot then o.printed
  else
    g.unmaskedCopiableValues o

/-- Layer 1 characteristics of `o` after both Layer 1a copy effects and Layer 1b
face-down status (CR 613.2a–c / 708.2), paired with the CR 613.7a base timestamp. -/
@[inline] def baseCardWithTs (g : Game) (o : GameObject) : CardDef × (Nat × Nat) :=
  g.copiableValuesWithTs o

/-- Layer 1 characteristics of `o` after Layer 1a copy effects and Layer 1b
face-down status (CR 613.2a–c / 708.2). -/
@[inline] def baseCard (g : Game) (o : GameObject) : CardDef :=
  g.copiableValues o

/-- All phased-in battlefield permanents plus command-zone emblems (CR 114.4). -/
def battlefieldAndEmblems (g : Game) : Array GameObject :=
  let bf := g.battlefield
  let cmds := g.zoneObjects .command
  if cmds.isEmpty then bf
  else
    cmds.foldl (fun acc o =>
      if (g.baseCard o).types.isEmpty then acc.push o else acc) bf

/-- Evaluated name of `o` after Layer 1 copy and face-down effects (CR 201 / 613.1a / 708.2a). -/
def name (g : Game) (o : GameObject) : String :=
  (g.baseCard o).name

/-- Evaluated console/log name of `o`, marking tokens (CR 111 / 613.1a). -/
def nameWithToken (g : Game) (o : GameObject) : String :=
  if o.printed.isToken then s!"{g.name o} (token)" else g.name o

-- Layer 2: Control-changing effects (CR 613.1b / 613.7 / 613.8)

private structure Layer2Entry where
  idx : Nat
  eid : EffectId
  ts : Nat × Nat
  scope : ObjectScope
  ctrl : PlayerId
deriving Inhabited

/-- Evaluated controller of `o` in Layer 2 together with the `EffectId`s of all
active `LayerEffect.control` effects that applied to `o` in CR 613.7 timestamp
and CR 613.8 dependency order (CR 613.1b). -/
def effectiveControllerWithApplied (g : Game) (o : GameObject) :
    Option PlayerId × Array EffectId :=
  if o.isLkiSnapshot then (o.controller, #[])
  else
  let initCtrl := g.initialControllerOf o
  if o.zone != .battlefield || !g.layerSummary.hasControl then (initCtrl, #[])
  else
      let bc := g.baseCard o
      let phaseOutIdx? :=
        if o.status.phasedOut then some ((g.latestPhaseOutIdxOf? o).getD 0) else none
      let scopeMatchesL2 (cur : Option PlayerId) (sc : ObjectScope) : Bool :=
        match sc with
        | .objects ids => ids.contains o.id
        | .creaturesControlledBy p =>
          o.isBattlefieldObject && cur == some p && bc.types.contains .creature
        | .creaturesWithout kw =>
          o.isBattlefieldObject && bc.types.contains .creature &&
            kw.any (fun k => !bc.keywords.contains k)
        | .permanentsOfSubtype p s =>
          o.isBattlefieldObject && cur == some p &&
            ((CardSubtype.ofSubtypes bc.subtypes).contains s ||
              (bc.hasSimpleKeyword .changeling &&
                (bc.types.contains .creature || bc.types.contains .kindred) && !s.isNoncreature))
      Id.run do
        let mut cands : Array (EffectId × Nat × ObjectScope × PlayerId) := #[]
        for pos in [0:g.activeEffects.size] do
          let (eid, s) := g.activeEffects[pos]!
          match s with
          | .layered sc (.control c) d =>
            if g.durationActive d && g.effectPhasingAllows o eid sc d (phaseOutIdx? := phaseOutIdx?) then
              cands := cands.push (eid, pos, sc, c)
          | _ => pure ()
        if cands.isEmpty then return (initCtrl, #[])
        let needTs := cands.size >= 2
        let mut raw : Array Layer2Entry := #[]
        for (eid, pos, sc, c) in cands do
          raw := raw.push {
            idx := raw.size
            eid := eid
            ts := if needTs then g.effectTimestamp eid pos else (0, 0)
            scope := sc
            ctrl := c
          }
        let sorted :=
          if !needTs then raw
          else raw.qsort fun a b =>
            if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
            else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
            else a.idx < b.idx
        let mut rem := sorted
        let mut cur := initCtrl
        let mut applied : Array EffectId := #[]
        for _ in [0:sorted.size] do
          let applicable := rem.filter (fun e => scopeMatchesL2 cur e.scope)
          if applicable.isEmpty then break
          let dependsOn (a b : Layer2Entry) : Bool :=
            a.idx != b.idx &&
              scopeMatchesL2 cur a.scope != scopeMatchesL2 (some b.ctrl) a.scope
          let chosen :=
            (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD applicable[0]!
          cur := some chosen.ctrl
          applied := applied.push chosen.eid
          rem := rem.filter (fun e => e.idx != chosen.idx)
        return (cur, applied)

/-- Evaluated controller of `o` in Layer 2 across all active `LayerEffect.control`
effects in CR 613.7 timestamp and CR 613.8 dependency order (CR 613.1b). -/
@[inline] def effectiveController? (g : Game) (o : GameObject) : Option PlayerId :=
  (g.effectiveControllerWithApplied o).1

/-- Active Layer 2 `EffectId`s currently applying to `o` (CR 613.1b). -/
@[inline] def appliedControlEffectIds (g : Game) (o : GameObject) : Array EffectId :=
  (g.effectiveControllerWithApplied o).2

/-- Evaluated controller of `o` after Layer 2 control-changing effects (CR 613.1b). -/
@[inline] def controllerOf (g : Game) (o : GameObject) : Option PlayerId :=
  g.effectiveController? o

/-- Whether `o` is currently controlled by `p` after Layer 2 (CR 613.1b). -/
def controlledBy (g : Game) (o : GameObject) (p : PlayerId) : Bool :=
  g.controllerOf o == some p

/-- The player “you” and “your” refer to on `o` after Layer 2 (CR 109.5 / 613.1b). -/
def you (g : Game) (o : GameObject) : PlayerId :=
  (g.controllerOf o).getD o.owner

/-- Permanents `p` currently controls on the battlefield after Layer 2 (CR 613.1b). -/
def permanentsOf (g : Game) (p : PlayerId) : Array GameObject :=
  g.battlefield.filter (fun o => g.controlledBy o p)

/-- Whether `o` is `p`'s Ring-bearer (CR 701.54a / 701.54e). -/
def isRingBearer (g : Game) (p : PlayerId) (o : GameObject) : Bool :=
  if o.isLkiSnapshot then
    (o.lkiLayer6.map (·.ringBearer)).getD false && o.controller == some p
  else
    o.isOnBattlefield && (g.player p).ringBearerId == some o.id && g.controlledBy o p

/-- Whether `o` is any player's Ring-bearer (CR 701.54a). -/
def isAnyRingBearer (g : Game) (o : GameObject) : Bool :=
  if o.isLkiSnapshot then (o.lkiLayer6.map (·.ringBearer)).getD false
  else if !o.isOnBattlefield then false
  else
    match g.controllerOf o with
    | some p => (g.player p).ringBearerId == some o.id
    | none => false

/-- Whether `o` is a non-token, non-copy card that can legally be discarded
from hand (CR 108.2b / 111.8 / 707.10a). -/
def isDiscardableCard (o : GameObject) : Bool :=
  !o.printed.isToken && !o.isCopy

/-- Whether `o` can legally be cast (excluding tokens in all zones and non-exile
copies awaiting SBAs, while allowing CR 707.12 card copies in exile; CR 111.8 / 707.12). -/
def isCastableObject (o : GameObject) : Bool :=
  !o.printed.isToken && (o.zone == .exile || !o.isCopy)

/-- Object IDs of cards in `p`'s hand that can legally be discarded, excluding
bounced tokens and non-card copies awaiting SBAs (CR 108.2b / 111.7–8 / 704.5d–e). -/
def discardableHandIds (g : Game) (p : PlayerId) : Array ObjectId :=
  (g.player p).hand.filter fun id =>
    (g.findObject? id).any isDiscardableCard


-- Object / status rule and permission queries (CR 611.2 / 613)

private def playerStillInGameAt (g : Game) (p : PlayerId) (evIdx : Nat) : Bool := Id.run do
  let hasAddPlayer :=
    g.events.any fun e =>
      match e.change with
      | .engine (.addPlayer pl) => pl.id == p
      | _ => false
  let hasDepartureInLog :=
    g.events.any fun e =>
      match e.change with
      | .rules (.player (.lost q _)) | .rules (.player (.leftGame q)) => q == p
      | _ => false
  let mut alive : Bool :=
    if hasAddPlayer then false
    else
      match g.players[p.idx]? with
      | some pl => (!pl.lost && !pl.leftTheGame) || hasDepartureInLog
      | none => false
  let bound := min evIdx g.events.size
  for i in [0:bound] do
    match g.events[i]!.change with
    | .engine (.addPlayer pl) =>
      if pl.id == p then
        alive := !pl.lost && !pl.leftTheGame
    | .rules (.player (.lost q _)) | .rules (.player (.leftGame q)) =>
      if q == p then
        alive := false
    | _ => pure ()
  return alive

def playPermissionEntriesOf (g : Game) (id : ObjectId) :
    Array (EffectId × PlayerId × PlayPermission × EffectDuration) :=
  let active :=
    g.activeEffects.foldl (fun acc (eid, s) =>
      match s with
      | .permission p (.playFromExile oid perm) d =>
        let grantee := p.getD perm.player
        if oid == id && g.durationActive d &&
            (perm.prepareSource.isSome || g.stillInGame grantee) then
          acc.push (eid, grantee, { perm with player := grantee }, d)
        else acc
      | _ => acc) #[]
  if !active.isEmpty then active
  else
    let targetId? : Option ObjectId :=
      match g.findObject? id with
      | some o =>
        if o.zone == .stack then
          Id.run do
            let mut i := g.events.size
            while i > 0 do
              i := i - 1
              match g.events[i]!.change with
              | .rules (.zone (.moved before after .exile .stack ..)) =>
                if after.id == some id then
                  return before.id
              | _ => pure ()
            return none
        else none
      | none =>
        Id.run do
          let mut i := g.events.size
          while i > 0 do
            i := i - 1
            match g.events[i]!.change with
            | .rules (.zone (.moved before after .exile .stack ..)) =>
              if after.id == some id then
                return before.id
              if before.id == some id then
                return some id
            | _ => pure ()
          return some id
    match targetId? with
    | none => #[]
    | some targetId =>
      let depIdx? : Option Nat := Id.run do
        let mut i := g.events.size
        while i > 0 do
          i := i - 1
          match g.events[i]!.change with
          | .rules (.zone (.moved before _ .exile ..)) =>
            if before.id == some targetId then
              return some i
          | .rules (.zone (.ceasedToExist eo)) =>
            if eo.id == some targetId then
              return some i
          | _ => pure ()
        return none
      match depIdx? with
      | none => #[]
      | some depIdx =>
        let preLogEffs : Array (EffectId × ContinuousEffectSpec) := Id.run do
          let mut createdEids : Array EffectId := #[]
          let mut init : Array (EffectId × ContinuousEffectSpec) := #[]
          for ev in g.events do
            match ev.change with
            | .rules (.continuousEffect (.created eid _)) =>
              if !createdEids.contains eid then createdEids := createdEids.push eid
            | .rules (.continuousEffect (.expired eid (some sp))) =>
              if !createdEids.contains eid && !init.any (·.1 == eid) then
                init := init.push (eid, sp)
            | _ => pure ()
          for (eid, sp) in g.activeEffects do
            if !createdEids.contains eid && !init.any (·.1 == eid) then
              init := init.push (eid, sp)
          return init
        let effsAtDep : Array (EffectId × ContinuousEffectSpec) :=
          (g.events.extract 0 depIdx).foldl (fun acc ev =>
            match ev.change with
            | .rules (.continuousEffect (.created eid sp)) =>
              (acc.filter (·.1 != eid)).push (eid, sp)
            | .rules (.continuousEffect (.expired eid _)) =>
              acc.filter (·.1 != eid)
            | _ => acc) preLogEffs
        effsAtDep.foldl (fun acc (eid, sp) =>
          match sp with
          | .permission p (.playFromExile oid perm) d =>
            let grantee := p.getD perm.player
            if oid == targetId &&
                g.durationActiveAt d depIdx &&
                (perm.prepareSource.isSome || playerStillInGameAt g grantee depIdx) then
              acc.push (eid, grantee, { perm with player := grantee }, d)
            else acc
          | _ => acc) #[]

def playPermissionEntryOf? (g : Game) (id : ObjectId) :
    Option (EffectId × PlayerId × PlayPermission × EffectDuration) :=
  (g.playPermissionEntriesOf id).back?

def playPermissionOf? (g : Game) (o : GameObject) : Option PlayPermission :=
  (g.playPermissionEntryOf? o.id).map fun (_, _, perm, _) => perm

@[inline] def playPermission (g : Game) (o : GameObject) : Option PlayPermission :=
  g.playPermissionOf? o

def playPermissionDuration (g : Game) (o : GameObject) : Option EffectDuration :=
  (g.playPermissionEntryOf? o.id).map fun (_, _, _, d) => d

/-- The copy of `srcId`'s prepare spell in exile, if any. -/
def preparedCopyOf? (g : Game) (srcId : ObjectId) : Option GameObject :=
  (g.zoneObjects .exile).find? (fun o =>
    (g.playPermissionEntriesOf o.id).any (fun (_, _, perm, _) => perm.prepareSource == some srcId))

def flashbackUntilEot (g : Game) (o : GameObject) : Bool :=
  let originId := GameEvent.castOriginIdOf g.events o.id
  g.activeEffects.any fun (_, s) =>
    match s with
    | .permission _ (.flashback id) d =>
      g.durationActive d && (id == o.id || id == originId)
    | _ => false

/-- Whether `o` (or the graveyard card it was cast from, CR 400.7) has a flashback
permission whose duration is still active (CR 611.2a / 702.34a). Once the card moves
onto the stack its graveyard permission expires on leaving the zone (CR 400.7), so the
fallback reads the creating event — but only while `g.durationActive d` holds and the
effect did not expire for any other reason (such as an earlier turn's cleanup, CR
514.2), so a stale "until end of turn" grant from a previous turn never matches. -/
def hasFlashbackPermission (g : Game) (o : GameObject) : Bool :=
  if g.flashbackUntilEot o then true
  else
    let originId := GameEvent.castOriginIdOf g.events o.id
    if originId == o.id && (g.findObject? o.id).isSome then false
    else
      let expiredOtherwise (eid : EffectId) : Bool :=
        g.events.any fun x =>
          match x.change, x.cause? with
          | .rules (.continuousEffect (.expired ..)), some (.gameRule .leavingZone) => false
          | .rules (.continuousEffect (.expired xid _)), _ => xid == eid
          | _, _ => false
      g.events.any fun e =>
        match e.change with
        | .rules (.continuousEffect (.created eid (.permission _ (.flashback id) d))) =>
          (id == originId || id == o.id) && g.durationActive d && !expiredOtherwise eid
        | _ => false

/-- Whether spell `o` was actually cast via Flashback (CR 702.34a / 601.2b,f): proposed
for its flashback cost (`GameEvent.castWithFlashback`, `CastWay.alternative "flashback"`)
or carrying the active flashback permission `castSpell` re-creates on the stack spell
itself. A graveyard cast through any other permission — *Bilbo, Thief in the Night*'s
`ResolutionChoice.mayCastFromGraveyard` (`CastWay.normal`), a free-cast permission — is not a
Flashback cast even when the card has (or was granted) flashback, so neither the
flashback cost nor the "exile instead" replacement applies to it. Copies are never
cast via Flashback (CR 707.10). -/
def castViaFlashback (g : Game) (o : GameObject) : Bool :=
  !o.isCopy &&
    (GameEvent.castWithFlashback g.events o.id ||
      (o.zone == .stack &&
        g.activeEffects.any fun (_, s) =>
          match s with
          | .permission _ (.flashback id) d => id == o.id && g.durationActive d
          | _ => false))

def colorlessGrantUntilCast (g : Game) (o : GameObject) : Array ObjectId :=
  g.activeEffects.filterMap fun (_, s) =>
    match s with
    | .permission _ (.colorlessGrant landId cardId) d =>
      if landId == o.id && g.durationActive d then some cardId else none
    | _ => none

def uncounterableThisCast (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .gameRule (.uncounterable id) d => id == o.id && g.durationActive d
    | _ => false

def exileInstantSorceryInstead (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .replacement r d =>
      g.durationActive d && r.id.kind == .exileInstantSorceryInstead && r.id.object == some o.id
    | _ => false

def untilEotExileIfDies (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .replacement r d =>
      g.durationActive d && r.id.kind == .untilEotExileIfDies && r.id.object == some o.id
    | _ => false

def preventDamageGrantedBy (g : Game) (o : GameObject) : Array ObjectId :=
  g.activeEffects.filterMap fun (_, s) =>
    match s with
    | .prevention p d =>
      match d with
      | .whileSourceOnBattlefield src =>
        if !g.durationActive d then none
        else
          match p.kind with
          | .preventAllDamageFromSource id => if id == o.id then some src else none
          | _ => none
      | _ => none
    | _ => none

def cantUntapGrantedBy (g : Game) (o : GameObject) : Array ObjectId :=
  g.activeEffects.filterMap fun (_, s) =>
    match s with
    | .gameRule (.cantUntap id src) d =>
      match d with
      | .whileSourceOnBattlefield _ =>
        if id == o.id && g.durationActive d then some src else none
      | _ => none
    | _ => none

def cantTransform (_g : Game) (o : GameObject) : Bool :=
  o.status.transformed

def cantBlockUntilEot (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .gameRule (.cantBlock id) d => id == o.id && g.durationActive d
    | _ => false

def cantBeBlockedByPlayer (g : Game) (o : GameObject) : Option PlayerId :=
  g.activeEffects.foldl (fun acc (_, s) =>
    match s with
    | .gameRule (.cantBeBlockedByPlayer id p) d =>
      if id == o.id && g.durationActive d then some p else acc
    | _ => acc) none

def cantBeBlockedExceptByHasteUntilEot (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .gameRule (.cantBeBlockedExceptByHaste id) d => id == o.id && g.durationActive d
    | _ => false

def hexproofGrantedBy (g : Game) (o : GameObject) : Array ObjectId :=
  g.activeEffects.filterMap fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.abilities add _) d =>
      match d with
      | .whileSourceOnBattlefield src =>
        if id == o.id && KeywordAbility.hasHexproof add.keywords && g.durationActive d then some src else none
      | _ => none
    | _ => none

def losesAbilitiesUntilEot (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.abilities _ .all) .untilEndOfTurn => id == o.id
    | _ => false

def losesAbilitiesGrantedBy (g : Game) (o : GameObject) : Array ObjectId :=
  g.activeEffects.filterMap fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.abilities _ .all) d =>
      match d with
      | .whileSourceOnBattlefield src =>
        if id == o.id && g.durationActive d then some src else none
      | _ => none
    | _ => none

def untilEotLosesIndestructible (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects ids) (.abilities _ .loseIndestructible) d =>
      ids.contains o.id && g.durationActive d
    | _ => false

def firstStrikeOnYourTurn (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.abilities add _) d =>
      id == o.id && add.firstStrikeOnYourTurn && g.durationActive d
    | _ => false

def onlyFoodArtifact (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.types .set ts subs _ _ _ _) d =>
      id == o.id && ts == #[.artifact] && subs == #[.food] && g.durationActive d
    | _ => false

def returnedAsArtifact (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.types .add ts _ _ remTs _ _) d =>
      id == o.id && ts.contains .artifact && remTs.contains .creature && g.durationActive d
    | _ => false

def notACreature (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.types .add ts _ _ remTs _ _) d =>
      id == o.id && ts.isEmpty && remTs.contains .creature && g.durationActive d
    | _ => false

def additionalArtifactUntilEot (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.types .add ts _ _ _ _ _) .untilEndOfTurn =>
      id == o.id && ts.contains .artifact
    | _ => false

def additionalCreature (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.types .add ts _ _ _ _ _) .indefinite =>
      id == o.id && ts.contains .creature
    | _ => false

def pumpPerArtifactUntilEot (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.ptCda .pumpPerArtifact) d =>
      id == o.id && g.durationActive d
    | _ => false

def cardsInHandPowerUntilEot (g : Game) (o : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .layered (.objects #[id]) (.ptCda .cardsInHandPower) d =>
      id == o.id && g.durationActive d
    | _ => false

def controlUntilEot (g : Game) (o : GameObject) : Bool :=
  let applied := g.appliedControlEffectIds o
  g.activeEffects.any fun (eid, s) =>
    match s with
    | .layered (.objects ids) (.control _) .untilEndOfTurn => ids.contains o.id
    | .layered _ (.control _) .untilEndOfTurn => applied.contains eid
    | _ => false

def controlTurnEndsLeft (g : Game) (o : GameObject) : Nat :=
  let applied := g.appliedControlEffectIds o
  g.activeEffects.foldl (fun acc (eid, s) =>
    let hits :=
      match s with
      | .layered (.objects ids) (.control _) d => ids.contains o.id && g.durationActive d
      | .layered _ (.control _) d => applied.contains eid && g.durationActive d
      | _ => false
    if !hits then acc
    else
      match s with
      | .layered _ (.control _) (.untilNextTurnOf _) => max acc 1
      | .layered _ (.control _) (.untilEndOfNextTurnOf p) =>
        let rem := if g.hasTurnBegunSince eid p then 1 else 2
        max acc rem
      | _ => acc) 0

def controlUntilSourceLeaves (g : Game) (o : GameObject) : Option ObjectId :=
  let applied := g.appliedControlEffectIds o
  g.activeEffects.foldl (fun acc (eid, s) =>
    match s with
    | .layered (.objects ids) (.control _) d =>
      match d with
      | .whileSourceOnBattlefield src | .whileTapped src | .untilSourceLeaves src | .whileSourceHasCounter src _ =>
        if g.durationActive d && ids.contains o.id then some src else acc
      | _ => acc
    | .layered _ (.control _) d =>
      match d with
      | .whileSourceOnBattlefield src | .whileTapped src | .untilSourceLeaves src | .whileSourceHasCounter src _ =>
        if g.durationActive d && applied.contains eid then some src else acc
      | _ => acc
    | _ => acc) none

/-- Whether `o` currently has an active Layer 1 copy effect (CR 613.1a / 707). -/
def hasActiveCopy (g : Game) (o : GameObject) : Bool :=
  if o.isLkiSnapshot then false
  else
    g.activeEffects.any fun (_, s) =>
      match s with
      | .layered sc (.copy _) d =>
        g.durationActive d &&
          match sc with
          | .objects ids => ids.contains o.id
          | _ => (g.unmaskedCopiableValuesWithTs o).1 != o.printed
      | _ => false

def copyRestore (g : Game) (o : GameObject) : Option CardDef :=
  if o.isLkiSnapshot then none
  else if g.hasActiveCopy o then some o.printed else none

def copyUntilEot (g : Game) (o : GameObject) : Bool :=
  if o.isLkiSnapshot then false
  else
    g.activeEffects.any fun (_, s) =>
      match s with
      | .layered (.objects #[id]) (.copy _) .untilEndOfTurn => id == o.id
      | _ => false

def copyUntilNextTurn (g : Game) (o : GameObject) : Bool :=
  if o.isLkiSnapshot then false
  else
    g.activeEffects.any fun (_, s) =>
      match s with
      | .layered (.objects #[id]) (.copy _) (.untilNextTurnOf _) => id == o.id
      | _ => false

def copyUntilSourceLeaves (g : Game) (o : GameObject) : Option ObjectId :=
  if o.isLkiSnapshot then none
  else
    g.activeEffects.foldl (fun acc (_, s) =>
      match s with
      | .layered (.objects #[id]) (.copy _) d =>
        match d with
        | .untilSourceLeaves src | .whileSourceOnBattlefield src | .whileTapped src | .whileSourceHasCounter src _ =>
          if id == o.id && g.durationActive d then some src else acc
        | _ => acc
      | _ => acc) none

-- Layer 3: Text-changing effects (CR 612 / 613.1c / 613.7 / 613.8)

private structure Layer3Entry where
  idx : Nat
  ts : Nat × Nat
  scope : ObjectScope
  tc : TextChange
deriving Inhabited

/-- Apply Layer 3 text changes to a `StaticAbility` (CR 612.2 / 613.1c). -/
@[inline] def TextChange.applyStaticAbility (tcs : Array TextChange) (ab : StaticAbility) : StaticAbility :=
  HasTextChange.applyTextChanges tcs ab

/-- Apply Layer 3 text changes to a one-shot `Effect` (CR 612.2 / 613.1c). -/
@[inline] def TextChange.applyEffect (tcs : Array TextChange) (e : Effect) : Effect :=
  HasTextChange.applyTextChanges tcs e

/-- Apply Layer 3 text changes to an `ActivatedAbility` (CR 612.2 / 613.1c). -/
@[inline] def TextChange.applyActivatedAbility (tcs : Array TextChange) (ab : ActivatedAbility) : ActivatedAbility :=
  HasTextChange.applyTextChanges tcs ab

/-- Apply Layer 3 text changes to a `TriggeredAbility` (CR 612.2 / 613.1c). -/
@[inline] def TextChange.applyTriggeredAbility (tcs : Array TextChange) (ab : TriggeredAbility) : TriggeredAbility :=
  HasTextChange.applyTextChanges tcs ab

/-- Evaluate Layer 3 text-changing effects on `o` across every `ObjectScope` in
CR 613.7 timestamp and CR 613.8 dependency order (CR 612 / 613.1c). -/
def evalLayer3 (g : Game) (o : GameObject) : Array TextChange :=
  if o.isLkiSnapshot || isFaceDownMasked o || !g.layerSummary.hasText then #[]
  else
      let bc := g.baseCard o
      let baseSubs := CardSubtype.ofSubtypes bc.subtypes
      let isCreaOrKind := bc.types.contains .creature || bc.types.contains .kindred
      let scopeMatchesL3 (cur : Array TextChange) (sc : ObjectScope) : Bool :=
        match sc with
        | .objects ids => ids.contains o.id
        | .creaturesControlledBy p =>
          o.isOnBattlefield && g.controlledBy o p && bc.types.contains .creature
        | .creaturesWithout kw =>
          o.isOnBattlefield && bc.types.contains .creature &&
            kw.any (fun k => !bc.keywords.contains k)
        | .permanentsOfSubtype p s =>
          o.isOnBattlefield && g.controlledBy o p &&
            ((baseSubs.map (TextChange.applySubtype cur)).contains s ||
              (bc.hasSimpleKeyword .changeling && isCreaOrKind && !s.isNoncreature))
      Id.run do
        let mut cands : Array (EffectId × Nat × ObjectScope × TextChange) := #[]
        for pos in [0:g.activeEffects.size] do
          let (eid, s) := g.activeEffects[pos]!
          match s with
          | .layered sc (.text tc) d =>
            if g.durationActive d && g.effectPhasingAllows o eid sc d then
              cands := cands.push (eid, pos, sc, tc)
          | _ => pure ()
        if cands.isEmpty then return #[]
        let needTs := cands.size >= 2
        let mut raw : Array Layer3Entry := #[]
        for (eid, pos, sc, tc) in cands do
          raw := raw.push {
            idx := raw.size
            ts := if needTs then g.effectTimestamp eid pos else (0, 0)
            scope := sc
            tc := tc
          }
        let sorted :=
          if !needTs then raw
          else raw.qsort fun a b =>
            if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
            else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
            else a.idx < b.idx
        let mut rem := sorted
        let mut cur : Array TextChange := #[]
        for _ in [0:sorted.size] do
          let applicable := rem.filter (fun e => scopeMatchesL3 cur e.scope)
          if applicable.isEmpty then break
          let dependsOn (a b : Layer3Entry) : Bool :=
            a.idx != b.idx &&
              scopeMatchesL3 cur a.scope != scopeMatchesL3 (cur.push b.tc) a.scope
          let chosen :=
            (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD applicable[0]!
          cur := cur.push chosen.tc
          rem := rem.filter (fun e => e.idx != chosen.idx)
        return cur

/-- Additional casting costs on `face` after Layer 3 text-changing effects on `o`
(CR 118.8 / 612 / 613.1c). -/
def additionalCostsFor (g : Game) (o : GameObject) (face : CardDef) :
    Array AdditionalCostSpec :=
  let tcs := g.evalLayer3 o
  if tcs.isEmpty then face.additionalCosts
  else HasTextChange.applyTextChanges tcs face.additionalCosts

/-- Additional casting costs on `face` after Layer 3 text-changing effects on
`id` when present (CR 118.8 / 612 / 613.1c). -/
def additionalCostsForId (g : Game) (id : ObjectId) (face : CardDef) :
    Array AdditionalCostSpec :=
  match g.findObject? id with
  | some o => g.additionalCostsFor o face
  | none => face.additionalCosts

/-- Mandatory non-choice single-object sacrifice additional-cost predicate on
`face` after Layer 3 text changes on `o` (CR 118.8 / 612 / 613.1c). -/
def mandatorySacrificeFilterFor? (g : Game) (o : GameObject) (face : CardDef) :
    Option ObjectPred :=
  (g.additionalCostsFor o face).findSome? fun a =>
    if a.optional then none
    else a.cost.items.findSome? fun
      | .sacrifice _ (.filter pred) => some pred
      | _ => none

/-- `mandatorySacrificeFilterFor?` keyed by `ObjectId` (CR 118.8 / 612 / 613.1c). -/
def mandatorySacrificeFilterForId? (g : Game) (id : ObjectId) (face : CardDef) :
    Option ObjectPred :=
  (g.additionalCostsForId id face).findSome? fun a =>
    if a.optional then none
    else a.cost.items.findSome? fun
      | .sacrifice _ (.filter pred) => some pred
      | _ => none

/-- Mandatory choice additional-cost branches (`"A or B"`) on `face` after
Layer 3 text changes on `o` (CR 118.8 / 601.2b / 612 / 613.1c). -/
def additionalChoiceCostFor? (g : Game) (o : GameObject) (face : CardDef) :
    Option (Array CostSpec) :=
  (g.additionalCostsFor o face).findSome? fun a =>
    if a.optional then none
    else a.cost.items.findSome? fun
      | .or choices => some choices
      | _ => none

/-- Object predicate for a spell's additional-cost sacrifice (mandatory or chosen
from an `"or pay {N}"` additional cost) after Layer 3 text changes on `o`
(CR 118.8 / 601.2b,h / 612 / 613.1c). -/
def spellSacrificeCostPredFor? (g : Game) (o : GameObject) (face : CardDef) :
    Option ObjectPred :=
  (g.mandatorySacrificeFilterFor? o face).orElse fun _ =>
    (g.additionalChoiceCostFor? o face).bind fun branches =>
      branches.findSome? fun cs =>
        cs.items.findSome? fun
          | .sacrifice _ (.filter pred) => some pred
          | _ => none

-- Layer 4: Type-changing effects (CR 613.1d / 205.3d / 613.3 / 613.7 / 613.8 / 702.73a)

private inductive L4TsSource where
  | base
  | attach (att : GameObject)
  | peer (src : GameObject)
  | emblem (src : GameObject)
  | eff (eid : EffectId) (pos : Nat)
deriving Inhabited

private inductive L4Scope where
  | effScope (sc : ObjectScope)
  | staticScope (src : GameObject) (srcCtrl : PlayerId) (cond? : Option Condition) (sc : ObjectFilter)
deriving Inhabited

private structure Layer4Entry where
  idx : Nat
  ts : Nat × Nat
  scope : L4Scope
  mod : TypeSetMod
deriving Inhabited

/-- Extended Layer 4 evaluation result: `(types, subtypes, supertypes)` plus
whether a CR 305.7 subtype-setting effect set a basic land type on this land
(which strips printed rules text before Layer 6). -/
structure Layer4Result where
  types : Array CardType
  subtypes : Array CardSubtype
  supertypes : Array Supertype
  strippedRulesTextByBasicLandSet : Bool := false
deriving Inhabited

/-- Non-battlefield Layer 4 evaluation (Layers 1, 3, and CR 604.3 / 702.73a type/subtype CDAs),
used directly by both `evalLayer4Full` and graveyard creature-card queries without circularity. -/
private def evalLayer4NonBattlefield (g : Game) (o : GameObject) : Layer4Result :=
  let pushDedup {α : Type} [BEq α] (acc elems : Array α) : Array α :=
    elems.foldl (fun a x => if a.contains x then a else a.push x) acc
  let bc := g.baseCard o
  let tcs := g.evalLayer3 o
  let rawSubs := CardSubtype.ofSubtypes bc.subtypes
  let baseSubs := if tcs.isEmpty then rawSubs else rawSubs.map (TextChange.applySubtype tcs)
  let mappedOwnL4 :=
    if isFaceDownMasked o || bc.staticAbilities.isEmpty then #[]
    else if tcs.isEmpty then bc.staticAbilities
    else bc.staticAbilities.map (TextChange.applyStaticAbility tcs)
  let (initTypes, initSubs0, initSups) :=
    mappedOwnL4.foldl (fun (ts, subs, sups) ab =>
      match ab with
      | .characteristicDefining (.setTypes tm) => tm.apply ts subs sups
      | _ => (ts, subs, sups)) (bc.types, baseSubs, bc.supertypes)
  let hasAllCreatureTypesCda :=
    !isFaceDownMasked o &&
      (bc.hasSimpleKeyword .changeling ||
        mappedOwnL4.any (fun | .characteristicDefining .allCreatureTypes => true | _ => false))
  let subs0 :=
    if hasAllCreatureTypesCda && (initTypes.contains .creature || initTypes.contains .kindred) then
      pushDedup initSubs0 CardSubtype.allCreatureSubtypes
    else initSubs0
  let subs :=
    if initTypes.contains .creature || initTypes.contains .kindred then subs0
    else subs0.filter CardSubtype.isNoncreature
  { types := initTypes, subtypes := subs, supertypes := initSups }

/-- Creature cards in `p`'s graveyard (evaluated via non-battlefield Layer 1–4 CDAs, CR 113.6). -/
def gyCreatureCards (g : Game) (p : PlayerId) : Nat :=
  (g.player p).graveyard.foldl (fun acc id =>
    match g.findObject? id with
    | some c =>
      if isDiscardableCard c && (g.evalLayer4NonBattlefield c).types.contains .creature then acc + 1
      else acc
    | none => acc) 0

/-- Whether any active Layer 4 continuous effect or battlefield/emblem static
ability sets a land's subtype exclusively to one or more basic land types
(CR 305.7, e.g. Blood Moon / Harbinger of the Seas / Spreading Seas / Song of the Dryads). -/
def hasActiveBasicLandSetEffect (g : Game) (ls? : Option LayerSummary := none) : Bool :=
  let ls := ls?.getD g.layerSummary
  let hasCopy := ls.hasCopy
  let effHas :=
    ls.hasBasicLandSet &&
      g.activeEffects.any fun (_, s) =>
        match s with
        | .layered _ (.types .set _ subs _ _ remSubs _) d =>
          let landSubs := subs.filter (fun sub => sub.kind == .land && !remSubs.contains sub)
          g.durationActive d && !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType
        | .layered _ (.abilities add _) d =>
          g.durationActive d && add.staticAbilities.any (staticIsBasicLandSet 3)
        | _ => false
  effHas ||
  g.battlefield.any (fun src =>
    !src.status.faceDown &&
      let bc := if hasCopy then g.baseCard src else src.printed
      !bc.staticAbilities.isEmpty && bc.staticAbilities.any (staticIsBasicLandSet 3)) ||
  (g.zoneObjects .command).any (fun src =>
    !src.printed.staticAbilities.isEmpty &&
      (if hasCopy then g.baseCard src else src.printed).types.isEmpty &&
      src.printed.staticAbilities.any (staticIsBasicLandSet 3))

private def cmpOpEvalL4 : CmpOp → Int → Int → Bool
  | .eq, a, b => a == b
  | .ne, a, b => a != b
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => a > b
  | .ge, a, b => a ≥ b

private def matchPlayerFilterL4 (g : Game) (srcCtrl : PlayerId) (pf : PlayerFilter)
    (cand : PlayerId) : Bool :=
  let relOk :=
    match pf.relation with
    | .you => cand == srcCtrl
    | .opponent => cand != srcCtrl && !g.areTeammates srcCtrl cand
    | .teammate => cand != srcCtrl && g.areTeammates srcCtrl cand
    | .anyPlayer => true
  if !relOk then false
  else
    match pf.pred with
    | .any => true
    | .isMonarch => (g.player cand).isMonarch
    | .isActivePlayer => cand == g.activePlayer
    | .hasDesignation .citysBlessing => (g.player cand).citysBlessing
    | .hasDesignation .enduringStory => (g.player cand).enduringStory
    | .not .isActivePlayer => cand != g.activePlayer
    | .not .isMonarch => !(g.player cand).isMonarch
    | _ => true

private partial def evalObjPredL4 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype)
    (pred : ObjectPred) : Bool :=
  let effSubs :=
    if candL4.1.contains .creature || candL4.1.contains .kindred then candL4.2.1
    else candL4.2.1.filter CardSubtype.isNoncreature
  match pred with
  | .all ps => ps.all (evalObjPredL4 g src srcCtrl cand candL4)
  | .any ps => ps.any (evalObjPredL4 g src srcCtrl cand candL4)
  | .not p => !evalObjPredL4 g src srcCtrl cand candL4 p
  | .hasType t => candL4.1.contains t
  | .hasSupertype s => candL4.2.2.contains s
  | .hasSubtype sref =>
    match sref with
    | .literal s => effSubs.contains s
    | .chosenOnSource => src.status.chosenCreatureType.any effSubs.contains
    | .fromStep _ => false
  | .hasColor cref =>
    let cols := (g.baseCard cand).colors
    match cref with
    | .literal c => cols.contains c
    | .chosenOnSource => src.status.chosenColor.any cols.contains
    | .commanderIdentity => false
    | .fromStep _ => false
  | .colorCount op n => cmpOpEvalL4 op (Int.ofNat (g.baseCard cand).colors.count) (Int.ofNat n)
  | .named nref =>
    let nm := (g.baseCard cand).name
    match nref with
    | .literal s => nm == s
    | .chosenOnSource => src.status.chosenName == some nm
  | .isToken v => cand.printed.isToken == v
  | .isFaceDown v => cand.status.faceDown == v
  | .isCopy v => cand.isCopy == v
  | .tapped v => cand.status.tapped == v
  | .phasedOut v => cand.status.phasedOut == v
  | .isKind .card => isDiscardableCard cand
  | .isKind .permanentCard => isDiscardableCard cand && candL4.1.any CardType.isPermanentType
  | .isKind .spell => cand.zone == .stack && !(g.baseCard cand).types.isEmpty
  | .hasDesignation .prepared => cand.status.prepared
  | .hasDesignation .harnessed => cand.status.harnessed
  | .hasDesignation .goaded => cand.status.goaded || cand.lkiLayer6.any (·.goaded)
  | .combatRole .attacking => cand.status.attacking || cand.lkiLayer6.any (·.attacking)
  | .combatRole .blocking => !cand.status.blocking.isEmpty
  | .counterCount k? op (.const n) =>
    let cnt :=
      match k? with
      | some k => cand.status.counterCount k
      | none => cand.status.toCounterBag.foldl (fun a (_, c) => a + c) 0
    cmpOpEvalL4 op (Int.ofNat cnt) n
  | .sameAs .this => cand.id == src.id
  | .sameAs .attachedHost => src.isOnBattlefield && src.attachedTo == some cand.id
  | .otherThan .this => cand.id != src.id
  | .otherThan .attachedHost => !(src.isOnBattlefield && src.attachedTo == some cand.id)
  | .controlledBy pf => (g.controllerOf cand).any (matchPlayerFilterL4 g srcCtrl pf)
  | .ownedBy pf => matchPlayerFilterL4 g srcCtrl pf cand.owner
  | .attachedTo .this => cand.attachedTo == some src.id
  | .hasAttachment f =>
    g.battlefield.any fun att =>
      att.attachedTo == some cand.id &&
        (let ownerOk :=
           match f.zones.owner with
           | .any => true
           | .matching pf => matchPlayerFilterL4 g srcCtrl pf att.owner
           | .ofPlayer .you => att.owner == srcCtrl
           | _ => true
         ownerOk &&
           let attBc := g.baseCard att
           let attL4 := (attBc.types, CardSubtype.ofSubtypes attBc.subtypes, attBc.supertypes)
           evalObjPredL4 g src srcCtrl att attL4 f.pred)
  | _ => false

private partial def evalCondL4 (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (o : GameObject) (cur : Array CardType × Array CardSubtype × Array Supertype)
    (cond : Condition) : Bool :=
  match cond with
  | .not c => !evalCondL4 g src srcCtrl o cur c
  | .all cs => cs.all (evalCondL4 g src srcCtrl o cur)
  | .any cs => cs.any (evalCondL4 g src srcCtrl o cur)
  | .isYourTurn => g.isOnActiveTeam srcCtrl
  | .isNight => g.isNight
  | .duringStep st => g.step == st
  | .duringPhase ph => g.step.phase == ph
  | .cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.all #[.isCard, .hasType .creature]))) (.const min)
  | .cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.all #[.hasType .creature, .isCard]))) (.const min) =>
    decide (g.gyCreatureCards srcCtrl >= min.toNat)
  | .cmp op (.counterCount k? .this) (.const n) =>
    let cnt :=
      match k? with
      | some k => src.status.counterCount k
      | none => src.status.toCounterBag.foldl (fun a (_, c) => a + c) 0
    cmpOpEvalL4 op (Int.ofNat cnt) n
  | .playerPred .you (.hasDesignation .citysBlessing) => (g.player srcCtrl).citysBlessing
  | .playerPred .you (.hasDesignation .enduringStory) => (g.player srcCtrl).enduringStory
  | .playerPred .you .isMonarch => (g.player srcCtrl).isMonarch
  | .playerPred .you .isActivePlayer => g.activePlayer == srcCtrl
  | .exists (.inZones zs pred) =>
    if !zs.zones.isEmpty && !zs.zones.contains .battlefield then false
    else
      g.battlefield.any fun x =>
        let ownerOk :=
          match zs.owner with
          | .any => true
          | .matching pf => matchPlayerFilterL4 g srcCtrl pf x.owner
          | .ofPlayer .you => x.owner == srcCtrl
          | _ => true
        if !ownerOk then false
        else
          let xL4 :=
            if x.id == o.id then cur
            else
              let xBc := g.baseCard x
              (xBc.types, CardSubtype.ofSubtypes xBc.subtypes, xBc.supertypes)
          evalObjPredL4 g src srcCtrl x xL4 pred
  | _ => false

/-- Unified Layer 4 evaluation of `(types, subtypes, supertypes)` plus CR 305.7
basic-land-type stripping on `o` in CR 613.7 timestamp order with CR 613.8
dependency ordering, applying changeling first per CR 613.3 / 702.73a and
enforcing CR 205.3d subtype correlation. -/
def evalLayer4Full (g : Game) (o : GameObject) (ls? : Option LayerSummary := none) : Layer4Result :=
  let pushDedup {α : Type} [BEq α] (acc elems : Array α) : Array α :=
    elems.foldl (fun a x => if a.contains x then a else a.push x) acc
  if o.isLkiSnapshot then
    let bc := o.printed
    { types := bc.types, subtypes := CardSubtype.ofSubtypes bc.subtypes, supertypes := bc.supertypes }
  else if !o.isOnBattlefield then
    g.evalLayer4NonBattlefield o
  else
    let ls := ls?.getD g.layerSummary
    let hasCopy := ls.hasCopy
    let bc := if hasCopy || o.status.faceDown then g.baseCard o else o.printed
    let oTcs := if ls.hasText then g.evalLayer3 o else #[]
    let effectiveSubs (ts : Array CardType) (subs : Array CardSubtype) : Array CardSubtype :=
      if ts.contains .creature || ts.contains .kindred then subs
      else subs.filter CardSubtype.isNoncreature
    let initTypes0 :=
      if o.status.faceDown || bc.hasProtectionFromChosenCardType then bc.types
      else
        match o.status.chosenCardType with
        | some t => if bc.types.contains t then bc.types else bc.types.push t
        | none => bc.types
    let rawSubs := CardSubtype.ofSubtypes bc.subtypes
    let textSubs := if oTcs.isEmpty then rawSubs else rawSubs.map (TextChange.applySubtype oTcs)
    let mappedOwnL4 :=
      if o.status.faceDown || bc.staticAbilities.isEmpty then #[]
      else if oTcs.isEmpty then bc.staticAbilities
      else bc.staticAbilities.map (TextChange.applyStaticAbility oTcs)
    -- CR 613.3 / 702.73a: Changeling and type/subtype CDAs apply first in Layer 4 before non-CDA effects.
    let (initTypes, initSubs0, initSups) :=
      mappedOwnL4.foldl (fun (ts, subs, sups) ab =>
        match ab with
        | .characteristicDefining (.setTypes tm) => tm.apply ts subs sups
        | _ => (ts, subs, sups)) (initTypes0, textSubs, bc.supertypes)
    let hasAllCreatureTypesCda :=
      bc.hasSimpleKeyword .changeling ||
        mappedOwnL4.any (fun | .characteristicDefining .allCreatureTypes => true | _ => false)
    let initSubs :=
      if hasAllCreatureTypesCda && (initTypes.contains .creature || initTypes.contains .kindred) then
        pushDedup initSubs0 CardSubtype.allCreatureSubtypes
      else initSubs0
    Id.run do
      let mut pending : Array (L4TsSource × Layer4Entry) := #[]
      let collectSource (accIn : Array (L4TsSource × Layer4Entry)) (src : GameObject)
          (isBf isEmb : Bool) : Array (L4TsSource × Layer4Entry) := Id.run do
        let mut acc := accIn
        let srcBc := if isEmb then src.printed else (if hasCopy then g.baseCard src else src.printed)
        if !srcBc.staticAbilities.isEmpty then
          let hasL4Mod := srcBc.staticAbilities.any fun
            | .continuous _ _ mod =>
              modAnyLeaf (fun | .modifyTypes _ | .addAllCreatureTypes => true | _ => false) mod
            | _ => false
          if hasL4Mod then
            let srcTcs :=
              if isEmb || !ls.hasText then #[]
              else if src.id == o.id then oTcs
              else g.evalLayer3 src
            let srcCtrl := (g.controllerOf src).getD src.owner
            for ab0 in srcBc.staticAbilities do
              let ab := if srcTcs.isEmpty then ab0 else TextChange.applyStaticAbility srcTcs ab0
              match ab with
              | .continuous cond? sc mod =>
                let mayApply :=
                  if StaticAbility.isScopeSelf sc then src.id == o.id
                  else if StaticAbility.isAttachedHostScope sc then
                    isBf && src.attachedTo == some o.id
                  else
                    sc.zones.zones.isEmpty || sc.zones.zones.contains .battlefield
                if mayApply then
                  let tsSrc : L4TsSource :=
                    if src.id == o.id && StaticAbility.isScopeSelf sc then .base
                    else if isBf && src.attachedTo == some o.id && StaticAbility.isAttachedHostScope sc then
                      .attach src
                    else if isEmb then .emblem src
                    else .peer src
                  for m in mod.flatten do
                    match m with
                    | .modifyTypes tm =>
                      acc := acc.push (tsSrc, {
                        idx := acc.size, ts := (0, 0)
                        scope := .staticScope src srcCtrl cond? sc
                        mod := tm
                      })
                    | .addAllCreatureTypes =>
                      acc := acc.push (tsSrc, {
                        idx := acc.size, ts := (0, 0)
                        scope := .staticScope src srcCtrl cond? sc
                        mod := { mode := .addDedup, subtypes := CardSubtype.allCreatureSubtypes }
                      })
                    | _ => pure ()
              | _ => pure ()
        return acc
      -- 1. Self, attached Aura (including conditional), peer-permanent, and command-zone emblem
      -- Layer 4 static abilities (CR 114.4 / 613.1d / 613.7 / 613.8).
      for src in g.battlefield do
        if !src.status.faceDown then
          pending := collectSource pending src true false
      for src in g.zoneObjects .command do
        if !src.printed.staticAbilities.isEmpty &&
            (if hasCopy then g.baseCard src else src.printed).types.isEmpty then
          pending := collectSource pending src false true
      -- 2. Active `.layered sc (.types ...)` continuous effects.
      if ls.hasType then
        for pos in [0:g.activeEffects.size] do
          let (eid, s) := g.activeEffects[pos]!
          match s with
          | .layered sc (.types mode ts subs sups remTs remSubs remSups) d =>
            if g.durationActive d && g.effectPhasingAllows o eid sc d then
              pending := pending.push (.eff eid pos, {
                idx := pending.size, ts := (0, 0), scope := .effScope sc
                mod := {
                  mode := mode, types := ts, subtypes := subs, supertypes := sups
                  removeTypes := remTs, removeSubtypes := remSubs, removeSupertypes := remSups
                }
              })
          | _ => pure ()
      if pending.isEmpty then
        return { types := initTypes, subtypes := effectiveSubs initTypes initSubs, supertypes := initSups }
      let scopeMatchesL4 (cur : Array CardType × Array CardSubtype × Array Supertype)
          (sc : L4Scope) : Bool :=
        match sc with
        | .effScope (.objects ids) => ids.contains o.id
        | .effScope (.creaturesControlledBy p) => g.controlledBy o p && cur.1.contains .creature
        | .effScope (.creaturesWithout kw) =>
          cur.1.contains .creature && kw.any (fun k => !bc.keywords.contains k)
        | .effScope (.permanentsOfSubtype p s) =>
          g.controlledBy o p && (effectiveSubs cur.1 cur.2.1).contains s
        | .staticScope src srcCtrl cond? flt =>
          let zoneOk := flt.zones.zones.isEmpty || flt.zones.zones.contains .battlefield
          let ownerOk :=
            match flt.zones.owner with
            | .any => true
            | .matching pf => matchPlayerFilterL4 g srcCtrl pf o.owner
            | .ofPlayer .you => o.owner == srcCtrl
            | _ => true
          zoneOk && ownerOk &&
            evalObjPredL4 g src srcCtrl o cur flt.pred &&
            cond?.all (evalCondL4 g src srcCtrl o cur)
      let applyStep (cur : Array CardType × Array CardSubtype × Array Supertype)
          (e : Layer4Entry) : Array CardType × Array CardSubtype × Array Supertype :=
        e.mod.apply cur.1 cur.2.1 cur.2.2
      let needTs := pending.size >= 2
      let sorted : Array Layer4Entry :=
        if !needTs then
          pending.map Prod.snd
        else
          let raw := pending.map fun (src, e) =>
            let ts :=
              match src with
              | .base => (g.baseCardWithTs o).2
              | .attach att => maxTs (g.attachmentTimestamp att o.id) (g.baseCardWithTs att).2
              | .peer p => (g.baseCardWithTs p).2
              | .emblem emb => g.objectEntryTimestamp emb
              | .eff eid pos => g.effectTimestamp eid pos
            { e with ts := ts }
          raw.qsort fun a b =>
            if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
            else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
            else a.idx < b.idx
      let mut rem := sorted
      let mut cur := (initTypes, initSubs, initSups)
      let mut stripped := false
      for _ in [0:sorted.size] do
        let applicable := rem.filter (fun e => scopeMatchesL4 cur e.scope)
        if applicable.isEmpty then break
        let dependsOn (a b : Layer4Entry) : Bool :=
          a.idx != b.idx &&
            scopeMatchesL4 cur a.scope != scopeMatchesL4 (applyStep cur b) a.scope
        let chosen :=
          (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD applicable[0]!
        let next := applyStep cur chosen
        -- CR 305.7 / 613.7: Setting a land's subtype exclusively to one or more
        -- basic land types without preserving existing types/abilities strips
        -- printed rules text. Derive this from the latest Layer 4 effect
        -- determining the land subtypes, clearing it if a later effect removes
        -- the land type, overwrites land subtypes with non-basic/mixed subtypes,
        -- or removes all basic land types.
        if !next.1.contains .land then
          stripped := false
        else if chosen.mod.mode == .set && !chosen.mod.subtypes.isEmpty then
          let setLandSubs :=
            chosen.mod.subtypes.filter (fun s =>
              s.kind == .land && !chosen.mod.removeSubtypes.contains s)
          stripped := !setLandSubs.isEmpty && setLandSubs.all CardSubtype.isBasicLandType
        else if stripped && !next.2.1.any CardSubtype.isBasicLandType then
          stripped := false
        cur := next
        rem := rem.filter (fun e => e.idx != chosen.idx)
      return {
        types := cur.1
        subtypes := effectiveSubs cur.1 cur.2.1
        supertypes := cur.2.2
        strippedRulesTextByBasicLandSet := stripped
      }

/-- Unified Layer 4 evaluation of `(types, subtypes, supertypes)` on `o` in
CR 613.7 timestamp order with CR 613.8 dependency ordering, applying changeling
first per CR 613.3 / 702.73a and enforcing CR 205.3d subtype correlation. -/
def evalLayer4 (g : Game) (o : GameObject) : Array CardType × Array CardSubtype × Array Supertype :=
  let r := g.evalLayer4Full o
  (r.types, r.subtypes, r.supertypes)

/-- Fast pre-check for `types`/`supertypes`/`hasSubtype`: true when any self,
attached Aura (including conditional), peer battlefield permanent, or command-zone
emblem carries a Layer 4 static ability matching `modPred`. -/
private def hasAnyL4StaticMatching (g : Game) (o : GameObject)
    (modPred : ContinuousModification → Bool) (hasCopy : Bool := g.layerSummary.hasCopy) : Bool :=
  g.battlefield.any (fun src =>
    !src.status.faceDown &&
      let bc := if hasCopy then g.baseCard src else src.printed
      !bc.staticAbilities.isEmpty &&
        bc.staticAbilities.any fun
          | .characteristicDefining (.setTypes tm) =>
            src.id == o.id && modPred (.modifyTypes tm)
          | .characteristicDefining .allCreatureTypes =>
            src.id == o.id && modPred .addAllCreatureTypes
          | .continuous _ sc mod =>
            modPred mod &&
              (if StaticAbility.isScopeSelf sc then src.id == o.id
               else if StaticAbility.isAttachedHostScope sc then src.attachedTo == some o.id
               else sc.zones.zones.isEmpty || sc.zones.zones.contains .battlefield)
          | _ => false) ||
  (g.zoneObjects .command).any (fun src =>
    !src.printed.staticAbilities.isEmpty &&
      (if hasCopy then g.baseCard src else src.printed).types.isEmpty &&
      src.printed.staticAbilities.any fun
        | .continuous _ sc mod =>
          modPred mod && (sc.zones.zones.isEmpty || sc.zones.zones.contains .battlefield)
        | _ => false)

/-- Evaluated card types of `o` after Layer 4 type-changing effects (CR 613.1d / 604.3). -/
def types (g : Game) (o : GameObject) : Array CardType :=
  if o.isLkiSnapshot then o.printed.types
  else if !o.isOnBattlefield then
    let bc := g.baseCard o
    let hasTypeCda :=
      !isFaceDownMasked o &&
        bc.staticAbilities.any fun
          | .characteristicDefining (.setTypes tm) => !tm.types.isEmpty || !tm.removeTypes.isEmpty
          | _ => false
    if hasTypeCda then (g.evalLayer4 o).1 else bc.types
  else
    let ls := g.layerSummary
    let hasTypesEff := ls.hasType && g.activeEffects.any fun (_, s) =>
      match s with
      | .layered _ (.types ..) d => g.durationActive d
      | _ => false
    if hasTypesEff then (g.evalLayer4Full o (some ls)).types
    else
      let modChangesTypes (mod : ContinuousModification) : Bool :=
        mod.flatten.any fun
          | .modifyTypes tm => !tm.types.isEmpty || !tm.removeTypes.isEmpty
          | _ => false
      if !g.hasAnyL4StaticMatching o modChangesTypes ls.hasCopy then
        let bc := if ls.hasCopy || o.status.faceDown then g.baseCard o else o.printed
        if o.status.faceDown || bc.hasProtectionFromChosenCardType then bc.types
        else
          match o.status.chosenCardType with
          | some t => if bc.types.contains t then bc.types else bc.types.push t
          | none => bc.types
      else
        (g.evalLayer4Full o (some ls)).types

def hasType (g : Game) (o : GameObject) (t : CardType) : Bool :=
  (g.types o).contains t

def isCreature (g : Game) (o : GameObject) : Bool :=
  g.hasType o .creature

def isArtifact (g : Game) (o : GameObject) : Bool :=
  g.hasType o .artifact

def isLand (g : Game) (o : GameObject) : Bool :=
  g.hasType o .land

def isEnchantment (g : Game) (o : GameObject) : Bool :=
  g.hasType o .enchantment

def isPlaneswalker (g : Game) (o : GameObject) : Bool :=
  g.hasType o .planeswalker

def isBattle (g : Game) (o : GameObject) : Bool :=
  g.hasType o .battle

def isInstant (g : Game) (o : GameObject) : Bool :=
  g.hasType o .instant

def isSorcery (g : Game) (o : GameObject) : Bool :=
  g.hasType o .sorcery

def isInstantOrSorcery (g : Game) (o : GameObject) : Bool :=
  g.isInstant o || g.isSorcery o

def isPermanentCard (g : Game) (o : GameObject) : Bool :=
  (g.types o).any CardType.isPermanentType

/-- Evaluated supertypes of `o` after Layer 4 type-changing effects (CR 613.1d / 604.3). -/
def supertypes (g : Game) (o : GameObject) : Array Supertype :=
  if o.isLkiSnapshot then o.printed.supertypes
  else if !o.isOnBattlefield then
    let bc := g.baseCard o
    let hasSupCda :=
      !isFaceDownMasked o &&
        bc.staticAbilities.any fun
          | .characteristicDefining (.setTypes tm) => !tm.supertypes.isEmpty || !tm.removeSupertypes.isEmpty
          | _ => false
    if hasSupCda then (g.evalLayer4 o).2.2 else bc.supertypes
  else
    let ls := g.layerSummary
    let hasTypesEff := ls.hasType && g.activeEffects.any fun (_, s) =>
      match s with
      | .layered _ (.types ..) d => g.durationActive d
      | _ => false
    if hasTypesEff then (g.evalLayer4Full o (some ls)).supertypes
    else
      let modChangesSups (mod : ContinuousModification) : Bool :=
        mod.flatten.any fun
          | .modifyTypes tm => !tm.supertypes.isEmpty || !tm.removeSupertypes.isEmpty
          | _ => false
      if !g.hasAnyL4StaticMatching o modChangesSups ls.hasCopy then
        (if ls.hasCopy || o.status.faceDown then g.baseCard o else o.printed).supertypes
      else (g.evalLayer4Full o (some ls)).supertypes

def hasSupertype (g : Game) (o : GameObject) (st : Supertype) : Bool :=
  (g.supertypes o).contains st

def isLegendary (g : Game) (o : GameObject) : Bool :=
  g.hasSupertype o .legendary

@[inline] def treatedAsLegendary (g : Game) (o : GameObject) : Bool :=
  g.isLegendary o

/-- Evaluated subtypes of `o` after Layer 4 type-changing effects (CR 613.1d). -/
def subtypes (g : Game) (o : GameObject) : Array CardSubtype :=
  (g.evalLayer4 o).2.1

@[inline] def currentSubtypes (g : Game) (o : GameObject) : Array CardSubtype :=
  g.subtypes o

/-- Whether `o` currently has subtype `s` after Layer 4 (CR 205.3d / 604.3 / 613.1d / 702.73a). -/
def hasSubtype (g : Game) (o : GameObject) (s : CardSubtype) : Bool :=
  if o.isLkiSnapshot then (g.subtypes o).contains s
  else
    let ls := g.layerSummary
    let bc := if ls.hasCopy || isFaceDownMasked o then g.baseCard o else o.printed
    if !o.isOnBattlefield then
      let hasSubCda :=
        !isFaceDownMasked o &&
          bc.staticAbilities.any fun
            | .characteristicDefining .allCreatureTypes => true
            | .characteristicDefining (.setTypes tm) => !tm.subtypes.isEmpty
            | _ => false
      if bc.subtypes.isEmpty && !bc.hasSimpleKeyword .changeling && !hasSubCda then false
      else (g.subtypes o).contains s
    else
      let modChangesSubs (mod : ContinuousModification) : Bool :=
        mod.flatten.any fun
          | .addAllCreatureTypes => true
          | .modifyTypes tm => !tm.subtypes.isEmpty || !tm.removeSubtypes.isEmpty
          | _ => false
      if bc.subtypes.isEmpty && !bc.hasSimpleKeyword .changeling &&
          !(ls.hasType && g.activeEffects.any (fun (_, sp) =>
            match sp with | .layered _ (.types ..) d => g.durationActive d | _ => false)) &&
          !g.hasAnyL4StaticMatching o modChangesSubs ls.hasCopy then
        false
      else
        (g.evalLayer4Full o (some ls)).subtypes.contains s

def cantAttackJace (g : Game) (attacker : PlayerId) (pw : GameObject) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q (.cantAttackJaces jaceCtrl) d =>
      q == attacker && g.durationActive d && g.controlledBy pw jaceCtrl && g.hasSubtype pw .jace
    | _ => false

def isAura (g : Game) (o : GameObject) : Bool :=
  g.isEnchantment o && g.hasSubtype o .aura

def isEquipment (g : Game) (o : GameObject) : Bool :=
  g.isArtifact o && g.hasSubtype o .equipment

def isBasicLand (g : Game) (o : GameObject) : Bool :=
  g.hasSupertype o .basic && g.isLand o

/-- True when `p` controls a basic land after Layer 4 (CR 205.4c / 305.8 / 613.1d). -/
def controlsBasicLand (g : Game) (p : PlayerId) : Bool :=
  (g.permanentsOf p).any (g.isBasicLand ·)

/-- Evaluated type line of `o` after Layer 4 type-changing effects (CR 205.1a / 613.1d). -/
def typeLine (g : Game) (o : GameObject) : String :=
  let l4 := g.evalLayer4Full o
  formatTypeLine l4.supertypes l4.types (l4.subtypes.map CardSubtype.englishName)

/-- Creatures `p` currently controls (evaluated after Layer 4, CR 613.1d). -/
def creaturesControlledBy (g : Game) (p : PlayerId) : Array GameObject :=
  (g.permanentsOf p).filter (g.isCreature ·)

/-- Cards of `subtype` in `p`'s graveyard (evaluated via Layer 4, CR 113.6 / 702.73a). -/
def graveyardCardsOfSubtype (g : Game) (p : PlayerId) (subtype : CardSubtype) :
    Array GameObject :=
  (g.player p).graveyard.filterMap (fun id =>
    match g.findObject? id with
    | some card => if isDiscardableCard card && g.hasSubtype card subtype then some card else none
    | none => none)

/-- Equipment attached to `o` after Layer 4 (CR 301.5 / 613.1d). -/
def attachedEquipmentCount (g : Game) (o : GameObject) : Nat :=
  g.battlefield.filter (fun eq =>
    g.isEquipment eq && eq.attachedTo == some o.id) |>.size

-- Layer 5: Base color + CR 604.3 color CDA evaluation (CR 202.2 / 305.7 / 613.1e / 613.3 / 708.2a)

def baseColorsL5 (g : Game) (o : GameObject) : ColorSet :=
  if o.isLkiSnapshot then o.printed.colors
  else if isFaceDownMasked o then ColorSet.empty
  else
    let bc := g.baseCard o
    let hasColorCda := bc.staticAbilities.any fun
      | .characteristicDefining (.setColors _) => true
      | _ => false
    if !hasColorCda then bc.colors
    else
      let strippedByL4 :=
        o.isOnBattlefield && (g.evalLayer4Full o).strippedRulesTextByBasicLandSet
      if strippedByL4 then bc.colors
      else
        let oTcs := g.evalLayer3 o
        let mappedOwnL5 :=
          if oTcs.isEmpty then bc.staticAbilities
          else bc.staticAbilities.map (TextChange.applyStaticAbility oTcs)
        -- CR 604.3 / 613.1e / 613.3: Color-defining CDAs function in all zones and apply first in Layer 5.
        mappedOwnL5.foldl (fun cols ab =>
          match ab with
          | .characteristicDefining (.setColors cs) => cs
          | _ => cols) bc.colors

/-- The stack entry for `objectId`, if that object is on the stack. -/
def stackEntry? (g : Game) (objectId : ObjectId) : Option StackEntry :=
  g.stack.find? (fun e => e.objectId == objectId)

/-- Whether `p` currently has an enduring story. -/
def hasEnduringStory (g : Game) (p : PlayerId) : Bool :=
  (g.player p).enduringStory

/-- A permanent counts once toward Storied even if it is legendary, an
artifact, and a Saga. -/
def countsTowardStoried (g : Game) (o : GameObject) : Bool :=
  o.isOnBattlefield &&
    (g.isLegendary o || g.isArtifact o || g.hasSubtype o .saga)

/-- Number of legendary, Saga, and/or artifact permanents `p` controls. -/
def storiedPermanentCount (g : Game) (p : PlayerId) : Nat :=
  (g.permanentsOf p).filter (g.countsTowardStoried) |>.size

/-- Whether `p` currently has the city's blessing. -/
def hasCitysBlessing (g : Game) (p : PlayerId) : Bool :=
  (g.player p).citysBlessing

/-- Number of permanents `p` currently controls (phased-out objects do not
count). -/
def permanentCount (g : Game) (p : PlayerId) : Nat :=
  (g.permanentsOf p).size

/-- All battlefield permanents attached to `id` (Equipment, Auras, etc.),
including phased-out attachments. -/
def attachmentsOfId (g : Game) (id : ObjectId) : Array GameObject :=
  (g.zoneObjects .battlefield).filter (fun o => o.attachedTo == some id)

/-- All battlefield permanents attached to `o` (Equipment, Auras, etc.),
including phased-out attachments. -/
def attachmentsOf (g : Game) (o : GameObject) : Array GameObject :=
  g.attachmentsOfId o.id

/-- The `EventCause` recorded on the most recent zone-change event that moved
an object into `id`. Used to thread a one-shot instruction's `EffectId` across
multi-step library reveal / exile / bottom-of-library effects and linked-exile
returns (CR 610.3). -/
def lastMoveCauseOf? (g : Game) (id : ObjectId) : Option EventCause :=
  g.events.findSomeRev? fun e =>
    match e.change with
    | .rules (.zone (.moved _ after ..)) =>
      if after.id == some id then e.cause? else none
    | _ => none

/-- Cards `p` has drawn this turn. Opening hands are not recorded. -/
def loggedDraws (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.draws g.events g.turnNumber p lo hi

/-- Life `p` has gained this turn. -/
def loggedLifeGained (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.lifeGained g.events g.turnNumber p lo hi

/-- Creatures that have died this turn. -/
def loggedCreatureDeaths (g : Game) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.creatureDeaths g.events g.turnNumber lo hi

/-- Spells `p` has cast this turn. -/
def loggedSpellsCast (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.spellsCast g.events g.turnNumber p lo hi

/-- Creature spells `p` has cast this turn. -/
def loggedCreatureSpells (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.creatureSpells g.events g.turnNumber p lo hi

/-- Noncreature spells `p` has cast this turn. -/
def loggedNoncreatureSpells (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.noncreatureSpells g.events g.turnNumber p lo hi

/-- `p` has scried at least one card this turn. Scry 0 does not count. -/
def loggedScried (g : Game) (p : PlayerId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.scried g.events g.turnNumber p lo hi

/-- `p` has surveilled this turn. Surveil 0 does not count. -/
def loggedSurveilled (g : Game) (p : PlayerId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.surveilled g.events g.turnNumber p lo hi

/-- An artifact has entered under `p`'s control this turn. -/
def loggedArtifactEntered (g : Game) (p : PlayerId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.artifactEntered g.events g.turnNumber p lo hi

/-- `p` has activated a loyalty ability this turn. -/
def loggedActivatedLoyalty (g : Game) (p : PlayerId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.activatedLoyalty g.events g.turnNumber p lo hi

/-- `p` was dealt noncombat damage this turn. -/
def loggedNoncombatDamage (g : Game) (p : PlayerId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.dealtNoncombat g.events g.turnNumber p lo hi

/-- `id` entered the battlefield this turn. -/
def loggedEntered (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.objectEntered g.events g.turnNumber id lo hi

/-- Equip abilities `p` has completed this turn. -/
def loggedEquipActivations (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.equipActivations g.events g.turnNumber p lo hi

/-- Mana values of spells `p` has cast this turn, oldest first. -/
def loggedCastManaValues (g : Game) (p : PlayerId) : Array Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.castManaValues g.events g.turnNumber p lo hi

/-- Cards `p` has discarded this turn. -/
def loggedDiscards (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.discards g.events g.turnNumber p lo hi

/-- Resolutions `p`'s counting ability has recorded this turn (optionally scoped to `sourceId` / `ability`). -/
def loggedResolutions (g : Game) (p : PlayerId)
    (sourceId : Option ObjectId := none) (ability : Option TriggeredAbility := none) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.resolutions g.events g.turnNumber p sourceId ability lo hi

/-- `ab` on `sourceId` has triggered this turn (CR 603.2h). -/
def loggedTriggeredThisTurn (g : Game) (sourceId : ObjectId) (ab : TriggeredAbility) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.abilityTriggeredThisTurn g.events g.turnNumber sourceId ab lo hi

/-- An ability on `sourceId` has triggered this turn (CR 603.2h). -/
def loggedSourceTriggeredThisTurn (g : Game) (sourceId : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.sourceTriggeredThisTurn g.events g.turnNumber sourceId lo hi

/-- Lands `p` has played this turn. -/
def loggedLandsPlayed (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.landsPlayed g.events g.turnNumber p lo hi

/-- Graveyard id of the most recent attacking creature that died. -/
def loggedLastDiedAttacker (g : Game) : Option ObjectId :=
  GameEvent.lastDiedAttacker g.events

/-- Permanent that most recently became tapped. -/
def loggedLastBecameTapped (g : Game) : Option ObjectId :=
  GameEvent.lastBecameTapped g.events

/-- Player most recently dealt combat damage. -/
def loggedLastCombatDamagePlayer (g : Game) : Option PlayerId :=
  GameEvent.lastCombatDamagePlayer g.events

/-- The Sensational She-Hulk has dealt damage this turn. -/
def loggedSheHulkDealtDamage (g : Game) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.sheHulkDealtDamageThisTurn g.events g.turnNumber lo hi

/-- True when `id` has been dealt a positive amount of damage by a source with
deathtouch since the last time state-based actions were checked (CR 704.5h). -/
def deathtouchDealtSinceLastSba (g : Game) (id : ObjectId) : Bool := Id.run do
  let mut i := g.events.size
  while i > 0 do
    i := i - 1
    match g.events[i]!.change with
    | .engine .sbaChecked => return false
    | .rules (.damage (.dealt pkts)) =>
      if pkts.any (fun pkt =>
          pkt.amount > 0 && pkt.source.hasDeathtouch &&
            match pkt.recipient with
            | .permanent c => c.id == some id
            | _ => false) then
        return true
    | _ => pure ()
  return false

/-- How many times an activated ability of `id` has been activated this turn (CR 602.5b). -/
def activationsThisTurn (g : Game) (id : ObjectId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.foldTurnRange g.events g.turnNumber 0 (fun n e =>
    match e.change with
    | .rules (.cast (.abilityActivated _ src _ _)) =>
      if src.id == some id then n + 1 else n
    | _ => n) lo hi

/-- Count how many leading `(PlayerId, α)` or `PlayerId` entries in `queued`
belong to the remaining seats of the currently in-progress shared extra turn
(`seatsExtra && !seats.isEmpty`), matched as an ordered subsequence of
`g.teamMembers seats[0]!` strictly after `seats.back!` (CR 500.7 / 805.8 / 810.2). -/
def countInProgressSharedExtraSeats (g : Game) (seats : Array PlayerId) (seatsExtra : Bool)
    (queued : Array PlayerId) : Nat :=
  if !seatsExtra || seats.isEmpty then 0
  else Id.run do
    let curTeam := g.teamMembers seats[0]!
    let lastSeat := seats.back!
    let mut remIdx : Nat :=
      match curTeam.findIdx? (· == lastSeat) with
      | some k => k + 1
      | none => curTeam.size
    let mut cnt : Nat := 0
    for q in queued do
      match (curTeam.extract remIdx curTeam.size).findIdx? (· == q) with
      | some rel =>
        remIdx := remIdx + rel + 1
        cnt := cnt + 1
      | none =>
        return cnt
    return cnt

/-- Indices of activated abilities of `id` activated this turn (CR 602.5b). -/
def abilitiesActivatedThisTurn (g : Game) (id : ObjectId) : Array Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.foldTurnRange g.events g.turnNumber #[] (fun acc e =>
    match e.change with
    | .rules (.cast (.abilityActivated _ src _ (.nonMana _ _ _ _ (some idx) _)))
    | .rules (.cast (.abilityActivated _ src _ (.mana (some idx) ..))) =>
      if src.id == some id then acc.push idx else acc
    | _ => acc) lo hi

/-- How many times ability `idx` of `id` was activated this turn (CR 602.5b / 702.142a).
When `isBoast` is true, also counts legacy boast events that did not record `abilityIdx`. -/
def abilityActivationsThisTurn (g : Game) (id : ObjectId) (idx : Nat)
    (isBoast : Bool := false) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.foldTurnRange g.events g.turnNumber 0 (fun n e =>
    match e.change with
    | .rules (.cast (.abilityActivated _ src _ kind)) =>
      if src.id != some id then n
      else
        match kind.abilityIdx? with
        | some k => if k == idx then n + 1 else n
        | none =>
          if isBoast then
            match kind with
            | .nonMana _ _ _ true _ _ => n + 1
            | _ => n
          else n
    | _ => n) lo hi

/-- How many times ability `idx` of `id` has been activated since `id` entered
the battlefield (CR 702.177a Exhaust / CR 702.193a Power-up).
When `isPowerUp` / `isExhaust` is true, also counts legacy events without `abilityIdx`. -/
def abilityActivationsSinceEntered (g : Game) (id : ObjectId) (idx : Nat)
    (isPowerUp : Bool := false) (isExhaust : Bool := false) : Nat :=
  g.events.foldl (fun n e =>
    match e.change with
    | .rules (.zone (.moved _ after _ .battlefield ..)) =>
      if after.id == some id then 0 else n
    | .rules (.zone (.created obj _)) =>
      if obj.zone == .battlefield && obj.id == some id then 0 else n
    | .rules (.cast (.abilityActivated _ src _ kind)) =>
      if src.id != some id then n
      else
        match kind.abilityIdx? with
        | some k => if k == idx then n + 1 else n
        | none =>
          match kind with
          | .nonMana _ _ pu _ _ ex =>
            if (isPowerUp && pu) || (isExhaust && ex) then n + 1 else n
          | .mana _ pu ex =>
            if (isPowerUp && pu) || (isExhaust && ex) then n + 1 else n
    | _ => n) 0

/-- True when a loyalty ability of `id` was activated this turn (CR 606.3). -/
def loyaltyActivatedThisTurn (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.cast (.abilityActivated _ src _ (.nonMana (some _) ..))) =>
      src.id == some id
    | _ => false) lo hi

/-- True when a boast ability of `id` was activated this turn (CR 702.142a). -/
def boastUsedThisTurn (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.cast (.abilityActivated _ src _ (.nonMana _ _ _ true ..))) =>
      src.id == some id
    | _ => false) lo hi

/-- How many times a power-up ability of `id` has been activated since `id` entered (CR 702.193). -/
def powerUpActivations (g : Game) (id : ObjectId) : Nat :=
  g.events.foldl (fun n e =>
    match e.change with
    | .rules (.zone (.moved _ after _ .battlefield ..)) =>
      if after.id == some id then 0 else n
    | .rules (.zone (.created obj _)) =>
      if obj.zone == .battlefield && obj.id == some id then 0 else n
    | .rules (.cast (.abilityActivated _ src _ (.nonMana _ _ true ..)))
    | .rules (.cast (.abilityActivated _ src _ (.mana _ true _))) =>
      if src.id == some id then n + 1 else n
    | _ => n) 0

/-- True when a power-up ability of `id` has been activated since `id` entered (CR 702.193). -/
def powerUpUsed (g : Game) (id : ObjectId) : Bool :=
  g.powerUpActivations id > 0

/-- True when an exhaust ability of `id` has been activated since `id` entered (CR 702.177). -/
def exhaustUsed (g : Game) (id : ObjectId) : Bool :=
  g.events.foldl (fun used e =>
    match e.change with
    | .rules (.zone (.moved _ after _ .battlefield ..)) =>
      if after.id == some id then false else used
    | .rules (.zone (.created obj _)) =>
      if obj.zone == .battlefield && obj.id == some id then false else used
    | .rules (.cast (.abilityActivated _ src _ (.nonMana _ _ _ _ _ true)))
    | .rules (.cast (.abilityActivated _ src _ (.mana _ _ true))) =>
      used || src.id == some id
    | _ => used) false

/-- True when `id` was declared as an attacker this turn (CR 508.1k / 702.142a). -/
def declaredAsAttackerThisTurn (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.combat (.attackersDeclared _ decls)) =>
      decls.any (fun (attacker, _) => attacker.id == some id)
    | _ => false) lo hi

/-- True when `id` became tapped this turn (CR 701.26a). -/
def becameTappedThisTurn (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.permanent (.tapped obj _)) => obj.id == some id
    | _ => false) lo hi

/-- True when a +1/+1 counter was put on `id` this turn (CR 122.1 / 122.6). -/
def gotPlusOneThisTurn (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    e.countersPutInEvent.any (fun (eo, kind, n, _) =>
      eo.id == some id && kind == .plusOnePlusOne && n > 0)) lo hi

/-- True when `id` dealt a positive amount of damage this turn (CR 120.2). -/
def dealtDamageThisTurn (g : Game) (id : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.damage (.dealt pkts)) =>
      pkts.any (fun pkt => pkt.amount > 0 && pkt.source.id == some id)
    | _ => false) lo hi

/-- Distinct players `id` dealt combat damage to this turn. -/
def combatDamageToPlayers (g : Game) (id : ObjectId) : Array PlayerId :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.foldTurnRange g.events g.turnNumber #[] (fun acc e =>
    match e.change with
    | .rules (.damage (.dealt pkts)) =>
      pkts.foldl (fun acc pkt =>
        if pkt.combat && pkt.amount > 0 && pkt.source.id == some id then
          match pkt.recipient with
          | .player p => if acc.contains p then acc else acc.push p
          | _ => acc
        else acc) acc
    | _ => acc) lo hi

/-- True when the optional once-each-turn action of `sourceId` was chosen this turn. -/
def optionalOnceUsedThisTurn (g : Game) (sourceId : ObjectId) : Bool :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.anyTurnRange g.events g.turnNumber (fun e =>
    match e.change with
    | .rules (.player (.optionalOnceActed _ sid)) => sid == sourceId
    | _ => false) lo hi

/-- Modes chosen this turn for `sourceId`'s modal triggered ability (CR 700.2). -/
def modesChosenThisTurn (g : Game) (sourceId : ObjectId) : Array Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  GameEvent.foldTurnRange g.events g.turnNumber #[] (fun acc e =>
    match e.change with
    | .rules (.triggerQueue (.modeChosen sid m false)) =>
      if sid == sourceId then acc.push m else acc
    | _ => acc) lo hi

/-- Modes chosen for `sourceId`'s lifetime modal triggered ability since it entered (CR 700.2). -/
def modesChosenEver (g : Game) (sourceId : ObjectId) : Array Nat :=
  g.events.foldl (fun acc e =>
    match e.change with
    | .rules (.zone (.moved _ after _ .battlefield ..)) =>
      if after.id == some sourceId then #[] else acc
    | .rules (.zone (.created obj _)) =>
      if obj.zone == .battlefield && obj.id == some sourceId then #[] else acc
    | .rules (.triggerQueue (.modeChosen sid m true)) =>
      if sid == sourceId then acc.push m else acc
    | _ => acc) #[]

/-- Qualities `p` has beheld this game (CR 701.4). -/
def beheldQualities (g : Game) (p : PlayerId) : Array CardSubtype :=
  g.events.foldl (fun acc e =>
    match e.change with
    | .rules (.player (.beheld q qual)) =>
      if q == p then acc.push qual else acc
    | _ => acc) #[]

/-- True when `p` has attempted to draw a card from an empty library (CR 121.4 / 704.5b). -/
def drewFromEmpty (g : Game) (p : PlayerId) : Bool :=
  g.events.any fun e =>
    match e.change with
    | .rules (.player (.drawFromEmptyAttempted q)) => q == p
    | _ => false

-- Layer 6: Ability-adding and ability-removing effects (CR 613.1f / 613.7 / 613.7a / 613.7e / 613.8)

/-- Lore counters among Sagas `p` controls after Layer 4 (CR 613.1d). -/
def loreAmongSagas (g : Game) (p : PlayerId) : Nat :=
  (g.permanentsOf p).foldl (fun acc o =>
    if g.hasSubtype o .saga then acc + o.status.lore else acc) 0

/-- True when a grantor of hexproof or damage prevention is still on the
battlefield. -/
def grantorStillInPlay (g : Game) (id : ObjectId) : Bool :=
  match g.findObject? id with
  | some o => o.isOnBattlefield
  | none => false

/-- True when `q` is a living opponent of `p` (CR 102.2 / 810). -/
def isLivingOpponentOf (g : Game) (p q : PlayerId) : Bool :=
  (g.livingOpponents p).any (fun pl => pl.id == q)

/-- First living opponent of `p` in turn order after `p`, or `none` when no
living opponent remains (CR 102.2 / 810). -/
def firstLivingOpponent? (g : Game) (p : PlayerId) : Option PlayerId :=
  let opps := g.livingOpponents p
  let n := g.players.size
  if n == 0 || opps.isEmpty then none
  else
    Id.run do
      for k in [1:n+1] do
        let q : PlayerId := ⟨(p.idx + k) % n⟩
        if opps.any (fun pl => pl.id == q) then
          return some q
      return none

def opponent (g : Game) (p : PlayerId) : PlayerId :=
  match g.firstLivingOpponent? p with
  | some q => q
  | none =>
    if g.stillInGame p then p
    else
      let n := g.players.size
      if n == 0 then p
      else
        Id.run do
          for k in [1:n+1] do
            let q : PlayerId := ⟨(p.idx + k) % n⟩
            if g.stillInGame q then
              return q
          return p

/-- Look up a live `GameObject` at `sid`, treating phased-out battlefield
permanents as absent so callers consult pre-phase-out LKI (CR 702.26b). -/
def findLiveSourceObject? (g : Game) (sid : ObjectId) : Option GameObject :=
  (g.findObject? sid).filter (fun o => !(o.zone == .battlefield && o.status.phasedOut))

/-- Defending player of an attacking status `s`: the player directly attacked,
or the controller of the planeswalker/battle being attacked (CR 506.2 / 506.4c). -/
def defendingPlayerOfStatus (g : Game) (s : Status) : Option PlayerId :=
  match s.attackingTarget with
  | some (.player p) => some p
  | some (.planeswalker pw) | some (.battle pw) =>
    match g.findLiveSourceObject? pw with
    | some o => some ((g.controllerOf o).getD o.owner)
    | none =>
      match GameEvent.lastKnownBefore? g.events pw with
      | some o => some (o.controller.getD o.owner)
      | none => none
  | none => none

/-- Player being attacked this combat (CR 508.1). Taken from an attacking
creature's `attackingTarget`, or the next opponent if none is recorded. -/
def defendingPlayer (g : Game) : PlayerId :=
  match g.blockersQueue[0]? with
  | some p => p
  | none =>
    match g.battlefield.findSome? (fun o =>
      if o.status.attacking then
        let ctrl := (g.controllerOf o).getD g.activePlayer
        (g.defendingPlayerOfStatus o.status).filter (g.isLivingOpponentOf ctrl ·)
      else none) with
    | some p => p
    | none => g.opponent g.activePlayer

/-- Defending player of an attacking object `o` (CR 506.2 / 506.4c), falling
back to `g.defendingPlayer`. -/
def defendingPlayerOf (g : Game) (o : GameObject) : PlayerId :=
  (g.defendingPlayerOfStatus o.status).getD g.defendingPlayer

/-- Distinct players being attacked, in APNAP order (CR 508.1 / 101.4 / 810.7). -/
def defendingPlayers (g : Game) : Array PlayerId :=
  let attacked :=
    g.battlefield.filterMap (fun o =>
      if o.status.attacking then
        let ctrl := (g.controllerOf o).getD g.activePlayer
        (g.defendingPlayerOfStatus o.status).filter (g.isLivingOpponentOf ctrl ·)
      else none)
  let n := g.players.size
  Id.run do
    let mut acc : Array PlayerId := #[]
    for k in [0:n] do
      let q : PlayerId := ⟨(g.activePlayer.idx + k) % n⟩
      if q != g.activePlayer && g.stillInGame q && attacked.contains q then
        acc := acc.push q
    return acc

/-! ### Layer-1–5 Recursion-Safe Static Expression Helpers (CR 604 / 613) -/

/-- Resolve source-bound protection keywords (`.protection .chosenCardType`,
`.protection (.color .chosenOnSource)`, `.protection (.subtype .chosenOnSource)`)
concretely against `src.status` in Layer 6 (CR 613.1f / 702.16). When `dropUnchosen`
is `true` (static grants from a grantor permanent), unchosen protection entries are
omitted so they never leak onto the recipient's own `status`. -/
def resolveProtectionKeywords (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool := true) : Array KeywordAbility :=
  ks.filterMap fun
    | .protection .chosenCardType =>
      match src.status.chosenCardType with
      | some t => some (.protection (.cardType t))
      | none => if dropUnchosen then none else some (.protection .chosenCardType)
    | .protection (.color .chosenOnSource) =>
      match src.status.chosenColor with
      | some c => some (.protection (.color (.literal c)))
      | none => if dropUnchosen then none else some (.protection (.color .chosenOnSource))
    | .protection (.subtype .chosenOnSource) =>
      match src.status.chosenCreatureType with
      | some ty => some (.protection (.subtype (.literal ty)))
      | none => if dropUnchosen then none else some (.protection (.subtype .chosenOnSource))
    | .hexproof (some (.color .chosenOnSource)) =>
      match src.status.chosenColor with
      | some c => some (.hexproof (some (.color (.literal c))))
      | none => if dropUnchosen then none else some (.hexproof (some (.color .chosenOnSource)))
    | .hexproof (some (.subtype .chosenOnSource)) =>
      match src.status.chosenCreatureType with
      | some ty => some (.hexproof (some (.subtype (.literal ty))))
      | none => if dropUnchosen then none else some (.hexproof (some (.subtype .chosenOnSource)))
    | k => some k

/-- CR 122.1b keyword abilities granted by counters currently on `o`.
Cumulative keyword counters (e.g. exalted, CR 702.83b) contribute one instance per counter. -/
def keywordCounterAbilities (o : GameObject) : Array KeywordAbility :=
  if o.status.counters.isEmpty then #[]
  else
    CounterKind.keywordCounters.foldl (fun acc (k, kw) =>
      let cnt := o.status.counterCount k
      if cnt > 0 then
        let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
        KeywordAbility.merge acc kwArr
      else acc) #[]

/-- Printed keywords (after Layer 3 text changes) plus CR 122.1b keyword counters on `o`.
Used only as a recursion-safe fallback when Layer 6 peer fuel reaches 0. -/
def baseKeywordsWithCounters (g : Game) (o : GameObject) : Array KeywordAbility :=
  if o.isLkiSnapshot then resolveProtectionKeywords o o.printed.keywords (dropUnchosen := false)
  else if isFaceDownMasked o then keywordCounterAbilities o
  else
    let bc := g.baseCard o
    let oTcs := g.evalLayer3 o
    let rawKw :=
      if oTcs.isEmpty then bc.keywords
      else HasTextChange.applyTextChanges oTcs bc.keywords
    let printedKw := resolveProtectionKeywords o rawKw (dropUnchosen := false)
    KeywordAbility.merge printedKw (keywordCounterAbilities o)

mutual

partial def predMentionsKeyword : ObjectPred → Bool
  | .hasKeyword _ => true
  | .all ps | .any ps => ps.any predMentionsKeyword
  | .not inner => predMentionsKeyword inner
  | .hasAttachment af => predMentionsKeyword af.pred
  | .stat _ _ rhs | .counterCount _ _ rhs => valExprMentionsKeyword rhs
  | .controlledBy pf | .ownedBy pf => playerPredMentionsKeyword pf.pred
  | .combatRole (.attackingPlayer pe) => playerExprMentionsKeyword pe
  | .combatRole (.blockingObject oe) => objExprMentionsKeyword oe
  | .attachedTo oe | .shares _ oe => objExprMentionsKeyword oe
  | .targets (.object oe) => objExprMentionsKeyword oe
  | .targets (.player pe) => playerExprMentionsKeyword pe
  | .targets (.either oe pe) => objExprMentionsKeyword oe || playerExprMentionsKeyword pe
  | .dealtDamageThisTurn _ (some (.player pf)) _ => playerPredMentionsKeyword pf.pred
  | .dealtDamageThisTurn _ (some (.object f)) _ => predMentionsKeyword f.pred
  | .dealtDamageThisTurn _ (some (.playerOrObject pf f)) _ =>
    playerPredMentionsKeyword pf.pred || predMentionsKeyword f.pred
  | .receivedCounterThisTurn _ (some pf) => playerPredMentionsKeyword pf.pred
  | _ => false

private partial def objExprMentionsKeyword : ObjectExpr → Bool
  | .inZones zs p =>
    let ownerKw :=
      match zs.owner with
      | .any => false
      | .matching pf => playerPredMentionsKeyword pf.pred
      | .ofPlayer pe => playerExprMentionsKeyword pe
    ownerKw || predMentionsKeyword p
  | .topOfLibrary pe ve => playerExprMentionsKeyword pe || valExprMentionsKeyword ve
  | .extremum _ _ oe => objExprMentionsKeyword oe
  | .union es => es.any objExprMentionsKeyword
  | .diff lhs rhs => objExprMentionsKeyword lhs || objExprMentionsKeyword rhs
  | _ => false

private partial def valExprMentionsKeyword : ValueExpr → Bool
  | .objectStat _ oe | .counterCount _ oe | .aggregate _ _ oe
  | .basicLandTypeCount oe | .cardTypeCount oe | .subtypeCount _ oe
  | .manaSymbols _ oe | .colorCountAmong oe =>
    objExprMentionsKeyword oe
  | .playerMetric _ pe => playerExprMentionsKeyword pe
  | .maxControlled who p => playerPredMentionsKeyword who.pred || predMentionsKeyword p
  | .binary _ a b => valExprMentionsKeyword a || valExprMentionsKeyword b
  | _ => false

partial def playerPredMentionsKeyword : PlayerPred → Bool
  | .all ps | .anyOf ps => ps.any playerPredMentionsKeyword
  | .not p => playerPredMentionsKeyword p
  | .metric _ _ rhs => valExprMentionsKeyword rhs
  | .controls f v => predMentionsKeyword f.pred || valExprMentionsKeyword v
  | .matchesExpr pe => playerExprMentionsKeyword pe
  | _ => false

partial def playerExprMentionsKeyword : PlayerExpr → Bool
  | .matching _ p => playerPredMentionsKeyword p
  | .controllerOf oe | .ownerOf oe => objExprMentionsKeyword oe
  | .chosenBy _ _ pf => playerPredMentionsKeyword pf.pred
  | _ => false

partial def condMentionsKeyword : Condition → Bool
  | .cmp _ a b => valExprMentionsKeyword a || valExprMentionsKeyword b
  | .exists oe => objExprMentionsKeyword oe
  | .forAll oe p => objExprMentionsKeyword oe || predMentionsKeyword p
  | .playerPred pe p => playerExprMentionsKeyword pe || playerPredMentionsKeyword p
  | .all cs | .any cs => cs.any condMentionsKeyword
  | .not c => condMentionsKeyword c
  | _ => false

end

mutual

partial def predReadsPT : ObjectPred → Bool
  | .stat .power _ _ | .stat .toughness _ _ => true
  | .statParity .power _ | .statParity .toughness _ => true
  | .stat _ _ rhs | .counterCount _ _ rhs => valExprReadsPT rhs
  | .all ps | .any ps => ps.any predReadsPT
  | .not inner => predReadsPT inner
  | .hasAttachment af => predReadsPT af.pred
  | .controlledBy pf | .ownedBy pf => playerPredReadsPT pf.pred
  | .combatRole (.attackingPlayer pe) => playerExprReadsPT pe
  | .combatRole (.blockingObject oe) => objExprReadsPT oe
  | .attachedTo oe | .shares _ oe => objExprReadsPT oe
  | .targets (.object oe) => objExprReadsPT oe
  | .targets (.player pe) => playerExprReadsPT pe
  | .targets (.either oe pe) => objExprReadsPT oe || playerExprReadsPT pe
  | .dealtDamageThisTurn _ (some (.player pf)) _ => playerPredReadsPT pf.pred
  | .dealtDamageThisTurn _ (some (.object f)) _ => predReadsPT f.pred
  | .dealtDamageThisTurn _ (some (.playerOrObject pf f)) _ =>
    playerPredReadsPT pf.pred || predReadsPT f.pred
  | .receivedCounterThisTurn _ (some pf) => playerPredReadsPT pf.pred
  | _ => false

private partial def objExprReadsPT : ObjectExpr → Bool
  | .inZones zs p =>
    let ownerPT :=
      match zs.owner with
      | .any => false
      | .matching pf => playerPredReadsPT pf.pred
      | .ofPlayer pe => playerExprReadsPT pe
    ownerPT || predReadsPT p
  | .topOfLibrary pe ve => playerExprReadsPT pe || valExprReadsPT ve
  | .extremum _ metric oe => metric == .power || metric == .toughness || objExprReadsPT oe
  | .union es => es.any objExprReadsPT
  | .diff lhs rhs => objExprReadsPT lhs || objExprReadsPT rhs
  | .linkedExile oe => objExprReadsPT oe
  | .filter oe p => objExprReadsPT oe || predReadsPT p
  | _ => false

partial def valExprReadsPT : ValueExpr → Bool
  | .objectStat .power _ | .objectStat .toughness _ => true
  | .aggregate _ (.stat .power) _ | .aggregate _ (.stat .toughness) _ => true
  | .objectStat _ oe | .counterCount _ oe | .aggregate _ _ oe
  | .basicLandTypeCount oe | .cardTypeCount oe | .subtypeCount _ oe
  | .manaSymbols _ oe | .colorCountAmong oe =>
    objExprReadsPT oe
  | .playerMetric _ pe => playerExprReadsPT pe
  | .maxControlled who p => playerPredReadsPT who.pred || predReadsPT p
  | .binary _ a b => valExprReadsPT a || valExprReadsPT b
  | _ => false

private partial def playerPredReadsPT : PlayerPred → Bool
  | .all ps | .anyOf ps => ps.any playerPredReadsPT
  | .not p => playerPredReadsPT p
  | .metric _ _ rhs => valExprReadsPT rhs
  | .controls f v => predReadsPT f.pred || valExprReadsPT v
  | .matchesExpr pe => playerExprReadsPT pe
  | _ => false

private partial def playerExprReadsPT : PlayerExpr → Bool
  | .matching _ p => playerPredReadsPT p
  | .controllerOf oe | .ownerOf oe => objExprReadsPT oe
  | .chosenBy _ _ pf => playerPredReadsPT pf.pred
  | _ => false

partial def condReadsPT : Condition → Bool
  | .cmp _ a b => valExprReadsPT a || valExprReadsPT b
  | .exists oe => objExprReadsPT oe
  | .forAll oe p => objExprReadsPT oe || predReadsPT p
  | .playerPred pe p => playerExprReadsPT pe || playerPredReadsPT p
  | .all cs | .any cs => cs.any condReadsPT
  | .not c => condReadsPT c
  | _ => false

end

/-- Reconstruct `(leaveTriggerExile, linkedExile)` recorded on departed source
`sid` from `g.events` (CR 607.2a). -/
def departedLinkedExiles (g : Game) (sid : ObjectId) : Array ObjectId × Array ObjectId :=
  g.events.foldl (fun (lte, le) ev =>
    match ev.change with
    | .rules (.zone (.moved _ after ..)) =>
      if after.id == some sid then (#[], #[]) else (lte, le)
    | .rules (.zone (.created after _)) =>
      if after.id == some sid then (#[], #[]) else (lte, le)
    | .engine (.materializeObject obj _ _) =>
      if obj.id == sid then (obj.leaveTriggerExile, obj.linkedExile) else (lte, le)
    | .engine (.object id oc) =>
      if id != sid then (lte, le)
      else
        match oc with
        | .leaveTriggerExile v => (v, le)
        | .pushLeaveTriggerExile x => (lte.push x, le)
        | .linkedExile v => (lte, v)
        | .pushLinkedExile x => (lte, le.push x)
        | _ => (lte, le)
    | _ => (lte, le)) (#[], #[])

/-- Linked-exile object ids (`leaveTriggerExile ++ linkedExile`) of `sid`,
consulting `g.events` LKI when `sid` has already left its zone (CR 607.2a). -/
def allLinkedExilesOf (g : Game) (sid : ObjectId) : Array ObjectId :=
  match g.findObject? sid with
  | some src => src.leaveTriggerExile ++ src.linkedExile
  | none =>
    let (lte, le) := g.departedLinkedExiles sid
    lte ++ le

/-- Reconstruct `linkedObjects` recorded on departed source `sid` from `g.events` (CR 607). -/
def departedLinkedObjects (g : Game) (sid : ObjectId) : Array ObjectId :=
  g.events.foldl (fun acc ev =>
    match ev.change with
    | .rules (.zone (.moved _ after ..)) =>
      if after.id == some sid then #[] else acc
    | .rules (.zone (.created after _)) =>
      if after.id == some sid then #[] else acc
    | .engine (.materializeObject obj _ _) =>
      if obj.id == sid then obj.linkedObjects else acc
    | .engine (.object id oc) =>
      if id != sid then acc
      else
        match oc with
        | .linkedObjects v => v
        | .pushLinkedObject x => if acc.contains x then acc else acc.push x
        | _ => acc
    | _ => acc) #[]

/-- Linked object ids (`linkedObjects`) of `sid`, consulting `g.events` LKI when
`sid` has already left its zone (CR 607). -/
def allLinkedObjectsOf (g : Game) (sid : ObjectId) : Array ObjectId :=
  match g.findObject? sid with
  | some src => src.linkedObjects
  | none => g.departedLinkedObjects sid

/-- Distinct opponents (including ones who later left the game) that `p` declared
at least one attacker directly against this turn (Battlefront / CR 508.1 / 800.4i).
Does not count opponents whose planeswalkers or battles were attacked instead of the player. -/
def opponentsAttackedThisTurn (g : Game) (p : PlayerId) : Nat :=
  let (lo, hi) := g.turnEventRange g.turnNumber
  let seen : Array PlayerId :=
    GameEvent.foldTurnRange g.events g.turnNumber #[] (fun acc e =>
      match e.change with
      | .rules (.combat (.attackersDeclared attackerP decls)) =>
        if attackerP != p then acc
        else
          decls.foldl (fun a (_, tgt) =>
            match tgt with
            | .player d =>
              if d != p && !g.areTeammates p d && !a.contains d then a.push d else a
            | _ => a) acc
      | _ => acc) lo hi
  seen.size

/-- Distinct opponents (including ones who later left the game) that `p` declared
at least one attacker directly against during the current combat phase (CR 702.121a Melee).
Does not count opponents whose planeswalkers or battles were attacked instead of the player. -/
def opponentsAttackedThisCombat (g : Game) (p : PlayerId) : Nat := Id.run do
  let mut seen : Array PlayerId := #[]
  let mut i := g.events.size
  while i > 0 do
    i := i - 1
    let e := g.events[i]!
    if e.turn != g.turnNumber then break
    match e.change with
    | .rules (.turn (.phaseBegan .combat))
    | .rules (.turn (.phaseEnded .combat))
    | .rules (.turn (.stepBegan .beginningOfCombat _))
    | .rules (.turn (.turnBegan _ _)) => break
    | .rules (.combat (.attackersDeclared attackerP decls)) =>
      if attackerP == p then
        for (_, tgt) in decls do
          match tgt with
          | .player d =>
            if d != p && !g.areTeammates p d && !seen.contains d then
              seen := seen.push d
          | _ => pure ()
    | _ => pure ()
  return seen.size

/-- Living players in turn order from `start` who satisfy `eligible`. -/
def playersInOrderFrom (g : Game) (start : PlayerId) (eligible : Player → Bool) :
    Array PlayerId :=
  let n := g.players.size
  Id.run do
    let mut acc : Array PlayerId := #[]
    for k in [0:n] do
      let q : PlayerId := ⟨(start.idx + k) % n⟩
      if eligible (g.player q) then
        acc := acc.push q
    return acc

/-- Value of X for `id`: its stack `chosenX` if on the stack, or else the announced X from `g.events` (CR 107.3a / 400.7d / 707.10). -/
def chosenXOf? (g : Game) (id : ObjectId) : Option Nat :=
  ((g.findObject? id).bind (·.chosenX)).orElse (fun _ => GameEvent.chosenXOf? g.events id)

/-- Last-known `before` snapshot for `id` from `ZoneEvent.moved`,
`ZoneEvent.ceasedToExist`, or `PermanentEvent.phasedOut` (CR 113.7a / 608.2h /
702.26b). -/
def lastKnownBefore? (g : Game) (id : ObjectId) : Option EventObject :=
  GameEvent.lastKnownBefore? g.events id

/-- Last-known `EventObject` snapshots of attachments that were attached to `hostId`
when `hostId` left the battlefield (`ZoneEvent.moved` / `ZoneEvent.ceasedToExist` +
`PermanentEvent.unattached` with `.unattachOnHostLeave`) or phased out
(`PermanentEvent.phasedOut` batch with co-phased attachments whose
`attachedTo == some hostId`, CR 608.2h / 702.26b,g). Returns `none` when no
departure or phase-out event for `hostId` exists since its latest `.phasedIn`. -/
def departedOrPhasedOutAttachments? (g : Game) (hostId : ObjectId) : Option (Array EventObject) := Id.run do
  let collectUnattached (batch : Option BatchId) : Array EventObject :=
    g.events.foldl (fun acc ev =>
      if ev.batch == batch && ev.cause? == some (.gameRule .unattachOnHostLeave) then
        match ev.change with
        | .rules (.permanent (.unattached att fromHost)) =>
          if fromHost == hostId then acc.push att else acc
        | _ => acc
      else acc) #[]
  let collectPhasedOut (poIdx : Nat) (batch : Option BatchId) : Array EventObject :=
    match batch with
    | some b =>
      g.events.foldl (fun acc ev =>
        if ev.batch == some b then
          match ev.change with
          | .rules (.permanent (.phasedOut att _)) =>
            if att.id != some hostId && att.attachedTo == some hostId then acc.push att else acc
          | _ => acc
        else acc) #[]
    | none => Id.run do
      let mut acc : Array EventObject := #[]
      let mut j := poIdx + 1
      while j < g.events.size do
        match g.events[j]!.change with
        | .rules (.permanent (.phasedOut att true)) =>
          if att.id != some hostId && att.attachedTo == some hostId then
            acc := acc.push att
          j := j + 1
        | .engine (.logMsg _) | .rules (.combat _) => j := j + 1
        | _ => break
      return acc
  let mut phasedOutFallback? : Option (Array EventObject) := none
  let mut i := g.events.size
  while i > 0 do
    i := i - 1
    let ev := g.events[i]!
    match ev.change with
    | .rules (.permanent (.phasedIn eo _)) =>
      if eo.id == some hostId then
        return phasedOutFallback?
    | .rules (.zone (.moved before _ .battlefield toZ ..)) =>
      if toZ != .battlefield && before.id == some hostId then
        if before.phasedOut then
          phasedOutFallback? := phasedOutFallback?.orElse (fun _ => some (collectUnattached ev.batch))
        else
          return some (collectUnattached ev.batch)
    | .rules (.zone (.ceasedToExist before)) =>
      if before.zone == .battlefield && before.id == some hostId then
        if before.phasedOut then
          phasedOutFallback? := phasedOutFallback?.orElse (fun _ => some (collectUnattached ev.batch))
        else
          return some (collectUnattached ev.batch)
    | .rules (.permanent (.phasedOut before _)) =>
      if before.id == some hostId && !before.phasedOut then
        return some (collectPhasedOut i ev.batch)
    | _ => pure ()
  return phasedOutFallback?

/-- Mana value of `o` (CR 202.3 / 613.1a / 708.2a). `{X}` is the chosen value
while the object is on the stack (or when `includeLkiX` requests LKI spell MV)
and 0 otherwise (rulings 178 / 185 / 186). -/
def objectManaValue (g : Game) (o : GameObject) (includeLkiX : Bool := false) : Nat :=
  if o.status.faceDown && (o.zone == .battlefield || o.zone == .stack) then 0
  else
    let mc := (g.copiableValues o).manaCost
    if o.zone != .stack && !includeLkiX then mc.manaValue
    else if o.isLkiSnapshot then
      match o.chosenX with
      | some x => (mc.substituteX x).manaValue
      | none => mc.manaValue
    else
      let x := (o.chosenX.orElse (fun _ => g.chosenXOf? o.id)).getD 0
      (mc.substituteX x).manaValue

/-- Convert an `EventObject` snapshot from `g.events` into a lightweight LKI `GameObject`
with masked face-down copiable values (CR 708.2a), preserved stack `{X}` mana cost
(CR 107.3a / 202.3e), and frozen Layer-6 snapshot abilities without re-entering
Layers 6–7 (CR 113.7a / 608.2h). -/
def lkiEventObjectAsGameObject (eo : EventObject) (prepared : Option Bool := none) : GameObject :=
  let isFaceDownMasked := eo.faceDown && (eo.zone == .battlefield || eo.zone == .stack)
  let basePrinted : CardDef :=
    if isFaceDownMasked then
      adjustTokenCardDef eo.token
        { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }
    else
      let rawCard := (if !isFaceDownMasked then eo.copiable else none).getD eo.toCardDef
      adjustTokenCardDef eo.token rawCard
  let kws := if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling] else eo.keywords
  let kws := if eo.toxic > 0 && KeywordAbility.toxicTotal kws == 0 then kws.push (.toxic eo.toxic) else kws
  let manaCost : ManaCost :=
    if isFaceDownMasked then ManaCost.empty
    else
      let bcMc := basePrinted.manaCost
      let bcMv :=
        if eo.zone == .stack then (bcMc.substituteX (eo.chosenX.getD 0)).manaValue
        else bcMc.manaValue
      if bcMv == eo.manaValue then bcMc
      else ManaCost.ofGeneric eo.manaValue
  let retains := eo.retainsPrintedAbilities.getD (!isFaceDownMasked)
  let activated : Array ActivatedAbility :=
    match eo.activatedAbilities with
    | some abs => abs
    | none => if isFaceDownMasked || !retains then #[] else basePrinted.allActivatedAbilities
  let printed : CardDef :=
    { basePrinted with
      name := eo.name
      manaCost := manaCost
      colorIndicator := some eo.colors
      types := eo.types
      subtypes := eo.subtypes.map CardSubtype.englishName
      supertypes := eo.supertypes
      power := eo.power.map .fixed
      toughness := eo.toughness.map .fixed
      loyalty := if isFaceDownMasked then none else eo.loyalty.map Int.ofNat
      keywords := kws
      staticAbilities := eo.staticAbilities
      triggeredAbilities := eo.triggeredAbilities
      activatedAbilities := activated
      isToken := eo.token }
  let st := ({} : Status).withCounterBag eo.counters
  { id := eo.id.getD noSourceSentinelId
    printed := printed
    owner := eo.owner
    controller := eo.controller
    defaultController := eo.defaultController.orElse (fun _ => eo.controller)
    zone := eo.zone
    status := {
      st with
      tapped := eo.tapped
      summoningSick := eo.summoningSick
      attackingTarget := eo.attackingTarget
      blocked := eo.blocked
      blocking := eo.blockingIds
      phasedOut := eo.phasedOut
      faceDown := eo.faceDown
      manifested := eo.manifested
      transformed := eo.transformed
      prepared := prepared.getD eo.prepared
      harnessed := eo.harnessed
      goadedBy := eo.goadedBy
      goadedUntilNextTurnOf := eo.goadedUntilNextTurnOf
      chosenOdd := eo.chosenOdd
      chosenCreatureType := eo.chosenCreatureType
      chosenColor := eo.chosenColor
      chosenName := eo.chosenName
      chosenCardType := eo.chosenCardType
      chosenAnchor := eo.chosenAnchor
      chosenNumber := eo.chosenNumber
    }
    attachedTo := eo.attachedTo
    adventurerCard := eo.adventurerCard
    chosenX := eo.chosenX
    isCopy := eo.isCopy
    isCommander := eo.isCommander
    isLkiSnapshot := true
    lkiLayer6 := some {
      retainsPrintedAbilities := retains
      prowessCount := eo.prowessCount
      ironFistTapGrants := eo.ironFistTapGrants
      wardCosts := eo.wardCosts
      activatedAbilities := activated
      ringBearer := eo.ringBearer
      attackingAlone := eo.attackingAlone
      attacking := eo.attacking
      goaded := eo.goaded || !eo.goadedBy.isEmpty
    } }

/-- Whether `sid` last held `.prepared` designation according to the event log
(`none` when no battlefield entry, materialization, or designation event exists
for `sid`, preserving pre-log snapshot `eo.prepared`). -/
def wasPreparedAtDeparture? (g : Game) (sid : ObjectId) : Option Bool :=
  g.events.foldl (fun acc ev =>
    match ev.change with
    | .rules (.zone (.moved before after _ .battlefield _ _ _ _)) =>
      if after.id == some sid then
        some (!after.faceDown &&
          if after.copiable.isSome then after.prepared
          else after.prepared ||
            (after.printed.orElse (fun _ => before.printed) |>.getD after.toCardDef).entersPrepared)
      else acc
    | .rules (.zone (.created obj _)) =>
      if obj.id == some sid && obj.zone == .battlefield then
        some (!obj.faceDown &&
          if obj.copiable.isSome then obj.prepared
          else obj.prepared || (obj.printed.getD obj.toCardDef).entersPrepared)
      else acc
    | .engine (.materializeObject obj _ _) =>
      if obj.id == sid then
        some (obj.zone == .battlefield && obj.status.prepared)
      else acc
    | .rules (.permanent (.designation eo .prepared gained)) =>
      if eo.id == some sid then some gained else acc
    | _ => acc) none

/-- Whether `sid` last held `.prepared` designation before leaving the battlefield. -/
def wasPreparedAtDeparture (g : Game) (sid : ObjectId) : Bool :=
  (g.wasPreparedAtDeparture? sid).getD false

/-- Reconstruct an LKI `GameObject` from an `EventObject` snapshot so damage
replacement, protection, targeting, and lifelink queries on a departed source
use its last known characteristics and controller (CR 113.7a / 608.2h). -/
def damageSourceObjectFromLki (eo : EventObject) (prepared : Option Bool := none) : GameObject :=
  lkiEventObjectAsGameObject eo (prepared := prepared)

/-- Look up a damage or ability source by `id`: live `GameObject` if still
present (and not phased out), otherwise its `lastKnownBefore?` LKI snapshot
(CR 113.7a / 608.2h / 702.26b). -/
def damageSourceById? (g : Game) (sid : ObjectId) : Option GameObject :=
  (g.findLiveSourceObject? sid).orElse (fun _ =>
    (g.lastKnownBefore? sid).map (fun eo =>
      damageSourceObjectFromLki eo
        (prepared := if eo.copiable.isSome then none else g.wasPreparedAtDeparture? sid)))

/-- Keyword check for an `isLkiSnapshot` `GameObject` covering frozen keywords,
ward costs, and Equip abilities (CR 608.2h / 702.6a / 702.21). -/
def staticLkiHasKeyword (target : GameObject) (kw : KeywordTag) : Bool :=
  if KeywordAbility.hasTag target.printed.keywords kw then true
  else
    match kw with
    | .ward =>
      !(target.lkiLayer6.map (·.wardCosts) |>.getD #[]).isEmpty
    | .param .equip =>
      let retains := (target.lkiLayer6.map (·.retainsPrintedAbilities)).getD (!isFaceDownMasked target)
      let acts := (target.lkiLayer6.map (·.activatedAbilities)).getD #[]
      (retains && !isFaceDownMasked target && target.printed.allActivatedAbilities.any (·.isEquip)) ||
        acts.any (·.isEquip)
    | _ => false

/-- Shared Layer-3 text-changed and Layer-4 CDA characteristics of a card face
(`face`, which may be an Adventure, MDFC back face, or prepare face) used by
both `Game.faceCdaCharacteristics` and `EvalExpr.spellFaceView`
(CR 601.2a,f / 604.3 / 613.1c–d / 613.3 / 708.2a). -/
structure FaceCdaBase where
  spellObj : GameObject
  isFaceDown : Bool
  textChangedStatics : Array StaticAbility
  types : Array CardType
  subtypes : Array CardSubtype
  supertypes : Array Supertype
  isChangeling : Bool

def faceCdaBase (g : Game) (card : GameObject) (face : CardDef)
    (caster? : Option PlayerId := none) : FaceCdaBase :=
  let isFaceDown := face.name == "" || (card.zone != .exile && card.status.faceDown)
  let spellObj : GameObject :=
    { card with
      printed := face
      zone := .stack
      controller := caster?.orElse (fun _ => card.controller)
      status := { card.status with faceDown := isFaceDown } }
  if isFaceDown then
    { spellObj, isFaceDown := true, textChangedStatics := #[],
      types := #[.creature], subtypes := #[], supertypes := #[], isChangeling := false }
  else
    let tcs := g.evalLayer3 spellObj
    let rawSubs :=
      (CardSubtype.ofSubtypes face.subtypes).map fun s =>
        if tcs.isEmpty then s else HasTextChange.applyTextChanges tcs s
    let sas :=
      if tcs.isEmpty then face.staticAbilities
      else HasTextChange.applyTextChanges tcs face.staticAbilities
    let (cdaTypes, cdaSubs0, cdaSups) :=
      sas.foldl (fun (ts, subs, sups) ab =>
        match ab with
        | .characteristicDefining (.setTypes tm) => tm.apply ts subs sups
        | _ => (ts, subs, sups)) (face.types, rawSubs, face.supertypes)
    let isChangeling := face.hasSimpleKeyword .changeling ||
      sas.any fun | .characteristicDefining .allCreatureTypes => true | _ => false
    let subs0 :=
      if isChangeling && (cdaTypes.contains .creature || cdaTypes.contains .kindred) then
        CardSubtype.allCreatureSubtypes.foldl
          (fun acc s => if acc.contains s then acc else acc.push s) cdaSubs0
      else cdaSubs0
    let subs :=
      if cdaTypes.contains .creature || cdaTypes.contains .kindred then subs0
      else subs0.filter CardSubtype.isNoncreature
    { spellObj, isFaceDown := false, textChangedStatics := sas,
      types := cdaTypes, subtypes := subs, supertypes := cdaSups, isChangeling }

end Game

end Mtg.Engine
