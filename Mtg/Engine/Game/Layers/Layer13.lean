import Mtg.Engine.Game.Layers.History
import Mtg.Engine.Game.State.Queries

/-!
# CR 613 Layers 1–3, Play Permissions & Effect Queries (`Game.Layers.Layer13`)

`LayerSummary`, Layer 1 copy chains & face-down masking (`evalLayer1CopyChain`,
`copiableValues`), Layer 2 control (`effectiveControllerWithApplied`), active
play permissions and continuous-effect status predicates, and Layer 3
text-changing effects and transformed spell additional costs (`evalLayer3`,
`additionalCostsFor`).
-/

namespace Mtg.Engine
namespace Game

private structure Layer1Entry where
  idx : Nat
  eid : EffectId
  ts : Nat × Nat
  scope : ObjectScope
  card : CardDef
deriving Inhabited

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
          (cur.subtypes.contains s ||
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
            (bc.subtypes.contains s ||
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

def cantBeBlockedByPlayer (g : Game) (o : GameObject) : Array PlayerId :=
  g.activeEffects.foldl (fun acc (_, s) =>
    match s with
    | .gameRule (.cantBeBlockedByPlayer id p) d =>
      if id == o.id && g.durationActive d && !acc.contains p then acc.push p else acc
    | _ => acc) #[]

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
    | .layered (.objects ids) (.abilities _ (.loseKeywords ks)) d =>
      ids.contains o.id && ks.contains Keyword.indestructible && g.durationActive d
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
      let baseSubs := bc.subtypes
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

end Game
end Mtg.Engine
