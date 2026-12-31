import Std.Data.HashSet
import Mtg.Engine.Game.Layers.Layer4
import Mtg.Engine.Game.Layers.LkiHelpers
import Mtg.Engine.Game.Layers.EffectQueries

/-!
# Unified `CharacteristicOps`-Parameterized Pure Expression Evaluator

Single shared evaluator (`EvalExpr.*With`) over live `GameObject`s and LKI
`EventObject` snapshots, parameterized by `CharacteristicOps` so both Layer-5/6
static evaluation (`staticOps`) and full post-Layer-7 runtime evaluation
(`EvalExpr.fullOps`) share one implementation.
-/

namespace Mtg.Engine

/-! ### Unified Pure Expression Evaluator (Layers 1–7d & LKI — CR 109.3, 400.7, 603.10, 608.2h, 613) -/

/-- Read-only evaluation environment for pure expression queries over
`(Game, EvalEnv)` (CR 109.3 / 109.5 / 400.7 / 603.10 / 608.2h).
Parameterized as `EvalEnvOf GameSnapshot` so serializable continuations store
`StoredEvalEnv := EvalEnvOf Unit` without duplicating the struct (CR 707.2). -/
abbrev EvalEnv := EvalEnvOf GameSnapshot

namespace EvalEnv

/-- Construct an `EvalEnv` from a live `Game` and unified interpreter context `InterpCtx`,
populating `stepEnv` from `g.currentStepEnv`. -/
def ofInterpCtx (g : Game) (ctx : InterpCtx) : EvalEnv :=
  let slots : Array (Array Target) :=
    if !ctx.targetSlots.isEmpty then ctx.targetSlots
    else ctx.targets.map fun t => #[t]
  { controller := ctx.controller
    sourceId := ctx.sourceId
    sourceSnapshot := ctx.sourceSnapshot
    targetSlots := slots
    triggerSubjectId := ctx.triggerSubjectId
    triggerSubjectIds := ctx.triggerSubjectIds
    triggerSubjectSnapshot := ctx.triggerSubjectSnapshot
    triggerAttachmentId? := ctx.triggerAttachmentId?
    triggerPlayers := ctx.triggerPlayers
    triggerVotes := ctx.triggerVotes
    chosenX := ctx.chosenX
    eventAmount := ctx.lastKnownPower.getD (Int.ofNat ctx.chosenX)
    stepEnv := g.currentStepEnv
    lkiObjects := g.currentTriggerLkiObjects
    grantorId? := ctx.grantorId?
    costPaidObjects := ctx.costPaidObjects }

/-- Look up a bound `StepOutcome` by `VarId`. -/
def stepOutcome? (env : EvalEnv) (v : VarId) : Option StepOutcome :=
  (env.stepEnv.find? (·.1 == v)).map Prod.snd

/-- Look up an explicit LKI snapshot by `ObjectId`. -/
def lkiOf? (env : EvalEnv) (oid : ObjectId) : Option EventObject :=
  if env.sourceId == some oid && env.sourceSnapshot.isSome then env.sourceSnapshot
  else if env.triggerSubjectId == some oid && env.triggerSubjectSnapshot.isSome then
    env.triggerSubjectSnapshot
  else (env.lkiObjects.find? (·.1 == oid)).map Prod.snd

end EvalEnv

/-- Unified read-only view of an object: either a live `GameObject` evaluated
through CR 613 Layers 1–7d or a frozen `EventObject` LKI snapshot (CR 113.7a /
608.2h). -/
inductive ObjectView where
  | live (obj : GameObject)
  | lki (snap : EventObject)
deriving Inhabited, BEq

namespace ObjectView

def id? : ObjectView → Option ObjectId
  | .live o => some o.id
  | .lki eo => eo.id

def owner : ObjectView → PlayerId
  | .live o => o.owner
  | .lki eo => eo.owner

def zone : ObjectView → Zone
  | .live o => o.zone
  | .lki eo => eo.zone

def isLive : ObjectView → Bool
  | .live _ => true
  | .lki _ => false

def live? : ObjectView → Option GameObject
  | .live o => some o
  | .lki _ => none

end ObjectView

namespace EvalExpr

/-- Layer-stratified characteristic callbacks parameterizing the unified pure
expression evaluator across Layer-5 color evaluation, Layer-6 keyword/dependency
evaluation, Layer-7 P/T recursion, and full post-Layer-7 runtime queries
(CR 109.3 / 400.7 / 604 / 613). -/
structure CharacteristicOps where
  colorOf : Game → GameObject → ColorSet
  ptOf? : Option (Game → GameObject → Int × Int) := none
  basePtOf? : Option (Game → GameObject → Int × Int) := none
  kwOf? : Option (Game → GameObject → Array KeywordAbility) := none
  hasKwExtra? : Option (Game → GameObject → KeywordTag → Bool) := none
  hasNoAbilities? : Option (Game → GameObject → Bool) := none
  hasManaAbility? : Option (Game → GameObject → Bool) := none
  hasTapActivatedAbility? : Option (Game → GameObject → Bool) := none
  hasActivatedAbility? : Option (Game → GameObject → Bool) := none
  hasAnotherActivatedAbility? : Option (Game → GameObject → Bool) := none
  ok : GameObject → Bool := fun _ => true
  sourceObj? : Option GameObject := none
  triggerSubjectObj? : Option GameObject := none
  candidateView? : Option ObjectView := none
  lazyChosenX : Bool := false
  allRandomPlayers : Bool := false
  /-- Optional real targeting legality callback (`Game.spellCouldTargetPerm`) injected by
  post-targeting evaluators (`SpellTargets` / `TriggerMatch` / `ResolutionEffects` /
  `Interpreter`) so `.couldBeTargetedByTriggerSpell` delegates directly to `Game.targetSpecOf`,
  `Game.legalTargetsForSlot`, and `Game.validTargetArrayForEntry` (CR 115 / 702.11 / 702.16). -/
  spellCouldTargetPerm? : Option (Game → EvalEnv → ObjectView → GameObject → Bool → Bool) := none

def pushUnique {α : Type} [BEq α] (acc : Array α) (x : α) : Array α :=
  if acc.contains x then acc else acc.push x

def dedupViews (views : Array ObjectView) : Array ObjectView :=
  if views.size ≤ 1 then views
  else if views.size ≤ 8 then
    views.foldl (fun acc v =>
      match v.id? with
      | some oid => if acc.any (fun u => u.id? == some oid) then acc else acc.push v
      | none => acc.push v) #[]
  else Id.run do
    let mut seen : Std.HashSet ObjectId := Std.HashSet.emptyWithCapacity views.size
    let mut acc : Array ObjectView := Array.mkEmpty views.size
    for v in views do
      match v.id? with
      | some oid =>
        if !seen.contains oid then
          seen := seen.insert oid
          acc := acc.push v
      | none => acc := acc.push v
    return acc

/-- Active board state to read live object characteristics from (`lookBackState?` when set). -/
@[inline] def boardState (g : Game) (env : EvalEnv) : Game :=
  env.lookBackState?.getD g

/-- Resolve an `ObjectId` to a live `GameObject` in `boardState`, falling back
to explicit LKI snapshots in `env` (`sourceSnapshot`, `triggerSubjectSnapshot`,
`lkiObjects`) or `lastKnownBefore?` only when the object is no longer in
`boardState` (CR 113.7a / 400.7 / 608.2h). When explicit `env.lkiObjects` carries
a frozen trigger-time snapshot for `oid` (e.g. a losing player's permanents),
prefer it so copiable values and controller match the triggering moment. -/
def resolveObjectView? (g : Game) (env : EvalEnv) (oid : ObjectId) : Option ObjectView :=
  match (env.lkiObjects.find? (·.1 == oid)).map Prod.snd with
  | some eo => some (.lki eo)
  | none =>
    let st := boardState g env
    match st.findLiveSourceObject? oid with
    | some o => some (.live o)
    | none =>
      match env.lkiOf? oid with
      | some eo => some (.lki eo)
      | none => (st.lastKnownBefore? oid).map ObjectView.lki

/-- Resolve an `ObjectRef` to its `ObjectView`s under `ops`. -/
def resolveRefViewsWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (ref : ObjectRef) :
    Array ObjectView :=
  match ref with
  | .this =>
    match ops.sourceObj? with
    | some src => #[.live src]
    | none =>
      match env.sourceId with
      | some sid =>
        match resolveObjectView? g env sid with
        | some v => #[v]
        | none => match env.sourceSnapshot with | some eo => #[.lki eo] | none => #[]
      | none => match env.sourceSnapshot with | some eo => #[.lki eo] | none => #[]
  | .target slot =>
    let ts := env.targetSlots[slot]?.getD #[]
    ts.filterMap fun
      | .permanent oid | .card oid => resolveObjectView? g env oid
      | .player _ => none
  | .attachedHost =>
    match ops.sourceObj? with
    | some src =>
      match src.attachedTo.bind (resolveObjectView? g env) with
      | some host => #[host]
      | none => #[]
    | none =>
      let st := boardState g env
      let attachedHostId? : Option ObjectId :=
        match env.sourceId with
        | some sid =>
          match st.findLiveSourceObject? sid with
          | some src =>
            if src.isOnBattlefield then src.attachedTo
            else ((st.lastKnownBefore? sid).orElse (fun _ => env.lkiOf? sid)).bind (·.attachedTo)
          | none =>
            ((st.lastKnownBefore? sid).orElse (fun _ => env.lkiOf? sid)).bind (·.attachedTo)
        | none =>
          env.sourceSnapshot.bind (·.attachedTo)
      match attachedHostId?.bind (resolveObjectView? g env) with
      | some host => #[host]
      | none => #[]
  | .triggerSubject =>
    match ops.triggerSubjectObj? with
    | some s => #[.live s]
    | none =>
      if !env.triggerSubjectIds.isEmpty then
        env.triggerSubjectIds.filterMap (resolveObjectView? g env)
      else
        match env.triggerSubjectId with
        | some sid =>
          match resolveObjectView? g env sid with
          | some v => #[v]
          | none => match env.triggerSubjectSnapshot with | some eo => #[.lki eo] | none => #[]
        | none => match env.triggerSubjectSnapshot with | some eo => #[.lki eo] | none => #[]
  | .stepVar v =>
    match env.stepOutcome? v with
    | some out => out.objects.filterMap (resolveObjectView? g env)
    | none => #[]
  | .chosenObject =>
    let ids :=
      match ops.sourceObj? with
      | some src => src.linkedObjects
      | none =>
        let st := boardState g env
        match env.sourceId with
        | some sid => (st.findLiveSourceObject? sid).map GameObject.linkedObjects |>.getD #[]
        | none => #[]
    ids.filterMap (resolveObjectView? g env)
  | .candidate =>
    match ops.candidateView? with
    | some cv => #[cv]
    | none => #[]

/-- Resolve the `ObjectId`s associated with an `ObjectRef` under `ops`. -/
def resolveRefIdsWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv) (ref : ObjectRef) :
    Array ObjectId :=
  match ref with
  | .this =>
    match ops.sourceObj? with
    | some src => #[src.id]
    | none =>
      match env.sourceId with
      | some id => #[id]
      | none => match env.sourceSnapshot.bind (·.id) with | some id => #[id] | none => #[]
  | .target slot =>
    (env.targetSlots[slot]?.getD #[]).filterMap fun
      | .permanent oid | .card oid => some oid
      | .player _ => none
  | .attachedHost =>
    match ops.sourceObj? with
    | some src =>
      match src.attachedTo with
      | some hid => #[hid]
      | none => #[]
    | none => (resolveRefViewsWith ops g env .attachedHost).filterMap ObjectView.id?
  | .triggerSubject =>
    match ops.triggerSubjectObj? with
    | some s => #[s.id]
    | none =>
      if !env.triggerSubjectIds.isEmpty then env.triggerSubjectIds
      else
        match env.triggerSubjectId with
        | some id => #[id]
        | none => match env.triggerSubjectSnapshot.bind (·.id) with | some id => #[id] | none => #[]
  | .stepVar v =>
    (env.stepOutcome? v).map (·.objects) |>.getD #[]
  | .chosenObject =>
    match ops.sourceObj? with
    | some src => src.linkedObjects
    | none =>
      let st := boardState g env
      match env.sourceId with
      | some sid => (st.findLiveSourceObject? sid).map (·.linkedObjects) |>.getD #[]
      | none => #[]
  | .candidate =>
    match ops.candidateView?.bind ObjectView.id? with
    | some id => #[id]
    | none => #[]

/-- Source permanent/object view for `.chosenOnSource` references (CR 614.12). -/
def sourceViewWith? (ops : CharacteristicOps) (g : Game) (env : EvalEnv) : Option ObjectView :=
  match ops.sourceObj? with
  | some src => some (.live src)
  | none =>
    match env.sourceId with
    | some sid => resolveObjectView? g env sid
    | none => env.sourceSnapshot.map ObjectView.lki

/-! ### `ObjectView` Characteristic Accessors (Live Layers 1–7d & LKI `EventObject`) -/

def viewController? (st : Game) : ObjectView → Option PlayerId
  | .live o => st.controllerOf o
  | .lki eo => eo.controller

/-- Single display/log name of `v`. Rules name comparisons and aggregations
(CR 201.2a / 709.4a / 709.5) must use `viewNames` instead. -/
def viewName (st : Game) : ObjectView → String
  | .live o => st.name o
  | .lki eo => eo.name

/-- All non-empty names currently had by `v` (CR 201.2a / 708.2a / 709.4a / 709.5):
face-down permanents and fully-locked Rooms have `#[]`, a battlefield Room with both
doors unlocked has both half names, and Layer 3 `setName` overrides the base name. -/
def viewNames (st : Game) : ObjectView → Array String
  | .live o => st.effectiveNames o
  | .lki eo => eo.effectiveNames

def viewTypes (st : Game) : ObjectView → Array CardType
  | .live o => st.types o
  | .lki eo => eo.types

def viewSupertypes (st : Game) : ObjectView → Array Supertype
  | .live o => st.supertypes o
  | .lki eo => eo.supertypes

def viewSubtypes (st : Game) : ObjectView → Array CardSubtype
  | .live o => st.subtypes o
  | .lki eo => eo.subtypes

def viewHasSubtype (st : Game) (v : ObjectView) (sub : CardSubtype) : Bool :=
  match v with
  | .live o => st.hasSubtype o sub
  | .lki eo => eo.subtypes.contains sub

def viewColorsWith (ops : CharacteristicOps) (st : Game) : ObjectView → ColorSet
  | .live o => if o.isLkiSnapshot then o.printed.colors else ops.colorOf st o
  | .lki eo => eo.colors

def viewIsToken : ObjectView → Bool
  | .live o => o.printed.isToken
  | .lki eo => eo.token

def viewIsFaceDown : ObjectView → Bool
  | .live o => o.status.faceDown
  | .lki eo => eo.faceDown

def viewIsCopy (st : Game) : ObjectView → Bool
  | .live o => o.isCopy || st.hasActiveCopy o
  | .lki eo => eo.isCopy

def viewIsCommander : ObjectView → Bool
  | .live o => o.isCommander
  | .lki eo => eo.isCommander

/-- Whether `v` is an activated, triggered, or delayed-triggered ability on the stack
(not a spell or card; CR 112.1 / 113.1). -/
def viewIsStackAbility (st : Game) : ObjectView → Bool
  | .live o =>
    o.abilityEffect.isSome || o.triggeredAbility.isSome || o.isReflexive ||
      (o.zone == .stack && st.stack.any (fun e => e.objectId == o.id && e.delayedTrigger.isSome))
  | .lki eo => eo.zone == .stack && eo.types.isEmpty

/-- Whether `v` is represented by a card (not a token, stack ability, emblem, or
non-card copy; CR 108.2 / 111.6 / 114.4 / 406.3 / 707.10 / 707.12). -/
def viewIsCard (st : Game) : ObjectView → Bool
  | .live o =>
    !o.printed.isToken && !o.isCopy && !viewIsStackAbility st (.live o) &&
      (o.zone != .command || !(st.types o).isEmpty) &&
      (Game.isFaceDownExiled o || !(st.types o).isEmpty)
  | .lki eo =>
    !eo.token && !(eo.zone != .battlefield && eo.isCopy) &&
      ((eo.zone == .exile && eo.faceDown) || !eo.types.isEmpty)

/-- Whether `v` is a permanent card (a card with at least one permanent card type;
CR 110.4a / 108.2 / 111.6). Tokens are never permanent cards. -/
def viewIsPermanentCard (st : Game) (v : ObjectView) : Bool :=
  viewIsCard st v && (viewTypes st v).any CardType.isPermanentType

/-- Whether `v` is a spell on the stack (a card or copy of a card on the stack,
never an ability; CR 112.1). -/
def viewIsSpell (st : Game) : ObjectView → Bool
  | .live o =>
    o.zone == .stack && !viewIsStackAbility st (.live o) && !(st.types o).isEmpty
  | .lki eo =>
    eo.zone == .stack && !eo.types.isEmpty

/-- Whether `v` is a modal spell on the stack (CR 700.2 / Riku of Many Paths). -/
def viewIsModalSpell (st : Game) (v : ObjectView) : Bool :=
  viewIsSpell st v &&
    match v with
    | .live o => (st.baseCard o).isModal
    | .lki eo =>
      match eo.copiable with
      | some c => c.isModal
      | none =>
        match eo.id.bind st.findObject? with
        | some o => (st.baseCard o).isModal
        | none => false

def viewTapped : ObjectView → Bool
  | .live o => o.status.tapped
  | .lki eo => eo.tapped

def viewPhasedOut : ObjectView → Bool
  | .live o => o.status.phasedOut
  | .lki eo => eo.phasedOut

def viewAttachedTo? : ObjectView → Option ObjectId
  | .live o => o.attachedTo
  | .lki eo => eo.attachedTo

def viewAttachedToPlayer? : ObjectView → Option PlayerId
  | .live o => o.attachedToPlayer
  | .lki eo => eo.attachedToPlayer

def viewNotedManaType? : ObjectView → Option ManaType
  | .live o => o.status.notedManaType
  | .lki eo => eo.notedManaType

def viewChosenSubtype? : ObjectView → Option CardSubtype
  | .live o => o.status.chosenCreatureType.orElse (fun _ => o.status.chosenPlaneswalkerType)
  | .lki eo => eo.chosenCreatureType.orElse (fun _ => eo.chosenPlaneswalkerType)

def viewChosenColor? : ObjectView → Option Color
  | .live o => o.status.chosenColor
  | .lki eo => eo.chosenColor

def viewChosenCardType? : ObjectView → Option CardType
  | .live o => o.status.chosenCardType
  | .lki eo => eo.chosenCardType

def viewChosenName? : ObjectView → Option String
  | .live o => o.status.chosenName
  | .lki eo => eo.chosenName

def viewChosenOdd? : ObjectView → Option Bool
  | .live o => o.status.chosenOdd
  | .lki eo => eo.chosenOdd

def viewChosenAnchor? : ObjectView → Option String
  | .live o => o.status.chosenAnchor
  | .lki eo => eo.chosenAnchor

def viewChosenNumber? : ObjectView → Option Int
  | .live o => o.status.chosenNumber
  | .lki eo => eo.chosenNumber

def viewEtbLifePaid? : ObjectView → Option Nat
  | .live o => o.status.etbLifePaid
  | .lki eo => eo.etbLifePaid

def viewChosenPlayer? : ObjectView → Option PlayerId
  | .live o => o.status.chosenPlayer
  | .lki eo => eo.chosenPlayer

def viewSecondChosenPlayer? : ObjectView → Option PlayerId
  | .live o => o.status.secondChosenPlayer
  | .lki eo => eo.secondChosenPlayer

def viewCounterCount (v : ObjectView) (kind? : Option CounterKind) : Nat :=
  let bag : CounterBag :=
    match v with
    | .live o => o.status.counters
    | .lki eo => eo.counters
  match kind? with
  | some k => bag.count k
  | none => bag.foldl (fun acc (_, n) => acc + n) 0

/-- Numeric stat of `v` under `ops`, returning `none` when `v` does not have that
characteristic (CR 208.3 / 209.1 / 210.1 / 707.2). -/
def viewStatWith? (ops : CharacteristicOps) (st : Game) (v : ObjectView) (kind : StatKind) :
    Option Int :=
  match v, kind with
  | .live o, .power =>
    let hasStat := st.isCreature o || (o.zone != .battlefield && (st.baseCard o).power.isSome)
    if !hasStat then none
    else if o.isLkiSnapshot then o.printed.powerValue
    else match ops.ptOf? with
      | some f => some (f st o).1
      | none =>
        let bc := st.baseCard o
        some (if o.status.faceDown && o.isOnBattlefield then 2 else bc.powerValue.getD 0)
  | .lki eo, .power =>
    if eo.hasType .creature then eo.power
    else if eo.zone != .battlefield &&
        !(eo.faceDown && eo.zone == .stack) &&
        ((eo.copiable.orElse (fun _ => eo.printed)).bind (·.power)).isSome then
      eo.power.orElse (fun _ => (eo.copiable.orElse (fun _ => eo.printed)).bind (·.powerValue))
    else none
  | .live o, .toughness =>
    let hasStat := st.isCreature o || (o.zone != .battlefield && (st.baseCard o).toughness.isSome)
    if !hasStat then none
    else if o.isLkiSnapshot then o.printed.toughnessValue
    else match ops.ptOf? with
      | some f => some (f st o).2
      | none =>
        let bc := st.baseCard o
        some (if o.status.faceDown && o.isOnBattlefield then 2 else bc.toughnessValue.getD 0)
  | .lki eo, .toughness =>
    if eo.hasType .creature then eo.toughness
    else if eo.zone != .battlefield &&
        !(eo.faceDown && eo.zone == .stack) &&
        ((eo.copiable.orElse (fun _ => eo.printed)).bind (·.toughness)).isSome then
      eo.toughness.orElse (fun _ => (eo.copiable.orElse (fun _ => eo.printed)).bind (·.toughnessValue))
    else none
  | .live o, .manaValue => some (Int.ofNat (st.objectManaValue o))
  | .lki eo, .manaValue => some (Int.ofNat eo.manaValue)
  | .live o, .loyalty =>
    if o.zone == .battlefield && st.isPlaneswalker o then
      some (Int.ofNat o.status.loyaltyCounters)
    else (st.baseCard o).loyalty
  | .lki eo, .loyalty =>
    if eo.zone == .battlefield && eo.hasType .planeswalker then
      some (Int.ofNat (eo.counters.count .loyalty))
    else eo.loyalty.map Int.ofNat
  | .live o, .defense => ((st.baseCard o).defense).map Int.ofNat
  | .lki eo, .defense =>
    if eo.faceDown && (eo.zone == .battlefield || eo.zone == .stack) then none
    else ((eo.copiable.orElse (fun _ => eo.printed)).bind (·.defense)).map Int.ofNat
  | .live o, .powerPlusToughness =>
    let hasP := st.isCreature o || (o.zone != .battlefield && (st.baseCard o).power.isSome)
    let hasT := st.isCreature o || (o.zone != .battlefield && (st.baseCard o).toughness.isSome)
    if !hasP || !hasT then none
    else if o.isLkiSnapshot then
      match o.printed.powerValue, o.printed.toughnessValue with
      | some p, some t => some (p + t)
      | _, _ => none
    else match ops.ptOf? with
      | some f =>
        let (p, t) := f st o
        some (p + t)
      | none =>
        let bc := st.baseCard o
        let p := if o.status.faceDown && o.isOnBattlefield then 2 else bc.powerValue.getD 0
        let t := if o.status.faceDown && o.isOnBattlefield then 2 else bc.toughnessValue.getD 0
        some (p + t)
  | .lki eo, .powerPlusToughness =>
    let p? :=
      if eo.hasType .creature then eo.power
      else if eo.zone != .battlefield &&
          !(eo.faceDown && eo.zone == .stack) &&
          ((eo.copiable.orElse (fun _ => eo.printed)).bind (·.power)).isSome then
        eo.power.orElse (fun _ => (eo.copiable.orElse (fun _ => eo.printed)).bind (·.powerValue))
      else none
    let t? :=
      if eo.hasType .creature then eo.toughness
      else if eo.zone != .battlefield &&
          !(eo.faceDown && eo.zone == .stack) &&
          ((eo.copiable.orElse (fun _ => eo.printed)).bind (·.toughness)).isSome then
        eo.toughness.orElse (fun _ => (eo.copiable.orElse (fun _ => eo.printed)).bind (·.toughnessValue))
      else none
    match p?, t? with
    | some p, some t => some (p + t)
    | _, _ => none
  | .live o, .toxicTotal =>
    let kws :=
      if o.isLkiSnapshot then o.printed.keywords
      else match ops.kwOf? with
        | some f => f st o
        | none => st.baseKeywordsWithCounters o
    some (Int.ofNat (KeywordAbility.toxicTotal kws))
  | .lki eo, .toxicTotal =>
    some (Int.ofNat eo.toxic)

/-- Mana cost of `v` for devotion / mana-symbol counting (CR 202.1 / 700.5 / 708.2a). -/
def viewManaCost (st : Game) : ObjectView → ManaCost
  | .live o =>
    if o.isOnBattlefield && o.status.faceDown then ManaCost.empty
    else (st.copiableValues o).manaCost
  | .lki eo =>
    if eo.faceDown && (eo.zone == .battlefield || eo.zone == .stack) then ManaCost.empty
    else ((eo.copiable.orElse (fun _ => eo.printed)).map (·.manaCost)).getD ManaCost.empty

/-- Evaluate the base power/toughness (after Layer 7a/7b, before 7c/7d) or other
characteristic of `v` (CR 208.1 / 613.4a–b). -/
def viewBaseStatWith? (ops : CharacteristicOps) (st : Game) (v : ObjectView) (kind : StatKind) :
    Option Int :=
  let basePower? : Option Int :=
    match v with
    | .live o =>
      let hasStat := st.isCreature o || (o.zone != .battlefield && (st.baseCard o).power.isSome)
      if !hasStat then none
      else if o.isLkiSnapshot then o.printed.powerValue
      else match ops.basePtOf? with
        | some f => some (f st o).1
        | none =>
          let bc := st.baseCard o
          some (if o.status.faceDown && o.isOnBattlefield then 2 else bc.powerValue.getD 0)
    | .lki eo =>
      eo.basePower.orElse fun _ =>
        if eo.hasType .creature then
          (eo.copiable.orElse (fun _ => eo.printed)).bind (·.powerValue) |>.orElse fun _ => eo.power
        else none
  let baseToughness? : Option Int :=
    match v with
    | .live o =>
      let hasStat := st.isCreature o || (o.zone != .battlefield && (st.baseCard o).toughness.isSome)
      if !hasStat then none
      else if o.isLkiSnapshot then o.printed.toughnessValue
      else match ops.basePtOf? with
        | some f => some (f st o).2
        | none =>
          let bc := st.baseCard o
          some (if o.status.faceDown && o.isOnBattlefield then 2 else bc.toughnessValue.getD 0)
    | .lki eo =>
      eo.baseToughness.orElse fun _ =>
        if eo.hasType .creature then
          (eo.copiable.orElse (fun _ => eo.printed)).bind (·.toughnessValue) |>.orElse fun _ => eo.toughness
        else none
  match kind with
  | .power => basePower?
  | .toughness => baseToughness?
  | .powerPlusToughness =>
    match basePower?, baseToughness? with
    | some p, some t => some (p + t)
    | _, _ => none
  | _ => viewStatWith? ops st v kind

/-- Whether `v` currently has keyword `kw` under `ops` (CR 613.1f / 702). -/
def viewHasKeywordWith (ops : CharacteristicOps) (st : Game) (v : ObjectView) (kw : KeywordTag) :
    Bool :=
  match v with
  | .live o =>
    if o.isLkiSnapshot then Game.staticLkiHasKeyword o kw
    else
      let kws :=
        match ops.kwOf? with
        | some f => f st o
        | none => st.baseKeywordsWithCounters o
      if KeywordAbility.hasTag kws kw then true
      else
        match ops.hasKwExtra? with
        | some f => f st o kw
        | none =>
          match kw with
          | .param .ward => !(KeywordAbility.wardCosts kws).isEmpty
          | .param .equip =>
            !Game.isFaceDownMasked o && (st.baseCard o).allActivatedAbilities.any (·.isEquip)
          | .param .fortify =>
            !Game.isFaceDownMasked o && (st.baseCard o).allActivatedAbilities.any (·.isFortify)
          | .param .auraSwap =>
            !Game.isFaceDownMasked o && (st.baseCard o).allActivatedAbilities.any (·.isAuraSwap)
          | _ => false
  | .lki eo =>
    if KeywordAbility.hasTag eo.keywords kw then true
    else
      let masked := eo.faceDown && (eo.zone == .battlefield || eo.zone == .stack)
      let retains := eo.retainsPrintedAbilities.getD (!masked)
      let bc? := if masked then none else eo.copiable.orElse (fun _ => eo.printed)
      match kw with
      | .simple .changeling => eo.changeling
      | .param .toxic => eo.toxic > 0
      | .param .ward => !eo.wardCosts.isEmpty
      | .param .equip =>
        (retains && bc?.any (fun c => c.allActivatedAbilities.any (·.isEquip))) ||
          (eo.activatedAbilities.getD #[]).any (·.isEquip)
      | .param .fortify =>
        (retains && bc?.any (fun c => c.allActivatedAbilities.any (·.isFortify))) ||
          (eo.activatedAbilities.getD #[]).any (·.isFortify)
      | .param .auraSwap =>
        (retains && bc?.any (fun c => c.allActivatedAbilities.any (·.isAuraSwap))) ||
          (eo.activatedAbilities.getD #[]).any (·.isAuraSwap)
      | _ => false

def viewHasDesignation (st : Game) (v : ObjectView) (tag : PermanentDesignationTag) : Bool :=
  match v, tag with
  | .live o, .ringBearer =>
    if o.isLkiSnapshot then (o.lkiLayer6.map (·.ringBearer)).getD false
    else st.isAnyRingBearer o
  | .lki eo, .ringBearer => eo.ringBearer
  | .live o, .goaded => o.status.goaded || o.lkiLayer6.any (·.goaded)
  | .lki eo, .goaded => eo.goaded || !eo.goadedBy.isEmpty
  | .live o, .prepared => o.status.prepared
  | .lki eo, .prepared =>
    match if eo.copiable.isSome then none else eo.id.bind st.wasPreparedAtDeparture? with
    | some p => p
    | none => eo.prepared
  | .live o, .harnessed => o.status.harnessed
  | .lki eo, .harnessed => eo.harnessed
  | .live o, .saddled => o.status.saddled
  | .lki eo, .saddled => eo.saddled
  | .live o, .solved => o.status.solved
  | .lki eo, .solved => eo.solved
  | .live o, .suspected => o.status.suspected
  | .lki eo, .suspected => eo.suspected
  | .live o, .monstrous => o.status.monstrous
  | .lki eo, .monstrous => eo.monstrous
  | .live o, .renowned => o.status.renowned
  | .lki eo, .renowned => eo.renowned
  | .live o, .classLevel lvl => o.status.classLevel ≥ lvl
  | .lki eo, .classLevel lvl => eo.classLevel ≥ lvl
  | .live o, .echoUnpaid => o.status.echoUnpaid
  | .lki eo, .echoUnpaid => eo.echoUnpaid

/-- Whether `pred` explicitly requests phased-out permanents (CR 702.26b). -/
def predMentionsPhasedOut : ObjectPred → Bool
  | .phasedOut true => true
  | .all ps | .any ps => ps.attach.any fun ⟨p, _⟩ => predMentionsPhasedOut p
  | _ => false
termination_by pred => sizeOf pred

/-- Whether concrete zone `z` has kind `zk` and, when `owner?` is specified, belongs to that player. -/
def zoneMatchesKindAndOwner (z : Zone) (zk : ZoneKind) (owner? : Option PlayerId := none) : Bool :=
  z.kind == zk &&
    match owner? with
    | none => true
    | some p => z == zk.toZone p

/-- Whether `oid` (or the stack spell it resolved from, CR 400.7d) was cast from a zone
of kind `zk` (optionally owned by `owner?`, and not an uncast stack copy, CR 707.10). -/
def objectCastFrom (events : Array GameEvent) (oid : ObjectId) (zk : ZoneKind)
    (isCopy : Bool := false) (owner? : Option PlayerId := none) : Bool :=
  if isCopy || GameEvent.isUncastStackCopy events oid then false
  else
    let sid := GameEvent.stackSpellIdOf events oid
    if GameEvent.isUncastStackCopy events sid then false
    else
      events.any fun e =>
        match e.change with
        | .rules (.cast (.spellCast s _ fromZ)) =>
          (s.id == some sid || s.id == some oid) && zoneMatchesKindAndOwner fromZ zk owner?
        | .rules (.cast (.proposed obj _ fromZ way)) =>
          (obj == sid || obj == oid) &&
            (zoneMatchesKindAndOwner fromZ zk owner? ||
              (owner?.isNone && zk == .graveyard && way == .alternative "flashback"))
        | .rules (.zone (.moved _ after fromZ .stack .cast ..)) =>
          (after.id == some sid || after.id == some oid) && zoneMatchesKindAndOwner fromZ zk owner?
        | _ => false

/-- Mana units recorded as spent to cast `oid` (or the spell it resolved from, CR 400.7d). -/
def manaUnitsSpentOn (events : Array GameEvent) (oid : ObjectId) : Array ManaUnit :=
  let spellId := GameEvent.stackSpellIdOf events oid
  if GameEvent.isUncastStackCopy events spellId || GameEvent.isUncastStackCopy events oid then #[]
  else
    let bound := GameEvent.castEventBound events spellId
    (events.extract 0 bound).foldl (fun acc e =>
      match e.change, e.cause? with
      | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
        if forObj == some spellId || oid? == some spellId then acc ++ units else acc
      | .rules (.player (.manaSpent _ units forObj)), _ =>
        if forObj == some spellId then acc ++ units else acc
      | _, _ => acc) #[]

/-- Mana units recorded as spent to activate non-mana ability `abilityObjId`
(CR 106.6 / 602.2b, e.g. Mr. House, President and CEO). Copies of activated
abilities on the stack were not activated by paying mana (CR 707.10) and return `#[]`. -/
def manaUnitsSpentOnActivation (events : Array GameEvent) (abilityObjId : ObjectId) : Array ManaUnit :=
  if GameEvent.isUncastStackCopy events abilityObjId then #[]
  else
    let bound :=
      match events.findIdx? (fun e =>
        match e.change with
        | .rules (.cast (.abilityActivated ab ..)) => ab == abilityObjId
        | _ => false) with
      | some idx => idx
      | none => events.size
    (events.extract 0 bound).foldl (fun acc e =>
      match e.change, e.cause? with
      | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
        if forObj == some abilityObjId || oid? == some abilityObjId then acc ++ units else acc
      | .rules (.player (.manaSpent _ units forObj)), _ =>
        if forObj == some abilityObjId then acc ++ units else acc
      | _, _ => acc) #[]

/-- Another player (distinct from the spell's caster) who spent mana to cast `oid`
via Assist (CR 702.132 / Yume, Chronicler of Valor), if any. -/
def manaSpentByAnotherPlayer? (events : Array GameEvent) (oid : ObjectId)
    (caster? : Option PlayerId := none) : Option PlayerId :=
  let spellId := GameEvent.stackSpellIdOf events oid
  if GameEvent.isUncastStackCopy events spellId || GameEvent.isUncastStackCopy events oid then none
  else
    let resolvedCaster? : Option PlayerId :=
      caster?.orElse fun _ =>
        events.findSomeRev? fun e =>
          match e.change with
          | .rules (.cast (.spellCast s p _)) => if s.id == some spellId then some p else none
          | .rules (.cast (.proposed obj p _ _)) => if obj == spellId then some p else none
          | _ => none
    let bound := GameEvent.castEventBound events spellId
    (events.extract 0 bound).findSomeRev? fun e =>
      match e.change, e.cause? with
      | .rules (.player (.manaSpent payer units forObj)), some (.costPayment .mana _ oid?) =>
        if !units.isEmpty && (forObj == some spellId || oid? == some spellId) &&
            resolvedCaster?.all (· != payer) then some payer
        else none
      | .rules (.player (.manaSpent payer units forObj)), _ =>
        if !units.isEmpty && forObj == some spellId &&
            resolvedCaster?.all (· != payer) then some payer
        else none
      | _, _ => none

/-- Evaluate a `PlayerMetric` for a single player `p` using per-turn event bounds. -/
def evalPlayerMetricSingleWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (m : PlayerMetric) (p : PlayerId) : Int :=
  let st := boardState g env
  let pl? := st.findPlayer? p
  let (lo, hi) := st.turnEventRange st.turnNumber
  match m with
  | .life => (pl?.map (·.life)).getD 0
  | .handSize =>
    match pl? with
    | some pl => Int.ofNat (pl.hand.filter (fun id => (st.findObject? id).any Game.isDiscardableCard)).size
    | none => 0
  | .librarySize => Int.ofNat ((pl?.map (·.library.size)).getD 0)
  | .graveyardSize =>
    match pl? with
    | some pl => Int.ofNat (pl.graveyard.filter (fun id => (st.findObject? id).any Game.isDiscardableCard)).size
    | none => 0
  | .landsPlayedThisTurn => Int.ofNat (GameEvent.landsPlayed st.events st.turnNumber p lo hi)
  | .landsEnteredThisTurn => Int.ofNat (GameEvent.landsEnteredUnderControl st.events st.turnNumber p lo hi)
  | .spellsCastThisTurn => Int.ofNat (GameEvent.spellsCast st.events st.turnNumber p lo hi)
  | .dilemmasFacedThisTurn => Int.ofNat (GameEvent.dilemmasFaced st.events st.turnNumber p lo hi)
  | .timesDescendedThisTurn => Int.ofNat (GameEvent.timesDescended st.events st.turnNumber p lo hi)
  | .spellsCastThisGame => Int.ofNat (GameEvent.spellsCastThisGame st.currentGameEvents p)
  | .extraTurnsBegunThisGame => Int.ofNat (GameEvent.extraTurnsBegunThisGame st.currentGameEvents p)
  | .timesRingTemptedThisGame =>
    Int.ofNat (st.currentGameEvents.foldl (fun n e =>
      match e.change with
      | .rules (.player (.ringTempted q _ _)) => if q == p then n + 1 else n
      | _ => n) 0)
  | .turnsTakenThisGame =>
    let sameTeam (a b : PlayerId) : Bool := a == b || st.areTeammates a b
    let gameEvs := st.currentGameEvents
    let logged := GameEvent.turnsBegunThisGame gameEvs p sameTeam
    let hasTurn1Log := gameEvs.any fun e =>
      e.turn == 1 && match e.change with | .rules (.turn (.turnBegan _ _)) => true | _ => false
    let turn1Bonus : Nat :=
      if hasTurn1Log then 0
      else
        let anyTurnBegan := gameEvs.any fun e =>
          match e.change with | .rules (.turn (.turnBegan _ _)) => true | _ => false
        let t1Player := if st.turnNumber == 1 && !anyTurnBegan then st.activePlayer else st.startingPlayer
        if sameTeam t1Player p then 1 else 0
    Int.ofNat (logged + turn1Bonus)
  | .cardsDrawnThisTurn => Int.ofNat (GameEvent.draws st.events st.turnNumber p lo hi)
  | .cardsDiscardedThisTurn =>
    Int.ofNat (GameEvent.foldTurnRange st.events st.turnNumber 0 (fun n e =>
      match e.change with
      | .rules (.zone (.moved _ _ (.hand q) _ .discard _ _ _)) => if q == p then n + 1 else n
      | _ => n) lo hi)
  | .cardsMilledThisTurn =>
    Int.ofNat (GameEvent.foldTurnRange st.events st.turnNumber 0 (fun n e =>
      match e.change with
      | .rules (.zone (.moved _ _ (.library q) _ .mill _ _ _)) => if q == p then n + 1 else n
      | _ => n) lo hi)
  | .totalCounters =>
    match pl? with
    | some pl => Int.ofNat (pl.counters.foldl (fun acc (_, cnt) => acc + cnt) 0)
    | none => 0
  | .cardsPutIntoGraveyardThisTurn =>
    Int.ofNat (GameEvent.foldTurnRange st.events st.turnNumber 0 (fun n e =>
      match e.change with
      | .rules (.zone (.moved before after fromZ (.graveyard q) ..)) =>
        if q == p && !before.token && !after.token &&
            (match fromZ with | .graveyard _ => false | _ => true) then n + 1
        else n
      | _ => n) lo hi)
  | .otherSpellsManaValueThisTurn =>
    let selfSpellId? : Option ObjectId :=
      match ops.sourceObj? with
      | some src => some (GameEvent.stackSpellIdOf st.events src.id)
      | none =>
        ((env.sourceId.orElse (fun _ => env.sourceSnapshot.bind (·.id))).map
          (GameEvent.stackSpellIdOf st.events)).orElse (fun _ => st.resolvingSpell)
    let (sumOther, matchedSelf, hasUnidentified) :=
      GameEvent.foldTurnRange st.events st.turnNumber (0, false, false) (fun (acc, matched, unid) e =>
        match e.change with
        | .rules (.cast (.spellCast spellSnap q _)) =>
          if q == p then
            if selfSpellId?.isSome && spellSnap.id == selfSpellId? then
              (acc, true, unid)
            else
              (acc + spellSnap.manaValue, matched, unid || spellSnap.id.isNone)
          else (acc, matched, unid)
        | _ => (acc, matched, unid)) lo hi
    let ownFallback :=
      if !matchedSelf && hasUnidentified then
        match selfSpellId?.bind st.findObject? with
        | some spell =>
          if spell.zone == .stack && !spell.isCopy && st.controllerOf spell == some p &&
              !st.proposedSpell.any (·.spellId == spell.id) then
            st.objectManaValue spell
          else 0
        | none => 0
      else 0
    Int.ofNat (sumOther - ownFallback)
  | .lifeGainedThisTurn => Int.ofNat (GameEvent.lifeGained st.events st.turnNumber p lo hi)
  | .lifeLostThisTurn => Int.ofNat (GameEvent.lifeLost st.events st.turnNumber p lo hi)
  | .unspentMana => Int.ofNat ((pl?.map (·.manaPool.total)).getD 0)
  | .poisonCounters => Int.ofNat ((pl?.map (·.poison)).getD 0)
  | .opponentsCount => Int.ofNat (st.livingOpponents p).size
  | .opponentsAttackedThisTurn => Int.ofNat (st.opponentsAttackedThisTurn p)
  | .opponentsAttackedThisCombat => Int.ofNat (st.opponentsAttackedThisCombat p)
  | .opponentsDealtCombatDamageThisTurn => Int.ofNat (st.opponentsDealtCombatDamageThisTurn p)
  | .opponentsWhoLostLifeThisTurn =>
    -- MKM Ruling 11503 (Teysa, Opulent Oligarch): include opponents who lost life this turn
    -- even if they have since lost or left the game.
    Int.ofNat (st.players.foldl (fun acc q =>
      if q.id != p && !st.areTeammates p q.id &&
          GameEvent.lifeLost st.events st.turnNumber q.id lo hi > 0 then acc + 1 else acc) 0)
  | .damageDealtToOpponentsThisTurn =>
    Int.ofNat (GameEvent.damageDealtToPlayersThisTurn st.events st.turnNumber
      (fun q => q != p && !st.areTeammates p q) lo hi)
  | .damageDealtThisTurn =>
    Int.ofNat (GameEvent.damageDealtToPlayersThisTurn st.events st.turnNumber (· == p) lo hi)
  | .speed => Int.ofNat ((pl?.map (·.speedValue)).getD 0)
  | .startingDeckSize => Int.ofNat ((pl?.map (·.startingDeckSize)).getD 0)
  | .startingLife => (pl?.map (·.startingLife)).getD 0
  | .commanderCastCount =>
    Int.ofNat (st.currentGameEvents.foldl (fun n e =>
      match e.change with
      | .rules (.cast (.spellCast spellSnap q .command)) =>
        if q == p && spellSnap.isCommander then n + 1 else n
      | _ => n) 0)
  | .commanderColorIdentityCount =>
    match pl? with
    | some pl => if pl.hasCommander then Int.ofNat pl.commanderColorIdentity.count else 0
    | none => 0
  | .counterCount k => Int.ofNat ((pl?.map (·.counterCount k)).getD 0)
  | .countersLostThisTurn k => Int.ofNat (GameEvent.playerCountersRemoved st.events st.turnNumber p k lo hi)
  | .partySize => Int.ofNat (st.partySize p)
  | .unspentManaOfColor c =>
    match pl? with
    | some pl => Int.ofNat (pl.manaPool.units.filter (fun u => u.mana == .colored c)).size
    | none => 0
  | .one => 1

/-- Pre-resolved `.sameAs`/`.otherThan`/`.attachedTo` lookup tables hoisted once
before filtering a candidate collection in `.inZones`, `.filter`, and `.maxControlled`. -/
structure HoistedPredCtx where
  sameAsRefs : Array (ObjectRef × Array ObjectId) := #[]
  attachedHostIds : Array (ObjectExpr × Array ObjectId) := #[]
deriving Inhabited

def predHasHoistableRefs : ObjectPred → Bool
  | .sameAs _ | .otherThan _ | .attachedTo _ _ => true
  | .all ps | .any ps => ps.attach.any fun ⟨p, _⟩ => predHasHoistableRefs p
  | .not p => predHasHoistableRefs p
  | _ => false
termination_by pred => sizeOf pred

def collectHoistableRefs (pred : ObjectPred)
    (refs : Array ObjectRef) (hosts : Array ObjectExpr) :
    Array ObjectRef × Array ObjectExpr :=
  match pred with
  | .sameAs r | .otherThan r => (pushUnique refs r, hosts)
  | .attachedTo h _ => (refs, pushUnique hosts h)
  | .all ps | .any ps =>
    ps.attach.foldl (fun (rs, hs) ⟨p, _⟩ => collectHoistableRefs p rs hs) (refs, hosts)
  | .not p => collectHoistableRefs p refs hosts
  | _ => (refs, hosts)
termination_by sizeOf pred

private theorem mem_pushUnique {α : Type} [BEq α] {xs : Array α} {a x : α}
    (hx : x ∈ pushUnique xs a) : x ∈ xs ∨ x = a := by
  unfold pushUnique at hx
  split at hx
  · exact Or.inl hx
  · exact Array.mem_push.mp hx

theorem collectHoistableRefs_hosts_sizeOf_lt (pred : ObjectPred)
    (refs : Array ObjectRef) (hosts : Array ObjectExpr) :
    ∀ h ∈ (collectHoistableRefs pred refs hosts).2,
      h ∈ hosts ∨ sizeOf h < sizeOf pred := by
  cases pred with
  | sameAs _ =>
    simp only [collectHoistableRefs]; intro h hh; exact Or.inl hh
  | otherThan _ =>
    simp only [collectHoistableRefs]; intro h hh; exact Or.inl hh
  | attachedTo h0 _ =>
    simp only [collectHoistableRefs]
    intro h hh
    rcases mem_pushUnique hh with hh | rfl
    · exact Or.inl hh
    · right; simp +arith
  | not p =>
    simp only [collectHoistableRefs]
    intro h hh
    rcases collectHoistableRefs_hosts_sizeOf_lt p refs hosts h hh with hh | hlt
    · exact Or.inl hh
    · right; have : sizeOf p < sizeOf (ObjectPred.not p) := by simp +arith
      omega
  | all ps =>
    simp only [collectHoistableRefs, ← Array.foldl_toList]
    have hfold : ∀ (l : List { p : ObjectPred // p ∈ ps }) (rs : Array ObjectRef) (hs : Array ObjectExpr),
        (∀ h ∈ hs, h ∈ hosts ∨ sizeOf h < sizeOf (ObjectPred.all ps)) →
        ∀ h ∈ (l.foldl (fun (rs, hs) ⟨p, _⟩ => collectHoistableRefs p rs hs) (rs, hs)).2,
          h ∈ hosts ∨ sizeOf h < sizeOf (ObjectPred.all ps) := by
      intro l
      induction l with
      | nil => intro rs hs hinv; exact hinv
      | cons hd tl ih =>
        intro rs hs hinv
        apply ih
        intro h hh
        have hmem : sizeOf hd.1 < sizeOf ps := Array.sizeOf_lt_of_mem hd.2
        rcases collectHoistableRefs_hosts_sizeOf_lt hd.1 rs hs h hh with hh | hlt
        · exact hinv h hh
        · right
          have hps : sizeOf ps < sizeOf (ObjectPred.all ps) := by simp +arith
          omega
    exact hfold ps.attach.toList refs hosts (fun _ hh => Or.inl hh)
  | any ps =>
    simp only [collectHoistableRefs, ← Array.foldl_toList]
    have hfold : ∀ (l : List { p : ObjectPred // p ∈ ps }) (rs : Array ObjectRef) (hs : Array ObjectExpr),
        (∀ h ∈ hs, h ∈ hosts ∨ sizeOf h < sizeOf (ObjectPred.any ps)) →
        ∀ h ∈ (l.foldl (fun (rs, hs) ⟨p, _⟩ => collectHoistableRefs p rs hs) (rs, hs)).2,
          h ∈ hosts ∨ sizeOf h < sizeOf (ObjectPred.any ps) := by
      intro l
      induction l with
      | nil => intro rs hs hinv; exact hinv
      | cons hd tl ih =>
        intro rs hs hinv
        apply ih
        intro h hh
        have hmem : sizeOf hd.1 < sizeOf ps := Array.sizeOf_lt_of_mem hd.2
        rcases collectHoistableRefs_hosts_sizeOf_lt hd.1 rs hs h hh with hh | hlt
        · exact hinv h hh
        · right
          have hps : sizeOf ps < sizeOf (ObjectPred.any ps) := by simp +arith
          omega
    exact hfold ps.attach.toList refs hosts (fun _ hh => Or.inl hh)
  | _ =>
    simp only [collectHoistableRefs]; intro h hh; exact Or.inl hh
termination_by sizeOf pred

/-- Collect `.attachedTo hostExpr` host expressions conjoined at top level in `pred`. -/
def attachedToHostExprs : ObjectPred → Array ObjectExpr
  | .attachedTo h false => #[h]
  | .all ps => ps.attach.foldl (fun a ⟨p, _⟩ => a ++ attachedToHostExprs p) #[]
  | _ => #[]
termination_by pred => sizeOf pred

theorem attachedToHostExprs_sizeOf_lt (pred : ObjectPred) :
    ∀ h ∈ attachedToHostExprs pred, sizeOf h < sizeOf pred := by
  cases pred with
  | attachedTo h0 wasLki =>
    cases wasLki with
    | false =>
      simp only [attachedToHostExprs]
      intro h hh
      simp only [List.mem_toArray, List.mem_singleton] at hh
      subst hh
      simp +arith
    | true =>
      simp only [attachedToHostExprs]
      intro h hh
      simp at hh
  | all ps =>
    simp only [attachedToHostExprs, ← Array.foldl_toList]
    have hfold : ∀ (l : List { p : ObjectPred // p ∈ ps }) (acc : Array ObjectExpr),
        (∀ h ∈ acc, sizeOf h < sizeOf (ObjectPred.all ps)) →
        ∀ h ∈ l.foldl (fun a ⟨p, _⟩ => a ++ attachedToHostExprs p) acc,
          sizeOf h < sizeOf (ObjectPred.all ps) := by
      intro l
      induction l with
      | nil => intro acc hinv; exact hinv
      | cons hd tl ih =>
        intro acc hinv
        apply ih
        intro h hh
        rcases Array.mem_append.mp hh with hh | hh
        · exact hinv h hh
        · have hmem : sizeOf hd.1 < sizeOf ps := Array.sizeOf_lt_of_mem hd.2
          have hlt := attachedToHostExprs_sizeOf_lt hd.1 h hh
          have hps : sizeOf ps < sizeOf (ObjectPred.all ps) := by simp +arith
          omega
    exact hfold ps.attach.toList #[] (fun _ hh => by simp at hh)
  | _ =>
    simp only [attachedToHostExprs]; intro h hh; simp at hh
termination_by sizeOf pred


end EvalExpr
end Mtg.Engine
