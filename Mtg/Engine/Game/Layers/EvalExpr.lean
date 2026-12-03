import Std.Data.HashSet
import Mtg.Engine.Game.Layers.Base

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
    triggerPlayers := ctx.triggerPlayers
    chosenX := ctx.chosenX
    eventAmount := ctx.lastKnownPower.getD (Int.ofNat ctx.chosenX)
    stepEnv := g.currentStepEnv }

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
  kwOf? : Option (Game → GameObject → Array KeywordAbility) := none
  hasKwExtra? : Option (Game → GameObject → KeywordTag → Bool) := none
  ok : GameObject → Bool := fun _ => true
  sourceObj? : Option GameObject := none
  triggerSubjectObj? : Option GameObject := none
  lazyChosenX : Bool := false
  allRandomPlayers : Bool := false

private def pushUnique {α : Type} [BEq α] (acc : Array α) (x : α) : Array α :=
  if acc.contains x then acc else acc.push x

private def dedupViews (views : Array ObjectView) : Array ObjectView :=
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
`boardState` (CR 113.7a / 400.7 / 608.2h). `lookBackState?` selects the
CR 603.10 pre-event board. -/
def resolveObjectView? (g : Game) (env : EvalEnv) (oid : ObjectId) : Option ObjectView :=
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
      match env.sourceId.bind (resolveObjectView? g env) with
      | some (.live src) =>
        match src.attachedTo.bind (resolveObjectView? g env) with
        | some host => #[host]
        | none => #[]
      | some (.lki eo) =>
        match eo.attachedTo.bind (resolveObjectView? g env) with
        | some host => #[host]
        | none => #[]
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

/-- Source permanent/object view for `.chosenOnSource` references (CR 614.12). -/
private def sourceViewWith? (ops : CharacteristicOps) (g : Game) (env : EvalEnv) : Option ObjectView :=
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

def viewName (st : Game) : ObjectView → String
  | .live o => st.name o
  | .lki eo => eo.name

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
non-card copy; CR 108.2 / 111.6 / 114.4 / 707.10 / 707.12). -/
def viewIsCard (st : Game) : ObjectView → Bool
  | .live o =>
    !o.printed.isToken && !o.isCopy && !viewIsStackAbility st (.live o) &&
      (o.zone != .command || !(st.types o).isEmpty) && !(st.types o).isEmpty
  | .lki eo =>
    !eo.token && !(eo.zone != .battlefield && eo.isCopy) && !eo.types.isEmpty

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

def viewTapped : ObjectView → Bool
  | .live o => o.status.tapped
  | .lki eo => eo.tapped

def viewPhasedOut : ObjectView → Bool
  | .live o => o.status.phasedOut
  | .lki eo => eo.phasedOut

def viewAttachedTo? : ObjectView → Option ObjectId
  | .live o => o.attachedTo
  | .lki eo => eo.attachedTo

def viewChosenSubtype? : ObjectView → Option CardSubtype
  | .live o => o.status.chosenCreatureType
  | .lki eo => eo.chosenCreatureType

def viewChosenColor? : ObjectView → Option Color
  | .live o => o.status.chosenColor
  | .lki eo => eo.chosenColor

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

/-- Mana cost of `v` for devotion / mana-symbol counting (CR 202.1 / 700.5 / 708.2a). -/
def viewManaCost (st : Game) : ObjectView → ManaCost
  | .live o =>
    if o.isOnBattlefield && o.status.faceDown then ManaCost.empty
    else (st.copiableValues o).manaCost
  | .lki eo =>
    if eo.faceDown && (eo.zone == .battlefield || eo.zone == .stack) then ManaCost.empty
    else ((eo.copiable.orElse (fun _ => eo.printed)).map (·.manaCost)).getD ManaCost.empty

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

/-- Whether `pred` explicitly requests phased-out permanents (CR 702.26b). -/
partial def predMentionsPhasedOut : ObjectPred → Bool
  | .phasedOut true => true
  | .all ps | .any ps => ps.any predMentionsPhasedOut
  | _ => false

/-- Whether `oid` (or the stack spell it resolved from, CR 400.7d) was cast from a zone
of kind `zk` (and is not an uncast stack copy, CR 707.10). -/
def objectCastFrom (events : Array GameEvent) (oid : ObjectId) (zk : ZoneKind)
    (isCopy : Bool := false) : Bool :=
  if isCopy || GameEvent.isUncastStackCopy events oid then false
  else
    let sid := GameEvent.stackSpellIdOf events oid
    if GameEvent.isUncastStackCopy events sid then false
    else
      events.any fun e =>
        match e.change with
        | .rules (.cast (.spellCast s _ fromZ)) =>
          (s.id == some sid || s.id == some oid) && fromZ.kind == zk
        | .rules (.cast (.proposed obj _ fromZ way)) =>
          (obj == sid || obj == oid) &&
            (fromZ.kind == zk || (zk == .graveyard && way == .alternative "flashback"))
        | .rules (.zone (.moved _ after fromZ .stack .cast ..)) =>
          (after.id == some sid || after.id == some oid) && fromZ.kind == zk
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

/-- Evaluate a `PlayerMetric` for a single player `p` using per-turn event bounds. -/
def evalPlayerMetricSingleWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (m : PlayerMetric) (p : PlayerId) : Int :=
  let st := boardState g env
  let pl := st.player p
  let (lo, hi) := st.turnEventRange st.turnNumber
  match m with
  | .life => pl.life
  | .handSize =>
    Int.ofNat (pl.hand.filter (fun id => (st.findObject? id).any Game.isDiscardableCard)).size
  | .librarySize => Int.ofNat pl.library.size
  | .graveyardSize =>
    Int.ofNat (pl.graveyard.filter (fun id => (st.findObject? id).any Game.isDiscardableCard)).size
  | .landsPlayedThisTurn => Int.ofNat (GameEvent.landsPlayed st.events st.turnNumber p lo hi)
  | .spellsCastThisTurn => Int.ofNat (GameEvent.spellsCast st.events st.turnNumber p lo hi)
  | .dilemmasFacedThisTurn => Int.ofNat (GameEvent.dilemmasFaced st.events st.turnNumber p lo hi)
  | .spellsCastThisGame => Int.ofNat (GameEvent.spellsCastThisGame st.events p)
  | .extraTurnsBegunThisGame => Int.ofNat (GameEvent.extraTurnsBegunThisGame st.events p)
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
  | .unspentMana => Int.ofNat pl.manaPool.total
  | .poisonCounters => Int.ofNat pl.poison
  | .opponentsCount => Int.ofNat (st.livingOpponents p).size
  | .opponentsAttackedThisTurn => Int.ofNat (st.opponentsAttackedThisTurn p)
  | .opponentsAttackedThisCombat => Int.ofNat (st.opponentsAttackedThisCombat p)
  | .one => 1

/-- Pre-resolved `.sameAs`/`.otherThan`/`.attachedTo` lookup tables hoisted once
before filtering a candidate collection in `.inZones`, `.filter`, and `.maxControlled`. -/
private structure HoistedPredCtx where
  sameAsRefs : Array (ObjectRef × Array ObjectId) := #[]
  attachedHostIds : Array (ObjectExpr × Array ObjectId) := #[]
deriving Inhabited

private partial def predHasHoistableRefs : ObjectPred → Bool
  | .sameAs _ | .otherThan _ | .attachedTo _ => true
  | .all ps | .any ps => ps.any predHasHoistableRefs
  | .not p => predHasHoistableRefs p
  | _ => false

private partial def collectHoistableRefs (pred : ObjectPred)
    (refs : Array ObjectRef) (hosts : Array ObjectExpr) :
    Array ObjectRef × Array ObjectExpr :=
  match pred with
  | .sameAs r | .otherThan r => (pushUnique refs r, hosts)
  | .attachedTo h => (refs, pushUnique hosts h)
  | .all ps | .any ps =>
    ps.foldl (fun (rs, hs) p => collectHoistableRefs p rs hs) (refs, hosts)
  | .not p => collectHoistableRefs p refs hosts
  | _ => (refs, hosts)

/-! ### Core Unified Mutual Evaluators -/

mutual

/-- Check whether player `p` satisfies `PlayerRelation` relative to `env.controller` (CR 102 / 810). -/
private partial def matchesPlayerRelation (st : Game) (env : EvalEnv)
    (rel : PlayerRelation) (p : PlayerId) : Bool :=
  if !st.stillInGame p then false
  else
    match rel with
    | .you => p == env.controller
    | .opponent => st.isLivingOpponentOf env.controller p
    | .teammate => st.areTeammates env.controller p
    | .anyPlayer => true

/-- Evaluate `PlayerPred` on a specific player `p` under `ops`. -/
partial def evalPlayerPredWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (p : PlayerId) (pred : PlayerPred) : Bool :=
  let st := boardState g env
  if !st.stillInGame p then false
  else
    let pl := st.player p
    match pred with
    | .any => true
    | .all ps => ps.all (evalPlayerPredWith ops g env p)
    | .anyOf ps => ps.any (evalPlayerPredWith ops g env p)
    | .not inner => !evalPlayerPredWith ops g env p inner
    | .hasDesignation .citysBlessing => pl.citysBlessing
    | .hasDesignation .enduringStory => pl.enduringStory
    | .isMonarch => pl.isMonarch
    | .isActivePlayer => st.activePlayer == p
    | .isDefendingPlayer => (evalPlayerWith ops g env .defendingPlayer).contains p
    | .metric m op rhs =>
      op.eval (evalPlayerMetricSingleWith ops g env m p) (evalValueWith ops g env rhs)
    | .controls filter minCount =>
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

/-- Whether living player `p` satisfies `pf` under `(ops, env)`. -/
partial def matchesPlayerFilterWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pf : PlayerFilter) (p : PlayerId) : Bool :=
  let st := boardState g env
  st.stillInGame p &&
    matchesPlayerRelation st env pf.relation p &&
    evalPlayerPredWith ops g env p pf.pred

/-- Evaluate a `PlayerFilter` to living players in APNAP turn order (CR 101.4 / 800.4). -/
partial def evalPlayerFilterWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pf : PlayerFilter) : Array PlayerId :=
  let st := boardState g env
  let ordered := st.playersInOrderFrom st.activePlayer (fun pl => st.stillInGame pl.id)
  ordered.filter fun p =>
    matchesPlayerRelation st env pf.relation p && evalPlayerPredWith ops g env p pf.pred

/-- Evaluate a `PlayerExpr` to zero, one, or more `PlayerId`s under `ops`. -/
partial def evalPlayerWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : PlayerExpr) : Array PlayerId :=
  let st := boardState g env
  match expr with
  | .you => if st.stillInGame env.controller then #[env.controller] else #[]
  | .activePlayer => if st.stillInGame st.activePlayer then #[st.activePlayer] else #[]
  | .defendingPlayer =>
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
    match env.triggerPlayers.find? (·.1 == role) with
    | some (_, p) => #[p]
    | none =>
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
      | _ => #[]
  | .stepPlayers v =>
    (env.stepOutcome? v).map (·.players) |>.getD #[]
  | .matching rel pred =>
    evalPlayerFilterWith ops g env { relation := rel, pred }
  | .chosenBy _ _ filter =>
    let legal := evalPlayerFilterWith ops g env filter
    env.chosenPlayers.filter legal.contains
  | .randomPlayer filter =>
    let legal := evalPlayerFilterWith ops g env filter
    if ops.allRandomPlayers then legal
    else if legal.isEmpty then #[]
    else
      let chosen := env.chosenPlayers.filter legal.contains
      if !chosen.isEmpty then chosen
      else #[legal[st.events.size % legal.size]!]

/-- Evaluate a `CombatRolePred` against `v` (CR 506 / 508 / 509). -/
private partial def evalCombatRoleWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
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

private partial def buildHoistedPredCtx (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pred : ObjectPred) : HoistedPredCtx :=
  let (refs, hosts) := collectHoistableRefs pred #[] #[]
  { sameAsRefs := refs.map (fun r => (r, resolveRefIdsWith ops g env r))
    attachedHostIds := hosts.map (fun h => (h, (evalObjectsWith ops g env h).filterMap ObjectView.id?)) }

/-- Evaluate `ObjectPred` on an `ObjectView` (live or LKI) under `ops`. -/
partial def evalObjectPredWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (v : ObjectView) (pred : ObjectPred) (hoist : HoistedPredCtx := {}) : Bool :=
  let st := boardState g env
  match pred with
  | .all ps => ps.all (fun q => evalObjectPredWith ops g env v q hoist)
  | .any ps => ps.any (fun q => evalObjectPredWith ops g env v q hoist)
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
  | .isKind .card => viewIsCard st v
  | .isKind .permanentCard => viewIsPermanentCard st v
  | .isKind .spell => viewIsSpell st v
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
    | some ctrl => matchesPlayerFilterWith ops g env pf ctrl
    | none => false
  | .ownedBy pf => matchesPlayerFilterWith ops g env pf v.owner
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
  | .hasAttachment attFilter =>
    match v.id? with
    | none => false
    | some oid =>
      if (evalObjectsWith ops g env attFilter.toExpr).any (fun att => viewAttachedTo? att == some oid) then
        true
      else if (st.findObject? oid).any (·.isOnBattlefield) then
        false
      else if !attFilter.zones.zones.contains .battlefield then
        false
      else
        match st.departedOrPhasedOutAttachments? oid with
        | none => false
        | some atts =>
          let restrictOwner := attFilter.zones.owner != .any
          let owners : Array PlayerId :=
            match attFilter.zones.owner with
            | .any => #[]
            | .matching pf => evalPlayerFilterWith ops g env pf
            | .ofPlayer pe => evalPlayerWith ops g env pe
          atts.any fun att =>
            ops.ok (Game.lkiEventObjectAsGameObject att) &&
              (!restrictOwner || owners.contains att.owner) &&
              evalObjectPredWith ops g env (.lki att) attFilter.pred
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
        let matchObj (oe : ObjectExpr) : Bool :=
          let ids := (evalObjectsWith ops g env oe).filterMap ObjectView.id?
          tgts.any fun
            | .permanent id | .card id => ids.contains id
            | .player _ => false
        let matchPl (pe : PlayerExpr) : Bool :=
          let pids := evalPlayerWith ops g env pe
          tgts.any fun
            | .player p => pids.contains p
            | .permanent _ | .card _ => false
        match tgtExpr with
        | .object oe => matchObj oe
        | .player pe => matchPl pe
        | .either oe pe => matchObj oe || matchPl pe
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
  | .wasCast =>
    match v.id? with
    | some oid => GameEvent.wasCast st.events oid (viewIsCopy st v)
    | none => false
  | .castFrom zk =>
    match v.id? with
    | some oid => objectCastFrom st.events oid zk (viewIsCopy st v)
    | none => false
  | .history hp =>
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
          | some (.object f) =>
            match r with
            | .permanent eo | .battle eo => evalObjectPredWith ops g env (.lki eo) f.pred
            | .player _ => false
          | some (.playerOrObject pf f) =>
            match r with
            | .player p => matchesPlayerFilterWith ops g env pf p
            | .permanent eo | .battle eo => evalObjectPredWith ops g env (.lki eo) f.pred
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
  | .chosenAnchorIs anchor =>
    viewChosenAnchor? v == some anchor

/-- Evaluate an `ObjectExpr` to an ordered array of `ObjectView`s (live or LKI) under `ops`. -/
partial def evalObjectsWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : ObjectExpr) : Array ObjectView :=
  let st := boardState g env
  match expr with
  | .this => resolveRefViewsWith ops g env .this
  | .target slot => resolveRefViewsWith ops g env (.target slot)
  | .attachedHost => resolveRefViewsWith ops g env .attachedHost
  | .triggerSubject => resolveRefViewsWith ops g env .triggerSubject
  | .stepObjects v => resolveRefViewsWith ops g env (.stepVar v)
  | .inZones zs pred =>
    let allowPhased := predMentionsPhasedOut pred
    let restrictOwner := zs.owner != .any
    let owners : Array PlayerId :=
      match zs.owner with
      | .any => st.players.map (·.id)
      | .matching pf => evalPlayerFilterWith ops g env pf
      | .ofPlayer pe => evalPlayerWith ops g env pe
    let ownerOk (o : GameObject) : Bool := !restrictOwner || owners.contains o.owner
    let rec attachedToHostExprs : ObjectPred → Array ObjectExpr
      | .attachedTo h => #[h]
      | .all ps => ps.foldl (fun a p => a ++ attachedToHostExprs p) #[]
      | _ => #[]
    let attHostExprs :=
      if !allowPhased && zs.zones.contains .battlefield then attachedToHostExprs pred else #[]
    let preHoist? : Option HoistedPredCtx :=
      if !attHostExprs.isEmpty then some (buildHoistedPredCtx ops g env pred) else none
    let mutHasLki := false
    let (candidates, hasLki) : Array ObjectView × Bool := Id.run do
      let mut acc : Array ObjectView := #[]
      let mut lkiAdded := mutHasLki
      for zk in zs.zones do
        match zk with
        | .battlefield =>
          let (lkiAtts, lkiAttIds) : Array EventObject × Array ObjectId :=
            if attHostExprs.isEmpty then (#[], #[])
            else Id.run do
              let mut attsOut : Array EventObject := #[]
              let mut idsOut : Array ObjectId := #[]
              for hostExpr in attHostExprs do
                let hostIds :=
                  match preHoist?.bind (fun h => h.attachedHostIds.find? (·.1 == hostExpr)) with
                  | some (_, cached) => cached
                  | none => (evalObjectsWith ops g env hostExpr).filterMap ObjectView.id?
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
          let bf := if allowPhased then st.zoneObjects .battlefield else st.battlefield
          for o in bf do
            if ops.ok o && ownerOk o && !(o.attachedTo.isNone && lkiAttIds.contains o.id) then
              acc := acc.push (.live o)
          if !lkiAtts.isEmpty then
            lkiAdded := true
            for att in lkiAtts do
              acc := acc.push (.lki att)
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
    if candidates.isEmpty then #[]
    else
      let hoist : HoistedPredCtx :=
        match preHoist? with
        | some h => h
        | none =>
          if candidates.size >= 2 && predHasHoistableRefs pred then
            buildHoistedPredCtx ops g env pred
          else {}
      let filtered := candidates.filter (fun v => evalObjectPredWith ops g env v pred hoist)
      if !hasLki && zs.zones.size == 1 && (!restrictOwner || owners.size ≤ 1) then filtered
      else dedupViews filtered
  | .topOfLibrary ownerExpr countExpr =>
    let n := (evalValueWith ops g env countExpr).toNat
    if n == 0 then #[]
    else
      let owners := evalPlayerWith ops g env ownerExpr
      Id.run do
        let mut out : Array ObjectView := #[]
        for p in owners do
          let lib := (st.player p).library
          let takeN := min n lib.size
          for k in [0:takeN] do
            let idx := lib.size - 1 - k
            if let some o := st.findObject? lib[idx]! then
              out := out.push (.live o)
        return out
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
    dedupViews (es.foldl (fun acc e => acc ++ evalObjectsWith ops g env e) #[])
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
    dedupViews (srcs.foldl (fun acc sv =>
      match sv.id? with
      | none => acc
      | some sid =>
        (st.allLinkedExilesOf sid).foldl (fun a eid =>
          match st.findObject? eid with
          | some eo => if eo.zone == .exile then a.push (.live eo) else a
          | none => a) acc) #[])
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
  | .costPaidObjects =>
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

/-- Evaluate a `ValueExpr` to an `Int` under `ops` (CR 107.1–2 / 608.2h). -/
partial def evalValueWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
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
        Id.run do
          let mut counts : Array Nat := Array.replicate ps.size 0
          for o in bf do
            if ops.ok o then
              if let some ctrl := st.controllerOf o then
                if let some pi := ps.findIdx? (· == ctrl) then
                  if evalObjectPredWith ops g env (.live o) pred hoist then
                    counts := counts.set! pi (counts[pi]! + 1)
          return Int.ofNat (counts.foldl max 0)
  | .manaSymbols col? objsExpr =>
    let views := evalObjectsWith ops g env objsExpr
    let total : Nat := views.foldl (fun acc v =>
      let mc := viewManaCost st v
      let contrib : Nat :=
        match col? with
        | some c => mc.symbolsIncludingColor c
        | none =>
          mc.symbols.foldl (fun n s =>
            match s with
            | .colored _ | .colorless | .hybrid _ _ | .twobrid _ => n + 1
            | .generic _ | .x => n) 0
      acc + contrib) 0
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
      Int.ofNat n
  | .stepMetric m v =>
    match env.stepOutcome? v with
    | none => 0
    | some out =>
      match m with
      | .movedCount => Int.ofNat out.movedCount
      | .createdCount => Int.ofNat out.createdCount
      | .damageDealt => Int.ofNat out.damageDealt
      | .excessDamage => Int.ofNat out.excessDamage
      | .lifeChanged => out.lifeChanged
      | .countersChanged => out.countersChanged
      | .sumPower => out.sumPower
      | .chosenNumber => out.chosenNumber
  | .binary op a b => op.eval (evalValueWith ops g env a) (evalValueWith ops g env b)

end

/-! ### Top-Level Parameterized Convenience, Condition, History, Duration & ManaSpec Evaluators -/

/-- First `ObjectView` matching `expr` under `ops`, if any. -/
def evalObjectViewWith? (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : ObjectExpr) : Option ObjectView :=
  (evalObjectsWith ops g env expr)[0]?

/-- First `ObjectId` matching `expr` under `ops`, if any. -/
def evalObjectIdWith? (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (expr : ObjectExpr) : Option ObjectId :=
  (evalObjectViewWith? ops g env expr).bind ObjectView.id?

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
  | .sneakPaid ref => evalObj ref fun oid => (GameEvent.sneakAttackTarget? st.events oid).isSome
  | .beamMeUpPaid ref =>
    evalObj ref fun oid =>
      GameEvent.beamMeUpPaid st.events oid ||
        (match st.proposedSpell with
         | some prop => prop.spellId == oid && prop.beamMeUpCreature.isSome
         | none => false)
  | .castFrom zk ref =>
    (resolveRefViewsWith ops g env ref).any fun v =>
      match v.id? with
      | some oid => objectCastFrom st.events oid zk (viewIsCopy st v)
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
  | .manaSpentMatches mp ref =>
    evalObj ref fun oid =>
      let units := manaUnitsSpentOn st.events oid
      match mp with
      | .fromTreasure =>
        let sid := GameEvent.stackSpellIdOf st.events oid
        !GameEvent.isUncastStackCopy st.events sid && GameEvent.wasCast st.events oid &&
          GameEvent.treasureManaSpentOn st.events sid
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

/-- Players matching `who` for historical turn-event checks, recognizing players
who later left the game when `who.pred == .any` (CR 800.4i / Ruling 226). -/
private def evalHistPlayersWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (who : PlayerFilter) : Array PlayerId :=
  let st := boardState g env
  if who.pred == .any then
    st.players.filterMap fun pl =>
      let relOk :=
        match who.relation with
        | .you => pl.id == env.controller
        | .opponent => pl.id != env.controller && !st.areTeammates env.controller pl.id
        | .teammate => st.areTeammates env.controller pl.id
        | .anyPlayer => true
      if relOk then some pl.id else none
  else evalPlayerFilterWith ops g env who

/-- Evaluate an `EventPattern` for players `who` on a specific `targetTurn` using
per-turn event bounds. -/
def evalEventPatternOnTurnWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (targetTurn : Nat) (who : PlayerFilter) (pat : EventPattern) : Bool :=
  let st := boardState g env
  let pids := evalHistPlayersWith ops g env who
  if pids.isEmpty then false
  else
    let (lo, hi) := st.turnEventRange targetTurn
    let hi' := min hi st.events.size
    let anyPlayer := who == .any
    let matchesOwnerOrCtrl (p? : Option PlayerId) : Bool :=
      match p? with
      | some p => pids.contains p
      | none => anyPlayer
    let anyEventOnTurn (f : Nat → GameEvent → Bool) : Bool := Id.run do
      for i in [lo:hi'] do
        let e := st.events[i]!
        if e.turn == targetTurn && f i e then
          return true
      return false
    match pat with
    | .exerted pred =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.permanent (.exerted eo actor)) =>
          (anyPlayer || pids.contains actor) &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki eo) pred
        | _ => false
    | .permanentEntered pred =>
      anyEventOnTurn fun i e =>
        let eEnv : EvalEnv := { env with eventIdx? := some i }
        match e.change with
        | .rules (.zone (.moved _ after fromZ .battlefield _ _ _ _)) =>
          fromZ != .battlefield && !after.phasedOut &&
            matchesOwnerOrCtrl after.controller &&
            evalObjectPredWith ops g eEnv (.lki after) pred
        | .rules (.zone (.created obj ctrl)) =>
          obj.zone == .battlefield && !obj.phasedOut &&
            pids.contains (obj.controller.getD ctrl) &&
            evalObjectPredWith ops g eEnv (.lki obj) pred
        | _ => false
    | .permanentDied pred minCount =>
      let count : Nat := Id.run do
        let mut n := 0
        for i in [lo:hi'] do
          let e := st.events[i]!
          if e.turn == targetTurn then
            match e.change with
            | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _)) =>
              if !before.phasedOut && matchesOwnerOrCtrl before.controller &&
                  evalObjectPredWith ops g { env with eventIdx? := some i } (.lki before) pred then
                n := n + 1
            | _ => pure ()
        return n
      count >= minCount
    | .permanentLeftBattlefield pred =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.zone (.moved before _ .battlefield toZ _ _ _ _)) =>
          toZ != .battlefield && !before.phasedOut &&
            matchesOwnerOrCtrl before.controller &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki before) pred
        | .rules (.zone (.ceasedToExist before)) =>
          before.zone == .battlefield && !before.phasedOut &&
            matchesOwnerOrCtrl before.controller &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki before) pred
        | _ => false
    | .permanentReturnedToHand pred =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.zone (.moved before _ .battlefield (.hand _) _ _ _ _)) =>
          !before.phasedOut && matchesOwnerOrCtrl before.controller &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki before) pred
        | _ => false
    | .facedDilemma minCount =>
      let count : Nat :=
        GameEvent.foldTurnRange st.events targetTurn 0 (fun n e =>
          match e.change with
          | .rules (.player (.facedDilemma q)) => if pids.contains q then n + 1 else n
          | _ => n) lo hi
      count ≥ minCount
    | .attackedWith pred minCount =>
      pids.any fun p => Id.run do
        let mut count : Nat := 0
        for i in [lo:hi'] do
          let e := st.events[i]!
          if e.turn == targetTurn then
            match e.change with
            | .rules (.combat (.attackersDeclared q decls)) =>
              if q == p then
                for (eo, _) in decls do
                  if evalObjectPredWith ops g { env with eventIdx? := some i } (.lki eo) pred then
                    count := count + 1
            | _ => pure ()
        return count ≥ minCount
    | .castSpell pred =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.cast (.spellCast eo q _)) =>
          pids.contains q && evalObjectPredWith ops g { env with eventIdx? := some i } (.lki eo) pred
        | _ => false
    | .drewCard minCount =>
      pids.any fun p => GameEvent.draws st.events targetTurn p lo hi ≥ minCount
    | .discardedCard pred =>
      anyEventOnTurn fun i e =>
        match e.change with
        | .rules (.zone (.moved before _ (.hand q) toZ .discard _ _ _)) =>
          pids.contains q && toZ != .hand q &&
            evalObjectPredWith ops g { env with eventIdx? := some i } (.lki before) pred
        | _ => false
    | .milledCard minCount =>
      pids.any fun p => GameEvent.milled st.events targetTurn p lo hi ≥ minCount
    | .gainedLife minAmount =>
      pids.any fun p => GameEvent.lifeGained st.events targetTurn p lo hi ≥ minAmount
    | .lostLife minAmount =>
      pids.any fun p => GameEvent.lifeLost st.events targetTurn p lo hi ≥ minAmount
    | .dealtDamage combatOnly noncombatOnly =>
      GameEvent.anyTurnRange st.events targetTurn (fun e =>
        match e.change with
        | .rules (.damage (.dealt pkts)) =>
          pkts.any fun pkt =>
            pkt.amount > 0 &&
              (!combatOnly || pkt.combat) && (!noncombatOnly || !pkt.combat) &&
              match pkt.recipient with
              | .player p => pids.contains p
              | _ => false
        | .rules (.life (.lost q amt true isCombat)) =>
          amt > 0 && pids.contains q &&
            (!combatOnly || isCombat) && (!noncombatOnly || !isCombat)
        | _ => false) lo hi
    | .activatedLoyalty =>
      pids.any fun p => GameEvent.activatedLoyalty st.events targetTurn p lo hi
    | .beheld sub =>
      GameEvent.anyTurnRange st.events targetTurn (fun e =>
        match e.change with
        | .rules (.player (.beheld q s)) => pids.contains q && s == sub
        | _ => false) lo hi
    | .proliferated =>
      GameEvent.anyTurnRange st.events targetTurn (fun e =>
        match e.change with
        | .rules (.player (.proliferated q _ _)) => pids.contains q
        | _ => false) lo hi

/-- Evaluate an `EventHistoryPred` against `st.events` (`boardState g env`) under `ops`. -/
def evalEventHistoryWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (hp : EventHistoryPred) : Bool :=
  let st := boardState g env
  let turn := st.turnNumber
  let (lo, hi) := st.turnEventRange turn
  match hp with
  | .scriedThisTurn who =>
    (evalHistPlayersWith ops g env who).any fun p => GameEvent.scried st.events turn p lo hi
  | .surveilledThisTurn who =>
    (evalHistPlayersWith ops g env who).any fun p => GameEvent.surveilled st.events turn p lo hi
  | .eventOccurredThisTurn who pat =>
    evalEventPatternOnTurnWith ops g env turn who pat
  | .eventOccurredLastTurn who pat =>
    if turn > 1 then evalEventPatternOnTurnWith ops g env (turn - 1) who pat
    else false
  | .nthResolutionThisTurn n =>
    let ab? := st.resolvingAbility.bind fun id =>
      (st.findObject? id).bind fun abObj =>
        if abObj.sourceId == env.sourceId then abObj.triggeredAbility else none
    GameEvent.resolutions st.events turn env.controller env.sourceId ab? lo hi == n
  | .optionalOnceUnusedThisTurn =>
    match env.sourceId with
    | none => true
    | some sid => !st.optionalOnceUsedThisTurn sid

/-- Evaluate a pure `Condition` over `(g, env)` under `ops` (CR 603.4 / 608.2 / 611). -/
partial def evalConditionWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (cond : Condition) : Bool :=
  let st := boardState g env
  match cond with
  | .cmp op a b => op.eval (evalValueWith ops g env a) (evalValueWith ops g env b)
  | .exists objs => !(evalObjectsWith ops g env objs).isEmpty
  | .forAll objs pred =>
    let views := evalObjectsWith ops g env objs
    if views.isEmpty then true
    else
      let hoist :=
        if views.size >= 2 && predHasHoistableRefs pred then buildHoistedPredCtx ops g env pred
        else {}
      views.all (fun v => evalObjectPredWith ops g env v pred hoist)
  | .allShare objs char =>
    let views := evalObjectsWith ops g env objs
    match views[0]? with
    | none => true
    | some v0 =>
      match char with
      | .color =>
        let c0 := viewColorsWith ops st v0
        (#[Color.white, .blue, .black, .red, .green]).any (fun c =>
          c0.contains c && views.all (fun v => (viewColorsWith ops st v).contains c))
      | .cardType => (viewTypes st v0).any (fun t => views.all (fun v => (viewTypes st v).contains t))
      | .creatureType =>
        (viewSubtypes st v0).any (fun s => !s.isNoncreature && views.all (fun v => (viewSubtypes st v).contains s))
      | .subtype => (viewSubtypes st v0).any (fun s => views.all (fun v => (viewSubtypes st v).contains s))
      | .name =>
        let nm := viewName st v0
        !nm.isEmpty && views.all (fun v => viewName st v == nm)
  | .playerPred who pred =>
    let ps := evalPlayerWith ops g env who
    !ps.isEmpty && ps.all (fun p => evalPlayerPredWith ops g env p pred)
  | .castPred cp => evalCastPredWith ops g env cp
  | .turnHistory hp => evalEventHistoryWith ops g env hp
  | .stepSucceeded v => (env.stepOutcome? v).map (·.succeeded) |>.getD false
  | .duringStep s => st.step == s
  | .duringPhase ph => st.step.phase == ph
  | .isYourTurn => st.isOnActiveTeam env.controller
  | .isNight => st.isNight
  | .all cs => cs.all (evalConditionWith ops g env)
  | .any cs => cs.any (evalConditionWith ops g env)
  | .not c => !evalConditionWith ops g env c

/-- Evaluate a symbolic `DurationExpr` into a concrete `EffectDuration` (CR 611.2a–b). -/
def evalDurationWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (dur : DurationExpr) : Option EffectDuration :=
  match dur with
  | .untilEndOfTurn => some .untilEndOfTurn
  | .untilEndOfCombat => some .untilEndOfCombat
  | .untilEndOfStepOrPhase sp => some (.untilEndOfStepOrPhase sp)
  | .untilStepOrPhase sp => some (.untilStepOrPhase sp)
  | .untilNextTurnOf who => ((evalPlayerWith ops g env who)[0]?).map EffectDuration.untilNextTurnOf
  | .untilEndOfNextTurnOf who =>
    ((evalPlayerWith ops g env who)[0]?).map EffectDuration.untilEndOfNextTurnOf
  | .whileTapped obj =>
    (evalObjectIdWith? ops g env obj).map EffectDuration.whileTapped
  | .untilLeavesBattlefield obj =>
    (evalObjectIdWith? ops g env obj).map EffectDuration.untilSourceLeaves
  | .whileHasCounter obj k =>
    (evalObjectIdWith? ops g env obj).map (fun oid => EffectDuration.whileSourceHasCounter oid k)
  | .whileControlledBy obj who =>
    match evalObjectIdWith? ops g env obj, (evalPlayerWith ops g env who)[0]? with
    | some oid, some p => some (.whileControlledBy oid p)
    | _, _ => none
  | .whileInZone obj .battlefield =>
    (evalObjectIdWith? ops g env obj).map EffectDuration.whileSourceOnBattlefield
  | .whileInZone obj z =>
    match evalObjectViewWith? ops g env obj with
    | some view =>
      match view.id? with
      | some oid => some (.whileInZone oid (z.toZone view.owner))
      | none => none
    | none => none
  | .indefinite => some .indefinite

/-- Evaluate a symbolic `LibraryPosSpec` into a concrete `LibraryPosition` (CR 401). -/
def evalLibraryPosWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (pos : LibraryPosSpec) : LibraryPosition :=
  match pos with
  | .top => .top
  | .bottom | .bottomRandom => .bottom
  | .fromTop v => .fromTop (evalValueWith ops g env v).toNat
  | .shuffledIn => .shuffledIn

/-- Evaluate a symbolic `ManaPoolPalette` to its concrete array of `ManaType`s under `ops`. -/
def evalManaPaletteWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (landsCouldProduce : Game → Array GameObject → Array ManaType := fun _ _ => #[])
    (palette : ManaPoolPalette) : Array ManaType :=
  let st := boardState g env
  match palette with
  | .explicit ts => ts
  | .anyColor => anyColorMana
  | .chosenColorOnSource =>
    match (sourceViewWith? ops g env).bind viewChosenColor? with
    | some c => #[.colored c]
    | none => #[]
  | .commanderColorIdentity who =>
    let combined := (evalPlayerWith ops g env who).foldl (fun acc p =>
      let pl := st.player p
      if pl.hasCommander then ColorSet.union acc pl.commanderColorIdentity else acc) ColorSet.empty
    (combined.toList.map ManaType.colored).toArray
  | .colorsAmong objs =>
    let combined := (evalObjectsWith ops g env objs).foldl (fun acc v =>
      ColorSet.union acc (viewColorsWith ops st v)) ColorSet.empty
    (combined.toList.map ManaType.colored).toArray
  | .typesLandsCouldProduce lands =>
    let liveLands := (evalObjectsWith ops g env lands).filterMap ObjectView.live?
    landsCouldProduce st liveLands

/-- Evaluate a symbolic `ManaSpec` into a concrete `ManaOutput` under `ops` (CR 106.1 / 605). -/
def evalManaSpecWith (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (landsCouldProduce : Game → Array GameObject → Array ManaType := fun _ _ => #[])
    (spec : ManaSpec) : ManaOutput :=
  match spec with
  | .sequence items =>
    let mana := items.foldl (fun acc (t, amtExpr) =>
      let n := (evalValueWith ops g env amtExpr).toNat
      acc ++ Array.replicate n t) #[]
    .fixed mana
  | .oneOf pal amtExpr =>
    .oneOf (evalManaPaletteWith ops g env landsCouldProduce pal) (evalValueWith ops g env amtExpr).toNat
  | .combination pal amtExpr =>
    .combination (evalManaPaletteWith ops g env landsCouldProduce pal) (evalValueWith ops g env amtExpr).toNat
  | .colorAmong pal incC =>
    .colorAmong (evalManaPaletteWith ops g env landsCouldProduce pal) incC

end EvalExpr

namespace Game

private def staticEvalEnv (src : GameObject) (srcCtrl : PlayerId)
    (triggerSubject? : Option GameObject := none) (eventIdx? : Option Nat := none) : EvalEnv :=
  { controller := srcCtrl
    sourceId := if src.id == noSourceSentinelId then none else some src.id
    triggerSubjectId := triggerSubject?.map (·.id)
    eventIdx? := eventIdx? }

private def staticOps (src : GameObject) (colorOf : GameObject → ColorSet)
    (ok : GameObject → Bool := fun _ => true)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) :
    EvalExpr.CharacteristicOps :=
  { colorOf := fun _ o => colorOf o
    ptOf? := ptOf?.map (fun f _ o => f o)
    kwOf? := kwOf?.map (fun f _ o => f o)
    hasKwExtra? := hasKwExtra?.map (fun f _ o kw => f o kw)
    ok := ok
    sourceObj? := some src
    triggerSubjectObj? := triggerSubject?
    lazyChosenX := true
    allRandomPlayers := true }

/-- Evaluate a `CastContextPred` against `g.events` without re-entering Layers 6–7 (CR 400.7d / 707.10). -/
def evalStaticCastPred (g : Game) (src : GameObject) (pred : CastContextPred)
    (triggerSubject? : Option GameObject := none) : Bool :=
  let ops : EvalExpr.CharacteristicOps :=
    { colorOf := fun st o => st.baseColorsL5 o
      sourceObj? := some src
      triggerSubjectObj? := triggerSubject?
      lazyChosenX := true
      allRandomPlayers := true }
  EvalExpr.evalCastPredWith ops g
    (staticEvalEnv src ((g.controllerOf src).getD src.owner) triggerSubject?) pred

def evalStaticPlayerPredCore (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (p : PlayerId) (pred : PlayerPred) (colorOf : GameObject → ColorSet) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Bool :=
  EvalExpr.evalPlayerPredWith
    (staticOps src colorOf ok ptOf? kwOf? triggerSubject? hasKwExtra?)
    g (staticEvalEnv src srcCtrl triggerSubject? eventIdx?) p pred

def matchStaticPlayerFilterCore (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (pf : PlayerFilter) (p : PlayerId) (colorOf : GameObject → ColorSet) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Bool :=
  EvalExpr.matchesPlayerFilterWith
    (staticOps src colorOf ok ptOf? kwOf? triggerSubject? hasKwExtra?)
    g (staticEvalEnv src srcCtrl triggerSubject? eventIdx?) pf p

def evalStaticPlayerExprCore (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (pe : PlayerExpr) (colorOf : GameObject → ColorSet) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Array PlayerId :=
  EvalExpr.evalPlayerWith
    (staticOps src colorOf ok ptOf? kwOf? triggerSubject? hasKwExtra?)
    g (staticEvalEnv src srcCtrl triggerSubject? eventIdx?) pe

def evalStaticPredCore (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (pred : ObjectPred) (colorOf : GameObject → ColorSet)
    (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Bool :=
  EvalExpr.evalObjectPredWith
    (staticOps src colorOf ok ptOf? kwOf? triggerSubject? hasKwExtra?)
    g (staticEvalEnv src srcCtrl triggerSubject? eventIdx?) (.live target) pred

def evalStaticObjsCore (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (expr : ObjectExpr) (colorOf : GameObject → ColorSet) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Array GameObject :=
  (EvalExpr.evalObjectsWith
    (staticOps src colorOf ok ptOf? kwOf? triggerSubject? hasKwExtra?)
    g (staticEvalEnv src srcCtrl triggerSubject? eventIdx?) expr).map fun
      | .live o => o
      | .lki eo => lkiEventObjectAsGameObject eo

def evalStaticValCore (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (v : ValueExpr) (colorOf : GameObject → ColorSet) (ok : GameObject → Bool)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Int :=
  EvalExpr.evalValueWith
    (staticOps src colorOf ok ptOf? kwOf? triggerSubject? hasKwExtra?)
    g (staticEvalEnv src srcCtrl triggerSubject? eventIdx?) v

def evalStaticCondCore (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (c : Condition) (colorOf : GameObject → ColorSet)
    (ok : GameObject → Bool := fun _ => true)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (triggerSubject? : Option GameObject := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none)
    (eventIdx? : Option Nat := none) : Bool :=
  EvalExpr.evalConditionWith
    (staticOps src colorOf ok ptOf? kwOf? triggerSubject? hasKwExtra?)
    g (staticEvalEnv src srcCtrl triggerSubject? eventIdx?) c

/-- Check whether `target` matches a static ability's `ObjectFilter` scope (CR 604 / 613),
using color callback `colorOf`. Fast-paths self and attached-host scopes in $O(1)$. -/
def matchesStaticScopeCore (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (sc : ObjectFilter) (colorOf : GameObject → ColorSet)
    (ptOf? : Option (GameObject → Int × Int) := none)
    (kwOf? : Option (GameObject → Array KeywordAbility) := none)
    (hasKwExtra? : Option (GameObject → KeywordTag → Bool) := none) : Bool :=
  if StaticAbility.isScopeSelf sc then
    target.id == src.id && sc.zones.zones.contains target.zone.kind &&
      (target.zone != .battlefield || !target.status.phasedOut)
  else if StaticAbility.isScopeEquippedCreature sc || StaticAbility.isScopeEnchantedCreature sc then
    target.isOnBattlefield && src.attachedTo == some target.id && g.isCreature target
  else if StaticAbility.isScopeEnchantedPermanent sc then
    target.isOnBattlefield && src.attachedTo == some target.id
  else
    let phaseOk :=
      target.zone != .battlefield || !target.status.phasedOut || EvalExpr.predMentionsPhasedOut sc.pred
    let ownerOk :=
      match sc.zones.owner with
      | .any => true
      | .matching pf =>
        g.matchStaticPlayerFilterCore src srcCtrl pf target.owner colorOf (fun _ => true) ptOf? kwOf? none hasKwExtra?
      | .ofPlayer pe =>
        (g.evalStaticPlayerExprCore src srcCtrl pe colorOf (fun _ => true) ptOf? kwOf? none hasKwExtra?).contains target.owner
    sc.zones.zones.contains target.zone.kind && phaseOk && ownerOk &&
      g.evalStaticPredCore src srcCtrl target sc.pred colorOf (fun _ => true) ptOf? kwOf? none hasKwExtra?

end Game
end Mtg.Engine
