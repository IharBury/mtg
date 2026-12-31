import Mtg.Engine.Game.EvalExpr
import Mtg.Engine.Game.Layers.CombatQueries

/-!
# Legal targets (CR 115)

Hexproof- and protection-aware target legality driven by unified `TargetSpec` /
`TargetSlot` / `TargetDomain` evaluated through `EvalExpr`: legal permanent,
graveyard-card, stack-spell, stack-ability, player, and multi-slot targets,
group constraints (`GroupTargetConstraint`), and `"for each opponent"` slot
expansion (CR 115.1, 115.3–5, 601.2c, 603.3d, 702.11, 702.16).
-/

namespace Mtg.Engine
namespace Game

/-- Whether `caster` may target `o` (CR 115.1, 702.11b, 702.16b, 810.5). -/
def canBeTargetedBy (g : Game) (caster : PlayerId) (o : GameObject)
    (sourceId : Option ObjectId := none) : Bool :=
  let src? := g.targetingSourceObject? sourceId
  let srcBlocked :=
    match src? with
    | some src =>
      let isAb :=
        src.abilityEffect.isSome || src.triggeredAbility.isSome || src.isReflexive ||
          src.zone != .stack
      g.protectedFrom o src || g.cantBeTargetedBySource o src caster isAb
    | none => (g.effectiveKeywords o).contains (.protection .everything)
  !g.hasShroud o &&
  (!g.hasHexproofFrom o src? || g.ignoresHexproofAndWard o || g.controlledBy o caster ||
      (g.controllerOf o).any (g.areTeammates · caster)) && !srcBlocked

/-- Player targets `caster` may choose. A player with hexproof or protection is
not a legal target when prohibited (CR 702.11c / 702.16b). -/
def legalPlayerTargets (g : Game) (caster : PlayerId) (ps : Array Player)
    (sourceId : Option ObjectId := none) : Array Target :=
  g.playerTargets (ps.filter (fun pl => g.playerCanBeTargetedBy caster pl.id sourceId))

/-- Battlefield permanents matching `pred` that `caster` may target. -/
def legalPermanentTargets (g : Game) (caster : PlayerId) (pred : GameObject → Bool)
    (sourceId : Option ObjectId := none) : Array Target :=
  g.battlefield.filter (fun o => pred o && g.canBeTargetedBy caster o sourceId)
    |>.map (fun o => Target.permanent o.id)

/-- Whether `caster` may target off-battlefield card `o` (CR 115.1 / Tomik, Distinguished Advokist).
Hexproof and shroud do not apply off the battlefield (CR 702.11b), but explicit targeting
prohibitions (`StaticGameRule.cantBeTargetedBy`) do. -/
def cardCanBeTargetedBy (g : Game) (caster : PlayerId) (o : GameObject)
    (sourceId : Option ObjectId := none) : Bool :=
  match g.targetingSourceObject? sourceId with
  | some src =>
    let isAb :=
      src.abilityEffect.isSome || src.triggeredAbility.isSome || src.isReflexive ||
        src.zone != .stack
    !g.cantBeTargetedBySource o src caster isAb
  | none =>
    !g.anyStaticRuleFor o fun src srcCtrl outerScope? r =>
      match r with
      | .game (.cantBeTargetedBy rs .anyObject cf false) =>
        g.ruleScopeMatches src srcCtrl o outerScope? rs &&
          g.matchStaticPlayerFilterFull src srcCtrl cf caster
      | _ => false

/-- Cards in `p`'s graveyard matching `pred` (CR 404 / 115.1). Hexproof does
not apply off the battlefield (CR 702.11b). -/
def legalGraveyardCardTargets (g : Game) (p : PlayerId) (pred : GameObject → Bool) :
    Array Target :=
  ((g.findPlayer? p).map (·.graveyard) |>.getD #[]).filterMap (fun id =>
    match g.findObject? id with
    | some o => if isDiscardableCard o && pred o then some (Target.card o.id) else none
    | none => none)

/-- Spells on the stack matching `pred` (not activated or triggered abilities). -/
def stackSpells (g : Game) (pred : GameObject → Bool := fun _ => true) : Array GameObject :=
  g.stack.filterMap (fun e =>
    match g.findObject? e.objectId with
    | some o =>
      if o.abilityEffect.isNone && o.triggeredAbility.isNone && pred o then some o
      else none
    | none => none)

/-- Legal spell-on-the-stack targets matching `pred` (CR 115.1 / 115.5). -/
def legalStackSpellTargets (g : Game) (pred : GameObject → Bool)
    (excludeId : Option ObjectId := none) : Array Target :=
  let selfId := excludeId.orElse (fun _ => g.proposedSpell.map (·.spellId))
  g.stackSpells (fun o => some o.id != selfId && pred o) |>.map (fun o => Target.card o.id)

/-- Whether this target is a spell on the stack that `p` controls. -/
def isOwnStackSpellTarget (g : Game) (p : PlayerId) : Target → Bool
  | .card oid =>
    (g.findObject? oid).any (fun o => o.zone == .stack && g.controlledBy o p)
  | _ => false

/-- Whether this target is a spell on the stack an opponent of `p` controls. -/
def isOppStackSpellTarget (g : Game) (p : PlayerId) : Target → Bool
  | .card oid =>
    (g.findObject? oid).any (fun o =>
      o.zone == .stack && (g.livingOpponents p).any (fun pl => g.controlledBy o pl.id))
  | _ => false

/-- Whether the spell being cast or resolved paid its teamwork cost (CR 601.2 / 608.2 / 707.10).
Checks an active `proposedSpell` first (including mid-resolution casts), then an
active spell-copy retargeting prompt (`.newTargetsForCopies` / `.newTargetsForCopySlot`,
MSH Ruling 365), then `resolvingSpell`. -/
def spellPaidTeamwork (g : Game) : Bool :=
  match g.proposedSpell with
  | some prop => prop.teamworkPaid || g.teamworkPaid prop.spellId
  | none =>
    let copyTargetId? : Option ObjectId :=
      match g.pending with
      | .resolutionChoice _ (.retargetStackObjects copies ..) => copies[0]?
      | _ => none
    match copyTargetId?.orElse (fun _ => g.resolvingSpell) with
    | some id => g.teamworkPaid id
    | none => false

/-! ### Unified `TargetDomain` / `TargetSlot` / `TargetSpec` Evaluation (CR 115) -/

def pushUniqueTarget (acc : Array Target) (t : Target) : Array Target :=
  if acc.contains t then acc else acc.push t

/-- Resolve conditional domain relaxation (`altDomainIf?`, e.g. Teamwork
relaxation during CR 601.2b–c, copy retargeting, or resolution). -/
def effectiveSlotDomain (g : Game) (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[]) : TargetDomain :=
  match slot.altDomainIf? with
  | none => slot.domain
  | some (cond, altDomain) =>
    let copyTargetId? : Option ObjectId :=
      match g.pending with
      | .resolutionChoice _ (.retargetStackObjects copies ..) => copies[0]?
      | _ => none
    let effSource :=
      sourceId.orElse fun _ =>
        (g.proposedSpell.map (·.spellId)).orElse fun _ =>
          copyTargetId?.orElse fun _ => g.resolvingSpell
    let env : EvalEnv := { controller := caster, sourceId := effSource, targetSlots := priorTargetSlots }
    if EvalExpr.evalCondition g env cond then altDomain else slot.domain

def targetingTriggerEnv (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (stackObjId? : Option ObjectId)
    (priorTargetSlots : Array (Array Target) := #[]) (chosenX : Nat := 0)
    (eventAmountOverride : Option Int := none)
    (triggerPlayersOverride : Array (TriggerPlayerRole × PlayerId) := #[]) : EvalEnv :=
  let effStackId? := stackObjId?.orElse fun _ => g.resolvingAbility
  let stackObj? := effStackId?.bind g.findObject?
  let stackEntry? := effStackId?.bind fun sid => g.stack.find? (·.objectId == sid)
  let stepEnv :=
    match stackEntry? with
    | some se => if !se.delayedStepEnv.isEmpty then se.delayedStepEnv else g.currentStepEnv
    | none => g.currentStepEnv
  let lkiObjects :=
    match stackEntry? with
    | some se => if !se.triggerLkiObjects.isEmpty then se.triggerLkiObjects else g.currentTriggerLkiObjects
    | none => g.currentTriggerLkiObjects
  let trigSubj? := stackObj?.bind (·.triggerCauseId)
  let trigSubjs := (stackObj?.map (·.triggerCauseIds)).getD #[]
  let trigAtt? := stackObj?.bind (·.triggerCauseAttachmentId?)
  let trigCtrl? := stackObj?.bind (·.triggerCauseController)
  let trigCausePlayers := (stackObj?.map (·.triggerCausePlayers)).getD #[]
  let trigSubjCtrl? :=
    ((trigSubj?.bind g.findObject?).bind fun o =>
      if o.isOnBattlefield then g.controllerOf o else none)
    |>.orElse (fun _ => (trigSubj?.bind g.lastKnownBefore?).bind (·.controller))
    |>.orElse (fun _ => trigCtrl?)
  let trigPlayers : Array (TriggerPlayerRole × PlayerId) :=
    (match trigSubjCtrl? with | some p => #[(.controllerOfSubject, p)] | none => #[]) ++
    (match trigCtrl? with | some p => #[(.actor, p)] | none => #[]) ++
    (trigCausePlayers.map fun p => (.damagedPlayer, p))
  { controller := caster
    sourceId
    targetSlots := priorTargetSlots
    triggerSubjectId := trigSubj?
    triggerSubjectIds := trigSubjs
    triggerSubjectSnapshot := trigSubj?.bind g.lastKnownBefore?
    triggerAttachmentId? := trigAtt?
    triggerPlayers := if triggerPlayersOverride.isEmpty then trigPlayers else triggerPlayersOverride
    eventAmount := eventAmountOverride.getD ((stackObj?.bind (fun so => g.lastKnownPowerOf? so.id)).getD 0)
    stepEnv
    lkiObjects
    chosenX }

@[noinline] def legalTargetsForDomainLeaf (g : Game) (caster : PlayerId)
    (domain : TargetDomain) (sourceId : Option ObjectId) (selfStackId : Option ObjectId)
    (env : EvalEnv) : Array Target :=
  match domain with
  | .player pf =>
    let ps := g.livingPlayers.filter fun pl =>
      EvalExpr.matchesPlayerFilter g env pf pl.id
    g.legalPlayerTargets caster ps sourceId
  | .anyTarget rp =>
    -- CR 115.4: "any target" is a creature, planeswalker, battle, or player.
    match rp with
    | .any =>
      g.legalPlayerTargets caster g.livingPlayers sourceId ++
        g.legalPermanentTargets caster (fun o =>
          o.isOnBattlefield && (g.isCreature o || g.isPlaneswalker o || g.isBattle o)) sourceId
    | .otherThan ref =>
      let excludeIds := EvalExpr.resolveRefIds g env ref
      g.legalPlayerTargets caster g.livingPlayers sourceId ++
        g.legalPermanentTargets caster (fun o =>
          o.isOnBattlefield && !excludeIds.contains o.id &&
            (g.isCreature o || g.isPlaneswalker o || g.isBattle o)) sourceId
    | .filtered objPred pf =>
      let ps := g.livingPlayers.filter fun pl =>
        EvalExpr.matchesPlayerFilter g env pf pl.id
      g.legalPlayerTargets caster ps sourceId ++
        g.legalPermanentTargets caster (fun o =>
          o.isOnBattlefield && (g.isCreature o || g.isPlaneswalker o || g.isBattle o) &&
            EvalExpr.evalObjectPred g env (.live o) objPred) sourceId
  | .stackAbility ctrl srcPred kind singleTargetOnly targets? =>
    g.stack.filterMap fun e =>
      match g.findObject? e.objectId with
      | none => none
      | some o =>
        let kindOk :=
          match kind with
          | .activatedOrTriggered => o.abilityEffect.isSome || o.triggeredAbility.isSome
          | .activated => o.abilityEffect.isSome && o.triggeredAbility.isNone
          | .triggered => o.triggeredAbility.isSome
        let targetsOk :=
          match targets? with
          | none => true
          | some tgtExpr =>
            match tgtExpr with
            | .object objExpr =>
              let ids := (EvalExpr.evalObjects g env objExpr).filterMap ObjectView.id?
              e.targets.any fun | .permanent oid | .card oid => ids.contains oid | _ => false
            | .player pExpr =>
              let ps := EvalExpr.evalPlayer g env pExpr
              e.targets.any fun | .player q => ps.contains q | _ => false
            | .either objExpr pExpr =>
              let ids := (EvalExpr.evalObjects g env objExpr).filterMap ObjectView.id?
              let ps := EvalExpr.evalPlayer g env pExpr
              e.targets.any fun
                | .permanent oid | .card oid => ids.contains oid
                | .player q => ps.contains q
        if o.zone == .stack && some o.id != selfStackId &&
            kindOk &&
            (!singleTargetOnly || e.targets.size == 1) &&
            targetsOk &&
            (g.controllerOf o).any (EvalExpr.matchesPlayerFilter g env ctrl) then
          if srcPred == .anyObject then some (Target.card o.id)
          else
            match o.sourceId.bind g.damageSourceById? with
            | some src =>
              if EvalExpr.evalObjectPred g env (.live src) srcPred then some (Target.card o.id)
              else none
            | none => none
        else none
  | .object zs pred =>
    let ownerOk (o : GameObject) : Bool :=
      match zs.owner with
      | .any => true
      | .matching pf => EvalExpr.matchesPlayerFilter g env pf o.owner
      | .ofPlayer pe => (EvalExpr.evalPlayer g env pe).contains o.owner
    let matchingOwners : Array PlayerId :=
      match zs.owner with
      | .any => g.livingPlayers.map (·.id)
      | .matching pf =>
        (g.livingPlayers.filter fun pl => EvalExpr.matchesPlayerFilter g env pf pl.id).map (·.id)
      | .ofPlayer pe => EvalExpr.evalPlayer g env pe
    let collectZone (zk : ZoneKind) : Array Target :=
      match zk with
      | .battlefield =>
        g.legalPermanentTargets caster (fun o =>
          o.isOnBattlefield && ownerOk o && EvalExpr.evalObjectPred g env (.live o) pred) sourceId
      | .stack =>
        g.stack.filterMap fun e =>
          match g.findObject? e.objectId with
          | some o =>
            if o.zone == .stack && some o.id != selfStackId && ownerOk o &&
                EvalExpr.evalObjectPred g env (.live o) pred then
              some (Target.card o.id)
            else none
          | none => none
      | .graveyard =>
        matchingOwners.foldl (fun acc pid =>
          acc ++ g.legalGraveyardCardTargets pid (fun o =>
            EvalExpr.evalObjectPred g env (.live o) pred &&
              g.cardCanBeTargetedBy caster o sourceId)) #[]
      | .hand =>
        matchingOwners.foldl (fun acc pid =>
          acc ++ ((g.findPlayer? pid).map (·.hand) |>.getD #[]).filterMap fun id =>
            match g.findObject? id with
            | some o =>
              if isDiscardableCard o && EvalExpr.evalObjectPred g env (.live o) pred then
                some (Target.card o.id)
              else none
            | none => none) #[]
      | .library =>
        matchingOwners.foldl (fun acc pid =>
          acc ++ ((g.findPlayer? pid).map (·.library) |>.getD #[]).filterMap fun id =>
            match g.findObject? id with
            | some o =>
              if isDiscardableCard o && EvalExpr.evalObjectPred g env (.live o) pred then
                some (Target.card o.id)
              else none
            | none => none) #[]
      | .exile =>
        (g.zoneObjects .exile).filterMap fun o =>
          if ownerOk o && EvalExpr.evalObjectPred g env (.live o) pred then
            some (Target.card o.id)
          else none
      | .command =>
        (g.zoneObjects .command).filterMap fun o =>
          if ownerOk o && EvalExpr.evalObjectPred g env (.live o) pred then
            some (Target.card o.id)
          else none
      | .ante | .outside => #[]
    zs.zones.foldl (fun acc zk =>
      (collectZone zk).foldl pushUniqueTarget acc) #[]
  | .gameZone =>
    g.legalPlayerTargets caster g.livingPlayers sourceId
  | .emblemOrTracker =>
    (g.zoneObjects .command).filterMap fun o =>
      if o.zone == .command then some (Target.card o.id) else none
  | .anyOf _ => #[]

/-- Legal targets matching a `TargetDomain` (CR 115.1 / 115.4 / 115.5 / 702.11 / 702.16).
`sourceId` identifies the source object for `"another"` and protection (CR 702.16b);
`stackSelfId` identifies the stack spell, ability, or copy whose targets are being
checked so it cannot target itself under CR 115.5. -/
def legalTargetsForDomain (g : Game) (caster : PlayerId) (domain : TargetDomain)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (eventAmountOverride : Option Int := none)
    (triggerPlayersOverride : Array (TriggerPlayerRole × PlayerId) := #[]) : Array Target :=
  match domain with
  | .anyOf ds =>
    ds.attach.foldl (fun acc ⟨d, _⟩ =>
      (g.legalTargetsForDomain caster d sourceId stackSelfId priorTargetSlots chosenXOverride
        eventAmountOverride triggerPlayersOverride).foldl pushUniqueTarget acc) #[]
  | _ =>
    let selfStackId : Option ObjectId :=
      stackSelfId.orElse fun _ =>
        let stackSource? := sourceId.bind fun sid =>
          match g.findObject? sid with
          | some o => if o.zone == .stack then some o.id else none
          | none => none
        stackSource?.orElse fun _ =>
          match g.proposedSpell with
          | some prop =>
            if sourceId.isNone || prop.sourceId == sourceId then some prop.spellId else none
          | none => none
    let chosenXSourceId : Option ObjectId :=
      selfStackId.orElse fun _ =>
        g.resolvingSpell.bind fun rid =>
          match g.findObject? rid with
          | some ro =>
            if sourceId.isNone || some rid == sourceId || ro.sourceId == sourceId then some rid
            else none
          | none => none
    let chosenXVal : Nat :=
      match chosenXOverride with
      | some x => x
      | none =>
        let fromStack? :=
          chosenXSourceId.bind fun sid => (g.findObject? sid).bind fun o =>
            o.chosenX.orElse (fun _ => g.chosenXOf? o.id)
        (fromStack?.orElse fun _ => sourceId.bind (fun sid => (g.monstrosityXOf? sid).orElse (fun _ => g.chosenXOf? sid))).getD 0
    let env : EvalEnv :=
      targetingTriggerEnv g caster sourceId chosenXSourceId priorTargetSlots chosenXVal
        eventAmountOverride triggerPlayersOverride
    legalTargetsForDomainLeaf g caster domain sourceId selfStackId env
termination_by sizeOf domain

/-- Legal single-target candidates for one `TargetSlot`, accounting for
conditional domain overrides (`altDomainIf?`) and gating (`onlyIf?`). -/
def legalTargetsForSlot (g : Game) (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (eventAmountOverride : Option Int := none)
    (triggerPlayersOverride : Array (TriggerPlayerRole × PlayerId) := #[]) : Array Target :=
  let condOk :=
    match slot.onlyIf? with
    | none => true
    | some cond =>
      let effSource := sourceId.orElse fun _ => (g.proposedSpell.map (·.spellId)).orElse fun _ => g.resolvingSpell
      let effStack := stackSelfId.orElse fun _ => g.proposedSpell.map (·.spellId)
      let chosenXVal :=
        chosenXOverride.getD
          ((effStack.bind (fun sid =>
            (g.findObject? sid).bind fun o => o.chosenX.orElse (fun _ => g.chosenXOf? o.id))
            |>.orElse fun _ => sourceId.bind (fun sid => (g.monstrosityXOf? sid).orElse (fun _ => g.chosenXOf? sid))).getD 0)
      EvalExpr.evalCondition g
        (targetingTriggerEnv g caster effSource effStack priorTargetSlots chosenXVal
          eventAmountOverride triggerPlayersOverride) cond
  if !condOk then #[]
  else
    g.legalTargetsForDomain caster
      (g.effectiveSlotDomain caster slot sourceId priorTargetSlots) sourceId stackSelfId priorTargetSlots
      chosenXOverride eventAmountOverride triggerPlayersOverride

private def canAssignDistinctCardTypes : List (Array CardType) → Array CardType → Bool
  | [], _ => true
  | ts :: rest, used =>
    ts.any fun ty => !used.contains ty && canAssignDistinctCardTypes rest (used.push ty)

/-- Precomputed per-candidate attributes for `GroupTargetConstraint` checks
during backtracking so Layer 2/4/5 queries run once per candidate instead of on
every search node. -/
structure TargetAttrs where
  hasObj : Bool := false
  manaValue : Nat := 0
  power : Int := 0
  toughness : Int := 0
  colors : ColorSet := ColorSet.empty
  types : Array CardType := #[]
  subtypes : Array CardSubtype := #[]
  creatureSubtypes : Array CardSubtype := #[]
  name : String := ""
  names : Array String := #[]
  controller? : Option PlayerId := none
  owner? : Option PlayerId := none

/-- Precomputed group-constraint predicate (with evaluated `totalManaValueAtMost` /
`totalPowerAtMost` cap) for fast backtracking checks over cached `TargetAttrs`. -/
inductive PreparedGroupConstraint where
  | totalManaValueAtMost (cap : Nat)
  | totalPowerAtMost (cap : Int)
  | shareCharacteristic (char : SharedCharacteristic)
  | distinctControllers
  | distinctNames
  | distinctCardTypes
  | sameOwner
  | sameController
  | distinctPowers
  | distinctManaValues
  | atLeastOneCombined
  | minCardTypes (minTypes : Nat)
  | sameToughness

def prepareGroupConstraint (g : Game) (caster : PlayerId) (sourceId : Option ObjectId) :
    GroupTargetConstraint → PreparedGroupConstraint
  | .totalManaValueAtMost capExpr =>
    let capVal := EvalExpr.evalValue g { controller := caster, sourceId } capExpr
    .totalManaValueAtMost (if capVal < 0 then 0 else capVal.toNat)
  | .totalPowerAtMost capExpr =>
    let capVal := EvalExpr.evalValue g { controller := caster, sourceId } capExpr
    .totalPowerAtMost capVal
  | .shareCharacteristic char => .shareCharacteristic char
  | .distinctControllers => .distinctControllers
  | .distinctNames => .distinctNames
  | .distinctCardTypes => .distinctCardTypes
  | .sameOwner => .sameOwner
  | .sameController => .sameController
  | .distinctPowers => .distinctPowers
  | .distinctManaValues => .distinctManaValues
  | .atLeastOneCombined => .atLeastOneCombined
  | .minCardTypes n => .minCardTypes n
  | .sameToughness => .sameToughness

def computeTargetAttrs (g : Game)
    (needMv needPower needToughness needColors needTypes needSubtypes needCreatureSubtypes needName needCtrl needOwner : Bool)
    (t : Target) (useLki : Bool := false) : TargetAttrs :=
  match t with
  | .player p =>
    { controller? := if needCtrl then some p else none
      owner? := if needOwner then some p else none }
  | .permanent oid | .card oid =>
    match g.findObject? oid with
    | none =>
      if !useLki then {}
      else
        match GameEvent.lastKnownBefore? g.events oid with
        | none => {}
        | some eo =>
          { hasObj := true
            manaValue := if needMv then eo.manaValue else 0
            power := if needPower then eo.power.getD 0 else 0
            toughness := if needToughness then eo.toughness.getD 0 else 0
            colors := if needColors then eo.colors else ColorSet.empty
            types := if needTypes then eo.types else #[]
            subtypes := if needSubtypes then eo.subtypes else #[]
            creatureSubtypes :=
              if needCreatureSubtypes then eo.subtypes.filter CardSubtype.isCreatureType else #[]
            name := if needName then eo.name else ""
            names := if needName then EvalExpr.viewNames g (.lki eo) else #[]
            controller? := if needCtrl then some (eo.controller.getD eo.owner) else none
            owner? := if needOwner then some eo.owner else none }
    | some o =>
      let subs := if needSubtypes || needCreatureSubtypes then g.subtypes o else #[]
      { hasObj := true
        manaValue := if needMv then g.objectManaValue o else 0
        power := if needPower then g.power o else 0
        toughness := if needToughness then g.toughness o else 0
        colors := if needColors then g.colors o else ColorSet.empty
        types := if needTypes then g.types o else #[]
        subtypes := if needSubtypes then subs else #[]
        creatureSubtypes := if needCreatureSubtypes then subs.filter CardSubtype.isCreatureType else #[]
        name := if needName then g.name o else ""
        names := if needName then EvalExpr.viewNames g (.live o) else #[]
        controller? := if needCtrl then some ((g.controllerOf o).getD o.owner) else none
        owner? := if needOwner then some o.owner else none }

def buildTargetAttrCache (g : Game)
    (constraints : Array PreparedGroupConstraint)
    (targets : Array Target) (useLki : Bool := false) : Std.HashMap Target TargetAttrs := Id.run do
  let mut needMv := false
  let mut needPower := false
  let mut needToughness := false
  let mut needColors := false
  let mut needTypes := false
  let mut needSubtypes := false
  let mut needCreatureSubtypes := false
  let mut needName := false
  let mut needCtrl := false
  let mut needOwner := false
  for gc in constraints do
    match gc with
    | .totalManaValueAtMost _ | .distinctManaValues => needMv := true
    | .totalPowerAtMost _ | .distinctPowers => needPower := true
    | .sameToughness => needToughness := true
    | .shareCharacteristic .color => needColors := true
    | .shareCharacteristic .cardType | .shareCharacteristic .permanentType | .distinctCardTypes | .minCardTypes _ => needTypes := true
    | .shareCharacteristic .subtype | .shareCharacteristic .landType => needSubtypes := true
    | .shareCharacteristic .creatureType => needCreatureSubtypes := true
    | .shareCharacteristic .name | .distinctNames => needName := true
    | .distinctControllers | .sameController => needCtrl := true
    | .sameOwner => needOwner := true
    | .atLeastOneCombined => pure ()
  let mut cache : Std.HashMap Target TargetAttrs := {}
  for t in targets do
    if !cache.contains t then
      cache := cache.insert t (computeTargetAttrs g needMv needPower needToughness needColors needTypes needSubtypes needCreatureSubtypes needName needCtrl needOwner t (useLki := useLki))
  return cache

/-- True when `slot` (its domain, `altDomainIf?`, `onlyIf?`, or constraints)
references a target slot (`.target si` or `.allTargets`) whose chosen target(s)
differ between `origSlots` and `candSlots` (CR 115.7d / 707.10c). -/
def slotDependencyChanged (slot : TargetSlot)
    (origSlots candSlots : Array (Array Target)) : Bool :=
  let fold : AstFold Bool := {
    expr := {
      shortCircuit := id
      onObjectRef := fun r acc => acc || match r with | .target si => origSlots[si]? != candSlots[si]? | _ => false
      onPlayerExpr := fun p acc => acc || match p with | .target si => origSlots[si]? != candSlots[si]? | _ => false
      onObjectExpr := fun o acc => acc || match o with
        | .target si => origSlots[si]? != candSlots[si]?
        | .allTargets => origSlots != candSlots
        | _ => false
    }
  }
  fold.foldTargetSlot false slot

def satisfiesPreparedConstraintWith (attrOf : Target → TargetAttrs)
    (gc : PreparedGroupConstraint) (targets : Array Target) : Bool :=
  match gc with
  | .minCardTypes minTypes =>
    let distinctTypes := targets.foldl (fun acc t =>
      (attrOf t).types.foldl (fun a ty => if a.contains ty then a else a.push ty) acc) #[]
    distinctTypes.size ≥ minTypes
  | _ =>
  if targets.isEmpty then true
  else
    match gc with
    | .minCardTypes _ => true
    | .totalManaValueAtMost cap =>
      let total := targets.foldl (fun acc t => acc + (attrOf t).manaValue) 0
      total ≤ cap
    | .totalPowerAtMost cap =>
      let total : Int := targets.foldl (fun acc t => acc + (attrOf t).power) 0
      total ≤ cap
    | .shareCharacteristic char =>
      if !targets.all (fun t => (attrOf t).hasObj) then false
      else
        match char with
        | .color =>
          Color.all.any fun c => targets.all fun t => (attrOf t).colors.contains c
        | .cardType =>
          match targets[0]? with
          | none => true
          | some t0 =>
            (attrOf t0).types.any fun ty => targets.all fun t => (attrOf t).types.contains ty
        | .permanentType =>
          match targets[0]? with
          | none => true
          | some t0 =>
            (attrOf t0).types.any fun ty => ty.isPermanentType && targets.all fun t => (attrOf t).types.contains ty
        | .creatureType =>
          match targets[0]? with
          | none => true
          | some t0 =>
            (attrOf t0).creatureSubtypes.any fun s =>
              targets.all fun t => (attrOf t).creatureSubtypes.contains s
        | .landType =>
          if targets.size ≤ 1 then true
          else
            match targets[0]? with
            | none => true
            | some t0 =>
              (attrOf t0).subtypes.any fun s =>
                s.kind == .land && targets.all fun t => (attrOf t).subtypes.contains s
        | .subtype =>
          match targets[0]? with
          | none => true
          | some t0 =>
            (attrOf t0).subtypes.any fun s =>
              targets.all fun t => (attrOf t).subtypes.contains s
        | .name =>
          -- CR 201.2a / 709.4a / 709.5: nameless face-down permanents and fully-locked Rooms have no name
          -- and never share a name; a Room with two unlocked doors has both half names.
          match targets[0]? with
          | none => true
          | some t0 =>
            (attrOf t0).names.any fun nm =>
              !nm.isEmpty && targets.all fun t => (attrOf t).names.contains nm
    | .distinctControllers =>
      Id.run do
        let mut seen : Array PlayerId := #[]
        for t in targets do
          match (attrOf t).controller? with
          | none => return false
          | some c =>
            if seen.contains c then return false
            seen := seen.push c
        return true
    | .distinctNames =>
      -- CR 201.2a / 709.4a / 709.5: nameless face-down permanents and fully-locked Rooms have no name
      -- and never share a name; two targets fail distinctNames if they share any unlocked half name.
      Id.run do
        let mut seen : Array String := #[]
        for t in targets do
          let a := attrOf t
          if a.hasObj then
            for nm in a.names do
              if !nm.isEmpty then
                if seen.contains nm then return false
                seen := seen.push nm
        return true
    | .distinctCardTypes =>
      let typeSets : Array (Array CardType) := targets.map fun t => (attrOf t).types
      canAssignDistinctCardTypes typeSets.toList #[]
    | .sameOwner =>
      match targets[0]? with
      | none => true
      | some t0 =>
        match (attrOf t0).owner? with
        | none => false
        | some ow => targets.all fun t => (attrOf t).owner? == some ow
    | .sameController =>
      match targets[0]? with
      | none => true
      | some t0 =>
        match (attrOf t0).controller? with
        | none => false
        | some c => targets.all fun t => (attrOf t).controller? == some c
    | .distinctPowers =>
      Id.run do
        let mut seen : Array Int := #[]
        for t in targets do
          let a := attrOf t
          if !a.hasObj then return false
          if seen.contains a.power then return false
          seen := seen.push a.power
        return true
    | .distinctManaValues =>
      Id.run do
        let mut seen : Array Nat := #[]
        for t in targets do
          let a := attrOf t
          if !a.hasObj then return false
          if seen.contains a.manaValue then return false
          seen := seen.push a.manaValue
        return true
    | .atLeastOneCombined => !targets.isEmpty
    | .sameToughness =>
      match targets[0]? with
      | none => true
      | some t0 =>
        let a0 := attrOf t0
        a0.hasObj && targets.all fun t =>
          let a := attrOf t
          a.hasObj && a.toughness == a0.toughness

def satisfiesPreparedConstraint (cache : Std.HashMap Target TargetAttrs)
    (gc : PreparedGroupConstraint) (targets : Array Target) : Bool :=
  satisfiesPreparedConstraintWith (fun t => cache.getD t {}) gc targets

/-- Whether a tuple of chosen targets jointly satisfies `gc` (CR 115.3 / 205.2 / 601.2c).
Monotone under adding targets to a partial tuple, so it can be used both for
complete-tuple validation and for backtracking pruning. -/
def satisfiesGroupConstraint (g : Game) (caster : PlayerId) (sourceId : Option ObjectId)
    (gc : GroupTargetConstraint) (targets : Array Target) (useLki : Bool := false) : Bool :=
  if targets.isEmpty then true
  else
    let pgc := prepareGroupConstraint g caster sourceId gc
    let cache := buildTargetAttrCache g #[pgc] targets (useLki := useLki)
    satisfiesPreparedConstraint cache pgc targets

/-- Backtracking solver for a partial or complete flat-position assignment over
`spec` honoring CR 115.3 pairwise distinctness (`spec.distinctPosGroups`) and all
intra- and cross-slot `GroupTargetConstraint`s (`spec.constraintPosGroups`).
Optional positions (`spec.isOptionalPos pos`) may remain unassigned (CR 115.1c).
Uses an $O(1)$ / linear unconstrained fast path when no group constraints couple
slots, precomputed `TargetAttrs`, and `startIdx` combination symmetry-breaking
for symmetric positions within the same slot. -/
def findValidAssignment (g : Game) (caster : PlayerId) (sourceId : Option ObjectId)
    (spec : TargetSpec) (rest : List (Nat × Array Target))
    (chosen : Array (Nat × Target)) : Option (Array (Nat × Target)) :=
  if rest.isEmpty then some chosen
  else
  let distinctGrps := spec.distinctPosGroups
  let rawConstraintGrps := spec.constraintPosGroups
  -- Fast path: when no group constraints exist and every distinct-group lies inside a
  -- single slot (the common CR 115.3 case) with uniform candidate arrays per group,
  -- greedy first-available assignment is sound, complete, and linear-time.
  let distinctWithinSingleSlot :=
    distinctGrps.all fun grp =>
      match grp[0]? with
      | none => true
      | some g0 =>
        let s0 := spec.slotIndexOfPos g0
        grp.all (fun pos => spec.slotIndexOfPos pos == s0)
  let allSameSlotParts : Bool :=
    if !rawConstraintGrps.isEmpty || !distinctWithinSingleSlot then false
    else Id.run do
      let mut seenSlotParts : Array (Nat × Array Target) := #[]
      for (pos, part) in rest do
        let si := spec.slotIndexOfPos pos
        match seenSlotParts.find? (·.1 == si) with
        | some (_, prevPart) =>
          if prevPart != part then return false
        | none => seenSlotParts := seenSlotParts.push (si, part)
      return true
  if allSameSlotParts then
    Id.run do
      let mut cur := chosen
      for (pos, part) in rest do
        let pick? := part.find? fun t =>
          cur.all fun (j, u) =>
            !(u == t && distinctGrps.any (fun grp => grp.contains pos && grp.contains j))
        match pick? with
        | some t => cur := cur.push (pos, t)
        | none =>
          if !spec.isOptionalPos pos then return none
      return some cur
  else
  let preparedGrps : Array (PreparedGroupConstraint × Array Nat) :=
    rawConstraintGrps.map fun (gc, grp) => (g.prepareGroupConstraint caster sourceId gc, grp)
  let attrCache : Std.HashMap Target TargetAttrs :=
    if preparedGrps.isEmpty then {}
    else
      let allTargets : Array Target := Id.run do
        let mut ts : Array Target := chosen.map (·.2)
        for (_, part) in rest do
          for t in part do
            ts := ts.push t
        return ts
      buildTargetAttrCache g (preparedGrps.map Prod.fst) allTargets
  let rec go : List (Nat × Array Target) → Array (Nat × Target) →
      Option (Nat × Nat × Array Target × Nat) → Option (Array (Nat × Target))
    | [], cur, _ => some cur
    | (pos, part) :: tail, cur, prevSym? =>
      let curSlot := spec.slotIndexOfPos pos
      let startIdx : Nat :=
        match prevSym? with
        | some (prevPos, prevSlot, prevPart, prevIdx) =>
          if prevSlot == curSlot && prevPart == part &&
              distinctGrps.any (fun grp => grp.contains pos && grp.contains prevPos) &&
              preparedGrps.all (fun (_, grp) => grp.contains pos == grp.contains prevPos) then
            prevIdx + 1
          else 0
        | none => 0
      let compatible (t : Target) : Bool :=
        cur.all (fun (j, u) =>
          !(u == t && distinctGrps.any (fun grp => grp.contains pos && grp.contains j))) &&
        preparedGrps.all (fun (pgc, grp) =>
          if !grp.contains pos then true
          else
            let inGrp := (cur.filter fun (j, _) => grp.contains j).map (·.2)
            satisfiesPreparedConstraint attrCache pgc (inGrp.push t))
      let fromPick : Option (Array (Nat × Target)) := Id.run do
        for idx in [startIdx : part.size] do
          if let some t := part[idx]? then
            if compatible t then
              if let some ans := go tail (cur.push (pos, t)) (some (pos, curSlot, part, idx)) then
                return some ans
        return none
      match fromPick with
      | some ans => some ans
      | none =>
        if spec.isOptionalPos pos then
          go tail cur none
        else none
  go rest chosen none

/-- Whether required flat positions `rest` of `spec` can each be given a target
from their candidate list, extending `chosen`, while satisfying CR 115.3
distinctness and every `GroupTargetConstraint` (CR 115.1c / 601.2c). -/
def slotAssignmentExists (g : Game) (caster : PlayerId) (sourceId : Option ObjectId)
    (spec : TargetSpec) (rest : List (Nat × Array Target))
    (chosen : Array (Nat × Target)) : Bool :=
  (g.findValidAssignment caster sourceId spec rest chosen).isSome

/-- Find `count` distinct legal targets in `candidates` satisfying an optional
`GroupTargetConstraint` (used by the demonstration agent for constrained
multi-target `"target"` words like `twoNonlandsSharingType`). -/
def findValidTargetsForCount (g : Game) (caster : PlayerId) (sourceId : Option ObjectId)
    (candidates : Array Target) (count : Nat)
    (gc? : Option GroupTargetConstraint) : Option (Array Target) :=
  match gc? with
  | none =>
    if candidates.size ≥ count then some (candidates.extract 0 count) else none
  | some gc =>
    let pgc := g.prepareGroupConstraint caster sourceId gc
    let cache := buildTargetAttrCache g #[pgc] candidates
    let rec go (need : Nat) (startIdx : Nat) (picked : Array Target) : Option (Array Target) :=
      match need with
      | 0 => some picked
      | k + 1 =>
        if candidates.size - startIdx < k + 1 then none
        else Id.run do
          for idx in [startIdx:candidates.size] do
            if let some t := candidates[idx]? then
              if !picked.contains t then
                let next := picked.push t
                if satisfiesPreparedConstraint cache pgc next then
                  if let some ans := go k (idx + 1) next then
                    return some ans
          return none
    go count 0 #[]

/-- Expand any `forEach?` slot (`"for each opponent, ..."` / `"for each player, ..."`)
into one concrete per-seat `TargetSlot` per matching player (CR 601.2c / 602.2b).
When `stackObjId` has a recorded `CastEvent.proposed` / `TriggerQueueEvent.putOnStack`,
preserves players who were in the game at announcement so mid-stack departures do
not shift slot indices. -/
def expandForEachSpec (g : Game) (p : PlayerId) (spec : TargetSpec)
    (allowsZero : Bool := false) (stackObjId : Option ObjectId := none)
    (sourceId : Option ObjectId := none) : TargetSpec :=
  if !spec.slots.any (fun s => s.forEach?.isSome || s.xBound?.isSome) then spec
  else
    let propIdx? :=
      stackObjId.bind fun oid =>
        let rootId := GameEvent.rootCopiedSpellId g.events oid
        g.events.findIdx? fun ev =>
          match ev.change with
          | .rules (.cast (.proposed sid ..))
          | .rules (.triggerQueue (.putOnStack sid ..)) => sid == rootId
          | _ => false
    let inGameAtAnnouncement (pl : Player) : Bool :=
      match propIdx? with
      | some idx =>
        let later := g.events.extract (idx + 1) g.events.size
        g.stillInGame pl.id || later.any fun ev =>
          match ev.change with
          | .rules (.player (.lost q _)) | .rules (.player (.leftGame q)) => q == pl.id
          | _ => false
      | none => g.stillInGame pl.id
    Id.run do
      let mut outSlots : Array TargetSlot := #[]
      let mut slotMap : Array (Array Nat) := #[]
      let effSrcId :=
        sourceId.orElse fun _ =>
          stackObjId.bind fun oid =>
            ((g.findObject? oid).bind (·.sourceId)).orElse (fun _ => some oid)
      let envX : EvalEnv := { controller := p, sourceId := effSrcId }
      let resolveSlotXBound (slot : TargetSlot) : TargetSlot :=
        match slot.xBound? with
        | none => slot
        | some .eventAmount =>
          match stackObjId.bind g.lastKnownPowerOf? with
          | some lkp =>
            let xVal := lkp.toNat
            let count' :=
              match slot.count with
              | .upToX => .upTo xVal
              | .exactX => .exact xVal
              | other => other
            { slot with count := count', xBound? := none }
          | none => slot
        | some expr =>
          let xVal := (EvalExpr.evalValue g envX expr).toNat
          let count' :=
            match slot.count with
            | .upToX => .upTo xVal
            | .exactX => .exact xVal
            | other => other
          { slot with count := count', xBound? := none }
      for rawSlot in spec.slots do
        let slot := resolveSlotXBound rawSlot
        let startIdx := outSlots.size
        match slot.forEach? with
        | some pf =>
          let poisonAtAnnouncement (pl : Player) : Nat :=
            match propIdx? with
            | none => pl.poison
            | some idx =>
              let later := g.events.extract (idx + 1) g.events.size
              let delta : Int := later.foldl (fun acc ev =>
                match ev.change with
                | .rules (.permanent (.counters (.player q) .poison (.put n) _)) =>
                  if q == pl.id then acc + Int.ofNat n else acc
                | .rules (.permanent (.counters (.player q) .poison (.removed n) _)) =>
                  if q == pl.id then acc - Int.ofNat n else acc
                | _ => acc) 0
              (Int.ofNat pl.poison - delta).toNat
          let matchesForEachPred (pl : Player) : Bool :=
            match pf.pred with
            | .any => true
            | .metric .poisonCounters op (.const rhs) =>
              op.eval (Int.ofNat (poisonAtAnnouncement pl)) rhs
            | _ => EvalExpr.evalPlayerPred g { controller := p } pl.id pf.pred
          let matchesForEach (pl : Player) : Bool :=
            inGameAtAnnouncement pl &&
              (match pf.relation with
               | .anyPlayer => true
               | .you => pl.id == p
               | .opponent => pl.id != p && !g.areTeammates p pl.id
               | .teammate => pl.id != p && g.areTeammates p pl.id
               | .yourTeam => pl.id == p || g.areTeammates p pl.id) &&
              matchesForEachPred pl
          let matched := g.players.filter matchesForEach
          let count :=
            if allowsZero then CountRange.ofBounds 0 (max 1 slot.count.maxCount)
            else slot.count
          for pl in matched do
            let subSlot : TargetSlot := { slot with
              domain := slot.domain.substituteForEach pf (.seat pl.id.idx)
              count
              forEach? := none
              forEachSkipEmpty := false }
            if !slot.forEachSkipEmpty || propIdx?.isSome ||
                !(g.legalTargetsForSlot p subSlot effSrcId stackObjId).isEmpty then
              outSlots := outSlots.push subSlot
        | none =>
          outSlots := outSlots.push slot
        let endIdx := outSlots.size
        slotMap := slotMap.push ((List.range (endIdx - startIdx)).toArray.map (· + startIdx))
      let outCross := spec.crossSlotConstraints.filterMap fun c =>
        let mapped := c.slots.foldl (fun acc si => acc ++ (slotMap[si]?.getD #[])) #[]
        if mapped.size > 1 then some { c with slots := mapped } else none
      return { slots := outSlots, crossSlotConstraints := outCross }

private def exprMentionsTargetSlotFold : ExprFold Bool := {
  shortCircuit := id
  onObjectRef := fun r acc => acc || match r with | .target _ => true | _ => false
  onPlayerExpr := fun p acc => acc || match p with | .target _ => true | _ => false
  onObjectExpr := fun o acc => acc || match o with | .target _ | .allTargets => true | _ => false
}

private def targetDomainMentionsTarget : TargetDomain → Bool
  | .object zs pred =>
    exprMentionsTargetSlotFold.foldZoneSetSpec false zs ||
      exprMentionsTargetSlotFold.foldObjectPred false pred
  | .player pf => exprMentionsTargetSlotFold.foldPlayerFilter false pf
  | .anyTarget (.otherThan ref) => exprMentionsTargetSlotFold.foldObjectRef false ref
  | .anyTarget (.filtered op pf) =>
    exprMentionsTargetSlotFold.foldObjectPred false op ||
      exprMentionsTargetSlotFold.foldPlayerFilter false pf
  | .anyTarget .any => false
  | .stackAbility ctrl src _ _ targets? =>
    exprMentionsTargetSlotFold.foldPlayerFilter false ctrl ||
      exprMentionsTargetSlotFold.foldObjectPred false src ||
      targets?.any fun
        | .object o => exprMentionsTargetSlotFold.foldObjectExpr false o
        | .player p => exprMentionsTargetSlotFold.foldPlayerExpr false p
        | .either o p =>
          exprMentionsTargetSlotFold.foldObjectExpr false o ||
            exprMentionsTargetSlotFold.foldPlayerExpr false p
  | .anyOf ds => ds.attach.any fun ⟨d, _⟩ => targetDomainMentionsTarget d
  | .gameZone | .emblemOrTracker => false
termination_by d => sizeOf d

private def slotMentionsTarget (s : TargetSlot) : Bool :=
  targetDomainMentionsTarget s.domain ||
    (s.onlyIf?.map Condition.mentionsTarget |>.getD false) ||
    (s.altDomainIf?.map (fun (c, d) => c.mentionsTarget || targetDomainMentionsTarget d) |>.getD false) ||
    (s.altCountIf?.map (fun (c, _) => c.mentionsTarget) |>.getD false)

/-- Drop `TargetSlot`s whose target-independent `onlyIf?` gate is currently false
(e.g. Hulk's Thunderclap's third target when its optional additional cost was not announced),
remapping `crossSlotConstraints` indices to the surviving active slots. -/
def pruneInactiveOnlyIfSpec (g : Game) (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none) : TargetSpec :=
  if !spec.slots.any (fun s => s.onlyIf?.any (!·.mentionsTarget)) then spec
  else
    let effSource := sourceId.orElse fun _ => (g.proposedSpell.map (·.spellId)).orElse fun _ => g.resolvingSpell
    let effStack := stackSelfId.orElse fun _ => g.proposedSpell.map (·.spellId)
    let chosenXVal :=
      chosenXOverride.getD
        ((effStack.bind (fun sid =>
          (g.findObject? sid).bind fun o => o.chosenX.orElse (fun _ => g.chosenXOf? o.id))
          |>.orElse fun _ => sourceId.bind (fun sid => (g.monstrosityXOf? sid).orElse (fun _ => g.chosenXOf? sid))).getD 0)
    let env : EvalEnv := targetingTriggerEnv g caster effSource effStack #[] chosenXVal
    let keptIdx : Array (Nat × TargetSlot) :=
      (spec.slots.foldl (init := (#[], 0)) fun (acc, i) s =>
        let active :=
          match s.onlyIf? with
          | some cond => if cond.mentionsTarget then true else EvalExpr.evalCondition g env cond
          | none => true
        (if active then acc.push (i, s) else acc, i + 1)).1
    let remap (oldIdx : Nat) : Option Nat :=
      keptIdx.findIdx? (fun (oi, _) => oi == oldIdx)
    let newSlots := keptIdx.map (·.2)
    let newCross := spec.crossSlotConstraints.filterMap fun c =>
      let rs := c.slots.filterMap remap
      if rs.size == c.slots.size then some { c with slots := rs } else none
    { slots := newSlots, crossSlotConstraints := newCross }

/-- Legal targets for a unified `TargetSpec` (CR 115.1 / 115.3 / 115.5 / 601.2c / 603.3d).
Returns `#[]` when required slots cannot all be filled simultaneously while
respecting CR 115.3 distinctness, cross-slot `priorTargetSlots` dependencies,
and `GroupTargetConstraint`s. -/
def legalTargetsForSpec (g : Game) (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (eventAmountOverride : Option Int := none)
    (triggerPlayersOverride : Array (TriggerPlayerRole × PlayerId) := #[]) : Array Target :=
  let spec := g.expandForEachSpec caster spec (stackObjId := stackSelfId) (sourceId := sourceId)
  let spec := g.pruneInactiveOnlyIfSpec caster spec sourceId stackSelfId chosenXOverride
  match spec.slots.toList with
  | [] => #[]
  | [slot] =>
    let raw := g.legalTargetsForSlot caster slot sourceId stackSelfId
      (chosenXOverride := chosenXOverride)
      (eventAmountOverride := eventAmountOverride)
      (triggerPlayersOverride := triggerPlayersOverride)
    let cands :=
      match slot.groupConstraint? with
      | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
      | none => raw
    let minReq := slot.minCount
    if minReq <= 1 then
      if minReq == 0 || !cands.isEmpty then cands else #[]
    else if slot.groupConstraint?.isNone then
      if cands.size ≥ minReq then cands else #[]
    else
      let indexed := (List.range minReq).map fun pos => (pos, cands)
      if g.slotAssignmentExists caster sourceId spec indexed #[] then cands else #[]
  | _ =>
    if !spec.slots.any slotMentionsTarget then
      let slotCands : Array (Array Target) :=
        spec.slots.map fun s =>
          let raw := g.legalTargetsForSlot caster s sourceId stackSelfId
            (chosenXOverride := chosenXOverride)
            (eventAmountOverride := eventAmountOverride)
            (triggerPlayersOverride := triggerPlayersOverride)
          match s.groupConstraint? with
          | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
          | none => raw
      let totalPos := spec.totalPositions
      let indexed := (List.range totalPos).map fun pos =>
        (pos, slotCands[spec.slotIndexOfPos pos]?.getD #[])
      if g.slotAssignmentExists caster sourceId spec indexed #[] then
        slotCands.foldl (· ++ ·) #[]
      else #[]
    else
      let staticSlotCands : Array (Array Target) :=
        spec.slots.map fun s =>
          if slotMentionsTarget s then #[]
          else
            let raw := g.legalTargetsForSlot caster s sourceId stackSelfId
              (chosenXOverride := chosenXOverride)
              (eventAmountOverride := eventAmountOverride)
              (triggerPlayersOverride := triggerPlayersOverride)
            match s.groupConstraint? with
            | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
            | none => raw
      let candsForSlot (si : Nat) (priorSlots : Array (Array Target)) : Array Target :=
        match spec.slots[si]? with
        | none => #[]
        | some s =>
          if !slotMentionsTarget s then staticSlotCands[si]?.getD #[]
          else
            let raw := g.legalTargetsForSlot caster s sourceId stackSelfId priorSlots chosenXOverride
              eventAmountOverride triggerPlayersOverride
            match s.groupConstraint? with
            | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
            | none => raw
      let bucketChosen (chosen : Array (Nat × Target)) : Array (Array Target) := Id.run do
        let mut out : Array (Array Target) := Array.replicate spec.slots.size #[]
        for (p, t) in chosen do
          let si := spec.slotIndexOfPos p
          if h : si < out.size then
            out := out.set si ((out[si]'h).push t) h
        return out
      let totalPos := spec.totalPositions
      let distinctGrps := spec.distinctPosGroups
      let rawConstraintGrps := spec.constraintPosGroups
      let rec go (fuel : Nat) (pos : Nat) (chosen : Array (Nat × Target))
          (prevSym? : Option (Nat × Nat × Array Target × Nat)) : Option (Array (Nat × Target)) :=
        match fuel with
        | 0 => none
        | fuel + 1 =>
          if pos ≥ totalPos then some chosen
          else
            let si := spec.slotIndexOfPos pos
            let cands :=
              if (spec.slots[si]?.any slotMentionsTarget) then candsForSlot si (bucketChosen chosen)
              else staticSlotCands[si]?.getD #[]
            let startIdx : Nat :=
              match prevSym? with
              | some (prevPos, prevSlot, prevPart, prevIdx) =>
                if prevSlot == si && prevPart == cands &&
                    distinctGrps.any (fun grp => grp.contains pos && grp.contains prevPos) &&
                    rawConstraintGrps.all (fun (_, grp) => grp.contains pos == grp.contains prevPos) then
                  prevIdx + 1
                else 0
              | none => 0
            let compatible (t : Target) : Bool :=
              chosen.all (fun (j, u) =>
                !(u == t && distinctGrps.any (fun grp => grp.contains pos && grp.contains j))) &&
              rawConstraintGrps.all (fun (gc, grp) =>
                if !grp.contains pos then true
                else
                  let inGrp := (chosen.filter fun (j, _) => grp.contains j).map (·.2)
                  g.satisfiesGroupConstraint caster sourceId gc (inGrp.push t))
            let trySkip : Option (Array (Nat × Target)) :=
              if spec.isOptionalPos pos then
                let nextPos := max (pos + 1) (spec.posRangeOfSlot si).2
                go fuel nextPos chosen none
              else none
            match trySkip with
            | some ans => some ans
            | none =>
              Id.run do
                for idx in [startIdx : cands.size] do
                  if let some t := cands[idx]? then
                    if compatible t then
                      if let some ans := go fuel (pos + 1) (chosen.push (pos, t)) (some (pos, si, cands, idx)) then
                        return some ans
                return none
      match go (totalPos + 1) 0 #[] none with
      | none => #[]
      | some ans =>
        let ansSlots := bucketChosen ans
        Id.run do
          let mut out : Array Target := #[]
          for si in [0:spec.slots.size] do
            for t in candsForSlot si ansSlots do
              out := pushUniqueTarget out t
          for (_, t) in ans do
            out := pushUniqueTarget out t
          return out

/-- Expand `"for each opponent, ..."` and `"for each player, ..."` (`forEach?`)
slots and `xBound?` count expressions on `e` (CR 601.2c / 602.2b / 603.3d). -/
def expandEachOpponentEffect (g : Game) (p : PlayerId) (e : Effect)
    (stackObjId : Option ObjectId := none) (sourceId : Option ObjectId := none) : Effect :=
  if !e.targets.slots.any (fun s => s.forEach?.isSome || s.xBound?.isSome) then e
  else
    let expandedSpec := g.expandForEachSpec p e.targets e.allowsZeroTargets stackObjId sourceId
    { e with targets := expandedSpec }

private def astMentionsChosenX : AstFold Bool :=
  { expr := { shortCircuit := id, onValueExpr := fun v acc => acc || v == .chosenX } }

/-- True when any target slot in `spec` references `ValueExpr.chosenX` (e.g.,
`"target creature card with mana value X"`). -/
def targetSpecMentionsChosenX (spec : TargetSpec) : Bool :=
  astMentionsChosenX.foldTargetSpec false spec

/-- Whether enough distinct legal targets exist for `e` (CR 115.3 / 115.5 / 601.2c):
delegates directly to `legalTargetsForSpec` over `e.effectiveTargetSpec` after
expanding `forEach?` slots. When checking pre-announcement legality for a target
filter that references `ValueExpr.chosenX`, checks whether some non-negative `X`
admits legal targets (e.g., Jet Collector returning a creature card with MV X). -/
def effectHasEnoughTargets (g : Game) (p : PlayerId) (e : Effect)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (allowFreeX : Bool := true)
    (eventAmountOverride : Option Int := none)
    (triggerPlayersOverride : Array (TriggerPlayerRole × PlayerId) := #[]) : Bool :=
  let e := g.expandEachOpponentEffect p e stackSelfId (sourceId := sourceId)
  let spec := g.pruneInactiveOnlyIfSpec p e.effectiveTargetSpec sourceId stackSelfId
  if spec.isEmpty || spec.maxTargetCount == 0 then true
  else
    match spec.dividedDamage? with
    | some (0, _) => true
    | some (_, _) => targetSpecIsUpToDivision spec ||
        !(g.legalTargetsForSpec p spec sourceId stackSelfId
          (eventAmountOverride := eventAmountOverride)
          (triggerPlayersOverride := triggerPlayersOverride)).isEmpty
    | none =>
      if e.allowsZeroTargets || spec.allowsZero then true
      else if !(g.legalTargetsForSpec p spec sourceId stackSelfId
        (eventAmountOverride := eventAmountOverride)
        (triggerPlayersOverride := triggerPlayersOverride)).isEmpty then true
      else if allowFreeX && stackSelfId.isNone && g.proposedSpell.isNone && targetSpecMentionsChosenX spec then
        let candidateXs : Array Nat := Id.run do
          let mut xs : Array Nat := #[0]
          for o in g.objects do
            let mv := g.objectManaValue o
            if !xs.contains mv then xs := xs.push mv
            if o.isOnBattlefield && g.isCreature o then
              let pw := (max 0 (g.power o)).toNat
              if !xs.contains pw then xs := xs.push pw
              let tg := (max 0 (g.toughness o)).toNat
              if !xs.contains tg then xs := xs.push tg
          return xs
        candidateXs.any fun x =>
          !(g.legalTargetsForSpec p spec sourceId stackSelfId
            (chosenXOverride := some x)
            (eventAmountOverride := eventAmountOverride)
            (triggerPlayersOverride := triggerPlayersOverride)).isEmpty
      else false

/-- Legal targets for a triggered ability (CR 603.3d / 601.2c). `sourceId` is
the object that generated the ability, used to exclude “another” creature. -/
def legalTriggerTargets (g : Game) (p : PlayerId) (ab : TriggeredAbility)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none) : Array Target :=
  g.legalTargetsForSpec p ab.targetSpec sourceId stackSelfId

/-- True when `t` is a crime target for `actor` under CR 700.13: an opponent;
a permanent, spell, or ability an opponent controls; or a card in an
opponent's graveyard. -/
def targetCommitsCrime (g : Game) (actor : PlayerId) (t : Target) : Bool :=
  let isOpp (q : PlayerId) : Bool := q != actor && !g.areTeammates actor q
  match t with
  | .player pid => g.stillInGame pid && isOpp pid
  | .permanent oid | .card oid =>
    match g.findObject? oid with
    | none => false
    | some o =>
      match o.zone with
      | .battlefield => (g.controllerOf o).any isOpp
      | .stack =>
        ((g.stackEntry? oid).map (·.controller) |>.orElse (fun _ => o.controller)).any isOpp
      | .graveyard owner => isOpp owner
      | _ => false

/-- True when any target in `targets` causes `actor` to commit a crime
(CR 700.13). -/
def targetsCommitCrime (g : Game) (actor : PlayerId) (targets : Array Target) : Bool :=
  targets.any (g.targetCommitsCrime actor)

end Game
end Mtg.Engine
