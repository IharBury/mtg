import Mtg.Engine.Game.Event.Tasks

/-!
# `GameEvent` Smart Constructors (`Game.Event.Constructors`)

Smart constructors for building `RulesEvent`-backed `GameEvent` log entries,
compiling in parallel with `Event.Queries`.
-/

namespace Mtg.Engine
namespace GameEvent

/-- `object` moved from `fromZone` to `toZone` (CR 400.6 / 400.7). -/
def moved (turn : Nat) (before : EventObject) (fromZone toZone : Zone)
    (sacrificed : Bool := false) (discarded : Bool := false)
    (after : Option EventObject := none)
    (verb : Option ZoneVerb := none)
    (actor : Option PlayerId := none)
    (entersWith : CounterBag := #[])
    (libraryPosition : Option LibraryPosition := none)
    (meldSplitSecondary : Bool := false)
    (cause : EventCause) : GameEvent :=
  let v :=
    match verb with
    | some v => v
    | none =>
      if sacrificed then .sacrifice
      else if discarded then .discard
      else if toZone == .exile then .exile
      else if toZone == .stack then .cast
      else .put
  let beforeObj := { before with zone := fromZone }
  let afterObj :=
    match after with
    | some a => { a with zone := toZone }
    | none =>
      { before with
        zone := toZone
        controller := if toZone == .battlefield || toZone == .stack then before.controller else none
        tapped := false
        attacking := false
        blocked := false
        attackingAlone := false
        blocking := false
        attachedTo := none
        counters := if toZone == .battlefield then entersWith else #[] }
  let actor' :=
    match actor with
    | some a => some a
    | none =>
      if sacrificed || v == .sacrifice then before.controller.orElse (fun _ => some before.owner)
      else if discarded || v == .discard then
        match fromZone with
        | .hand p => some p
        | _ => some before.owner
      else none
  rules turn
    (.zone (.moved beforeObj afterObj fromZone toZone v actor' entersWith libraryPosition meldSplitSecondary))
    cause

/-- `player` drew `card` as the `nth` card this turn (CR 121.1 / 400.7). -/
def drew (turn : Nat) (player : PlayerId) (card : ObjectId) (nth : Nat)
    (firstOfOwnDrawStep : Bool := false)
    (before : Option EventObject := none)
    (after : Option EventObject := none)
    (cause : EventCause) : GameEvent :=
  let b := before.getD { id := some card, owner := player, zone := .library player }
  let a := after.getD { b with id := some card, owner := player, zone := .hand player }
  rules turn
    (.zone (.moved b a (.library player) (.hand player) (.draw nth firstOfOwnDrawStep) (some player)))
    cause

/-- `player` gained or lost life (CR 119.2 / 119.3). -/
def life (turn : Nat) (player : PlayerId) (amount : Nat)
    (gained : Bool := false) (fromDamage : Bool := false) (combat : Bool := false)
    (cause : EventCause) : GameEvent :=
  let ev :=
    if gained then LifeEvent.gained player amount
    else .lost player amount fromDamage combat
  rules turn (.life ev) cause

/-- Damage was dealt to an object (CR 120.3 / 120.4b / 120.10). -/
def damaged (turn : Nat) (source : EventObject) (object : EventObject)
    (amount : Nat) (combat : Bool := false)
    (cause : EventCause) (excess : Nat := 0) : GameEvent :=
  rules turn (.damage (.dealt #[{
    source := source
    recipient := .permanent object
    amount := amount
    combat := combat
    excess := excess }])) cause

/-- Damage was dealt to a player (CR 120.3a / 120.4b). -/
def damagedPlayer (turn : Nat) (source : EventObject) (player : PlayerId)
    (amount : Nat) (combat : Bool := false)
    (cause : EventCause) : GameEvent :=
  rules turn (.damage (.dealt #[{
    source := source
    recipient := .player player
    amount := amount
    combat := combat }])) cause

/-- Result of damage to a creature (CR 120.3e): marks `amount` damage on `object`. -/
def damageMarked (turn : Nat) (object : ObjectId) (amount : Nat)
    (cause : EventCause) : GameEvent :=
  rules turn (.damage (.marked object amount)) cause

/-- Result of cleanup (CR 514.2), regeneration (CR 701.19a), healing (CR 701.69a),
or umbra armor (CR 702.89a): clears all marked damage on `objects`. -/
def damageMarkedCleared (turn : Nat) (objects : Array ObjectId)
    (cause : EventCause) : GameEvent :=
  rules turn (.damage (.markedCleared objects)) cause

/-- Result of healing a specific amount of damage already dealt to `object` (CR 701.69a):
removes up to `amount` marked damage from `object`. -/
def damageMarkedRemoved (turn : Nat) (object : ObjectId) (amount : Nat)
    (cause : EventCause) : GameEvent :=
  rules turn (.damage (.markedRemoved object amount)) cause

/-- Damage that was prevented (CR 615.1 / 615.6). -/
def damagePrevented (turn : Nat) (source : EventObject)
    (recipient : DamageRecipient) (amount : Nat)
    (cause : EventCause) : GameEvent :=
  rules turn (.damage (.prevented source recipient amount)) cause

/-- Combat damage was assigned by attacking (`forAttackers`) or blocking
creatures (CR 510.1 / 510.4 / 703.4k). -/
def combatDamageAssigned (turn : Nat) (forAttackers : Bool)
    (assignments : Array CreatureCombatAssignment)
    (firstStrike : Bool := false)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.combat (.damageAssigned firstStrike forAttackers assignments))
    (cause.getD (.turnBased (.assignCombatDamage firstStrike)))

/-- `player` proposed casting `obj` from `fromZone` (CR 601.2a). -/
def proposed (turn : Nat) (obj : ObjectId) (player : PlayerId)
    (fromZone : Zone) (way : CastWay := .normal)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.cast (.proposed obj player fromZone way))
    (cause.getD (.gameRule .spellCast))

/-- `obj` had its modes, X value, and/or additional costs announced (CR 601.2b). -/
def announced (turn : Nat) (obj : ObjectId) (modes : Array Nat := #[])
    (x : Option Nat := none) (costs : Array AdditionalCostChoice := #[])
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.cast (.announced obj modes x costs))
    (cause.getD (.gameRule .spellCast))

/-- `obj` had its targets and/or damage division chosen (CR 601.2c–d). -/
def targeted (turn : Nat) (obj : ObjectId) (targets : Array Target)
    (division : Array Nat := #[])
    (skippedOptionalSlots : Array Nat := #[])
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.cast (.targeted obj targets division skippedOptionalSlots))
    (cause.getD (.gameRule .spellCast))

/-- `player` cast `spell` from `fromZone` (CR 601.2i). -/
def spellCast (turn : Nat) (player : PlayerId) (spell : EventObject) (fromZone : Zone)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.cast (.spellCast spell player fromZone))
    (cause.getD (.gameRule .spellCast))

/-- `player` declared `decls` as attackers (CR 508.1k / 508.3d). -/
def attackersDeclared (turn : Nat) (player : PlayerId)
    (decls : Array (EventObject × AttackTarget))
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.combat (.attackersDeclared player decls))
    (cause.getD (.turnBased .declareAttackers))

/-- `creature` entered the battlefield attacking or was made attacking by an effect (CR 508.4). -/
def becameAttacking (turn : Nat) (creature : EventObject) (target : AttackTarget)
    (cause : EventCause) : GameEvent :=
  rules turn (.combat (.becameAttacking creature target)) cause

/-- `player` declared `decls` as blockers (CR 509.1g). -/
def blockersDeclared (turn : Nat) (player : PlayerId)
    (decls : Array (EventObject × ObjectId))
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.combat (.blockersDeclared player decls))
    (cause.getD (.turnBased .declareBlockers))

/-- `attacker` became blocked by `blockers` (CR 509.1h / 509.3c). -/
def becameBlocked (turn : Nat) (attacker : EventObject) (blockers : Array ObjectId)
    (cause : Option EventCause := none)
    (blockerSnapshots : Array EventObject := #[]) : GameEvent :=
  rules turn (.combat (.becameBlocked attacker blockers blockerSnapshots))
    (cause.getD (.turnBased .declareBlockers))

/-- `newBlockers` were put onto the battlefield blocking an already-blocked `attacker`
(CR 509.4 / 509.3d / 509.3e), bringing its blocker count from `prevBlockerCount` to
`totalBlockerCount`. -/
def addedBlockers (turn : Nat) (attacker : EventObject) (newBlockers : Array ObjectId)
    (prevBlockerCount totalBlockerCount : Nat)
    (cause : Option EventCause := none)
    (blockerSnapshots : Array EventObject := #[]) : GameEvent :=
  rules turn (.combat (.addedBlockers attacker newBlockers prevBlockerCount totalBlockerCount blockerSnapshots))
    (cause.getD (.gameRule .continuousEffect))

/-- `attacker` remained unblocked after blockers were declared (CR 509.1h / 509.3g). -/
def remainedUnblocked (turn : Nat) (attacker : EventObject)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.combat (.remainedUnblocked attacker))
    (cause.getD (.turnBased .declareBlockers))

/-- `player` attacked `whom` with `attacker` (CR 508.1). -/
def attacked (turn : Nat) (player : PlayerId) (attacker : EventObject) (whom : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.combat (.attackersDeclared player #[(attacker, .player whom)]))
    (cause.getD (.turnBased .declareAttackers))

/-- `object` became tapped or untapped by a tap action (CR 701.26a). `nowTapped` is the result. -/
def tapped (turn : Nat) (object : EventObject) (nowTapped : Bool := true)
    (duringControllersTurn : Bool := false)
    (cause : EventCause) (actor : Option PlayerId := none) : GameEvent :=
  if nowTapped then
    rules turn (.permanent (.tapped object duringControllersTurn actor)) cause
  else
    rules turn (.permanent (.untapped object)) cause

/-- `actor` exerted `object` (CR 701.43a). -/
def exerted (turn : Nat) (object : EventObject) (actor : PlayerId)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.exerted object actor)) cause

/-- `player`'s next-untap-step exert lock on `object` expired (CR 701.43a). -/
def exertCleared (turn : Nat) (object : EventObject) (player : PlayerId)
    (cause : EventCause := .turnBased .untapAll) : GameEvent :=
  rules turn (.permanent (.exertCleared object player)) cause

/-- `object` connived under `controller`'s control (CR 701.50a). -/
def connived (turn : Nat) (object : EventObject) (controller : PlayerId)
    (cause : EventCause := .oneShotEffect none none none) : GameEvent :=
  rules turn (.permanent (.connived object controller)) cause

/-- `explorer` explored under `controller`'s control, revealing `revealed?` (CR 701.44a). -/
def explored (turn : Nat) (explorer : EventObject) (controller : PlayerId)
    (revealed? : Option EventObject := none)
    (cause : EventCause := .oneShotEffect none none none) : GameEvent :=
  rules turn (.permanent (.explored explorer controller revealed?)) cause

/-- `player` discovered `value` (CR 701.57a). -/
def discovered (turn : Nat) (player : PlayerId) (value : Nat)
    (cause : EventCause := .oneShotEffect none none none) : GameEvent :=
  rules turn (.player (.discovered player value)) cause

/-- `object` was exiled from `fromZone` while `actor` was activating a `costKind` ability (Market Gnome). -/
def exiledWhileActivating (turn : Nat) (object : EventObject) (fromZone : Zone)
    (costKind : CostKind) (actor : PlayerId) (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.exiledWhileActivating object fromZone costKind actor)) cause

/-- `object` mutated under `controller`'s control (CR 702.140d). -/
def mutated (turn : Nat) (object : EventObject) (controller : PlayerId)
    (cause : EventCause := .gameRule .mutate) : GameEvent :=
  rules turn (.permanent (.mutated object controller)) cause

/-- `object` evolved under `controller`'s control (CR 702.100b). -/
def evolved (turn : Nat) (object : EventObject) (controller : PlayerId)
    (cause : EventCause := .oneShotEffect none none none) : GameEvent :=
  rules turn (.permanent (.evolved object controller)) cause

/-- `object` became plotted in exile (CR 702.170a / 702.170e). -/
def becamePlotted (turn : Nat) (object : EventObject) (actor : Option PlayerId := none)
    (cause : EventCause := .oneShotEffect none none none) : GameEvent :=
  rules turn (.permanent (.becamePlotted object actor)) cause

/-- `object` trained under `controller`'s control (CR 702.149c). -/
def trained (turn : Nat) (object : EventObject) (controller : PlayerId)
    (cause : EventCause := .oneShotEffect none none none) : GameEvent :=
  rules turn (.permanent (.trained object controller)) cause

/-- `mentor` mentored `mentored` under `controller`'s control (CR 702.134a). -/
def mentored (turn : Nat) (mentor mentored : EventObject) (controller : PlayerId)
    (cause : EventCause := .oneShotEffect none none none) : GameEvent :=
  rules turn (.permanent (.mentored mentor mentored controller)) cause

/-- `a` and `b` became paired via Soulbond under `controller`'s control (CR 702.95a). -/
def paired (turn : Nat) (a b : ObjectId) (controller : PlayerId)
    (cause : EventCause := .oneShotEffect none none none) : GameEvent :=
  rules turn (.permanent (.paired a b controller)) cause

/-- `a` and `b` became unpaired (CR 702.95e). -/
def unpaired (turn : Nat) (a b : ObjectId)
    (cause : EventCause := .gameRule .leavingZone) : GameEvent :=
  rules turn (.permanent (.unpaired a b)) cause

/-- `exploiter` exploited `sacrificed` under `controller`'s control (CR 702.110a–b). -/
def exploited (turn : Nat) (exploiter sacrificed : EventObject) (controller : PlayerId)
    (cause : EventCause := .oneShotEffect none none none) : GameEvent :=
  rules turn (.permanent (.exploited exploiter sacrificed controller)) cause

/-- `battle`'s protector changed to `protector` (CR 310.9 / 310.12a / 704.5x–y). -/
def protectorChanged (turn : Nat) (battle : EventObject) (protector : Option PlayerId)
    (cause : EventCause := .gameRule .permanentSpellResolved) : GameEvent :=
  rules turn (.permanent (.protectorChanged battle protector)) cause

/-- A regeneration shield was created on `object` (CR 701.19a). -/
def regenerationShieldAdded (turn : Nat) (object : EventObject)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.regenerationShieldAdded object)) cause

/-- One regeneration shield on `object` was consumed replacing destruction (CR 701.19a). -/
def regenerationShieldConsumed (turn : Nat) (object : EventObject)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.regenerationShieldConsumed object)) cause

/-- All remaining regeneration shields on `objects` expired during cleanup (CR 514.2 / 701.19a). -/
def regenerationShieldsCleared (turn : Nat) (objects : Array ObjectId)
    (cause : EventCause := .turnBased .cleanupClear) : GameEvent :=
  rules turn (.permanent (.regenerationShieldsCleared objects)) cause

/-- Counters were put on or removed from `object` (CR 122.1). -/
def counters (turn : Nat) (player : Option PlayerId) (object : EventObject)
    (kind : CounterKind) (n : Nat) (removed : Bool := false)
    (cause : EventCause) : GameEvent :=
  let delta := if removed then CounterDelta.removed n else .put n
  rules turn (.permanent (.counters (.object object) kind delta player)) cause

/-- `player` scried or surveilled (CR 701.22 / 701.25 / 610.1). `n` cards were looked at. `asked` is the
printed number; it defaults to `n`. -/
def looked (turn : Nat) (player : PlayerId) (n : Nat) (surveil : Bool := false)
    (asked : Nat := n) (id : Option EffectId := none)
    (top : Array ObjectId := #[]) (rest : Array ObjectId := #[])
    (cause : Option EventCause := none) : GameEvent :=
  let ev : PlayerEvent :=
    if surveil then .surveilled player top rest n asked
    else .scried player top rest n asked
  rules turn (.player ev) (cause.getD (.oneShotEffect id none (some player)))

/-- `player` looked at the top `n` cards of `opponent`'s library while fatesealing
(CR 701.29a), putting `top` on top and `bottom` on the bottom of `opponent`'s library.
`asked` is the printed fateseal number; it defaults to `n`. -/
def fatesealed (turn : Nat) (player opponent : PlayerId) (n : Nat)
    (asked : Nat := n) (id : Option EffectId := none)
    (top : Array ObjectId := #[]) (bottom : Array ObjectId := #[])
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.fatesealed player opponent top bottom n asked))
    (cause.getD (.oneShotEffect id none (some player)))

/-- `player` created `object` (CR 111 / 701.7 / 707.10). -/
def created (turn : Nat) (player : PlayerId) (object : EventObject)
    (cause : EventCause) : GameEvent :=
  rules turn (.zone (.created object player)) cause

/-- `object` ceased to exist (CR 704.5d / 704.5e / 111.7). -/
def ceasedToExist (turn : Nat) (object : EventObject)
    (cause : EventCause) : GameEvent :=
  rules turn (.zone (.ceasedToExist object)) cause

/-- `player` began a turn (CR 500.1 / 500.7). -/
def turnBegan (turn : Nat) (player : PlayerId) (extra : Bool := false)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.turnBegan player extra))
    (cause.getD (.gameRule .stepAdvance))

/-- `phase` began (CR 500.1). -/
def phaseBegan (turn : Nat) (phase : Phase)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.phaseBegan phase))
    (cause.getD (.gameRule .stepAdvance))

/-- `step` began on `active`'s turn (CR 500.1). -/
def stepBegan (turn : Nat) (step : Step) (active : PlayerId := ⟨0⟩)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.stepBegan step active))
    (cause.getD (.gameRule .stepAdvance))

/-- `step` ended (CR 500.1). -/
def stepEnded (turn : Nat) (step : Step)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.stepEnded step))
    (cause.getD (.gameRule .stepAdvance))

/-- `phase` ended (CR 500.1). -/
def phaseEnded (turn : Nat) (phase : Phase)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.phaseEnded phase))
    (cause.getD (.gameRule .stepAdvance))

/-- `player`'s turn ended (CR 500.1 / 514). -/
def turnEnded (turn : Nat) (player : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.turnEnded player))
    (cause.getD (.gameRule .stepAdvance))

/-- `player` was granted an extra turn after `after` (CR 500.7). -/
def extraTurnAdded (turn : Nat) (player : PlayerId) (after : TurnRef := .current)
    (cause : EventCause) (rule? : Option RuleModification := none) : GameEvent :=
  rules turn (.turn (.extraTurnAdded player after rule?)) cause

/-- An extra `phase` was added after `afterPhase` (CR 500.8). -/
def extraPhaseAdded (turn : Nat) (phase : Phase) (afterPhase : PhaseRef := .current)
    (followedByMain : Bool := false) (untapAttackedAtStart : Bool := false)
    (cause : EventCause) (attackerPred? : Option ObjectPred := none)
    (untapAllControlledAtStart : Bool := false) (mainOnly : Bool := false) : GameEvent :=
  rules turn (.turn (.extraPhaseAdded phase afterPhase followedByMain untapAttackedAtStart attackerPred? untapAllControlledAtStart mainOnly)) cause

/-- An extra `step` was added at `anchor` (CR 500.9). -/
def extraStepAdded (turn : Nat) (step : Step) (anchor : StepAnchor)
    (cause : EventCause) : GameEvent :=
  rules turn (.turn (.extraStepAdded step anchor)) cause

/-- Departed `player`'s turn would have begun here (CR 702.26m–n / 800.4j). -/
def departedTurnSkipped (turn : Nat) (player : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.departedTurnSkipped player))
    (cause.getD (.gameRule .stepAdvance))

/-- The step or phase changed (CR 500.1). -/
def stepped (turn : Nat) (step : Step) (active : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.turn (.stepBegan step active)) (cause.getD (.gameRule .stepAdvance))

/-- `player` activated an ability `ability` of `source` (CR 602.2b / 605.3b). -/
def abilityActivated (turn : Nat) (ability : ObjectId) (source : EventObject)
    (player : PlayerId) (kind : ActivationKind)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.cast (.abilityActivated ability source player kind))
    (cause.getD (.gameRule .abilityActivated))

/-- `ability` on `source` triggered for `controller` from batch `origin` (CR 603.2). -/
def triggered (turn : Nat) (source : EventObject) (controller : PlayerId)
    (ability : TriggeredAbility) (origin : BatchId)
    (cause : Option EventCause := none) (grantorId? : Option ObjectId := none) : GameEvent :=
  rules turn (.triggerQueue (.triggered source controller ability origin false grantorId?))
    (cause.getD (.gameRule .triggeredAbility))

/-- A triggered ability of `source` was put on the stack as `stackObj` (CR 603.3). -/
def triggerPutOnStack (turn : Nat) (stackObj : ObjectId) (source : EventObject)
    (controller : PlayerId) (spec : StackTriggerSpec := {})
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.triggerQueue (.putOnStack stackObj source controller spec))
    (cause.getD (.gameRule .triggeredAbility))

/-- Mode `mode` of a modal triggered ability on `source` was chosen (CR 603.3c / 700.2). -/
def triggerModeChosen (turn : Nat) (source : ObjectId) (mode : Nat)
    (lifetime : Bool := false)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.triggerQueue (.modeChosen source mode lifetime))
    (cause.getD (.gameRule .triggeredAbility))

/-- `original` on the stack was copied as `copy` under `controller`'s control (CR 707.10). -/
def stackObjectCopied (turn : Nat) (original : ObjectId) (copy : EventObject)
    (controller : PlayerId)
    (cause : EventCause) : GameEvent :=
  rules turn (.stackObject (.copied original copy controller)) cause

/-- `obj` was removed from the stack on resolution because its intervening “if” condition failed or all its targets were illegal (CR 603.4 / 608.2a / 608.2b). -/
def removedOnResolution (turn : Nat) (obj : EventObject)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.stackObject (.removedOnResolution obj))
    (cause.getD (.gameRule .abilityFinishedResolving))

/-- `obj` resolved (`nth` counted resolution for this ability on `turn`, or `0`
for uncounted CR 608.2n / 608.3 stack resolution; CR 608 / 610.1). -/
def resolved (turn : Nat) (player : PlayerId) (nth : Nat) (obj : EventObject)
    (id : Option EffectId := none)
    (sourceId : Option ObjectId := none)
    (ability : Option TriggeredAbility := none)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.stackObject (.resolved obj nth sourceId ability))
    (cause.getD (.oneShotEffect id (sourceId.orElse (fun _ => obj.id)) (some player)))

/-- `attachment` became attached to `host` (CR 701.3a / 303.4 / 301.5). -/
def attached (turn : Nat) (attachment : EventObject) (host : ObjectId)
    (previous : Option ObjectId := none)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.attached attachment host previous)) cause

/-- `attachment` became unattached from `fromHost` (CR 701.3d / 704.5n / 704.5p). -/
def unattached (turn : Nat) (attachment : EventObject) (fromHost : ObjectId)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.unattached attachment fromHost)) cause

/-- `object` gained or lost designation `d` (CR 400.7 / 701.15b / 701.54b / 903.3). -/
def designation (turn : Nat) (object : EventObject) (d : PermanentDesignation)
    (gained : Bool := true) (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.designation object d gained)) cause

/-- `object` phased out (CR 702.26b / 702.26g). -/
def phasedOut (turn : Nat) (object : EventObject) (indirectly : Bool := false)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.phasedOut object indirectly)) cause

/-- `object` phased in (CR 702.26c / 702.26g). -/
def phasedIn (turn : Nat) (object : EventObject) (indirectly : Bool := false)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.phasedIn object indirectly)) cause

/-- `object` transformed (CR 701.27a / 712.15). -/
def transformed (turn : Nat) (object : EventObject) (nowBackFace : Bool)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.transformed object nowBackFace)) cause

/-- `object` was turned face up (CR 116.2b / 708.8). -/
def turnedFaceUp (turn : Nat) (object : EventObject)
    (cause : EventCause) (chosenX : Nat := 0) : GameEvent :=
  rules turn (.permanent (.turnedFaceUp object chosenX)) cause

/-- `object` was turned face down (CR 708.2). -/
def turnedFaceDown (turn : Nat) (object : EventObject)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.turnedFaceDown object)) cause

/-- A Room door on `object` was unlocked or locked (CR 116.2m / 709.5e–i; its event index
also records the door's unlock timestamp per *Porcelain Gallery*'s Gatherer ruling). -/
def doorChanged (turn : Nat) (object : EventObject) (rightDoor : Bool) (unlocked : Bool)
    (fullyUnlocked : Bool := false) (actor : Option PlayerId := none)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.doorChanged object rightDoor unlocked fullyUnlocked actor)) cause

/-- `player` manifested dread (CR 701.62). -/
def manifestedDread (turn : Nat) (player : PlayerId) (manifestedId : Option ObjectId := none)
    (graveyardId : Option ObjectId := none) (cause : EventCause) : GameEvent :=
  rules turn (.player (.manifestedDread player manifestedId graveyardId)) cause

/-- `player` beheld `quality` (CR 701.4). -/
def beheld (turn : Nat) (player : PlayerId) (quality : CardSubtype)
    (cause : EventCause) : GameEvent :=
  rules turn (.player (.beheld player quality)) cause

/-- `player` committed a crime (CR 700.13). -/
def committedCrime (turn : Nat) (player : PlayerId)
    (cause : EventCause) : GameEvent :=
  rules turn (.player (.committedCrime player)) cause

/-- `player` collected evidence (CR 701.59). -/
def collectedEvidence (turn : Nat) (player : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.collectedEvidence player))
    (cause.getD (.gameRule .spellCast))

/-- `player` used `muldrothaId`'s per-permanent-type graveyard permission for `cardType` this turn. -/
def muldrothaTypeUsed (turn : Nat) (player : PlayerId) (muldrothaId : ObjectId)
    (cardType : CardType) (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.muldrothaTypeUsed player muldrothaId cardType))
    (cause.getD (.gameRule .spellCast))

/-- `player` added `units` of mana to their mana pool (CR 106.4 / 605.3b). -/
def manaAdded (turn : Nat) (player : PlayerId) (units : Array ManaUnit)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.manaAdded player units))
    (cause.getD (.gameRule .abilityActivated))

/-- `player` spent `units` of mana for `forObject` (CR 118.3 / 601.2h). -/
def manaSpent (turn : Nat) (player : PlayerId) (units : Array ManaUnit)
    (forObject : Option ObjectId := none)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.manaSpent player units forObject))
    (cause.getD (.costPayment .mana player forObject))

/-- `player` spent mana to cast a spell, raising their turn total from `prevSpent` to `newSpent` (CR 700.14). -/
def expended (turn : Nat) (player : PlayerId) (prevSpent newSpent : Nat)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.expended player prevSpent newSpent))
    (cause.getD (.costPayment .mana player none))

/-- `player` foraged (CR 701.61). -/
def foraged (turn : Nat) (player : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.foraged player))
    (cause.getD (.oneShotEffect none none (some player)))

/-- `player` gave a promised gift to `recipient` (CR 702.174c). -/
def gaveGift (turn : Nat) (player : PlayerId) (recipient : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.gaveGift player recipient))
    (cause.getD (.oneShotEffect none none (some player)))

/-- `player` investigated (CR 701.16a). -/
def investigated (turn : Nat) (player : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.investigated player))
    (cause.getD (.oneShotEffect none none (some player)))

/-- `player` won a clash (CR 701.30d). -/
def wonClash (turn : Nat) (player : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.wonClash player))
    (cause.getD (.oneShotEffect none none (some player)))

/-- `player` consumed or declined a once-each-turn token-creation replacement window of `source` (CR 614.5). -/
def tokenReplacementUsed (turn : Nat) (player : PlayerId) (source : ObjectId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.tokenReplacementUsed player source))
    (cause.getD (.oneShotEffect none (some source) (some player)))

/-- `player` looked at `cards`. -/
def lookedAt (turn : Nat) (player : PlayerId) (cards : Array ObjectId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.lookedAt player cards))
    (cause.getD (.oneShotEffect none none (some player)))

/-- `player` revealed `cards` (CR 701.20). -/
def revealed (turn : Nat) (player : PlayerId) (cards : Array ObjectId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.revealed player cards))
    (cause.getD (.oneShotEffect none none (some player)))

/-- `player` searched `libraryOwner`'s library, finding `found` (CR 701.23). -/
def searched (turn : Nat) (player : PlayerId) (libraryOwner : PlayerId)
    (found : Array ObjectId := #[])
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.searched player libraryOwner found))
    (cause.getD (.oneShotEffect none none (some player)))

/-- `libraryOwner`'s library was shuffled into `newOrder` (CR 701.24). -/
def shuffled (turn : Nat) (libraryOwner : PlayerId) (newOrder : Array ObjectId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.shuffled libraryOwner newOrder))
    (cause.getD (.oneShotEffect none none (some libraryOwner)))

/-- `player` became the monarch (CR 726). -/
def becameMonarch (turn : Nat) (player : PlayerId) (previous : Option PlayerId := none)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.becameMonarch player previous))
    (cause.getD (.oneShotEffect none none (some player)))

/-- `player` gained lasting designation `d` (CR 702.131). -/
def gainedDesignation (turn : Nat) (player : PlayerId) (d : PlayerDesignation)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.gainedDesignation player d))
    (cause.getD (.gameRule .staticAbility))

/-- The game ended with `result` (CR 104). -/
def gameEnded (turn : Nat) (result : GameResult)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.gameEnded result))
    (cause.getD (.gameRule .playerLeftGame))

/-- `player` got poison counters (CR 122.1f). -/
def poisoned (turn : Nat) (player : PlayerId) (n : Nat)
    (byPlayer : Option PlayerId := none)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.counters (.player player) .poison (.put n) byPlayer)) cause

/-- `player` got or lost `kind` counters (CR 122.1). -/
def playerCounters (turn : Nat) (player : PlayerId) (kind : CounterKind)
    (delta : CounterDelta) (byPlayer : Option PlayerId := none)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.counters (.player player) kind delta byPlayer)) cause

/-- `player` proliferated (CR 701.34 / 610.1). -/
def proliferated (turn : Nat) (player : PlayerId)
    (id : Option EffectId := none)
    (permanents : Array ObjectId := #[]) (players : Array PlayerId := #[])
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.proliferated player permanents players))
    (cause.getD (.oneShotEffect id none (some player)))

/-- `player` time traveled (CR 701.56a / 610.1). -/
def timeTraveled (turn : Nat) (player : PlayerId)
    (id : Option EffectId := none)
    (added : Array ObjectId := #[]) (removed : Array ObjectId := #[])
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.timeTraveled player added removed))
    (cause.getD (.oneShotEffect id none (some player)))

/-- The Ring tempted `player` at `stage` with `bearer` (CR 701.54). -/
def ringTempted (turn : Nat) (player : PlayerId) (bearer : Option ObjectId)
    (stage : Nat) (id : Option EffectId := none)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.ringTempted player bearer stage))
    (cause.getD (.oneShotEffect id none (some player)))

/-- `player` chose to have The Sensational She-Hulk deal damage (CR 610.1). -/
def sheHulkDealtDamage (turn : Nat) (player : PlayerId)
    (id : Option EffectId := none) (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.sheHulkDealtDamage player))
    (cause.getD (.oneShotEffect id none (some player)))

/-- `player` chose the optional once-each-turn action of `source` (MSH 69). -/
def optionalOnceActed (turn : Nat) (player : PlayerId) (source : ObjectId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.optionalOnceActed player source))
    (cause.getD (.oneShotEffect none (some source) (some player)))

/-- `player` faced a dilemma (CR 700.17). -/
def facedDilemma (turn : Nat) (player : PlayerId) (source? : Option ObjectId := none)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.facedDilemma player))
    (cause.getD (.oneShotEffect none source? (some player)))

/-- Players finished voting (CR 701.38; e.g. Erestor of the Council, Model of Unity). -/
def finishedVoting (turn : Nat) (votes : Array (PlayerId × VoteChoice))
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.finishedVoting votes))
    (cause.getD (.oneShotEffect none none none))

/-- `player` attempted to draw a card from an empty library (CR 121.4 / 704.5b). -/
def drawFromEmptyAttempted (turn : Nat) (player : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.drawFromEmptyAttempted player))
    (cause.getD (.turnBased .drawStepDraw))

/-- `object` untapped (CR 701.26b). -/
def untapped (turn : Nat) (object : EventObject) (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.untapped object)) cause

/-- `object` was removed from combat (CR 506.4 / 511.3 / 702.26b). -/
def removedFromCombat (turn : Nat) (object : EventObject)
    (cause : EventCause) : GameEvent :=
  rules turn (.combat (.removedFromCombat object)) cause

/-- `player`'s mana pool emptied (CR 500.5 / 703.4q). -/
def manaEmptied (turn : Nat) (player : PlayerId)
    (units : Array ManaUnit := #[]) (keptColorless : Bool := false)
    (cause : Option EventCause := none) (keptColor? : Option Color := none) : GameEvent :=
  rules turn (.player (.manaEmptied player units keptColorless keptColor?))
    (cause.getD (.turnBased .emptyManaPools))

/-- `player` performed a bending action (CR 701.65–67 / 702.189). -/
def bent (turn : Nat) (player : PlayerId) (kind : BendingKind)
    (cause : EventCause) : GameEvent :=
  rules turn (.player (.bent player kind)) cause

/-- `player` lost the game (CR 104.3 / 704.5a–c). -/
def playerLost (turn : Nat) (player : PlayerId)
    (reason : LossReason := .lifeZeroOrLess)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.lost player reason))
    (cause.getD (.stateBased .lifeZeroOrLess))

/-- `player` left the game (CR 104.5 / 800.4a). -/
def playerLeftGame (turn : Nat) (player : PlayerId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.leftGame player))
    (cause.getD (.gameRule .playerLeftGame))

/-- A continuous effect begins (CR 611). -/
def effectCreated (turn : Nat) (id : EffectId) (spec : ContinuousEffectSpec)
    (cause : EventCause) : GameEvent :=
  rules turn (.continuousEffect (.created id spec)) cause

/-- A continuous effect ends (CR 611). -/
def effectExpired (turn : Nat) (id : EffectId) (spec : Option ContinuousEffectSpec := none)
    (cause : EventCause) : GameEvent :=
  rules turn (.continuousEffect (.expired id spec)) cause

/-- Delayed triggered ability `dt` was created (CR 603.7). -/
def delayedTriggerCreated (turn : Nat) (dt : DelayedTrigger)
    (cause : EventCause := dt.cause) (batch : Option BatchId := none) : GameEvent :=
  rules turn (.delayedTrigger (.created dt)) cause batch

/-- One-shot delayed triggered ability `dt` triggered and was consumed (CR 603.7b). -/
def delayedTriggerConsumed (turn : Nat) (dt : DelayedTrigger)
    (cause : EventCause := .gameRule .triggeredAbility) (batch : Option BatchId := none) : GameEvent :=
  rules turn (.delayedTrigger (.consumed dt)) cause batch

/-- Duration-scoped delayed triggered ability `dt` expired (CR 603.7b / 514.2 / 800.4i). -/
def delayedTriggerExpired (turn : Nat) (dt : DelayedTrigger)
    (cause : EventCause) (batch : Option BatchId := none) : GameEvent :=
  rules turn (.delayedTrigger (.expired dt)) cause batch

/-- `attachment` became attached to `player` (CR 303.4d / 701.3a). -/
def attachedToPlayer (turn : Nat) (attachment : EventObject) (player : PlayerId)
    (previousObj : Option ObjectId := none) (previousPlayer : Option PlayerId := none)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.attachedToPlayer attachment player previousObj previousPlayer)) cause

/-- `attachment` became unattached from `fromPlayer` (CR 303.4d / 701.3d). -/
def unattachedFromPlayer (turn : Nat) (attachment : EventObject) (fromPlayer : PlayerId)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.unattachedFromPlayer attachment fromPlayer)) cause

/-- `object` noted `mana` as the type of mana spent to pay its activation cost (Jeweled Amulet). -/
def notedManaType (turn : Nat) (object : EventObject) (mana : ManaType)
    (cause : EventCause) : GameEvent :=
  rules turn (.permanent (.notedManaType object mana)) cause

/-- `player`'s speed became `speed` (CR 702.179). -/
def speedSet (turn : Nat) (player : PlayerId) (speed : Nat)
    (cause : EventCause) : GameEvent :=
  rules turn (.player (.speedSet player speed)) cause

/-- `player` performed a random action (Chira, All In). -/
def randomAction (turn : Nat) (player : PlayerId) (cause : EventCause) : GameEvent :=
  rules turn (.player (.randomAction player)) cause

/-- `player` flipped a coin with outcome `heads` (CR 705). Pass `won? := none`
for heads/tails-only flips with no winner (CR 705.2). -/
def coinFlipped (turn : Nat) (player : PlayerId) (heads : Bool) (cause : EventCause)
    (won? : Option Bool := some heads) : GameEvent :=
  rules turn (.player (.coinFlipped player heads won?)) cause

/-- `player` rolled a `sides`-sided die with outcome `result` (CR 706). -/
def dieRolled (turn : Nat) (player : PlayerId) (sides : Nat) (result : Nat) (cause : EventCause) : GameEvent :=
  rules turn (.player (.dieRolled player sides result)) cause

/-- `player` set command-zone scheme `schemeId` in motion (CR 701.32a / 314.2 / 904.6). -/
def schemeSetInMotion (turn : Nat) (player : PlayerId) (schemeId : ObjectId) (ongoing : Bool)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.schemeSetInMotion player schemeId ongoing))
    (cause.getD (.oneShotEffect none (some schemeId) (some player)))

/-- `player` abandoned face-up command-zone scheme `schemeId` (CR 701.33a / 314.5). -/
def schemeAbandoned (turn : Nat) (player : PlayerId) (schemeId : ObjectId)
    (cause : Option EventCause := none) : GameEvent :=
  rules turn (.player (.schemeAbandoned player schemeId))
    (cause.getD (.oneShotEffect none (some schemeId) (some player)))

/-- `player` planeswalked (CR 701.31 / 901.11). -/
def planeswalked (turn : Nat) (player : PlayerId) (toPlane? : Option ObjectId := none)
    (cause : EventCause := .gameRule .continuousEffect)
    (fromPlaneIds : Array ObjectId := #[]) (extraToPlaneIds : Array ObjectId := #[]) : GameEvent :=
  rules turn (.player (.planeswalked player toPlane? fromPlaneIds extraToPlaneIds)) cause

/-- Chaos ensued under `player`'s control (CR 311.7 / 901.9b). -/
def chaosEnsued (turn : Nat) (player : PlayerId)
    (cause : EventCause := .gameRule .continuousEffect)
    (onlyPlaneId? : Option ObjectId := none) : GameEvent :=
  rules turn (.player (.chaosEnsued player onlyPlaneId?)) cause

/-- `player` rolled the planar die (`0` = blank, `1` = planeswalk, `2` = chaos; CR 901.9). -/
def rolledPlanarDie (turn : Nat) (player : PlayerId) (outcome : Nat)
    (cause : EventCause := .gameRule .continuousEffect) : GameEvent :=
  rules turn (.player (.rolledPlanarDie player outcome)) cause

/-- `player` encountered phenomenon `phenomenon` (CR 312 / 901.11). -/
def encounteredPhenomenon (turn : Nat) (player : PlayerId) (phenomenon : ObjectId)
    (cause : EventCause := .gameRule .continuousEffect) : GameEvent :=
  rules turn (.player (.encounteredPhenomenon player phenomenon)) cause

/-- The game's turn order reversed direction (CR 901 / Temple of Atropos). -/
def turnOrderReversed (turn : Nat) (cause : EventCause := .gameRule .continuousEffect) : GameEvent :=
  rules turn (.turn .turnOrderReversed) cause

end GameEvent
end Mtg.Engine
