import Mtg.Engine.Game.Layers.Layer4
import Mtg.Engine.Game.Layers.LkiHelpers

/-!
# Turn/Player Rule Queries, History Queries & CR 616.1 Replacement-Loop Combinators

Active game-wide and player-rule duration queries, cast/combat/LKI history helpers,
player-control / APNAP helpers, shared CR 616.1 replacement-loop combinators
(`replacementPairCommutes`, `selectNextReplacementStep`, `runReplacementLoop`,
`runReplacementLoopPure`), and entering-attack target resolution.
-/

namespace Mtg.Engine
namespace Game

-- Game-wide rule queries (CR 611.2c / 613.11)

def creaturesWithoutFlyingCantBlock (g : Game) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .gameRule .creaturesWithoutFlyingCantBlock d => g.durationActive d
    | _ => false

def powerUpsForbidden (g : Game) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .gameRule .powerUpsForbidden d => g.durationActive d
    | _ => false

def assignCombatDamageEqualToughness (g : Game) : Option PlayerId :=
  g.activeEffects.foldl (fun acc (_, s) =>
    match s with
    | .playerRule p .assignCombatDamageEqualToughness d =>
      if g.durationActive d then some p else acc
    | _ => acc) none

def playerControl (g : Game) : Option (PlayerId × PlayerId) :=
  g.activeEffects.foldl (fun acc (eid, s) =>
    match s with
    | .playerRule you (.controlsPlayer them onNextTurn) d =>
      let inWindow := !onNextTurn || (g.hasTurnBegunSince eid them && !g.hasTurnAfterBegunSince eid them)
      if g.durationActive d && inWindow then some (you, them) else acc
    | _ => acc) none

def controlOnNextTakenTurn (g : Game) : Array (PlayerId × PlayerId) :=
  g.activeEffects.filterMap fun (eid, s) =>
    match s with
    | .playerRule you (.controlsPlayer them true) d =>
      if g.durationActive d && !g.hasTurnAfterBegunSince eid them then some (you, them) else none
    | _ => none

def pendingFreeRGCreature (g : Game) : Option PlayerId :=
  g.activeEffects.foldl (fun acc (_, s) =>
    match s with
    | .playerRule p .pendingFreeRGCreature d =>
      if g.durationActive d then some p else acc
    | _ => acc) none

-- Player-rule queries (CR 611.2c / 613.11)

def additionalLandsThisTurn (g : Game) (p : PlayerId) : Nat :=
  g.activeEffects.foldl (fun acc (_, s) =>
    match s with
    | .playerRule q (.additionalLands n) d =>
      if q == p && g.durationActive d then acc + n else acc
    | _ => acc) 0

def protectionFromEverything (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .protectionFromEverything d
    | .playerRule q (.protectionFrom .everything _ _) d => q == p && g.durationActive d
    | _ => false

def cantCastSpellsThisTurn (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .cantCastSpells d => q == p && g.durationActive d
    | _ => false

def cantActivateAbilitiesThisTurn (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .cantActivateAbilities d => q == p && g.durationActive d
    | _ => false

def handRevealedThisTurn (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .handRevealed d => q == p && g.durationActive d
    | _ => false

def mayPlayFromHandOfThisTurn (g : Game) (p : PlayerId) (owner : PlayerId) (isLand : Bool) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q (.mayPlayFromHandOf who landsAllowed) d =>
      q == p && who == owner && (!isLand || landsAllowed) && g.durationActive d
    | _ => false

def lifeLocked (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .lifeLocked d =>
      (q == p || g.areTeammates q p) && g.durationActive d
    | _ => false

def lifeCantChange (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .lifeCantChange d =>
      (q == p || g.areTeammates q p) && g.durationActive d
    | _ => false

def typeSpellCostLessThisTurn (g : Game) (p : PlayerId) : Array (CardType × Nat) :=
  g.activeEffects.filterMap fun (_, s) =>
    match s with
    | .playerRule q (.typeSpellCostLess t n) d =>
      if q == p && g.durationActive d then some (t, n) else none
    | _ => none

def supertypeSpellCostLessThisTurn (g : Game) (p : PlayerId) : Array (Supertype × Nat) :=
  g.activeEffects.filterMap fun (_, s) =>
    match s with
    | .playerRule q (.supertypeSpellCostLess st n) d =>
      if q == p && g.durationActive d then some (st, n) else none
    | _ => none

def jaceLoyaltyAtInstantSpeed (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .jaceLoyaltyAtInstantSpeed d => q == p && g.durationActive d
    | _ => false

def legendRuleOffThisTurn (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .legendRuleOff d => q == p && g.durationActive d
    | _ => false

def mountainExtraRedThisTurn (g : Game) (p : PlayerId) : Nat :=
  g.activeEffects.foldl (fun acc (_, s) =>
    match s with
    | .playerRule q (.mountainExtraRed n) d =>
      if q == p && g.durationActive d then acc + n else acc
    | _ => acc) 0

/-- Active `.mountainExtraRed` delayed triggered mana entries for `p` paired
with the resolving source `ObjectId` that created each effect (CR 106.12b / 603.7). -/
def mountainExtraRedEntriesThisTurn (g : Game) (p : PlayerId) : Array (Nat × Option ObjectId) :=
  g.activeEffects.foldl (fun acc (eid, s) =>
    match s with
    | .playerRule q (.mountainExtraRed n) d =>
      if q == p && g.durationActive d && n > 0 then
        let src? := (g.effectCreatedInfo? eid).bind (fun (_, c) => c.oneShotSourceId?)
        acc.push (n, src?)
      else acc
    | _ => acc) #[]

def nextSpellCantBeCountered (g : Game) (p : PlayerId) : Bool :=
  g.activeEffects.any fun (_, s) =>
    match s with
    | .playerRule q .nextSpellCantBeCountered d => q == p && g.durationActive d
    | _ => false

def controlChanged (g : Game) (o : GameObject) : Bool :=
  if !o.isBattlefieldObject then false
  else
    let defCtrl := o.defaultController.getD o.owner
    o.status.controlChanged ||
      g.controllerOf o != some defCtrl ||
      (o.controller.isSome && o.controller != some defCtrl) ||
      !(g.appliedControlEffectIds o).isEmpty

/-- Hidden Lair's colored add ability: this land entered this turn, or you
control a basic land. -/
def canUseEnteredOrBasicAdd (g : Game) (o : GameObject) : Bool :=
  g.loggedEntered o.id ||
    match g.controllerOf o with
    | some p => g.controlsBasicLand p
    | none => false

/-- Player targets for every member of `ps` who does not have protection
from everything. -/
def playerTargets (g : Game) (ps : Array Player) : Array Target :=
  ps.filter (fun pl => !(g.protectionFromEverything pl.id)) |>.map (fun pl =>
    Target.player pl.id)

/-- Whether `id` (or the spell it resolved from, CR 400.7d) was cast and is not an uncast stack copy (CR 707.10 / 707.12). -/
def wasCast (g : Game) (id : ObjectId) : Bool :=
  GameEvent.wasCast g.events id

/-- Whether `id` (or the spell it resolved from, CR 400.7d) was cast from a graveyard. -/
def castFromGraveyard (g : Game) (id : ObjectId) : Bool :=
  GameEvent.castFromGraveyard g.events id

/-- Whether `id` (or the spell it resolved from, CR 400.7d) was cast from a hand. -/
def castFromHand (g : Game) (id : ObjectId) : Bool :=
  GameEvent.castFromHand g.events id

/-- Whether `id` was proposed as a prepared spell copy (`way == .alternative "prepare"`). -/
def isPreparedSpell (g : Game) (id : ObjectId) : Bool :=
  GameEvent.isPreparedSpell g.events id

/-- Whether `id` was kicked (or copied from a kicked spell, CR 707.10 / 400.7d). -/
def wasKicked (g : Game) (id : ObjectId) : Bool :=
  GameEvent.wasKicked g.events id

/-- Opponent promised a gift when `id` was cast (or copied, CR 707.10 / 400.7d). -/
def giftPromisedTo? (g : Game) (id : ObjectId) : Option PlayerId :=
  GameEvent.giftPromisedTo? g.events id

/-- Whether `id` was cast using teamwork (or copied from a teamwork spell, CR 707.10 / 400.7d). -/
def teamworkPaid (g : Game) (id : ObjectId) : Bool :=
  GameEvent.teamwork g.events id

/-- Whether `id` was cast for its sneak cost (or copied from a sneak spell, CR 707.10 / 400.7d). -/
def sneakPaid (g : Game) (id : ObjectId) : Bool :=
  (GameEvent.sneakAttackTarget? g.events id).isSome

/-- Attack target of the creature returned to pay `id`'s sneak cost (CR 508.4 / 707.10). -/
def sneakAttackTarget? (g : Game) (id : ObjectId) : Option AttackTarget :=
  (GameEvent.sneakAttackTarget? g.events id).join

/-- Defending player of the creature returned to pay `id`'s sneak cost. -/
def sneakAttackWhom? (g : Game) (id : ObjectId) : Option PlayerId :=
  match g.sneakAttackTarget? id with
  | some (.player p) => some p
  | _ => none

/-- Whether mana from a Treasure was spent to cast `id` (CR 106.6 / 400.7d / 707.10 / 707.12). -/
def treasureManaSpent (g : Game) (id : ObjectId) : Bool :=
  if !g.wasCast id then false
  else
    let spellId := GameEvent.stackSpellIdOf g.events id
    if GameEvent.isUncastStackCopy g.events spellId || GameEvent.isUncastStackCopy g.events id then false
    else GameEvent.treasureManaSpentOn g.events spellId

/-- Cards exiled from a graveyard to pay the boast activation cost of `abilityId` (MSH 227). -/
def boastExiledOf (g : Game) (abilityId : ObjectId) : Array ObjectId :=
  GameEvent.boastExiledOf g.events abilityId

/-- Whether a first-strike combat damage step has completed in the current
combat phase (CR 510.4 / 702.7b), derived from `TurnEvent.extraStepAdded .combatDamage .afterCurrent`. -/
def firstStrikeDamageDone (g : Game) : Bool :=
  Id.run do
    let mut i := g.events.size
    while i > 0 do
      i := i - 1
      match g.events[i]!.change with
      | .rules (.turn (.extraStepAdded .combatDamage .afterCurrent)) =>
        return true
      | .rules (.turn (.phaseBegan _))
      | .rules (.turn (.phaseEnded _))
      | .rules (.turn (.turnBegan _ _))
      | .rules (.turn (.turnEnded _)) =>
        return false
      | _ => pure ()
    return false

/-- Whether the second (regular) combat damage step added by CR 510.4 / 702.7b
has not yet begun in the current combat phase. -/
def pendingRegularCombatDamage (g : Game) : Bool :=
  Id.run do
    let mut i := g.events.size
    while i > 0 do
      i := i - 1
      match g.events[i]!.change with
      | .rules (.turn (.extraStepAdded .combatDamage .afterCurrent)) =>
        return true
      | .rules (.turn (.stepBegan .combatDamage _))
      | .rules (.turn (.phaseBegan _))
      | .rules (.turn (.phaseEnded _))
      | .rules (.turn (.turnBegan _ _))
      | .rules (.turn (.turnEnded _)) =>
        return false
      | _ => pure ()
    return false

/-- Creatures that assigned combat damage in the first-strike combat damage step
of the current combat phase, once that step's deal has completed (CR 702.7b). -/
def firstStrikeAssignedThisCombat (g : Game) : Array ObjectId :=
  if !g.firstStrikeDamageDone then #[]
  else Id.run do
    let mut out : Array ObjectId := #[]
    let mut i := g.events.size
    while i > 0 do
      i := i - 1
      match g.events[i]!.change with
      | .rules (.combat (.damageAssigned true _ batch)) =>
        for a in batch do
          if !out.contains a.source then
            out := out.push a.source
      | .rules (.turn (.phaseBegan _))
      | .rules (.turn (.phaseEnded _))
      | .rules (.turn (.turnBegan _ _))
      | .rules (.turn (.turnEnded _)) =>
        return out
      | _ => pure ()
    return out

/-- Whether `CombatEvent.damageAssigned (firstStrike := true)` was recorded in
the current step. -/
def hasFirstStrikeAssignmentInCurrentStep (g : Game) : Bool :=
  Id.run do
    let mut i := g.events.size
    while i > 0 do
      i := i - 1
      match g.events[i]!.change with
      | .rules (.combat (.damageAssigned true _ _)) =>
        return true
      | .rules (.turn (.stepBegan _ _))
      | .rules (.turn (.stepEnded _))
      | .rules (.turn (.phaseBegan _))
      | .rules (.turn (.phaseEnded _))
      | .rules (.turn (.turnBegan _ _))
      | .rules (.turn (.turnEnded _)) =>
        return false
      | _ => pure ()
    return false

/-- Last-known power for `id`: stack entry parameter if `id` is on the stack, or else `before.power` from `ZoneEvent.moved` (CR 113.7a / 608.2h). -/
def lastKnownPowerOf? (g : Game) (id : ObjectId) : Option Int :=
  ((g.stack.find? (·.objectId == id)).bind (·.lastKnownPower)).orElse
    (fun _ => (g.lastKnownBefore? id).bind (·.power))

/-- Last-known toughness for `id`: stack entry parameter if `id` is on the stack, or else `before.toughness` from `ZoneEvent.moved` (CR 113.7a / 608.2h). -/
def lastKnownToughnessOf? (g : Game) (id : ObjectId) : Option Int :=
  ((g.stack.find? (·.objectId == id)).bind (·.lastKnownToughness)).orElse
    (fun _ => (g.lastKnownBefore? id).bind (·.toughness))

/-- Player who must declare blockers now. -/
def currentBlockersPlayer (g : Game) : PlayerId :=
  g.defendingPlayer

/-- Legal attack destination: a living opponent of `p` (CR 508.1). Omitted
means the next opponent in turn order. -/
def resolveAttackDestination (g : Game) (p : PlayerId) (defender : Option PlayerId) :
    Except String PlayerId :=
  match defender with
  | none =>
    let d := g.opponent p
    if d == p || !g.stillInGame d || !(g.livingOpponents p).any (fun pl => pl.id == d) then
      throw "no living opponent to attack"
    else .ok d
  | some d =>
    if d == p then throw "cannot attack yourself"
    else if !g.stillInGame d then throw s!"{(g.player d).name} has already lost"
    else if !(g.livingOpponents p).any (fun pl => pl.id == d) then
      throw s!"{(g.player d).name} is not an opponent"
    else .ok d

def nextLiving (g : Game) (p : PlayerId) : PlayerId :=
  let n := g.players.size
  Id.run do
    for k in [1:n+1] do
      let q : PlayerId := ⟨(p.idx + k) % n⟩
      if g.stillInGame q then
        return q
    return p

/-- Player who receives priority in place of `p` when `p` has left (CR 800.4j). -/
def priorityInstead (g : Game) (p : PlayerId) : PlayerId :=
  if !g.stillInGame p then g.nextLiving p else p

/-- How many creatures `p` currently controls. -/
def countCreaturesControlledBy (g : Game) (p : PlayerId) : Nat :=
  (g.creaturesControlledBy p).size

/-- How many artifacts `p` currently controls (evaluated after Layer 4). -/
def countArtifactsControlledBy (g : Game) (p : PlayerId) : Nat :=
  (g.permanentsOf p).filter (g.isArtifact ·) |>.size

/-- Artifacts on the battlefield controlled by a living opponent of `controller` (after Layer 2 & Layer 4). -/
def countOpponentArtifacts (g : Game) (controller : PlayerId) : Nat :=
  g.battlefield.filter (fun o =>
    g.isArtifact o && (g.controllerOf o).any (g.isLivingOpponentOf controller ·)) |>.size

/-- Active player-controlling effect controlling `whose` (latest wins, CR 613.7 /
724.5; in Two-Headed Giant, controlling a player also controls their teammate,
CR 810 / MSH 236). -/
def controllingPlayerOf? (g : Game) (whose : PlayerId) : Option PlayerId :=
  g.activeEffects.foldl (fun acc (eid, s) =>
    match s with
    | .playerRule you (.controlsPlayer them onNextTurn) d =>
      let inWindow := !onNextTurn || (g.hasTurnBegunSince eid them && !g.hasTurnAfterBegunSince eid them)
      if g.durationActive d && inWindow &&
          you.idx < g.players.size && g.stillInGame you &&
          (them == whose || g.areTeammates them whose) then
        some you
      else acc
    | _ => acc) none

/-- Whether `you` currently control `them`. In Two-Headed Giant, controlling
a player also controls their teammate (MSH 236). -/
def controlsPlayer (g : Game) (you them : PlayerId) : Bool :=
  g.controllingPlayerOf? them == some you

/-- Resources used to pay `actingAs`'s costs: always that player's, even if
another player is making the choices (MSH 346). -/
def resourcesFor (g : Game) (actingAs : PlayerId) : PlayerId :=
  let _ := g
  actingAs

/-- You still make your own choices while controlling another player
(MSH 334) and you make all of that player's choices (MSH 336). -/
def decidesFor (g : Game) (actor whose : PlayerId) : Bool :=
  match g.controllingPlayerOf? whose with
  | some you => actor == you
  | none => actor == whose

/-- You can see everything the controlled player can see (MSH 335). -/
def canSeeAs (g : Game) (viewer whose : PlayerId) : Bool :=
  viewer == whose || g.controlsPlayer viewer whose

/-- Cards in `whose` hand that `viewer` may look at. -/
def visibleHand (g : Game) (viewer whose : PlayerId) : Array GameObject :=
  if g.canSeeAs viewer whose then
    (g.player whose).hand.filterMap (fun id => g.findObject? id)
  else #[]

/-- Controlling a player does not let you look at their sideboard
(MSH 349). -/
def canLookAtSideboard (_g : Game) (viewer whose : PlayerId) : Bool :=
  viewer == whose

/-- You cannot have a player you're controlling choose a card from
outside the game (CR 724.5b; MSH 349). -/
def canChooseOutsideGame (_g : Game) (actor whose : PlayerId) : Bool :=
  actor == whose

/-- Tournament-rule decisions stay with the actual player (CR 724.5; MSH 350). -/
def canMakeTournamentDecision (_g : Game) (actor whose : PlayerId) : Bool :=
  actor == whose

/-- You cannot make illegal choices for a player you control (MSH 351). -/
def canMakeIllegalDecision (_g : Game) (_actor _whose : PlayerId) : Bool :=
  false

/-- The controlling player cannot concede for the controlled player
(MSH 352). That player may still concede. -/
def canConcedeAs (_g : Game) (actor whose : PlayerId) : Bool :=
  actor == whose

/-- Last-known `CounterBag` of `id` when it left the battlefield, read from
`ZoneEvent.moved` in `g.events` (CR 113.7a / 608.2h). -/
def lastKnownCounters (g : Game) (id : ObjectId) : CounterBag :=
  match g.lastKnownBefore? id with
  | some before => before.counters
  | none => #[]

/-- Player putting counters: the resolving spell or ability's controller,
or `fallback` when none is resolving. -/
def counterPutter (g : Game) (fallback : Option PlayerId) : Option PlayerId :=
  (((g.resolvingSpell.orElse (fun _ => g.resolvingAbility)).bind g.findObject?).bind
    (g.controllerOf ·))
    |>.orElse (fun _ => g.currentResolvingContext?.bind Prod.snd)
    |>.orElse (fun _ => fallback)

/-- Living players in APNAP order (CR 101.4 / 805.6–7), with all living members
of the active team (in seat order starting from the active team's first seat)
preceding nonactive teams in turn order. -/
def apnapPlayers (g : Game) : Array PlayerId :=
  let n := g.players.size
  if n == 0 then #[]
  else Id.run do
    let firstActiveSeat := (g.teamMembers g.activePlayer)[0]?.getD g.activePlayer
    let start := firstActiveSeat.idx % n
    let mut seen : Array PlayerId := #[]
    let mut out : Array PlayerId := #[]
    for offset in [0:n] do
      let pid : PlayerId := ⟨(start + offset) % n⟩
      if !seen.contains pid then
        for m in g.teamMembers pid do
          seen := seen.push m
          if g.stillInGame m then
            out := out.push m
    return out

/-- Wrap `cause` in `EventCause.replaced id orig` when replacement or prevention
effect `id` applies (CR 614.6 / 615.6). Preserves batch/resolving-context cause
upgrade when `cause` is `none`, without minting an `EffectId` until the event is
recorded (or falling back to `defaultCause` outside resolution). -/
def wrapReplacedCause (g : Game) (id : ReplacementId) (cause : Option EventCause)
    (defaultActor : Option PlayerId := none)
    (defaultCause : EventCause := .gameRule .continuousEffect) : Option EventCause :=
  some (.replaced id (g.resolveOptionalCause cause (fallbackCtrl := defaultActor) (defaultCause := defaultCause)))

/-- Whether two replacement/prevention effects in the same CR 616.1a–e tier
produce an identical outcome regardless of application order, so the engine
can apply either first without pausing for `Pending.chooseReplacement` when no
explicit `g.replacementOrder` preference is set. -/
def replacementPairCommutes (a b : ReplacementOrPrevention) : Bool :=
  let isTapOrCounter616e : ReplacementKind → Bool
    | .entersTappedSelf _
    | .entersTappedAndAttacking ..
    | .entersTappedDeclinePayLife _ | .entersUntappedPayLife ..
    | .entersTappedDeclineBehold _ | .entersUntappedBehold ..
    | .entersTappedDeclineRevealHand _ | .entersUntappedRevealHand ..
    | .entersWithCountersSelf .. | .entersWithExtraCounters .. => true
    | _ => false
  let isChoose616e : ReplacementKind → Bool
    | .asEntersChooseColor .. | .asEntersChooseCreatureType ..
    | .asEntersChooseOdd .. | .asEntersChooseCardName ..
    | .asEntersChooseCardType .. | .asEntersChooseAnchor ..
    | .asEntersChooseNumber .. => true
    | _ => false
  let isTap616e : ReplacementKind → Bool
    | .entersTappedSelf _
    | .entersTappedAndAttacking ..
    | .entersTappedDeclinePayLife _ | .entersUntappedPayLife ..
    | .entersTappedDeclineBehold _ | .entersUntappedBehold ..
    | .entersTappedDeclineRevealHand _ | .entersUntappedRevealHand .. => true
    | _ => false
  let isCounter616e : ReplacementKind → Bool
    | .entersWithCountersSelf .. | .entersWithExtraCounters .. => true
    | _ => false
  let isConsumablePrevention : PreventionKind → Bool
    | .shieldCounterPreventDamage _
    | .preventNextDamageToPermanent _ _
    | .preventNextDamageToPlayer _ _ => true
    | _ => false
  match a, b with
  | .replacement sa, .replacement sb =>
    if (isTapOrCounter616e sa.kind && isChoose616e sb.kind) ||
        (isChoose616e sa.kind && isTapOrCounter616e sb.kind) ||
        (isTap616e sa.kind && isCounter616e sb.kind) ||
        (isCounter616e sa.kind && isTap616e sb.kind) then
      true
    else
      match sa.kind, sb.kind with
      | .entersTappedSelf _, .entersTappedSelf _
      | .entersTappedSelf _, .entersTappedAndAttacking ..
      | .entersTappedAndAttacking .., .entersTappedSelf _
      | .entersTappedSelf _, .entersUntappedPayLife ..
      | .entersUntappedPayLife .., .entersTappedSelf _
      | .entersTappedSelf _, .entersTappedDeclinePayLife _
      | .entersTappedDeclinePayLife _, .entersTappedSelf _
      | .entersTappedSelf _, .entersUntappedBehold ..
      | .entersUntappedBehold .., .entersTappedSelf _
      | .entersTappedSelf _, .entersTappedDeclineBehold _
      | .entersTappedDeclineBehold _, .entersTappedSelf _
      | .entersTappedSelf _, .entersUntappedRevealHand ..
      | .entersUntappedRevealHand .., .entersTappedSelf _
      | .entersTappedSelf _, .entersTappedDeclineRevealHand _
      | .entersTappedDeclineRevealHand _, .entersTappedSelf _ => true
      | .entersWithCountersSelf _ ka _, .entersWithCountersSelf _ kb _ => ka != kb
      | .entersWithCountersSelf .., .entersWithExtraCounters ..
      | .entersWithExtraCounters .., .entersWithCountersSelf .. => true
      | .entersWithExtraCounters _ ka na, .entersWithExtraCounters _ kb nb => ka != kb || na == nb
      | .modifyCountersPut _ ka addA multA _ _, .modifyCountersPut _ kb addB multB _ _ =>
        (ka.isSome && kb.isSome && ka != kb) ||
        (multA == 1 && multB == 1) || (addA == 0 && addB == 0)
      | .addNoncombatDamage _ _, .addNoncombatDamage _ _ => true
      | .multiplyDamage _ _, .multiplyDamage _ _ => true
      | .modifyLifeGain _ addA multA, .modifyLifeGain _ addB multB =>
        (multA == 1 && multB == 1) || (addA == 0 && addB == 0)
      | .modifyMill _ addA multA, .modifyMill _ addB multB =>
        (multA == 1 && multB == 1) || (addA == 0 && addB == 0)
      | .replaceDraw _ fA exA, .replaceDraw _ fB exB => fA == fB && exA == exB
      | .extraDrawOnConnive _ _, .extraDrawOnConnive _ _ => true
      | .createExtraTokenWithFood _ extraA _ predA, .createExtraTokenWithFood _ extraB _ predB =>
        predA == .hasSubtype (.literal .food) && predB == .hasSubtype (.literal .food) &&
          !extraA.subtypes.contains .food && !extraB.subtypes.contains .food
      | .multiplyTokenCreation _ _, .multiplyTokenCreation _ _ => true
      | .createExtraTokenWithFood _ _ _ _, .multiplyTokenCreation _ _
      | .multiplyTokenCreation _ _, .createExtraTokenWithFood _ _ _ _ => true
      | .artifactTokensBecome _ _ _, .multiplyTokenCreation _ _
      | .multiplyTokenCreation _ _, .artifactTokensBecome _ _ _ => true
      | _, _ => false
  | .prevention pa, .replacement sb =>
    if isConsumablePrevention pa.kind then false
    else
      match sb.kind with
      | .addNoncombatDamage _ _ | .multiplyDamage _ _ => true
      | _ => false
  | .prevention pa, .prevention pb =>
    !(isConsumablePrevention pa.kind || isConsumablePrevention pb.kind)
  | .replacement sa, .prevention pb =>
    if isConsumablePrevention pb.kind then false
    else
      match sa.kind with
      | .addNoncombatDamage _ _ | .multiplyDamage _ _ => true
      | _ => false

private def poolAllCommute (pool : Array ReplacementCandidate) : Bool :=
  Id.run do
    for i in [0:pool.size] do
      for j in [i+1:pool.size] do
        if !replacementPairCommutes pool[i]!.spec pool[j]!.spec then
          return false
    return true

/-- Selection outcome of one step in the CR 616.1 replacement/prevention loop. -/
inductive ReplacementSelection where
  /-- No unapplied candidate remains. -/
  | none
  /-- `candidate` is selected; `remainingOrder` has consumed `candidate.id` if it was chosen from `replacementOrder`. -/
  | chosen (candidate : ReplacementCandidate) (remainingOrder : Array ReplacementId)
  /-- Multiple non-commuting candidates tie for the affected player `chooser` with no preference in `replacementOrder`; pause for `Pending.chooseReplacement`. -/
  | needChoice (chooser : PlayerId) (choices : Array ReplacementId) (remainingOrder : Array ReplacementId)
deriving Inhabited, BEq

/-- Select the next replacement or prevention step according to CR 616.1:
1. Filter out candidates whose `id` is already in `applied` (CR 614.5).
2. Restrict to the lowest applicable `ReplacementTier` rank (`616.1a`–`e`).
3. If multiple players are affected, the first affected player in APNAP order
   (CR 101.4 / 616.1) chooses among candidates affecting them.
4. Consult `order` (`g.replacementOrder`, set via `Pending.chooseReplacement` /
   `Action.chooseReplacement`) for the affected player's choice, consuming that
   entry when matched; if no preference matches and multiple non-commuting
   candidates tie in `pool` (or an open-ended prompt is present), return
   `.needChoice chooser (pool.map (·.id)) order`. -/
def selectNextReplacementStep (g : Game) (candidates : Array ReplacementCandidate)
    (applied : Array ReplacementId)
    (order : Array ReplacementId := g.replacementOrder) : ReplacementSelection :=
  let isOpenPrompt (c : ReplacementCandidate) : Bool :=
    c.id.kind == .asEntersChooseCreatureTypePrompt ||
      c.id.kind == .asEntersChooseCardNamePrompt
  let unapplied := candidates.filter (fun (c : ReplacementCandidate) => !applied.contains c.id)
  if unapplied.isEmpty then .none
  else
    let minRank := unapplied.foldl (fun m (c : ReplacementCandidate) => min m c.tier.rank) 100
    let inTier := unapplied.filter (fun (c : ReplacementCandidate) => c.tier.rank == minRank)
    let effectivePlayer (c : ReplacementCandidate) : PlayerId :=
      if g.stillInGame c.affectedPlayer then c.affectedPlayer
      else g.nextLiving c.affectedPlayer
    let apnap := g.apnapPlayers
    let chooser? := apnap.find? (fun p => inTier.any (fun (c : ReplacementCandidate) => effectivePlayer c == p))
    let chooser := chooser?.getD (effectivePlayer inTier[0]!)
    let pool :=
      match chooser? with
      | some p => inTier.filter (fun (c : ReplacementCandidate) => effectivePlayer c == p)
      | none => inTier
    let matchesPref (prefId : ReplacementId) (cid : ReplacementId) : Bool :=
      cid == prefId ||
        (prefId.counterKind.isNone && cid.counterKind.isSome && { cid with counterKind := none } == prefId)
    match order.findSome? (fun prefId => pool.find? (fun (c : ReplacementCandidate) => matchesPref prefId c.id)) with
    | some c =>
      let rem :=
        match order.findIdx? (fun prefId => matchesPref prefId c.id) with
        | some idx => order.eraseIdx! idx
        | none => order
      .chosen c rem
    | none =>
      let nonPrompts := pool.filter (!isOpenPrompt ·)
      match nonPrompts.find? (fun d =>
          pool.all (fun e => d.id == e.id || (!isOpenPrompt e && replacementPairCommutes d.spec e.spec))) with
      | some d =>
        if pool.size == 1 || !pool.any isOpenPrompt then
          .chosen d order
        else
          .needChoice chooser (pool.map (·.id)) order
      | none =>
        if !pool.any isOpenPrompt && (pool.size <= 1 || poolAllCommute pool) then
          match pool[0]? with
          | some c => .chosen c order
          | none => .none
        else
          .needChoice chooser (pool.map (·.id)) order

/-- Result of `Game.runReplacementLoop` (CR 616.1): the final loop state,
applied `ReplacementId`s (CR 614.5), optional tie choice for
`Pending.chooseReplacement`, and remaining unconsumed `replacementOrder`. -/
structure ReplacementLoopResult (α : Type) where
  state : α
  applied : Array ReplacementId
  choice? : Option (PlayerId × Array ReplacementId)
  remainingOrder : Array ReplacementId

/-- Generic CR 616.1 replacement / prevention loop parameterized by
`(collectCandidates, applyChosen)`: repeatedly collects `(candidate, payload)`
pairs from the current state, delegates tie-breaking / tier filtering to
`selectNextReplacementStep` (CR 614.5 / 616.1), and threads state through
`applyChosen` until no unapplied candidate remains, a non-commuting tie opens,
`applyChosen` requests early stop, or `maxSteps` is exhausted. -/
def runReplacementLoop {α β : Type} (g : Game) (init : α)
    (collectCandidates : α → Array ReplacementId → Array ReplacementId → α × Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α × Array ReplacementId × Bool)
    (applied : Array ReplacementId := #[])
    (order : Array ReplacementId := g.replacementOrder)
    (maxSteps : Nat := 16) : ReplacementLoopResult α := Id.run do
  let mut st := init
  let mut curApplied := applied
  let mut curOrder := order
  let mut choice? : Option (PlayerId × Array ReplacementId) := none
  let mut fuel := maxSteps
  while fuel > 0 do
    fuel := fuel - 1
    let (st', pairs) := collectCandidates st curApplied curOrder
    st := st'
    let candidates := pairs.map Prod.fst
    match g.selectNextReplacementStep candidates curApplied curOrder with
    | .none => fuel := 0
    | .needChoice chooser choices ord' =>
      curOrder := ord'
      choice? := some (chooser, choices)
      fuel := 0
    | .chosen chosen ord' =>
      curOrder := ord'
      match pairs.find? (fun (c, _) => c.id == chosen.id) with
      | none => fuel := 0
      | some (_, payload) =>
        curApplied := curApplied.push chosen.id
        let (st'', extraApplied, stop) := applyChosen st chosen payload
        st := st''
        for eid in extraApplied do
          if !curApplied.contains eid then
            curApplied := curApplied.push eid
        if stop then fuel := 0
  return { state := st, applied := curApplied, choice? := choice?, remainingOrder := curOrder }

/-- Simplified `runReplacementLoop` when candidate collection does not mutate `α`
and `applyChosen` does not mark extra `ReplacementId`s or stop early. -/
def runReplacementLoopPure {α β : Type} (g : Game) (init : α)
    (collectCandidates : α → Array (ReplacementCandidate × β))
    (applyChosen : α → ReplacementCandidate → β → α)
    (applied : Array ReplacementId := #[])
    (order : Array ReplacementId := g.replacementOrder)
    (maxSteps : Nat := 16) : ReplacementLoopResult α :=
  g.runReplacementLoop init
    (fun st _ _ => (st, collectCandidates st))
    (fun st chosen payload => (applyChosen st chosen payload, #[], false))
    (applied := applied) (order := order) (maxSteps := maxSteps)


/-- Legal players, planeswalkers, and battles that a creature put onto the
battlefield attacking under `controller`'s control may be chosen to attack
(CR 506.2 / 506.3b / 508.4 / 805.10a / 810.7). -/
def legalEnteringAttackTargets (g : Game) (controller : PlayerId) : Array AttackTarget :=
  if g.step.phase != .combat || !g.isOnActiveTeam controller then #[]
  else
    let opps := g.livingOpponents controller
    let playerTargets : Array AttackTarget := opps.map (fun pl => .player pl.id)
    let permanentTargets : Array AttackTarget :=
      g.battlefield.filterMap fun o =>
        if !opps.any (fun pl => g.controlledBy o pl.id) then none
        else if g.isPlaneswalker o then
          if g.cantAttackJace controller o then none
          else some (.planeswalker o.id)
        else if g.hasType o .battle then
          some (.battle o.id)
        else none
    playerTargets ++ permanentTargets

/-- Default defending opponent for a creature entering attacking or made
attacking under `controller`'s control, or `none` when no living opponent
remains (CR 508.1a / 508.4 / 810.7). -/
def defaultAttackOpponent? (g : Game) (controller : PlayerId) : Option PlayerId :=
  let defn := g.defendingPlayer
  if g.isLivingOpponentOf controller defn then some defn
  else g.firstLivingOpponent? controller

/-- Resolve the `AttackTarget` for a creature entering the battlefield attacking
or made attacking under `controller`'s control, returning `none` when no legal
target exists or `controller` isn't an attacking player during combat so the
permanent is not attacking (CR 506.2 / 506.3b / 508.4c / 805.10a / 810.7). -/
def resolveEnteringAttackTarget? (g : Game) (controller : PlayerId)
    (attacking : Bool) (attackingTarget : Option AttackTarget) : Option AttackTarget :=
  if !(attacking || attackingTarget.isSome) then none
  else if g.step.phase != .combat || !g.isOnActiveTeam controller then
    none
  else
    match attackingTarget with
    | some (.player p) =>
      if g.isLivingOpponentOf controller p then some (.player p)
      else (g.defaultAttackOpponent? controller).map .player
    | some (.planeswalker pwId) =>
      if (g.findObject? pwId).any (fun pw =>
          pw.isOnBattlefield && g.isPlaneswalker pw &&
            !(g.cantAttackJace controller pw) &&
            (g.livingOpponents controller).any (fun pl => g.controlledBy pw pl.id)) then
        some (.planeswalker pwId)
      else (g.defaultAttackOpponent? controller).map .player
    | some (.battle bId) =>
      if (g.findObject? bId).any (fun b =>
          b.isOnBattlefield &&
            (g.livingOpponents controller).any (fun pl => g.controlledBy b pl.id)) then
        some (.battle bId)
      else (g.defaultAttackOpponent? controller).map .player
    | none =>
      (g.defaultAttackOpponent? controller).map .player

end Game
end Mtg.Engine
