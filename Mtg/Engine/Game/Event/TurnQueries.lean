import Mtg.Engine.Game.Event.Tasks

/-!
# Turn-Range & Replacement-Watch `GameEvent` Queries (`Game.Event.TurnQueries`)

Event predicates, `ReplacementWatch`/`watches`, `countersPut*`, `foldTurnRange`/
`anyTurnRange`, and turn-scoped / mana-spent event-log queries (including
`exertedThisTurn`), compiling in parallel with `Event.CastQueries` and
`Event.Constructors`.
-/

namespace Mtg.Engine
namespace GameEvent

/-- A creature moved from the battlefield to a graveyard (CR 700.4).
Excludes secondary meld-split half so a dying melded permanent counts as one creature (CR 713.8). -/
def isCreatureToGraveyard (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _ false)) =>
    !before.phasedOut && before.creature
  | _ => false

/-- A permanent moved from the battlefield to a graveyard.
Excludes secondary meld-split half so a dying melded permanent counts as one permanent (CR 713.8). -/
def isPermanentToGraveyard (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _ false)) => !before.phasedOut
  | _ => false

/-- True when `e` puts a permanent card into `p`'s graveyard from anywhere
(CR 700.11 / 110.4a / 400.3 / 713.8e).
Counts both front-face permanent cards emitted when a melded permanent splits
into its owner's graveyard (CR 713.8e), while excluding tokens (CR 108.2b /
111.6), non-card copies (CR 108.2 / 707.10), non-permanent cards (CR 110.4a),
and same-graveyard no-ops. -/
def isPermanentCardToGraveyardFor (p : PlayerId) (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.zone (.moved _ after fromZone (.graveyard gyOwner) _ _ _ _ _)) =>
    gyOwner == p && fromZone != .graveyard gyOwner && after.isPermanentCard
  | _ => false

/-- An object left the stack for another zone. -/
def leavesStack (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.zone (.moved _ _ .stack toZone _ _ _ _)) => toZone != .stack
  | _ => false

/-- An instant or sorcery moved from the stack to its owner's graveyard. -/
def entersOwnGraveyardFromStack (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.zone (.moved before _ .stack (.graveyard owner) _ _ _ _)) =>
    before.instantOrSorcery && owner == before.owner
  | _ => false

/-- A permanent entered the battlefield. -/
def enteredBattlefield (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.zone (.moved _ after fromZone .battlefield _ _ _ _)) =>
    fromZone != .battlefield && !after.phasedOut
  | .rules (.zone (.created obj _)) => obj.zone == .battlefield && !obj.phasedOut
  | _ => false

/-- The kind of event a replacement effect watches (CR 614.1). -/
inductive ReplacementWatch where
  /-- A creature would die. -/
  | wouldDie
  /-- A permanent would move from the battlefield to a graveyard. -/
  | wouldEnterGraveyardFromBattlefield
  /-- An object would leave the stack. -/
  | wouldLeaveStack
  /-- An instant or sorcery would go from the stack to its owner's graveyard. -/
  | wouldEnterGraveyardFromStack
  /-- A player would draw a card. -/
  | wouldDraw
  /-- A player would gain life. -/
  | wouldGainLife
  /-- Damage would be dealt. -/
  | wouldDealDamage
  /-- A permanent would enter the battlefield. -/
  | wouldEnterBattlefield
  /-- A token would be created. -/
  | wouldCreateToken
  /-- Counters would be put on an object. -/
  | wouldPutCounter
  /-- A permanent would untap. -/
  | wouldUntap
deriving Inhabited, BEq, DecidableEq

/-- Whether this change is one `watch` replaces or modifies. -/
def watches (e : GameEvent) (watch : ReplacementWatch) : Bool :=
  match watch with
  | .wouldDie => e.isCreatureToGraveyard
  | .wouldEnterGraveyardFromBattlefield => e.isPermanentToGraveyard
  | .wouldLeaveStack => e.leavesStack
  | .wouldEnterGraveyardFromStack => e.entersOwnGraveyardFromStack
  | .wouldDraw =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) _ _ _)) => true
    | _ => false
  | .wouldGainLife =>
    match e.change with
    | .rules (.life (.gained _ _)) => true
    | _ => false
  | .wouldDealDamage =>
    match e.change with
    | .rules (.damage (.dealt _)) => true
    | _ => false
  | .wouldEnterBattlefield => e.enteredBattlefield
  | .wouldCreateToken =>
    match e.change with
    | .rules (.zone (.created object _)) =>
      object.zone == .battlefield && !object.phasedOut && object.token
    | _ => false
  | .wouldPutCounter =>
    match e.change with
    | .rules (.permanent (.counters (.object object) _ (.put n) _)) =>
      !object.phasedOut && n > 0
    | .rules (.permanent (.counters (.player _) _ (.put n) _)) => n > 0
    | .rules (.zone (.moved _ after _ .battlefield _ _ entersWith _)) =>
      !after.phasedOut && entersWith.any (fun (_, n) => n > 0)
    | .rules (.zone (.created object _)) =>
      object.zone == .battlefield && !object.phasedOut && !object.counters.isEmpty &&
        object.counters.any (fun (_, n) => n > 0)
    | _ => false
  | .wouldUntap =>
    match e.change with
    | .rules (.permanent (.untapped _)) => true
    | _ => false

/-- Counters put on objects in `e` (CR 122.1 / 122.6), including counters
placed as an object enters the battlefield via `ZoneEvent.moved.entersWith`
or `ZoneEvent.created`. -/
def countersPutInEvent (e : GameEvent) : Array (EventObject × CounterKind × Nat × Option PlayerId) :=
  match e.change with
  | .rules (.permanent (.counters (.object o) kind (.put n) actor)) =>
    if o.zone == .battlefield && !o.phasedOut && n > 0 then #[(o, kind, n, actor)] else #[]
  | .rules (.zone (.moved _ after fromZone .battlefield _ actor entersWith _)) =>
    if fromZone == .battlefield || after.phasedOut then #[]
    else
      entersWith.foldl (fun acc (kind, n) =>
        if n > 0 then acc.push (after, kind, n, after.controller.orElse (fun _ => actor)) else acc) #[]
  | .rules (.zone (.created object controller)) =>
    if object.zone != .battlefield || object.phasedOut then #[]
    else
      let enterCtrl := object.controller.getD controller
      object.counters.foldl (fun acc (kind, n) =>
        if n > 0 then acc.push (object, kind, n, some enterCtrl) else acc) #[]
  | _ => #[]

/-- Counters put on players in `e` (CR 122.1f / All Will Be One). -/
def playerCountersPutInEvent (e : GameEvent) : Array (PlayerId × CounterKind × Nat × Option PlayerId) :=
  match e.change with
  | .rules (.permanent (.counters (.player p) kind (.put n) actor)) =>
    if n > 0 then #[(p, kind, n, actor)] else #[]
  | _ => #[]

/-- All counters put on objects in `events` (CR 122.1 / 122.6), including
`entersWith` counters on entering permanents. -/
def countersPut (events : Array GameEvent) : Array (EventObject × CounterKind × Nat × Option PlayerId) :=
  events.foldl (fun acc e => acc ++ e.countersPutInEvent) #[]

/-- Fold over events in `[lo, min hi events.size)` belonging to `turn`. -/
@[inline] def foldTurnRange {α : Type} (events : Array GameEvent) (turn : Nat) (init : α)
    (f : α → GameEvent → α) (lo : Nat := 0) (hi : Nat := events.size) : α := Id.run do
  let hi' := min hi events.size
  let mut acc := init
  for h : i in [lo:hi'] do
    let e := events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi events.size))
    if e.turn == turn then
      acc := f acc e
  return acc

/-- True when any event in `[lo, min hi events.size)` belonging to `turn` satisfies `p`. -/
@[inline] def anyTurnRange (events : Array GameEvent) (turn : Nat)
    (p : GameEvent → Bool) (lo : Nat := 0) (hi : Nat := events.size) : Bool := Id.run do
  let hi' := min hi events.size
  for h : i in [lo:hi'] do
    let e := events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi events.size))
    if e.turn == turn && p e then
      return true
  return false

/-- Counters of kind `k` paid or removed from player `p` on `turn` (e.g. Blaster Hulk). -/
def playerCountersRemoved (events : Array GameEvent) (turn : Nat) (p : PlayerId) (k : CounterKind)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.permanent (.counters (.player q) kind (.removed amt) _)) =>
      if q == p && kind == k then n + amt else n
    | _ => n) lo hi

/-- Cards `p` drew on `turn` in `events`. -/
def draws (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) (some q) _ _)) => if q == p then n + 1 else n
    | _ => n) lo hi

/-- Life `p` gained on `turn`. -/
def lifeGained (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.life (.gained q amount)) => if q == p then n + amount else n
    | _ => n) lo hi

/-- Creatures that died on `turn`. -/
def creatureDeaths (events : Array GameEvent) (turn : Nat)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    if e.isCreatureToGraveyard then n + 1 else n) lo hi

/-- Spells `p` cast on `turn`. -/
def spellsCast (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.cast (.spellCast _ q _)) => if q == p then n + 1 else n
    | _ => n) lo hi

/-- Spells `p` cast across the entire game. -/
def spellsCastThisGame (events : Array GameEvent) (p : PlayerId) : Nat :=
  events.foldl (fun n e =>
    match e.change with
    | .rules (.cast (.spellCast _ q _)) => if q == p then n + 1 else n
    | _ => n) 0

/-- Number of times `p` faced a dilemma on `turn` (CR 700.17). -/
def dilemmasFaced (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.player (.facedDilemma q)) => if q == p then n + 1 else n
    | _ => n) lo hi

/-- Number of times `p` descended on `turn` — i.e. the number of permanent cards
put into `p`'s graveyard from anywhere during `turn`, regardless of whether
those cards remain in `p`'s graveyard (CR 700.11). -/
def timesDescended (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    if e.isPermanentCardToGraveyardFor p then n + 1 else n) lo hi

/-- True when `p` descended on `turn` — i.e. at least one permanent card was put
into `p`'s graveyard from anywhere during `turn` (CR 700.11). -/
def descended (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (isPermanentCardToGraveyardFor p) lo hi

/-- Number of combat phases that have begun on `turn` in `events[lo..hi)` (CR 506 / 611.2a). -/
def combatPhasesBegun (events : Array GameEvent) (turn : Nat)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.turn (.phaseBegan .combat)) => n + 1
    | _ => n) lo hi

/-- Number of extra turns `p` has begun this game (CR 500.7). -/
def extraTurnsBegunThisGame (events : Array GameEvent) (p : PlayerId) : Nat :=
  events.foldl (fun n e =>
    match e.change with
    | .rules (.turn (.turnBegan q true)) => if q == p then n + 1 else n
    | _ => n) 0

/-- Number of turns `p` (or a teammate when `sameTeam` is provided) has begun in `events`. -/
def turnsBegunThisGame (events : Array GameEvent) (p : PlayerId)
    (sameTeam : PlayerId → PlayerId → Bool := (· == ·)) : Nat :=
  events.foldl (fun n e =>
    match e.change with
    | .rules (.turn (.turnBegan q _)) => if sameTeam q p then n + 1 else n
    | _ => n) 0

/-- `p` scried at least one card on `turn`. -/
def scried (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.player (.scried q _ _ _ asked)) => q == p && asked > 0
    | _ => false) lo hi

/-- `p` surveilled on `turn`. Surveil 0 does not count. -/
def surveilled (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.player (.surveilled q _ _ _ asked)) => q == p && asked > 0
    | _ => false) lo hi

/-- `p` fatesealed on `turn` (CR 701.29a). Fateseal 0 does not count. -/
def fatesealedThisTurn (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.player (.fatesealed q _ _ _ _ asked)) => q == p && asked > 0
    | _ => false) lo hi

/-- `p` time traveled on `turn` (CR 701.56a). -/
def timeTraveledThisTurn (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.player (.timeTraveled q _ _)) => q == p
    | _ => false) lo hi

/-- An artifact entered under `p`'s control on `turn`. -/
def artifactEntered (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.zone (.moved _ after fromZone .battlefield _ _ _ _)) =>
      fromZone != .battlefield && !after.phasedOut && after.controller == some p && after.artifact
    | .rules (.zone (.created object q)) =>
      object.zone == .battlefield && !object.phasedOut && (object.controller.getD q) == p && object.artifact
    | _ => false) lo hi

/-- A permanent of `subtype` entered under `p`'s control on `turn`. -/
def subtypeEntered (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (subtype : CardSubtype) (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.zone (.moved _ after fromZone .battlefield _ _ _ _)) =>
      fromZone != .battlefield && !after.phasedOut && after.controller == some p && after.hasSubtype subtype
    | .rules (.zone (.created object q)) =>
      object.zone == .battlefield && !object.phasedOut && (object.controller.getD q) == p && object.hasSubtype subtype
    | _ => false) lo hi

/-- `p` activated a loyalty ability on `turn`. -/
def activatedLoyalty (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.cast (.abilityActivated _ _ q (.nonMana (some _) ..))) => q == p
    | _ => false) lo hi

/-- `p` was dealt noncombat damage on `turn`. -/
def dealtNoncombat (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.damage (.dealt pkts)) =>
      pkts.any (fun pkt => !pkt.combat && pkt.amount > 0 && pkt.recipient == .player p)
    | .rules (.life (.lost q amt true false)) => q == p && amt > 0
    | _ => false) lo hi

/-- Index of the `CastEvent.spellCast` event for `spell`, `0` when `events`
identifies `spell` as a non-spell stack ability, uncast stack copy, or
battlefield permanent (CR 400.7 / 707.10), or `events.size` when `spell` is a
spell that has not yet finished casting (CR 601.2h–i). -/
def castEventBound (events : Array GameEvent) (spell : ObjectId) : Nat :=
  match events.findIdx? (fun e =>
    match e.change with
    | .rules (.cast (.spellCast s ..)) => s.id == some spell
    | _ => false) with
  | some idx => idx
  | none =>
    let hasSpellProposal :=
      events.any fun e =>
        match e.change with
        | .rules (.cast (.proposed obj ..)) => obj == spell
        | .rules (.zone (.moved _ after _ .stack .cast ..)) => after.id == some spell
        | _ => false
    let isNonSpellOrBattlefieldPerm :=
      events.any fun e =>
        match e.change with
        | .rules (.cast (.abilityActivated ab ..)) => ab == spell
        | .rules (.triggerQueue (.putOnStack stObj ..)) => stObj == spell
        | .rules (.stackObject (.copied _ copy _)) => copy.id == some spell
        | .engine (.materializeObject obj _ _) =>
          obj.id == spell &&
            (obj.abilityEffect.isSome || obj.triggeredAbility.isSome || obj.zone == .battlefield)
        | .rules (.zone (.moved _ after _ .battlefield ..)) =>
          after.id == some spell
        | .rules (.zone (.created eo _)) =>
          eo.zone == .battlefield && eo.id == some spell
        | _ => false
    if !hasSpellProposal && isNonSpellOrBattlefieldPerm then 0 else events.size

/-- Mana recorded for `spell` when it was cast, if the log has that payment. -/
def manaSpentOn (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let preCast := events.extract 0 (castEventBound events spell)
  preCast.foldl (fun n e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
      if forObj == some spell || oid? == some spell then max n units.size else n
    | .rules (.player (.manaSpent _ units forObj)), _ =>
      if forObj == some spell then max n units.size else n
    | _, _ => n) 0

/-- Whether `srcId` matched `pred` at its latest battlefield snapshot, departure, activation, or trigger (CR 109.2 / 608.2h / 702.26b). -/
def sourceMatchesInLog (events : Array GameEvent) (srcId : ObjectId)
    (pred : EventObject → Bool) : Bool := Id.run do
  let mut phasedOutFallback : Option Bool := none
  for h : rev in [0:events.size] do
    have hrev : rev < events.size := h.upper
    let i := events.size - 1 - rev
    match (events[i]'(by omega)).change with
    | .rules (.permanent (.phasedIn snap _)) =>
      if snap.id == some srcId then
        return phasedOutFallback.getD false
    | .rules (.permanent (.phasedOut snap _)) =>
      if snap.zone == .battlefield && snap.id == some srcId then
        if !snap.phasedOut then
          return pred snap
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (pred snap))
    | .rules (.zone (.moved before after fromZ toZ ..)) =>
      if fromZ == .battlefield && before.id == some srcId then
        if !before.phasedOut then
          return pred before
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (pred before))
      if toZ == .battlefield && after.zone == .battlefield && after.id == some srcId then
        if !after.phasedOut then
          return pred after
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (pred after))
    | .rules (.zone (.ceasedToExist snap)) =>
      if snap.zone == .battlefield && snap.id == some srcId then
        if !snap.phasedOut then
          return pred snap
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (pred snap))
    | .rules (.zone (.created snap _)) =>
      if snap.zone == .battlefield && snap.id == some srcId then
        if !snap.phasedOut then
          return pred snap
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (pred snap))
    | .rules (.cast (.abilityActivated id snap _ _)) =>
      if snap.zone == .battlefield && (id == srcId || snap.id == some srcId) then
        if !snap.phasedOut then
          return pred snap
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (pred snap))
    | .rules (.triggerQueue (.triggered snap _ _ _)) =>
      if snap.zone == .battlefield && snap.id == some srcId then
        if !snap.phasedOut then
          return pred snap
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (pred snap))
    | .rules (.triggerQueue (.putOnStack _ snap _ spec)) =>
      if snap.zone == .battlefield && (snap.id == some srcId || spec.sourceId == some srcId) then
        if !snap.phasedOut then
          return pred snap
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (pred snap))
    | _ => pure ()
  return phasedOutFallback.getD false

/-- Whether `srcId` was recorded as a Treasure permanent at its latest battlefield snapshot, departure, activation, or trigger (CR 109.2 / 608.2h / 702.26b). -/
def isTreasureSourceInLog (events : Array GameEvent) (srcId : ObjectId) : Bool :=
  sourceMatchesInLog events srcId (fun s => s.subtypes.contains .treasure)

/-- Whether `srcId` was recorded as an artifact permanent at its latest battlefield snapshot, departure, activation, or trigger (CR 106.6 / 608.2h / 702.26b). -/
def isArtifactSourceInLog (events : Array GameEvent) (srcId : ObjectId) : Bool :=
  sourceMatchesInLog events srcId (fun s => s.types.contains .artifact)

/-- Whether `u` came from a Treasure source (CR 111.10a provenance). -/
private def isTreasureManaUnit (u : ManaUnit) : Bool :=
  u.fromTreasure

/-- Whether mana from a Treasure was spent to cast `spell` (CR 106.6). -/
def treasureManaSpentOn (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let preCast := events.extract 0 (castEventBound events spell)
  preCast.any fun e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
      (forObj == some spell || oid? == some spell) &&
        units.any isTreasureManaUnit
    | .rules (.player (.manaSpent _ units forObj)), _ =>
      forObj == some spell && units.any isTreasureManaUnit
    | _, _ => false

/-- Whether mana carrying spell rider `rider` was spent to cast `spell`
(CR 106.6 / 106.12). -/
def riderManaSpentOn (events : Array GameEvent) (spell : ObjectId) (rider : SpellRiderSpec) : Bool :=
  let preCast := events.extract 0 (castEventBound events spell)
  preCast.any fun e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
      (forObj == some spell || oid? == some spell) &&
        units.any (·.hasRider rider)
    | .rules (.player (.manaSpent _ units forObj)), _ =>
      forObj == some spell && units.any (·.hasRider rider)
    | _, _ => false

/-- Total number of additional +1/+1 counters granted by mana carrying
`.entersWithPlusOneCounters n` riders spent to cast `spell` (CR 106.6 / 614.1c). -/
def plusOneCounterManaRidersSpentOn (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let preCast := events.extract 0 (castEventBound events spell)
  let countUnit (u : ManaUnit) : Nat :=
    u.allRiders.foldl (fun acc r =>
      match r with
      | .entersWithPlusOneCounters n => acc + n
      | _ => acc) 0
  preCast.foldl (fun acc e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
      if forObj == some spell || oid? == some spell then
        acc + units.foldl (fun s u => s + countUnit u) 0
      else acc
    | .rules (.player (.manaSpent _ units forObj)), _ =>
      if forObj == some spell then
        acc + units.foldl (fun s u => s + countUnit u) 0
      else acc
    | _, _ => acc) 0

/-- Conditional `+1/+1` counter mana riders (`.entersWithPlusOneCountersIf pred n`)
spent to cast `spell` (CR 106.6 / 614.1c, e.g. Animal Attendant). -/
def conditionalPlusOneCounterManaRidersSpentOn (events : Array GameEvent) (spell : ObjectId) :
    Array (ManaObjectPred × Nat) :=
  let preCast := events.extract 0 (castEventBound events spell)
  let collectUnit (acc : Array (ManaObjectPred × Nat)) (u : ManaUnit) : Array (ManaObjectPred × Nat) :=
    u.allRiders.foldl (fun a r =>
      match r with
      | .entersWithPlusOneCountersIf pred n => a.push (pred, n)
      | _ => a) acc
  preCast.foldl (fun acc e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
      if forObj == some spell || oid? == some spell then
        units.foldl collectUnit acc
      else acc
    | .rules (.player (.manaSpent _ units forObj)), _ =>
      if forObj == some spell then
        units.foldl collectUnit acc
      else acc
    | _, _ => acc) #[]

/-- Mana units carrying `.onCastMayExileLinkedToSource pred` spent to cast `spell`
(CR 106.6 / 603.7, e.g. Forger's Foundry), returning `(manaSourceId?, pred)` per matching unit. -/
def onCastMayExileRidersSpentOn (events : Array GameEvent) (spell : ObjectId) :
    Array (Option ObjectId × ManaObjectPred) :=
  let preCast := events.extract 0 (castEventBound events spell)
  let collectUnit (acc : Array (Option ObjectId × ManaObjectPred)) (u : ManaUnit) :
      Array (Option ObjectId × ManaObjectPred) :=
    u.allRiders.foldl (fun a r =>
      match r with
      | .onCastMayExileLinkedToSource pred => a.push (u.source, pred)
      | _ => a) acc
  preCast.foldl (fun acc e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
      if forObj == some spell || oid? == some spell then
        units.foldl collectUnit acc
      else acc
    | .rules (.player (.manaSpent _ units forObj)), _ =>
      if forObj == some spell then
        units.foldl collectUnit acc
      else acc
    | _, _ => acc) #[]

/-- Conditional haste mana riders (`.gainsHasteIf pred`) spent to cast `spell`
(CR 106.6 / 106.12, e.g. Carnelian Orb of Dragonkind). -/
def conditionalHasteManaRidersSpentOn (events : Array GameEvent) (spell : ObjectId) :
    Array ManaObjectPred :=
  let preCast := events.extract 0 (castEventBound events spell)
  let collectUnit (acc : Array ManaObjectPred) (u : ManaUnit) : Array ManaObjectPred :=
    u.allRiders.foldl (fun a r =>
      match r with
      | .gainsHasteIf pred => a.push pred
      | _ => a) acc
  preCast.foldl (fun acc e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
      if forObj == some spell || oid? == some spell then
        units.foldl collectUnit acc
      else acc
    | .rules (.player (.manaSpent _ units forObj)), _ =>
      if forObj == some spell then
        units.foldl collectUnit acc
      else acc
    | _, _ => acc) #[]

/-- Total number of mana units carrying spell rider `rider` spent to cast `spell`
(CR 106.6 / 106.12; e.g. Opal Palace, Study Hall, Sunken Palace). -/
def riderManaUnitCountSpentOn (events : Array GameEvent) (spell : ObjectId)
    (rider : SpellRiderSpec) : Nat :=
  let preCast := events.extract 0 (castEventBound events spell)
  preCast.foldl (fun acc e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
      if forObj == some spell || oid? == some spell then
        acc + (units.filter (·.hasRider rider)).size
      else acc
    | .rules (.player (.manaSpent _ units forObj)), _ =>
      if forObj == some spell then
        acc + (units.filter (·.hasRider rider)).size
      else acc
    | _, _ => acc) 0

/-- Total number of mana units carrying rider `rider` spent to activate non-mana
ability `abilityObjId` (CR 106.6 / 106.12; e.g. Sunken Palace). -/
def riderManaUnitCountSpentOnActivation (events : Array GameEvent) (abilityObjId : ObjectId)
    (rider : SpellRiderSpec) : Nat :=
  let bound :=
    match events.findIdx? (fun e =>
      match e.change with
      | .rules (.cast (.abilityActivated ab ..)) => ab == abilityObjId
      | _ => false) with
    | some idx => idx
    | none => events.size
  let preAct := events.extract 0 bound
  preAct.foldl (fun acc e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
      if forObj == some abilityObjId || oid? == some abilityObjId then
        acc + (units.filter (·.hasRider rider)).size
      else acc
    | .rules (.player (.manaSpent _ units forObj)), _ =>
      if forObj == some abilityObjId then
        acc + (units.filter (·.hasRider rider)).size
      else acc
    | _, _ => acc) 0

/-- Total number of times player `p` has cast their commander from the command zone
this game (CR 903.8; e.g. Opal Palace, Study Hall). -/
def commanderCastCountFromCommand (events : Array GameEvent) (p : PlayerId) : Nat :=
  events.foldl (fun n e =>
    match e.change with
    | .engine (.restartGame ..) => 0
    | .rules (.cast (.spellCast spellSnap q .command)) =>
      if q == p && spellSnap.isCommander then n + 1 else n
    | _ => n) 0

/-- Number of times player `p` has cast a specific commander card `cmd` (matching
any of its face names) from the command zone this game (CR 903.8 / CR 702.124:
two partner commanders track their commander tax independently). -/
def commanderCastCountFromCommandFor (events : Array GameEvent) (p : PlayerId)
    (cmd : CardDef) : Nat :=
  let names := cmd.choosableNames
  events.foldl (fun n e =>
    match e.change with
    | .engine (.restartGame ..) => 0
    | .rules (.cast (.spellCast spellSnap q .command)) =>
      if q == p && spellSnap.isCommander && names.contains spellSnap.name then n + 1 else n
    | _ => n) 0

/-- Number of times any player in `pids` has cycled a card named `targetName` this game
(CR 702.29a, e.g. Yidaro, Wandering Monster; resets on CR 727.1 game restart). -/
def cycledNamedCountThisGame (events : Array GameEvent) (pids : Array PlayerId)
    (targetName : String) : Nat :=
  events.foldl (fun n e =>
    match e.change, e.cause? with
    | .engine (.restartGame ..), _ => 0
    | .rules (.zone (.moved before _ _ _ .discard (some p) ..)), some (.costPayment .cycle p2 _) =>
      if p == p2 && pids.contains p && before.name == targetName then n + 1 else n
    | _, _ => n) 0

/-- Total number of additional +1/+1 counters granted by Opal Palace
(`.commanderCastCountPlusOneCounters`) mana spent to cast commander `spell` owned by `owner`. -/
def commanderPlusOneRidersSpentOn (events : Array GameEvent) (spell : ObjectId)
    (owner : PlayerId) (isCommander : Bool) : Nat :=
  if !isCommander then 0
  else
    let units := riderManaUnitCountSpentOn events spell .commanderCastCountPlusOneCounters
    if units == 0 then 0
    else units * commanderCastCountFromCommand events owner

/-- Whether mana carrying a `.cantBeCountered` spell rider (e.g. Delighted Halfling)
was spent to cast `spell` (CR 106.6 / 106.12). -/
def legendaryManaSpentOn (events : Array GameEvent) (spell : ObjectId) : Bool :=
  riderManaSpentOn events spell .cantBeCountered

/-- Creature spells `p` cast on `turn`. -/
def creatureSpells (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.cast (.spellCast spell q _)) => if q == p && spell.creature then n + 1 else n
    | _ => n) lo hi

/-- Noncreature spells `p` cast on `turn`. -/
def noncreatureSpells (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.cast (.spellCast spell q _)) => if q == p && !spell.creature then n + 1 else n
    | _ => n) lo hi

/-- Cards `p` milled on `turn` (CR 701.17a / 701.17c, including replacement redirects). -/
def milled (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.library owner) toZone .mill _ _ _)) =>
      if owner == p && toZone != .library p then n + 1 else n
    | _ => n) lo hi

/-- `p` has already drawn the first card of their draw step on `turn`. -/
def drewFirstOfDrawStep (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ true) (some q) _ _)) => q == p
    | _ => false) lo hi

/-- Equip abilities `p` completed on `turn`. -/
def equipActivations (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.cast (.abilityActivated _ _ q (.nonMana _ true ..))) => if q == p then n + 1 else n
    | _ => n) lo hi

/-- Mana values of spells `p` cast on `turn`, oldest first. Copies are absent. -/
def castManaValues (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Array Nat :=
  foldTurnRange events turn #[] (fun acc e =>
    match e.change with
    | .rules (.cast (.spellCast spell q _)) => if q == p then acc.push spell.manaValue else acc
    | _ => acc) lo hi

/-- Cards `p` discarded on `turn` (CR 701.9c, including replacement redirects). -/
def discards (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.hand q) toZone .discard _ _ _)) =>
      if q == p && toZone != .hand q then n + 1 else n
    | _ => n) lo hi

/-- Life `p` lost on `turn`, including life lost to damage. -/
def lifeLost (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.life (.lost q amount _ _)) => if q == p then n + amount else n
    | _ => n) lo hi

/-- Counted resolutions for `p` on `turn` (optionally filtered to a specific
`sourceId` and/or `ability` for per-ability resolution counting). -/
def resolutions (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (sourceId : Option ObjectId := none)
    (ability : Option TriggeredAbility := none)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.stackObject (.resolved obj nth sId ab?)) =>
      let ctrlMatch := sourceId.isSome || (obj.controller.getD obj.owner) == p
      let srcMatch :=
        match sourceId with
        | some sid => sId == some sid
        | none => true
      let abMatch :=
        match ability with
        | some ab => ab? == some ab
        | none => true
      if nth > 0 && ctrlMatch && srcMatch && abMatch then n + 1 else n
    | _ => n) lo hi

/-- `ab` on `sourceId` has already triggered on `turn` in `events` (CR 603.2h). -/
def abilityTriggeredThisTurn (events : Array GameEvent) (turn : Nat)
    (sourceId : ObjectId) (ab : TriggeredAbility)
    (lo : Nat := 0) (hi : Nat := events.size)
    (grantorId? : Option ObjectId := none) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.triggerQueue (.triggered source _ ability _ _ evGrantor?)) =>
      source.id == some sourceId && ability == ab && evGrantor? == grantorId?
    | _ => false) lo hi

/-- Number of times `ab` on `sourceId` has triggered on `turn` in `events`
(CR 603.2i, e.g. Nadu, Winged Wisdom: `"This ability triggers only twice each turn."`). -/
def abilityTriggeredCountThisTurn (events : Array GameEvent) (turn : Nat)
    (sourceId : ObjectId) (ab : TriggeredAbility)
    (lo : Nat := 0) (hi : Nat := events.size)
    (grantorId? : Option ObjectId := none) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.triggerQueue (.triggered source _ ability _ _ evGrantor?)) =>
      if source.id == some sourceId && ability == ab && evGrantor? == grantorId? then n + 1 else n
    | _ => n) lo hi

/-- `ab` on `sourceId` has already triggered at any time during this game in `events`
(for `"This ability triggers only once."`, CR 603.2h / 400.7). -/
def abilityTriggeredEver (events : Array GameEvent)
    (sourceId : ObjectId) (ab : TriggeredAbility)
    (grantorId? : Option ObjectId := none) : Bool :=
  events.any fun e =>
    match e.change with
    | .rules (.triggerQueue (.triggered source _ ability _ _ evGrantor?)) =>
      source.id == some sourceId && ability == ab && evGrantor? == grantorId?
    | _ => false

/-- An ability on `sourceId` has triggered on `turn` in `events` (CR 603.2h). -/
def sourceTriggeredThisTurn (events : Array GameEvent) (turn : Nat)
    (sourceId : ObjectId) (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.triggerQueue (.triggered source _ _ _)) =>
      source.id == some sourceId
    | _ => false) lo hi

/-- Lands `p` played on `turn` (CR 305.1). -/
def landsPlayed (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ .playLand (some q) _ _)) => if q == p then n + 1 else n
    | _ => n) lo hi

/-- Graveyard ids of creatures that moved from the battlefield to a graveyard
on `turn`. The id is the one the card has after it arrives (CR 400.7). -/
def creaturesToGraveyard (events : Array GameEvent) (turn : Nat)
    (lo : Nat := 0) (hi : Nat := events.size) : Array ObjectId :=
  foldTurnRange events turn #[] (fun acc e =>
    match e.change with
    -- CR 700.4 / 713.8: keep only the primary leave so a dying melded permanent counts as one creature.
    | .rules (.zone (.moved before after .battlefield (.graveyard _) _ _ _ _ false)) =>
      if !before.phasedOut && before.creature then
        match after.id with
        | some id => acc.push id
        | none => acc
      else acc
    | _ => acc) lo hi

/-- Graveyard id of the most recent attacking creature that died. -/
def lastDiedAttacker (events : Array GameEvent) : Option ObjectId :=
  events.findSomeRev? fun e =>
    match e.change with
    | .rules (.zone (.moved before after .battlefield (.graveyard _) _ _ _ _)) =>
      if !before.phasedOut && before.creature && before.attacking then after.id else none
    | _ => none

/-- Id of the permanent that most recently became tapped. -/
def lastBecameTapped (events : Array GameEvent) : Option ObjectId :=
  events.findSomeRev? fun e =>
    match e.change with
    | .rules (.permanent (.tapped object _ _)) =>
      if !object.phasedOut then object.id else none
    | _ => none

/-- Player most recently dealt combat damage. -/
def lastCombatDamagePlayer (events : Array GameEvent) : Option PlayerId :=
  events.findSomeRev? fun e =>
    match e.change with
    | .rules (.damage (.dealt pkts)) =>
      pkts.findSomeRev? fun pkt =>
        match pkt.combat, pkt.recipient with
        | true, .player p => some p
        | _, _ => none
    | _ => none

/-- Someone chose to have The Sensational She-Hulk deal damage on `turn`. -/
def sheHulkDealtDamageThisTurn (events : Array GameEvent) (turn : Nat)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.player (.sheHulkDealtDamage _)) => true
    | _ => false) lo hi

/-- `id` entered the battlefield on `turn`. -/
def objectEntered (events : Array GameEvent) (turn : Nat) (id : ObjectId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.zone (.moved _ after fromZone .battlefield _ _ _ _)) =>
      fromZone != .battlefield && !after.phasedOut && after.id == some id
    | .rules (.zone (.created object _)) =>
      object.zone == .battlefield && !object.phasedOut && object.id == some id
    | _ => false) lo hi

/-- Whether `obj` has been exerted on `turn` (CR 701.43). -/
def exertedThisTurn (events : Array GameEvent) (turn : Nat) (obj : ObjectId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.permanent (.exerted eo _)) => eo.id == some obj
    | _ => false) lo hi

/-- Number of spells cast by any player on `turn` before `spellId` was cast
(CR 702.40a Storm). Counts spells from any zone even if countered, excludes
uncast copies, and stops at `spellId`'s own `.spellCast` event so spells cast
in response to Storm are not counted. -/
def spellsCastBefore (events : Array GameEvent) (turn : Nat) (spellId? : Option ObjectId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat := Id.run do
  let hi' := min hi events.size
  let mut n := 0
  for h : i in [lo:hi'] do
    let e := events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right hi events.size))
    if e.turn == turn then
      match e.change with
      | .rules (.cast (.spellCast sp _ _)) =>
        if spellId?.isSome && sp.id == spellId? then
          return n
        n := n + 1
      | _ => pure ()
  return n

/-- Whether `targetId` was dealt > 0 damage by `sourceId` on `turn` (Sengir Vampire,
CR 120.4 / Ruling 2409–2410). -/
def wasDealtDamageByThisTurn (events : Array GameEvent) (turn : Nat)
    (sourceId targetId : ObjectId) (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.damage (.dealt pkts)) =>
      pkts.any fun pkt =>
        pkt.amount > 0 && pkt.source.id == some sourceId &&
          match pkt.recipient with
          | .permanent o => o.id == some targetId
          | _ => false
    | _ => false) lo hi

/-- Total damage dealt to players matching `isTarget` on `turn` (CR 702.54a–b / CR 120.8 /
CR 800.4i / CR 810.9). Sums `pkt.amount` across all `DamageEvent.dealt` packets whose recipient
is a matching player, excluding permanent/battle damage, prevented damage, and non-damage life
loss, while retaining damage dealt to players who subsequently left the game during `turn`. -/
def damageDealtToPlayersThisTurn (events : Array GameEvent) (turn : Nat)
    (isTarget : PlayerId → Bool) (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun acc e =>
    match e.change with
    | .rules (.damage (.dealt pkts)) =>
      pkts.foldl (fun s pkt =>
        match pkt.recipient with
        | .player pid => if isTarget pid then s + pkt.amount else s
        | _ => s) acc
    | _ => acc) lo hi

/-- True when damage packet `pkt` satisfies the CR 702.173a Freerunning condition for `p`:
positive combat damage dealt to a player by a creature that, at the time it dealt that damage,
was an Assassin creature or a commander under `p`'s control (CR 702.173a / 120.8 / 903.3). -/
def isFreerunningQualifyingPacket (p : PlayerId) (pkt : DamagePacket) : Bool :=
  pkt.combat && pkt.amount > 0 &&
    (match pkt.recipient with | .player _ => true | _ => false) &&
    pkt.source.controller == some p &&
    pkt.source.types.contains .creature &&
    (pkt.source.hasSubtype .assassin || pkt.source.isCommander)

/-- True when event `e` contains a combat-damage packet satisfying CR 702.173a for `p`. -/
def satisfiesFreerunningOnEvent (p : PlayerId) (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.damage (.dealt pkts)) => pkts.any (isFreerunningQualifyingPacket p)
  | _ => false

/-- Whether a player was dealt combat damage on `turn` by a creature that, at the time
it dealt that damage, was an Assassin creature or a commander under `p`'s control
(CR 702.173a / CR 120.8 / CR 800.4i / CR 903.3). Excludes noncombat damage, zero/prevented
damage, combat damage dealt only to creatures/planeswalkers/battles, and damage dealt by
permanents controlled by opponents or Two-Headed Giant teammates, while retaining combat
damage dealt to players who subsequently gained life or left the game during `turn` and
damage dealt by Assassins/commanders that later died, changed control, or lost types. -/
def dealtCombatDamageToPlayerByAssassinOrCommanderThisTurn
    (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (satisfiesFreerunningOnEvent p) lo hi

/-- Cumulative total mana `p` has spent to cast spells on `turn` (CR 700.14 Expend). -/
def spellManaSpentThisTurn (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun acc e =>
    match e.change with
    | .rules (.player (.expended q prev new)) =>
      if q == p then acc + (new - prev) else acc
    | _ => acc) lo hi

/-- True when event `e` is a `CastEvent.spellCast` cast by a member of `team` for a spell
other than `excludeSpellId?` (CR 702.117a / 102.2 / 102.3 / 810.5). Excludes uncast stack
copies (CR 707.10), land plays (CR 305.1), and activated abilities. -/
def satisfiesSurgeOnEvent (team : Array PlayerId)
    (excludeSpellId? : Option ObjectId := none) (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.cast (.spellCast spellSnap caster _)) =>
    team.contains caster &&
      match excludeSpellId? with
      | some ex => spellSnap.id != some ex
      | none => true
  | _ => false

/-- Whether any player in `team` cast another spell on `turn` in `events`
(CR 702.117a / 102.2 / 102.3 / 800.4i / 810.5). Counts spells cast by `team` that resolved,
were countered, fizzled, or are still on the stack, as well as spells cast by a teammate who
later left the game during `turn`, while excluding opponents' spells, prior-turn spells, uncast
stack copies (CR 707.10), land plays (CR 305.1), activated abilities, and `excludeSpellId?`. -/
def teamCastAnotherSpellThisTurn (events : Array GameEvent) (turn : Nat)
    (team : Array PlayerId) (excludeSpellId? : Option ObjectId := none)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (satisfiesSurgeOnEvent team excludeSpellId?) lo hi

/-- True when damage packet `pkt` satisfies the CR 702.76a Prowl condition for caster `p`
and a spell whose evaluated subtypes on the stack are `spellSubtypes`: positive combat
damage dealt to a player by a source that, at the time it dealt that damage, was under `p`'s
control and had any of `spellSubtypes`'s creature types (CR 702.76a / 120.8 / 205.3m).
Non-creature subtypes (such as land, artifact, enchantment, or spell subtypes) are excluded
via `CardSubtype.isCreatureType`. -/
def isProwlQualifyingPacket (p : PlayerId) (spellSubtypes : Array CardSubtype)
    (pkt : DamagePacket) : Bool :=
  pkt.combat && pkt.amount > 0 &&
    (match pkt.recipient with | .player _ => true | _ => false) &&
    pkt.source.controller == some p &&
    spellSubtypes.any fun s => s.isCreatureType && pkt.source.hasSubtype s

/-- True when event `e` contains a combat-damage packet satisfying CR 702.76a for `p`
and `spellSubtypes`. -/
def satisfiesProwlOnEvent (p : PlayerId) (spellSubtypes : Array CardSubtype)
    (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.damage (.dealt pkts)) => pkts.any (isProwlQualifyingPacket p spellSubtypes)
  | _ => false

/-- Whether a player was dealt combat damage on `turn` by a source that, at the time it dealt
that damage, was under `p`'s control and had any of `spellSubtypes`'s creature types
(CR 702.76a / CR 120.8 / CR 205.3m / CR 800.4i). Excludes noncombat damage, zero/prevented
damage, damage dealt to permanents or battles, damage dealt by sources controlled by other
players (including Two-Headed Giant teammates per CR 102.3 / 810.5), and matches on
non-creature subtypes, while retaining damage dealt to players who subsequently left the game
during `turn` and damage dealt by sources that later died, changed control, or lost creature
types. -/
def dealtCombatDamageToPlayerBySharedCreatureTypeThisTurn
    (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (spellSubtypes : Array CardSubtype)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (satisfiesProwlOnEvent p spellSubtypes) lo hi

/-- True when event `e` records that permanent `id` was the source of an
activated ability (CR 700.10 / 110.1 / 114.5 / 602.2 / 605.3b).
Matches both non-mana activated abilities (including loyalty abilities, CR 606)
and activated mana abilities (CR 605.1a) whose source was `id` on the
battlefield, regardless of the activating player or whether `id` still has that
ability, while excluding non-battlefield activations (hand, graveyard, exile,
stack, command-zone emblems), triggered abilities, spell casts, stack copies,
and special actions. -/
def isPermanentAbilityActivated (id : ObjectId) (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.cast (.abilityActivated _ src _ _)) =>
    src.id == some id && src.zone == .battlefield
  | _ => false

/-- Whether permanent `id` was the source of an ability that was activated on
`turn` in `events` (CR 700.10 / 400.7 / 602.2 / 605.3b). Retains true even if
the permanent later loses that ability, changes controllers, or the activating
player leaves the game, while excluding prior turns, non-permanent activations,
and new objects created across zone changes (CR 400.7). -/
def permanentWasActivatedThisTurn (events : Array GameEvent) (turn : Nat) (id : ObjectId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (isPermanentAbilityActivated id) lo hi

/-- Count of lands that entered the battlefield under `p`'s control on `turn` (CR 110.1 / 305.1,
including played lands, lands put onto the battlefield, and land tokens created under `p`'s control). -/
def landsEnteredUnderControl (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Nat :=
  foldTurnRange events turn 0 (fun n e =>
    match e.change with
    | .rules (.zone (.moved _ after fromZ .battlefield _ _ _ _ false)) =>
      if fromZ != .battlefield && !after.phasedOut && after.types.contains .land &&
          after.controller == some p then n + 1 else n
    | .rules (.zone (.created obj ctrl)) =>
      if obj.zone == .battlefield && !obj.phasedOut && obj.types.contains .land &&
          ctrl == p then n + 1 else n
    | _ => n) lo hi

/-- Whether `p` created any token on the battlefield on `turn` (CR 111.1 / 614.5). -/
def hasCreatedTokenThisTurn (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.zone (.created obj ctrl)) =>
      obj.zone == .battlefield && !obj.phasedOut && obj.token && ctrl == p
    | _ => false) lo hi

/-- Whether `p` already used or declined `source`'s once-each-turn token-creation replacement on `turn`. -/
def hasUsedTokenReplacementThisTurn (events : Array GameEvent) (turn : Nat) (p : PlayerId)
    (source : ObjectId) (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.player (.tokenReplacementUsed q src)) => q == p && src == source
    | _ => false) lo hi

/-- Whether `id` was turned face up on `turn` (CR 708.8). -/
def wasTurnedFaceUpThisTurn (events : Array GameEvent) (turn : Nat) (id : ObjectId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.permanent (.turnedFaceUp eo _)) => eo.id == some id
    | _ => false) lo hi

/-- Whether card `id` was put into `p`'s graveyard while `p` surveilled on `turn` (CR 701.25a / 400.7;
Eye of Duskmantle ruling 1: excludes cards kept on top while surveilling and later milled/discarded).
`PlayerEvent.surveilled` records the pre-move library `ObjectId`s (`gyIds`), and `surveilMoveLoop`
then moves each of those objects from `.library p` to `.graveyard p`, assigning a new CR 400.7
`ObjectId` (`after.id`). -/
def wasSurveilledIntoGraveyardThisTurn (events : Array GameEvent) (turn : Nat)
    (p : PlayerId) (id : ObjectId) (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  let hi' := min hi events.size
  Id.run do
    let mut surveilledPreIds : Array ObjectId := #[]
    for idx in [lo:hi'] do
      if let some e := events[idx]? then
        if e.turn == turn then
          match e.change with
          | .rules (.player (.surveilled q _ gyIds _ _)) =>
            if q == p then
              if gyIds.contains id then return true
              surveilledPreIds := surveilledPreIds ++ gyIds
          | .rules (.zone (.moved before after (.library libOwner) (.graveyard gyOwner) ..)) =>
            if libOwner == p && gyOwner == p && after.id == some id &&
                before.id.any surveilledPreIds.contains then
              return true
          | _ => pure ()
    return false

/-- Whether `p` has already begun activating any ability (including mana abilities) of a
battlefield artifact on `turn` (CR 602.2 / 605.3; Tezzeret, Betrayer of Flesh rulings 92, 149). -/
def activatedAbilityOfMatchingSourceThisTurn (events : Array GameEvent) (turn : Nat)
    (p : PlayerId) (matchesSnap : EventObject → Bool)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.cast (.abilityActivated _ src q _)) =>
      q == p && matchesSnap src
    | _ => false) lo hi

end GameEvent
end Mtg.Engine
