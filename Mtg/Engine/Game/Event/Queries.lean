import Mtg.Engine.Game.Event.Tasks

/-!
# `GameEvent` Log-Query Helpers (`Game.Event.Queries`)

Turn-slice folds, `ReplacementWatch`, cast/damage/draw/trigger history queries,
and last-known-information log scans over `Array GameEvent`, compiling in
parallel with `Event.Constructors`.
-/

namespace Mtg.Engine
namespace GameEvent

/-- A creature moved from the battlefield to a graveyard (CR 700.4). -/
def isCreatureToGraveyard (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _)) =>
    !before.phasedOut && before.creature
  | _ => false

/-- A permanent moved from the battlefield to a graveyard. -/
def isPermanentToGraveyard (e : GameEvent) : Bool :=
  match e.change with
  | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _)) => !before.phasedOut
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
        if n > 0 then acc.push (after, kind, n, actor.orElse (fun _ => after.controller)) else acc) #[]
  | .rules (.zone (.created object controller)) =>
    if object.zone != .battlefield || object.phasedOut then #[]
    else
      let enterCtrl := object.controller.getD controller
      object.counters.foldl (fun acc (kind, n) =>
        if n > 0 then acc.push (object, kind, n, some enterCtrl) else acc) #[]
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
  for i in [lo:hi'] do
    let e := events[i]!
    if e.turn == turn then
      acc := f acc e
  return acc

/-- True when any event in `[lo, min hi events.size)` belonging to `turn` satisfies `p`. -/
@[inline] def anyTurnRange (events : Array GameEvent) (turn : Nat)
    (p : GameEvent → Bool) (lo : Nat := 0) (hi : Nat := events.size) : Bool := Id.run do
  let hi' := min hi events.size
  for i in [lo:hi'] do
    let e := events[i]!
    if e.turn == turn && p e then
      return true
  return false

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

/-- Number of extra turns `p` has begun this game (CR 500.7). -/
def extraTurnsBegunThisGame (events : Array GameEvent) (p : PlayerId) : Nat :=
  events.foldl (fun n e =>
    match e.change with
    | .rules (.turn (.turnBegan q true)) => if q == p then n + 1 else n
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

/-- Whether `srcId` was recorded as a Treasure permanent at its latest battlefield snapshot, departure, activation, or trigger (CR 109.2 / 608.2h / 702.26b). -/
def isTreasureSourceInLog (events : Array GameEvent) (srcId : ObjectId) : Bool := Id.run do
  let mut phasedOutFallback : Option Bool := none
  let mut i := events.size
  while i > 0 do
    i := i - 1
    match events[i]!.change with
    | .rules (.permanent (.phasedIn snap _)) =>
      if snap.id == some srcId then
        return phasedOutFallback.getD false
    | .rules (.permanent (.phasedOut snap _)) =>
      if snap.zone == .battlefield && snap.id == some srcId then
        if !snap.phasedOut then
          return snap.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (snap.subtypes.contains .treasure))
    | .rules (.zone (.moved before after fromZ toZ ..)) =>
      if fromZ == .battlefield && before.id == some srcId then
        if !before.phasedOut then
          return before.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (before.subtypes.contains .treasure))
      if toZ == .battlefield && after.zone == .battlefield && after.id == some srcId then
        if !after.phasedOut then
          return after.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (after.subtypes.contains .treasure))
    | .rules (.zone (.ceasedToExist snap)) =>
      if snap.zone == .battlefield && snap.id == some srcId then
        if !snap.phasedOut then
          return snap.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (snap.subtypes.contains .treasure))
    | .rules (.zone (.created snap _)) =>
      if snap.zone == .battlefield && snap.id == some srcId then
        if !snap.phasedOut then
          return snap.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (snap.subtypes.contains .treasure))
    | .rules (.cast (.abilityActivated id snap _ _)) =>
      if snap.zone == .battlefield && (id == srcId || snap.id == some srcId) then
        if !snap.phasedOut then
          return snap.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (snap.subtypes.contains .treasure))
    | .rules (.triggerQueue (.triggered snap _ _ _)) =>
      if snap.zone == .battlefield && snap.id == some srcId then
        if !snap.phasedOut then
          return snap.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (snap.subtypes.contains .treasure))
    | .rules (.triggerQueue (.putOnStack _ snap _ spec)) =>
      if snap.zone == .battlefield && (snap.id == some srcId || spec.sourceId == some srcId) then
        if !snap.phasedOut then
          return snap.subtypes.contains .treasure
        else
          phasedOutFallback := phasedOutFallback.orElse (fun _ => some (snap.subtypes.contains .treasure))
    | _ => pure ()
  return phasedOutFallback.getD false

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
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.triggerQueue (.triggered source _ ability _)) =>
      source.id == some sourceId && ability == ab
    | _ => false) lo hi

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
    | .rules (.zone (.moved before after .battlefield (.graveyard _) _ _ _ _)) =>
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
    | .rules (.permanent (.tapped object _)) =>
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

/-- If `id` is a permanent that entered the battlefield from the stack (or later
left the battlefield), return the stack `ObjectId` it resolved from (CR 400.7d);
otherwise `id`. -/
def stackSpellIdOf (events : Array GameEvent) (id : ObjectId) : ObjectId :=
  events.foldr (fun e cur =>
    match e.change with
    | .rules (.zone (.moved before after .stack .battlefield ..)) =>
      if after.id == some cur then before.id.getD cur else cur
    | .rules (.zone (.moved before after .battlefield _ ..)) =>
      if after.id == some cur then before.id.getD cur else cur
    | _ => cur) id

/-- Resolve `spell` back through `ZoneEvent.moved` (`.stack → .battlefield`) and
`StackObjectEvent.copied` to the root spell id on the stack (CR 400.7d / 707.10). -/
def rootCopiedSpellId (events : Array GameEvent) (spell : ObjectId) : ObjectId :=
  let sid := stackSpellIdOf events spell
  events.foldr (fun e cur =>
    match e.change with
    | .rules (.stackObject (.copied original copy _)) =>
      if copy.id == some cur then original else cur
    | _ => cur) sid

/-- Last known targets of stack object `oid` from `events`, walking backward through
`CastEvent.targeted` and `StackObjectEvent.copied` ancestry so copied stack spells
retain their inherited (or retargeted) targets after leaving the stack
(CR 608.2h / 707.10c). -/
def lastKnownTargetsOf? (events : Array GameEvent) (oid : ObjectId) : Option (Array Target) :=
  if oid == noSourceSentinelId then none
  else Id.run do
    let mut curId := oid
    for revIdx in [0:events.size] do
      let idx := events.size - 1 - revIdx
      match events[idx]!.change with
      | .rules (.cast (.targeted tid ts _ _)) =>
        if tid == curId then return some ts
      | .rules (.stackObject (.copied original copy _)) =>
        if copy.id == some curId then
          curId := original
      | _ => pure ()
    return none

/-- Whether `id` (or the spell `id` resolved from, CR 400.7d) is an uncast stack
copy created directly on `.stack` via `StackObjectEvent.copied` (CR 707.10), as
opposed to a cast card-copy (`CR 707.12` / Ruling 742). -/
def isUncastStackCopy (events : Array GameEvent) (id : ObjectId) : Bool :=
  let sid := stackSpellIdOf events id
  let createdViaStackCopy :=
    events.any fun e =>
      match e.change with
      | .rules (.stackObject (.copied _ copy _)) =>
        copy.id == some sid || copy.id == some id
      | .rules (.zone (.moved _ after _ .stack ..)) =>
        after.isCopy && (after.id == some sid || after.id == some id)
      | _ => false
  let hasCastEvent :=
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s _ _)) => s.id == some sid || s.id == some id
      | .rules (.cast (.proposed obj _ _ _)) => obj == sid || obj == id
      | _ => false
  createdViaStackCopy && !hasCastEvent

/-- Whether `id` (or the spell it resolved from, CR 400.7d) was cast and is not
an uncast stack copy (CR 707.10 / 707.12). -/
def wasCast (events : Array GameEvent) (id : ObjectId) (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events id then false
  else
    let sid := stackSpellIdOf events id
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s _ _)) => s.id == some sid || s.id == some id
      | .rules (.cast (.proposed obj _ _ _)) => obj == sid || obj == id
      | .rules (.zone (.moved before after .stack .battlefield ..)) =>
        (after.id == some id || after.id == some sid) && !before.isCopy && !after.isCopy
      | .rules (.zone (.moved _ after _ .stack .cast ..)) =>
        after.id == some sid || after.id == some id
      | _ => false

/-- The cast of `spell` (or the spell `spell` resolved from, CR 400.7d) was from a graveyard. -/
def castFromGraveyard (events : Array GameEvent) (spell : ObjectId) (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s _ (.graveyard _))) => s.id == some sid || s.id == some spell
      | .rules (.cast (.proposed obj _ (.graveyard _) _)) => obj == sid || obj == spell
      | .rules (.cast (.proposed obj _ _ (.alternative "flashback"))) => obj == sid || obj == spell
      | .rules (.zone (.moved _ after (.graveyard _) .stack .cast ..)) =>
        after.id == some sid || after.id == some spell
      | _ => false

/-- The cast of `spell` (or the spell `spell` resolved from, CR 400.7d) was from a hand. -/
def castFromHand (events : Array GameEvent) (spell : ObjectId) (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s _ (.hand _))) => s.id == some sid || s.id == some spell
      | .rules (.cast (.proposed obj _ (.hand _) _)) => obj == sid || obj == spell
      | .rules (.zone (.moved _ after (.hand _) .stack .cast ..)) =>
        after.id == some sid || after.id == some spell
      | _ => false

/-- The cast of `spell` was from its controller's own hand (CR 702.88a Rebound). -/
def castFromControllersHand (events : Array GameEvent) (spell : ObjectId)
    (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s caster (.hand owner))) =>
        (s.id == some sid || s.id == some spell) && owner == caster
      | .rules (.cast (.proposed obj caster (.hand owner) _)) =>
        (obj == sid || obj == spell) && owner == caster
      | _ => false

/-- The cast of `spell` happened during its controller's main phase (CR 601.2i, e.g. Return to Dust).
Copies of spells are never cast and return `false`. -/
def castDuringControllersMainPhase (events : Array GameEvent) (spell : ObjectId)
    (isCopy : Bool := false) : Bool :=
  if isCopy || isUncastStackCopy events spell then false
  else
    let sid := stackSpellIdOf events spell
    events.any fun e =>
      match e.change with
      | .rules (.cast (.spellCast s _ _)) =>
        (s.id == some sid || s.id == some spell) && s.castDuringMainPhase
      | _ => false

/-- `spell` was proposed as a prepared spell copy (`way == .alternative "prepare"`). -/
def isPreparedSpell (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "prepare"))) => obj == sid || obj == spell
    | _ => false

/-- `spell` was proposed for its flashback cost (`way == .alternative "flashback"`, CR 702.34a). -/
def castWithFlashback (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.proposed obj _ _ (.alternative "flashback"))) => obj == sid || obj == spell
    | _ => false

/-- Pre-cast `ObjectId` that moved onto `.stack` to become `spell` (CR 400.7), or `spell` itself. -/
def castOriginIdOf (events : Array GameEvent) (spell : ObjectId) : ObjectId :=
  let sid := stackSpellIdOf events spell
  events.foldr (fun e cur =>
    match e.change with
    | .rules (.zone (.moved before after _ .stack ..)) =>
      if after.id == some cur then before.id.getD cur else cur
    | _ => cur) sid

/-- Number of times `spell` (or the spell it resolved/copied from) was kicked (CR 702.33a,c / 707.10). -/
def timesKicked (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  (events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        let total := costs.foldl (fun acc c =>
          match c with
          | .kicker => acc + 1
          | .multikicker n => acc + n
          | _ => acc) 0
        if total > 0 then some total else none
      else none
    | _ => none).getD 0

/-- Number of times `spell`'s squad cost was paid (CR 702.157a / 707.10). -/
def timesSquad (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  (events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        let total := costs.foldl (fun acc c =>
          match c with
          | .squad n => acc + n
          | _ => acc) 0
        if total > 0 then some total else none
      else none
    | _ => none).getD 0

/-- Number of times `spell`'s replicate cost was paid (CR 702.56a / 707.10). -/
def timesReplicate (events : Array GameEvent) (spell : ObjectId) : Nat :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  (events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        let total := costs.foldl (fun acc c =>
          match c with
          | .replicate n => acc + n
          | _ => acc) 0
        if total > 0 then some total else none
      else none
    | _ => none).getD 0

/-- `spell` was kicked (or copied from a kicked spell, CR 702.33 / 707.10 / 400.7d). -/
def wasKicked (events : Array GameEvent) (spell : ObjectId) : Bool :=
  timesKicked events spell > 0

/-- Whether `obj` has been exerted on `turn` (CR 701.43). -/
def exertedThisTurn (events : Array GameEvent) (turn : Nat) (obj : ObjectId)
    (lo : Nat := 0) (hi : Nat := events.size) : Bool :=
  anyTurnRange events turn (fun e =>
    match e.change with
    | .rules (.permanent (.exerted eo _)) => eo.id == some obj
    | _ => false) lo hi

/-- Recipient promised a gift as `spell` was cast (or copied, CR 707.10 / 400.7d). -/
def giftPromisedTo? (events : Array GameEvent) (spell : ObjectId) : Option PlayerId :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        costs.findSome? (fun | .gift p => some p | _ => none)
      else none
    | _ => none

/-- A gift was promised as `spell` was cast (or copied, CR 707.10). -/
def giftPromised (events : Array GameEvent) (spell : ObjectId) : Bool :=
  (giftPromisedTo? events spell).isSome

/-- `spell` was cast using teamwork (or copied from a teamwork spell, CR 707.10). -/
def teamwork (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == spell || obj == sid || obj == root) &&
        costs.any (fun | .teamwork _ => true | _ => false)
    | _ => false

/-- Sneak attack target recorded when `spell` was cast (or copied, CR 707.10).
Returns `some atkTarget?` when sneak was paid, or `none` when sneak was not paid. -/
def sneakAttackTarget? (events : Array GameEvent) (spell : ObjectId) : Option (Option AttackTarget) :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      if obj == spell || obj == sid || obj == root then
        costs.findSome? (fun | .sneak _ atk => some atk | _ => none)
      else none
    | _ => none

/-- `spell` was cast for its beam me up cost (or copied from a beam-me-up spell, CR 702.196a / 707.10). -/
def beamMeUpPaid (events : Array GameEvent) (spell : ObjectId) : Bool :=
  let sid := stackSpellIdOf events spell
  let root := rootCopiedSpellId events spell
  events.any fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ _ costs)) =>
      (obj == spell || obj == sid || obj == root) &&
        costs.any (fun | .beamMeUp _ => true | _ => false)
    | .rules (.cast (.proposed obj _ _ (.alternative "beam me up"))) =>
      obj == spell || obj == sid || obj == root
    | _ => false

/-- Value of X announced for `id` (or the spell `id` resolved/moved/copied from, CR 107.3a / 400.7d / 707.10). -/
def chosenXOf? (events : Array GameEvent) (id : ObjectId) : Option Nat :=
  let moveOrigin :=
    events.foldr (fun e cur =>
      match e.change with
      | .rules (.zone (.moved before after .stack _ ..)) =>
        if after.id == some cur then before.id.getD cur else cur
      | _ => cur) id
  let root := rootCopiedSpellId events moveOrigin
  events.findSomeRev? fun e =>
    match e.change with
    | .rules (.cast (.announced obj _ (some x) _)) =>
      if obj == id || obj == moveOrigin || obj == root then some x else none
    | .rules (.zone (.moved before after .stack _ ..)) =>
      if after.id == some id || before.id == some moveOrigin || before.id == some root then
        before.chosenX.orElse (fun _ => after.chosenX)
      else none
    | .rules (.stackObject (.copied orig copy _)) =>
      if copy.id == some id || orig == moveOrigin || orig == root then copy.chosenX else none
    | _ => none

/-- Cards exiled from a graveyard to pay the boast activation cost of `abilityId` (MSH 227). -/
def boastExiledOf (events : Array GameEvent) (abilityId : ObjectId) : Array ObjectId :=
  events.foldl (fun acc e =>
    match e.change, e.cause? with
    | .rules (.zone (.moved _ after _ .exile ..)), some (.costPayment .exile _ (some aid)) =>
      if aid == abilityId then
        match after.id with
        | some id => acc.push id
        | none => acc
      else acc
    | _, _ => acc) #[]

/-- Last-known `before` snapshot for `id` from `ZoneEvent.moved`,
`ZoneEvent.ceasedToExist`, or `PermanentEvent.phasedOut` (CR 113.7a / 608.2h /
702.26b). Stops at `PermanentEvent.phasedIn` (so stale pre-phase-out LKI is
never returned after phasing back in), prefers a prior `!before.phasedOut`
`PermanentEvent.phasedOut` snapshot over a phased-out `.moved`/`.ceasedToExist`
`before` snapshot, and matches `before.id == some id` only so post-departure
moves under a new `ObjectId` never overwrite an earlier life's departure
snapshot (CR 400.7). -/
def lastKnownBefore? (events : Array GameEvent) (id : ObjectId) : Option EventObject := Id.run do
  let mut phasedOutFallback? : Option EventObject := none
  let mut i := events.size
  while i > 0 do
    i := i - 1
    match events[i]!.change with
    | .rules (.permanent (.phasedIn eo _)) =>
      if eo.id == some id then
        return phasedOutFallback?
    | .rules (.zone (.moved before _ ..)) =>
      if before.id == some id then
        if before.zone == .battlefield && before.phasedOut then
          phasedOutFallback? := phasedOutFallback?.orElse (fun _ => some before)
        else
          return some before
    | .rules (.zone (.ceasedToExist before)) =>
      if before.id == some id then
        if before.zone == .battlefield && before.phasedOut then
          phasedOutFallback? := phasedOutFallback?.orElse (fun _ => some before)
        else
          return some before
    | .rules (.permanent (.phasedOut before _)) =>
      if before.id == some id then
        if !before.phasedOut then
          return some before
        else
          phasedOutFallback? := phasedOutFallback?.orElse (fun _ => some before)
    | _ => pure ()
  return phasedOutFallback?

/-- `id` entered from a spell cast for its impending cost (or a copy of one on
the stack, CR 702.176 / 707.10, ruling 970). -/
def castForImpending (events : Array GameEvent) (id : ObjectId) : Bool :=
  let announcedImpending (spellId : ObjectId) : Bool :=
    let rootId := rootCopiedSpellId events spellId
    events.any fun e =>
      match e.change with
      | .rules (.cast (.announced oid _ _ costs)) =>
        (oid == spellId || oid == rootId) && costs.any (fun | .impending _ => true | _ => false)
      | _ => false
  events.any fun e =>
    match e.change with
    | .rules (.continuousEffect (.created _ eff)) => eff == .notACreature id
    | .rules (.zone (.moved before after .stack .battlefield ..)) =>
      after.id == some id && before.id.any announcedImpending
    | _ => false

/-- All rules events caused by a one-shot effect in `events`, paired with their
`EffectId`s, in chronological order (CR 610). -/
def oneShotEffectsWithId (events : Array GameEvent) : Array (EffectId × RulesEvent) :=
  events.foldl (fun acc e =>
    match e.cause?.bind EventCause.oneShotEffectId?, e.change with
    | some id, .rules r =>
      match r with
      | .continuousEffect .. | .delayedTrigger .. => acc
      | _ => acc.push (id, r)
    | _, _ => acc) #[]

/-- All continuous effects created in `events` with their `EffectId`s, in chronological order (CR 611). -/
def createdEffectsWithId (events : Array GameEvent) : Array (EffectId × ContinuousEffectSpec) :=
  events.foldl (fun acc e =>
    match e.change with
    | .rules (.continuousEffect (.created id eff)) => acc.push (id, eff)
    | _ => acc) #[]

/-- All continuous effects created in `events`, in chronological order (CR 611). -/
def createdEffects (events : Array GameEvent) : Array ContinuousEffectSpec :=
  events.foldl (fun acc e =>
    match e.change with
    | .rules (.continuousEffect (.created _ eff)) => acc.push eff
    | _ => acc) #[]

/-- All continuous effects that expired in `events` with their `EffectId`s, in chronological order (CR 611). -/
def expiredEffectsWithId (events : Array GameEvent) : Array (EffectId × ContinuousEffectSpec) :=
  events.foldl (fun acc e =>
    match e.change with
    | .rules (.continuousEffect (.expired id spec?)) =>
      let eff? := spec?.orElse fun _ =>
        events.findSomeRev? (fun ev =>
          match ev.change with
          | .rules (.continuousEffect (.created cid eff)) =>
            if cid == id then some eff else none
          | _ => none)
      match eff? with
      | some eff => acc.push (id, eff)
      | none => acc
    | _ => acc) #[]

/-- All continuous effects that expired in `events`, in chronological order (CR 611). -/
def expiredEffects (events : Array GameEvent) : Array ContinuousEffectSpec :=
  (expiredEffectsWithId events).map (·.2)

end GameEvent
end Mtg.Engine
