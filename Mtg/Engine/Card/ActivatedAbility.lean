import Mtg.Engine.Card.Effect

/-!
# Activated abilities (CR 602, 605, 606, 305.6)

Unified helper methods, CR 605.1a structural mana classification, CR 305.6
intrinsic basic-land mana synthesis, modal/mana body projections, and canonical
`ToOracle` rendering for `ActivatedAbility` (defined in `Ability.lean`).
Mana production (`PlayerOp.addMana`) and modes (`Instruction.chooseModes`) live
directly inside `ActivatedAbility.effect.body`.
-/

namespace Mtg.Engine

namespace ActivationCostReduction

/-- Whether evaluating this reduction depends on a chosen target (`target 0`),
so cost computation locks it in after CR 601.2c target selection. -/
def mentionsTarget (r : ActivationCostReduction) : Bool :=
  r.amount.mentionsTarget || (r.condition?.map Condition.mentionsTarget |>.getD false)

end ActivationCostReduction

namespace ActivatedAbility

/-! ### Canonical Activation Conditions (CR 602.5b) -/

/-- "Activate only if you control a legendary creature." -/
def condControlsLegendaryCreature : Condition :=
  .exists (.inZones .battlefield (.all #[
    .hasSupertype .legendary, .hasType .creature, .controlledBy .you]))

/-- "Activate only if you attacked with `n` or more creatures this turn." -/
def condAttackedWithCreaturesAtLeast (n : Nat := 2) : Condition :=
  .turnHistory (.eventOccurredThisTurn .you (.attackedWith (.hasType .creature) n))

/-- "Activate only if an opponent has been dealt noncombat damage this turn." -/
def condOpponentDealtNoncombatDamageThisTurn : Condition :=
  .turnHistory (.eventOccurredThisTurn .opponent (.dealtDamage false true))

/-- "Activate only if you've scried or surveilled this turn." -/
def condScriedOrSurveilledThisTurn : Condition :=
  .any #[.turnHistory (.scriedThisTurn .you), .turnHistory (.surveilledThisTurn .you)]

/-- "Activate only if there are `n` or more loyalty counters among Jaces you control." -/
def condJaceLoyaltyAtLeast (n : Nat) : Condition :=
  .cmp .ge
    (.aggregate .sum (.counterCount (some .loyalty))
      (.inZones .battlefield (.all #[.hasSubtype (.literal .jace), .controlledBy .you])))
    (.const (Int.ofNat n))

/-- "Activate only if this land entered this turn or if you control a basic land." -/
def condEnteredThisTurnOrControlBasicLand : Condition :=
  .any #[
    .all #[.exists .this, .forAll .this (.history .enteredThisTurn)],
    .exists (.inZones .battlefield (.all #[
      .hasSupertype .basic, .hasType .land, .controlledBy .you]))]

/-- Boast prerequisite: this creature attacked this turn (CR 702.142a). -/
def condSourceAttackedThisTurn : Condition :=
  .all #[.exists .this, .forAll .this (.history .attackedThisTurn)]

/-! ### Body Projections (Folded Mana & Modes) -/

/-- Declarative mana production carried directly in `ab.effect.body`, if any. -/
def manaProduction? (ab : ActivatedAbility) : Option ManaProductionSpec :=
  ab.effect.manaProduction?

/-- Modal specification carried directly in `ab.effect.body`, if any (CR 700.2). -/
def modalSpec? (ab : ActivatedAbility) : Option ModalSpec :=
  ab.effect.modalSpec?

/-- Every mode of this ability; a non-modal ability is a singleton. -/
def allModes (ab : ActivatedAbility) : Array Effect :=
  match ab.modalSpec? with
  | some spec => if spec.modes.isEmpty then #[ab.effect] else spec.modes
  | none => #[ab.effect]

/-- True when the player must choose among two or more modes (CR 700.2). -/
def isModal (ab : ActivatedAbility) : Bool :=
  match ab.modalSpec? with
  | some spec => spec.modes.size >= 2 && !spec.chooseAtResolution
  | none => false

/-- True when zero targets is a legal announcement (CR 115.1c). -/
def allowsZeroTargets (ab : ActivatedAbility) : Bool :=
  ab.effect.allowsZeroTargets

/-! ### Zone / Timing / Mechanic Predicates -/

def isFromGraveyard (ab : ActivatedAbility) : Bool :=
  ab.activeZones.contains .graveyard || ab.cost.exileSourceFromGraveyard

/-- A forecast activated ability (CR 702.57a–b): functions only from its
owner's hand, only during its owner's upkeep step, and only once each turn. -/
def isForecast (ab : ActivatedAbility) : Bool :=
  ab.tag? == some .forecast

def isFromHand (ab : ActivatedAbility) : Bool :=
  ab.activeZones.contains .hand || ab.cost.discardSource || ab.cost.exileSourceFromHand || ab.isForecast

def isFromExile (ab : ActivatedAbility) : Bool :=
  ab.activeZones.contains .exile

def isSorcerySpeed (ab : ActivatedAbility) : Bool :=
  ab.timing == .sorcery

/-- An activated ability with a loyalty symbol in its cost (CR 606.2). -/
def isLoyaltyAbility (ab : ActivatedAbility) : Bool :=
  ab.timing == .loyalty || ab.cost.isLoyalty

/-- True when this entry represents a Morph turn-face-up special action (CR 702.37e). -/
def isTurnFaceUp (ab : ActivatedAbility) : Bool :=
  ab.effect.body == .permanent (.turnFaceUp .this)

/-- An equip ability (CR 702.6): attach to target creature you control,
only as a sorcery. Reconfigure abilities carry `.reconfigureAttach` /
`.reconfigureUnattach` and are NOT equip abilities (CR 702.151). -/
def isEquip (ab : ActivatedAbility) : Bool :=
  match ab.tag? with
  | some (.equip _) => true
  | some _ => false
  | none =>
    ab.effect.body == .permanent (.attach .this (.target 0)) &&
      ab.timing == .sorcery && !ab.isModal &&
      match ab.effect.targetSpec.slots[0]? with
      | some slot =>
        match slot.domain with
        | .object .battlefield (.all ps) =>
          ps.any (· == .controlledBy .you) && !ps.any (· == .hasType .land)
        | _ => false
      | none => false

/-- A fortify ability (CR 702.67a): attach this Fortification to target land you control,
only as a sorcery. Distinct from equip abilities (CR 301.6). -/
def isFortify (ab : ActivatedAbility) : Bool :=
  ab.tag? == some .fortify

/-- An aura swap ability (CR 702.65a): optionally exchange this permanent with an Aura card
in your hand. Instant-speed, untargeted, battlefield-only activated ability. -/
def isAuraSwap (ab : ActivatedAbility) : Bool :=
  ab.tag? == some .auraSwap

/-- A reconfigure attach or unattach ability (CR 702.151a). -/
def isReconfigure (ab : ActivatedAbility) : Bool :=
  ab.tag? == some .reconfigureAttach || ab.tag? == some .reconfigureUnattach

/-- Creature subtype restriction on an Equip `<Subtype>` ability, if any (CR 702.6c). -/
def equipSubtype? (ab : ActivatedAbility) : Option CardSubtype :=
  match ab.tag? with
  | some (.equip (some (.hasSubtype (.literal sub)))) => some sub
  | _ => none

/-- True when this ability is Equip worthy (legendary non-Villain red or white
creature, CR 702.6c). -/
def isEquipWorthy (ab : ActivatedAbility) : Bool :=
  match ab.tag? with
  | some (.equip (some pred)) => pred == ObjectPred.worthy
  | _ => false

/-- A cycling or typecycling ability (CR 702.29). -/
def isCycling (ab : ActivatedAbility) : Bool :=
  match ab.tag? with
  | some (.cycling _) => true
  | some _ => false
  | none =>
    ab.isFromHand && ab.cost.discardSource &&
      match ab.effect.body with
      | .player (.drawCards .you (.const 1)) => ab.cost.items.size <= 2
      | .player (.searchLibrary spec) =>
        spec.filter != .hasSubtype (.literal .plan) && spec.dest == .hand .controller
      | _ => false

def isBoast (ab : ActivatedAbility) : Bool :=
  ab.tag? == some .boast

def isPowerUp (ab : ActivatedAbility) : Bool :=
  ab.tag? == some .powerUp

def isExhaust (ab : ActivatedAbility) : Bool :=
  ab.tag? == some .exhaust

/-- An outlast activated ability (CR 702.107a). -/
def isOutlast (ab : ActivatedAbility) : Bool :=
  ab.tag? == some .outlast

/-- A reinforce activated ability (CR 702.77a). -/
def isReinforce (ab : ActivatedAbility) : Bool :=
  match ab.tag? with
  | some (.reinforce _) => true
  | _ => false

/-- A transfigure activated ability (CR 702.71a). -/
def isTransfigure (ab : ActivatedAbility) : Bool :=
  ab.tag? == some .transfigure

/-- A transmute activated ability (CR 702.53a). -/
def isTransmute (ab : ActivatedAbility) : Bool :=
  ab.tag? == some .transmute

/-- A scavenge activated ability (CR 702.97a). -/
def isScavenge (ab : ActivatedAbility) : Bool :=
  ab.tag? == some .scavenge

/-- True when this ability has a once-per-turn cap (`turnLimit? = some 1`). -/
def isOnceEachTurn (ab : ActivatedAbility) : Bool :=
  ab.turnLimit? == some 1

/-! ### CR 605.1a Mana Ability Classification (6 November 2026) -/

/-- True when resolving any mode of this ability could add mana to a player's
mana pool (CR 605.1a). -/
def couldAddMana (ab : ActivatedAbility) : Bool :=
  ab.allModes.any Effect.couldAddMana

/-- CR 605.1a (6 November 2026): an activated ability is a mana ability iff:
1. it does not require a target;
2. it could add mana to a player's mana pool when it resolves;
3. it is not a loyalty ability; AND
4. its instructions do not include moving a card to or from a library.
All modes of a modal ability are inspected uniformly. -/
def isManaAbility (ab : ActivatedAbility) : Bool :=
  let modes := ab.allModes
  !ab.isLoyaltyAbility &&
    !modes.any (fun m => !m.targetSpec.isEmpty) &&
    ab.couldAddMana &&
    !ab.cost.movesToOrFromLibrary &&
    !modes.any Effect.movesToOrFromLibrary

/-! ### Canonical Ability Constructors -/

/-- Build a modal `ActivatedAbility` folding `modes` into `Instruction.chooseModes` (CR 700.2). -/
def mkModal (cost : CostSpec) (modes : Array Effect)
    (timing : ActivationTiming := .instant)
    (activeZones : Array ZoneKind := #[.battlefield])
    (turnLimit? : Option Nat := none)
    (lifetimeLimit? : Option Nat := none)
    (condition? : Option Condition := none)
    (costReductions : Array ActivationCostReduction := #[])
    (tag? : Option ActivationMechanicTag := none) : ActivatedAbility :=
  { cost, timing, activeZones, turnLimit?, lifetimeLimit?,
    condition?, costReductions, tag?
    effect :=
      match modes.toList with
      | [single] => single
      | _ => { body := .chooseModes { modes } } }

/-- Intrinsic `{T}: Add {M}` mana ability granted by a basic land type (CR 305.6). -/
def intrinsicBasicLandMana (c : Color) : ActivatedAbility :=
  { cost := CostSpec.tapOnly
    effect := { body := .player (.addMana .you { spec := .fixedOne (.colored c) }) } }

/-- Declarative mana ability builder with configurable cost, `ManaSpec`,
spending restriction, spell riders, self-damage, and activation condition. -/
def manaAbility (spec : ManaSpec) (cost : CostSpec := CostSpec.tapOnly)
    (restriction : Option ManaSpendRestriction := none)
    (riders : Array SpellRiderSpec := #[]) (damageYou : Nat := 0)
    (condition? : Option Condition := none) (turnLimit? : Option Nat := none)
    (lifetimeLimit? : Option Nat := none) (timing : ActivationTiming := .instant) : ActivatedAbility :=
  let mp : ManaProductionSpec :=
    { spec, restriction, riders, damageYou }
  { cost
    effect := { body := .player (.addMana .you mp) }
    timing
    turnLimit?
    lifetimeLimit?
    condition? }

/-- Simple `{T}: Add {M}` mana ability (with optional spending restriction). -/
def manaSimple (t : ManaType) (restriction : Option ManaSpendRestriction := none) :
    ActivatedAbility :=
  manaAbility (.fixedOne t) CostSpec.tapOnly restriction

/-- `{T}, Sacrifice this permanent: Add one mana of any color.` (Treasure / Heartwood). -/
def manaTapSacrificeAnyColor : ActivatedAbility :=
  manaAbility (.oneOf .anyColor (.const 1))
    (CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self])

/-- The crew ability of a Vehicle with Crew `n` (CR 702.122). -/
def crewAbility (n : Nat) (onceEachTurn : Bool := false) : ActivatedAbility :=
  { cost := CostSpec.crewCost n
    effect := {
      body := .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyTypes { types := #[.artifact, .creature] }))
    }
    turnLimit? := if onceEachTurn then some 1 else none
    tag? := some (.crew n) }

/-- The saddle ability of a Mount with Saddle `n` (CR 702.171a):
`"Tap any number of other untapped creatures you control with total power N or greater:
This permanent becomes saddled until end of turn. Activate only as a sorcery."` -/
def saddleAbility (n : Nat) : ActivatedAbility :=
  { cost := CostSpec.crewCost n
    effect := {
      body := .permanent (.setDesignation .this .saddled true)
    }
    timing := .sorcery
    tag? := some (.saddle n) }

/-- The station ability of a station card (CR 702.184a):
`"Tap another untapped creature you control: Put a number of charge counters on
this permanent equal to the tapped creature's power. Activate only as a sorcery."` -/
def stationAbility : ActivatedAbility :=
  { cost := CostSpec.ofItem (.tapObjects (.count (.const 1))
      (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you]))
    effect := {
      body := .permanent (.modifyCounters (.put .charge (.objectStat .power .costPaidObjects)) .this)
    }
    timing := .sorcery
    tag? := some .station }

/-- The outlast activated ability of a permanent with Outlast `[cost]` (CR 702.107a):
`"[Cost], {T}: Put a +1/+1 counter on this creature. Activate only as a sorcery."` -/
def outlastAbility (cost : CostSpec) : ActivatedAbility :=
  { cost := cost.append CostSpec.tapOnly
    effect := {
      body := .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1)) .this)
    }
    timing := .sorcery
    tag? := some .outlast }

/-- The fortify activated ability of a permanent with Fortify `[cost]` (CR 702.67a):
`"[Cost]: Attach this Fortification to target land you control. Activate only as a sorcery."` -/
def fortifyAbility (cost : CostSpec) : ActivatedAbility :=
  { cost
    effect := {
      targets := .landYouControl
      body := .permanent (.attach .this (.target 0))
    }
    timing := .sorcery
    tag? := some .fortify }

/-- The aura swap activated ability of a permanent with Aura swap `[cost]` (CR 702.65a–b):
`"[Cost]: You may exchange this permanent with an Aura card in your hand."`
Instant-speed, untargeted, battlefield-only activated ability (CR 113.6 / 602.2 / 702.65a). -/
def auraSwapAbility (cost : CostSpec) : ActivatedAbility :=
  { cost
    effect := {
      body := .permanent (.swapAuraWithHand .this)
    }
    timing := .instant
    tag? := some .auraSwap }

/-- The reinforce activated ability of a card with Reinforce `N`/`X`—`[cost]` (CR 702.77a–b;
`some n` = `Reinforce N—[cost]`, `none` = `Reinforce X—[cost]`, e.g. Swell of Courage):
`"[Cost], Discard this card: Put N/X +1/+1 counters on target creature."`
Functions only while the card is in a player's hand (`activeZones := #[.hand]`),
while continuing to exist as an activated ability in all other zones per CR 702.77b. -/
def reinforceAbility (count? : Option Nat) (cost : CostSpec) : ActivatedAbility :=
  let amount : ValueExpr :=
    match count? with
    | some n => .const (Int.ofNat n)
    | none => .chosenX
  { cost := cost.append (CostSpec.ofItem (.discard (.exact 1) .self))
    effect := {
      targets := TargetSpec.creature
      body := .permanent (.modifyCounters (.put .plusOnePlusOne amount) (.target 0))
    }
    timing := .instant
    activeZones := #[.hand]
    tag? := some (.reinforce count?) }

/-- The transfigure activated ability of a permanent with Transfigure `[cost]` (CR 702.71a):
`"[Cost], Sacrifice this permanent: Search your library for a creature card with the same mana
value as this permanent and put it onto the battlefield. Then shuffle. Activate only as a
sorcery."` -/
def transfigureAbility (cost : CostSpec) : ActivatedAbility :=
  { cost := cost.append (CostSpec.ofItem (.sacrifice (.exact 1) .self))
    effect := {
      body := .player (.searchLibrary {
        zones := .libraryOf .you
        filter := .all #[.hasType .creature, .stat .manaValue .eq (.objectStat .manaValue .this)]
        count := .upTo (.const 1)
        dest := .battlefield .controller
        shuffle := true })
    }
    timing := .sorcery
    tag? := some .transfigure }

/-- The transmute activated ability of a card with Transmute `[cost]` (CR 702.53a–b):
`"[Cost], Discard this card: Search your library for a card with the same mana value as the
discarded card, reveal that card, and put it into your hand. Then shuffle your library. Activate
only as a sorcery."`
Functions only while the card is in a player's hand (`activeZones := #[.hand]`),
while continuing to exist as an activated ability in all other zones per CR 702.53b. -/
def transmuteAbility (cost : CostSpec) : ActivatedAbility :=
  { cost := cost.append (CostSpec.ofItem (.discard (.exact 1) .self))
    effect := {
      body := .player (.searchLibrary {
        zones := .libraryOf .you
        filter := .stat .manaValue .eq (.objectStat .manaValue .this)
        count := .upTo (.const 1)
        dest := .hand .controller
        reveal := true
        shuffle := true })
    }
    timing := .sorcery
    activeZones := #[.hand]
    tag? := some .transmute }

/-- The scavenge activated ability of a card with Scavenge `[cost]` (CR 702.97a):
`"[Cost], Exile this card from your graveyard: Put a number of +1/+1 counters equal to the
power of the card you exiled on target creature. Activate only as a sorcery."`
Functions only while the card is in a graveyard (`activeZones := #[.graveyard]`). -/
def scavengeAbility (cost : CostSpec) : ActivatedAbility :=
  { cost := cost.append (CostSpec.ofItem (.exile (.exact 1) .yourGraveyard .self))
    effect := {
      targets := TargetSpec.creature
      body := .permanent (.modifyCounters (.put .plusOnePlusOne (.objectStat .power .this)) (.target 0))
    }
    timing := .sorcery
    activeZones := #[.graveyard]
    tag? := some .scavenge }

/-- Baron Helmut Zemo's boast ability (CR 702.142a: activate only if this
creature attacked this turn and only once each turn). -/
def zemoBoastAbility : ActivatedAbility :=
  { cost := { CostSpec.exileBlackManaSymbols 15 with bindVar? := some ⟨0⟩ }
    effect := {
      body := .stack (.mayCastOrPlay .costPaidObjects
        { duration := .untilEndOfTurn, landsAllowed := false, freeCast := true,
          copyAndCast := true, maxCasts? := some 3 })
    }
    turnLimit? := some 1
    condition? := some condSourceAttackedThisTurn
    tag? := some .boast }

/-- Typecycling subtype/type label for canonical `<Type>cycling {cost}` printing (CR 702.29e). -/
def typecyclingLabel? (ab : ActivatedAbility) : Option String :=
  if ab.isFromHand && ab.cost.discardSource then
    match ab.tag? with
    | some (.cycling (some t)) => if t == "Plan" then none else some t
    | _ =>
      match ab.effect.body with
      | .player (.searchLibrary spec) =>
        if spec.dest == .hand .controller && spec.mods == {} then
          match spec.filter with
          | .hasSubtype (.literal sub) =>
            if sub.englishName == "Plan" then none else some sub.englishName
          | .hasSupertype sup => some sup.englishName
          | .hasType ty => some ty.englishName
          | .all #[.hasSupertype .basic, .hasType .land] => some "Basic land"
          | _ => none
        else none
      | _ => none
  else none

end ActivatedAbility

end Mtg.Engine
