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
    .all #[.exists .this, .forAll .this .enteredThisTurn],
    .exists (.inZones .battlefield (.all #[
      .hasSupertype .basic, .hasType .land, .controlledBy .you]))]

/-- Boast prerequisite: this creature attacked this turn (CR 702.142a). -/
def condSourceAttackedThisTurn : Condition :=
  .all #[.exists .this, .forAll .this .attackedThisTurn]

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
  | some spec => spec.modes.size >= 2
  | none => false

/-- True when zero targets is a legal announcement (CR 115.1c). -/
def allowsZeroTargets (ab : ActivatedAbility) : Bool :=
  ab.effect.allowsZeroTargets

/-! ### Zone / Timing / Mechanic Predicates -/

def isFromGraveyard (ab : ActivatedAbility) : Bool :=
  ab.activeZones.contains .graveyard || ab.cost.exileSourceFromGraveyard

def isFromHand (ab : ActivatedAbility) : Bool :=
  ab.activeZones.contains .hand || ab.cost.discardSource || ab.cost.exileSourceFromHand

def isSorcerySpeed (ab : ActivatedAbility) : Bool :=
  ab.timing == .sorcery

/-- An activated ability with a loyalty symbol in its cost (CR 606.2). -/
def isLoyaltyAbility (ab : ActivatedAbility) : Bool :=
  ab.timing == .loyalty || ab.cost.isLoyalty

/-- True when this entry represents a Morph turn-face-up special action (CR 702.37e). -/
def isTurnFaceUp (ab : ActivatedAbility) : Bool :=
  ab.effect.body == .permanent (.turnFaceUp .this)

/-- An equip ability (CR 702.6): attach to target creature you control,
only as a sorcery. -/
def isEquip (ab : ActivatedAbility) : Bool :=
  match ab.tag? with
  | some (.equip _) => true
  | _ =>
    ab.effect.body == .permanent (.attach .this (.target 0)) &&
      ab.timing == .sorcery && !ab.isModal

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
  | _ =>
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
    (lifetimeLimit? : Option Nat := none) (timing : ActivationTiming := .instant)
    (chooseColorPrefix : Bool := false) (filterPairFormat : Bool := false) : ActivatedAbility :=
  let mp : ManaProductionSpec :=
    { spec, restriction, riders, damageYou, chooseColorPrefix, filterPairFormat }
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
def crewAbility (n : Nat) : ActivatedAbility :=
  { cost := CostSpec.crewCost n
    effect := {
      body := .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyTypes { types := #[.artifact, .creature] }))
    }
    tag? := some (.crew n) }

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

/-- Baron Helmut Zemo's boast ability (CR 702.142a: activate only if this
creature attacked this turn and only once each turn). -/
def zemoBoastAbility : ActivatedAbility :=
  { cost := CostSpec.exileBlackManaSymbols 15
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
        match spec.filter with
        | .hasSubtype (.literal sub) =>
          if sub.englishName == "Plan" then none else some sub.englishName
        | .hasSupertype sup => some sup.englishName
        | .hasType ty => some ty.englishName
        | .all #[.hasSupertype .basic, .hasType .land] => some "Basic land"
        | _ => none
      | _ => none
  else none

private def renderCostReduction (ctx : PrintCtx) (r : ActivationCostReduction) : String :=
  match r.amount, r.condition? with
  | .const n, some (.exists (.inZones .battlefield (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you]))) =>
    if n > 0 then
      s!"This ability costs \{{n.toNat}} less to activate if you control a legendary creature."
    else ""
  | .aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .controlledBy .you])), none =>
    "This ability costs {1} less to activate for each Equipment you control."
  | .binary .mul (.const n) (.aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .controlledBy .you]))), none =>
    if n > 0 then
      s!"This ability costs \{{n.toNat}} less to activate for each Equipment you control."
    else ""
  | .const n, some (.all #[.exists (.target 0), .forAll (.target 0) (.all #[.hasType .creature, .stat .power .le (.const maxP)])]) =>
    if n > 0 then
      s!"This ability costs \{{n.toNat}} less to activate if it targets a creature with power {maxP} or less."
    else ""
  | .counterCount (some .plusOnePlusOne) (.target 0), none =>
    "This ability costs {1} less to activate for each +1/+1 counter on that creature."
  | .const n, none =>
    s!"This ability costs \{{n.toNat}} less to activate."
  | amt, none =>
    s!"This ability costs \{X} less to activate, where X is {toOracleStr amt { ctx with capitalize := false }}."
  | .const n, some c =>
    s!"This ability costs \{{n.toNat}} less to activate if {toOracleStr c { ctx with capitalize := false }}."
  | amt, some c =>
    s!"This ability costs \{X} less to activate if {toOracleStr c { ctx with capitalize := false }}, where X is {toOracleStr amt { ctx with capitalize := false }}."

/-- Canonical Oracle rendering of an `ActivatedAbility` (CR 602.1 / 605 / 606 / 702.6,29,122,142,177,184,193). -/
def toOracle (ctx : PrintCtx) (ab : ActivatedAbility) : String :=
  match ab.tag? with
  | some (.crew n) => s!"Crew {n}"
  | some .station => "Station"
  | _ =>
  if ab.isEquip then
    let pay := if ab.cost.payLife != 0 then s!", Pay {ab.cost.payLife} life" else ""
    let subtype? :=
      ab.equipSubtype?.orElse fun _ => ab.effect.targetSpec.creatureYouControlSubtype?
    let worthy := ab.isEquipWorthy || ab.effect.targetSpec.isWorthyCreatureYouControl
    let base :=
      match subtype? with
      | some t => s!"Equip {t} {ab.cost.mana}{pay}"
      | none =>
        if worthy then s!"Equip worthy {ab.cost.mana}{pay}"
        else if pay != "" then s!"Equip—{ab.cost.mana}{pay}"
        else s!"Equip {ab.cost.mana}"
    if ab.costReductions.isEmpty then base
    else
      let reds := ab.costReductions.toList.map (renderCostReduction ctx) |>.filter (!·.isEmpty)
      if reds.isEmpty then base else s!"{base}. {String.intercalate " " reds}"
  else
  match ab.typecyclingLabel? with
  | some t => s!"{t}cycling {ab.cost.mana}"
  | none =>
    let actCtx : PrintCtx := { ctx with capitalize := true }
    let fixDeals (s : String) : String :=
      if s.startsWith "Deals " then s!"{capitalizeAscii ctx.selfRef} deals{s.drop 5}"
      else s
    let rawBody0 :=
      match ab.manaProduction? with
      | some mp => mp.toOracleSentence ctx
      | none =>
        if ab.isModal then
          let modes := ab.allModes.toList.map fun (m : Effect) =>
            let s : String := fixDeals (m.toOracle actCtx)
            let s := if s.endsWith "." then s else s!"{s}."
            s!"• {s}"
          s!"Choose one — {String.intercalate " " modes}"
        else
          let s := fixDeals (ab.effect.toOracle actCtx)
          if s.isEmpty || s.endsWith "." || s.endsWith "\"" then s else s!"{s}."
    let rawBody :=
      if ab.activeZones == #[.graveyard] then
        let retOwnerHand := s!"Return {ctx.selfRef} to its owner's hand"
        let retSelf := s!"Return {ctx.selfRef} "
        let putBf := s!"Put {ctx.selfRef} onto the battlefield"
        if rawBody0.startsWith retOwnerHand then
          s!"Return this card from your graveyard to your hand{rawBody0.drop retOwnerHand.length}"
        else if rawBody0.startsWith retSelf then
          s!"Return this card from your graveyard {rawBody0.drop retSelf.length}"
        else if rawBody0.startsWith putBf then
          s!"Return this card from your graveyard to the battlefield{rawBody0.drop putBf.length}"
        else
          rawBody0
      else
        rawBody0
    let prefixTag :=
      match ab.tag? with
      | some .exhaust => "Exhaust — "
      | some .boast => "Boast — "
      | some .powerUp => "Power-up — "
      | _ => ""
    let clauses : List String := Id.run do
      let mut clauses : List String := []
      for r in ab.costReductions do
        let rs := renderCostReduction ctx r
        if !rs.isEmpty then clauses := clauses ++ [rs]
      if ab.timing == .sorcery && !ab.isPowerUp then
        clauses := clauses ++ ["Activate only as a sorcery."]
      if let some cond := ab.condition? then
        if !ab.isBoast || cond != condSourceAttackedThisTurn then
          if cond == .isYourTurn then
            clauses := clauses ++ ["Activate only during your turn."]
          else if cond == condEnteredThisTurnOrControlBasicLand then
            clauses := clauses ++ ["Activate only if this land entered this turn or if you control a basic land."]
          else if cond == condControlsLegendaryCreature then
            clauses := clauses ++ ["Activate only if you control a legendary creature."]
          else if cond == condAttackedWithCreaturesAtLeast 2 then
            clauses := clauses ++ ["Activate only if you attacked with two or more creatures this turn."]
          else if cond == condOpponentDealtNoncombatDamageThisTurn then
            clauses := clauses ++ ["Activate only if an opponent has been dealt noncombat damage this turn."]
          else if cond == condJaceLoyaltyAtLeast 25 then
            clauses := clauses ++ ["Activate only if there are twenty-five or more loyalty counters among Jaces you control."]
          else
            match cond with
            | .exists (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you, .stat .toughness .ge (.const n)])) =>
              clauses := clauses ++ [s!"Activate only if you control a creature with toughness {n.toNat} or greater."]
            | .cmp .ge (.aggregate .count .one (.inZones .yourGraveyard (.all #[.isCard, .hasType .creature]))) (.const n) =>
              let cards := if n == 1 then "a creature card" else s!"{n.toNat} or more creature cards"
              clauses := clauses ++ [s!"Activate only if there are {cards} in your graveyard."]
            | _ =>
              clauses := clauses ++ [s!"Activate only if {toOracleStr cond { ctx with capitalize := false }}."]
      if let some n := ab.turnLimit? then
        if !ab.isBoast then
          if n == 1 then clauses := clauses ++ ["Activate only once each turn."]
          else clauses := clauses ++ [s!"Activate no more than {englishNumber n} times each turn."]
      if let some n := ab.lifetimeLimit? then
        if !ab.isExhaust && !ab.isPowerUp then
          if n == 1 then clauses := clauses ++ ["Activate only once."]
          else clauses := clauses ++ [s!"Activate no more than {englishNumber n} times."]
      let costFromGy := ab.cost.exileSourceFromGraveyard ||
        ab.cost.items.any (fun | .putOnLibrary _ zs .self _ => zs.zones.contains .graveyard | _ => false)
      if ab.activeZones == #[.graveyard] && !costFromGy && !rawBody.contains "graveyard" then
        clauses := clauses ++ ["Activate only from your graveyard."]
      else if ab.activeZones == #[.hand] && !ab.isCycling && !ab.cost.discardSource && !ab.cost.exileSourceFromHand then
        clauses := clauses ++ ["Activate only from your hand."]
      return clauses
    let base := s!"{prefixTag}{ab.cost.toNotation}: {rawBody}"
    if clauses.isEmpty then base
    else s!"{base} {String.intercalate " " clauses}"

def toNotation (ab : ActivatedAbility) : String :=
  ab.toOracle {}

instance : ToOracle ActivatedAbility where
  toOracle := toOracle

instance : ToString ActivatedAbility where
  toString := toNotation

end ActivatedAbility

end Mtg.Engine
