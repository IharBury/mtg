import Mtg.Engine.Card.Counter
import Mtg.Engine.Card.Effect
import Mtg.Engine.Card.TriggerPattern

/-!
# Unified triggered abilities (CR 113.3c / 603 / 605.1b / 700.1 / 715.2b,d)

Helpers, reusable CR 603.4 condition constructors, modal inspection, structural
CR 605.1b `isManaAbility`, and CR 715.2b/d Saga chapter helpers for the unified
`TriggeredAbility` defined in `Mtg/Engine/Card/Ability.lean`.
-/

namespace Mtg.Engine

namespace TriggeredAbility

/-- English for “divided as you choose among …” (CR 601.2d). -/
def dividedAmong (maxTargets : Nat) : String :=
  if maxTargets == 3 then "one, two, or three targets"
  else if maxTargets == 1 then "one target"
  else s!"up to {maxTargets} targets"

/-! ### Reusable CR 603.4 / 603.2 `Condition` constructors -/

/-- CR 702.176a: `"this permanent's impending cost was paid and it has a time counter on it"`. -/
def condImpendingPaidWithTimeCounter : Condition :=
  .all #[
    .castPred (.impendingPaid .this),
    .cmp .ge (.counterCount (some .time) .this) (.const 1)]

/-- `"this permanent is harnessed"` (CR 702.186 `∞`). -/
def condSourceHarnessed : Condition :=
  Condition.thisMatches (.hasDesignation .harnessed)

/-! ### Direct projections & modal helpers on `TriggeredAbility` -/

/-- Top-level `ModalSpec` carried in `ab.effect.body`, if any (CR 603.3c / 700.2). -/
def modalSpec? (ab : TriggeredAbility) : Option ModalSpec :=
  ab.effect.modalSpec?

/-- Modes of a modal triggered ability (`#[]` when non-modal). -/
def modeEffects (ab : TriggeredAbility) : Array Effect :=
  match ab.modalSpec? with
  | some spec => spec.modes
  | none => #[]

/-- True when this triggered ability is modal (`Instruction.chooseModes` in `ab.effect.body`). -/
def isModal (ab : TriggeredAbility) : Bool :=
  !ab.modeEffects.isEmpty

/-- Construct a modal triggered ability folding modes into `Instruction.chooseModes`. -/
def mkModal (pattern : TriggerPattern) (modes : Array Effect)
    (word? : Option TriggerWord := none)
    (grouping : BatchGrouping := .perOccurrence)
    (interveningIf? : Option Condition := none)
    (activeZones : Array ZoneKind := #[.battlefield])
    (limit : TriggerLimit := .unlimited)
    (minModes : ValueExpr := .const 1)
    (maxModes : ValueExpr := .const 1)
    (allowRepeat : Bool := false)
    (chooseAtResolution : Bool := false)
    (unusedThisTurn : Bool := false)
    (unusedEver : Bool := false) : TriggeredAbility :=
  { word := word?.getD pattern.defaultWord
    pattern
    grouping
    interveningIf?
    activeZones
    limit
    effect := {
      body := .chooseModes {
        minModes, maxModes, allowRepeat, chooseAtResolution, unusedThisTurn, unusedEver, modes
      }
    } }

/-- Whom this triggered ability may target (CR 115.1 / 603.3d). -/
def targetSpec (ab : TriggeredAbility) : TargetSpec :=
  ab.effect.targets

/-- True when putting this ability on the stack requires choosing a target. -/
def requiresTarget (ab : TriggeredAbility) : Bool :=
  ab.effect.requiresTarget

/-- True when zero targets is a legal announcement (CR 115.1c / 603.3d). -/
def allowsZeroTargets (ab : TriggeredAbility) : Bool :=
  ab.effect.allowsZeroTargets

/-- Upper bound on targets for announcements. -/
def maxTargets (ab : TriggeredAbility) : Nat :=
  ab.effect.maxTargetCount

/-- Divided-damage `(amount, maxTargets)`, if any (CR 601.2d). -/
def dividedDamage? (ab : TriggeredAbility) : Option (Nat × Nat) :=
  ab.effect.dividedDamage?

/-- True when this ability has `"This ability triggers only once each turn."` (CR 603.2h). -/
def onceEachTurn (ab : TriggeredAbility) : Bool :=
  ab.limit == .onceEachTurn

/-- True when this ability has `"Do this only once each turn."` (MSH 69). -/
def optionalOnceEachTurn (ab : TriggeredAbility) : Bool :=
  ab.limit == .optionalOnceEachTurn

/-- The N in an `"Nth time each turn"` limit, if any. -/
def nthEachTurn? (ab : TriggeredAbility) : Option Nat :=
  match ab.limit with
  | .nthEachTurn n => some n
  | _ => none

/-- Exact CR 603.10a–f look-back flag computed from `ab.pattern`. -/
def usesLookBack (ab : TriggeredAbility) : Bool :=
  ab.pattern.usesLookBack

/-- CR 603.3b part 2 flag: true iff this trigger's condition is another ability triggering. -/
def isAnotherAbilityTriggering (ab : TriggeredAbility) : Bool :=
  ab.pattern.isAnotherAbilityTriggering

/-- True when `ab.pattern` matches `pat` directly or as one of its `.or` disjuncts
(unwrapping any `.whenCond` guard). -/
def firesOn (ab : TriggeredAbility) (pat : TriggerPattern) : Bool :=
  ab.pattern.flattenOr.any fun p =>
    p == pat || match p with
      | .whenCond inner _ => inner == pat
      | _ => false

/-- CR 605.1b: true iff this triggered ability is a mana ability:
1. It doesn't require a target (CR 115.6);
2. It triggers from the activation or resolution of an activated mana ability or
   from mana being added to a player's mana pool;
3. It could add mana to a player's mana pool when it resolves.
(Unlike CR 605.1a, CR 605.1b has no library-movement exclusion, and CR 605.1
classifies any ability meeting 605.1b as a mana ability regardless of other
effects it generates.) -/
def isManaAbility (ab : TriggeredAbility) : Bool :=
  let effs : Array Effect := if ab.modeEffects.isEmpty then #[ab.effect] else ab.modeEffects
  !effs.any (fun e => !e.targetSpec.isEmpty) &&
    ab.pattern.triggersOnActivatedManaAbilityOrManaAdded &&
    effs.any (fun e => e.couldAddMana)

/-- Chapter numbers if this triggered ability is a Saga chapter ability (CR 715.2b). -/
def chapterNumbers? (ab : TriggeredAbility) : Option (Array Nat) :=
  match ab.grouping with
  | .counterThreshold .lore chapters => if chapters.isEmpty then none else some chapters
  | _ => none

/-- True when this triggered ability is a Saga chapter ability (CR 715.2). -/
def isSagaChapter (ab : TriggeredAbility) : Bool :=
  ab.chapterNumbers?.isSome

/-- Greatest chapter number across an array of triggered abilities (CR 715.2d). -/
def finalChapterNumberOf (abs : Array TriggeredAbility) : Nat :=
  abs.foldl (fun acc ab =>
    match ab.chapterNumbers? with
    | some ns => ns.foldl max acc
    | none => acc) 0

/-- Pattern for Path of Ancestry's delayed mana-spent commander creature-type scry trigger. -/
def manaSpentCastCommanderCreaturePattern : TriggerPattern :=
  let allZones : ZoneSetSpec :=
    { zones := #[.library, .hand, .battlefield, .graveyard, .stack, .exile, .command], owner := .any }
  .castSpell .you
    (.all #[.hasType .creature, .shares .creatureType (.inZones allZones (.all #[.isCommander, .ownedBy .you]))])
    (manaSpent? := some .fromSource)

/-- True when `ab` is a mana-spent commander creature-type scry trigger (Path of Ancestry). -/
def isManaSpentCastScry (ab : TriggeredAbility) : Bool :=
  ab.pattern == manaSpentCastCommanderCreaturePattern

end TriggeredAbility

end Mtg.Engine
