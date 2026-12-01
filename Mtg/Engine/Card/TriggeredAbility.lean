import Mtg.Engine.Card.Effect
import Mtg.Engine.Card.Trigger

/-!
# Triggered abilities: core constructors, targeting, and Oracle rendering (CR 603)

Core generic `TriggeredAbility` constructors (`mkTrigger`, `ofPattern`,
keyword-expansion triggers, and Saga chapters) plus `HasTargeting` and canonical
`ToOracle` / `toNotation` rendering. Test-only named builder tables live under
`Mtg.Engine.Tests.Builders`.
-/

namespace Mtg.Engine

namespace TriggeredAbility

/-- Build a triggered ability from a `TriggerPattern` and a unified `Effect`. -/
def mkTrigger (pattern : TriggerPattern) (effect : Effect)
    (word : TriggerWord := pattern.defaultWord)
    (grouping : BatchGrouping := .perOccurrence)
    (interveningIf? : Option Condition := none)
    (activeZones : Array ZoneKind := #[.battlefield])
    (limit : TriggerLimit := .unlimited) : TriggeredAbility :=
  { word, pattern, grouping, interveningIf?, activeZones, limit, effect }

/-- Construct a triggered ability directly from a `TriggerPattern` and unified `Instruction`. -/
def ofPattern (pattern : TriggerPattern) (body : Instruction)
    (spec : TargetSpec := .none)
    (grouping : BatchGrouping := .perOccurrence)
    (interveningIf? : Option Condition := none)
    (activeZones : Array ZoneKind := #[.battlefield])
    (limit : TriggerLimit := .unlimited)
    (word : TriggerWord := pattern.defaultWord) : TriggeredAbility :=
  { word, pattern, grouping, interveningIf?, activeZones, limit,
    effect := { targets := spec, body } }

/-- `"Whenever you gain life, put a +1/+1 counter on this creature."` (CR 603). -/
def onGainLifePlusOne : TriggeredAbility :=
  mkTrigger (.gainLife .you) { body := Instruction.putPlusOne .this 1 }

/-- `"When this permanent enters, you gain N life."` (CR 603). -/
def onEnterGainLife (n : Nat) : TriggeredAbility :=
  mkTrigger .thisEnters (Effect.triggerGainLife n)

/-- Cascade cast trigger (CR 702.85a). -/
def onCastCascade : TriggeredAbility :=
  mkTrigger .thisCast Effect.triggerCascade (activeZones := #[.stack])

/-- Ward trigger (CR 702.21a). -/
def onWard (cost : CostSpec) : TriggeredAbility :=
  ofPattern .thisBecomesTargetByOpponent
    (.unlessPays (.controllerOf .triggerSubject) cost (Instruction.counter .triggerSubject))

/-- Impending end-step time-counter removal trigger (CR 702.176a / 603.4). -/
def impendingEndStep : TriggeredAbility :=
  ofPattern .stepYourEndStep
    (.permanent (.modifyCounters (.remove (some .time) (.exact (.const 1))) .this))
    (interveningIf? := some condImpendingPaidWithTimeCounter)

/-- Build a Saga chapter triggered ability (CR 715.2b). -/
def sagaChapters (chapters : Array Nat) (e : Effect) : TriggeredAbility :=
  { word := .when
    pattern := TriggerPattern.putCountersOnSelf .lore
    grouping := .counterThreshold .lore chapters
    effect := e }

def sagaChapter (n : Nat) (e : Effect) : TriggeredAbility :=
  sagaChapters #[n] e

instance : HasTargeting TriggeredAbility where
  targetSpec ab := ab.effect.targets

/-! ### Oracle Rendering -/

end TriggeredAbility

end Mtg.Engine
