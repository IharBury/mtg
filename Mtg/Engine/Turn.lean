/-!
# Turn structure (CR 500)

A turn consists of five phases, in this order: beginning, precombat main,
combat, postcombat main, and ending. The beginning, combat, and ending
phases are further broken down into steps.
-/

namespace Mtg.Engine

/-- A step or a main phase (main phases have no steps; CR 505.2). -/
inductive Step where
  | untap
  | upkeep
  | draw
  | precombatMain
  | beginningOfCombat
  | declareAttackers
  | declareBlockers
  | combatDamage
  | endOfCombat
  | postcombatMain
  | end
  | cleanup
deriving DecidableEq, Repr, Inhabited, BEq

namespace Step

/-- Canonical order of steps/phases in a turn (CR 500.1, 501.1, 506, 512). -/
def all : List Step :=
  [.untap, .upkeep, .draw, .precombatMain,
   .beginningOfCombat, .declareAttackers, .declareBlockers, .combatDamage, .endOfCombat,
   .postcombatMain, .end, .cleanup]

def englishName : Step → String
  | .untap => "untap step"
  | .upkeep => "upkeep step"
  | .draw => "draw step"
  | .precombatMain => "precombat main phase"
  | .beginningOfCombat => "beginning of combat step"
  | .declareAttackers => "declare attackers step"
  | .declareBlockers => "declare blockers step"
  | .combatDamage => "combat damage step"
  | .endOfCombat => "end of combat step"
  | .postcombatMain => "postcombat main phase"
  | .end => "end step"
  | .cleanup => "cleanup step"

instance : ToString Step where
  toString := englishName

/-- Combat phase steps (CR 506). -/
def isCombatPhase : Step → Bool
  | .beginningOfCombat | .declareAttackers | .declareBlockers
  | .combatDamage | .endOfCombat => true
  | _ => false

/-- Either main phase (CR 505). -/
def isMainPhase : Step → Bool
  | .precombatMain | .postcombatMain => true
  | _ => false

/-- Players do not normally receive priority during the untap step (CR 502.4)
or the cleanup step (CR 514.3). Cleanup may still grant priority under the
CR 514.3a exception; a skipped draw step grants none (CR 103.8a / 500.11).
Those exceptions are decided from the game state, not the step alone. -/
def playersReceivePriority : Step → Bool
  | .untap | .cleanup => false
  | _ => true

/-- Canonical 0-based order of steps/phases within a turn (CR 500.1). -/
def orderIndex : Step → Nat
  | .untap => 0
  | .upkeep => 1
  | .draw => 2
  | .precombatMain => 3
  | .beginningOfCombat => 4
  | .declareAttackers => 5
  | .declareBlockers => 6
  | .combatDamage => 7
  | .endOfCombat => 8
  | .postcombatMain => 9
  | .end => 10
  | .cleanup => 11

/-- The next step in a normal turn, wrapping from cleanup to the next player’s untap. -/
def next? : Step → Option Step
  | .untap => some .upkeep
  | .upkeep => some .draw
  | .draw => some .precombatMain
  | .precombatMain => some .beginningOfCombat
  | .beginningOfCombat => some .declareAttackers
  | .declareAttackers => some .declareBlockers
  | .declareBlockers => some .combatDamage
  | .combatDamage => some .endOfCombat
  | .endOfCombat => some .postcombatMain
  | .postcombatMain => some .end
  | .end => some .cleanup
  | .cleanup => none

end Step

/-- The five phases of a turn (CR 500.1). -/
inductive Phase where
  | beginning
  | precombatMain
  | combat
  | postcombatMain
  | ending
deriving DecidableEq, Repr, Inhabited, BEq

namespace Phase

def englishName : Phase → String
  | .beginning => "beginning phase"
  | .precombatMain => "precombat main phase"
  | .combat => "combat phase"
  | .postcombatMain => "postcombat main phase"
  | .ending => "ending phase"

instance : ToString Phase where
  toString := englishName

end Phase

/-- The phase to which a step belongs (CR 500.1). -/
def Step.phase : Step → Phase
  | .untap | .upkeep | .draw => .beginning
  | .precombatMain => .precombatMain
  | .beginningOfCombat | .declareAttackers | .declareBlockers
  | .combatDamage | .endOfCombat => .combat
  | .postcombatMain => .postcombatMain
  | .end | .cleanup => .ending

/-- Step or phase anchor for continuous-effect durations (`DurationExpr`, `EffectDuration`)
(CR 500.4 / 500.5). -/
inductive StepOrPhase where
  | step (s : Step)
  | phase (p : Phase)
deriving DecidableEq, Repr, Inhabited, BEq

namespace StepOrPhase

def englishName : StepOrPhase → String
  | .step s => s.englishName
  | .phase p => p.englishName

instance : ToString StepOrPhase where
  toString := englishName

end StepOrPhase

/-- Reference to a turn for extra-turn insertion (CR 500.7). -/
inductive TurnRef where
  | current
deriving DecidableEq, Repr, Inhabited, BEq

/-- Reference to a phase for extra-phase insertion (CR 500.8). -/
inductive PhaseRef where
  | current
  | after (phase : Phase)
deriving DecidableEq, Repr, Inhabited, BEq

/-- Anchor where an extra step is inserted (CR 500.9 / 500.8). -/
inductive StepAnchor where
  | afterCurrent
  | afterCurrentPhase
deriving DecidableEq, Repr, Inhabited, BEq

end Mtg.Engine
