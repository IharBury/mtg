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

/-- Beginning phase: untap, upkeep, draw (CR 501.1). -/
def isBeginningPhase : Step → Bool
  | .untap | .upkeep | .draw => true
  | _ => false

/-- Combat phase steps (CR 506). -/
def isCombatPhase : Step → Bool
  | .beginningOfCombat | .declareAttackers | .declareBlockers
  | .combatDamage | .endOfCombat => true
  | _ => false

/-- Either main phase (CR 505). -/
def isMainPhase : Step → Bool
  | .precombatMain | .postcombatMain => true
  | _ => false

/-- Ending phase: end step and cleanup step (CR 512). -/
def isEndingPhase : Step → Bool
  | .end | .cleanup => true
  | _ => false

/-- Players do not normally receive priority during the untap step (CR 502.4)
or the cleanup step (CR 514.3). Cleanup may still grant priority under the
CR 514.3a exception; a skipped draw step grants none (CR 103.8a / 500.11).
Those exceptions are decided from the game state, not the step alone. -/
def playersReceivePriority : Step → Bool
  | .untap | .cleanup => false
  | _ => true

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

#guard Step.all.length == 12
#guard Step.precombatMain.isMainPhase
#guard !Step.untap.playersReceivePriority
#guard !Step.cleanup.playersReceivePriority
#guard Step.end.playersReceivePriority
#guard (Step.cleanup.next?).isNone
#guard Step.untap.next? == some .upkeep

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

/-- Anchor where an extra step is inserted (CR 500.9). -/
inductive StepAnchor where
  | afterCurrent
  | beginningOfNextUpkeep
deriving DecidableEq, Repr, Inhabited, BEq

end Mtg.Engine
