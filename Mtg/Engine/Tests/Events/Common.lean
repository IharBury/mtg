import Mtg.Engine.Fixture
import Mtg.Engine.Game

/-!
# Shared `#guard`-free helpers for `Mtg.Engine.Tests.Events.*`

Importing only `Mtg.Engine.Fixture` and `Mtg.Engine.Game` lets all sharded
`Events/Part*` modules elaborate in parallel without waiting on `Part0` or
catalog/builder modules they do not reference.
-/

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def me : PlayerId := ⟨0⟩

def opp : PlayerId := ⟨1⟩

def testCause : EventCause := .oneShotEffect (some ⟨1⟩) none (some me)

def bear : CardDef :=
  creature "Event Bear" ManaCost.empty #["Bear"] 2 2

def hero : CardDef :=
  creature "Event Hero" ManaCost.empty #["Hero"] 2 2

def holds (g : Game) (cond : Condition) : Game × Bool :=
  (g, EvalExpr.evalCondition g { controller := me } cond)

def quiet (g : Game) : Game :=
  { g with events := #[] }

/-- Active control-changing effects on `id`. -/
def controlEffectsOn (g : Game) (id : ObjectId) : Array (EffectId × ContinuousEffect) :=
  g.activeEffects.filter (fun (_, e) =>
    match e with
    | .layered (.objects #[oid]) (.control _) _ => oid == id
    | _ => false)

def causeIsStamped : EventCause → Bool
  | .oneShotEffect none _ _ => false
  | .replaced _ orig => causeIsStamped orig
  | _ => true

def allRulesEventsClassified (g : Game) : Bool :=
  g.events.all fun e =>
    match e with
    | .rules .. =>
      match e.cause? with
      | some c => causeIsStamped c
      | none => false
    | .engine .. => e.cause?.isNone

def noOneShotCauses (g : Game) : Bool :=
  allRulesEventsClassified g &&
  g.events.all fun e =>
    match e.cause? with
    | some c => c.oneShotEffectId?.isNone
    | none => true

def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"EventAlignment failed: {label}"

def replayOk (gs : Array Game) : Bool :=
  gs.all fun g => Game.replayEvents g.events == g && allRulesEventsClassified g

def mkTwoHeadedGiant18 (_seed : UInt64 := 180) : Game := miniTwoHeadedGiant

def mkThreePlayer27i1 (_seed : UInt64 := 2710) : Game := miniThreePlayer

def mkTwoHeadedGiant27i4 (_seed : UInt64 := 2740) : Game := miniTwoHeadedGiant

end Mtg.Engine.EventTests
