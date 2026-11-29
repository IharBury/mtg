import Mtg.Engine.Tests.AstBuilders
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
  { g with
    events := #[]
    objects := g.objects.map fun o =>
      { o with status := { o.status with phasedOutEventIdx := none } } }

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

/-- Match a single event `ev` against `pat` (and optional `limit`) for `listener`
using the production `Game.matchTriggers` pipeline on `g`. If `sourceId?` is
`some sid`, the watcher carries `id := sid` (preserving an existing object's
status when present); otherwise a fresh watcher enchantment is added. -/
def eventMatchesViaCore (g : Game) (ev : GameEvent) (listener : PlayerId)
    (sourceId? : Option ObjectId) (pat : TriggerPattern)
    (limit : TriggerLimit := .unlimited) : Bool :=
  let ab : TriggeredAbility :=
    { word := .whenever, pattern := pat, limit, effect := Effect.gainLife 1 }
  let watcherDef : CardDef := {
    name := "__TriggerWatcher"
    types := #[.enchantment]
    triggeredAbilities := #[ab]
  }
  let (gW, sid) :=
    match sourceId? with
    | some sid =>
      let obj : GameObject :=
        match g.findObject? sid with
        | some o =>
          { o with
            zone := .battlefield
            controller := some listener
            printed := { o.printed with triggeredAbilities := o.printed.triggeredAbilities.push ab } }
        | none =>
          { id := sid, printed := watcherDef, owner := listener, zone := .battlefield,
            controller := some listener }
      let objs :=
        if g.objects.any (·.id == sid) then g.objects.map fun (o : GameObject) => if o.id == sid then obj else o
        else g.objects.push obj
      ({ g with objects := objs }, sid)
    | none =>
      let sid : ObjectId := ⟨g.nextObjectId + 1000⟩
      let obj : GameObject := {
        id := sid, printed := watcherDef, owner := listener, zone := .battlefield,
        controller := some listener
      }
      ({ g with objects := g.objects.push obj }, sid)
  let pre : GameSnapshot := gW
  (Game.matchTriggers pre gW #[ev]).any fun wt => wt.source.id == some sid && wt.pattern == pat

/-- Unified `Instruction` equivalent of Garruk, Veiled Butcher's `−3` ability:
each opponent discards two cards, and for each opponent who didn't discard two
nonland cards this way, you draw a card. -/
def garrukDiscardTwoEffect : Effect := {
  body := .forEach (.eachPlayer .opponent) ⟨0⟩
    (.bind ⟨1⟩ (Instruction.discardFixed 2 (.stepPlayers ⟨0⟩))
      (.ifCond (.cmp .lt (.aggregate .count .one (.filter (.stepObjects ⟨1⟩) (.not (.hasType .land)))) (.const 2))
        (Instruction.drawFixed 1 .you) .noop))
}

end Mtg.Engine.EventTests
