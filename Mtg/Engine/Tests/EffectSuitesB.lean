import Mtg.Engine.Tests.Builders
import Mtg.Engine.Fixture
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-! ## Consolidated from `EffectPlayerAndRules.lean` -/

section
/-! ## Consolidated from `AddMana.lean` -/

/-!
# Unified `PlayerInstr.addMana`

The printed mana types, and those types once for each charge counter on
the source. How many times is a `ValueExpr`. A source that has left
uses its last-known charge counters. Zero times adds nothing.
-/

namespace Mtg.Engine.AddManaTests

open Mtg.Engine
open Mtg.Engine.Tests

def caster : PlayerId := ⟨0⟩

def plot : CardDef := {
  name := "Charge Plot"
  types := #[.enchantment]
}

def manaOf (g : Game) (t : ManaType) : Nat :=
  (g.player caster).manaPool.get t

def plotOf (g : Game) : GameObject :=
  match g.battlefield.find? (·.name == "Charge Plot") with
  | some o => o
  | none => panic! "missing Charge Plot"

def withCharge (n : Nat) : Game :=
  let g := addPermanent afterDraw plot caster caster
  g.recordPutCounters (plotOf g).id .charge n

def addStep (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) : Game :=
  g.applyTriggeredAbility caster (TriggeredAbility.mkTrigger .thisEnters { body }) sourceId

def perChargeMana : Instruction :=
  Effect.triggerAddGreenPerChargeCounter.body

def perOtherCreatureRed : Instruction :=
  Instruction.addMana {
    spec := .sequence #[(.colored .red, ValueExpr.count (.inZones .battlefield (.all #[
      .otherThan .this, .hasType .creature, .controlledBy .you])))]
  }

/- The controller adds the printed mana types. -/
#guard
  let g := addStep afterDraw (Instruction.addSimpleMana #[.colored .red, .colored .red])
  manaOf g (.colored .red) == 2 && manaOf g (.colored .green) == 0 &&
    logContains g "adds mana"

#guard
  let g := addStep afterDraw (Instruction.addSimpleMana #[.colored .blue, .colorless])
  manaOf g (.colored .blue) == 1 && manaOf g .colorless == 1

/- {G} for each charge counter on the source. Zero counters add nothing. -/
#guard
  let g0 := withCharge 3
  let g := addStep g0 perChargeMana (some (plotOf g0).id)
  manaOf g (.colored .green) == 3 && logContains g "adds mana"

#guard
  let g0 := withCharge 0
  let g := addStep g0 perChargeMana (some (plotOf g0).id)
  manaOf g (.colored .green) == 0

/- A source that has left still adds mana for its last-known counters. -/
#guard
  let g0 := withCharge 2
  let sid := (plotOf g0).id
  let (g1, _) := g0.move sid (.graveyard caster) none
  let g := addStep g1 perChargeMana (some sid)
  manaOf g (.colored .green) == 2 &&
    (g.findObject? sid).isNone

/- No source and no last-known counters adds no mana. -/
#guard
  let g := addStep afterDraw perChargeMana
  manaOf g (.colored .green) == 0



#guard TriggeredAbility.toNotation
    (.onYourFirstMainAddMana #[.colored .red, .colored .red]) ==
  "At the beginning of your first main phase, add {R}{R}."

#guard TriggeredAbility.toNotation .onYourFirstMainAddGreenPerCharge ==
  "At the beginning of your first main phase, add the number of charge counters on this permanent {G}."

/- Adding a type twice repeats it. Zero times adds nothing.
A count of other creatures adds that many. -/
#guard
  let g := addStep afterDraw (Instruction.addMana { spec := .sequence #[(.colored .red, .const 2)] })
  manaOf g (.colored .red) == 2

#guard
  let zero := addStep afterDraw (Instruction.addMana { spec := .sequence #[(.colored .red, .const 0)] })
  let other := addStep afterDraw perOtherCreatureRed
  manaOf zero (.colored .red) == 0 && zero.log.size == afterDraw.log.size &&
    manaOf other (.colored .red) == 0 && other.log.size == afterDraw.log.size

#guard
  let bear : CardDef := {
    name := "Mana Bear"
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  let g0 := addPermanent afterDraw bear caster caster
  let g := addStep g0 perOtherCreatureRed
  manaOf g (.colored .red) == 1

end Mtg.Engine.AddManaTests

/-! ## Consolidated from `GainLife.lean` -/

/-!
# Unified life gain instructions (`Instruction.gainLife`)

How much life is a `ValueExpr`: a fixed amount, life equal to the returned
card's power, one life for each permanent destroyed this way, and one life
for each other creature you control. Plus CR 702.15b aggregated lifelink gain
on divided damage.
-/

namespace Mtg.Engine.GainLifeTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def life (g : Game) : Int :=
  (g.player caster).life

def step (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (spec : TargetSpec := .none) : Game :=
  g.applyTriggeredAbility caster
    (TriggeredAbility.mkTrigger .thisEnters { targets := spec, body })
    sourceId targets

def putInGraveyard (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.graveyard p)

def namedIn (g : Game) (ids : Array ObjectId) (name : String) : ObjectId :=
  match ids.find? (fun id => (g.findObject? id).any (·.name == name)) with
  | some id => id
  | none => panic! s!"missing {name}"

def inHand (g : Game) (name : String) : Bool :=
  (g.player caster).hand.any (fun id => (g.findObject? id).any (·.name == name))

def inGraveyard (g : Game) (name : String) : Bool :=
  (g.player caster).graveyard.any (fun id => (g.findObject? id).any (·.name == name))

def pid (g : Game) (name : String) : ObjectId :=
  match g.battlefield.find? (·.name == name) with
  | some o => o.id
  | none => panic! s!"missing {name}"

def counters (g : Game) (name : String) : Nat :=
  match g.battlefield.find? (·.name == name) with
  | some o => o.status.plusOnePlusOne
  | none => panic! s!"missing {name}"

def elf : CardDef := creature "Lorien Elf" ManaCost.empty #[.elf] 4 4
def bear : CardDef := creature "Cave Bear" ManaCost.empty #[.bear] 2 2

def perOther : Instruction :=
  Instruction.gainLife (ValueExpr.count (.inZones .battlefield (.all #[
    .otherThan .this, .hasType .creature, .controlledBy .you])))

/- The controller gains the printed amount. Gaining 0 changes nothing. -/
#guard
  let g := step afterDraw (Instruction.gainLifeFixed 4)
  life g == life afterDraw + 4 && logContains g "gains 4 life"

#guard
  let g := step afterDraw (Instruction.gainLifeFixed 0)
  life g == life afterDraw && g.log == afterDraw.log

/- The return-then-gain sequence uses the returned Elf card's power, then
the card is in hand. An illegal graveyard card skips both steps. -/
#guard
  let g0 := putInGraveyard afterDraw elf caster
  let id := namedIn g0 (g0.player caster).graveyard "Lorien Elf"
  let g := g0.applyTriggeredAbility caster .onEnterOrAttackReturnElfGainLife none
    #[Target.card id]
  life g == life g0 + 4 && inHand g "Lorien Elf" && !inGraveyard g "Lorien Elf"

#guard
  let g0 := putInGraveyard afterDraw bear caster
  let id := namedIn g0 (g0.player caster).graveyard "Cave Bear"
  let g := g0.applyTriggeredAbility caster .onEnterOrAttackReturnElfGainLife none
    #[Target.card id]
  life g == life g0 && inGraveyard g "Cave Bear" && !inHand g "Cave Bear" &&
    logContains g "no longer legal"

#guard
  let g0 := putInGraveyard afterDraw elf caster
  let id := namedIn g0 (g0.player caster).graveyard "Lorien Elf"
  let (g1, _) := g0.move id .exile none
  let g := g1.applyTriggeredAbility caster .onEnterOrAttackReturnElfGainLife none
    #[Target.card id]
  life g == life g1

/- One life for each permanent destroyed by the bound destroy step. -/
#guard
  let g0 := addPermanent (addPermanent afterDraw (artifact "A" ManaCost.empty "") opp opp)
    (enchantment "E" ManaCost.empty "") opp opp
  let g := g0.applyTriggeredAbility caster .onEnterDestroyOppArtifactsEnchantmentsGainLife none
  life g == life g0 + 2

/- One life for each other creature the controller controls. The source and
opposing creatures are not counted. None gains nothing. -/
#guard
  let g0 := addPermanent afterDraw (creature "Source" ManaCost.empty #[] 2 2) caster caster
  let g0 := addPermanent g0 (creature "Ally" ManaCost.empty #[] 1 1) caster caster
  let g0 := addPermanent g0 (creature "Foe" ManaCost.empty #[] 1 1) opp opp
  let g := step g0 perOther (some (pid g0 "Source"))
  life g == life g0 + 1

#guard
  let g0 := addPermanent afterDraw (creature "Source" ManaCost.empty #[] 2 2) caster caster
  let g0 := addPermanent g0 (creature "Ally" ManaCost.empty #[] 1 1) caster caster
  let g := step g0 perOther
  life g == life g0 + 2

#guard
  let g0 := addPermanent afterDraw (creature "Source" ManaCost.empty #[] 2 2) caster caster
  let g := step g0 perOther (some (pid g0 "Source"))
  life g == life g0

#guard
  let g0 := addPermanent afterDraw (creature "Source" ManaCost.empty #[] 2 2) caster caster
  let g0 := addPermanent g0 (creature "Ally" ManaCost.empty #[] 1 1) caster caster
  let g0 := addPermanent g0 (creature "Foe" ManaCost.empty #[] 1 1) opp opp
  let g := g0.applyTriggeredAbility caster .onEnterOrAttackPlusOneEachOtherGainLife
    (some (pid g0 "Source"))
  life g == life g0 + 1 && counters g "Ally" == 1 && counters g "Source" == 0 &&
    counters g "Foe" == 0

#guard TriggeredAbility.resolutionPhrase (Effect.triggerGainLife 3) ==
  "you gain 3 life"

#guard TriggeredAbility.resolutionPhrase Effect.triggerDestroyOppArtifactsEnchantmentsGainLife ==
  "destroy all artifacts or enchantments an opponent controls. You gain life equal to the number of cards moved this way"

#guard TriggeredAbility.resolutionPhrase Effect.triggerPlusOneEachOtherGainLife ==
  "put a +1/+1 counter on each other creature you control. You gain life equal to the number of other creatures you control"

/- CR 702.15b: divided trigger damage from a lifelink source aggregates life gain
into a single `LifeEvent.gained` event across multiple recipients. -/
#guard
  let llSrc : CardDef :=
    creature "Divided Lifelinker" ManaCost.empty #[] 3 3 (keywords := #[Keyword.lifelink])
  let g0 := addPermanent (addPermanent afterDraw llSrc caster caster) bear opp opp
  let src := g0.battlefield.find? (·.name == "Divided Lifelinker") |>.get!
  let oppBear := g0.battlefield.find? (·.name == "Cave Bear") |>.get!
  let ab : TriggeredAbility := TriggeredAbility.mkTrigger .thisEnters (Effect.triggerDividedDamage 3 2)
  let startIdx := g0.events.size
  let g1 := g0.applyTriggeredAbility caster ab (some src.id)
    #[Target.player opp, Target.permanent oppBear.id] (dividedDamage := #[2, 1])
  let gains := (g1.events.extract startIdx g1.events.size).filter fun e =>
    match e.change with
    | .rules (.life (.gained _ _)) => true
    | _ => false
  gains.size == 1 && life g1 == life g0 + 3

end Mtg.Engine.GainLifeTests

/-! ## Consolidated from `LoseLife.lean` -/

/-!
# Unified life loss instructions (`Instruction.loseLife`)

How much life is lost is a `ValueExpr`; who loses it is a `PlayerExpr`.
You lose `n` life, target opponent, each opponent, one life per burden
counter on the source, and controller-of-objects selectors all evaluate
through `EvalExpr` and `Interpreter`.
-/

namespace Mtg.Engine.LoseLifeTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def lifeOf (g : Game) (p : PlayerId) : Int :=
  (g.player p).life

def step (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (spec : TargetSpec := .none) : Game :=
  g.applyTriggeredAbility caster
    (TriggeredAbility.mkTrigger .thisEnters { targets := spec, body })
    sourceId targets

def obj (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def anyObj (g : Game) (name : String) : GameObject :=
  match g.objects.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def pid (g : Game) (name : String) : ObjectId :=
  (obj g name).id

def handSize (g : Game) (p : PlayerId) : Nat :=
  (g.player p).hand.size

def ring : CardDef := artifact "Ring" ManaCost.empty ""

def perBurden : Instruction :=
  Instruction.loseLife (.counterCount (some .burden) .this) .you

def targetOpp (n : Nat) : Instruction :=
  Instruction.loseLifeFixed n (.target 0)

def eachOpp (n : Nat) : Instruction :=
  Instruction.loseLifeFixed n .opponents

/- The controller loses the printed amount. Losing none changes nothing. -/
#guard
  let g := step afterDraw (Instruction.loseLifeFixed 4 .you)
  lifeOf g caster == lifeOf afterDraw caster - 4 &&
    lifeOf g opp == lifeOf afterDraw opp &&
    logContains g "loses 4 life"

#guard
  let g := step afterDraw (Instruction.loseLifeFixed 0 .you)
  lifeOf g caster == lifeOf afterDraw caster && g.log == afterDraw.log

/- The announced opponent loses the printed amount. The controller does not.
A missing target, the controller, and a permanent lose nothing. -/
#guard
  let g0 := afterDraw
  let g := step g0 (targetOpp 3) (targets := #[Target.player opp]) (spec := .opponent)
  lifeOf g opp == lifeOf g0 opp - 3 && lifeOf g caster == lifeOf g0 caster &&
    logContains g "loses 3 life"

#guard
  let g := step afterDraw (targetOpp 3) (spec := .opponent)
  lifeOf g opp == lifeOf afterDraw opp && lifeOf g caster == lifeOf afterDraw caster

#guard
  let g := step afterDraw (targetOpp 3) (targets := #[Target.player caster]) (spec := .opponent)
  lifeOf g caster == lifeOf afterDraw caster && lifeOf g opp == lifeOf afterDraw opp

#guard
  let g0 := addPermanent afterDraw (creature "Bear" ManaCost.empty #[] 2 2) opp opp
  let g := step g0 (targetOpp 3) (targets := #[Target.permanent (pid g0 "Bear")]) (spec := .opponent)
  lifeOf g opp == lifeOf g0 opp && lifeOf g caster == lifeOf g0 caster

#guard
  let g0 := afterDraw
  let g := g0.applyTriggeredAbility caster .onYouSacrificeTokenOppLosesLife none
    #[Target.player opp]
  lifeOf g opp == lifeOf g0 opp - 1 && lifeOf g caster == lifeOf g0 caster

/- Each opponent loses the printed amount. The controller does not.
Losing none changes nothing. -/
#guard
  let g := step afterDraw (eachOpp 2)
  lifeOf g opp == lifeOf afterDraw opp - 2 &&
    lifeOf g caster == lifeOf afterDraw caster &&
    logContains g "loses 2 life"

#guard
  let g := step afterDraw (eachOpp 0)
  lifeOf g opp == lifeOf afterDraw opp && g.log == afterDraw.log

/- One life for each burden counter on the found source. -/
#guard
  let g0 := addPermanent afterDraw ring caster caster
  let g0 := g0.addCounters (obj g0 "Ring") .burden 4
  let g := step g0 perBurden (some (pid g0 "Ring"))
  lifeOf g caster == lifeOf g0 caster - 4 && lifeOf g opp == lifeOf g0 opp &&
    logContains g "loses 4 life"

#guard
  let g0 := addPermanent afterDraw ring caster caster
  let g := step g0 perBurden (some (pid g0 "Ring"))
  lifeOf g caster == lifeOf g0 caster && g.log == g0.log

#guard
  let g := step afterDraw perBurden
  lifeOf g caster == lifeOf afterDraw caster && g.log == afterDraw.log

#guard
  let g0 := addPermanent afterDraw ring caster caster
  let g0 := g0.addCounters (obj g0 "Ring") .burden 3
  let g := g0.applyTriggeredAbility caster .onYourUpkeepLoseLifePerBurden
    (some (pid g0 "Ring"))
  lifeOf g caster == lifeOf g0 caster - 3 && (obj g "Ring").status.burden == 3

/- Drain and draw-and-lose still run alongside the plan counter. -/
#guard
  let g0 := addPermanent afterDraw ring caster caster
  let g := g0.applyTriggeredAbility caster (.onVillainYouControlEntersDrainAndPlan 2)
    (some (pid g0 "Ring"))
  lifeOf g opp == lifeOf g0 opp - 2 && lifeOf g caster == lifeOf g0 caster + 2 &&
    (obj g "Ring").status.plan == 1

#guard
  let g0 := addPermanent afterDraw ring caster caster
  let before := handSize g0 caster
  let g := g0.applyTriggeredAbility caster .onCreatureCardsToGyDrawLoseLifeAndPlan
    (some (pid g0 "Ring"))
  handSize g caster == before + 1 && lifeOf g caster == lifeOf g0 caster - 1 &&
    lifeOf g opp == lifeOf g0 opp && (obj g "Ring").status.plan == 1

/- Burden life loss uses the same count for every player expression. -/
#guard
  let g0 := addPermanent afterDraw ring caster caster
  let g0 := g0.addCounters (obj g0 "Ring") .burden 5
  let crossed := step g0 (Instruction.loseLife (.counterCount (some .burden) .this) .opponents)
    (some (pid g0 "Ring"))
  let swapped := step g0 (Instruction.loseLife (.counterCount (some .burden) .this) (.target 0))
    (some (pid g0 "Ring")) (targets := #[Target.player opp]) (spec := .opponent)
  lifeOf crossed caster == lifeOf g0 caster && lifeOf crossed opp == lifeOf g0 opp - 5 &&
    lifeOf swapped caster == lifeOf g0 caster && lifeOf swapped opp == lifeOf g0 opp - 5

/- `PlayerExpr.controllerOf` resolves controllers of objects without duplicates. -/
#guard
  let g0 := addPermanent afterDraw (creature "Ogre" ManaCost.empty #[] 2 2) opp opp
  let g := step g0 (Instruction.loseLifeFixed 1 (.controllerOf .this)) (some (pid g0 "Ogre"))
  lifeOf g opp == lifeOf g0 opp - 1 && lifeOf g caster == lifeOf g0 caster

#guard
  let g0 := addPermanent afterDraw (creature "Mine" ManaCost.empty #[] 1 1) caster caster
  let g0 := addPermanent g0 (creature "Also" ManaCost.empty #[] 1 1) caster caster
  let g := step g0 (Instruction.loseLifeFixed 1
    (.controllerOf (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))))
  lifeOf g caster == lifeOf g0 caster - 1 && lifeOf g opp == lifeOf g0 opp

#guard
  let g0 := addPermanent afterDraw (creature "Mine" ManaCost.empty #[] 1 1) caster caster
  let g0 := addPermanent g0 (creature "Ogre" ManaCost.empty #[] 2 2) opp opp
  let g := step g0 (Instruction.loseLifeFixed 1
    (.controllerOf (.inZones .battlefield (.all #[.hasType .creature, .not (.hasSubtype (.literal .dragon))]))))
  lifeOf g caster == lifeOf g0 caster - 1 && lifeOf g opp == lifeOf g0 opp - 1

/- Printed notations stay intact. -/
#guard TriggeredAbility.toNotation .onYouSacrificeTokenOppLosesLife ==
  "Whenever you sacrifice a token, target opponent loses 1 life."
#guard TriggeredAbility.toNotation .onYourUpkeepLoseLifePerBurden ==
  "At the beginning of your upkeep, you lose the number of burden counters on this permanent life."
#guard TriggeredAbility.resolutionPhrase (Effect.triggerDrainAndPlan 2) ==
  "each opponent loses 2 life. You gain 2 life. Put a plan counter on this permanent"
#guard TriggeredAbility.resolutionPhrase Effect.triggerDrawLoseLifeAndPlan ==
  "draw a card. You lose 1 life. Put a plan counter on this permanent"

end Mtg.Engine.LoseLifeTests

/-! ## Consolidated from `Lose.lean` -/

/-!
# Unified lose-ability continuous effects (`loseKeywords` / `loseAllAbilities`)

The announced permanent, the source, the enchanted creature, and the target
while the source remains lose indestructible until end of turn. The announced
permanent loses all abilities while the source remains.
-/

namespace Mtg.Engine.LoseTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def loseIndestructibleInstr (obj : ObjectExpr) : Instruction :=
  .installEffect (.applyContinuous .untilEndOfTurn obj (.loseKeywords #[Keyword.indestructible]))

def loseAllWhileSourceInstr (obj : ObjectExpr) : Instruction :=
  Instruction.ifThen (.exists .this)
    (.installEffect (.applyContinuous (.whileInZone .this .battlefield) obj .loseAllAbilities))

def onCreature : TriggeredAbility :=
  TriggeredAbility.mkTrigger .thisEnters { targets := .creature, body := loseIndestructibleInstr (.target 0) }

def step (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (spec : TargetSpec := .creature) : Game :=
  g.applyTriggeredAbility caster
    (TriggeredAbility.mkTrigger .thisEnters { targets := spec, body })
    sourceId targets

def obj (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def anyObj (g : Game) (name : String) : GameObject :=
  match g.objects.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def pid (g : Game) (name : String) : ObjectId :=
  (obj g name).id

def attach (g : Game) (aura host : String) : Game :=
  let a := obj g aura
  g.record (GameEvent.attached g.turnNumber (g.snapshot a) (pid g host) (cause := .gameRule .staticAbility))

def titan : CardDef :=
  creature "Titan" ManaCost.empty #[] 4 4 (keywords := #[Keyword.indestructible])
def bear : CardDef := creature "Bear" ManaCost.empty #[] 2 2
def hawk : CardDef :=
  creature "Hawk" ManaCost.empty #[] 1 1 (keywords := #[Keyword.flying])
def land : CardDef := { name := "Field", types := #[.land] }
def grasp : CardDef := enchantment "Grasp" ManaCost.empty ""
def wasp : CardDef := creature "Wasp" ManaCost.empty #[] 1 1

def indestructible : Instruction :=
  loseIndestructibleInstr (.target 0)

def abilities : Instruction :=
  loseAllWhileSourceInstr (.target 0)

def flagged (g : Game) (name : String) : Bool :=
  g.untilEotLosesIndestructible (obj g name)

def lostFlag (g : Game) (name : String) : Bool :=
  flagged g name && !g.hasIndestructible (obj g name)

def kept (g : Game) (name : String) : Bool :=
  !flagged g name && g.hasIndestructible (obj g name)

def board : Game :=
  addPermanent (addPermanent afterDraw titan caster caster) bear opp opp

/- The announced creature loses indestructible until end of turn, whether
or not it had the keyword. A counter is lost the same way. A land, a
missing target, and a creature that has left lose nothing. -/
#guard
  let g := step board indestructible (targets := #[Target.permanent (pid board "Titan")])
  lostFlag g "Titan" && !flagged g "Bear"

#guard
  let g := step board indestructible (targets := #[Target.permanent (pid board "Bear")])
  g.untilEotLosesIndestructible (obj g "Bear") &&
    !g.hasIndestructible (obj g "Bear") && kept g "Titan"

#guard
  let marked :=
    let o := obj board "Bear"
    board.recordPutCounters o.id .indestructible 1
  marked.hasIndestructible (obj marked "Bear") &&
    lostFlag (step marked indestructible
      (targets := #[Target.permanent (pid marked "Bear")])) "Bear"

#guard
  let g := step board indestructible
  kept g "Titan"

#guard
  let g0 := addPermanent board land caster caster
  let g := step g0 indestructible (targets := #[Target.permanent (pid g0 "Field")])
  kept g "Titan" && !g.untilEotLosesIndestructible (obj g "Field")

#guard
  let g := step board indestructible (targets := #[Target.player opp])
  kept g "Titan"

#guard
  let id := pid board "Titan"
  let (g0, newId) := board.move id (.graveyard caster) none
  let g := step g0 indestructible (targets := #[Target.permanent newId])
  !g.untilEotLosesIndestructible (anyObj g "Titan")

/- The source loses indestructible. A missing source, and a source that
has left, lose nothing. -/
#guard
  let g := step board (loseIndestructibleInstr .this) (some (pid board "Titan")) (spec := .none)
  lostFlag g "Titan" && !flagged g "Bear"

#guard
  let g := step board (loseIndestructibleInstr .this) (spec := .none)
  kept g "Titan"

#guard
  let id := pid board "Titan"
  let (g0, newId) := board.move id (.graveyard caster) none
  let g := step g0 (loseIndestructibleInstr .this) (some newId) (spec := .none)
  !g.untilEotLosesIndestructible (anyObj g "Titan")

/- The enchanted creature loses indestructible. Nothing enchanted is silent. -/
#guard
  let g0 := attach (addPermanent board grasp caster caster) "Grasp" "Titan"
  let g := step g0 (loseIndestructibleInstr .attachedHost) (some (pid g0 "Grasp")) (spec := .none)
  lostFlag g "Titan"

#guard
  let g0 := addPermanent board grasp caster caster
  let g := step g0 (loseIndestructibleInstr .attachedHost) (some (pid g0 "Grasp")) (spec := .none)
  kept g "Titan" && g.log == g0.log

#guard
  let g0 := addPermanent board grasp caster caster
  let id := pid g0 "Grasp"
  let (g1, newId) := g0.move id (.graveyard caster) none
  let g := step g1 (loseIndestructibleInstr .attachedHost) (some newId) (spec := .none)
  kept g "Titan"

/- The target loses indestructible only while the source remains. -/
#guard
  let g := step board (Instruction.ifThen (.exists .this) indestructible)
    (some (pid board "Bear")) #[Target.permanent (pid board "Titan")]
  lostFlag g "Titan" && !flagged g "Bear"

#guard
  let id := pid board "Bear"
  let (g0, newId) := board.move id (.graveyard opp) none
  let g := step g0 (Instruction.ifThen (.exists .this) indestructible)
    (some newId) #[Target.permanent (pid g0 "Titan")]
  kept g "Titan" && g.log == g0.log

/- The announced permanent loses all abilities while the source remains.
It is not tapped by this step. A missing target or departed source leaves the creature able. -/
#guard
  let g0 := addPermanent (addPermanent afterDraw hawk caster caster) wasp caster caster
  let g := step g0 abilities (some (pid g0 "Wasp")) #[Target.permanent (pid g0 "Hawk")]
  !(obj g "Hawk").status.tapped && !g.hasFlying (obj g "Hawk") &&
    g.losesAbilitiesGrantedBy (obj g "Hawk") == #[pid g0 "Wasp"]

#guard
  let g0 := addPermanent (addPermanent afterDraw hawk caster caster) wasp caster caster
  let g := step g0 abilities (some (pid g0 "Wasp"))
  g.hasFlying (obj g "Hawk") &&
    (g.losesAbilitiesGrantedBy (obj g "Hawk")).isEmpty

#guard
  let g0 := addPermanent (addPermanent afterDraw hawk caster caster) wasp caster caster
  let waspId := pid g0 "Wasp"
  let (g1, _) := g0.move waspId (.graveyard caster) none
  let g := step g1 abilities (some waspId) #[Target.permanent (pid g1 "Hawk")]
  g.hasFlying (obj g "Hawk") &&
    (g.losesAbilitiesGrantedBy (obj g "Hawk")).isEmpty

/- Tap, then lose all abilities while source remains, is the printed enter ability.
The source leaving before it resolves still taps and leaves the abilities. -/
#guard
  let g0 := addPermanent (addPermanent afterDraw hawk caster caster) wasp caster caster
  let g := g0.applyTriggeredAbility caster (.onEnter Effect.enterTapLoseAbilitiesWhileSource)
    (some (pid g0 "Wasp")) #[Target.permanent (pid g0 "Hawk")]
  (obj g "Hawk").status.tapped && !g.hasFlying (obj g "Hawk") &&
    g.losesAbilitiesGrantedBy (obj g "Hawk") == #[pid g0 "Wasp"]

#guard
  let g0 := addPermanent (addPermanent afterDraw hawk caster caster) wasp caster caster
  let waspId := pid g0 "Wasp"
  let (g1, _) := g0.move waspId (.graveyard caster) none
  let g := g1.applyTriggeredAbility caster (.onEnter Effect.enterTapLoseAbilitiesWhileSource)
    (some waspId) #[Target.permanent (pid g1 "Hawk")]
  (obj g "Hawk").status.tapped && g.hasFlying (obj g "Hawk")

/- Printed phrases stay with the combination that produces them. -/
#guard TriggeredAbility.resolutionPhrase
    { targets := .creature, body := indestructible } ==
  "target creature loses indestructible until end of turn"
#guard TriggeredAbility.resolutionPhrase
    { body := loseIndestructibleInstr .this } ==
  "this permanent loses indestructible until end of turn"
#guard TriggeredAbility.resolutionPhrase
    { body := loseIndestructibleInstr .attachedHost } ==
  "enchanted creature loses indestructible until end of turn"
#guard TriggeredAbility.resolutionPhrase Effect.enterTapLoseAbilitiesWhileSource ==
  "tap up to one target creature. If there is this permanent, it loses all abilities for as long as this permanent remains on the battlefield"
#guard TriggeredAbility.toNotation onCreature ==
  "When this permanent enters, target creature loses indestructible until end of turn."
#guard TriggeredAbility.toNotation
    (TriggeredAbility.mkTrigger .thisEnters { body := loseIndestructibleInstr .this }) ==
  "When this permanent enters, this permanent loses indestructible until end of turn."
#guard TriggeredAbility.toNotation (.onEnterAttachThen (fun o => .installEffect (.applyContinuous .untilEndOfTurn o (.loseKeywords #[Keyword.indestructible])))) ==
  "When this permanent enters, attach this permanent to target creature you control. If there is this permanent, it loses indestructible until end of turn."
#guard TriggeredAbility.toNotation (.onEnter Effect.enterTapLoseAbilitiesWhileSource) ==
  "When this permanent enters, tap up to one target creature. If there is this permanent, it loses all abilities for as long as this permanent remains on the battlefield."

end Mtg.Engine.LoseTests

/-! ## Consolidated from `Pay.lean` -/

/-!
# Unified optional cost payments (`Instruction.optional` + `CostSpec`)

Paying mana, sacrificing permanents, discarding cards, and disjunctive costs
execute through `Instruction.optional` + `CostSpec`. Declining skips the
follow-up; paying executes it (and binds sacrificed/discarded objects when
`CostSpec.bindVar?` is set).
-/

namespace Mtg.Engine.PayTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def step (g : Game) (e : Effect) (sourceId : Option ObjectId := none) : Game :=
  g.applyTriggeredAbility caster (TriggeredAbility.mkTrigger .thisEnters e) sourceId #[]

def stepBody (g : Game) (body : Instruction) (sourceId : Option ObjectId := none) : Game :=
  step g { body } sourceId

def bear : CardDef := creature "Bear" ManaCost.empty #[] 2 2
def ox : CardDef := creature "Ox" ManaCost.empty #[] 3 3
def relic : CardDef := artifact "Relic" ManaCost.empty ""
def relicTwo : CardDef := artifact "Relic Two" ManaCost.empty ""
def oppRelic : CardDef := artifact "Opp Relic" ManaCost.empty ""
def wolf : CardDef := creature "Wolf" ManaCost.empty #[] 1 1
def field : CardDef := land "Field" ""
def plains : CardDef := land "Plains" "" (subtypes := #[.plains])

def pid (g : Game) (name : String) : ObjectId :=
  match g.battlefield.find? (·.name == name) with
  | some o => o.id
  | none => panic! s!"missing {name}"

def counters (g : Game) (name : String) : Nat :=
  match g.battlefield.find? (·.name == name) with
  | some o => o.status.plusOnePlusOne
  | none => panic! s!"missing {name}"

def handSize (g : Game) (p : PlayerId) : Nat :=
  (g.player p).hand.size

def onBoard (g : Game) (name : String) : Bool :=
  g.battlefield.any (·.name == name)

def buried (g : Game) (name : String) : Bool :=
  g.objects.any (fun o =>
    o.name == name &&
      match o.zone with
      | .graveyard _ => true
      | _ => false)

def inHand (g : Game) (p : PlayerId) (name : String) : Bool :=
  (g.player p).hand.any (fun id => (g.findObject? id).any (·.name == name))

def putInGraveyard (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.graveyard p)

def putInHand (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.hand p)

def namedIn (g : Game) (ids : Array ObjectId) (name : String) : ObjectId :=
  match ids.find? (fun id => (g.findObject? id).any (·.name == name)) with
  | some id => id
  | none => panic! s!"missing {name}"

def withMana (g : Game) : Game :=
  ((g.addMana caster (.colored .green) 2).addMana caster (.colored .blue) 1).addMana caster .colorless 1

def emptyHand (g : Game) : Game :=
  Mtg.Engine.Tests.emptyHand g caster

def payDraw : Effect := Effect.triggerMayPayGenericDraw 1
def payPlusOne : Effect := Effect.triggerMayPayGenericDraw 2 (plusOneOnSource := true)
def payReturn : Effect := Effect.triggerPayReturnFromGy
def sacPower : Effect := Effect.triggerAttackSacPlusOneEqualPower
def sacTreasure : Effect := Effect.triggerMaySacDrawTreasure
def sacOrDiscard : Effect := Effect.triggerMaySacArtifactOrDiscardDraw
def sacDestroy : Effect := Effect.enterMaySacAnotherThenDestroyOppNonland
def sacDamage : Effect := Effect.enterMaySacOrDiscardNonlandThenDamage

def sacTwoArtifacts : Instruction :=
  Instruction.may .you (some (CostSpec.ofItem (.sacrifice (.exact 2) (.filter (.hasType .artifact)))))
    (Instruction.drawFixed 1)

def discardTwo : Instruction :=
  Instruction.may .you (some (CostSpec.ofItem (.discard (.exact 2) .hand)))
    (Instruction.drawFixed 1)

/- Printed phrases stay the sentences those payments used. -/
#guard TriggeredAbility.resolutionPhrase payDraw == "you may pay {1}. If you do, draw a card"
#guard TriggeredAbility.resolutionPhrase payPlusOne ==
  "you may pay {2}. If you do, put a +1/+1 counter on this permanent; draw a card"
#guard TriggeredAbility.resolutionPhrase sacPower ==
  "you may sacrifice another creature. If you do, put the total power of creatures affected this way +1/+1 counters on this permanent"
#guard TriggeredAbility.resolutionPhrase sacTreasure ==
  "you may sacrifice another creature or artifact. If you do, draw a card; create a Treasure token"
#guard TriggeredAbility.resolutionPhrase sacDestroy ==
  "you may sacrifice another creature. When you do, destroy target nonland permanent an opponent controls"
#guard TriggeredAbility.resolutionPhrase sacDamage ==
  "you may sacrifice an artifact or discard a nonland card. When you do, this permanent deals 2 damage to any target"

/- `{1}` offers a generic payment. Declining skips the draw. Paying draws. -/
#guard
  let g0 := step (withMana afterDraw) payDraw
  let before := handSize g0 caster
  let declined := mustApply g0 caster .decline
  let paid := mustApply g0 caster .payGeneric
  g0.pending != .none &&
    handSize declined caster == before && declined.pending == .none &&
    handSize paid caster == before + 1 && paid.pending == .none

/- `{2}` puts a +1/+1 counter on the source and draws. -/
#guard
  let g0 := addPermanent (withMana afterDraw) bear caster caster
  let offered := step g0 payPlusOne (some (pid g0 "Bear"))
  let before := handSize offered caster
  let paid := mustApply offered caster .payGeneric
  offered.pending != .none &&
    counters paid "Bear" == 1 && handSize paid caster == before + 1

/- `{1}{G}{U}` returns the source from its owner's graveyard. -/
#guard
  let g0 := putInGraveyard (withMana afterDraw) bear caster
  let id := namedIn g0 (g0.player caster).graveyard "Bear"
  let offered := step g0 payReturn (some id)
  let paid := mustApply offered caster .accept
  offered.pending != .none && inHand paid caster "Bear" && !buried paid "Bear"

/- Sacrificing another creature binds its power into +1/+1 counters on the source.
No other creature skips; declining sacrifices nothing. -/
#guard
  let g0 := addPermanent afterDraw bear caster caster
  let g := step g0 sacPower (some (pid g0 "Bear"))
  g.pending == .none && counters g "Bear" == 0

#guard
  let g0 := addPermanent (addPermanent afterDraw bear caster caster) ox caster caster
  let offered := step g0 sacPower (some (pid g0 "Bear"))
  let declined := mustApply offered caster .decline
  let paid := mustApply offered caster (.choosePermanents #[pid g0 "Ox"])
  counters declined "Bear" == 0 && onBoard declined "Ox" &&
    counters paid "Bear" == 3 && buried paid "Ox" && !onBoard paid "Ox"

/- Sacrificing another creature or artifact draws and creates a Treasure. -/
#guard
  let g0 := addPermanent afterDraw bear caster caster
  let g := step g0 sacTreasure (some (pid g0 "Bear"))
  g.pending == .none && !onBoard g "Treasure"

#guard
  let g0 := addPermanent (addPermanent afterDraw bear caster caster) relic caster caster
  let before := handSize g0 caster
  let g := mustApply (step g0 sacTreasure (some (pid g0 "Bear"))) caster
    (.choosePermanents #[pid g0 "Relic"])
  handSize g caster == before + 1 && buried g "Relic" && onBoard g "Treasure"

/- Sacrificing an artifact or discarding a card draws; declining draws nothing. -/
#guard
  let g0 := step afterDraw sacOrDiscard
  let before := handSize g0 caster
  let declined := mustApply g0 caster .decline
  let id := (g0.player caster).hand.back!
  let gy := (g0.player caster).graveyard.size
  let discarded := mustApply g0 caster (.discard id)
  handSize declined caster == before && declined.pending == .none &&
    handSize discarded caster == before && (discarded.player caster).graveyard.size == gy + 1

#guard
  let g0 := addPermanent afterDraw relic caster caster
  let before := handSize g0 caster
  let g := mustApply (step g0 sacOrDiscard (some (pid g0 "Relic"))) caster
    (.sacrifice (pid g0 "Relic"))
  handSize g caster == before + 1 && buried g "Relic"

/- Sacrificing another creature queues the destroy reflexive. -/
#guard
  let g0 := addPermanent afterDraw bear caster caster
  let g := step g0 sacDestroy (some (pid g0 "Bear"))
  g.pending == .none && g.stack.isEmpty

#guard
  let g0 := addPermanent (addPermanent (addPermanent afterDraw bear caster caster) ox caster caster) oppRelic opp opp
  let offered := step g0 sacDestroy (some (pid g0 "Bear"))
  let declined := mustApply offered caster .decline
  let paid := mustApply offered caster (.choosePermanents #[pid g0 "Ox"])
  declined.stack.isEmpty && onBoard declined "Ox" && onBoard declined "Opp Relic" &&
    buried paid "Ox" && logContains paid "reflexive"

/- Sacrificing an artifact or discarding a nonland queues the damage reflexive. -/
#guard
  let g0 := emptyHand (addPermanent afterDraw bear caster caster)
  let g := step g0 sacDamage (some (pid g0 "Bear"))
  g.pending == .none && g.stack.isEmpty

#guard
  let g0 := addPermanent (addPermanent afterDraw bear caster caster) relic caster caster
  let g := mustApply (step g0 sacDamage (some (pid g0 "Bear"))) caster
    (.choosePermanents #[pid g0 "Relic"])
  buried g "Relic" && logContains g "reflexive"

/- Sacrificing two artifacts: one artifact cannot pay; two artifacts can pay and draw. -/
#guard
  let g0 := addPermanent afterDraw relic caster caster
  let g := stepBody g0 sacTwoArtifacts (some (pid g0 "Relic"))
  g.pending == .none && onBoard g "Relic"

#guard
  let g0 := addPermanent (addPermanent afterDraw relic caster caster) relicTwo caster caster
  let before := handSize g0 caster
  let offered := stepBody g0 sacTwoArtifacts (some (pid g0 "Relic"))
  let declined := mustApply offered caster .decline
  let paid := mustApply offered caster (.choosePermanents #[pid g0 "Relic", pid g0 "Relic Two"])
  handSize declined caster == before && onBoard declined "Relic" && onBoard declined "Relic Two" &&
    handSize paid caster == before + 1 && buried paid "Relic" && buried paid "Relic Two"

/- Discarding two cards: one card cannot pay; two cards can pay and draw. -/
#guard
  let g0 := putInHand (emptyHand afterDraw) bear caster
  let before := handSize g0 caster
  let g := stepBody g0 discardTwo
  g.pending == .none && handSize g caster == before

#guard
  let g0 := putInHand (putInHand (emptyHand afterDraw) bear caster) ox caster
  let bearId := namedIn g0 (g0.player caster).hand "Bear"
  let oxId := namedIn g0 (g0.player caster).hand "Ox"
  let offered := stepBody g0 discardTwo
  let declined := mustApply offered caster .decline
  let paid := mustApply offered caster (.choosePermanents #[bearId, oxId])
  inHand declined caster "Bear" && inHand declined caster "Ox" && handSize declined caster == 2 &&
    buried paid "Bear" && buried paid "Ox" && handSize paid caster == 1

end Mtg.Engine.PayTests

/-! ## Consolidated from `Cant.lean` -/

/-!
# Unified continuous restrictions (`cantBeBlocked` / `cantBecomeUntapped`)

The announced permanent, the source, the enchanted creature, and the target
while the source remains can't be blocked this turn. The announced permanent
can't become untapped for as long as you control the source.
-/

namespace Mtg.Engine.CantTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def cantBeBlockedInstr (obj : ObjectExpr) : Instruction :=
  .installEffect (.applyContinuous .untilEndOfTurn obj (.applyRule (.combat (.cantBeBlocked .self))))

def cantUntapWhileControlInstr (obj : ObjectExpr) : Instruction :=
  .installEffect (.applyContinuous (.whileInZone .this .battlefield) obj
    (.applyRule (.game (.cantBecomeUntapped .self))))

def onCreature : TriggeredAbility :=
  TriggeredAbility.mkTrigger .thisEnters { targets := .creature, body := cantBeBlockedInstr (.target 0) }

def spider : TriggeredAbility :=
  .onEnter Effect.enterTapOppCantUntapWhileControl

def step (g : Game) (body : Instruction)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (spec : TargetSpec := .creature) : Game :=
  g.applyTriggeredAbility caster
    (TriggeredAbility.mkTrigger .thisEnters { targets := spec, body })
    sourceId targets

def obj (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def anyObj (g : Game) (name : String) : GameObject :=
  match g.objects.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def pid (g : Game) (name : String) : ObjectId :=
  (obj g name).id

def attach (g : Game) (aura host : String) : Game :=
  let a := obj g aura
  g.record (GameEvent.attached g.turnNumber (g.snapshot a) (pid g host) (cause := .gameRule .staticAbility))

def titan : CardDef := creature "Titan" ManaCost.empty #[] 4 4
def bear : CardDef := creature "Bear" ManaCost.empty #[] 2 2
def land : CardDef := { name := "Field", types := #[.land] }
def grasp : CardDef := enchantment "Grasp" ManaCost.empty ""

def unblockable : Instruction :=
  cantBeBlockedInstr (.target 0)

def frozen : Instruction :=
  cantUntapWhileControlInstr (.target 0)

def tapThenFrozen : Instruction :=
  Effect.enterTapOppCantUntapWhileControl.body

def blocked (g : Game) (name : String) : Bool :=
  g.hasCantBeBlocked (obj g name)

def grantedBy (g : Game) (name : String) : Array ObjectId :=
  g.cantUntapGrantedBy (obj g name)

def board : Game :=
  addPermanent (addPermanent afterDraw titan caster caster) bear opp opp

/- The announced creature can't be blocked this turn. An opponent's
creature can too. A land, a player, a missing target, and a creature that
has left are not affected. -/
#guard
  let g := step board unblockable (targets := #[Target.permanent (pid board "Titan")])
  blocked g "Titan" && !blocked g "Bear"

#guard
  let g := step board unblockable (targets := #[Target.permanent (pid board "Bear")])
  blocked g "Bear" && !blocked g "Titan"

#guard
  let g := step board unblockable
  !blocked g "Titan"

#guard
  let g0 := addPermanent board land caster caster
  let g := step g0 unblockable (targets := #[Target.permanent (pid g0 "Field")])
  !blocked g "Titan" && !g.hasCantBeBlocked (obj g "Field")

#guard
  let g := step board unblockable (targets := #[Target.player opp])
  !blocked g "Titan"

#guard
  let id := pid board "Titan"
  let (g0, newId) := board.move id (.graveyard caster) none
  let g := step g0 unblockable (targets := #[Target.permanent newId])
  !g.hasCantBeBlocked (anyObj g "Titan")

/- The source can't be blocked. A missing source, and a source that has
left, are not affected. -/
#guard
  let g := step board (cantBeBlockedInstr .this) (some (pid board "Titan")) (spec := .none)
  blocked g "Titan" && !blocked g "Bear"

#guard
  let g := step board (cantBeBlockedInstr .this) (spec := .none)
  !blocked g "Titan"

#guard
  let id := pid board "Titan"
  let (g0, newId) := board.move id (.graveyard caster) none
  let g := step g0 (cantBeBlockedInstr .this) (some newId) (spec := .none)
  !g.hasCantBeBlocked (anyObj g "Titan")

/- The enchanted creature can't be blocked. Nothing enchanted is silent. -/
#guard
  let g0 := attach (addPermanent board grasp caster caster) "Grasp" "Titan"
  let g := step g0 (cantBeBlockedInstr .attachedHost) (some (pid g0 "Grasp")) (spec := .none)
  blocked g "Titan"

#guard
  let g0 := addPermanent board grasp caster caster
  let g := step g0 (cantBeBlockedInstr .attachedHost) (some (pid g0 "Grasp")) (spec := .none)
  !blocked g "Titan" && g.log == g0.log

#guard
  let g0 := addPermanent board grasp caster caster
  let id := pid g0 "Grasp"
  let (g1, newId) := g0.move id (.graveyard caster) none
  let g := step g1 (cantBeBlockedInstr .attachedHost) (some newId) (spec := .none)
  !blocked g "Titan"

/- The target can't be blocked only while the source remains.
A source that has left is silent. -/
def whileSourceUnblockable : Instruction :=
  Instruction.ifThen (.exists .this) unblockable

#guard
  let g := step board whileSourceUnblockable
    (some (pid board "Bear")) #[Target.permanent (pid board "Titan")]
  blocked g "Titan" && !blocked g "Bear"

#guard
  let id := pid board "Bear"
  let (g0, newId) := board.move id (.graveyard opp) none
  let g := step g0 whileSourceUnblockable
    (some newId) #[Target.permanent (pid g0 "Titan")]
  !blocked g "Titan" && g.log == g0.log

/- The announced opponent's creature can't become untapped while the
source remains on the battlefield. This step does not tap it. A creature
you control, a land, a player, a missing target, and a creature that has
left are left alone. -/
#guard
  let g := step board frozen (some (pid board "Titan"))
    #[Target.permanent (pid board "Bear")] (spec := .oppCreature)
  !(obj g "Bear").status.tapped && grantedBy g "Bear" == #[pid board "Titan"] &&
    g.hostCantBecomeUntapped (obj g "Bear") && grantedBy g "Titan" == #[]

#guard
  let g := step board frozen (some (pid board "Titan"))
    #[Target.permanent (pid board "Titan")] (spec := .oppCreature)
  grantedBy g "Titan" == #[] && grantedBy g "Bear" == #[]

#guard
  let g0 := addPermanent board land opp opp
  let g := step g0 frozen (some (pid g0 "Titan"))
    #[Target.permanent (pid g0 "Field")] (spec := .oppCreature)
  grantedBy g "Bear" == #[] &&
    g.cantUntapGrantedBy (obj g "Field") == #[]

#guard
  let g := step board frozen (some (pid board "Titan"))
    #[Target.player opp] (spec := .oppCreature)
  grantedBy g "Bear" == #[]

#guard
  let g := step board frozen (targets := #[Target.permanent (pid board "Bear")])
    (spec := .oppCreature)
  grantedBy g "Bear" == #[] && !g.hostCantBecomeUntapped (obj g "Bear")

#guard
  let id := pid board "Bear"
  let (g0, newId) := board.move id (.graveyard opp) none
  let g := step g0 frozen (some (pid g0 "Titan"))
    #[Target.permanent newId] (spec := .oppCreature)
  g.cantUntapGrantedBy (anyObj g "Bear") == #[]

/- CR 611.2b: if the source has already left before the effect would first be
created, a `.whileOnBattlefield` continuous effect does not start at all. -/
#guard
  let id := pid board "Titan"
  let (g0, newId) := board.move id (.graveyard caster) none
  let g := step g0 frozen (some newId) #[Target.permanent (pid g0 "Bear")]
    (spec := .oppCreature)
  g.cantUntapGrantedBy (obj g "Bear") == #[] &&
    !g.hostCantBecomeUntapped (obj g "Bear")

/- Moving the source off the battlefield ends the restriction. -/
#guard
  let g0 := step board frozen (some (pid board "Titan"))
    #[Target.permanent (pid board "Bear")] (spec := .oppCreature)
  let (g, _) := g0.move (pid g0 "Titan") (.graveyard caster) none
  g.cantUntapGrantedBy (obj g "Bear") == #[] &&
    !g.hostCantBecomeUntapped (obj g "Bear")

/- Tap, then that restriction, is the printed enter ability. -/
#guard
  let g := board.applyTriggeredAbility caster spider (some (pid board "Titan"))
    #[Target.permanent (pid board "Bear")]
  (obj g "Bear").status.tapped && grantedBy g "Bear" == #[pid board "Titan"] &&
    g.hostCantBecomeUntapped (obj g "Bear") && !blocked g "Bear"

#guard
  let g := board.applyTriggeredAbility caster spider (some (pid board "Titan"))
    #[Target.permanent (pid board "Titan")]
  !(obj g "Titan").status.tapped && grantedBy g "Titan" == #[]

/- Printed phrases stay with the combination that produces them. -/
#guard spider.effect.body == tapThenFrozen
#guard TriggeredAbility.resolutionPhrase
    { targets := .creature, body := unblockable } ==
  "target creature can't be blocked this turn"
#guard TriggeredAbility.resolutionPhrase
    { body := cantBeBlockedInstr .this } ==
  "this permanent can't be blocked this turn"
#guard TriggeredAbility.resolutionPhrase
    { body := cantBeBlockedInstr .attachedHost } ==
  "enchanted creature can't be blocked this turn"
#guard TriggeredAbility.resolutionPhrase
    { targets := .oppCreature, body := tapThenFrozen } ==
  "tap target creature an opponent controls. It can't become untapped for as long as this permanent remains on the battlefield"
#guard TriggeredAbility.toNotation onCreature ==
  "When this permanent enters, target creature can't be blocked this turn."
#guard TriggeredAbility.toNotation
    (TriggeredAbility.mkTrigger .thisEnters { body := cantBeBlockedInstr .this }) ==
  "When this permanent enters, this permanent can't be blocked this turn."
#guard TriggeredAbility.toNotation (.onEnterAttachThen Instruction.cantBeBlocked) ==
  "When this permanent enters, attach this permanent to target creature you control. If there is this permanent, it can't be blocked this turn."
#guard TriggeredAbility.toNotation spider ==
  "When this permanent enters, tap target creature an opponent controls. It can't become untapped for as long as this permanent remains on the battlefield."

/- A hand-zone object expression changes nothing on battlefield creatures. -/
#guard
  let g := step board (cantBeBlockedInstr (.inZones (.handOf .you) .anyObject))
    (some (pid board "Titan")) (spec := .none)
  !blocked g "Titan"

end Mtg.Engine.CantTests

/-! ## Consolidated from `Modes.lean` -/

/-!
# Unified modal triggers (`Instruction.chooseModes`)

Alliance chooses one unused mode this turn. Gollum chooses one unused mode
for the source's lifetime. Chosen up-to-X modes resolve in printed order.
-/

namespace Mtg.Engine.ModeTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opponent : PlayerId := ⟨1⟩

def ally : CardDef :=
  creature "Test Ally" (ManaCost.ofGeneric 1) #[.elf] 1 1

def allyOf (g : Game) : GameObject :=
  match g.battlefield.find? (·.name == "Test Ally") with
  | some o => o
  | none => panic! "missing Test Ally"

def handSize (g : Game) (p : PlayerId) : Nat :=
  (g.player p).hand.size

def modeStep (g : Game) (ab : TriggeredAbility)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[]) : Game :=
  g.applyTriggeredAbility caster ab sourceId targets

def withModes (modes : Array Nat) : Game :=
  let g := addPermanent afterDraw ally caster caster
  let src := allyOf g
  modes.foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber src.id m (lifetime := true))) g

def allianceModes : TriggeredAbility :=
  .onAnotherCreatureYouControlEntersAlliance

def gollumModes : TriggeredAbility :=
  .onOpponentCastsChosenParityModes

def upToXModes : TriggeredAbility :=
  .onEnter Effect.enterChooseUpToXModes

/- The printed modal abilities carry unified `Instruction.chooseModes` bodies and preserve their phrases. -/
#guard TriggeredAbility.onAnotherCreatureYouControlEntersAlliance.isModal
#guard TriggeredAbility.onOpponentCastsChosenParityModes.isModal
#guard (TriggeredAbility.onEnter Effect.enterChooseUpToXModes).isModal
#guard (TriggeredAbility.onStep Effect.stepHydeChoose).isModal

#guard (toString allianceModes).contains
  "choose one that hasn't been chosen this turn — • Add {G}{G}{G}. • Put a +1/+1 counter on each creature you control. • Scry 2. Draw a card."
#guard (toString gollumModes).contains
  "choose one that hasn't been chosen — • Put a +1/+1 counter on this permanent. • Each opponent loses 2 life. You gain 2 life. • Draw a card."
#guard (toString upToXModes).contains "choose up to X"
#guard (toString (TriggeredAbility.onStep Effect.stepHydeChoose)).contains
  "Put a +1/+1 counter on this permanent."

/- Alliance offers the modes still unused this turn. All three chosen
removes the ability. A missing source does the same. -/
#guard
  let g0 := addPermanent afterDraw ally caster caster
  let src := allyOf g0
  let g := modeStep g0 (allianceModes) (some src.id)
  match g.pending with
  | .resolutionChoice p (.chooseOption (.mode (.interp ..) available _)) =>
    p == caster && available == #[0, 1, 2]
  | _ => false

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let src := allyOf g0
  let g0 := #[0, 1, 2].foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber src.id m)) g0
  let g := modeStep g0 (allianceModes)
    (some (allyOf g0).id)
  g.pending == .none && logContains g "all three modes have been chosen" &&
    (g.player caster).manaPool.green == 0

#guard
  let g := modeStep afterDraw (allianceModes)
  g.pending == .none && logContains g "removed from the stack with no effect"

/- Adding mana, counters on each creature, and scry-then-draw are the
three Alliance modes. The source remembers the choice. -/
#guard
  let g0 := addPermanent afterDraw ally caster caster
  let g := modeStep g0 (allianceModes)
    (some (allyOf g0).id)
  let g := mustApply g caster (.chooseMode 0)
  (g.player caster).manaPool.green == 3 &&
    g.modesChosenThisTurn (allyOf g).id == #[0] &&
    logContains g "adds mana"

#guard
  let g0 := addPermanent (addPermanent afterDraw ally caster caster) ally caster caster
  let g := modeStep g0 (allianceModes)
    (some (allyOf g0).id)
  let g := mustApply g caster (.chooseMode 1)
  (g.battlefield.filter g.isCreature).all (·.status.plusOnePlusOne == 1) &&
    g.modesChosenThisTurn (allyOf g).id == #[1]

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let before := handSize g0 caster
  let g := modeStep g0 (allianceModes)
    (some (allyOf g0).id)
  let g := mustApply g caster (.chooseMode 2)
  let g := applyIdle g
  match g.pending with
  | .scry .. => false
  | _ =>
    handSize g caster == before + 1 &&
      g.modesChosenThisTurn (allyOf g).id == #[2]

/- Gollum offers one unused mode. The choice lasts for the source's
lifetime, and spending every mode leaves the source on the battlefield. -/
#guard
  let g0 := addPermanent afterDraw ally caster caster
  let src := allyOf g0
  let g := modeStep g0 (gollumModes) (some src.id)
  match g.pending with
  | .resolutionChoice p (.chooseOption (.mode (.interp ..) available _)) =>
    p == caster && available == #[0, 1, 2]
  | _ => false

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let g := modeStep g0 (gollumModes) (some (allyOf g0).id)
  let g := mustApply g caster (.chooseMode 0)
  (allyOf g).status.plusOnePlusOne == 1 &&
    g.modesChosenEver (allyOf g).id == #[0]

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let g := modeStep g0 (gollumModes) (some (allyOf g0).id)
  let g := mustApply g caster (.chooseMode 1)
  (g.player opponent).life == 18 && (g.player caster).life == 22 &&
    g.modesChosenEver (allyOf g).id == #[1]

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let before := handSize g0 caster
  let g := modeStep g0 (gollumModes) (some (allyOf g0).id)
  let g := mustApply g caster (.chooseMode 2)
  handSize g caster == before + 1 && g.modesChosenEver (allyOf g).id == #[2]

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let src := allyOf g0
  let g0 := #[0, 1, 2].foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber src.id m (lifetime := true))) g0
  let g := modeStep g0 (gollumModes) (some (allyOf g0).id)
  g.battlefield.any (·.name == "Test Ally") && g.pending == .none &&
    logContains g "all three modes have been chosen"

/- Chosen up-to-X modes run in printed order. Destroying the token first
means the sacrifice mode finds it already gone. -/
#guard
  let g0 := withModes #[0]
  let before := handSize g0 caster
  let g := modeStep g0 (upToXModes) (some (allyOf g0).id)
  handSize g caster == before + 1 &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects { action := .discardChain .., .. }) => p == caster
    | _ => false

#guard
  let g0 := withModes #[1]
  let g := modeStep g0 (upToXModes) (some (allyOf g0).id) #[Target.player opponent]
  (g.player opponent).life == 18 && (g.player caster).life == 20

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let (g0, tok) := g0.createToken caster Game.soldier11whiteToken
  let src := allyOf g0
  let g0 := #[2, 3].foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber src.id m (lifetime := true))) g0
  let g := modeStep g0 (upToXModes) (some src.id) #[Target.permanent tok.id]
  !g.battlefield.any (fun o => o.id == tok.id) &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      p == caster && spec.candidates == #[src.id] && !spec.candidates.contains tok.id
    | _ => false

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let (g0, tok) := g0.createToken caster Game.soldier11whiteToken
  let g := modeStep g0 (upToXModes) (some (allyOf g0).id) #[Target.permanent tok.id]
  g.battlefield.any (fun o => o.id == tok.id) &&
    g.pending == .none

/- The named abilities resolve through the same constructor. -/
#guard
  let g0 := addPermanent afterDraw ally caster caster
  let g := g0.applyTriggeredAbility caster
    .onAnotherCreatureYouControlEntersAlliance (some (allyOf g0).id)
  match g.pending with
  | .resolutionChoice _ (.chooseOption (.mode (.interp ..) available _)) => available == #[0, 1, 2]
  | _ => false

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let g := g0.applyTriggeredAbility caster .onOpponentCastsChosenParityModes
    (some (allyOf g0).id)
  match g.pending with
  | .resolutionChoice _ (.chooseOption (.mode (.interp ..) available _)) => available == #[0, 1, 2]
  | _ => false

#guard
  let g0 := addPermanent afterDraw ally caster caster
  let (g0, tok) := g0.createToken caster Game.soldier11whiteToken
  let src := allyOf g0
  let g0 := #[2, 3].foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber src.id m (lifetime := true))) g0
  let g := g0.applyTriggeredAbility caster (.onEnter Effect.enterChooseUpToXModes)
    (some src.id) #[Target.permanent tok.id]
  !g.battlefield.any (fun o => o.id == tok.id) &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects spec) =>
      p == caster && spec.candidates == #[src.id] && !spec.candidates.contains tok.id
    | _ => false

end Mtg.Engine.ModeTests

/-! ## Consolidated from `Chapter.lean` -/

/-!
# Saga chapters as unified `Instruction` `Effect`s (CR 715.2)

Each Saga chapter ability carries a unified `Instruction` body executed
directly by `Game/Interpreter.lean`.
-/

namespace Mtg.Engine.ChapterTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def step (g : Game) (e : Effect) (sourceId : Option ObjectId := none)
    (targets : Array Target := #[]) : Game :=
  g.applyTriggeredAbility caster (TriggeredAbility.sagaChapter 1 e) sourceId targets

def obj (g : Game) (name : String) : GameObject :=
  match g.objects.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def pid (g : Game) (name : String) : ObjectId :=
  (obj g name).id

def onBoard (g : Game) (name : String) : Bool :=
  match g.objects.find? (·.name == name) with
  | some o => o.isOnBattlefield
  | none => false

def saga : CardDef := enchantment "Saga" ManaCost.empty ""
def relic : CardDef := artifact "Relic" (ManaCost.ofGeneric 4) ""
def bear : CardDef := creature "Bear" ManaCost.empty #[] 2 2
def elf : CardDef := creature "Elf" ManaCost.empty #[.elf] 1 1
def villain : CardDef := creature "Villain" ManaCost.empty #[.villain] 2 2
def lost : CardDef := creature "Lost" ManaCost.empty #[] 1 1
def bolt : CardDef := { name := "Bolt", types := #[.instant] }

def withSaga : Game := addPermanent afterDraw saga caster caster

/- Every chapter effect smart constructor carries a non-noop unified `Instruction`. -/

#guard (Effect.chapterDealDamageToOppCreature 6).targets == .oppCreature
#guard Effect.chapterPlusOneUpToOne.allowsZeroTargets
#guard Effect.chapterBlinkUntilEndStep.allowsZeroTargets
#guard !Effect.chapterDestroyOppArtifact.allowsZeroTargets

#guard toString (TriggeredAbility.sagaChapter 1 Effect.chapterRecruit) ==
  "When a lore counter is put on this Saga, draw a card. Discard a card. If there is those objects matching nonland permanent, create a 1/1 white Human Soldier creature token."
#guard toString (TriggeredAbility.sagaChapter 1 (Effect.chapterDraw 1)) ==
  "When a lore counter is put on this Saga, draw a card."

/- Drawing, adding mana, and recruiting go through those constructors. -/
#guard
  let before := (afterDraw.player caster).hand.size
  let g := step afterDraw (Effect.chapterDraw 1)
  (g.player caster).hand.size == before + 1 && logContains g "draws"

#guard
  let g := step afterDraw (Effect.chapterAddMana (.colored .red))
  (g.player caster).manaPool.get (.colored .red) == 1 &&
    logContains g "adds mana"

#guard
  let g := step afterDraw Effect.chapterRecruit
  (g.player caster).hand.size == (afterDraw.player caster).hand.size + 1 &&
    match g.pending with
    | .resolutionChoice p (.chooseObjects { action := .discardChain .., .. }) => p == caster
    | _ => false

/- The announced opposing artifact is destroyed. Yours stays. -/
#guard
  let g0 := addPermanent (addPermanent withSaga relic opp opp)
    (artifact "Mine" ManaCost.empty "") caster caster
  let g := step g0 Effect.chapterDestroyOppArtifact
    (targets := #[Target.permanent (pid g0 "Relic")])
  !onBoard g "Relic" && onBoard g "Mine"

/- Damage to the announced creature an opponent controls. -/
#guard
  let g0 := addPermanent withSaga bear opp opp
  let g := step g0 (Effect.chapterDealDamageToOppCreature 3)
    (targets := #[Target.permanent (pid g0 "Bear")])
  (obj g "Bear").status.damage == 3

/- The opponent loses life and you gain it. An illegal target does neither. -/
#guard
  let beforeYou := (afterDraw.player caster).life
  let beforeOpp := (afterDraw.player opp).life
  let g := step afterDraw (Effect.chapterOpponentLosesYouGain 2)
    (targets := #[Target.player opp])
  (g.player opp).life == beforeOpp - 2 &&
    (g.player caster).life == beforeYou + 2

#guard
  let g := step afterDraw (Effect.chapterOpponentLosesYouGain 2)
    (targets := #[Target.player caster])
  (g.player caster).life == (afterDraw.player caster).life &&
    (g.player opp).life == (afterDraw.player opp).life

/- Elves get +1/+0 and vigilance. Another creature does not. -/
#guard
  let g0 := addPermanent (addPermanent withSaga elf caster caster) bear caster caster
  let g := step g0 (Effect.chapterElvesGetVigilance 1)
  g.power (obj g "Elf") == 2 && g.hasVigilance (obj g "Elf") &&
    g.power (obj g "Bear") == 2 && !g.hasVigilance (obj g "Bear")

/- Hexproof and damage prevention last while the source remains.
Choosing no creature for prevention changes nothing. -/
#guard
  let g0 := addPermanent withSaga bear caster caster
  let sid := pid g0 "Saga"
  let g := step g0 Effect.chapterGrantHexproofWhileRemains (sourceId := some sid)
    (targets := #[Target.permanent (pid g0 "Bear")])
  g.hexproofGrantedBy (obj g "Bear") == #[sid]

#guard
  let g0 := addPermanent withSaga bear caster caster
  let sid := pid g0 "Saga"
  let g := step g0 Effect.chapterPreventDamageWhileRemains (sourceId := some sid)
    (targets := #[Target.permanent (pid g0 "Bear")])
  g.preventDamageGrantedBy (obj g "Bear") == #[sid]

#guard
  let g := step withSaga Effect.chapterPreventDamageWhileRemains
    (sourceId := some (pid withSaga "Saga"))
  !logContains g "no longer legal"

/- A +1/+1 counter on the announced creature. Choosing none is silent. -/
#guard
  let g0 := addPermanent withSaga bear caster caster
  let g := step g0 Effect.chapterPlusOneUpToOne
    (targets := #[Target.permanent (pid g0 "Bear")])
  (obj g "Bear").status.plusOnePlusOne == 1

#guard
  let g := step withSaga Effect.chapterPlusOneUpToOne
    (sourceId := some (pid withSaga "Saga"))
  !logContains g "no longer legal"

/- Exile until the next end step. Choosing none does nothing. -/
#guard
  let g0 := addPermanent withSaga bear caster caster
  let g := step g0 Effect.chapterBlinkUntilEndStep
    (targets := #[Target.permanent (pid g0 "Bear")])
  (obj g "Bear").zone == .exile &&
    logContains g "exiled until the beginning of the next end step"

/- The source gains landfall, and this turn's attacks pump per Plains. -/
#guard
  let g := step withSaga Effect.chapterGainLandfallCreateElf
    (sourceId := some (pid withSaga "Saga"))
  (g.triggeredAbilities (obj g "Saga")).size == 1 &&
    logContains g "gains landfall"

#guard
  let g := step withSaga Effect.chapterGrantAttackPumpPerPlainsThisTurn
  (g.delayedTriggers.filter (fun dt => dt.controller == caster &&
    (match dt.kind with | .onAttackThisTurn _ => true | _ => false))).size == 1

/- Non-Villain creatures and each opponent are dealt damage. -/
#guard
  let g0 := addPermanent (addPermanent withSaga bear opp opp) villain caster caster
  let before := (g0.player opp).life
  let g := step g0 (Effect.chapterDealDamageToEachNonSubtypeAndOpponents 2 "Villain")
  (obj g "Bear").status.damage == 2 && (obj g "Villain").status.damage == 0 &&
    (g.player opp).life == before - 2

/- X is the greatest mana value among artifacts you control. -/
#guard
  let g0 := addPermanent withSaga relic caster caster
  let before := (g0.player opp).life
  let g := step g0 Effect.chapterDealXDamageToTargetOpponentGreatestArtifactMv
    (targets := #[Target.player opp])
  (g.player opp).life == before - 4

/- Four Treasures sacrifice the Saga and create a Dragon. Three do not. -/
#guard
  let g0 := withSaga.createTreasureTokens caster 3
  let g := step g0 Effect.chapterTreasureThenDragonIfFour
    (sourceId := some (pid g0 "Saga"))
  !onBoard g "Saga" && g.battlefield.any (·.name == "Dragon") &&
    logContains g "Saga is sacrificed"

#guard
  let g0 := withSaga.createTreasureTokens caster 2
  let g := step g0 Effect.chapterTreasureThenDragonIfFour
    (sourceId := some (pid g0 "Saga"))
  onBoard g "Saga" && !g.battlefield.any (·.name == "Dragon")

/- Gain control while the source remains. A source that has left does not. -/
#guard
  let g0 := addPermanent withSaga bear opp opp
  let sid := pid g0 "Saga"
  let g := step g0 (Effect.chapterGainControlOfUpToTwoCreaturesTotalMvAtMost 6)
    (sourceId := some sid)
    (targets := #[Target.permanent (pid g0 "Bear")])
  g.controllerOf (obj g "Bear") == some caster &&
    g.controlUntilSourceLeaves (obj g "Bear") == some sid

#guard
  let g0 := addPermanent withSaga bear opp opp
  let sid := pid g0 "Saga"
  let (g1, _) := g0.move sid (.graveyard caster) none
  let g := step g1 (Effect.chapterGainControlOfUpToTwoCreaturesTotalMvAtMost 6)
    (sourceId := some sid)
    (targets := #[Target.permanent (pid g1 "Bear")])
  (obj g "Bear").controller == some opp &&
    logContains g "won't gain control"

/- A creature card in the graveyard returns. The exiled card returns to hand. -/
#guard
  let g0 := addPermanent withSaga lost caster caster
  let id := pid g0 "Lost"
  let (g1, newId) := g0.move id (.graveyard caster) none
  let g := step g1 (Effect.chapterReturnCreatureFromGyMvAtMost 3)
    (targets := #[Target.card newId])
  onBoard g "Lost" && logContains g "returns to the battlefield"

#guard
  let g0 := insertObject withSaga lost caster .exile
  let card := pid g0 "Lost"
  let src := obj g0 "Saga"
  let g0 := g0.changeObject src.id (.linkedExile #[card])
  let g := step g0 Effect.chapterReturnLinkedExileToHand
    (sourceId := some src.id)
  (obj g "Lost").zone == .hand caster &&
    (obj g "Saga").linkedExile.isEmpty

/- The opponent reveals a nonland and discards it. -/
#guard
  let g0 := insertObject (emptyHand withSaga opp) bolt opp (.hand opp)
  let g := step g0 Effect.chapterOpponentDiscardsNonland
    (targets := #[Target.player opp])
  (obj g "Bolt").zone == .graveyard opp &&
    logContains g "discards"

/- Searching for a basic land, and for Plains, waits on that search. -/
#guard
  let g := step afterDraw Effect.chapterSearchBasicLandToHand
  match g.pending with
  | .resolutionChoice _ (.chooseObjects { action := .finishSearch .hand .., .. }) => true
  | _ => false

#guard
  let g0 := insertObject withSaga plains caster (.library caster)
  let g := step g0 (Effect.chapterSearchBasicPlainsExileGainLife 2 2)
    (sourceId := some (pid g0 "Saga"))
  match g.pending with
  | .resolutionChoice _ (.chooseObjects { action := .finishSearch (.exileLinked _) .., .. }) => true
  | _ => false

end Mtg.Engine.ChapterTests
end

/-! ## Consolidated from `TriggersAndActions.lean` -/

section
/-! ## Consolidated from `Count.lean` -/

/-!
# Unified `Condition.cmp`, `ValueExpr.count`, and `ObjectExpr` evaluation

`Condition.cmp .ge` compares two `ValueExpr`s. `ValueExpr.count` counts how many
objects an `ObjectExpr` names. `.const` is a printed number. Legendary creatures,
lands, planeswalkers, other Forests, Bears, subtypes, quest counters, another Hero,
an equipped legend, creature/planeswalker targets, graveyard creature cards,
harnessed/attacking sources, cards drawn this turn, library size, and power
comparisons all evaluate through `EvalExpr`.
-/

namespace Mtg.Engine.CountTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩

def bear : CardDef :=
  creature "Count Bear" ManaCost.empty #[.bear] 2 2

def hero : CardDef :=
  creature "Count Hero" ManaCost.empty #[.hero] 2 2 (supertypes := #[.legendary])

def walker : CardDef := {
  name := "Count Walker"
  types := #[.planeswalker]
  loyalty := some 4
}

def questCard : CardDef := {
  name := "Count Quest"
  types := #[.enchantment]
}

def sword : CardDef :=
  equipment "Count Sword" (ManaCost.ofGeneric 1) "" (ManaCost.ofGeneric 2)

def isle : CardDef :=
  land "Count Isle" "({T}: Add {C}.)"
    (activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])])

def mkEnv (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (cause : Option GameObject := none) : EvalEnv :=
  { controller := caster
    sourceId
    targetSlots := targets.map fun t => #[t]
    triggerSubjectId := cause.map (·.id) }

def holds (g : Game) (cond : Condition)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[])
    (cause : Option GameObject := none) : Bool :=
  EvalExpr.evalCondition g (mkEnv sourceId targets cause) cond

def named (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing {name}"

def putInGraveyard (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.graveyard p)

def legendaryCreaturesExpr : ObjectExpr :=
  .inZones .battlefield (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you])

def subtypeYouControlExpr (s : CardSubtype) : ObjectExpr :=
  .inZones .battlefield (.all #[.hasSubtype (.literal s), .controlledBy .you])

def othersOfSubtypeExpr (s : CardSubtype) : ObjectExpr :=
  .inZones .battlefield (.all #[.otherThan .this, .hasSubtype (.literal s), .controlledBy .you])

/- No legendary creature fails; one succeeds; two succeeds at threshold 2; comparing
against a subtype count works cleanly. -/
#guard
  let no := holds afterDraw (.cmp .ge (ValueExpr.count legendaryCreaturesExpr) (.const 1))
  let g := addPermanent afterDraw hero caster caster
  let one := holds g (.cmp .ge (ValueExpr.count legendaryCreaturesExpr) (.const 1))
  let two := holds g (.cmp .ge (ValueExpr.count legendaryCreaturesExpr) (.const 2))
  let g := addPermanent (addPermanent g bear caster caster) bear caster caster
  let vsBears :=
    holds g (.cmp .ge (ValueExpr.count legendaryCreaturesExpr) (ValueExpr.count (subtypeYouControlExpr .bear)))
  let g := addPermanent g hero caster caster
  let twoHeroes := holds g (.cmp .ge (ValueExpr.count legendaryCreaturesExpr) (.const 2))
  !no && one && !two && !vsBears && twoHeroes

/- Fewer than six lands fails, six lands holds, and zero is at least zero. -/
#guard
  let landsExpr : ObjectExpr := .inZones .battlefield (.all #[.hasType .land, .controlledBy .you])
  let g := (List.range 5).foldl (fun g _ => addPermanent g forest caster caster) afterDraw
  let five := holds g (.cmp .ge (ValueExpr.count landsExpr) (.const 6))
  let g := addPermanent g forest caster caster
  let six := holds g (.cmp .ge (ValueExpr.count landsExpr) (.const 6))
  let zero := holds afterDraw (.cmp .ge (ValueExpr.count landsExpr) (.const 0))
  !five && six && zero

/- Controlling a planeswalker vs two planeswalkers. -/
#guard
  let pwExpr : ObjectExpr := .inZones .battlefield (.all #[.hasType .planeswalker, .controlledBy .you])
  let noWalker := holds afterDraw (.cmp .ge (ValueExpr.count pwExpr) (.const 1))
  let g := addPermanent afterDraw walker caster caster
  let one := holds g (.cmp .ge (ValueExpr.count pwExpr) (.const 1))
  let two := holds g (.cmp .ge (ValueExpr.count pwExpr) (.const 2))
  !noWalker && one && !two

/- Forests other than the trigger subject. Five including that one is four others. -/
#guard
  let otherForests : ObjectExpr :=
    .inZones .battlefield (.all #[.otherThan .triggerSubject, .hasSubtype (.literal .forest), .controlledBy .you])
  let g := (List.range 5).foldl (fun g _ => addPermanent g forest caster caster) afterDraw
  let cause := named g "Forest"
  let four := holds g (.cmp .ge (ValueExpr.count otherForests) (.const 5)) (cause := some cause)
  let enough := holds g (.cmp .ge (ValueExpr.count otherForests) (.const 4)) (cause := some cause)
  let g := addPermanent g forest caster caster
  let fiveOthers :=
    holds g (.cmp .ge (ValueExpr.count otherForests) (ValueExpr.count (subtypeYouControlExpr .forest)))
      (cause := some cause)
  !four && enough && !fiveOthers

/- Bears and other subtypes use permanents you control. -/
#guard
  let g := addPermanent (addPermanent afterDraw bear caster caster) bear caster caster
  let two := holds g (.cmp .ge (ValueExpr.count (subtypeYouControlExpr .bear)) (.const 2))
  let three := holds g (.cmp .ge (ValueExpr.count (subtypeYouControlExpr .bear)) (.const 3))
  let g := addPermanent g isle caster caster
  let withIsle := holds g (.cmp .ge (ValueExpr.count (subtypeYouControlExpr .bear)) (.const 2))
  two && !three && withIsle

/- Quest counters are counted on the source. -/
#guard
  let g := addPermanent afterDraw questCard caster caster
  let src := named g "Count Quest"
  let zero := holds g (.cmp .ge (.counterCount (some .quest) .this) (.const 1)) (some src.id)
  let g := g.recordPutCounters src.id .quest 6
  let six := holds g (.cmp .ge (.counterCount (some .quest) .this) (.const 6)) (some src.id)
  let seven := holds g (.cmp .ge (.counterCount (some .quest) .this) (.const 7)) (some src.id)
  !zero && six && !seven

/- Another Hero is a Hero other than the source. -/
#guard
  let g := addPermanent afterDraw hero caster caster
  let src := named g "Count Hero"
  let only := holds g (.cmp .ge (ValueExpr.count (othersOfSubtypeExpr .hero)) (.const 1)) (some src.id)
  let g := addPermanent g hero caster caster
  let another := holds g (.cmp .ge (ValueExpr.count (othersOfSubtypeExpr .hero)) (.const 1)) (some src.id)
  !only && another

/- The equipped creature must be a legendary creature you control. -/
#guard
  let equippedLegend : ObjectExpr :=
    .filter .attachedHost (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you])
  let g := addPermanent (addPermanent afterDraw bear caster caster) sword caster caster
  let g := g.attachSourceTo (named g "Count Sword") (named g "Count Bear")
  let eqId := (named g "Count Sword").id
  let bearHost := holds g (.exists equippedLegend) (some eqId)
  let g := addPermanent g hero caster caster
  let g := g.attachSourceTo (named g "Count Sword") (named g "Count Hero")
  let legendHost := holds g (.exists equippedLegend) (some eqId)
  let missing := holds g (.exists equippedLegend) none
  !bearHost && legendHost && !missing

/- Creature cards in the graveyard. A land in the graveyard does not count. -/
#guard
  let gyCreatures : ObjectExpr := .inZones (.graveyardOf .you) (.hasType .creature)
  let g := putInGraveyard (putInGraveyard afterDraw bear caster) isle caster
  let one := holds g (.cmp .ge (ValueExpr.count gyCreatures) (.const 1))
  let two := holds g (.cmp .ge (ValueExpr.count gyCreatures) (.const 2))
  let g := putInGraveyard g bear caster
  let twoNow := holds g (.cmp .ge (ValueExpr.count gyCreatures) (.const 2))
  one && !two && twoNow

/- Attacking source and harnessed source checks. -/
#guard
  let attackingSource : Condition := .exists (.filter .this (.combatRole .attacking))
  let harnessedSource : Condition := .exists (.filter .this (.hasDesignation .harnessed))
  let g := addPermanent afterDraw bear caster caster
  let src := named g "Count Bear"
  let idle := holds g attackingSource (some src.id)
  let g := g.markAttacking src.id
  let attacking := holds g attackingSource (some src.id)
  let unharnessed := holds g harnessedSource (some src.id)
  let cBear := named g "Count Bear"
  let g := g.record (GameEvent.designation g.turnNumber (g.snapshot cBear) .harnessed true
    (cause := .gameRule .staticAbility))
  let harnessed := holds g harnessedSource (some src.id)
  let gone := holds g attackingSource none
  !idle && attacking && !unharnessed && harnessed && !gone

/- Target filtering: another Hero, creature, planeswalker. -/
#guard
  let g := addPermanent (addPermanent (addPermanent afterDraw hero caster caster) hero caster caster) bear caster caster
  let src := (g.battlefield.filter (·.name == "Count Hero"))[0]!
  let other := (g.battlefield.filter (·.name == "Count Hero"))[1]!
  let b := named g "Count Bear"
  let anotherHeroCond : Condition := .exists (.filter (.target 0) (.all #[.otherThan .this, .hasSubtype (.literal .hero)]))
  let creatureCond : Condition := .exists (.filter (.target 0) (.hasType .creature))
  let walkerCond : Condition := .exists (.filter (.target 0) (.hasType .planeswalker))
  let heroTarget := holds g anotherHeroCond (some src.id) #[Target.permanent other.id]
  let self := holds g anotherHeroCond (some src.id) #[Target.permanent src.id]
  let bearTarget := holds g anotherHeroCond (some src.id) #[Target.permanent b.id]
  let creature := holds g creatureCond (some src.id) #[Target.permanent b.id]
  let walkerTarget := holds g walkerCond (some src.id) #[Target.permanent b.id]
  let missing := holds g creatureCond (some src.id) #[]
  heroTarget && !self && !bearTarget && creature && !walkerTarget && !missing

/- Fixed numbers, cards drawn this turn, and library size. -/
#guard
  let one := holds afterDraw (.cmp .ge (.const 1) (.const 2))
  let same := holds afterDraw (.cmp .ge (.const 2) (.const 2))
  let negative := holds afterDraw (.cmp .ge (.const (-1)) (.const (-3)))
  let drawnNone := holds afterDraw (.cmp .ge (.playerMetric .cardsDrawnThisTurn .you) (.const 1))
  let g := (afterDraw.record (GameEvent.drew afterDraw.turnNumber caster ⟨11⟩ 1 (cause := .turnBased .drawStepDraw))).record
    (GameEvent.drew afterDraw.turnNumber caster ⟨12⟩ 2 (cause := .oneShotEffect none none (some caster)))
  let drawnTwo := holds g (.cmp .ge (.playerMetric .cardsDrawnThisTurn .you) (.const 2))
  let drawnThree := holds g (.cmp .ge (.playerMetric .cardsDrawnThisTurn .you) (.const 3))
  let filled := insertObject afterDraw hero caster (.library caster)
  let hasLib := holds filled (.cmp .ge (.playerMetric .librarySize .you) (.const 1))
  let emptied := emptyLibrary filled caster
  let emptyLib := holds emptied (.cmp .ge (.playerMetric .librarySize .you) (.const 1))
  let negated := holds emptied (.not (.cmp .ge (.playerMetric .librarySize .you) (.const 1)))
  !one && same && negative && !drawnNone && drawnTwo && !drawnThree &&
    hasLib && !emptyLib && negated

/- Source power comparison and pumping a filtered set of permanents. -/
#guard
  let g := addPermanent (addPermanent afterDraw bear caster caster) hero caster caster
  let src := named g "Count Bear"
  let below4 := holds g (.cmp .ge (.objectStat .power .this) (.const 4)) (some src.id)
  let at2 := holds g (.cmp .ge (.objectStat .power .this) (.const 2)) (some src.id)
  let below3 := holds g (.cmp .ge (.objectStat .power .this) (.const 3)) (some src.id)
  let ab := TriggeredAbility.mkTrigger .thisEnters {
    body := .installEffect (.applyContinuous .untilEndOfTurn
      (.inZones .battlefield (.all #[.hasType .creature, .hasSubtype (.literal .hero), .controlledBy .you]))
      (.modifyPT (.const 1) (.const 0)))
  }
  let pumped := g.applyTriggeredAbility caster ab (some src.id)
  !below4 && at2 && !below3 &&
    (pumped.pumpOf (named pumped "Count Hero")).1 == 1 &&
    (pumped.pumpOf (named pumped "Count Bear")).1 == 0

/- `ObjectPred.all` and `ObjectPred.any` compose cleanly in `EvalExpr.evalObjects`. -/
#guard
  let g := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent afterDraw bear caster caster) bear caster caster) hero caster caster) isle caster caster) sword caster caster
  let src := named g "Count Bear"
  let env := mkEnv (some src.id)
  let names (e : ObjectExpr) : Array String :=
    (EvalExpr.evalObjects g env e).map fun | .live o => o.name | .lki eo => eo.name
  let heroes := names (.inZones .battlefield (.all #[.hasType .creature, .hasSubtype (.literal .hero), .controlledBy .you]))
  let bearsAndHeroes := names (.inZones .battlefield (.all #[.controlledBy .you, .any #[.hasSubtype (.literal .bear), .hasSubtype (.literal .hero)]]))
  let others := names (.inZones .battlefield (.all #[.otherThan .this, .hasType .creature, .controlledBy .you, .any #[.hasSubtype (.literal .bear), .hasSubtype (.literal .hero)]]))
  heroes == #["Count Hero"] &&
    bearsAndHeroes == #["Count Bear", "Count Bear", "Count Hero"] &&
    others == #["Count Bear", "Count Hero"]

end Mtg.Engine.CountTests

/-! ## Consolidated from `Death.lean` -/

/-!
# Unified dies triggers

Hellcat returns under her owner's control. A Villain returns as a Hero.
An attacking creature returns to its owner's hand. Each opponent sacrifices
a nontoken creature.
-/

namespace Mtg.Engine.DeathTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def me : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def resolve (g : Game) (ab : TriggeredAbility) (sourceId : Option ObjectId := none)
    (targets : Array Target := #[]) : Game :=
  g.applyTriggeredAbility me ab sourceId targets

def named (g : Game) (name : String) : GameObject :=
  namedPermanent g name

def onBoard (g : Game) (name : String) : Bool :=
  g.battlefield.any (·.name == name)

def inZone (g : Game) (z : Zone) (name : String) : Bool :=
  g.objects.any (fun o => o.zone == z && o.name == name)

/- The dies triggers carry unified `Instruction` bodies and keep their Oracle lines. -/
#guard toString (TriggeredAbility.onDeath Effect.deathHellcatReturn) ==
  "When this creature dies, return card in a graveyard that is this permanent onto the battlefield under its owner's control with a +1/+1 counter on it with haste with no abilities."
#guard toString (TriggeredAbility.onDeath Effect.deathVillainReturnAsHero) ==
  "Whenever a Villain creature you control dies, return that permanent matching Villain onto the battlefield under its owner's control with a finality counter on it as Hero in addition to its other types."
#guard toString (TriggeredAbility.onDeath Effect.deathAttackingReturnHand) ==
  "Whenever an attacking creature you control dies, return that permanent to its owner's hand."
#guard toString (TriggeredAbility.onDeath Effect.deathDeathtouchOppSac) ==
  "Whenever another creature you control with deathtouch dies, for each an opponent, that player sacrifices a nontoken creature that player controls."

/- Hellcat returns with a +1/+1 counter, haste, and no abilities.
A Hellcat still on the battlefield is reported and stays there. -/
def hellcatReturns : Game :=
  let g := addPermanent afterDraw hellcatUndyingVigilante me me
  let old := (named g "Hellcat, Undying Vigilante").id
  let g := g.destroyPermanent (named g "Hellcat, Undying Vigilante")
  resolve g (TriggeredAbility.onDeath Effect.deathHellcatReturn) (some old)

#guard
  let cat := named hellcatReturns "Hellcat, Undying Vigilante"
  onBoard hellcatReturns "Hellcat, Undying Vigilante" &&
    cat.status.plusOnePlusOne == 1 && hellcatReturns.hasHaste cat &&
    KeywordAbility.hasHaste (hellcatReturns.currentKeywords cat) &&
    (hellcatReturns.triggeredAbilities cat).isEmpty &&
    (hellcatReturns.activatedAbilitiesOf cat).isEmpty &&
    (hellcatReturns.staticAbilities cat).isEmpty &&
    !cat.printed.triggeredAbilities.isEmpty &&
    logContains hellcatReturns "enters with" &&
    logContains hellcatReturns "loses all abilities"

def hellcatStillInPlay : Game :=
  let g := addPermanent afterDraw hellcatUndyingVigilante me me
  resolve g (TriggeredAbility.onDeath Effect.deathHellcatReturn)
    (some (named g "Hellcat, Undying Vigilante").id)

#guard onBoard hellcatStillInPlay "Hellcat, Undying Vigilante" &&
  (named hellcatStillInPlay "Hellcat, Undying Vigilante").status.plusOnePlusOne == 0 &&
  logContains hellcatStillInPlay "Hellcat is no longer in the graveyard"

/- A Villain in the graveyard returns as a Hero with a finality counter.
A creature that is not a Villain stays in the graveyard. -/
def villainReturns : Game :=
  let g := addPermanent afterDraw thunderboltsConspiracy me me
  let g := addPermanent g agentsOfHYDRA me me
  let villain := named g "Agents of HYDRA"
  let (g, gyId) := g.move villain.id (.graveyard me) none
  resolve g (TriggeredAbility.onDeath Effect.deathVillainReturnAsHero)
    (some (named g "Thunderbolts Conspiracy").id) #[Target.card gyId]

#guard
  let o := named villainReturns "Agents of HYDRA"
  onBoard villainReturns "Agents of HYDRA" &&
    villainReturns.hasSubtype o .hero && o.status.finality == 1 &&
    logContains villainReturns "finality counter"

def bearStays : Game :=
  let g := addPermanent afterDraw thunderboltsConspiracy me me
  let g := addPermanent g grizzlyBears me me
  let bear := named g "Grizzly Bears"
  let (g, gyId) := g.move bear.id (.graveyard me) none
  resolve g (TriggeredAbility.onDeath Effect.deathVillainReturnAsHero)
    (some (named g "Thunderbolts Conspiracy").id) #[Target.card gyId]

#guard inZone bearStays (.graveyard me) "Grizzly Bears" &&
  !onBoard bearStays "Grizzly Bears"

/- An attacking creature that died returns to its owner's hand.
A creature that was not attacking is reported and stays in the graveyard. -/
def attackerReturns : Game :=
  let g := addPermanent afterDraw aresGodOfWar me me
  let ares := named g "Ares, God of War"
  let g := g.markAttacking ares.id (some (.player opp))
  let (g, _) := g.move (named g "Ares, God of War").id (.graveyard me) none
  resolve g (TriggeredAbility.onDeath Effect.deathAttackingReturnHand)

#guard inZone attackerReturns (.hand me) "Ares, God of War" &&
  !onBoard attackerReturns "Ares, God of War"

def notAttacking : Game :=
  let g := addPermanent afterDraw aresGodOfWar me me
  let (g, _) := g.move (named g "Ares, God of War").id (.graveyard me) none
  resolve g (TriggeredAbility.onDeath Effect.deathAttackingReturnHand)

#guard inZone notAttacking (.graveyard me) "Ares, God of War" &&
  logContains notAttacking "no longer in the graveyard"

/- Each opponent is asked to sacrifice a nontoken creature. -/
def oppSacrifices : Game :=
  let g := addPermanent (addPermanent afterDraw grizzlyBears opp opp) hillGiant opp opp
  resolve g (TriggeredAbility.onDeath Effect.deathDeathtouchOppSac)

#guard
  match oppSacrifices.pending with
  | .resolutionChoice q (.chooseObjects { acceptSacrificeAlias := true, .. }) => q == opp
  | _ => false

end Mtg.Engine.DeathTests

/-! ## Consolidated from `EnterOrAttack.lean` -/

/-!
# Unified enters-or-attacks triggers

Super-Adaptoid puts keyword counters for keywords the target has that it
lacks. Squirrel Girl creates a 1/1 green Squirrel.
-/

namespace Mtg.Engine.EnterOrAttackTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def me : PlayerId := ⟨0⟩

def resolve (g : Game) (ab : TriggeredAbility) (sourceId : Option ObjectId := none)
    (targets : Array Target := #[]) : Game :=
  g.applyTriggeredAbility me ab sourceId targets

def named (g : Game) (name : String) : GameObject :=
  namedPermanent g name

def squirrels (g : Game) : Nat :=
  (g.battlefield.filter (·.name == "Squirrel")).size

/- The enters-or-attacks triggers carry unified `Instruction` bodies and keep their Oracle lines. -/
#guard TriggeredAbility.enterOrAttackCopyKeywords.toNotation.contains "another target creature"
#guard TriggeredAbility.enterOrAttackCreateSquirrel.toNotation.contains "Squirrel"

/- A creature with no extra keywords gives Super-Adaptoid nothing.
Double strike does not also grant first strike. Targeting itself is illegal.
A source that has left puts nothing. -/
def plainBears : Game :=
  let g := addPermanent afterDraw superAdaptoid me me
  let g := addPermanent g grizzlyBears me me
  let adaptoid := named g "Super-Adaptoid"
  let bears := named g "Grizzly Bears"
  resolve g (TriggeredAbility.onEnterOrAttack Effect.enterOrAttackCopyKeywords)
    (some adaptoid.id) #[Target.permanent bears.id]

#guard
  let o := named plainBears "Super-Adaptoid"
  o.status.counters.count .haste == 0 && o.status.counters.count .flying == 0 &&
    o.status.counters.count .doubleStrike == 0 && o.status.counters.count .firstStrike == 0

def doubleStrikeOnly : Game :=
  let g := addPermanent afterDraw superAdaptoid me me
  let g := addPermanent g grizzlyBears me me
  let bears := named g "Grizzly Bears"
  let g := g.createEffect (.keywordsUntilEot bears.id #[Keyword.doubleStrike])
  let adaptoid := named g "Super-Adaptoid"
  let bears := named g "Grizzly Bears"
  resolve g (TriggeredAbility.onEnterOrAttack Effect.enterOrAttackCopyKeywords)
    (some adaptoid.id) #[Target.permanent bears.id]

#guard
  let o := named doubleStrikeOnly "Super-Adaptoid"
  o.status.counters.count .doubleStrike == 1 &&
    o.status.counters.count .firstStrike == 0 &&
    doubleStrikeOnly.hasDoubleStrike o &&
    !KeywordAbility.hasDoubleStrike o.printed.keywords

def selfTarget : Game :=
  let g := addPermanent afterDraw superAdaptoid me me
  let adaptoid := named g "Super-Adaptoid"
  resolve g (TriggeredAbility.onEnterOrAttack Effect.enterOrAttackCopyKeywords)
    (some adaptoid.id) #[Target.permanent adaptoid.id]

#guard (named selfTarget "Super-Adaptoid").status.counters.count .haste == 0 &&
  logContains selfTarget "no longer legal"

def sourceLeft : Game :=
  let g := addPermanent afterDraw superAdaptoid me me
  let g := addPermanent g grizzlyBears me me
  let adaptoid := named g "Super-Adaptoid"
  let bears := named g "Grizzly Bears"
  let g := g.createEffect (.keywordsUntilEot bears.id #[Keyword.haste])
  let (g, _) := g.move adaptoid.id (.graveyard me) none
  resolve g (TriggeredAbility.onEnterOrAttack Effect.enterOrAttackCopyKeywords)
    (some adaptoid.id) #[Target.permanent bears.id]

#guard logContains sourceLeft "no longer" &&
  !(sourceLeft.objects.any (fun o =>
    o.name == "Super-Adaptoid" && o.status.counters.count .haste > 0))

/- Squirrel Girl creates one 1/1 green Squirrel. The token is still created
when the source has left the battlefield. -/
def oneSquirrel : Game :=
  let g := addPermanent afterDraw theUnbeatableSquirrelGirl me me
  resolve g (TriggeredAbility.onEnterOrAttack Effect.enterOrAttackCreateSquirrel)
    (some (named g "The Unbeatable Squirrel Girl").id)

#guard
  let tok := named oneSquirrel "Squirrel"
  squirrels oneSquirrel == 1 && tok.printed.isToken && tok.controller == some me &&
    tok.printed.power == some (.fixed 1) && tok.printed.toughness == some (.fixed 1) &&
    (oneSquirrel.subtypes tok).contains .squirrel

def squirrelSourceLeft : Game :=
  let g := addPermanent afterDraw theUnbeatableSquirrelGirl me me
  let src := named g "The Unbeatable Squirrel Girl"
  let (g, _) := g.move src.id (.graveyard me) none
  resolve g (TriggeredAbility.onEnterOrAttack Effect.enterOrAttackCreateSquirrel)
    (some src.id)

#guard squirrels squirrelSourceLeft == 1

end Mtg.Engine.EnterOrAttackTests

/-! ## Consolidated from `Reflexive.lean` -/

/-!
# Unified reflexive and delayed triggered abilities (`Instruction.queueReflexiveTrigger` / `createDelayedTrigger`)

Plan completion reflexives, divided damage, milled spell copy reflexives,
arbitrary unified reflexive instructions, and delayed attack pumps execute
directly through `Game/Interpreter.lean`.
-/

namespace Mtg.Engine.ReflexiveTests

open Mtg.Engine
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def planCard : CardDef := {
  name := "The Plan"
  types := #[.enchantment]
}

def bolt : CardDef := {
  name := "Copied Bolt"
  types := #[.instant]
}

def planOnBoard : Game :=
  addPermanent afterDraw planCard caster caster

def planId (g : Game) : ObjectId :=
  match g.battlefield.find? (·.name == "The Plan") with
  | some o => o.id
  | none => panic! "missing The Plan"

def putInGraveyard (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  insertObject g card p (.graveyard p)

def stackEffect (g : Game) : Option Effect :=
  match g.stack.back? with
  | some e => (g.findObject? e.objectId).bind (·.abilityEffect)
  | none => none

/- Delayed trigger structure on chapter attack pump. -/
#guard
  match Effect.chapterGrantAttackPumpPerPlainsThisTurn.body with
  | .installEffect (.createDelayedTrigger spec) => spec.pattern == .youAttack
  | _ => false

/- Printed phrases stay intact. -/
#guard TriggeredAbility.resolutionPhrase TriggeredAbility.onFourthPlanDividedDamage.effect ==
  "sacrifice this permanent. If you do, when you do, this permanent deals 7 damage divided as you choose among one or two targets"
#guard TriggeredAbility.resolutionPhrase TriggeredAbility.onCastSecondSpellMillThenCopy.effect ==
  "each opponent mills 2 cards. If the number of cards moved this way is 1 or greater, when you do, exile target enchantment, instant, or sorcery card with mana value that object's mana value or less from an opponent's graveyard; copy the objects from step 1. you may cast up to 1 of the objects from step 1 now without paying their mana costs"

/- Sacrificing the Plan queues its unified reflexive ability on the stack. -/
#guard
  let g0 := planOnBoard
  let sid := planId g0
  let g := g0.applyTriggeredAbility caster .onFourthPlanReturnInstants (some sid)
  let queued :=
    match stackEffect g with
    | some eff =>
      eff.targets == .single {
          domain := .object .yourGraveyard (.any #[.hasType .instant, .hasType .sorcery])
          count := .upTo 2
        } &&
        eff.toNotation.contains "from your graveyard"
    | none => false
  queued && !(g.battlefield.any (·.id == sid)) &&
    logContains g "reflexive"

/- A Plan that has already left the battlefield queues nothing. -/
#guard
  let g0 := planOnBoard
  let sid := planId g0
  let (gGone, _) := g0.move sid (.graveyard caster) none
  let g := gGone.applyTriggeredAbility caster .onFourthPlanIndestructible (some sid)
  g.stack.isEmpty

/- Divided damage plan reflexive carries `dividedDamage? == some (7, 2)` and its canonical text. -/
#guard
  let g0 := planOnBoard
  let sid := planId g0
  let g := g0.applyTriggeredAbility caster .onFourthPlanDividedDamage (some sid)
  match stackEffect g with
  | some eff =>
    eff.dividedDamage? == some (7, 2) &&
      eff.toNotation.contains "7 damage divided as you choose among one or two targets"
  | none => false

/- A milled instant in the opponent's graveyard becomes a legal target for the
mill-and-copy reflexive; with no legal card in graveyard, the reflexive is removed. -/
#guard
  let g0 := insertObject (emptyLibrary afterDraw opp) bolt opp (.library opp)
  let g := g0.applyTriggeredAbility caster .onCastSecondSpellMillThenCopy none
  !g.stack.isEmpty || g.pending != .none

#guard
  let g0 := emptyLibrary afterDraw opp
  let g := g0.applyTriggeredAbility caster .onCastSecondSpellMillThenCopy none
  g.stack.isEmpty

/- An arbitrary unified reflexive instruction is put on the stack and resolves cleanly. -/
#guard
  let g0 := afterDraw
  let hand := (g0.player caster).hand.size
  let reflAb : TriggeredAbility := TriggeredAbility.mkTrigger .thisEnters { body := Instruction.drawFixed 1 }
  let outerAb : TriggeredAbility := TriggeredAbility.mkTrigger .thisEnters { body := .queueReflexiveTrigger reflAb }
  let g := g0.applyTriggeredAbility caster outerAb none
  let resolved := passBoth g
  g.stack.size == g0.stack.size + 1 &&
    (resolved.player caster).hand.size == hand + 1

/- Each resolution of the chapter attack-pump installs one delayed attack trigger. -/
#guard
  let ab := TriggeredAbility.sagaChapter 1 Effect.chapterGrantAttackPumpPerPlainsThisTurn
  let g := afterDraw.applyTriggeredAbility caster ab none
  let again := g.applyTriggeredAbility caster ab none
  (g.delayedTriggers.filter (fun dt => dt.controller == caster &&
      (match dt.kind with | .onAttackThisTurn _ => true | _ => false))).size == 1 &&
    (again.delayedTriggers.filter (fun dt => dt.controller == caster &&
      (match dt.kind with | .onAttackThisTurn _ => true | _ => false))).size == 2

end Mtg.Engine.ReflexiveTests

/-! ## Consolidated from `Resource.lean` -/

/-!
# Unified resource triggers

Each draw, discard, life, and +1/+1-counter trigger carries a unified
`Instruction` body and renders its Oracle sentence.
-/

namespace Mtg.Engine.ResourceTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def me : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def resolve (g : Game) (ab : TriggeredAbility) (sourceId : Option ObjectId := none)
    (targets : Array Target := #[]) (lastKnownPower : Option Int := none)
    (causeId : Option ObjectId := none) : Game :=
  let g :=
    match causeId with
    | none => g
    | some cid =>
      let abId : ObjectId := ⟨g.nextObjectId⟩
      let srcSnap : EventObject := {
        owner := me, controller := some me, name := "Resource Source", zone := .battlefield }
      let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId srcSnap me
        (spec := { triggeredAbility := some ab, triggerCauseId := some cid }))
      g.changes #[.popStack, .pushContinuationFrame { resolvingAbility := some abId }]
  g.applyTriggeredAbility me ab sourceId targets (lastKnownPower := lastKnownPower)

def named (g : Game) (name : String) : GameObject :=
  namedPermanent g name

def tokensNamed (g : Game) (name : String) : Nat :=
  (g.battlefield.filter fun o => o.printed.isToken && o.name == name).size

def resource (e : Effect) : TriggeredAbility :=
  TriggeredAbility.onResource e

/- The resource triggers carry unified `Instruction` bodies and keep their Oracle lines. -/

#guard TriggeredAbility.resourcePlusOneCreateInsectOnce.onceEachTurn
#guard TriggeredAbility.resourcePlusOneOnThisOnce.onceEachTurn
#guard Effect.resourceGainLifePlusOnes.allowsZeroTargets
#guard Effect.resourceDrawIfAnotherHeroDamage.targets == .opponent
#guard Effect.resourceSecondDrawPlusOneTarget.targets == .creature
#guard Effect.resourceGainLifePlusOnes.targets == TargetSpec.creatureYouControl.asUpToEventAmount

#guard (toString (resource Effect.resourceDiscardExilePlay)).contains "exile that permanent"
#guard (toString (resource Effect.resourceDrawIfAnotherHeroDamage)).contains "deals 1 damage to target opponent"
#guard (toString (resource Effect.resourceSecondDrawBecome66)).contains "base power and toughness 6/6"
#guard (toString (resource Effect.resourceSecondDrawPlusOneTarget)).contains "put a +1/+1 counter on target creature"
#guard (toString (resource Effect.resourceSecondDrawDrain)).contains "each opponent loses 1 life. You gain 1 life"
#guard (toString (resource Effect.resourceGainLifePlusOnes)).contains "up to that many target creatures you control"
#guard (toString (resource Effect.resourcePlusOneCreateInsectOnce)).contains "1/1 green Insect"
#guard (toString (resource Effect.resourcePlusOneOnThisOnce)).contains "put a +1/+1 counter on this permanent"
#guard (toString (resource Effect.resourcePlusOneOnHeroesCreateWall)).contains "0/4 colorless Wall"

/- Moonstone may exile the discarded card. Declining leaves it in the graveyard. -/
def moonstoneBoard : Game :=
  let g := addPermanent afterDraw moonstoneHarshMistress me me
  addToGraveyard g lightningBolt me

def moonstoneOffer : Game :=
  let bolt := namedGraveyardCard moonstoneBoard me "Lightning Bolt"
  resolve moonstoneBoard (resource Effect.resourceDiscardExilePlay)
    none #[] (causeId := some bolt.id)

def moonstoneKept : Game :=
  mustApply moonstoneOffer me .decline

def moonstoneExiled : Game :=
  mustApply moonstoneOffer me .accept

def moonstoneMissing : Game :=
  resolve moonstoneBoard (resource Effect.resourceDiscardExilePlay)

def moonstoneLeft : Game :=
  let g := addPermanent afterDraw grizzlyBears me me
  let bears := named g "Grizzly Bears"
  resolve g (resource Effect.resourceDiscardExilePlay) none #[]
    (causeId := some bears.id)

#guard
  match moonstoneOffer.pending with
  | .resolutionChoice _ (.chooseBool ..) =>
    logContains moonstoneOffer "You may exile Lightning Bolt"
  | _ => false
#guard moonstoneKept.objects.any (fun o =>
  o.name == "Lightning Bolt" && o.zone == .graveyard me)
#guard moonstoneExiled.objects.any (fun o =>
  o.name == "Lightning Bolt" && o.zone == .exile &&
    moonstoneExiled.playPermissionDuration o == some (.untilEndOfNextTurnOf me))
#guard logContains moonstoneMissing "No discarded card is in the graveyard"
#guard logContains moonstoneLeft "no longer in your graveyard"

/- Human Torch deals 1 damage only while another Hero is in play. -/
def torchBoard : Game :=
  addPermanent afterDraw humanTorchJohnnyStorm me me

def torchAlone : Game :=
  let torch := named torchBoard "Human Torch, Johnny Storm"
  resolve torchBoard (resource Effect.resourceDrawIfAnotherHeroDamage)
    (some torch.id) #[Target.player opp]

def torchHeroBoard : Game :=
  addPermanent torchBoard colleenWingStreetSamurai me me

def torchHero : Game :=
  let torch := named torchHeroBoard "Human Torch, Johnny Storm"
  resolve torchHeroBoard (resource Effect.resourceDrawIfAnotherHeroDamage)
    (some torch.id) #[Target.player opp]

#guard (torchAlone.player opp).life == (torchBoard.player opp).life
#guard logContains torchAlone "Human Torch, Johnny Storm's ability has no effect"
#guard (torchHero.player opp).life == (torchHeroBoard.player opp).life - 1

/- Moon Girl becomes 6/6 with trample. A prior set-P/T is overwritten;
pumps and counters still apply. A missing source changes nothing. -/
def moonBoard : Game :=
  addPermanent afterDraw moonGirlAndDevilDinosaur me me

def moonGirl : Game :=
  let src := named moonBoard "Moon Girl and Devil Dinosaur"
  resolve moonBoard (resource Effect.resourceSecondDrawBecome66) (some src.id)

def moonOverwrite : Game :=
  let src := named moonBoard "Moon Girl and Devil Dinosaur"
  let g := (moonBoard.createEffect (.setBasePTUntilEot src.id (1, 1))).createEffect (.pump src.id 1 1)
  let g := g.addPlusOnePlusOneTo (named g "Moon Girl and Devil Dinosaur") 1
  resolve g (resource Effect.resourceSecondDrawBecome66)
    (some (named g "Moon Girl and Devil Dinosaur").id)

def moonMissing : Game :=
  resolve afterDraw (resource Effect.resourceSecondDrawBecome66)

#guard
  let mg := named moonGirl "Moon Girl and Devil Dinosaur"
  moonGirl.power mg == 6 && moonGirl.toughness mg == 6 && moonGirl.hasTrample mg
#guard
  let mg := named moonOverwrite "Moon Girl and Devil Dinosaur"
  moonOverwrite.power mg == 8 && moonOverwrite.toughness mg == 8 &&
    moonOverwrite.hasTrample mg
#guard logContains moonMissing "no longer in play"

/- A +1/+1 counter on the announced creature. A land is not a creature. -/
def roxxonBoard : Game :=
  let g := addPermanent afterDraw roxxonBrutes me me
  let g := addPermanent g grizzlyBears me me
  addPermanent g mountain opp opp

def roxxonCounter : Game :=
  let bears := named roxxonBoard "Grizzly Bears"
  resolve roxxonBoard (resource Effect.resourceSecondDrawPlusOneTarget)
    (some (named roxxonBoard "Roxxon Brutes").id) #[Target.permanent bears.id]

def roxxonLand : Game :=
  let land := named roxxonBoard "Mountain"
  resolve roxxonBoard (resource Effect.resourceSecondDrawPlusOneTarget)
    (some (named roxxonBoard "Roxxon Brutes").id) #[Target.permanent land.id]

#guard (named roxxonCounter "Grizzly Bears").status.plusOnePlusOne == 1
#guard (named roxxonLand "Mountain").status.plusOnePlusOne == 0
#guard logContains roxxonLand "no longer legal"

/- Each opponent loses 1 life and you gain 1 life. -/
def kangDrain : Game :=
  resolve afterDraw (resource Effect.resourceSecondDrawDrain)

#guard (kangDrain.player me).life == (afterDraw.player me).life + 1
#guard (kangDrain.player opp).life == (afterDraw.player opp).life - 1

/- Heroic Feast puts a counter on up to as many creatures you control as
the life gained. An opponent's creature, and targets past that count, are
skipped. Zero life and no targets put nothing. -/
def feastBoard : Game :=
  let g := addPermanent afterDraw heroicFeast me me
  let g := addPermanent g grizzlyBears me me
  let g := addPermanent g hillGiant me me
  addPermanent g grizzlyBears opp opp

def feastOne : Game :=
  let bears := named feastBoard "Grizzly Bears"
  let giant := named feastBoard "Hill Giant"
  resolve feastBoard (resource Effect.resourceGainLifePlusOnes)
    (some (named feastBoard "Heroic Feast").id)
    #[Target.permanent bears.id, Target.permanent giant.id] (some 1)

def feastBoth : Game :=
  let bears := named feastBoard "Grizzly Bears"
  let giant := named feastBoard "Hill Giant"
  resolve feastBoard (resource Effect.resourceGainLifePlusOnes)
    (some (named feastBoard "Heroic Feast").id)
    #[Target.permanent bears.id, Target.permanent giant.id] (some 2)

def feastOpp : Game :=
  let theirs :=
    (feastBoard.battlefield.filter fun o =>
      o.name == "Grizzly Bears" && o.controller == some opp)[0]!
  let mine := named feastBoard "Hill Giant"
  resolve feastBoard (resource Effect.resourceGainLifePlusOnes)
    (some (named feastBoard "Heroic Feast").id)
    #[Target.permanent theirs.id, Target.permanent mine.id] (some 1)

def feastZero : Game :=
  let bears := named feastBoard "Grizzly Bears"
  resolve feastBoard (resource Effect.resourceGainLifePlusOnes)
    (some (named feastBoard "Heroic Feast").id)
    #[Target.permanent bears.id] (some 0)

def feastNone : Game :=
  resolve feastBoard (resource Effect.resourceGainLifePlusOnes)
    (some (named feastBoard "Heroic Feast").id) #[] (some 3)

#guard (named feastOne "Grizzly Bears").status.plusOnePlusOne == 1
#guard (named feastOne "Hill Giant").status.plusOnePlusOne == 0
#guard (named feastBoth "Grizzly Bears").status.plusOnePlusOne == 1
#guard (named feastBoth "Hill Giant").status.plusOnePlusOne == 1
#guard
  let theirs :=
    (feastOpp.battlefield.filter fun o =>
      o.name == "Grizzly Bears" && o.controller == some opp)[0]!
  theirs.status.plusOnePlusOne == 0 &&
    (named feastOpp "Hill Giant").status.plusOnePlusOne == 0 &&
    logContains feastOpp "no longer legal"
#guard (named feastZero "Grizzly Bears").status.plusOnePlusOne == 0
#guard (named feastNone "Grizzly Bears").status.plusOnePlusOne == 0
#guard (named feastNone "Hill Giant").status.plusOnePlusOne == 0

/- Putting a +1/+1 counter creates one Insect. -/
def antManBoard : Game :=
  addPermanent afterDraw antManColonyCommander me me

def antManInsect : Game :=
  let src := named antManBoard "Ant-Man, Colony Commander"
  resolve antManBoard (resource Effect.resourcePlusOneCreateInsectOnce) (some src.id)

#guard
  let tok := named antManInsect "Insect"
  tokensNamed antManInsect "Insect" == 1 &&
    antManInsect.power tok == 1 && antManInsect.toughness tok == 1

/- A counter on another creature puts one on the source. A missing source
puts nothing. -/
def knightBoard : Game :=
  addPermanent afterDraw knightOfWundagore me me

def knightCounter : Game :=
  let src := named knightBoard "Knight of Wundagore"
  resolve knightBoard (resource Effect.resourcePlusOneOnThisOnce) (some src.id)

def knightMissing : Game :=
  resolve afterDraw (resource Effect.resourcePlusOneOnThisOnce)

#guard (named knightCounter "Knight of Wundagore").status.plusOnePlusOne == 1
#guard logContains knightMissing "no longer in play"

/- Invisible Woman may create a 0/4 Wall with defender. Declining creates none. -/
def sueBoard : Game :=
  addPermanent afterDraw invisibleWomanSueStorm me me

def sueOffer : Game :=
  let src := named sueBoard "Invisible Woman, Sue Storm"
  resolve sueBoard (resource Effect.resourcePlusOneOnHeroesCreateWall) (some src.id)

def sueDeclined : Game :=
  mustApply sueOffer me .decline

def sueWall : Game :=
  mustApply sueOffer me .accept

#guard
  match sueOffer.pending with
  | .resolutionChoice _ (.chooseBool ..) =>
    logContains sueOffer "may create a 0/4 Wall"
  | _ => false
#guard tokensNamed sueDeclined "Wall" == 0
#guard
  let tok := named sueWall "Wall"
  tokensNamed sueWall "Wall" == 1 &&
    sueWall.power tok == 0 && sueWall.toughness tok == 4 &&
    sueWall.hasDefender tok

end Mtg.Engine.ResourceTests

/-! ## Consolidated from `ThisAttack.lean` -/

/-!
# Unified attack triggers

Ant-Man and Grim Reaper pay into a reflexive ability. Iron Man draws when
an artifact entered. Thor blinks a nontoken. Whiplash drains for Equipment.
Viv draws at power 4. Luke Cage gets +2/+0 and indestructible.
-/

namespace Mtg.Engine.ThisAttackTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def me : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def resolve (g : Game) (ab : TriggeredAbility) (sourceId : Option ObjectId := none)
    (targets : Array Target := #[]) (lastKnownPower : Option Int := none) : Game :=
  g.applyTriggeredAbility me ab sourceId targets #[] lastKnownPower

def named (g : Game) (name : String) : GameObject :=
  namedPermanent g name

def hand (g : Game) : Nat :=
  (g.player me).hand.size

/- The attack triggers carry unified `Instruction` bodies and keep their Oracle lines. -/

/- Ant-Man may pay {1}. Declining queues nothing. Paying queues the
+1/+1 counter. -/
def antManOffer : Game :=
  let g := addPermanent afterDraw antManColonyCommander me me
  resolve g (TriggeredAbility.onThisAttack Effect.thisAttackMayPayPlusOne)
    (some (named g "Ant-Man, Colony Commander").id)

#guard
  match antManOffer.pending with
  | .resolutionChoice q (.chooseBool _ (some cs) ..) =>
    q == me && cs.mana.symbols == #[.generic 1]
  | _ => false

def antManDeclines : Game :=
  mustApply antManOffer me .decline

#guard antManDeclines.pending == .none &&
  !antManDeclines.stack.any (fun e => (antManDeclines.findObject? e.objectId).any (·.isReflexive)) &&
  logContains antManDeclines "isn't paid"

def antManPays : Game :=
  let g := antManOffer.addMana me (.colored .green) 1
  let g := mustApply g me .accept
  passBoth (mustApply g me (.target (Target.permanent (named g "Ant-Man, Colony Commander").id)))

#guard !antManPays.stack.any (fun e => (antManPays.findObject? e.objectId).any (·.isReflexive)) &&
  (named antManPays "Ant-Man, Colony Commander").status.plusOnePlusOne == 1

/- Grim Reaper may pay {3}{B}. The return is the reflexive ability. -/
def reaperOffer : Game :=
  let g := addPermanent afterDraw grimReaperLethalLegionnaire me me
  resolve g (TriggeredAbility.onThisAttack Effect.thisAttackPayReturnAttacking)
    (some (named g "Grim Reaper, Lethal Legionnaire").id)

#guard
  match reaperOffer.pending with
  | .resolutionChoice q (.chooseBool _ (some cs) ..) =>
    q == me && cs.mana.symbols == #[.generic 3, .colored .black]
  | _ => false

/- Iron Man's draw is an intervening if: it does not trigger without an
artifact, and it draws when one entered. -/
def ironQuiet : Bool :=
  let g := addPermanent afterDraw ironManMasterOfMachines me me
  let iron := named g "Iron Man, Master of Machines"
  let ab := TriggeredAbility.onThisAttack Effect.thisAttackIfArtifactEnteredDraw
  let skipped := !g.triggerConditionHolds me ab none (some iron)
  let hand0 := hand g
  let g := resolve g ab (some iron.id)
  skipped && hand g == hand0 &&
    logContains g "No artifact entered"

def ironDraws : Bool :=
  let g := addPermanent afterDraw ironManMasterOfMachines me me
  let g := g.record (GameEvent.moved g.turnNumber
    { id := some ⟨40⟩, controller := some me, owner := me, types := #[.artifact] }
    (.hand me) .battlefield (cause := .oneShotEffect none none (some me)))
  let iron := named g "Iron Man, Master of Machines"
  let ab := TriggeredAbility.onThisAttack Effect.thisAttackIfArtifactEnteredDraw
  let hand0 := hand g
  let g := resolve g ab (some iron.id)
  g.triggerConditionHolds me ab none (some iron) && hand g == hand0 + 1

#guard ironQuiet
#guard ironDraws

/- Viv draws only when her power is 4 or greater, including last-known power. -/
def vivSmall : Bool :=
  let g := addPermanent afterDraw vivVisionTeenSynthezoid me me
  let viv := named g "Viv Vision, Teen Synthezoid"
  let hand0 := hand g
  let g := resolve g (TriggeredAbility.onThisAttack Effect.thisAttackDrawIfPower4) (some viv.id)
  hand g == hand0 && logContains g "not 4 or greater"

#guard vivSmall

def vivLeft : Bool :=
  let g := addPermanent afterDraw vivVisionTeenSynthezoid me me
  let viv := named g "Viv Vision, Teen Synthezoid"
  let g := g.addPlusOnePlusOneTo viv 2
  let pw := g.power (named g "Viv Vision, Teen Synthezoid")
  let hand0 := hand g
  let (g, _) := g.move (named g "Viv Vision, Teen Synthezoid").id (.graveyard me) none
  let g := resolve g (TriggeredAbility.onThisAttack Effect.thisAttackDrawIfPower4)
    (some viv.id) #[] (some pw)
  pw ≥ 4 && hand g == hand0 + 1

#guard vivLeft

/- Whiplash does nothing while unequipped. Equipped, each opponent loses
that many life and Whiplash's controller gains it. A source that left uses
the last-known count. -/
def whipBare : Bool :=
  let g := addPermanent afterDraw whiplashVengefulEngineer me me
  let life := (g.player opp).life
  let you := (g.player me).life
  let g := resolve g (TriggeredAbility.onThisAttack Effect.thisAttackEquippedDrain)
    (some (named g "Whiplash, Vengeful Engineer").id)
  (g.player opp).life == life && (g.player me).life == you &&
    logContains g "isn't equipped"

#guard whipBare

def whipEquipped : Bool :=
  let g := addPermanent (addPermanent afterDraw whiplashVengefulEngineer me me)
    captainAmericaSShield me me
  let whip := named g "Whiplash, Vengeful Engineer"
  let shield := named g "Captain America's Shield"
  let g := g.attachSourceTo shield whip
  let n := g.attachedEquipmentCount (named g "Whiplash, Vengeful Engineer")
  let life := (g.player opp).life
  let you := (g.player me).life
  let g := resolve g (TriggeredAbility.onThisAttack Effect.thisAttackEquippedDrain)
    (some whip.id)
  n == 1 && (g.player opp).life + n == life && (g.player me).life == you + n

#guard whipEquipped

def whipLeft : Bool :=
  let g := addPermanent (addPermanent (addPermanent afterDraw whiplashVengefulEngineer me me)
    captainAmericaSShield me me) falconSWingHarness me me
  let whip := named g "Whiplash, Vengeful Engineer"
  let eq1 := named g "Captain America's Shield"
  let eq2 := named g "Falcon's Wing Harness"
  let g := (g.attachSourceTo eq1 whip).attachSourceTo (g.object! eq2.id) (g.object! whip.id)
  let life := (g.player opp).life
  let you := (g.player me).life
  let (g, _) := g.move whip.id (.graveyard me) none
  let g := resolve g (TriggeredAbility.onThisAttack Effect.thisAttackEquippedDrain)
    (some whip.id)
  (g.player opp).life + 2 == life && (g.player me).life == you + 2

#guard whipLeft

/- Luke Cage gets +2/+0 and indestructible until end of turn. -/
def luke : Game :=
  let g := addPermanent afterDraw lukeCagePowerMan me me
  resolve g (TriggeredAbility.onThisAttack Effect.thisAttackAttacksAlonePlus2Indestructible)
    (some (named g "Luke Cage, Power Man").id)

#guard luke.pumpOf (named luke "Luke Cage, Power Man") == (2, 0) &&
  KeywordAbility.hasIndestructible (luke.currentKeywords (named luke "Luke Cage, Power Man"))

end Mtg.Engine.ThisAttackTests

/-! ## Consolidated from `TriggerFight.lean` -/

/-!
# Unified fight and bite instructions (`DamageOp.fight`)

The source fighting up to one other target creature (`Effect.enterFightUpToOne`),
one-way power damage (`DamageOp.fight ... true`), and Thorin's attach-Equipment
reflexive trigger (`Effect.triggerAttachEquipmentThenFight`) all execute through
`Game/Interpreter.lean`.
-/

namespace Mtg.Engine.TriggerFightTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def alpha : CardDef := creature "Alpha" ManaCost.empty #[] 2 4
def beta : CardDef := creature "Beta" ManaCost.empty #[] 3 4
def blade : CardDef := {
  name := "Thorin's Blade"
  types := #[.artifact]
  subtypes := #[.equipment]
}

def stepEffect (g : Game) (e : Effect)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[]) : Game :=
  g.applyTriggeredAbility caster (TriggeredAbility.mkTrigger .thisEnters e) sourceId targets

def pid (g : Game) (name : String) : ObjectId :=
  match g.battlefield.find? (·.name == name) with
  | some o => o.id
  | none => panic! s!"missing {name}"

def damageOf (g : Game) (name : String) : Int :=
  match g.objects.find? (·.name == name) with
  | some o => o.status.damage
  | none => panic! s!"missing {name}"

def board : Game :=
  addPermanent (addPermanent afterDraw alpha caster caster) beta opp opp

def oneWayBite : Effect :=
  { targets := TargetSpec.creature.asUpTo 1
    body := .damage (.fight .this (.target 0) true) }

/- The source and the announced creature each deal damage equal to their
power. Choosing none fights nothing. -/
#guard
  let g0 := board
  let g := stepEffect g0 Effect.enterFightUpToOne (some (pid g0 "Alpha"))
    #[Target.permanent (pid g0 "Beta")]
  damageOf g "Alpha" == 3 && damageOf g "Beta" == 2 &&
    g.pending == g0.pending

#guard
  let g0 := board
  let g := stepEffect g0 Effect.enterFightUpToOne (some (pid g0 "Alpha"))
  damageOf g "Alpha" == 0 && damageOf g "Beta" == 0 &&
    g.pending == g0.pending && !(logContains g "no longer")

/- A missing source, a source that has left, and a target that has left
each fight nothing. -/
#guard
  let g0 := board
  let g := stepEffect g0 Effect.enterFightUpToOne none #[Target.permanent (pid g0 "Beta")]
  damageOf g "Beta" == 0

#guard
  let g0 := board
  let (g1, alphaId) := g0.move (pid g0 "Alpha") (.graveyard caster) none
  let g := stepEffect g1 Effect.enterFightUpToOne (some alphaId)
    #[Target.permanent (pid g0 "Beta")]
  damageOf g "Beta" == 0 && damageOf g "Alpha" == 0

#guard
  let g0 := board
  let betaId := pid g0 "Beta"
  let (g1, _) := g0.move betaId (.graveyard opp) none
  let g := stepEffect g1 Effect.enterFightUpToOne (some (pid g0 "Alpha"))
    #[Target.permanent betaId]
  logContains g "The target is no longer" && damageOf g "Alpha" == 0

#guard
  let g0 := board
  let g := stepEffect g0 Effect.enterFightUpToOne (some (pid g0 "Alpha"))
    #[Target.permanent ⟨99999⟩]
  logContains g "The target is no longer" && damageOf g "Alpha" == 0 &&
    damageOf g "Beta" == 0

/- One-way bite deals damage equal to source's power without dealing damage back. -/
#guard
  let g0 := board
  let g := stepEffect g0 oneWayBite (some (pid g0 "Alpha"))
    #[Target.permanent (pid g0 "Beta")]
  damageOf g "Alpha" == 0 && damageOf g "Beta" == 2

/- Thorin: attaching Equipment queues a reflexive trigger that deals the host's
power to up to one target creature. Declining to attach queues nothing. -/
#guard
  let g0 := addPermanent board blade caster caster
  let alphaId := pid g0 "Alpha"
  let betaId := pid g0 "Beta"
  let bladeId := pid g0 "Thorin's Blade"
  let offered := g0.applyTriggeredAbility caster .onEnterAttachEquipmentThenFight none
    #[Target.permanent alphaId]
  let attached := mustApply offered caster (.choosePermanents #[bladeId])
  let chosen := mustApply attached caster (.target (.permanent betaId))
  let resolved := passBoth chosen
  (match attached.pending with | .chooseTargets p => p == caster | _ => false) &&
    damageOf resolved "Beta" == 2 && damageOf resolved "Alpha" == 0 &&
    logContains resolved "reflexive ability is put on the stack"

#guard
  let g0 := addPermanent board blade caster caster
  let alphaId := pid g0 "Alpha"
  let offered := g0.applyTriggeredAbility caster .onEnterAttachEquipmentThenFight none
    #[Target.permanent alphaId]
  let declined := mustApply offered caster .decline
  declined.pending == .none && declined.stack.size == g0.stack.size &&
    damageOf declined "Alpha" == 0 && damageOf declined "Beta" == 0 &&
    !(logContains declined "reflexive")

/- Printed phrases and notations stay intact. -/
#guard TriggeredAbility.resolutionPhrase Effect.enterFightUpToOne ==
  "this permanent fights up to one other target creature"
#guard TriggeredAbility.toNotation .onEnterAttachEquipmentThenFight ==
  "When this permanent enters, attach Equipment you control (chosen) to target creature you control. If you do, when you do, that permanent deals damage equal to its power to up to one target creature."

end Mtg.Engine.TriggerFightTests

/-! ## Consolidated from `Watch.lean` -/

/-!
# Unified watch triggers

Each watch trigger carries a unified `Instruction` body and renders its
Oracle sentence.
-/

namespace Mtg.Engine.WatchTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def me : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def resolve (g : Game) (ab : TriggeredAbility) (sourceId : Option ObjectId := none)
    (targets : Array Target := #[]) (lastKnownPower : Option Int := none) : Game :=
  g.applyTriggeredAbility me ab sourceId targets #[] lastKnownPower

def named (g : Game) (name : String) : GameObject :=
  namedPermanent g name

def onWatch (e : Effect) : TriggeredAbility :=
  TriggeredAbility.onWatch e

/- All watch triggers map to their unified `Instruction` bodies and keep their Oracle lines. -/

#guard (toString TriggeredAbility.watchJusticeBounce).contains "returned to its owner's hand"
#guard (toString (onWatch Effect.watchHulk)).contains "additional combat phase"
#guard (toString (onWatch Effect.watchHawkeyeModes)).contains "choose up to that many"

/- Justice puts a +1/+1 counter on the source. A draw trigger draws one card.
A declined token-enter draw leaves the hand unchanged. A creature attacking
alone gains first strike and menace. -/
def justiceCounter : Game :=
  let g := addPermanent afterDraw grizzlyBears me me
  resolve g TriggeredAbility.watchJusticeBounce (some (named g "Grizzly Bears").id)

#guard (named justiceCounter "Grizzly Bears").status.plusOnePlusOne == 1

def merfolkDraw : Game :=
  resolve afterDraw (onWatch Effect.watchMerfolkAttackDraw) none

#guard (merfolkDraw.player me).hand.size == (afterDraw.player me).hand.size + 1

def declinedTokenDraw : Game :=
  mustApply (resolve afterDraw (onWatch Effect.watchTokensEnterMayDraw) none) me .decline

#guard (declinedTokenDraw.player me).hand.size == (afterDraw.player me).hand.size &&
  logContains declinedTokenDraw "declines"

def aloneKeywords : Game :=
  let g := addPermanent afterDraw grizzlyBears me me
  let bears := named g "Grizzly Bears"
  let g := g.markAttacking bears.id (some (.player opp))
  resolve g (onWatch Effect.watchAttacksAloneFirstStrikeMenace)
    (some (named g "Grizzly Bears").id)

#guard
  let o := named aloneKeywords "Grizzly Bears"
  aloneKeywords.hasFirstStrike o && aloneKeywords.hasMenace o

end Mtg.Engine.WatchTests

/-! ## Consolidated from `YouAttack.lean` -/

/-!
# Unified “whenever you attack” triggers

The Kingpin may pay 2 life so creatures assign combat damage equal to
toughness. Daredevil may exile the top card, pump when it is a Hero, and
play it this turn. Cosmic Cube looks at the top six and may cast one.
-/

namespace Mtg.Engine.YouAttackTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def me : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def resolve (g : Game) (ab : TriggeredAbility) (sourceId : Option ObjectId := none)
    (targets : Array Target := #[]) : Game :=
  g.applyTriggeredAbility me ab sourceId targets

def named (g : Game) (name : String) : GameObject :=
  namedPermanent g name

def lookedId (g : Game) (name : String) : Option ObjectId :=
  match g.pending with
  | .resolutionChoice _ (.castDuringResolution { eligible := ids, isLookedLibrary := true, .. }) =>
    ids.find? (fun id => (g.findObject? id).any (·.name == name))
  | _ => none

def exiled (g : Game) (name : String) : Option GameObject :=
  g.objects.find? (fun o => o.zone == .exile && o.name == name)

/- The “whenever you attack” triggers carry unified `Instruction` bodies and keep their Oracle lines. -/
#guard TriggeredAbility.youAttackingPay2LifeToughness.toNotation.contains "pay 2 life"
#guard TriggeredAbility.youAttackingExileTopHeroPump.toNotation.contains "exile the top card"
#guard TriggeredAbility.youAttackingLookSixCast.toNotation.contains "top 6 cards"

/- The Kingpin may pay 2 life. Declining and being unable to pay leave
power and combat damage alone. Paying does not change power; a 1/5 assigns
5, and a 2/2 still assigns 2. -/
def kingpinBoard : Game :=
  let g := addPermanent afterDraw theKingpinOfCrime me me
  let g := addPermanent g grizzlyBears me me
  let kp := named g "The Kingpin of Crime"
  g.markAttacking kp.id (some (.player opp))

def kingpinOffer : Game :=
  let kp := named kingpinBoard "The Kingpin of Crime"
  resolve kingpinBoard
    (TriggeredAbility.onYouAttacking Effect.youAttackingPay2LifeToughness) (some kp.id)

#guard
  match kingpinOffer.pending with
  | .resolutionChoice q (.chooseBool ..) => q == me
  | _ => false

def kingpinDeclines : Game :=
  mustApply kingpinOffer me .decline

#guard kingpinDeclines.pending == .none &&
  kingpinDeclines.assignCombatDamageEqualToughness == none &&
  (kingpinDeclines.player me).life == (kingpinBoard.player me).life &&
  logContains kingpinDeclines "wasn't paid"

def kingpinPays : Game :=
  mustApply kingpinOffer me .accept

#guard
  let kp := named kingpinPays "The Kingpin of Crime"
  let bears := named kingpinPays "Grizzly Bears"
  kingpinPays.power kp == 1 && kingpinPays.toughness kp == 5 &&
    kingpinPays.combatDamageAmount kp == 5 &&
    kingpinPays.combatDamageToAssign kp true == 5 &&
    kingpinPays.combatDamageAmount bears == 2 &&
    (kingpinPays.player me).life + 2 == (kingpinBoard.player me).life &&
    kingpinPays.assignCombatDamageEqualToughness == some me

def kingpinCantPay : Game :=
  let g := kingpinBoard.setLifeTotal me 1
  let kp := named g "The Kingpin of Crime"
  resolve g (TriggeredAbility.onYouAttacking Effect.youAttackingPay2LifeToughness)
    (some kp.id)

#guard kingpinCantPay.pending == .none &&
  kingpinCantPay.assignCombatDamageEqualToughness == none &&
  (kingpinCantPay.player me).life == 1 &&
  logContains kingpinCantPay "wasn't paid"

/- Daredevil may exile the top card. A non-Hero is playable without the
pump. A Hero pumps +2/+1 and is still playable. Declining exiles nothing.
A source that has left still exiles a Hero, without a pump. -/
def daredevilOffer (top : CardDef) : Game :=
  let g := addPermanent afterDraw daredevilManWithoutFear me me
  let g := addToLibraryTop g top me
  let dd := named g "Daredevil, Man Without Fear"
  resolve g (TriggeredAbility.onYouAttacking Effect.youAttackingExileTopHeroPump)
    (some dd.id)

#guard
  match (daredevilOffer lightningBolt).pending with
  | .resolutionChoice q (.chooseBool ..) => q == me
  | _ => false

def daredevilDeclines : Game :=
  mustApply (daredevilOffer lightningBolt) me .decline

#guard (daredevilDeclines.player me).library.size ==
    ((daredevilOffer lightningBolt).player me).library.size &&
  daredevilDeclines.pumpOf (named daredevilDeclines "Daredevil, Man Without Fear") == (0, 0) &&
  logContains daredevilDeclines "doesn't exile"

def daredevilBolt : Game :=
  mustApply (daredevilOffer lightningBolt) me .accept

#guard
  match exiled daredevilBolt "Lightning Bolt" with
  | some o =>
    daredevilBolt.mayPlayFromExile me o &&
      daredevilBolt.pumpOf (named daredevilBolt "Daredevil, Man Without Fear") == (0, 0)
  | none => false

def daredevilHero : Game :=
  mustApply (daredevilOffer mistyKnightHeroForHire) me .accept

#guard
  match exiled daredevilHero "Misty Knight, Hero for Hire" with
  | some o =>
    daredevilHero.mayPlayFromExile me o &&
      daredevilHero.pumpOf (named daredevilHero "Daredevil, Man Without Fear") == (2, 1)
  | none => false

def daredevilLeft : Game :=
  let g := addPermanent afterDraw daredevilManWithoutFear me me
  let g := addToLibraryTop g mistyKnightHeroForHire me
  let dd := named g "Daredevil, Man Without Fear"
  let (g, _) := g.move dd.id (.graveyard me) none
  let g := resolve g
    (TriggeredAbility.onYouAttacking Effect.youAttackingExileTopHeroPump) (some dd.id)
  mustApply g me .accept

#guard
  match exiled daredevilLeft "Misty Knight, Hero for Hire" with
  | some o =>
    daredevilLeft.mayPlayFromExile me o &&
      logContains daredevilLeft "no longer on the battlefield" &&
      !(daredevilLeft.battlefield.any (·.name == "Daredevil, Man Without Fear"))
  | none => false

def daredevilEmpty : Game :=
  let g := addPermanent afterDraw daredevilManWithoutFear me me
  let g := emptyLibrary g me
  let dd := named g "Daredevil, Man Without Fear"
  let g := resolve g
    (TriggeredAbility.onYouAttacking Effect.youAttackingExileTopHeroPump) (some dd.id)
  mustApply g me .accept

#guard (daredevilEmpty.player me).library.isEmpty &&
  daredevilEmpty.pumpOf (named daredevilEmpty "Daredevil, Man Without Fear") == (0, 0) &&
  logContains daredevilEmpty "no cards"

/- Cosmic Cube looks at six cards. The mana-value limit is the greatest
power among attacking creatures. An empty library looks at nothing.
Declining puts the cards back. A cheap spell can be cast as it resolves;
a more expensive one cannot. -/
def cubeBoard (attacking : Bool) : Game :=
  let g := addPermanent afterDraw cosmicCube me me
  let g := addPermanent g grizzlyBears me me
  if attacking then
    let bears := named g "Grizzly Bears"
    g.markAttacking bears.id (some (.player opp))
  else g

def cubeLook (attacking : Bool) : Game :=
  let g := cubeBoard attacking
  let g := addToLibraryTop g hillGiant me
  let g := addToLibraryTop g mountain me
  let g := addToLibraryTop g lightningBolt me
  let cube := named g "Cosmic Cube"
  resolve g (TriggeredAbility.onYouAttacking Effect.youAttackingLookSixCast)
    (some cube.id)

def cubeQuiet : Game := cubeLook false
def cubeAttacking : Game := cubeLook true

#guard
  match cubeQuiet.pending with
  | .resolutionChoice p (.castDuringResolution { eligible := ids, maxManaValue? := some maxMv, isLookedLibrary := true, .. }) =>
    p == me && maxMv == 0 && ids.size == 6
  | _ => false

#guard
  match cubeAttacking.pending with
  | .resolutionChoice p (.castDuringResolution { eligible := ids, maxManaValue? := some maxMv, isLookedLibrary := true, .. }) =>
    p == me && maxMv == 2 && ids.size == 6 &&
      (lookedId cubeAttacking "Lightning Bolt").isSome &&
      (lookedId cubeAttacking "Hill Giant").isSome
  | _ => false

def cubeEmpty : Game :=
  let g := cubeBoard true
  let g := emptyLibrary g me
  let cube := named g "Cosmic Cube"
  resolve g (TriggeredAbility.onYouAttacking Effect.youAttackingLookSixCast)
    (some cube.id)

#guard cubeEmpty.pending == .none && logContains cubeEmpty "No cards to look at"

def cubeDeclines : Game :=
  mustApply cubeAttacking me .decline

#guard cubeDeclines.pending == .none &&
  cubeDeclines.objects.any (fun o =>
    o.zone == .library me && o.name == "Lightning Bolt") &&
  logContains cubeDeclines "declines to cast" &&
  logContains cubeDeclines "on the bottom"

def cubeCasts : Game :=
  match lookedId cubeAttacking "Lightning Bolt" with
  | some bolt =>
    let g := mustApply cubeAttacking me (.cast bolt)
    mustApply g me (.target (.player opp))
  | none => cubeAttacking

#guard cubeCasts.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack) &&
  logContains cubeCasts "on the bottom"

def cubeTooBig : Bool :=
  match lookedId cubeAttacking "Hill Giant" with
  | none => false
  | some giant =>
    match cubeAttacking.apply me (.cast giant) with
    | .error msg => mentions msg "mana value is greater"
    | .ok _ => false

#guard cubeTooBig

end Mtg.Engine.YouAttackTests
end
