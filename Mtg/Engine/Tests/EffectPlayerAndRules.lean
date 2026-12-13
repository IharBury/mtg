import Mtg.Engine.Tests.Builders
import Mtg.Engine.Fixture
import Mtg.Engine.Catalog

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
  "destroy artifact or enchantment an opponent controls. You gain life equal to the number of cards moved this way"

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
