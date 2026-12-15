import Mtg.Engine.Rng
import Mtg.Engine.Game.Interpreter
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Catalog
import Mtg.Engine.Fixture
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common
import Mtg.Engine.Rules
import Mtg.Engine.Catalog.RealityFractureCommander

/-! ## Consolidated from `GameGuards.lean` -/

section
/-!
# Game compile-time guards

Relocated out of precompiled `Mtg.Engine.Game` modules so `Game` builds
without elaboration-time `#guard` work on the critical path.
-/

/-! ### From `Mtg/Engine/Rng.lean` -/

namespace Mtg.Engine.Rng

#guard
  let (rng, a) := (Rng.ofSeed 1).shuffle (Rng.ofSeed_ne_zero 1) (Array.range 5)
  a.size == 5 && a.toList.eraseDups.length == 5 && rng.state != 0

end Mtg.Engine.Rng

/-! ### From `Mtg/Engine/Deck.lean` -/

namespace Mtg.Engine

#guard Format.constructed.minDeckSize == 60
#guard Format.limited.minDeckSize == 40

end Mtg.Engine

/-! ### From `Mtg/Engine/Game/Status.lean` -/

namespace Mtg.Engine

#guard
  let s : Status := ({ damage := 3 } : Status).withCounterBag #[(.plusOnePlusOne, 2)]
  s.hasCounters && s.plusOnePlusOne == 2
#guard !({} : Status).hasCounters

end Mtg.Engine

/-! ### From `Mtg/Engine/Game/Object.lean` -/

namespace Mtg.Engine.GameObject

#guard
  let tok : GameObject :=
    { id := ⟨0⟩, printed := { name := "Wolf", types := #[], isToken := true },
      owner := ⟨0⟩, zone := .battlefield }
  tok.nameWithToken == "Wolf (token)"
#guard
  let card : GameObject :=
    { id := ⟨1⟩, printed := { name := "Grizzly Bears", types := #[] },
      owner := ⟨0⟩, zone := .battlefield }
  card.nameWithToken == "Grizzly Bears"

end Mtg.Engine.GameObject

/-! ### From `Mtg/Engine/Game/Start.lean` -/

namespace Mtg.Engine

#guard Format.constructed.minDeckSize == 60

/-! ### Phase 11: Total `ExprFold`/`AstFold`/`AstTransform` Walkers in `Layers/Base` & `Interpreter` -/

-- `predMentionsKeyword` / `condMentionsKeyword` / `objFilterMentionsKeyword` and
-- `predReadsPT` / `condReadsPT` / `objFilterReadsPT` cover previously omitted `Expr` arms.
#guard
  let flyPred : ObjectPred := .hasKeyword (.simple .flying)
  let powPred : ObjectPred := .stat .power .ge (.const 3)
  let flyObjs : ObjectExpr := .inZones .battlefield flyPred
  let powObjs : ObjectExpr := .inZones .battlefield powPred
  let randPowPlayer : PlayerExpr :=
    .randomPlayer { relation := .opponent, pred := .controls { zones := .battlefield, pred := powPred } (.const 1) }
  let ownerPowFilter : ObjectFilter :=
    { zones := { zones := #[.battlefield], owner := .ofPlayer randPowPlayer }, pred := .hasType .creature }
  Game.condMentionsKeyword (.cmp .ge (.manaSpent flyObjs) (.const 1)) &&
    Game.condMentionsKeyword (.cmp .ge (.castCount .kicked flyObjs) (.const 1)) &&
    Game.condMentionsKeyword (.exists (.filter .this flyPred)) &&
    Game.condMentionsKeyword (.exists (.linkedExile flyObjs)) &&
    Game.condMentionsKeyword (.exists (.linkedObjects flyObjs)) &&
    Game.condMentionsKeyword (.exists (.targetsOf flyObjs)) &&
    Game.condMentionsKeyword (.allShare flyObjs .color) &&
    Game.condMentionsKeyword (.turnHistory (.eventOccurredThisTurn .you (.permanentEntered flyPred))) &&
    !Game.condMentionsKeyword (.allShare powObjs .color) &&
    Game.condReadsPT (.cmp .ge (.manaSpent powObjs) (.const 1)) &&
    Game.condReadsPT (.cmp .ge (.castCount .kicked powObjs) (.const 1)) &&
    Game.condReadsPT (.exists (.linkedObjects powObjs)) &&
    Game.condReadsPT (.exists (.targetsOf powObjs)) &&
    Game.condReadsPT (.playerPred randPowPlayer .any) &&
    Game.condReadsPT (.allShare powObjs .color) &&
    Game.condReadsPT (.turnHistory (.eventOccurredThisTurn .you (.permanentDied powPred 1))) &&
    Game.objFilterReadsPT ownerPowFilter &&
    !Game.condReadsPT (.allShare flyObjs .color)

-- `Game.resolveFromStepPred` / `resolveFromStepProtectionQuality` / `resolveFromStepQualityFilter`
-- resolve `.fromStep` refs inside `.hasColor` and nested `ObjectPred` subtrees.
#guard
  let env : EvalEnv := {
    controller := ⟨0⟩
    stepEnv := #[(⟨0⟩, {
      chosenSubtype? := some .elf
      chosenColor? := some .green
      chosenParity? := some true
    })]
  }
  let nestedPred : ObjectPred :=
    .all #[
      .hasColor (.fromStep ⟨0⟩),
      .hasAttachment {
        zones := .battlefield
        pred := .all #[.hasSubtype (.fromStep ⟨0⟩), .statParity .manaValue (.fromStep ⟨0⟩)]
      }
    ]
  let expectedPred : ObjectPred :=
    .all #[
      .hasColor (.literal .green),
      .hasAttachment {
        zones := .battlefield
        pred := .all #[.hasSubtype (.literal .elf), .statParity .manaValue .odd]
      }
    ]
  Game.resolveFromStepPred env nestedPred == expectedPred &&
    Game.resolveFromStepProtectionQuality env
      (.quality (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.fromStep ⟨0⟩) })) ==
      .quality (.hasAttachment { zones := .battlefield, pred := .hasSubtype (.literal .elf) }) &&
    Game.resolveFromStepQualityFilter env
      (.objectPred (.shares .color (.inZones .battlefield (.hasColor (.fromStep ⟨0⟩))))) ==
      .objectPred (.shares .color (.inZones .battlefield (.hasColor (.literal .green))))

-- `Game.hasNthResolutionCheck` reaches nested conditions while skipping nested abilities.
#guard
  let nthCond : Condition := .turnHistory (.nthResolutionThisTurn 2)
  let inModalAlt : Instruction :=
    .chooseModes {
      altCountIf? := some (nthCond, .const 1, .const 2)
      modes := #[{ body := .noop }]
    }
  let inGrantPerm : Instruction :=
    .moveZone .this .exile .exile {
      grantPlayPerm? := some { duration := .untilEndOfTurn, condition? := some nthCond }
    }
  let inDelayed : Instruction :=
    .installEffect (.createDelayedTrigger {
      pattern := .stepEachEndStep
      effect := { body := .ifCond nthCond (.life (.gain .you (.const 1))) .noop }
    })
  let inReflexive : Instruction :=
    .queueReflexiveTrigger {
      word := .when
      pattern := .thisEnters
      effect := { body := .ifCond nthCond (.life (.gain .you (.const 1))) .noop }
    }
  let inGrantedAct : Instruction :=
    .installEffect (.applyContinuous .untilEndOfTurn .this (.grantActivated #[{
      cost := CostSpec.tapOnly
      effect := { body := .ifCond nthCond (.life (.gain .you (.const 1))) .noop }
    }]))
  Game.hasNthResolutionCheck inModalAlt &&
    Game.hasNthResolutionCheck inGrantPerm &&
    !Game.hasNthResolutionCheck inDelayed &&
    !Game.hasNthResolutionCheck inReflexive &&
    !Game.hasNthResolutionCheck inGrantedAct

-- `Game.freezeReflexiveTargetEffect` freezes `.objectStat .manaValue .triggerSubject`
-- across nested predicates, `anyTarget (.filtered ...)`, `groupConstraint?`, and `altDomainIf?`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let spellDef : CardDef := {
    name := "Test Four-Drop"
    manaCost := ManaCost.ofGenericAndColors 2 [.blue, .blue]
    types := #[.instant]
  }
  let spellObj : GameObject := {
    id := ⟨42⟩, printed := spellDef, owner := p0, controller := some p0, zone := .stack
  }
  let g : Game := {
    players := #[{ id := p0, name := "P0" }]
    objects := #[spellObj]
  }
  let g := g.withObjects g.objects
  let env : EvalEnv := { controller := p0, triggerSubjectId := some spellObj.id }
  let mvTrig : ValueExpr := .objectStat .manaValue .triggerSubject
  let eff : Effect := {
    targets := TargetSpec.single {
      domain := .anyTarget (.filtered
        (.hasAttachment { zones := .battlefield, pred := .stat .manaValue .le mvTrig }) .any)
      groupConstraint? := some (.totalManaValueAtMost mvTrig)
      altDomainIf? := some (
        .cmp .le mvTrig (.const 5),
        .object .battlefield (.stat .manaValue .le (.binary .add mvTrig (.const 1)))
      )
    }
    body := .noop
  }
  let frozen := Game.freezeReflexiveTargetEffect g env eff
  match frozen.targets.slots[0]? with
  | some sl =>
    sl.domain == .anyTarget (.filtered
      (.hasAttachment { zones := .battlefield, pred := .stat .manaValue .le (.const 4) }) .any) &&
    sl.groupConstraint? == some (.totalManaValueAtMost (.const 4)) &&
    sl.altDomainIf? == some (
      .cmp .le (.const 4) (.const 5),
      .object .battlefield (.stat .manaValue .le (.binary .add (.const 4) (.const 1)))
    )
  | none => false

end Mtg.Engine
end

/-! ## Consolidated from `Tap.lean` -/

section
/-!
# Unified tap instructions (`Instruction.tap` / `PermanentOp.setTapped`)

Any number of untapped Humans (with follow-up draw via `stepEnv`), the
enchanted creature (with counter removal), and the announced permanent while
it is on the battlefield (with lose-all-abilities while source remains) all
execute through `Game/Interpreter.lean`.
-/

namespace Mtg.Engine.TapTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

def caster : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def stepEffect (g : Game) (e : Effect)
    (sourceId : Option ObjectId := none) (targets : Array Target := #[]) : Game :=
  let g :=
    if g.continuations.isEmpty then
      g.change (.pushContinuationFrame { resolvingContext := some (sourceId, caster) })
    else g
  g.applyTriggeredAbility caster (TriggeredAbility.mkTrigger .thisEnters e) sourceId targets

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

def handSize (g : Game) : Nat :=
  (g.player caster).hand.size

def attach (g : Game) (aura host : String) : Game :=
  let a := obj g aura
  g.record (GameEvent.attached g.turnNumber (g.snapshot a) (pid g host) (cause := .gameRule .staticAbility))

def folk : CardDef := creature "Townsfolk" ManaCost.empty #[.human] 1 1
def scout : CardDef := creature "Scout" ManaCost.empty #[.human] 1 1
def bear : CardDef := creature "Bear" ManaCost.empty #[] 2 2
def foe : CardDef := creature "Foe" ManaCost.empty #[.human] 2 2
def grasp : CardDef := enchantment "Grasp" ManaCost.empty ""
def hawk : CardDef :=
  creature "Hawk" ManaCost.empty #[] 1 1 (keywords := #[Keyword.flying])
def wasp : CardDef := creature "Wasp" ManaCost.empty #[] 1 1

def tapHumansOnly : Effect :=
  { body := .permanent (.setTapped
      (.inZones .battlefield (.all #[.hasSubtype (.literal .human), .controlledBy .you, .tapped false]))
      true (choice? := some { chooser := .controller, count := .anyNumber })) }

def tapEnchantedOnly : Effect :=
  { body := Instruction.tap .attachedHost }

def tapTargetOnly : Effect :=
  { targets := TargetSpec.creature.asUpTo 1, body := Instruction.tap (.target 0) }

def village : Game :=
  let g := addPermanent afterDraw folk caster caster
  let g := addPermanent g scout caster caster
  addPermanent g bear caster caster

def offered : Game :=
  stepEffect village Effect.triggerTapHumansDraw

def rejects (g : Game) (ids : Array ObjectId) (needle : String) : Bool :=
  match g.apply caster (.choosePermanents ids) with
  | .error e => mentions e needle
  | .ok _ => false

/- Choosing Humans records the later draw. None, and declining, draw nothing.
A choice that is not an untapped Human you control is refused. -/
#guard
  (match offered.pending with | .resolutionChoice p (.chooseObjects ..) => p == caster | _ => false) &&
    offered.topInterp?.isSome &&
    handSize offered == handSize village &&
    logContains offered "may tap any number of untapped Humans"

#guard
  let g := stepEffect village tapHumansOnly
  match g.pending with | .resolutionChoice p (.chooseObjects ..) => p == caster | _ => false

#guard
  let g := mustApply offered caster (.choosePermanents #[
    pid offered "Townsfolk", pid offered "Scout"])
  (obj g "Townsfolk").status.tapped && (obj g "Scout").status.tapped &&
    !(obj g "Bear").status.tapped &&
    handSize g == handSize village + 2 &&
    g.pending == .none && g.topInterp?.isNone

#guard
  let g := mustApply offered caster (.choosePermanents #[])
  !(obj g "Townsfolk").status.tapped && !(obj g "Scout").status.tapped &&
    handSize g == handSize village && g.pending == .none &&
    !(logContains g "taps no Humans")

#guard
  let g := mustApply offered caster .decline
  !(obj g "Townsfolk").status.tapped && handSize g == handSize village &&
    g.pending == .none && logContains g "taps no Humans"

#guard
  let asked := stepEffect village tapHumansOnly
  let g := mustApply asked caster (.choosePermanents #[pid asked "Townsfolk"])
  (obj g "Townsfolk").status.tapped && !(obj g "Scout").status.tapped &&
    g.pending == .none && handSize g == handSize village

#guard rejects offered #[pid offered "Bear"] "can't be chosen"
#guard
  let g := addPermanent offered foe opp opp
  rejects g #[pid g "Foe"] "can't be chosen"
#guard
  let towns := obj offered "Townsfolk"
  let g := setTapped offered towns.id true
  rejects g #[pid g "Townsfolk"] "can't be chosen"
#guard rejects offered #[pid offered "Townsfolk", pid offered "Townsfolk"] "Choose each card only once"
#guard
  match offered.apply opp (.choosePermanents #[pid offered "Townsfolk"]) with
  | .error e => mentions e "Only"
  | .ok _ => false
#guard
  let townsId := pid offered "Townsfolk"
  let (g, newId) := offered.move townsId (.graveyard caster) none
  rejects g #[newId] "can't be chosen"

/- The enchanted creature is tapped, including an opponent's. Nothing
enchanted, a missing host, and a missing source tap nothing. An already
tapped host stays tapped. -/
#guard
  let g0 := attach
    (addPermanent (addPermanent afterDraw bear caster caster) grasp caster caster)
    "Grasp" "Bear"
  let bear0 := obj g0 "Bear"
  let g0 := g0.recordPutCounters bear0.id .hope 2
  let g := stepEffect g0 Effect.triggerTapEnchantedRemoveCounters (some (pid g0 "Grasp"))
  (obj g "Bear").status.tapped && (obj g "Bear").status.hope == 0 &&
    !(obj g "Grasp").status.tapped &&
    logContains g "becomes tapped"

#guard
  let g0 := attach
    (addPermanent (addPermanent afterDraw foe opp opp) grasp caster caster)
    "Grasp" "Foe"
  let g := stepEffect g0 tapEnchantedOnly (some (pid g0 "Grasp"))
  (obj g "Foe").status.tapped && !(obj g "Grasp").status.tapped

#guard
  let g0 := attach
    (addPermanent (addPermanent afterDraw bear caster caster) grasp caster caster)
    "Grasp" "Bear"
  let bear0 := obj g0 "Bear"
  let g0 := setTapped g0 bear0.id true
  let g := stepEffect g0 tapEnchantedOnly (some (pid g0 "Grasp"))
  (obj g "Bear").status.tapped && logContains g "already tapped"

#guard
  let g0 := addPermanent (addPermanent afterDraw bear caster caster) grasp caster caster
  let bear0 := obj g0 "Bear"
  let g0 := g0.recordPutCounters bear0.id .hope 2
  let g := stepEffect g0 Effect.triggerTapEnchantedRemoveCounters (some (pid g0 "Grasp"))
  !(obj g "Bear").status.tapped && (obj g "Bear").status.hope == 2

#guard
  let g0 := addPermanent afterDraw bear caster caster
  let g := stepEffect g0 tapEnchantedOnly
  !(obj g "Bear").status.tapped && g.log == g0.log

/- The announced permanent is tapped only while it is on the battlefield.
A missing target taps nothing. The following loss of abilities needs the
source to still be there. -/
#guard
  let g0 := addPermanent (addPermanent afterDraw hawk caster caster) wasp caster caster
  let g := stepEffect g0 Effect.enterTapLoseAbilitiesWhileSource (some (pid g0 "Wasp"))
    #[Target.permanent (pid g0 "Hawk")]
  (obj g "Hawk").status.tapped && !(obj g "Wasp").status.tapped &&
    !g.hasFlying (obj g "Hawk") &&
    g.losesAbilitiesGrantedBy (obj g "Hawk") == #[pid g0 "Wasp"]

#guard
  let g0 := addPermanent (addPermanent afterDraw hawk caster caster) wasp caster caster
  let hawk0 := obj g0 "Hawk"
  let g0 := setTapped g0 hawk0.id true
  let g := stepEffect g0 tapTargetOnly (some (pid g0 "Wasp")) #[Target.permanent (pid g0 "Hawk")]
  (obj g "Hawk").status.tapped && logContains g "already tapped"

#guard
  let g0 := addPermanent (addPermanent afterDraw hawk caster caster) wasp caster caster
  let waspId := pid g0 "Wasp"
  let (g1, _) := g0.move waspId (.graveyard caster) none
  let g := stepEffect g1 Effect.enterTapLoseAbilitiesWhileSource (some waspId)
    #[Target.permanent (pid g1 "Hawk")]
  (obj g "Hawk").status.tapped && g.hasFlying (obj g "Hawk") &&
    (g.losesAbilitiesGrantedBy (obj g "Hawk")).isEmpty

#guard
  let g0 := addPermanent (addPermanent afterDraw hawk caster caster) wasp caster caster
  let g := stepEffect g0 Effect.enterTapLoseAbilitiesWhileSource (some (pid g0 "Wasp"))
  !(obj g "Hawk").status.tapped && g.hasFlying (obj g "Hawk") &&
    !(logContains g "becomes tapped")

#guard
  let g0 := addPermanent (addPermanent afterDraw hawk caster caster) wasp caster caster
  let hawkId := pid g0 "Hawk"
  let (g1, newHawk) := g0.move hawkId (.graveyard caster) none
  let g := stepEffect g1 Effect.enterTapLoseAbilitiesWhileSource (some (pid g1 "Wasp"))
    #[Target.permanent newHawk]
  !(anyObj g "Hawk").status.tapped &&
    (g.losesAbilitiesGrantedBy (anyObj g "Hawk")).isEmpty &&
    !(logContains g "becomes tapped")

#guard
  let g0 := addPermanent (addPermanent afterDraw hawk caster caster) wasp caster caster
  let g := stepEffect g0 tapTargetOnly (some (pid g0 "Wasp")) #[Target.player opp]
  !(obj g "Hawk").status.tapped

/- Printed phrases and notations stay intact. -/
#guard TriggeredAbility.resolutionPhrase tapEnchantedOnly == "tap enchanted creature"
#guard TriggeredAbility.resolutionPhrase Effect.triggerTapHumansDraw ==
  "tap any number of among untapped Human you control. Draw the number of cards moved this way cards"
#guard TriggeredAbility.resolutionPhrase Effect.enterTapLoseAbilitiesWhileSource ==
  "tap up to one target creature. If there is this permanent, it loses all abilities for as long as this permanent remains on the battlefield"
#guard TriggeredAbility.toNotation .onAttackTapHumansDraw ==
  "Whenever this creature attacks, tap any number of among untapped Human you control. Draw the number of cards moved this way cards."
#guard TriggeredAbility.toNotation .onEnterTapEnchantedRemoveCounters ==
  "When this permanent enters, tap enchanted creature. Remove all counters from enchanted creature."

end Mtg.Engine.TapTests
end

/-! ## Consolidated from `Step.lean` -/

section
/-!
# Unified step triggers

The enchanted creature's controller draws. Drawing fills a hand to ten.
The source becomes a copy until the controller's next turn. A +1/+1 counter
or removing a counter draws. A harnessed source exiles a nonland and
returns it.
-/

namespace Mtg.Engine.StepTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def me : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def handSize (g : Game) (p : PlayerId) : Nat :=
  (g.player p).hand.size

def resolve (g : Game) (ab : TriggeredAbility) (sourceId : Option ObjectId := none)
    (targets : Array Target := #[]) : Game :=
  g.applyTriggeredAbility me ab sourceId targets

def named (g : Game) (name : String) : GameObject :=
  namedPermanent g name

def onBoard (g : Game) (name : String) : Bool :=
  g.battlefield.any (·.name == name)

/- The step triggers carry unified `Instruction` bodies and keep their Oracle lines. -/

#guard toString (TriggeredAbility.onStep Effect.stepEnchantedControllerDraws) ==
  "At the beginning of the upkeep of enchanted creature's controller, enchanted creature's controller draws a card."
#guard toString (TriggeredAbility.onStep Effect.stepDrawToTen) ==
  "At the beginning of your end step, if the number of cards in your hand is less than 10, draw the greater of 0 and 10 minus the number of cards in your hand cards."
#guard (toString (TriggeredAbility.onStep Effect.stepCopyAbsorbingMan)).contains "this permanent becomes a copy of up to one target artifact"
#guard (toString (TriggeredAbility.onStep Effect.stepCopyTaskmaster)).contains "this permanent becomes a copy of up to one target creature"
#guard (toString (TriggeredAbility.onStep Effect.stepHydeChoose)).contains "Put a +1/+1 counter on this permanent."
#guard (toString (TriggeredAbility.onStep Effect.stepHarnessedFlicker)).contains "exile up to one other target nonland permanent you control"

/- The enchanted creature's controller draws. The Aura's controller does not.
Nothing enchanted draws nothing. -/
def enchantedDraws : Game :=
  let g := addPermanent afterDraw grizzlyBears opp opp
  let g := addPermanent g superIntelligence me me
  let host := named g "Grizzly Bears"
  let aura := named g "Super Intelligence"
  let g := g.attachSourceTo aura host
  resolve g (TriggeredAbility.onStep Effect.stepEnchantedControllerDraws) (some aura.id)

#guard handSize enchantedDraws opp == handSize afterDraw opp + 1
#guard handSize enchantedDraws me == handSize afterDraw me

def enchantedMissing : Game :=
  let g := addPermanent afterDraw superIntelligence me me
  resolve g (TriggeredAbility.onStep Effect.stepEnchantedControllerDraws)
    (some (named g "Super Intelligence").id)

#guard handSize enchantedMissing me == handSize afterDraw me &&
  handSize enchantedMissing opp == handSize afterDraw opp &&
  logContains enchantedMissing "No card is drawn"

/- Drawing fills the hand to ten, and a second resolution draws nothing. -/
def filledToTen : Game :=
  let g := addPermanent afterDraw theTenRings me me
  resolve g (TriggeredAbility.onStep Effect.stepDrawToTen) (some (named g "The Ten Rings").id)

#guard handSize filledToTen me == 10

def alreadyTen : Game :=
  resolve filledToTen (TriggeredAbility.onStep Effect.stepDrawToTen)
    (some (named filledToTen "The Ten Rings").id)

#guard handSize alreadyTen me == 10 &&
  logContains alreadyTen "already have ten or more cards in hand"

/- Absorbing Man copies a land and keeps his name, power, and vigilance.
A creature is not copied. Choosing none copies nothing. -/
def copiedLand : Game :=
  let g := addPermanent (addPermanent afterDraw absorbingMan me me) forest me me
  resolve g (TriggeredAbility.onStep Effect.stepCopyAbsorbingMan)
    (some (named g "Absorbing Man").id)
    #[Target.permanent (named g "Forest").id]

#guard
  let copied := named copiedLand "Absorbing Man"
  copiedLand.isLand copied && !copied.printed.isLand &&
    copiedLand.name copied == "Absorbing Man" &&
    copiedLand.power copied == 4 && copiedLand.hasVigilance copied

def rejectedCreature : Game :=
  let g := addPermanent (addPermanent afterDraw absorbingMan me me) grizzlyBears me me
  resolve g (TriggeredAbility.onStep Effect.stepCopyAbsorbingMan)
    (some (named g "Absorbing Man").id)
    #[Target.permanent (named g "Grizzly Bears").id]

#guard !rejectedCreature.isLand (named rejectedCreature "Absorbing Man") &&
  logContains rejectedCreature "isn't an artifact, non-Aura enchantment, or land"

def copyNothing : Game :=
  let g := addPermanent afterDraw absorbingMan me me
  resolve g (TriggeredAbility.onStep Effect.stepCopyAbsorbingMan)
    (some (named g "Absorbing Man").id)

#guard !copyNothing.isLand (named copyNothing "Absorbing Man") &&
  logContains copyNothing "doesn't become a copy"

/- The enchanted creature becomes a copy of the creature exiled by the Aura's
unified enter trigger. Nothing targeted leaves the creature unchanged. -/
def notedCopy : Game :=
  let g := addPermanent (addPermanent afterDraw grizzlyBears me me) hillGiant opp opp
  let g := addPermanent g superIntelligence me me
  let host := named g "Grizzly Bears"
  let aura := named g "Super Intelligence"
  let giant := named g "Hill Giant"
  let g := g.attachSourceTo aura host
  resolve g (TriggeredAbility.onEnter Effect.triggerExileOtherCopyEnchanted)
    (some aura.id) #[Target.permanent giant.id]

#guard
  match notedCopy.battlefield.find? (fun o => (notedCopy.copyRestore o).isSome) with
  | some o =>
    notedCopy.name o == "Hill Giant" &&
      o.printed.name == "Grizzly Bears" &&
      ((notedCopy.copyRestore o).getD o.printed).name == "Grizzly Bears"
  | none => false

def notedMissing : Game :=
  let g := addPermanent afterDraw grizzlyBears me me
  resolve g (TriggeredAbility.onEnter Effect.triggerExileOtherCopyEnchanted) none #[]

#guard (named notedMissing "Grizzly Bears").name == "Grizzly Bears" &&
  (notedMissing.copyRestore (named notedMissing "Grizzly Bears")).isNone

/- Taskmaster copies a creature card in a graveyard and replaces his type line. -/
def copiedGraveyard : Game :=
  let g := addPermanent afterDraw taskmasterMercenaryMimic me me
  let g := addToGraveyard g hillGiant opp
  let giant :=
    match (g.player opp).graveyard.find? (fun id => (g.object! id).name == "Hill Giant") with
    | some id => id
    | none => ⟨0⟩
  resolve g (TriggeredAbility.onStep Effect.stepCopyTaskmaster)
    (some (named g "Taskmaster, Mercenary Mimic").id) #[Target.card giant]

#guard
  let tm := named copiedGraveyard "Taskmaster, Mercenary Mimic"
  tm.name == "Taskmaster, Mercenary Mimic" &&
    tm.printed.power == hillGiant.power &&
    copiedGraveyard.subtypes tm == #[.human, .mercenary, .villain]

/- Mister Hyde's upkeep asks for a mode. The first mode puts a +1/+1 counter. -/
def hydeAsks : Game :=
  let g := addPermanent afterDraw misterHydeMonsterWithin me me
  resolve g (TriggeredAbility.onStep Effect.stepHydeChoose)
    (some (named g "Mister Hyde, Monster Within").id)

#guard
  match hydeAsks.pending with
  | .resolutionChoice _ (.chooseOption (.mode ..)) => true
  | _ => false

def hydePlusOne : Game :=
  mustApply hydeAsks me (.chooseMode 0)

#guard (named hydePlusOne "Mister Hyde, Monster Within").status.plusOnePlusOne == 1

/- A harnessed Mind Stone blinks another nonland. An unharnessed source
does not. A land is not a legal object to blink. -/
def harness (g : Game) : Game :=
  let stone := named g "The Mind Stone"
  g.record (GameEvent.designation g.turnNumber (g.snapshot stone) .harnessed true
    (cause := .gameRule .staticAbility))

def blinked : Game :=
  let g := harness (addPermanent afterDraw theMindStone me me)
  let g := addPermanent (addPermanent g forest me me) grizzlyBears me me
  resolve g (TriggeredAbility.onStep Effect.stepHarnessedFlicker)
    (some (named g "The Mind Stone").id)
    #[Target.permanent (named g "Grizzly Bears").id]

#guard onBoard blinked "Grizzly Bears" && onBoard blinked "Forest" &&
  (named blinked "The Mind Stone").linkedExile.isEmpty &&
  logContains blinked "is exiled, then returned"

def notHarnessed : Game :=
  let g := addPermanent (addPermanent afterDraw theMindStone me me) grizzlyBears me me
  resolve g (TriggeredAbility.onStep Effect.stepHarnessedFlicker)
    (some (named g "The Mind Stone").id)
    #[Target.permanent (named g "Grizzly Bears").id]

#guard onBoard notHarnessed "Grizzly Bears" &&
  logContains notHarnessed "is not harnessed" &&
  !logContains notHarnessed "is exiled, then returned"

def blinkLand : Game :=
  let g := harness (addPermanent (addPermanent afterDraw theMindStone me me) forest me me)
  resolve g (TriggeredAbility.onStep Effect.stepHarnessedFlicker)
    (some (named g "The Mind Stone").id)
    #[Target.permanent (named g "Forest").id]

#guard onBoard blinkLand "Forest" &&
  logContains blinkLand "no longer legal" &&
  !logContains blinkLand "is exiled, then returned"

end Mtg.Engine.StepTests
end

/-! ## Consolidated from `Casting.lean` -/

section
/-!
# Unified cast triggers

Each “whenever you cast …” trigger carries a unified `Instruction` body and
renders its Oracle sentence.
-/

namespace Mtg.Engine.CastingTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests hiding afterDraw

abbrev afterDraw : Game := afterDrawFrame

def me : PlayerId := ⟨0⟩
def opp : PlayerId := ⟨1⟩

def resolve (g : Game) (ab : TriggeredAbility) (sourceId : Option ObjectId := none)
    (targets : Array Target := #[]) (lastKnownPower : Option Int := none) : Game :=
  g.applyTriggeredAbility me ab sourceId targets (lastKnownPower := lastKnownPower)

def named (g : Game) (name : String) : GameObject :=
  namedPermanent g name

def tokensNamed (g : Game) (name : String) : Nat :=
  (g.battlefield.filter fun o => o.printed.isToken && o.name == name).size

/-- Put `spell` on the stack as the cause of `source`'s resolving ability. -/
def withCause (g : Game) (source : GameObject) (spell : CardDef)
    (targets : Array Target := #[]) (x : Option Nat := none) : Game :=
  let (g, spellObj) := g.allocObject spell me .stack (some me)
  let g := match x with
    | some n => g.record (GameEvent.announced g.turnNumber spellObj.id (x := some n))
    | none => g
  let g := g.putStackEntry me spellObj.id
  let g :=
    if targets.isEmpty then g
    else g.record (GameEvent.targeted g.turnNumber spellObj.id targets)
  let abId : ObjectId := ⟨g.nextObjectId⟩
  let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot source) me
    (spec := { sourceId := some source.id, triggerCauseId := some spellObj.id }))
  g.change (.resolvingAbility (some abId))

def casting (e : Effect) : TriggeredAbility :=
  TriggeredAbility.onCasting e

/- The cast triggers carry unified `Instruction` bodies and keep their Oracle lines. -/

#guard (toString (casting Effect.castingVillainToken)).contains "2/1 black Villain"
#guard (toString (casting Effect.castingMerfolkFromBlue)).contains "blue mana symbols"
#guard (toString (casting Effect.castingMayPayHasteUnblockable)).contains "creature with haste can't be blocked"
#guard (toString (casting Effect.castingPlusOneEachOther)).contains "put a +1/+1 counter"
#guard (toString (casting Effect.castingExileFlicker)).contains "exile another target nonland, nontoken permanent"
#guard (toString (casting Effect.castingVisionModes)).contains "choose one that hasn't been chosen this turn"
#guard (toString (casting Effect.castingDamageEqualMv)).contains "mana value damage to any target"
#guard (toString (casting Effect.castingDrawPowerEqualHand)).contains "base power the number of cards in your hand"
#guard (toString (casting Effect.castingPlusOneThis)).contains "put a +1/+1 counter on this permanent"
#guard (toString (casting Effect.castingPlusOneScry)).contains "Scry 1"
#guard (toString (casting Effect.castingIronFistTap)).contains "This permanent deals damage equal to its power to any other target"
#guard (toString (casting Effect.castingTargetsGainFlying)).contains "gains flying until end of turn"
#guard (toString (casting Effect.castingCopyIfArtifactOrLand)).contains "Copy that spell"
#guard (toString (casting Effect.castingTapCreatureOrLand)).contains "tap target creature or land"

/- A Villain spell creates one 2/1 Villain token with menace. -/
def villainBoard : Game :=
  addPermanent afterDraw volcanicVillain me me

def villainTokens : Game :=
  let src := named villainBoard "Volcanic Villain"
  resolve villainBoard (casting Effect.castingVillainToken) (some src.id)

#guard
  let tok := named villainTokens "Villain"
  tokensNamed villainTokens "Villain" == 1 &&
    villainTokens.power tok == 2 && villainTokens.toughness tok == 1 &&
    villainTokens.hasMenace tok

/- Namor creates one Merfolk for each blue mana symbol. A red spell creates none. -/
def namorBoard : Game :=
  addPermanent afterDraw namorTheSubMariner me me

def namorBlue : Game :=
  let src := named namorBoard "Namor the Sub-Mariner"
  resolve (withCause namorBoard src secretInvasion) (casting Effect.castingMerfolkFromBlue)
    (some src.id)

def namorRed : Game :=
  let src := named namorBoard "Namor the Sub-Mariner"
  resolve (withCause namorBoard src lightningBolt) (casting Effect.castingMerfolkFromBlue)
    (some src.id)

#guard tokensNamed namorBlue "Merfolk" == 2 &&
  tokensNamed namorRed "Merfolk" == 0 &&
  logContains namorRed "No blue mana symbols"

/- Speed may pay {1}. Declining queues nothing. Paying makes a hasty creature
unblockable except by haste. -/
def speedBoard : Game :=
  let g := addPermanent afterDraw speedYoungAvenger me me
  addPermanent g volcanicVillain me me

def speedOffer : Game :=
  let src := named speedBoard "Speed, Young Avenger"
  resolve speedBoard (casting Effect.castingMayPayHasteUnblockable) (some src.id)

#guard
  match speedOffer.pending with
  | .resolutionChoice q (.chooseBool _ (some cs) ..) =>
    q == me && cs.mana.symbols == #[.generic 1]
  | _ => false

def speedDeclines : Game :=
  mustApply speedOffer me .decline

#guard speedDeclines.pending == .none &&
  !speedDeclines.stack.any (fun e => (speedDeclines.findObject? e.objectId).any (·.isReflexive)) &&
  logContains speedDeclines "isn't paid"

def speedPays : Game :=
  let g := speedOffer.addMana me (.colored .green) 1
  let g := mustApply g me .accept
  passBoth (mustApply g me (.target (Target.permanent (named g "Volcanic Villain").id)))

#guard
  let villain := named speedPays "Volcanic Villain"
  !speedPays.stack.any (fun e => (speedPays.findObject? e.objectId).any (·.isReflexive)) &&
    speedPays.cantBeBlockedExceptByHasteUntilEot villain

/- A +1/+1 counter goes on each other creature, not the source. -/
def eachOtherBoard : Game :=
  let g := addPermanent afterDraw namorTheSubMariner me me
  addPermanent g grizzlyBears me me

def eachOther : Game :=
  let src := named eachOtherBoard "Namor the Sub-Mariner"
  resolve eachOtherBoard (casting Effect.castingPlusOneEachOther) (some src.id)

#guard
  (named eachOther "Namor the Sub-Mariner").status.plusOnePlusOne == 0 &&
    (named eachOther "Grizzly Bears").status.plusOnePlusOne == 1

/- Wiccan exiles another nonland nontoken until the next end step.
A token is not a legal target. -/
def wiccanBoard : Game :=
  let g := addPermanent afterDraw wiccanRisingMagician me me
  let g := addPermanent g grizzlyBears me me
  addPermanent g { hillGiant with isToken := true } me me

def wiccanExiles : Game :=
  let src := named wiccanBoard "Wiccan, Rising Magician"
  let bears := named wiccanBoard "Grizzly Bears"
  resolve wiccanBoard (casting Effect.castingExileFlicker) (some src.id)
    #[Target.permanent bears.id]

def wiccanMisses : Game :=
  let src := named wiccanBoard "Wiccan, Rising Magician"
  let giant := named wiccanBoard "Hill Giant"
  resolve wiccanBoard (casting Effect.castingExileFlicker) (some src.id)
    #[Target.permanent giant.id]

#guard !wiccanExiles.battlefield.any (fun o => o.name == "Grizzly Bears") &&
  wiccanExiles.delayedTriggers.size == 1 &&
  wiccanMisses.battlefield.any (fun o => o.name == "Hill Giant") &&
  logContains wiccanMisses "no longer legal"

/- The Vision chooses one unused mode. A used set does nothing. Drawing
still happens after the Vision has left. -/
def visionBoard : Game :=
  addPermanent afterDraw theVision me me

def visionOffer : Game :=
  let src := named visionBoard "The Vision"
  resolve visionBoard (casting Effect.castingVisionModes) (some src.id)

def visionStrike : Game :=
  mustApply visionOffer me (.chooseMode 0)

#guard
  match visionOffer.pending with
  | .resolutionChoice _ (.chooseOption (.mode _ available _)) => available == #[0, 1, 2]
  | _ => false

#guard
  let vis := named visionStrike "The Vision"
  visionStrike.hasDoubleStrike vis && visionStrike.modesChosenThisTurn vis.id == #[0]

def visionDraw : Game :=
  let src := named visionBoard "The Vision"
  let g := resolve visionBoard (casting Effect.castingVisionModes) (some src.id)
  mustApply g me (.chooseMode 2)

#guard (visionDraw.player me).hand.size == (visionBoard.player me).hand.size + 1 &&
  visionDraw.modesChosenThisTurn (named visionDraw "The Vision").id == #[2]

def visionExhausted : Game :=
  let g := visionBoard
  let src := named g "The Vision"
  let g := #[0, 1, 2].foldl (fun acc m => acc.record (GameEvent.triggerModeChosen acc.turnNumber src.id m)) g
  resolve g (casting Effect.castingVisionModes) (some (named g "The Vision").id)

#guard (visionExhausted.player me).hand.size == (visionBoard.player me).hand.size &&
  visionExhausted.pending == .none &&
  logContains visionExhausted "removed from the stack"

def visionLeftDraws : Game :=
  let src := named visionBoard "The Vision"
  let g := (visionBoard.move src.id (.graveyard me) none).1
  let g := resolve g (casting Effect.castingVisionModes) (some src.id)
  mustApply g me (.chooseMode 2)

#guard (visionLeftDraws.player me).hand.size == (visionBoard.player me).hand.size + 1

/- Thor deals damage equal to the causing spell's mana value, including X.
No recorded spell uses the last-known power. -/
def thorBoard : Game :=
  addPermanent afterDraw thorGodOfThunder me me

def thorDamage (spell : Option CardDef := none) (x : Option Nat := none)
    (lastKnown : Option Int := none) : Game :=
  let src := named thorBoard "Thor, God of Thunder"
  let g :=
    match spell with
    | some face => withCause thorBoard src face (x := x)
    | none => thorBoard
  resolve g (casting Effect.castingDamageEqualMv) (some src.id)
    #[Target.player opp] lastKnown

def xSpellForThor : CardDef :=
  { secretInvasion with manaCost := ⟨#[.x, .generic 1, .colored .blue, .colored .blue]⟩ }

#guard ((thorDamage (some secretInvasion)).player opp).life == 17 &&
  ((thorDamage (some secretInvasion) (x := some 2)).player opp).life == 17 &&
  ((thorDamage (some xSpellForThor) (x := some 2)).player opp).life == 15 &&
  ((thorDamage (lastKnown := some 4)).player opp).life == 16

/- Ms. Marvel draws, then her base power is the number of cards in hand.
A source that has left still draws. -/
def marvelBoard : Game :=
  addPermanent afterDraw msMarvelKamalaKhan me me

def marvelDraws : Game :=
  let src := named marvelBoard "Ms. Marvel, Kamala Khan"
  resolve marvelBoard (casting Effect.castingDrawPowerEqualHand) (some src.id)

#guard
  let marvel := named marvelDraws "Ms. Marvel, Kamala Khan"
  let fromHand := Int.ofNat (marvelDraws.player me).hand.size
  marvelDraws.cardsInHandPowerUntilEot marvel && marvelDraws.power marvel == fromHand &&
    (marvelBoard.player me).hand.size + 1 == (marvelDraws.player me).hand.size

def marvelLeft : Game :=
  let src := named marvelBoard "Ms. Marvel, Kamala Khan"
  let g := (marvelBoard.move src.id (.graveyard me) none).1
  resolve g (casting Effect.castingDrawPowerEqualHand) (some src.id)

#guard (marvelLeft.player me).hand.size == (marvelBoard.player me).hand.size + 1 &&
  logContains marvelLeft "The source is no longer in play"

/- Mockingbird gets a +1/+1 counter. A source that has left does not. -/
def birdBoard : Game :=
  addPermanent afterDraw mockingbirdAceAgent me me

def birdCounter : Game :=
  let src := named birdBoard "Mockingbird, Ace Agent"
  resolve birdBoard (casting Effect.castingPlusOneThis) (some src.id)

#guard (named birdCounter "Mockingbird, Ace Agent").status.plusOnePlusOne == 1

def birdLeft : Game :=
  let src := named birdBoard "Mockingbird, Ace Agent"
  let g := (birdBoard.move src.id (.graveyard me) none).1
  resolve g (casting Effect.castingPlusOneThis) (some src.id)

#guard logContains birdLeft "The triggered ability's source is no longer in play"

/- Colleen Wing gets a +1/+1 counter, then scries 1. -/
def colleenBoard : Game :=
  addPermanent afterDraw colleenWingStreetSamurai me me

def colleenScry : Game :=
  let src := named colleenBoard "Colleen Wing, Street Samurai"
  resolve colleenBoard (casting Effect.castingPlusOneScry) (some src.id)

#guard
  match colleenScry.pending with
  | .scry q n _ =>
    q == me && n == 1 &&
      (named colleenScry "Colleen Wing, Street Samurai").status.plusOnePlusOne == 1
  | _ => false

/- Iron Fist gains one tap ability each time. A source that has left gains none. -/
def fistBoard : Game :=
  addPermanent afterDraw ironFistLivingWeapon me me

def fistTap : Game :=
  let src := named fistBoard "Iron Fist, Living Weapon"
  let g := resolve fistBoard (casting Effect.castingIronFistTap) (some src.id)
  resolve g (casting Effect.castingIronFistTap) (some (named g "Iron Fist, Living Weapon").id)

#guard fistTap.ironFistTapGrants (named fistTap "Iron Fist, Living Weapon") == 2

def fistLeft : Game :=
  let src := named fistBoard "Iron Fist, Living Weapon"
  let g := (fistBoard.move src.id (.graveyard me) none).1
  resolve g (casting Effect.castingIronFistTap) (some src.id)

#guard logContains fistLeft "The source is no longer in play" &&
  match (fistLeft.player me).graveyard.back? with
  | some id =>
    match fistLeft.findObject? id with
    | some o => fistLeft.ironFistTapGrants o == 0
    | none => false
  | none => false

/- Creature targets of the causing spell gain flying. A land does not. -/
def flyingBoard : Game :=
  let g := addPermanent afterDraw theVision me me
  let g := addPermanent g grizzlyBears opp opp
  addPermanent g mountain opp opp

def flyingGrant : Game :=
  let src := named flyingBoard "The Vision"
  let bears := named flyingBoard "Grizzly Bears"
  let land := named flyingBoard "Mountain"
  resolve (withCause flyingBoard src lightningBolt
      #[Target.permanent bears.id, Target.permanent land.id])
    (casting Effect.castingTargetsGainFlying) (some src.id)

#guard flyingGrant.hasFlying (named flyingGrant "Grizzly Bears") &&
  !flyingGrant.hasFlying (named flyingGrant "Mountain")

/- Fin Fang Foom copies the causing spell and gets two +1/+1 counters.
A source that has left still copies. -/
def foomBoard : Game :=
  addPermanent afterDraw finFangFoom me me

def foomCopy : Game :=
  let src := named foomBoard "Fin Fang Foom"
  resolve (withCause foomBoard src lightningBolt #[Target.player opp])
    (casting Effect.castingCopyIfArtifactOrLand) (some src.id)

#guard
  match foomCopy.pending with
  | .resolutionChoice q (.retargetStackObjects ..) =>
    q == me && (named foomCopy "Fin Fang Foom").status.plusOnePlusOne == 2
  | _ => false

def foomLeft : Game :=
  let src := named foomBoard "Fin Fang Foom"
  let g := (foomBoard.move src.id (.graveyard me) none).1
  resolve (withCause g src lightningBolt #[Target.player opp])
    (casting Effect.castingCopyIfArtifactOrLand) (some src.id)

#guard
  match foomLeft.pending with
  | .resolutionChoice _ (.retargetStackObjects ..) =>
    logContains foomLeft "The triggered ability's source is no longer in play"
  | _ => false

/- Quake taps a creature or a land. An enchantment is not legal. -/
def quakeBoard : Game :=
  let g := addPermanent afterDraw quakeAgentOfSHIELD me me
  let g := addPermanent g mountain opp opp
  addPermanent g heroicFeast opp opp

def quakeTaps : Game :=
  let src := named quakeBoard "Quake, Agent of S.H.I.E.L.D."
  let land := named quakeBoard "Mountain"
  resolve quakeBoard (casting Effect.castingTapCreatureOrLand) (some src.id)
    #[Target.permanent land.id]

def quakeMisses : Game :=
  let src := named quakeBoard "Quake, Agent of S.H.I.E.L.D."
  let feast := named quakeBoard "Heroic Feast"
  resolve quakeBoard (casting Effect.castingTapCreatureOrLand) (some src.id)
    #[Target.permanent feast.id]

#guard (named quakeTaps "Mountain").status.tapped &&
  !(named quakeMisses "Heroic Feast").status.tapped &&
  logContains quakeMisses "no longer legal"

-- Phase 25 Item 2: CR 118.9a,c alternative-cost exclusivity & actualCastManaValue,
-- Flawless Maneuver (`freeCastIfControlCommander`) from hand, and `canPayAnnouncedAdditional`
-- passing `{ o with controller := some p }` to `playManaCost`.
#guard
  let rgMorpher : CardDef := {
    name := "RG Morpher"
    manaCost := { symbols := #[.generic 2, .colored .red] }
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    keywords := #[.morph (CostSpec.ofGeneric 3), .sneak (CostSpec.ofMana { symbols := #[.colored .red] })]
  }
  let flawless : CardDef := {
    name := "Test Flawless Maneuver"
    manaCost := { symbols := #[.generic 2, .colored .white] }
    types := #[.instant]
    staticAbilities := #[.freeCastIfControlCommander]
  }
  let omniPerm : CardDef := {
    name := "Test Omnipresence"
    types := #[.enchantment]
    staticAbilities := #[.castFromHandFreeUpToCreatures]
  }
  let cmdrCard : CardDef := {
    name := "Test Commander"
    types := #[.creature]
    supertypes := #[.legendary]
    power := some (.fixed 3)
    toughness := some (.fixed 3)
  }
  let morphFace : CardDef := {
    name := ""
    manaCost := ManaCost.ofGeneric 3
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  let g0 := emptyHand Mtg.Engine.Tests.afterDraw me
  let gOmni := addPermanent (addPermanent g0 omniPerm me me) grizzlyBears me me
  let (gOmni, _) := gOmni.allocObject cmdrCard me .battlefield (some me)
    { summoningSick := false } (isCommander := true)
  let (gHand0, rgCard) := gOmni.allocObject rgMorpher me (.hand me)
  let (gHand, flawCard) := gHand0.allocObject flawless me (.hand me)
  -- Flawless Maneuver in hand with a commander controlled pays {0}, whereas Morph {3} and Sneak {R}
  -- do NOT get overwritten by `pendingFreeRGCreature` or `Omnipresence` (CR 118.9a,c):
  let gFreeRG := gHand.createEffect (.pendingFreeRGCreatureThisTurn me)
    (cause := some (.gameRule .staticAbility))
  let normalRgCost := gFreeRG.playManaCost { rgCard with controller := some me } rgMorpher
  let sneakRgCost :=
    gFreeRG.playManaCost { rgCard with controller := some me }
      { rgMorpher with manaCost := { symbols := #[.colored .red] } } (explicitAltCost := true)
  let morphRgCost :=
    gFreeRG.playManaCost { rgCard with controller := some me, status := { rgCard.status with faceDown := true } }
      morphFace (explicitAltCost := true)
  let flawlessCost := gHand.playManaCost { flawCard with controller := some me } flawless
  !normalRgCost.includesManaPayment &&
    sneakRgCost == { symbols := #[.colored .red] } &&
    morphRgCost == ManaCost.ofGeneric 3 &&
    !flawlessCost.includesManaPayment

end Mtg.Engine.CastingTests
end

/-! ## Consolidated from `EvalExpr.lean` -/

section
/-!
# Expression Algebra, Stage-4 Sub-Grammars, and `EvalExpr` Tests

Comprehensive `#guard` regression suite for the expression algebra and evaluator
(see `docs/card-and-ability-model.md`, `docs/oracle-parser.md`, and
`docs/game-evaluation.md`):
1. Stage-4 expression parsers (`parseNounPhrase`, `parseValueExpr`,
   `parseCondition`, `parseDuration`) and canonical `ToOracle` round-trips.
2. Live Layer 1–7d evaluation in `Game/EvalExpr.lean` (`PlayerFilter`/`PlayerExpr`,
   `ObjectPred`/`ObjectFilter`/`ObjectExpr`, `ValueExpr`, `Condition`,
   `DurationExpr`, `LibraryPosSpec`).
3. CR 603.10 / CR 608.2h LKI & `GameSnapshot` look-back evaluation.
4. Generalized `TokenSpec` (dynamic `ValueExpr` P/T and `ObjectExpr` `copyOf`)
   and generalized `ManaSpec` / `ManaPoolPalette` (`Game.evalManaSpec`, CR 106.7).
-/

namespace Mtg.Engine.Tests.EvalExprSuite

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Parser
open Mtg.Engine.Tests

/-! ### 1. Stage-4 Compositional Expression Parsers & `ToOracle` Round-Trips -/

-- `parseNounPhrase` across quantifiers, `target`, status, colors, supertypes, subtypes,
-- types, controllers, zones, `with`/`without` clauses, and `that` history/relation clauses.
#guard
  match parseNounPhrase "another tapped nontoken green legendary Elf creature you control with power 4 or greater" with
  | some np =>
    np.quantifier == .singular && !np.isTarget && np.filter.zones == .battlefield &&
    np.filter.pred == .all #[
      .otherThan .this, .tapped true, .isToken false, .hasColor (.literal .green),
      .hasSupertype .legendary, .hasSubtype (.literal .elf), .hasType .creature,
      .controlledBy .you, .stat .power .ge (.const 4)
    ]
  | none => false

#guard
  match parseNounPhrase "up to two target untapped artifact or enchantment cards in your graveyard with mana value 3 or less" with
  | some np =>
    np.quantifier == .upTo 2 && np.isTarget && np.filter.zones == .yourGraveyard &&
    np.filter.pred == .all #[
      .tapped false,
      .any #[.hasType .artifact, .hasType .enchantment],
      .isKind .card,
      .stat .manaValue .le (.const 3)
    ]
  | none => false

#guard
  match parseNounPhrase "any number of non-Human Time Lord creatures an opponent controls without flying" with
  | some np =>
    np.quantifier == .anyNumber && !np.isTarget &&
    np.filter.pred == .all #[
      .not (.hasSubtype (.literal .human)),
      .hasSubtype (.literal .timeLord),
      .hasType .creature,
      .controlledBy .opponent,
      .not (.hasKeyword (.simple .flying))
    ]
  | none => false

#guard
  match parseNounPhrase "each historic permanent you control with a +1/+1 counter on it that entered this turn" with
  | some np =>
    np.quantifier == .each &&
    np.filter.pred == .all #[
      ObjectPred.historic,
      .controlledBy .you,
      .counterCount (some .plusOnePlusOne) .ge (.const 1),
      .history .enteredThisTurn
    ]
  | none => false

#guard
  match parseNounPhrase "target multicolored nonland spell on the stack with odd mana value" with
  | some np =>
    np.isTarget && np.filter.zones == .stack &&
    np.filter.pred == .all #[
      .colorCount .ge 2,
      .not (.hasType .land),
      .isKind .spell,
      .statParity .manaValue .odd
    ]
  | none => false

#guard
  match parseNounPhrase "a creature that dealt combat damage to an opponent this turn" with
  | some np =>
    np.filter.pred == .all #[
      .hasType .creature,
      .history (.dealtDamageThisTurn true (some (.player .opponent)))
    ]
  | none => false

#guard
  match parseNounPhrase "a permanent card in an opponent's graveyard that was cast from exile" with
  | some np =>
    np.filter.zones == .opponentGraveyard &&
    np.filter.pred == .all #[.isKind .permanentCard, .castFrom .exile]
  | none => false

#guard
  match parseNounPhrase "other Goblin or Orc creatures of the chosen color that share a creature type with this permanent" with
  | some np =>
    np.quantifier == .plural &&
    np.filter.pred == .all #[
      .otherThan .this,
      .any #[.hasSubtype (.literal .goblin), .hasSubtype (.literal .orc)],
      .hasType .creature,
      .hasColor .chosenOnSource,
      .shares .creatureType .this
    ]
  | none => false

#guard
  match parseNounPhrase "white, blue, or black Time Lord or Human creatures" with
  | some np =>
    np.quantifier == .plural &&
    np.filter.pred == .all #[
      .any #[.hasColor (.literal .white), .hasColor (.literal .blue), .hasColor (.literal .black)],
      .any #[.hasSubtype (.literal .timeLord), .hasSubtype (.literal .human)],
      .hasType .creature
    ]
  | none => false

#guard
  match parseNounPhrase "target non-Time Lord creature" with
  | some np =>
    np.isTarget &&
    np.filter.pred == .all #[.not (.hasSubtype (.literal .timeLord)), .hasType .creature]
  | none => false

-- Unrecognized words inside a noun phrase are rejected cleanly.
#guard (parseNounPhrase "target flibbertigibbet creature").isNone

-- Bidirectional `ToOracle` → `parseNounPhrase` round-trips.
#guard
  let fs : Array ObjectFilter := #[
    ObjectFilter.creaturesYouControl,
    ObjectFilter.landsOpponentsControl,
    { zones := .battlefield
      pred := .all #[.otherThan .this, .tapped false, .isToken false, .hasColor (.literal .white),
        .hasSupertype .legendary, .hasSubtype (.literal .human), .hasType .creature,
        .controlledBy .you, .hasKeyword (.simple .firstStrike), .stat .power .ge (.const 3)] },
    { zones := .battlefield
      pred := .all #[.hasType .creature, .isKind .card, .controlledBy .you] },
    { zones := .battlefield
      pred := .all #[.isKind .permanentCard, .controlledBy .you] },
    { zones := .yourGraveyard
      pred := .all #[.any #[.hasType .instant, .hasType .sorcery], .isKind .card,
        .stat .manaValue .le (.const 2)] },
    { zones := .stack
      pred := .all #[.not (.hasType .creature), .isKind .spell, .statParity .manaValue .even] },
    { zones := .battlefield
      pred := .all #[.hasType .creature, .controlledBy .opponent,
        .counterCount (some .stun) .ge (.const 1), .history .attackedThisTurn] }
  ]
  fs.all fun f =>
    match parseNounPhrase (toOracleStr f) with
    | some np => np.filter == f
    | none => false

-- `parseValueExpr` and `ToOracle` round-trips.
#guard parseValueExpr "4" == some (.const 4)
#guard parseValueExpr "X" == some .chosenX
#guard parseValueExpr "where X is twice your life total" ==
  some (.binary .mul (.const 2) (.playerMetric .life .you))
#guard parseValueExpr "half the number of cards in your library, rounded down" ==
  some (.binary .divFloor (.playerMetric .librarySize .you) (.const 2))
#guard parseValueExpr "half your life total, rounded up" ==
  some (.binary .divCeil (.playerMetric .life .you) (.const 2))
#guard parseValueExpr "for each Elf creature you control" ==
  some (.aggregate .count .one (.inZones .battlefield (.all #[.hasSubtype (.literal .elf), .hasType .creature, .controlledBy .you])))
#guard parseValueExpr "the greatest power among creatures you control" ==
  some (.aggregate .max (.stat .power) ObjectExpr.creaturesYouControl)
#guard parseValueExpr "the number of different powers among creatures you control" ==
  some (.aggregate .countDistinct (.stat .power) ObjectExpr.creaturesYouControl)
#guard parseValueExpr "the number of basic land types among lands you control" ==
  some (.basicLandTypeCount ObjectExpr.landsYouControl)
#guard parseValueExpr "the number of card types among cards in your graveyard" ==
  some (.cardTypeCount (.inZones .yourGraveyard .isCard))
#guard parseValueExpr "the number of planeswalker types among planeswalkers you control" ==
  some (.subtypeCount .planeswalker (.inZones .battlefield (.all #[.hasType .planeswalker, .controlledBy .you])))
#guard parseValueExpr "your devotion to blue" ==
  some (.manaSymbols (ColorSet.singleton .blue) (.inZones .battlefield (.controlledBy .you)))
#guard parseValueExpr "the number of +1/+1 counters on this permanent plus 2" ==
  some (.binary .add (.counterCount (some .plusOnePlusOne) .this) (.const 2))
#guard parseValueExpr "this permanent's power" == some (.objectStat .power .this)

#guard
  let vs : Array ValueExpr := #[
    .const 5,
    .chosenX,
    .objectStat .power .this,
    .counterCount (some .loyalty) .this,
    .counterCount none (.target 0),
    .aggregate .count .one ObjectExpr.creaturesYouControl,
    .aggregate .sum (.stat .power) ObjectExpr.creaturesYouControl,
    .aggregate .max (.stat .manaValue) (.inZones .yourGraveyard .isCard),
    .aggregate .min (.stat .toughness) ObjectExpr.creaturesYouControl,
    .aggregate .countDistinct (.stat .power) ObjectExpr.creaturesYouControl,
    .basicLandTypeCount ObjectExpr.landsYouControl,
    .cardTypeCount (.inZones .yourGraveyard .isCard),
    .subtypeCount .planeswalker (.inZones .battlefield (.all #[.hasType .planeswalker, .controlledBy .you])),
    .playerMetric .life .you,
    .playerMetric .handSize .you,
    .playerMetric .cardsDrawnThisTurn .you,
    .playerMetric .spellsCastThisTurn .you,
    .playerMetric .lifeGainedThisTurn .you,
    .playerMetric .poisonCounters .you,
    .manaSymbols (ColorSet.singleton .black) (.inZones .battlefield (.controlledBy .you)),
    .binary .mul (.const 2) (.objectStat .power .this),
    .binary .divFloor (.playerMetric .life .you) (.const 2)
  ]
  vs.all fun v => parseValueExpr (toOracleStr v) == some v

-- `parseCondition` and `ToOracle` round-trips.
#guard parseCondition "if you control a legendary creature" ==
  some (.exists (.inZones .battlefield (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you])))
#guard parseCondition "as long as you control three or more artifacts" ==
  some (.cmp .ge (.aggregate .count .one (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy .you]))) (.const 3))
#guard parseCondition "unless it's your turn" == some (.not .isYourTurn)
#guard parseCondition "if you've scried this turn or you've surveilled this turn" ==
  some (.any #[.turnHistory (.scriedThisTurn .you), .turnHistory (.surveilledThisTurn .you)])
#guard parseCondition "if a creature died this turn" ==
  some (.turnHistory (.eventOccurredThisTurn .any (.permanentDied (.hasType .creature))))
#guard parseCondition "if an opponent was dealt noncombat damage last turn" ==
  some (.turnHistory (.eventOccurredLastTurn .opponent (.dealtDamage false true)))
#guard parseCondition "if you have 5 or less life" ==
  some (.cmp .le (.playerMetric .life .you) (.const 5))
#guard parseCondition "if you have 7 or more cards in your graveyard" ==
  some (.cmp .ge (.playerMetric .graveyardSize .you) (.const 7))

#guard
  let cs : Array Condition := #[
    .isYourTurn,
    .not .isYourTurn,
    .isNight,
    .not .isNight,
    .duringStep .upkeep,
    .duringPhase .combat,
    .playerPred .you (.hasDesignation .citysBlessing),
    .playerPred .you (.hasDesignation .enduringStory),
    .playerPred .you .isMonarch,
    .castPred (.wasKicked .this),
    .castPred (.giftPromised .this),
    .castPred (.impendingPaid .this),
    .castPred (.castFrom .graveyard .this),
    .castPred (.manaSpentMatches .fromTreasure .this),
    .turnHistory (.scriedThisTurn .you),
    .turnHistory (.surveilledThisTurn .you),
    .turnHistory (.eventOccurredThisTurn .any (.permanentDied (.hasType .creature))),
    .turnHistory (.eventOccurredThisTurn .you (.permanentEntered (.hasType .artifact))),
    .turnHistory (.eventOccurredThisTurn .you (.attackedWith (.hasSubtype (.literal .hero)))),
    .turnHistory (.eventOccurredLastTurn .opponent (.dealtDamage false true)),
    .cmp .ge (.playerMetric .cardsDrawnThisTurn .you) (.const 3),
    .all #[.isYourTurn, .playerPred .you .isMonarch]
  ]
  cs.all fun c => parseCondition (toOracleStr c) == some c

-- `parseDuration` across all 11 `DurationExpr` constructors and `ToOracle` round-trips.
#guard
  let ds : Array DurationExpr := #[
    .untilEndOfTurn,
    .untilEndOfCombat,
    .untilEndOfStepOrPhase (.step .upkeep),
    .untilEndOfStepOrPhase (.phase .combat),
    .untilStepOrPhase (.step .declareAttackers),
    .untilStepOrPhase (.phase .ending),
    .untilNextTurnOf .you,
    .untilNextTurnOf (.target 0),
    .untilEndOfNextTurnOf .you,
    .whileInZone .this .battlefield,
    .untilLeavesBattlefield .this,
    .whileHasCounter .this .time,
    .whileInZone .triggerSubject .exile,
    .whileInZone .this .graveyard,
    .indefinite
  ]
  ds.all fun d => parseDuration (toOracleStr d) == some d

/-! ### 2. Live, LKI (`EventObject` / `GameSnapshot`), TokenSpec, and ManaSpec Evaluation -/

private def elf22 : CardDef := {
  name := "Test Elf"
  manaCost := ManaCost.ofGenericAndColors 1 [.green, .green]
  types := #[.creature]
  subtypes := #[.elf, .warrior]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
  keywords := #[Keyword.vigilance]
}

private def legendDragon : CardDef := {
  name := "Test Dragon"
  manaCost := ManaCost.ofGenericAndColors 3 [.red, .white]
  supertypes := #[.legendary]
  types := #[.creature]
  subtypes := #[.dragon]
  power := some (.fixed 5)
  toughness := some (.fixed 4)
  keywords := #[Keyword.flying]
}

private def testArtifact : CardDef := {
  name := "Test Relic"
  manaCost := ManaCost.ofGeneric 2
  types := #[.artifact]
}

private def testPw : CardDef := {
  name := "Test Jace"
  manaCost := ManaCost.ofGenericAndColors 2 [.blue, .blue]
  supertypes := #[.legendary]
  types := #[.planeswalker]
  subtypes := #[.jace]
  loyalty := some 4
}

private def testIsland : CardDef := {
  name := "Island"
  supertypes := #[.basic]
  types := #[.land]
  subtypes := #[.island]
}

private def testSwamp : CardDef := {
  name := "Swamp"
  supertypes := #[.basic]
  types := #[.land]
  subtypes := #[.swamp]
}

namespace EvalExprG1

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩

-- Build a rich board: p0 has Elf (2/2), Dragon (5/4 legendary), Relic (noncreature),
-- Jace (planeswalker w/ 4 loyalty counters), Mountain, Forest; p1 has Island, Swamp, Grizzly Bears.
private def g1 : Game := addPermanent afterDraw elf22 p0 p0
private def elfId : ObjectId := (lastPermanent g1).id
private def g2 : Game := addPermanent g1 legendDragon p0 p0
private def dragonId : ObjectId := (lastPermanent g2).id
private def g3 : Game := addPermanent g2 testArtifact p0 p0
private def relicId : ObjectId := (lastPermanent g3).id
private def g4 : Game :=
  insertObject g3 testPw p0 .battlefield (controller := some p0)
    (status := { counters := #[(.loyalty, 4)], chosenCreatureType := some .elf,
                 chosenColor := some .green, chosenName := some "Test Dragon",
                 chosenOdd := some true })
private def pwId : ObjectId := (lastPermanent g4).id
private def g5 : Game := addPermanent g4 mountain p0 p0
private def g6 : Game := addPermanent g5 forest p0 p0
private def g7 : Game := addPermanent g6 testIsland p1 p1
private def g8 : Game := addPermanent g7 testSwamp p1 p1
private def g9 : Game := addPermanent g8 grizzlyBears p1 p1
private def oppBearId : ObjectId := (lastPermanent g9).id
-- Put a +1/+1 counter on Elf (now 3/3) and tap Relic.
private def g10 : Game := g9.recordPutCounters elfId .plusOnePlusOne 1 (byPlayer := some p0)
private def g11 : Game := setTapped g10 relicId true
-- Put two cards in p0's graveyard (an instant and an artifact creature) for Delirium tests.
private def g12 : Game := insertObject g11 lightningBolt p0 (.graveyard p0)
private def g13 : Game :=
  insertObject g12 { testArtifact with name := "GY Artifact Creature", types := #[.artifact, .creature] } p0 (.graveyard p0)
-- Make p0 the monarch and give p0 a commander color identity (B/R) and 2 poison counters.
private def g14 : Game := g13.becomeMonarch p0 |>.addPlayerCounters p0 .poison 2
private def g15 : Game := { g14 with
  players := g14.players.modify 0 fun pl =>
    { pl with hasCommander := true, commanderColorIdentity := ColorSet.ofList [.black, .red] }
}
-- Give p0 a Ring-bearer designation on Elf.
private def g16 : Game := g15.setRingBearer p0 (some elfId)

private def env : EvalEnv := {
  controller := p0
  sourceId := some pwId
  targetSlots := #[#[.permanent dragonId], #[.player p1]]
  chosenX := 3
  stepEnv := #[(⟨0⟩, { objects := #[elfId, dragonId], movedCount := 2, excessDamage := 4, succeeded := true })]
}

-- Player queries
#guard
  EvalExpr.evalPlayer g16 env .you == #[p0] &&
  EvalExpr.evalPlayer g16 env .activePlayer == #[p0] &&
  EvalExpr.evalPlayer g16 env .monarch == #[p0] &&
  EvalExpr.evalPlayer g16 env (.target 1) == #[p1] &&
  EvalExpr.evalPlayer g16 env (.controllerOf (.target 0)) == #[p0] &&
  EvalExpr.evalPlayer g16 env (.matching .opponent .any) == #[p1] &&
  EvalExpr.evalPlayer g16 env (.matching .anyPlayer .isMonarch) == #[p0]

-- Object predicates: Layer 1–7d, CR 208.3 noncreature stat exclusion, chosenOnSource, Ring-bearer.
#guard
  let relicView := (EvalExpr.resolveObjectView? g16 env relicId).get!
  let elfView := (EvalExpr.resolveObjectView? g16 env elfId).get!
  let dragonView := (EvalExpr.resolveObjectView? g16 env dragonId).get!
  let pwView := (EvalExpr.resolveObjectView? g16 env pwId).get!
  -- Noncreature without printed P/T fails power comparison (CR 208.3)
  !EvalExpr.evalObjectPred g16 env relicView (.stat .power .le (.const 2)) &&
  !EvalExpr.evalObjectPred g16 env relicView (.statParity .power .even) &&
  -- Elf has 3/3 (2/2 + +1/+1 counter), vigilance, Ring-bearer, chosen subtype/color
  EvalExpr.evalObjectPred g16 env elfView (.stat .power .eq (.const 3)) &&
  EvalExpr.evalObjectPred g16 env elfView (.statParity .power .chosenOnSource) &&
  EvalExpr.evalObjectPred g16 env elfView (.hasKeyword (.simple .vigilance)) &&
  EvalExpr.evalObjectPred g16 env elfView (.hasDesignation .ringBearer) &&
  EvalExpr.evalObjectPred g16 env elfView (.hasSubtype .chosenOnSource) &&
  EvalExpr.evalObjectPred g16 env elfView (.hasColor .chosenOnSource) &&
  EvalExpr.evalObjectPred g16 env elfView (.counterCount (some .plusOnePlusOne) .ge (.const 1)) &&
  -- Dragon is legendary, flying, multicolored (2 colors), chosen name, commander identity match (red)
  EvalExpr.evalObjectPred g16 env dragonView (.colorCount .ge 2) &&
  EvalExpr.evalObjectPred g16 env dragonView (.hasKeyword (.simple .flying)) &&
  EvalExpr.evalObjectPred g16 env dragonView (.named .chosenOnSource) &&
  EvalExpr.evalObjectPred g16 env dragonView (.hasColor .commanderIdentity) &&
  -- Planeswalker loyalty is counter count on battlefield (CR 209.2 / 306.5b)
  EvalExpr.evalObjectPred g16 env pwView (.stat .loyalty .eq (.const 4))

-- Colorless never sharing a color (CR 105.2c), tapped, topOfLibrary order, extremum, diff.
#guard
  let relicView := (EvalExpr.resolveObjectView? g16 env relicId).get!
  let elfView := (EvalExpr.resolveObjectView? g16 env elfId).get!
  let oppBearView := (EvalExpr.resolveObjectView? g16 env oppBearId).get!
  let topCardExpected := (g16.player p0).library.back!
  -- Colorless objects do not share a color (CR 105.2c)
  !EvalExpr.evalObjectPred g16 env relicView (.shares .color (.inZones .battlefield (.hasType .artifact))) &&
  -- Elf and opponent's Bear share green
  EvalExpr.evalObjectPred g16 env elfView (.shares .color (.inZones .battlefield (.controlledBy .opponent))) &&
  -- Tapped status
  EvalExpr.evalObjectPred g16 env relicView (.tapped true) &&
  !EvalExpr.evalObjectPred g16 env elfView (.tapped true) &&
  -- topOfLibrary returns top (`library.back!`), not bottom (`library[0]!`)
  EvalExpr.evalObjectId? g16 env (.topOfLibrary .you (.const 1)) == some topCardExpected &&
  -- extremum picks Dragon (power 5) as max and Elf (power 3) as min among p0's creatures
  EvalExpr.evalObjectId? g16 env (.extremum .max .power ObjectExpr.creaturesYouControl) == some dragonId &&
  EvalExpr.evalObjectId? g16 env (.extremum .min .power ObjectExpr.creaturesYouControl) == some elfId &&
  -- diff removes Dragon from creaturesYouControl leaving only Elf
  (EvalExpr.evalObjects g16 env (.diff ObjectExpr.creaturesYouControl (.target 0))).filterMap ObjectView.id? == #[elfId] &&
  -- Opponent bear is controlled by opponent
  EvalExpr.evalObjectPred g16 env oppBearView (.controlledBy .opponent)

-- ValueExpr queries: aggregates, countDistinct powers, Domain, Delirium, planeswalker types.
#guard
  EvalExpr.evalValue g16 env .chosenX == 3 &&
  EvalExpr.evalValue g16 env (.objectStat .power (.target 0)) == 5 &&
  EvalExpr.evalValue g16 env (.counterCount (some .loyalty) .this) == 4 &&
  EvalExpr.evalValue g16 env (.aggregate .count .one ObjectExpr.creaturesYouControl) == 2 &&
  EvalExpr.evalValue g16 env (.aggregate .sum (.stat .power) ObjectExpr.creaturesYouControl) == 8 &&
  EvalExpr.evalValue g16 env (.aggregate .max (.stat .power) ObjectExpr.creaturesYouControl) == 5 &&
  EvalExpr.evalValue g16 env (.aggregate .min (.stat .power) ObjectExpr.creaturesYouControl) == 3 &&
  EvalExpr.evalValue g16 env (.aggregate .countDistinct (.stat .power) ObjectExpr.creaturesYouControl) == 2 &&
  EvalExpr.evalValue g16 env (.basicLandTypeCount ObjectExpr.landsYouControl) == 2 &&
  EvalExpr.evalValue g16 env (.cardTypeCount (.inZones .yourGraveyard .anyObject)) == 3 &&
  EvalExpr.evalValue g16 env (.subtypeCount .planeswalker (.inZones .battlefield (.controlledBy .you))) == 1

-- ValueExpr queries: devotion/manaSymbols, player metrics, step metrics, binary arithmetic (incl. divFloor by 0).
#guard
  EvalExpr.evalValue g16 env (.manaSymbols (ColorSet.singleton .green) (.inZones .battlefield (.controlledBy .you))) == 2 &&
  EvalExpr.evalValue g16 env (.manaSymbols (ColorSet.singleton .blue) (.inZones .battlefield (.controlledBy .you))) == 2 &&
  EvalExpr.evalValue g16 env (.playerMetric .life .you) == 20 &&
  EvalExpr.evalValue g16 env (.playerMetric .graveyardSize .you) == 2 &&
  EvalExpr.evalValue g16 env (.playerMetric .poisonCounters .you) == 2 &&
  EvalExpr.evalValue g16 env (.playerMetric .opponentsCount .you) == 1 &&
  EvalExpr.evalValue g16 env (.stepMetric .movedCount ⟨0⟩) == 2 &&
  EvalExpr.evalValue g16 env (.stepMetric .excessDamage ⟨0⟩) == 4 &&
  EvalExpr.evalValue g16 env (.binary .divFloor (.const 5) (.const 2)) == 2 &&
  EvalExpr.evalValue g16 env (.binary .divFloor (.const 5) (.const 0)) == 0

-- Condition & DurationExpr & LibraryPosSpec queries
#guard
  EvalExpr.evalCondition g16 env .isYourTurn &&
  !EvalExpr.evalCondition g16 env .isNight &&
  EvalExpr.evalCondition g16 env (.duringStep .precombatMain) &&
  EvalExpr.evalCondition g16 env (.duringPhase .precombatMain) &&
  EvalExpr.evalCondition g16 env (.playerPred .you .isMonarch) &&
  EvalExpr.evalCondition g16 env (.stepSucceeded ⟨0⟩) &&
  !EvalExpr.evalCondition g16 env (.turnHistory (.eventOccurredLastTurn .any (.permanentDied (.hasType .creature)))) &&
  EvalExpr.evalDuration g16 env .untilEndOfTurn == some .untilEndOfTurn &&
  EvalExpr.evalDuration g16 env (.untilNextTurnOf .you) == some (.untilNextTurnOf p0) &&
  EvalExpr.evalDuration g16 env (.whileInZone .this .battlefield) == some (.whileSourceOnBattlefield pwId) &&
  EvalExpr.evalDuration g16 env (.untilLeavesBattlefield (.target 0)) == some (.untilSourceLeaves dragonId) &&
  EvalExpr.evalDuration g16 env (.whileHasCounter .this .loyalty) == some (.whileSourceHasCounter pwId .loyalty) &&
  EvalExpr.evalDuration g16 env (.whileInZone (.target 0) .graveyard) == some (.whileInZone dragonId (.graveyard p0)) &&
  EvalExpr.evalLibraryPos g16 env (.fromTop (.const 3)) == .fromTop 3

-- CR 603.10 / CR 608.2h LKI & GameSnapshot evaluation after Elf dies
#guard
  let (gAfterDie, _) := g16.move elfId (.graveyard p0) none (verb := some .destroy) (cause := some (.gameRule .leavingZone))
  let envLki : EvalEnv := { env with triggerSubjectId := some elfId }
  let envSnap : EvalEnv := { env with lookBackState? := some g16 }
  -- Explicit frozen snapshot is used ONLY after the object leaves its zone (CR 113.7a / 608.2h)
  let dragonLkiSnap : EventObject := {
    (g16.snapshot (g16.findObject? dragonId).get!) with power := some 9
  }
  let envExplicitSnap : EvalEnv := {
    env with triggerSubjectId := some dragonId, triggerSubjectSnapshot := some dragonLkiSnap
  }
  let (gAfterDragonDies, _) :=
    g16.move dragonId (.graveyard p0) none (verb := some .destroy) (cause := some (.gameRule .leavingZone))
  -- Owner-scoped shared zone query (cards you own in exile vs opponent's)
  let gWithExile := insertObject (insertObject g16 lightningBolt p0 .exile) grizzlyBears p1 .exile
  let yourExile : ObjectExpr :=
    .inZones { zones := #[.exile], owner := .ofPlayer .you } .anyObject
  -- Elf left the battlefield (CR 400.7), yet LKI preserves its 3 power and +1/+1 counter (CR 608.2h)
  (gAfterDie.findObject? elfId).isNone &&
  EvalExpr.evalValue gAfterDie envLki (.objectStat .power .triggerSubject) == 3 &&
  EvalExpr.evalValue gAfterDie envLki (.counterCount (some .plusOnePlusOne) .triggerSubject) == 1 &&
  EvalExpr.evalPlayer gAfterDie envLki (.controllerOf .triggerSubject) == #[p0] &&
  EvalExpr.evalCondition gAfterDie envLki (.turnHistory (.eventOccurredThisTurn .you (.permanentDied (.hasType .creature)))) &&
  -- Look-back snapshot sees pre-death board count (2 creatures) while post-death board has 1
  EvalExpr.evalValue gAfterDie env (.aggregate .count .one ObjectExpr.creaturesYouControl) == 1 &&
  EvalExpr.evalValue gAfterDie envSnap (.aggregate .count .one ObjectExpr.creaturesYouControl) == 2 &&
  -- While Dragon is still live on the battlefield, read live Layer 1–7d power (5);
  -- only after Dragon leaves its zone does the explicit LKI snapshot (9) apply (CR 113.7a / 608.2h).
  EvalExpr.evalValue g16 envExplicitSnap (.objectStat .power .triggerSubject) == 5 &&
  EvalExpr.evalValue gAfterDragonDies envExplicitSnap (.objectStat .power .triggerSubject) == 9 &&
  -- Owner-scoped exile sees only p0's exiled card
  (EvalExpr.evalObjects gWithExile env yourExile).size == 1

-- Generalized `TokenSpec`: dynamic `ValueExpr` P/T & general `ObjectExpr` `copyOf`
#guard
  let dynTokenSpec : TokenSpec := .custom {
    name? := some "Pack Avatar"
    types := #[.creature]
    subtypes := #[.avatar]
    colors := ColorSet.singleton .green
    power? := some (.aggregate .count .one ObjectExpr.creaturesYouControl)
    toughness? := some (.aggregate .count .one ObjectExpr.creaturesYouControl)
  }
  let maxPowerCopySpec : TokenSpec :=
    .copyOf (.extremum .max .power ObjectExpr.creaturesYouControl) #[.removeSupertype .legendary]
  let gDynTok := g16.createKindTokens p0 dynTokenSpec 1
  let dynObj := lastPermanent gDynTok
  -- Context-independent `tokenPrinted?` returns `none` for dynamic `ValueExpr` P/T
  (Game.tokenPrinted? dynTokenSpec).isNone &&
  -- `resolveTokenPrinted?` & `createKindTokens` evaluate dynamic P/T = 2/2 (p0 controls 2 creatures)
  (g16.resolveTokenPrinted? dynTokenSpec (controller := p0)).map (fun c => (c.power, c.toughness)) ==
    some (some (.fixed 2), some (.fixed 2)) &&
  dynObj.name == "Pack Avatar" && gDynTok.power dynObj == 2 && gDynTok.toughness dynObj == 2 &&
  -- Generalized `.copyOf (.extremum .max .power .creaturesYouControl)` copies Dragon without legendary
  (g16.resolveTokenPrinted? maxPowerCopySpec (controller := p0)).map
    (fun c => (c.name, c.power, c.supertypes.contains .legendary, c.isToken)) ==
    some ("Test Dragon", some (.fixed 5), false, true)

-- Generalized `ManaSpec` / `ManaPoolPalette` via `Game.evalManaSpec`
#guard
  let elfCountMana : ManaSpec :=
    .sequence #[(ManaType.colored .green, .aggregate .count .one (.controlledOfSubtype .elf))]
  let distinctPowerMana : ManaSpec :=
    .oneOf .anyColor (.aggregate .countDistinct (.stat .power) ObjectExpr.creaturesYouControl)
  let cmdIdMana : ManaSpec := .colorAmong (.commanderColorIdentity .you)
  let moxAmberMana : ManaSpec := .colorAmong (.colorsAmong .legendaryCreaturesAndPlaneswalkersYouControl)
  let exoticOrchardMana : ManaSpec := .colorAmong (.typesLandsCouldProduce .landsOpponentsControl)
  let reflectingPoolMana : ManaSpec := .colorAmong (.typesLandsCouldProduce .otherLandsYouControl)
  g16.evalManaSpec env elfCountMana == .fixed #[.colored .green] &&
  g16.evalManaSpec env distinctPowerMana == .oneOf anyColorMana 2 &&
  g16.evalManaSpec env cmdIdMana == .colorAmong #[.colored .black, .colored .red] &&
  g16.evalManaSpec env moxAmberMana == .colorAmong #[.colored .white, .colored .blue, .colored .red] &&
  g16.evalManaSpec env exoticOrchardMana == .colorAmong #[.colored .blue, .colored .black] &&
  g16.evalManaSpec env reflectingPoolMana == .colorAmong #[.colored .red, .colored .green]

end EvalExprG1

/-! ### 3. Regression Tests for CR Edge Cases (208.3, 112.1, 108.2/111.6, 506.5, 509.1h, 707.2 Ties) -/

private def testVehicle : CardDef := {
  name := "Test Skyship"
  manaCost := ManaCost.ofGeneric 3
  types := #[.artifact]
  subtypes := #[.vehicle]
  power := some (.fixed 4)
  toughness := some (.fixed 4)
}

private def testColossus : CardDef := {
  name := "Test Colossus"
  manaCost := ManaCost.ofGenericAndColors 4 [.green]
  types := #[.creature]
  subtypes := #[.giant]
  power := some (.fixed 5)
  toughness := some (.fixed 5)
}

-- CR 208.3: uncrewed Vehicle has NO power or toughness (both live and LKI), even with printed 4/4.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := afterDraw
  let g1 := addPermanent g0 testVehicle p0 p0
  let vehId := (lastPermanent g1).id
  let vehLiveView := (EvalExpr.resolveObjectView? g1 { controller := p0 } vehId).get!
  let vehSnap : EventObject := g1.snapshot (g1.findObject? vehId).get!
  let g2 := insertObject g1 elf22 p0 (.graveyard p0)
  let gyElfId := (g2.player p0).graveyard.back!
  let gyElfView := (EvalExpr.resolveObjectView? g2 { controller := p0 } gyElfId).get!
  let env : EvalEnv := { controller := p0 }
  -- Live uncrewed Vehicle has no power/toughness (CR 208.3)
  (EvalExpr.viewStat? g1 vehLiveView .power).isNone &&
  (EvalExpr.viewStat? g1 vehLiveView .toughness).isNone &&
  !EvalExpr.evalObjectPred g1 env vehLiveView (.stat .power .ge (.const 1)) &&
  !EvalExpr.evalObjectPred g1 env vehLiveView (.stat .power .le (.const 10)) &&
  !EvalExpr.evalObjectPred g1 env vehLiveView (.statParity .power .even) &&
  -- LKI snapshot of uncrewed Vehicle also has no power/toughness even if `eo.power` was populated
  (EvalExpr.viewStat? g1 (.lki { vehSnap with power := some 4, toughness := some 4 }) .power).isNone &&
  (EvalExpr.viewStat? g1 (.lki { vehSnap with power := some 4, toughness := some 4 }) .toughness).isNone &&
  !EvalExpr.evalObjectPred g1 env (.lki { vehSnap with power := some 4 }) (.stat .power .eq (.const 4)) &&
  -- Creature card in graveyard DOES have printed power/toughness
  EvalExpr.viewStat? g2 gyElfView .power == some 2 &&
  EvalExpr.viewStat? g2 gyElfView .toughness == some 2

-- CR 112.1 ("spell" excludes stack abilities) & CR 108.2 / 111.6 ("card"/"permanent card" excludes tokens).
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := afterDraw
  let g1 := addPermanent g0 elf22 p0 p0
  let elfObj := lastPermanent g1
  let g2 := g1.createKindTokens p0 .bear 1
  let tokId := (lastPermanent g2).id
  -- Put a real instant spell AND a stack ability onto the stack.
  let g3 := insertObject g2 lightningBolt p0 .stack (controller := some p0)
  let boltId := (g3.objects.back!).id
  let g4 := g3.putStackEntry p0 boltId
  let (g5, abObj) := g4.putStackAbility elfObj p0 (abilityEffect := some (.draw 1))
  let env : EvalEnv := { controller := p0 }
  let spellFilter := (parseNounPhrase "target spell").get!.filter
  let noncreatureSpellFilter := (parseNounPhrase "target noncreature spell").get!.filter
  let permCardFilter := (parseNounPhrase "permanent card you control").get!.filter
  let creatureCardsFilter := (parseNounPhrase "creature cards you control").get!.filter
  let spellsMatched := (EvalExpr.evalObjects g5 env spellFilter.toExpr).filterMap ObjectView.id?
  let noncreatureMatched := (EvalExpr.evalObjects g5 env noncreatureSpellFilter.toExpr).filterMap ObjectView.id?
  let permCardsMatched := (EvalExpr.evalObjects g5 env permCardFilter.toExpr).filterMap ObjectView.id?
  let creatureCardsMatched := (EvalExpr.evalObjects g5 env creatureCardsFilter.toExpr).filterMap ObjectView.id?
  -- Both "target spell" and "target noncreature spell" match Bolt and REJECT the stack ability
  spellsMatched == #[boltId] &&
  !spellsMatched.contains abObj.id &&
  noncreatureMatched == #[boltId] &&
  !noncreatureMatched.contains abObj.id &&
  -- Both "permanent card you control" and "creature cards you control" include Elf and REJECT the Bear token
  permCardsMatched.contains elfObj.id && !permCardsMatched.contains tokId &&
  creatureCardsMatched == #[elfObj.id] && !creatureCardsMatched.contains tokId

-- CR 506.5 (LKI `attackingAlone`) & CR 509.1h (LKI `.blocked` / `.unblocked` via `becameBlocked`).
namespace EvalExprG2

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩

-- Case A: Solo attacker declared, marked blocked via `Game.markBlocked`, then dies.
#guard
  let gA1 := addPermanent afterDraw elf22 p0 p0
  let soloId := (lastPermanent gA1).id
  let soloSnap := gA1.snapshot (gA1.findObject? soloId).get!
  let gA2 := gA1.record (GameEvent.attackersDeclared gA1.turnNumber p0 #[(soloSnap, .player p1)])
  let gA3 := gA2.markBlocked soloId #[]
  let (gA4, _) := gA3.move soloId (.graveyard p0) none (verb := some .destroy) (cause := some (.gameRule .leavingZone))
  let envSolo : EvalEnv := { controller := p0, triggerSubjectId := some soloId }
  let soloLki := (EvalExpr.resolveObjectView? gA4 envSolo soloId).get!
  EvalExpr.evalObjectPred gA4 envSolo soloLki (.combatRole .attackingAlone) &&
  EvalExpr.evalObjectPred gA4 envSolo soloLki (.combatRole .blocked) &&
  !EvalExpr.evalObjectPred gA4 envSolo soloLki (.combatRole .unblocked)

private def gB1 : Game := addPermanent (addPermanent afterDraw elf22 p0 p0) legendDragon p0 p0
private def a1Id : ObjectId := (gB1.objects[gB1.objects.size - 2]!).id
private def a2Id : ObjectId := (gB1.objects[gB1.objects.size - 1]!).id
private def gB2 : Game :=
  gB1.record (GameEvent.attackersDeclared gB1.turnNumber p0 #[
    (gB1.snapshot (gB1.findObject? a1Id).get!, .player p1),
    (gB1.snapshot (gB1.findObject? a2Id).get!, .player p1)
  ])

-- Case B: Two co-attackers declared; attacker 1 dies while attacker 2 stays on board (unblocked).
#guard
  let (gB3, _) := gB2.move a1Id (.graveyard p0) none (verb := some .destroy) (cause := some (.gameRule .leavingZone))
  let envB : EvalEnv := { controller := p0, triggerSubjectId := some a1Id }
  let a1LkiB := (EvalExpr.resolveObjectView? gB3 envB a1Id).get!
  !EvalExpr.evalObjectPred gB3 envB a1LkiB (.combatRole .attackingAlone) &&
  !EvalExpr.evalObjectPred gB3 envB a1LkiB (.combatRole .blocked) &&
  EvalExpr.evalObjectPred gB3 envB a1LkiB (.combatRole .unblocked)

-- Case C: Both co-attackers die simultaneously in the same batch (0 attackers left on board);
-- NEITHER was attacking alone!
#guard
  let gC := gB2.withBatch (some (.gameRule .leavingZone)) fun g =>
    let (g, _) := g.move a1Id (.graveyard p0) none (verb := some .destroy) (cause := some (.gameRule .leavingZone))
    let (g, _) := g.move a2Id (.graveyard p0) none (verb := some .destroy) (cause := some (.gameRule .leavingZone))
    g
  let a1LkiC := (EvalExpr.resolveObjectView? gC { controller := p0 } a1Id).get!
  let a2LkiC := (EvalExpr.resolveObjectView? gC { controller := p0 } a2Id).get!
  !EvalExpr.evalObjectPred gC { controller := p0 } a1LkiC (.combatRole .attackingAlone) &&
  !EvalExpr.evalObjectPred gC { controller := p0 } a2LkiC (.combatRole .attackingAlone)

-- Case D: Extra combat phase starts later on the same turn — earlier combat's LKI
-- `attackingAlone` and `becameBlocked` must remain anchored on the combat phase where
-- those creatures departed, while a solo unblocked attacker in combat 2 stays isolated.
#guard
  let gD0 := addPermanent (addPermanent afterDraw elf22 p0 p0) legendDragon p0 p0
  let d1Id := (gD0.objects[gD0.objects.size - 2]!).id
  let d2Id := (gD0.objects[gD0.objects.size - 1]!).id
  let gD1 := gD0.record (GameEvent.phaseBegan gD0.turnNumber .combat)
  let gD2 := gD1.record (GameEvent.attackersDeclared gD1.turnNumber p0 #[
    (gD1.snapshot (gD1.findObject? d1Id).get!, .player p1),
    (gD1.snapshot (gD1.findObject? d2Id).get!, .player p1)
  ])
  let gD3 := gD2.markBlocked d1Id #[]
  let gD4 := gD3.withBatch (some (.gameRule .leavingZone)) fun g =>
    let (g, _) := g.move d1Id (.graveyard p0) none (verb := some .destroy) (cause := some (.gameRule .leavingZone))
    let (g, _) := g.move d2Id (.graveyard p0) none (verb := some .destroy) (cause := some (.gameRule .leavingZone))
    g
  -- Start a second combat phase on the same turn with a fresh solo unblocked attacker.
  let gD5 := addPermanent (gD4.record (GameEvent.phaseBegan gD4.turnNumber .combat)) grizzlyBears p0 p0
  let d3Id := (lastPermanent gD5).id
  let gD6 := gD5.record (GameEvent.attackersDeclared gD5.turnNumber p0 #[
    (gD5.snapshot (gD5.findObject? d3Id).get!, .player p1)
  ])
  let (gD7, _) := gD6.move d3Id (.graveyard p0) none (verb := some .destroy) (cause := some (.gameRule .leavingZone))
  let d1LkiD := (EvalExpr.resolveObjectView? gD7 { controller := p0 } d1Id).get!
  let d3LkiD := (EvalExpr.resolveObjectView? gD7 { controller := p0 } d3Id).get!
  -- `d1` from combat 1 was NOT attacking alone and WAS blocked, even after combat 2 started
  !EvalExpr.evalObjectPred gD7 { controller := p0 } d1LkiD (.combatRole .attackingAlone) &&
  EvalExpr.evalObjectPred gD7 { controller := p0 } d1LkiD (.combatRole .blocked) &&
  !EvalExpr.evalObjectPred gD7 { controller := p0 } d1LkiD (.combatRole .unblocked) &&
  -- `d3` from combat 2 WAS attacking alone and WAS unblocked
  EvalExpr.evalObjectPred gD7 { controller := p0 } d3LkiD (.combatRole .attackingAlone) &&
  !EvalExpr.evalObjectPred gD7 { controller := p0 } d3LkiD (.combatRole .blocked) &&
  EvalExpr.evalObjectPred gD7 { controller := p0 } d3LkiD (.combatRole .unblocked)

-- Case E: Earlier-turn death (`.eventOccurredLastTurn` & direct LKI on the next turn):
-- `e1` attacks alongside co-attacker `e2`, becomes blocked via `Game.markBlocked`, and dies on
-- turn `T`; `e2` is removed from combat so turn `T + 1` has 0 live attackers. On turn `T + 1`,
-- both direct LKI evaluation and `.eventOccurredLastTurn` queries (including parsed Oracle text)
-- must still reconstruct `e1`'s turn-`T` combat window (NOT attacking alone, blocked, NOT
-- unblocked), even if a fresh solo unblocked creature `e3` attacks and dies on turn `T + 1`.
#guard
  let gE0 := addPermanent (addPermanent afterDraw elf22 p0 p0) legendDragon p0 p0
  let e1Id := (gE0.objects[gE0.objects.size - 2]!).id
  let e2Id := (gE0.objects[gE0.objects.size - 1]!).id
  let gE1 := gE0.record (GameEvent.phaseBegan gE0.turnNumber .combat)
  let gE2 := gE1.record (GameEvent.attackersDeclared gE1.turnNumber p0 #[
    (gE1.snapshot (gE1.findObject? e1Id).get!, .player p1),
    (gE1.snapshot (gE1.findObject? e2Id).get!, .player p1)
  ])
  let gE3 := gE2.markBlocked e1Id #[]
  let (gE4, _) := gE3.move e1Id (.graveyard p0) none (verb := some .destroy) (cause := some (.gameRule .leavingZone))
  let gE5 := gE4.clearCombat
  -- Advance to turn `T + 1` (0 live attackers on board).
  let gE6 := { gE5 with turnNumber := gE5.turnNumber + 1 }
  let envE : EvalEnv := { controller := p0 }
  let e1LkiE := (EvalExpr.resolveObjectView? gE6 envE e1Id).get!
  let parsedAloneLastTurn := (parseCondition "a creature attacking alone died last turn").get!
  let parsedBlockedLastTurn := (parseCondition "a blocked creature died last turn").get!
  let caseEBase :=
    -- Direct LKI evaluation on turn `T + 1`
    !EvalExpr.evalObjectPred gE6 envE e1LkiE (.combatRole .attackingAlone) &&
    EvalExpr.evalObjectPred gE6 envE e1LkiE (.combatRole .blocked) &&
    !EvalExpr.evalObjectPred gE6 envE e1LkiE (.combatRole .unblocked) &&
    -- `.eventOccurredLastTurn` via both AST and parsed Oracle conditions
    !EvalExpr.evalCondition gE6 envE (.turnHistory (.eventOccurredLastTurn .any (.permanentDied (.combatRole .attackingAlone)))) &&
    EvalExpr.evalCondition gE6 envE (.turnHistory (.eventOccurredLastTurn .any (.permanentDied (.combatRole .blocked)))) &&
    !EvalExpr.evalCondition gE6 envE (.turnHistory (.eventOccurredLastTurn .any (.permanentDied (.combatRole .unblocked)))) &&
    !EvalExpr.evalCondition gE6 envE parsedAloneLastTurn &&
    EvalExpr.evalCondition gE6 envE parsedBlockedLastTurn
  -- Also verify a fresh solo unblocked death on turn `T + 1` stays isolated from turn `T`.
  let gE7 := addPermanent (gE6.record (GameEvent.phaseBegan gE6.turnNumber .combat)) grizzlyBears p0 p0
  let e3Id := (lastPermanent gE7).id
  let gE8 := gE7.record (GameEvent.attackersDeclared gE7.turnNumber p0 #[
    (gE7.snapshot (gE7.findObject? e3Id).get!, .player p1)
  ])
  let (gE9, _) := gE8.move e3Id (.graveyard p0) none (verb := some .destroy) (cause := some (.gameRule .leavingZone))
  caseEBase &&
  !EvalExpr.evalCondition gE9 envE parsedAloneLastTurn &&
  EvalExpr.evalCondition gE9 envE parsedBlockedLastTurn &&
  EvalExpr.evalCondition gE9 envE (.turnHistory (.eventOccurredThisTurn .any (.permanentDied (.combatRole .attackingAlone)))) &&
  !EvalExpr.evalCondition gE9 envE (.turnHistory (.eventOccurredThisTurn .any (.permanentDied (.combatRole .blocked)))) &&
  EvalExpr.evalCondition gE9 envE (.turnHistory (.eventOccurredThisTurn .any (.permanentDied (.combatRole .unblocked))))

end EvalExprG2

-- CR 707.2 / 707.9 / 508.4: tied `ObjectExpr.extremum` in `TokenSpec.copyOf` prompts
-- controller to choose, and attacking copies continue through per-token `promptEnteringAttackItems`.
namespace EvalExprG3

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def g1 : Game := addPermanent afterDraw legendDragon p0 p0
private def dragonId : ObjectId := (lastPermanent g1).id
private def g2 : Game := addPermanent g1 testColossus p0 p0
private def colossusId : ObjectId := (lastPermanent g2).id
private def maxPowerCopySpec : TokenSpec :=
  .copyOf (.extremum .max .power ObjectExpr.creaturesYouControl) #[.removeSupertype .legendary]
private def gPaused : Game := g2.createKindTokens p0 maxPowerCopySpec 1

#guard
  let cands :=
    g2.resolveCopyTokenCandidates (.extremum .max .power ObjectExpr.creaturesYouControl)
      #[.removeSupertype .legendary] (controller := p0)
  let pausedOk :=
    match gPaused.pending with
    | .resolutionChoice who (.chooseObjects { candidates := ids, action := .createTokenCopy _ 1 false false none .., .. }) =>
      who == p0 && ids == #[dragonId, colossusId]
    | _ => false
  cands.size == 2 &&
  (g2.resolveTokenPrinted? maxPowerCopySpec (controller := p0)).isNone &&
  pausedOk

-- Choose the SECOND tied creature (`colossusId`), proving the player's choice (not board order) wins.
#guard
  match gPaused.answerResolutionChoice p0 (.objects #[colossusId]) with
  | .ok gDone =>
    let tok := lastPermanent gDone
    gDone.pending == .none &&
    tok.name == "Test Colossus" && tok.printed.isToken &&
    gDone.power tok == 5 && gDone.toughness tok == 5
  | .error _ => false

-- Tied attacking copies (`count := 2`) with an opponent planeswalker must offer per-token
-- CR 508.4 `chooseEnteringAttackTarget` prompts after choosing which tied creature to copy.
#guard
  let gWithOppPw := (insertObject g2 testPw p1 .battlefield (controller := some p1)
    (status := { counters := #[(.loyalty, 4)] })).beginStep .declareAttackers
  let oppPwId := (lastPermanent gWithOppPw).id
  let gAtkTie := gWithOppPw.createAndMarkTokensAttacking p0 maxPowerCopySpec 2
    (tapped := true) (holds := true)
  match gAtkTie.pending with
  | .resolutionChoice who (.chooseObjects { candidates := ids, action := .createTokenCopy _ 2 true true none .., .. }) =>
    who == p0 && ids == #[dragonId, colossusId] &&
    match gAtkTie.answerResolutionChoice p0 (.objects #[colossusId]) with
    | .ok gNeedAtk1 =>
      match gNeedAtk1.pending with
      | .resolutionChoice who1 (.chooseEnteringAttackTarget rem1 _ _) =>
        who1 == p0 && rem1.size == 2 &&
        rem1[0]!.options.contains (.player p1) &&
        rem1[0]!.options.contains (.planeswalker oppPwId) &&
        -- Send token 1 at opponent's planeswalker, token 2 at opponent player
        match gNeedAtk1.answerResolutionChoice p0 (.objects #[oppPwId]) with
        | .ok gNeedAtk2 =>
          match gNeedAtk2.pending with
          | .resolutionChoice who2 (.chooseEnteringAttackTarget rem2 _ _) =>
            who2 == p0 && rem2.size == 1 &&
            match gNeedAtk2.answerResolutionChoice p0 (.mode 0) with
            | .ok gDone =>
              let toks := gDone.objects.filter fun o =>
                o.isOnBattlefield && o.printed.isToken && o.name == "Test Colossus"
              gDone.pending == .none &&
              toks.size == 2 &&
              toks.any (fun t => t.status.attacking && t.status.attackingTarget == some (.planeswalker oppPwId)) &&
              toks.any (fun t => t.status.attacking && t.status.attackingTarget == some (.player p1))
            | .error _ => false
          | _ => false
        | .error _ => false
      | _ => false
    | .error _ => false
  | _ => false

end EvalExprG3

/-! ### 4. CR 2026-11-06 Regression Tests (Rules metadata, 208.3, 707.2, 701.27e/j, 712.11b/12a, 201.4f) -/

#guard Rules.effectiveDate == "2026-11-06"
#guard Rules.publicationStamp == "20261106"
#guard Rules.sourceUrl == "https://media.wizards.com/2026/downloads/MagicCompRules%2020261106.txt"

-- CR 208.3 & CR 707.2: off-battlefield noncreature objects with top-level printed P/T
-- (e.g. a Vehicle card in a graveyard) have that P/T, whereas noncreature cards without
-- top-level printed P/T (e.g. a Spacecraft without printed P/T outside its abilities) do not;
-- LKI `.defense` reads `eo.copiable` (CR 707.2) and masks face-down permanents.
namespace EvalExprG4

private def p0 : PlayerId := ⟨0⟩
private def testSpacecraft : CardDef := {
  name := "Test Spacecraft"
  manaCost := ManaCost.ofGeneric 3
  types := #[.artifact]
  subtypes := #[.spacecraft]
}
private def testBattle : CardDef := {
  name := "Test Siege"
  manaCost := ManaCost.ofGeneric 3
  types := #[.battle]
  subtypes := #[.siege]
  defense := some 5
}
private def g1 : Game := insertObject afterDraw testVehicle p0 (.graveyard p0)
private def g2 : Game := insertObject g1 testSpacecraft p0 (.graveyard p0)

-- Off-battlefield Vehicle has printed 4/4 (CR 208.3)
#guard
  let gyVehId := (g1.player p0).graveyard.back!
  let gyVehLive := (EvalExpr.resolveObjectView? g1 { controller := p0 } gyVehId).get!
  let gyVehSnap : EventObject := g1.snapshot (g1.findObject? gyVehId).get!
  EvalExpr.viewStat? g1 gyVehLive .power == some 4 &&
  EvalExpr.viewStat? g1 gyVehLive .toughness == some 4 &&
  EvalExpr.viewStat? g1 (.lki gyVehSnap) .power == some 4 &&
  EvalExpr.viewStat? g1 (.lki gyVehSnap) .toughness == some 4

-- Off-battlefield Spacecraft without top-level printed P/T has no P/T (CR 208.3)
#guard
  let gyShipId := (g2.player p0).graveyard.back!
  let gyShipLive := (EvalExpr.resolveObjectView? g2 { controller := p0 } gyShipId).get!
  let gyShipSnap : EventObject := g2.snapshot (g2.findObject? gyShipId).get!
  (EvalExpr.viewStat? g2 gyShipLive .power).isNone &&
  (EvalExpr.viewStat? g2 gyShipLive .toughness).isNone &&
  (EvalExpr.viewStat? g2 (.lki gyShipSnap) .power).isNone &&
  (EvalExpr.viewStat? g2 (.lki gyShipSnap) .toughness).isNone

-- Copiable defense is preserved in LKI (CR 707.2) and masked when face down
#guard
  let g3 := addPermanent g2 testSpacecraft p0 p0
  let bfShip := lastPermanent g3
  let copyBattleSnap : EventObject := {
    g3.snapshot bfShip with
    printed := some testSpacecraft
    copiable := some testBattle
  }
  let faceDownBattleSnap : EventObject := {
    copyBattleSnap with
    faceDown := true
  }
  EvalExpr.viewStat? g3 (.lki copyBattleSnap) .defense == some 5 &&
  (EvalExpr.viewStat? g3 (.lki faceDownBattleSnap) .defense).isNone

end EvalExprG4

-- CR 701.27e / 701.27j / 712.11b / 712.12a: DFC instant/sorcery face guards on
-- transforming and entering the battlefield, and face-down transform guard.
namespace EvalExprG5

private def p0 : PlayerId := ⟨0⟩
private def sorceryBack : CardDef := {
  name := "Back Sorcery"
  types := #[.sorcery]
}
private def creatureFront : CardDef := {
  name := "Front Creature"
  manaCost := ManaCost.ofGeneric 2
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
  otherFace := some sorceryBack
}
private def creatureBack : CardDef := {
  name := "Back Creature"
  types := #[.creature]
  power := some (.fixed 3)
  toughness := some (.fixed 3)
}
private def instantFrontMdfc : CardDef := {
  name := "Front Instant"
  manaCost := ManaCost.ofGeneric 1
  types := #[.instant]
  otherFace := some creatureBack
}
private def twoFaceCreature : CardDef := {
  name := "Two-Face Creature"
  manaCost := ManaCost.ofGeneric 2
  types := #[.creature]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
  otherFace := some creatureBack
}
private def gSt1 : Game := insertObject afterDraw creatureFront p0 .stack (controller := some p0)
private def stId : ObjectId := (gSt1.objects.back!).id

-- 1. CR 701.27e: transforming into an instant/sorcery back face does nothing
#guard
  let gT1 := addPermanent afterDraw creatureFront p0 p0
  let frontId := (lastPermanent gT1).id
  let gT2 := gT1.transformPermanent p0 (some frontId)
  (gT2.findObject? frontId).any fun o =>
    gT2.name o == "Front Creature" && !o.status.transformed

-- 2. CR 712.12a: face-down DFC cannot transform
#guard
  let gFd1 := insertObject afterDraw twoFaceCreature p0 .battlefield (controller := some p0)
    (status := { faceDown := true })
  let fdId := (lastPermanent gFd1).id
  let gFd2 := gFd1.transformPermanent p0 (some fdId)
  (gFd2.findObject? fdId).any fun o =>
    o.status.faceDown && !o.status.transformed

-- 3. CR 712.11b: DFC with sorcery back face put onto battlefield transformed from exile stays in exile
#guard
  let gEx1 := insertObject afterDraw creatureFront p0 .exile
  let exId := (gEx1.objects.back!).id
  let (gEx2, _) := gEx1.putOntoBattlefield exId p0 (nightBack := true)
  (gEx2.findObject? exId).any (·.zone == .exile) &&
  !gEx2.battlefield.any (fun o => gEx2.name o == "Front Creature" || gEx2.name o == "Back Sorcery")

-- 4. CR 701.27j / 712.11b: DFC spell with sorcery back face entering transformed from stack goes to graveyard
#guard
  let (gSt2, gyId) := gSt1.putOntoBattlefield stId p0 (nightBack := true)
  (gSt2.findObject? gyId).any (·.zone == .graveyard p0) &&
  !gSt2.battlefield.any (fun o => gSt2.name o == "Front Creature" || gSt2.name o == "Back Sorcery")

-- 5. CR 712.11b: MDFC with instant front face stays in graveyard when put front-face-up,
--    but enters legally when put onto the battlefield transformed (creature back face up).
#guard
  let gMd1 := insertObject afterDraw instantFrontMdfc p0 (.graveyard p0)
  let mdId := (gMd1.player p0).graveyard.back!
  let (gMdStay, _) := gMd1.putOntoBattlefield mdId p0
  let (gMdBack, enteredId) := gMd1.putOntoBattlefield mdId p0 (nightBack := true)
  (gMdStay.findObject? mdId).any (·.zone == .graveyard p0) &&
  (gMdBack.findObject? enteredId).any (fun o => o.isOnBattlefield && gMdBack.name o == "Back Creature")

-- 6. CR 701.27j / 704.5e: copy of a DFC spell with a sorcery back face entering
--    transformed goes to its owner's graveyard first (recording the stack→graveyard
--    zone change), then ceases to exist when SBAs run (CR 704.5e).
#guard
  let (gCp1, copyId?) := gSt1.copyStackSpellWithId (gSt1.object! stId) p0
  let copyId := copyId?.getD ⟨0⟩
  let (gCp2, gyCopyId) := gCp1.putOntoBattlefield copyId p0 (nightBack := true)
  let copyMovedEvent :=
    gCp2.events.any fun e =>
      match e with
      | .rules _ (.zone (.moved before after .stack (.graveyard owner) _ _ _ _)) _ _ =>
        before.id == some copyId && before.isCopy &&
        after.id == some gyCopyId && after.isCopy && owner == p0
      | _ => false
  let gCp3 := gCp2.checkSBA
  let copyCeasedEvent :=
    gCp3.events.any fun e =>
      match e with
      | .rules _ (.zone (.ceasedToExist obj)) (.stateBased .copyOutsideStackOrBf) _ =>
        obj.id == some gyCopyId && obj.isCopy
      | _ => false
  copyId?.isSome &&
  (gCp2.findObject? gyCopyId).any (fun o => o.zone == .graveyard p0 && o.isCopy) &&
  !gCp2.battlefield.any (fun o => gCp2.name o == "Front Creature" || gCp2.name o == "Back Sorcery") &&
  copyMovedEvent &&
  (gCp3.findObject? gyCopyId).isNone &&
  copyCeasedEvent

end EvalExprG5

-- CR 201.4f: alternative names of adventurer (CR 716) and preparation (CR 723) cards are valid card names.
#guard
  let p0 : PlayerId := ⟨0⟩
  let advCard : CardDef := {
    name := "Test Adventurer"
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    subFaces := #[{ kind := .adventure, name := "Test Adventure Spell", types := #[.instant] }]
  }
  let prepCard : CardDef := {
    name := "Test Prepared Mage"
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    subFaces := #[{ kind := .prepare, name := "Test Prepare Spell", types := #[.sorcery] }]
  }
  let g := insertObject (insertObject afterDraw advCard p0 (.hand p0)) prepCard p0 (.hand p0)
  g.isNonlandCardName "Test Adventure Spell" &&
  g.isNonlandCardName "Test Prepare Spell"

end Mtg.Engine.Tests.EvalExprSuite
end

/-! ## Consolidated from `CostKeywords.lean` -/

section
/-!
# Compositional `CostSpec` & Parameterized `KeywordAbility` Runtime Tests

Comprehensive gameplay `#guard` regression suite for compositional costs and
parameterized keywords (see `docs/card-and-ability-model.md` and
`docs/game-evaluation.md`, anchored to the 6 November 2026 CR):
1. All 15 CR 122.1b keyword counters in Layer 6 gameplay (including `.decayed`,
   `.exalted`, `.hexproof`, CR 702.4b/702.7b `firstStrike` vs `doubleStrike`,
   and CR 613.7c timestamp ordering with `losesAbilitiesUntilEot`).
2. Layer 3 `HasTextChange` on `KeywordAbility` in gameplay (Islandwalk →
   Swampwalk via `TextChange.replaceCreatureType`; Protection from blue →
   Protection from red via `TextChange.replaceColorWord`).
3. CR 606.5 / 606.6 net loyalty calculation on multi-loyalty `CostSpec`
   (`[+1]` + `[-4]` → net `-3`, `[+3]` + `[-1]` → net `+2`, `[-X]` + `[+1]`).
4. `StaticAbility.cantBeBlocked` & `ContinuousEffectSpec.cantBeBlockedUntilEot`
   (CR 509.1b non-keyword evasion + Layer 6 timestamp interaction + Equipment).
5. Compositional `KeywordAbility.ward` payment across colored mana, pay life,
   arbitrary poison counters, `.or` choice, and CR 702.21b multiplicity.
6. Compositional `parseOracleCard` + `KeywordAbility.expand` on novel
   parameterized keywords and `CostSpec`s.
-/

namespace Mtg.Engine.Tests.CostKeywordsSuite

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩

private def testCause : EventCause := .oneShotEffect none none

private def namedPerm (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing permanent {name}"

private def enterPerm (g : Game) (card : CardDef) (p : PlayerId) : Game :=
  let g := insertObject g card p (.hand p)
  let id := (g.player p).hand.back!
  (g.move id .battlefield (some p) (cause := some testCause)).1

/-! ### 1. All 15 CR 122.1b Keyword Counters in Gameplay -/

private def all15KeywordCounters : Array (CounterKind × KeywordAbility × KeywordTag) := #[
  (.flying, Keyword.flying, .simple .flying),
  (.firstStrike, Keyword.firstStrike, .simple .firstStrike),
  (.doubleStrike, Keyword.doubleStrike, .simple .doubleStrike),
  (.deathtouch, Keyword.deathtouch, .simple .deathtouch),
  (.decayed, Keyword.decayed, .simple .decayed),
  (.exalted, Keyword.exalted, .simple .exalted),
  (.haste, Keyword.haste, .simple .haste),
  (.hexproof, Keyword.hexproof, .param .hexproof),
  (.indestructible, Keyword.indestructible, .simple .indestructible),
  (.lifelink, Keyword.lifelink, .simple .lifelink),
  (.menace, Keyword.menace, .simple .menace),
  (.reach, Keyword.reach, .simple .reach),
  (.shadow, Keyword.shadow, .simple .shadow),
  (.trample, Keyword.trample, .simple .trample),
  (.vigilance, Keyword.vigilance, .simple .vigilance)
]

-- Every one of the 15 CR 122.1b keyword counters grants its KeywordAbility in Layer 6
-- and is visible to EvalExpr.evalObjectPred (.hasKeyword tag).
#guard
  all15KeywordCounters.all fun (ck, kw, tag) =>
    let g0 := addPermanent afterDraw grizzlyBears p0 p0
    let bearId := (namedPerm g0 "Grizzly Bears").id
    let g1 := g0.recordPutCounters bearId ck 1 (some p0) (cause := some testCause)
    let o := g1.object! bearId
    let env : EvalEnv := { controller := p0 }
    ck.grantedKeyword? == some kw &&
    (g1.currentKeywords o).contains kw &&
    EvalExpr.evalObjectPred g1 env (.live o) (.hasKeyword tag)

-- CR 702.4b / 702.7b: A double-strike counter grants double strike, NOT first strike,
-- in `EvalExpr.evalObjectPred (.hasKeyword (.simple .firstStrike))`.
#guard
  let g0 := addPermanent afterDraw grizzlyBears p0 p0
  let bearId := (namedPerm g0 "Grizzly Bears").id
  let g1 := g0.recordPutCounters bearId .doubleStrike 1 (some p0) (cause := some testCause)
  let o := g1.object! bearId
  let env : EvalEnv := { controller := p0 }
  EvalExpr.evalObjectPred g1 env (.live o) (.hasKeyword (.simple .doubleStrike)) &&
    !EvalExpr.evalObjectPred g1 env (.live o) (.hasKeyword (.simple .firstStrike))

-- CR 702.147a: A `.decayed` counter prevents blocking in `Game.canBlock`.
#guard
  let g0 := addPermanent (addPermanent afterDraw grizzlyBears p0 p0) grayOgre p1 p1
  let atkId := (namedPerm g0 "Grizzly Bears").id
  let blkId := (namedPerm g0 "Gray Ogre").id
  let gAtk := g0.markAttacking atkId (some (.player p1))
  let canBlockBefore := gAtk.canBlock (gAtk.object! blkId) (gAtk.object! atkId)
  let gDec := gAtk.recordPutCounters blkId .decayed 1 (some p1) (cause := some testCause)
  let canBlockWithDecayed := gDec.canBlock (gDec.object! blkId) (gDec.object! atkId)
  canBlockBefore && gDec.hasDecayed (gDec.object! blkId) && !canBlockWithDecayed

-- CR 702.11b: A `.hexproof` counter blocks targeting by an opponent (while controller can still target).
#guard
  let g0 := addPermanent afterDraw grizzlyBears p0 p0
  let bearId := (namedPerm g0 "Grizzly Bears").id
  let gHex := g0.recordPutCounters bearId .hexproof 1 (some p0) (cause := some testCause)
  let bear := gHex.object! bearId
  gHex.hasHexproof bear && !gHex.canBeTargetedBy p1 bear && gHex.canBeTargetedBy p0 bear

-- CR 613.7c: Keyword counter placed BEFORE `losesAbilitiesUntilEot` is stripped;
-- keyword counter placed AFTER `losesAbilitiesUntilEot` still applies!
#guard
  let g0 := addPermanent afterDraw grizzlyBears p0 p0
  let bearId := (namedPerm g0 "Grizzly Bears").id
  let g1 := g0.recordPutCounters bearId .hexproof 1 (some p0) (cause := some testCause)
  let g2 := g1.createEffect (.losesAbilitiesUntilEot bearId) (cause := some testCause)
  let g3 := g2.recordPutCounters bearId .exalted 1 (some p0) (cause := some testCause)
  let o2 := g2.object! bearId
  let o3 := g3.object! bearId
  !g2.hasHexproof o2 && g2.canBeTargetedBy p1 o2 &&
    !g3.hasHexproof o3 && g3.hasExalted o3

/-! ### 2. Layer 3 `HasTextChange` on `KeywordAbility` in Gameplay -/

-- CR 612.2 / 613.1c / 702.14: Islandwalk text-changed to Swampwalk becomes
-- unblockable against a defending player with a Swamp and blockable against an Island!
#guard
  let walkerDef : CardDef := {
    creature "River Strider" ManaCost.empty #[.merfolk] 2 2 with
    keywords := #[Keyword.islandwalk]
  }
  let gBase := addPermanent (addPermanent afterDraw walkerDef p0 p0) grayOgre p1 p1
  let wId := (namedPerm gBase "River Strider").id
  let blkId := (namedPerm gBase "Gray Ogre").id
  let gBase := gBase.markAttacking wId (some (.player p1))
  let gWithIsland := addPermanent gBase island p1 p1
  let gWithSwamp := addPermanent gBase swamp p1 p1
  let islandTc := ContinuousEffectSpec.layered (.objects #[wId])
    (.text (.replaceCreatureType .island .swamp)) .untilEndOfTurn
  let gIslandTc := gWithIsland.createEffect islandTc (cause := some testCause)
  let gSwampTc := gWithSwamp.createEffect islandTc (cause := some testCause)
  -- Before text change: unblockable vs Island, blockable vs Swamp.
  !gWithIsland.canBlock (gWithIsland.object! blkId) (gWithIsland.object! wId) &&
  gWithSwamp.canBlock (gWithSwamp.object! blkId) (gWithSwamp.object! wId) &&
  -- After Island → Swamp text change: blockable vs Island, unblockable vs Swamp!
  gIslandTc.canBlock (gIslandTc.object! blkId) (gIslandTc.object! wId) &&
  !gSwampTc.canBlock (gSwampTc.object! blkId) (gSwampTc.object! wId) &&
  (gSwampTc.currentKeywords (gSwampTc.object! wId)) == #[.landwalk (.hasSubtype (.literal .swamp))]

-- CR 612.2 / 702.16: Protection from blue text-changed to Protection from red
-- blocks red targeting and allows blue targeting!
#guard
  let proBlueDef : CardDef := {
    creature "Azure Knight" ManaCost.empty #[.human, .knight] 2 2 with
    keywords := #[.protection (.color (.literal .blue))]
  }
  let bluePing : CardDef := {
    name := "Blue Ping", manaCost := ManaCost.ofColor .blue, types := #[.instant]
    spellAbility := some { effect := Effect.dealDamage 1 }
  }
  let redPing : CardDef := {
    name := "Red Ping", manaCost := ManaCost.ofColor .red, types := #[.instant]
    spellAbility := some { effect := Effect.dealDamage 1 }
  }
  let g0 := addPermanent afterDraw proBlueDef p1 p1
  let kId := (namedPerm g0 "Azure Knight").id
  let g1 := insertObject (insertObject g0 bluePing p0 (.hand p0)) redPing p0 (.hand p0)
  let blueObj := g1.object! ((g1.player p0).hand.find? (fun id => (g1.object! id).name == "Blue Ping")).get!
  let redObj := g1.object! ((g1.player p0).hand.find? (fun id => (g1.object! id).name == "Red Ping")).get!
  let tc := ContinuousEffectSpec.layered (.objects #[kId])
    (.text (.replaceColorWord .blue .red)) .untilEndOfTurn
  let gTc := g1.createEffect tc (cause := some testCause)
  -- Before text change: protected from blue, vulnerable to red.
  g1.protectedFrom (g1.object! kId) blueObj &&
  !g1.protectedFrom (g1.object! kId) redObj &&
  !g1.canBeTargetedBy p0 (g1.object! kId) (some blueObj.id) &&
  g1.canBeTargetedBy p0 (g1.object! kId) (some redObj.id) &&
  -- After blue → red text change: vulnerable to blue, protected from red!
  !gTc.protectedFrom (gTc.object! kId) blueObj &&
  gTc.protectedFrom (gTc.object! kId) redObj &&
  gTc.canBeTargetedBy p0 (gTc.object! kId) (some blueObj.id) &&
  !gTc.canBeTargetedBy p0 (gTc.object! kId) (some redObj.id)

/-! ### 3. CR 606.5 / 606.6 Net Loyalty Calculation on Multi-Loyalty `CostSpec` -/

private def multiLoyaltyWalker : CardDef := {
  name := "Multi-Loyalty Walker"
  manaCost := ManaCost.ofGeneric 3
  types := #[.planeswalker]
  subtypes := #[.jace]
  loyalty := some 2
  activatedAbilities := #[
    -- Ability 0: [+1], [-4] => net -3 (CR 606.5 / 606.6)
    { cost := CostSpec.ofItems #[.loyalty (.plus 1), .loyalty (.minus 4)]
      effect := Effect.gainLife 3 },
    -- Ability 1: [+3], [-1] => net +2
    { cost := CostSpec.ofItems #[.loyalty (.plus 3), .loyalty (.minus 1)]
      effect := Effect.gainLife 1 },
    -- Ability 2: [-X], [+1] => net (1 - X)
    { cost := CostSpec.ofItems #[.loyalty .minusX, .loyalty (.plus 1)]
      effect := Effect.gainLife 1 }
  ]
}

-- At 2 loyalty, net -3 (`[+1], [-4]`) is rejected (CR 606.6); at 3 loyalty it succeeds
-- and drops to 0 (CR 704.5i SBA moves it to graveyard); at 4 loyalty it drops to 1.
#guard
  let g2 := enterPerm afterDraw multiLoyaltyWalker p0
  let pw2 := namedPerm g2 "Multi-Loyalty Walker"
  let rejectedAt2 := (g2.apply p0 (.activate pw2.id 0)).toOption.isNone
  let g3 := g2.recordPutCounters pw2.id .loyalty 1 (some p0) (cause := some testCause)
  let gAct3 := mustApply g3 p0 (.activate pw2.id 0)
  let g4 := g3.recordPutCounters pw2.id .loyalty 1 (some p0) (cause := some testCause)
  let gAct4 := mustApply g4 p0 (.activate pw2.id 0)
  rejectedAt2 &&
    (gAct3.followMovedToZone? pw2.id (· == .graveyard p0)).isSome &&
    gAct3.stack.size == 1 &&
    (gAct4.object! pw2.id).status.loyaltyCounters == 1 &&
    gAct4.stack.size == 1

-- Net +2 (`[+3], [-1]`) adds 2 loyalty counters (2 -> 4).
#guard
  let g2 := enterPerm afterDraw multiLoyaltyWalker p0
  let pw2 := namedPerm g2 "Multi-Loyalty Walker"
  let gAct := mustApply g2 p0 (.activate pw2.id 1)
  (gAct.object! pw2.id).status.loyaltyCounters == 4 && gAct.stack.size == 1

-- Net (1 - X) (`[-X], [+1]`): X = 2 drops loyalty 2 -> 1; X = 3 drops 2 -> 0 (SBA to graveyard); X = 4 rejected!
#guard
  let g2 := enterPerm afterDraw multiLoyaltyWalker p0
  let pw2 := namedPerm g2 "Multi-Loyalty Walker"
  let gPrompt := mustApply g2 p0 (.activate pw2.id 2)
  let gX2 := mustApply gPrompt p0 (.chooseX 2)
  let gX3 := mustApply gPrompt p0 (.chooseX 3)
  let x4Rejected := (gPrompt.apply p0 (.chooseX 4)).toOption.isNone
  gPrompt.pending == .chooseX p0 &&
    (gX2.object! pw2.id).status.loyaltyCounters == 1 &&
    gX2.stack.size == 1 &&
    (gX3.followMovedToZone? pw2.id (· == .graveyard p0)).isSome &&
    gX3.stack.size == 1 &&
    x4Rejected

/-! ### 4. `StaticAbility.cantBeBlocked` & Layer 6 `cantBeBlockedUntilEot` (CR 509.1b) -/

-- Printed `StaticAbility.cantBeBlocked` is NOT in `currentKeywords`, prevents blocking,
-- is stripped by newer `losesAbilitiesUntilEot`, and restored by even newer `cantBeBlockedUntilEot`.
#guard
  let phantomDef : CardDef := {
    creature "Unseen Phantom" ManaCost.empty #[.spirit] 2 2 with
    staticAbilities := #[.cantBeBlocked]
  }
  let g0 := addPermanent (addPermanent afterDraw phantomDef p0 p0) grayOgre p1 p1
  let phId := (namedPerm g0 "Unseen Phantom").id
  let blkId := (namedPerm g0 "Gray Ogre").id
  let g0 := g0.markAttacking phId (some (.player p1))
  let gLost := g0.createEffect (.losesAbilitiesUntilEot phId) (cause := some testCause)
  let gRegained := gLost.createEffect (.cantBeBlockedUntilEot phId) (cause := some testCause)
  (g0.currentKeywords (g0.object! phId)).isEmpty &&
    g0.hasCantBeBlocked (g0.object! phId) &&
    !g0.canBlock (g0.object! blkId) (g0.object! phId) &&
    !gLost.hasCantBeBlocked (gLost.object! phId) &&
    gLost.canBlock (gLost.object! blkId) (gLost.object! phId) &&
    gRegained.hasCantBeBlocked (gRegained.object! phId) &&
    !gRegained.canBlock (gRegained.object! blkId) (gRegained.object! phId)

-- Equipment `.equippedCreatureHasKeywordsAndCantBeBlocked #[Keyword.hexproof]` grants both
-- hexproof and `hasCantBeBlocked`, and losing abilities after attachment strips both.
#guard
  let cloakDef : CardDef := {
    name := "Shadow Cloak", types := #[.artifact], subtypes := #[.equipment]
    staticAbilities := #[.equippedCreatureHasKeywordsAndCantBeBlocked #[Keyword.hexproof]]
  }
  let g0 := addPermanent (addPermanent afterDraw grizzlyBears p0 p0) cloakDef p0 p0
  let bId := (namedPerm g0 "Grizzly Bears").id
  let cId := (namedPerm g0 "Shadow Cloak").id
  let gAtt := g0.record (GameEvent.attached g0.turnNumber (g0.snapshot (g0.object! cId)) bId (cause := testCause))
  let gLost := gAtt.createEffect (.losesAbilitiesUntilEot bId) (cause := some testCause)
  gAtt.hasHexproof (gAtt.object! bId) &&
    gAtt.hasCantBeBlocked (gAtt.object! bId) &&
    !gLost.hasHexproof (gLost.object! bId) &&
    !gLost.hasCantBeBlocked (gLost.object! bId)

/-! ### 5. Compositional `KeywordAbility.ward` Payment (CR 702.21) -/

private def triggerWardPrompt (wardKws : Array KeywordAbility) : Game × ObjectId × ObjectId :=
  let hostDef : CardDef := {
    creature "Warded Host" ManaCost.empty #[.knight] 3 3 with
    keywords := wardKws
  }
  let g0 := addPermanent afterDraw hostDef p1 p1
  let hostId := (namedPerm g0 "Warded Host").id
  let g1 := insertObject g0 shock p0 (.hand p0)
  let handId := (g1.player p0).hand.back!
  let g2 := g1.addMana p0 (.colored .red) 1
  let g3 := mustApply g2 p0 (.cast handId)
  let g4 := mustApply g3 p0 (.target (.permanent hostId))
  let g5 := mustApply g4 p0 .pay
  let stackSpellId := g5.stack[0]!.objectId
  let gPrompt := mustApply (mustApply g5 p0 .pass) p1 .pass
  (gPrompt, stackSpellId, hostId)

-- 5a. Colored mana ward (`Ward {B}{R}`): pay `{B}{R}` keeps spell on stack; decline counters it.
#guard
  let brCost := CostSpec.ofMana { symbols := #[.colored .black, .colored .red] }
  let (gPrompt, spId, _) := triggerWardPrompt #[.ward brCost]
  let promptOk := match gPrompt.pending with | .payWard q sid c _ => q == p0 && sid == spId && c == brCost | _ => false
  let gFunded := (gPrompt.addMana p0 (.colored .black) 1).addMana p0 (.colored .red) 1
  let gPaid := mustApply gFunded p0 .payGeneric
  let gDeclined := mustApply gPrompt p0 .decline
  promptOk &&
    gPaid.pending == .none && gPaid.stack.any (·.objectId == spId) &&
    (gPaid.player p0).manaPool.isEmpty &&
    gDeclined.pending == .none && !gDeclined.stack.any (·.objectId == spId)

-- 5b. Pay life ward (`Ward—Pay 3 life`): pay deducts 3 life and keeps spell; insufficient life fails; decline counters.
#guard
  let lifeCost := CostSpec.ofItem (.payLife (.const 3))
  let (gPrompt, spId, _) := triggerWardPrompt #[.ward lifeCost]
  let gPaid := mustApply gPrompt p0 .pay
  let gLowLife := gPrompt.loseLife p0 18 (cause := some testCause)
  let lowLifeErr := (gLowLife.apply p0 .pay).toOption.isNone
  let gDeclined := mustApply gPrompt p0 .decline
  (gPaid.player p0).life == 17 &&
    gPaid.pending == .none && gPaid.stack.any (·.objectId == spId) &&
    lowLifeErr &&
    gDeclined.pending == .none && !gDeclined.stack.any (·.objectId == spId)

-- 5c. Arbitrary poison counter count (`Ward—Get two poison counters`): pay adds 2 poison and keeps spell.
#guard
  let poison2 := CostSpec.getPoisonCounters 2
  let (gPrompt, spId, _) := triggerWardPrompt #[.ward poison2]
  let gPaid := mustApply gPrompt p0 .pay
  (gPaid.player p0).poison == 2 &&
    gPaid.pending == .none && gPaid.stack.any (·.objectId == spId)

-- 5d. Compositional `.or` ward (`Ward—Discard a card or pay {1}{U}`): pay either branch!
#guard
  let orCost := CostSpec.ofItem (.or #[
    CostSpec.discardCard,
    CostSpec.ofMana { symbols := #[.generic 1, .colored .blue] }
  ])
  let (gPrompt, spId, _) := triggerWardPrompt #[.ward orCost]
  let gWithCard := insertObject gPrompt forest p0 (.hand p0)
  let handId := (gWithCard.player p0).hand.back!
  let gDiscPaid := mustApply gWithCard p0 (.discard handId)
  let gManaFunded := (gPrompt.addMana p0 .colorless 1).addMana p0 (.colored .blue) 1
  let gManaPaid := mustApply gManaFunded p0 .payGeneric
  gDiscPaid.pending == .none && gDiscPaid.stack.any (·.objectId == spId) &&
    gManaPaid.pending == .none && gManaPaid.stack.any (·.objectId == spId) &&
    (gManaPaid.player p0).manaPool.isEmpty

-- 5e. CR 702.21b cumulative ward multiplicity: two wards queue 2 triggers and stack into 3 stack objects!
#guard
  let hostDef : CardDef := {
    creature "Double Warder" ManaCost.empty #[.knight] 3 3 with
    keywords := #[.ward (CostSpec.ofGeneric 1), .ward (CostSpec.ofItem (.payLife (.const 2)))]
  }
  let g0 := addPermanent afterDraw hostDef p1 p1
  let hostId := (namedPerm g0 "Double Warder").id
  let g1 := insertObject g0 shock p0 (.hand p0)
  let handId := (g1.player p0).hand.back!
  let g2 := g1.addMana p0 (.colored .red) 1
  let g3 := mustApply (mustApply (mustApply g2 p0 (.cast handId)) p0 (.target (.permanent hostId))) p0 .pay
  let g4 := mustApply g3 p1 (.stackTriggers (g3.defaultTriggerSourceIds p1))
  g3.wardCostsOn (g3.object! hostId) == #[CostSpec.ofGeneric 1, CostSpec.ofItem (.payLife (.const 2))] &&
    g3.pending == .chooseTriggerToStack p1 &&
    g3.waitingTriggers.size == 2 &&
    g4.stack.size == 3 -- Shock + 2 distinct Ward triggers

/-! ### 6. Compositional `parseOracleCard` & `KeywordAbility.expand` on Novel Keywords -/

#guard
  match parseOracleCard
    "Bog Marauder\n{2}{B}\nCreature — Zombie Knight\n3/2\nSwampwalk, decayed, exalted\nWard—Pay 3 life\nToxic 2" with
  | .ok c =>
    c.keywords.contains (.landwalk (.hasSubtype (.literal .swamp))) &&
    KeywordAbility.hasDecayed c.keywords &&
    KeywordAbility.hasExalted c.keywords &&
    c.keywords.contains (.ward (CostSpec.ofItem (.payLife (.const 3)))) &&
    c.keywords.contains (.toxic 2) &&
    c.wardCosts == #[CostSpec.ofItem (.payLife (.const 3))] &&
    KeywordAbility.toxicTotal c.keywords == 2
  | .error _ => false

#guard
  let expWard := KeywordAbility.expand (.ward (CostSpec.ofItem (.payLife (.const 3))))
  let expCrew := KeywordAbility.expand (.crew 3)
  let expGift := KeywordAbility.expand (.gift .treasure)
  let expKicker := KeywordAbility.expand (.kicker (CostSpec.ofMana { symbols := #[.generic 1, .colored .blue] }))
  let expFlashback := KeywordAbility.expand (.flashback (CostSpec.ofMana { symbols := #[.generic 2, .colored .red] }))
  let expMorph := KeywordAbility.expand (.morph (CostSpec.ofMana { symbols := #[.generic 1, .colored .green] }))
  let expImpending := KeywordAbility.expand (.impending 4 (CostSpec.ofMana { symbols := #[.generic 1, .colored .white] }))
  let expCycling := KeywordAbility.expand (.cycling none (CostSpec.ofGeneric 2))
  let expTeamwork := KeywordAbility.expand (.teamwork 2)
  expWard.triggeredAbilities.size == 1 &&
    expCrew.activatedAbilities.size == 1 &&
    expCrew.activatedAbilities[0]!.cost.crewPower? == some 3 &&
    expGift.additionalCosts.size == 1 && expGift.additionalCosts[0]!.optional &&
    expKicker.additionalCosts.size == 1 && expKicker.additionalCosts[0]!.keywordTag? == some .kicker &&
    expFlashback.alternativeCosts.size == 1 && expFlashback.alternativeCosts[0]!.fromZones == #[.graveyard] &&
    expMorph.alternativeCosts.size == 1 && expMorph.alternativeCosts[0]!.faceDown &&
    expImpending.alternativeCosts.size == 1 && expImpending.alternativeCosts[0]!.keywordTag? == some .impending &&
    expCycling.activatedAbilities.size == 1 && expCycling.activatedAbilities[0]!.isFromHand &&
    expTeamwork.additionalCosts.size == 1 && expTeamwork.additionalCosts[0]!.keywordTag? == some .teamwork

/-! ### 7. Layer 3 Text-Changing Effects on `SpellAbility.additionalCosts` (CR 612 / 613.1c) -/

-- 7a. Mandatory subtype sacrifice additional cost (`sacrifice a Dragon`) is rewritten
-- by Layer 3 `TextChange.replaceCreatureType .dragon .goblin` across
-- `additionalCostsFor`, `mandatorySacrificeError?`, `sacrificeCreatureOrArtifactChoices`,
-- and `spellSacrificeCostPredFor?`.
#guard
  let sacDragonSpell : CardDef := {
    name := "Draconic Offering"
    manaCost := ManaCost.ofColor .red
    types := #[.sorcery]
    spellAbility := some {
      additionalCosts := #[{
        cost := CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasSubtype (.literal .dragon))))
      }]
      effect := Effect.draw 2
    }
  }
  let goblinDef : CardDef := creature "Test Goblin" ManaCost.empty #[.goblin] 1 1
  let g0 := addPermanent afterDraw goblinDef p0 p0
  let gobId := (namedPerm g0 "Test Goblin").id
  let g1 := insertObject g0 sacDragonSpell p0 (.hand p0)
  let handSpId := (g1.player p0).hand.back!
  let handSpObj := g1.object! handSpId
  let gStack := insertObject g1 sacDragonSpell p0 .stack (some p0)
  let stackSpId := (gStack.objects.find? (fun o => o.zone == .stack && o.name == "Draconic Offering")).get!.id
  let tcHand := ContinuousEffectSpec.layered (.objects #[handSpId])
    (.text (.replaceCreatureType .dragon .goblin)) .untilEndOfTurn
  let tcStack := ContinuousEffectSpec.layered (.objects #[stackSpId])
    (.text (.replaceCreatureType .dragon .goblin)) .untilEndOfTurn
  let gTc := (gStack.createEffect tcHand (cause := some testCause)).createEffect tcStack (cause := some testCause)
  let handSpObjTc := gTc.object! handSpId
  -- Before Layer 3 text change: requires Dragon, Goblin is ineligible.
  (gStack.mandatorySacrificeError? p0 handSpId (gStack.baseCard handSpObj)).isSome &&
    (gStack.sacrificeCreatureOrArtifactChoices p0 stackSpId).isEmpty &&
    gStack.spellSacrificeCostPredFor? handSpObj (gStack.baseCard handSpObj) == some (.hasSubtype (.literal .dragon)) &&
  -- After Layer 3 Dragon -> Goblin text change: Goblin satisfies sacrifice cost!
    (gTc.mandatorySacrificeError? p0 handSpId (gTc.baseCard handSpObjTc)).isNone &&
    (gTc.sacrificeCreatureOrArtifactChoices p0 stackSpId).map (·.id) == #[gobId] &&
    gTc.spellSacrificeCostPredFor? handSpObjTc (gTc.baseCard handSpObjTc) == some (.hasSubtype (.literal .goblin))

-- 7b. Choice additional cost (`behold a Dragon or pay {2}`) is rewritten by Layer 3
-- `TextChange.replaceCreatureType .dragon .goblin` across `additionalChoiceCostFor?`,
-- `canPayAnnouncedAdditional`, and stack-time `chooseAdditionalCost` -> `needsBehold = some .goblin`.
#guard
  let beholdOrPaySpell : CardDef := {
    name := "Draconic Command"
    manaCost := ManaCost.ofColor .red
    types := #[.instant]
    spellAbility := some {
      additionalCosts := #[{
        cost := CostSpec.ofItem (.or #[
          CostSpec.ofItem (.behold .dragon),
          CostSpec.ofGeneric 2
        ])
      }]
      effect := Effect.draw 1
    }
  }
  let goblinDef : CardDef := creature "Behold Goblin" ManaCost.empty #[.goblin] 1 1
  let g0 := (addPermanent afterDraw goblinDef p0 p0).addMana p0 (.colored .red) 1
  let g1 := insertObject g0 beholdOrPaySpell p0 (.hand p0)
  let handId := (g1.player p0).hand.back!
  let handObj := g1.object! handId
  let tcHand := ContinuousEffectSpec.layered (.objects #[handId])
    (.text (.replaceCreatureType .dragon .goblin)) .untilEndOfTurn
  let gTcHand := g1.createEffect tcHand (cause := some testCause)
  let handObjTc := gTcHand.object! handId
  -- Before text change: cannot pay `{R}` + `{2}` and has no Dragon to behold.
  let beforeUnpayable :=
    !g1.canPayAnnouncedAdditional p0 handObj (g1.player p0).manaPool &&
    g1.additionalChoiceCostFor? handObj (g1.baseCard handObj) ==
      some #[CostSpec.ofItem (.behold .dragon), CostSpec.ofGeneric 2]
  -- After text change: `behold a Goblin` is payable with the battlefield Goblin!
  let afterPayable :=
    gTcHand.canPayAnnouncedAdditional p0 handObjTc (gTcHand.player p0).manaPool &&
    gTcHand.additionalChoiceCostFor? handObjTc (gTcHand.baseCard handObjTc) ==
      some #[CostSpec.ofItem (.behold .goblin), CostSpec.ofGeneric 2]
  -- On the stack during `.chooseAdditionalCost`, Layer 3 rewrites the required behold subtype
  -- to `.goblin` so `p0` can choose `.chooseAdditionalCost false` and cast without spending `{2}`:
  let gFunded := g1.addMana p0 .colorless 2
  let gAsked := mustApply gFunded p0 (.cast handId)
  let stackSpellId := gAsked.proposedSpell.get!.spellId
  let rejectedBeforeTc := (gAsked.apply p0 (.chooseAdditionalCost false)).toOption.isNone
  let tcStack := ContinuousEffectSpec.layered (.objects #[stackSpellId])
    (.text (.replaceCreatureType .dragon .goblin)) .untilEndOfTurn
  let gAskedTc := gAsked.createEffect tcStack (cause := some testCause)
  let gChoseBehold := mustApply gAskedTc p0 (.chooseAdditionalCost false)
  let gCast := mustApply gChoseBehold p0 .pay
  let stackFlowOk :=
    rejectedBeforeTc &&
    gChoseBehold.proposedSpell.bind (·.needsBehold) == some .goblin &&
    gChoseBehold.pending == .activateManaAbilities p0 &&
    gCast.stack.any (·.objectId == stackSpellId) &&
    (gCast.player p0).manaPool.total == 2
  beforeUnpayable && afterPayable && stackFlowOk

end Mtg.Engine.Tests.CostKeywordsSuite
end

/-! ## Consolidated from `ActivatedMana.lean` -/

section
/-!
# Unified `ActivatedAbility` & CR 605.1a / 305.6–7 Mana Ability Runtime Tests

Comprehensive gameplay `#guard` regression suite for unified activated and mana
abilities (see `docs/card-and-ability-model.md` and `docs/game-evaluation.md`,
anchored to the 6 November 2026 CR):
1. CR 305.6 intrinsic basic-land mana synthesis (including Layer 3 text change
   `Mountain → Island`, Yavimaya-style Layer 4 `.addDedup` preserving rules text,
   and non-land basic-subtype negative check).
2. CR 305.7 subtype-setting ability removal (Blood Moon-style Layer 4 `.set`
   stripping rules text while preserving non-land types/supertypes, Chromatic
   Lantern Layer 6 grant surviving after Layer 4 `.set`, and Layer 6
   `AbilityRemoval.all` stripping even CR 305.6 intrinsic mana).
3. CR 605.1a all four mana-ability criteria at runtime:
   (a) targeted mana-producing ability uses the stack;
   (b) non-mana ability uses the stack;
   (c) loyalty mana-producing ability uses the stack (CR 606.2 / 606.3);
   (d) library-moving mana-producing ability (draw/exile-from-library) uses the stack;
   (e) valid CR 605.1a mana ability resolves without the stack, even under Split Second.
4. Per-ability activation limits & mechanics:
   - Per-ability Boast (CR 702.142a): two boast abilities on the same creature each
     have their own once-per-turn cap;
   - Per-ability Exhaust (CR 702.177a): two exhaust abilities on the same permanent
     each have their own once-per-lifetime cap;
   - General `turnLimit? := some 2` ("no more than two times each turn");
   - Power-up (CR 702.193a–b) entered-this-turn reduction + Wonder Man extra activation.
5. Extended `SpellRiderSpec` (`.cantBeCountered`, `.gainsHaste`,
   `.entersWithPlusOneCounters n`) in gameplay, including stacking multiple
   counter riders and combining with printed `entersWithPlusOneCounters`.
6. Compositional `ActivationCostReduction` (static & target-dependent) and
   `ActivatedAbility.condition?` (CR 602.2b / 602.5b).
7. CR 106.7 `Reflecting Pool` (`includeColorless := true`) vs. `Exotic Orchard`
   (`includeColorless := false`), cycle safety with two `Reflecting Pool`s,
   and `Mox Amber`.
-/

namespace Mtg.Engine.Tests.ActivatedManaSuite

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩

private def testCause : EventCause := .oneShotEffect none none

private def namedPerm (g : Game) (name : String) : GameObject :=
  match g.battlefield.find? (·.name == name) with
  | some o => o
  | none => panic! s!"missing permanent {name}"

private def mustOk (r : Except String Game) : Game :=
  match r with
  | .ok g => g
  | .error e => panic! e

private def passBothPlayers (g : Game) : Game :=
  let g1 := mustOk (g.apply g.priority .pass)
  mustOk (g1.apply g1.priority .pass)

/-! ### 1. CR 305.6 Intrinsic Basic-Land Mana, Layer 3 Text Change & Layer 4 `.addDedup` -/

-- Every basic land has empty printed `activatedAbilities`, yet gets its exact CR 305.6
-- intrinsic `{T}: Add {M}` ability from Layer 4 basic land subtypes.
#guard
  [(plains, Color.white), (island, Color.blue), (swamp, Color.black),
   (mountain, Color.red), (forest, Color.green)].all fun (card, col) =>
    card.activatedAbilities.isEmpty &&
    let g := addPermanent afterDraw card p0 p0
    let o := namedPerm g card.name
    let abs := g.activatedAbilitiesOf o
    let defs := g.manaAbilityDefs o
    abs == #[ActivatedAbility.intrinsicBasicLandMana col] &&
    defs.size == 1 &&
    g.manaAbilitiesOf o == #[.colored col]

-- Layer 4 `.addDedup` adding `Forest` (Yavimaya style) to a nonbasic land preserves
-- its printed rules text AND synthesizes CR 305.6 `{T}: Add {G}`.
#guard
  let utilityLand : CardDef := {
    name := "P5 Utility Land"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaSimple .colorless]
  }
  let g0 := addPermanent afterDraw utilityLand p0 p0
  let lid := (namedPerm g0 utilityLand.name).id
  let g1 := g0.createEffect
    (.layered (.objects #[lid]) (.types .addDedup #[] #[.forest] #[]) .indefinite)
    (cause := some testCause)
  let o := g1.object! lid
  let l4 := g1.evalLayer4Full o
  let mana := g1.manaAbilitiesOf o
  !l4.strippedRulesTextByBasicLandSet &&
    l4.subtypes.contains .forest &&
    mana.contains .colorless &&
    mana.contains (.colored .green)

-- Layer 3 `TextChange.replaceCreatureType .mountain .island` on a Mountain changes its
-- basic land subtype before Layer 4, so Layer 6 synthesizes `{T}: Add {U}` instead of `{R}`.
#guard
  let g0 := addPermanent afterDraw mountain p0 p0
  let mid := (namedPerm g0 "Mountain").id
  let g1 := g0.createEffect
    (.layered (.objects #[mid]) (.text (.replaceCreatureType .mountain .island)) .indefinite)
    (cause := some testCause)
  let o := g1.object! mid
  g1.hasSubtype o .island &&
    !g1.hasSubtype o .mountain &&
    g1.manaAbilitiesOf o == #[.colored .blue]

-- Non-land permanent with a basic land subtype does NOT receive CR 305.6 intrinsic mana.
#guard
  let notALand : CardDef := {
    name := "P5 Mountain Bear"
    types := #[.creature]
    subtypes := #[.mountain]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  let g := addPermanent afterDraw notALand p0 p0
  let o := namedPerm g notALand.name
  (g.activatedAbilitiesOf o).isEmpty && (g.manaAbilityDefs o).isEmpty

/-! ### 2. CR 305.7 Subtype-Setting Ability Removal & Layer-6 Grants/Removal -/

-- Blood Moon-style Layer 4 `.set` (`subtypes := #[.mountain]`, empty `types`) on a
-- legendary snow artifact land:
-- * strips printed activated & static rules text;
-- * preserves non-land card types (`.artifact`) and supertypes (`.legendary`, `.snow`);
-- * replaces land subtypes with `.mountain` and synthesizes CR 305.6 `{T}: Add {R}`.
#guard
  let richLand : CardDef := {
    name := "P5 Ancient Spire"
    supertypes := #[.legendary, .snow]
    types := #[.artifact, .land]
    subtypes := #[.locus]
    activatedAbilities := #[
      ActivatedAbility.manaSimple .colorless,
      { cost := CostSpec.ofGeneric 1, effect := Effect.gainLife 1 }
    ]
    staticAbilities := #[.otherCreaturesGet #[.elf] 1 1]
  }
  let g0 := addPermanent afterDraw richLand p0 p0
  let lid := (namedPerm g0 richLand.name).id
  let g1 := g0.createEffect
    (.layered (.objects #[lid]) (.types .set #[] #[.mountain] #[]) .indefinite)
    (cause := some testCause)
  let o := g1.object! lid
  let l4 := g1.evalLayer4Full o
  l4.strippedRulesTextByBasicLandSet &&
    l4.types.contains .land &&
    l4.types.contains .artifact &&
    l4.supertypes.contains .legendary &&
    l4.supertypes.contains .snow &&
    l4.subtypes == #[.mountain] &&
    (g1.staticAbilities o).isEmpty &&
    g1.activatedAbilitiesOf o == #[ActivatedAbility.intrinsicBasicLandMana .red] &&
    g1.manaAbilitiesOf o == #[.colored .red]

-- Chromatic Lantern Layer-6 grant survives after Layer 4 CR 305.7 `.set` (`Mountain`):
-- the nonbasic land has both intrinsic `{T}: Add {R}` and Lantern's `{T}: Add any color`.
#guard
  let utilityLand : CardDef := {
    name := "P5 Moonlit Land"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaSimple .colorless]
  }
  let g0 := addPermanent (addPermanent afterDraw utilityLand p0 p0) chromaticLantern p0 p0
  let lid := (namedPerm g0 utilityLand.name).id
  let g1 := g0.createEffect
    (.layered (.objects #[lid]) (.types .set #[] #[.mountain] #[]) .indefinite)
    (cause := some testCause)
  let o := g1.object! lid
  let mana := g1.manaAbilitiesOf o
  !mana.contains .colorless &&
    mana.contains (.colored .red) &&
    mana.contains (.colored .blue) &&
    mana.contains (.colored .green) &&
    (g1.manaAbilityDefs o).size == 2

-- Layer 6 `AbilityRemoval.all` (`losesAbilitiesUntilEot`) strips CR 305.6 intrinsic basic-land mana!
#guard
  let g0 := addPermanent afterDraw mountain p0 p0
  let mid := (namedPerm g0 "Mountain").id
  let g1 := g0.createEffect (.losesAbilitiesUntilEot mid) (cause := some testCause)
  let o := g1.object! mid
  (g1.activatedAbilitiesOf o).isEmpty && (g1.manaAbilityDefs o).isEmpty &&
    (g1.manaAbilitiesOf o).isEmpty

/-! ### 3. CR 605.1a All Four Criteria at Runtime (6 November 2026) -/

-- (a) Criterion 1: Targeted mana-producing ability is NOT a mana ability; uses stack & resolves.
#guard
  let targetedMana : CardDef := {
    name := "P5 Deathrite Style"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.tapOnly
      effect := {
        targets := TargetSpec.creature
        body := Instruction.addMana { spec := .fixedOne (.colored .green) }
      }
    }]
  }
  let g0 := addPermanent (addPermanent afterDraw targetedMana p0 p0) grizzlyBears p0 p0
  let src := namedPerm g0 targetedMana.name
  let bearId := (namedPerm g0 "Grizzly Bears").id
  let ab := src.printed.activatedAbilities[0]!
  let gAct := mustOk (g0.apply p0 (.activate src.id 0))
  let gTgt := mustOk (gAct.apply p0 (.target (.permanent bearId)))
  let gRes := passBothPlayers gTgt
  !ab.isManaAbility &&
    (g0.manaAbilityDefs src).isEmpty &&
    gTgt.stack.size == 1 &&
    (gTgt.player p0).manaPool.green == 0 &&
    gRes.stack.isEmpty &&
    (gRes.player p0).manaPool.green == 1

-- (b) Criterion 3: Loyalty mana-producing ability (`[+1]: Add {R}`) is NOT a mana ability;
-- uses stack, obeys CR 606.3 once-per-turn loyalty rule, and resolves adding `{R}`.
#guard
  let loyaltyMana : CardDef := {
    name := "P5 Mana Walker"
    types := #[.planeswalker]
    loyalty := some 3
    activatedAbilities := #[{
      cost := CostSpec.ofLoyalty (.plus 1)
      timing := .loyalty
      effect := Effect.addMana #[.colored .red]
    }]
  }
  let gHand := insertObject afterDraw loyaltyMana p0 (.hand p0)
  let (g0, _) := gHand.move (gHand.player p0).hand.back! .battlefield (some p0) (cause := some testCause)
  let pw := namedPerm g0 loyaltyMana.name
  let ab := pw.printed.activatedAbilities[0]!
  let gAct := mustOk (g0.apply p0 (.activate pw.id 0))
  let gRes := passBothPlayers gAct
  !ab.isManaAbility &&
    ab.isLoyaltyAbility &&
    (g0.manaAbilityDefs pw).isEmpty &&
    gAct.stack.size == 1 &&
    (gAct.player p0).manaPool.red == 0 &&
    gRes.stack.isEmpty &&
    (gRes.player p0).manaPool.red == 1 &&
    (gRes.object! pw.id).status.loyaltyCounters == 4 &&
    !(gRes.apply p0 (.activate pw.id 0)).isOk

-- (c) Criterion 4 (6 November 2026 CR 605.1a): Library-moving mana ability
-- (`{T}: Add {G}. Draw a card.`) is NOT a mana ability; uses stack & resolves both parts.
-- Likewise, an exile-from-library cost fails criterion 4 via cost.
#guard
  let sphereStyle : CardDef := {
    name := "P5 Draw Sphere"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.tapOnly
      effect := {
        body := .seq #[Instruction.addMana { spec := .fixedOne (.colored .green) }, Instruction.drawFixed 1]
      }
    }]
  }
  let exileLibCostMana : ActivatedAbility :=
    ActivatedAbility.manaAbility (.fixedOne (.colored .green))
      (CostSpec.ofItems #[.tapSelf, .exile (.exact 1) { zones := #[.library], owner := .ofPlayer .you } (.filter .isCard)])
  let g0 := addPermanent afterDraw sphereStyle p0 p0
  let src := namedPerm g0 sphereStyle.name
  let ab := src.printed.activatedAbilities[0]!
  let handBefore := (g0.player p0).hand.size
  let gAct := mustOk (g0.apply p0 (.activate src.id 0))
  let gRes := passBothPlayers gAct
  !ab.isManaAbility &&
    !exileLibCostMana.isManaAbility &&
    (g0.manaAbilityDefs src).isEmpty &&
    gAct.stack.size == 1 &&
    (gAct.player p0).manaPool.green == 0 &&
    gRes.stack.isEmpty &&
    (gRes.player p0).manaPool.green == 1 &&
    (gRes.player p0).hand.size == handBefore + 1

-- (d) Positive CR 605.1a / 605.3b / 702.61a: Pure `{T}: Add {G}` resolves immediately
-- without using the stack even while a Split Second spell is on the stack, whereas a
-- library-moving `{T}: Add {G}. Draw a card.` is blocked by Split Second!
#guard
  let splitSpell : CardDef := {
    name := "P5 Sudden Spell"
    manaCost := ManaCost.ofColor .red
    types := #[.instant]
    keywords := #[Keyword.splitSecond]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let pureRock : CardDef := {
    name := "P5 Pure Emerald"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.manaSimple (.colored .green)]
  }
  let drawRock : CardDef := {
    name := "P5 Draw Emerald"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.tapOnly
      effect := { body := .seq #[Instruction.addMana { spec := .fixedOne (.colored .green) }, Instruction.drawFixed 1] }
    }]
  }
  let splitEnabler : CardDef := {
    name := "P5 Split Second Enabler"
    types := #[.enchantment]
    staticAbilities := #[.instantSorcerySplitSecond]
  }
  let g0 :=
    ((insertObject
      (addPermanent (addPermanent (addPermanent afterDraw splitEnabler p0 p0) pureRock p0 p0) drawRock p0 p0)
      splitSpell p0 (.hand p0)).addMana p0 (.colored .red) 1)
  let spellId := (g0.player p0).hand.back!
  let gCast := mustOk (mustOk (g0.apply p0 (.cast spellId)) |>.apply p0 .pay)
  let pureId := (namedPerm gCast pureRock.name).id
  let drawId := (namedPerm gCast drawRock.name).id
  let gMana := mustOk (gCast.apply p0 (.activateManaAbility pureId 0 #[.colored .green] #[]))
  let drawBlocked := !(gCast.apply p0 (.activate drawId 0)).isOk
  gCast.splitSecondOnStack &&
    gCast.stack.size == 1 &&
    gMana.stack.size == 1 &&
    (gMana.player p0).manaPool.green == 1 &&
    drawBlocked

/-! ### 4. Per-Ability Limits & Mechanics (Boast, Exhaust, General `turnLimit?`, Power-up) -/

-- CR 702.142a: Boast restricts each boast ability individually (`turnLimit? = some 1`
-- plus `condSourceAttackedThisTurn`). Two boast abilities on the same creature can each
-- be activated once in the turn it attacked, while neither can be activated twice or
-- without attacking.
#guard
  let doubleBoast : CardDef := {
    name := "P5 Twin Boaster"
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    activatedAbilities := #[
      { cost := CostSpec.empty
        effect := Effect.gainLife 1
        turnLimit? := some 1
        condition? := some ActivatedAbility.condSourceAttackedThisTurn
        tag? := some .boast },
      { cost := CostSpec.empty
        effect := Effect.gainLife 2
        turnLimit? := some 1
        condition? := some ActivatedAbility.condSourceAttackedThisTurn
        tag? := some .boast }
    ]
  }
  let g0 := addPermanent afterDraw doubleBoast p0 p0
  let cid := (namedPerm g0 doubleBoast.name).id
  let blockedBeforeAttack := !(g0.apply p0 (.activate cid 0)).isOk
  let gAtk := g0.record (GameEvent.attacked g0.turnNumber p0 (g0.snapshot (g0.object! cid)) p1)
  let g1 := passBothPlayers (mustOk (gAtk.apply p0 (.activate cid 0)))
  let firstBlockedAgain := !(g1.apply p0 (.activate cid 0)).isOk
  let g2 := passBothPlayers (mustOk (g1.apply p0 (.activate cid 1)))
  let secondBlockedAgain := !(g2.apply p0 (.activate cid 1)).isOk
  blockedBeforeAttack &&
    firstBlockedAgain &&
    secondBlockedAgain &&
    (g2.player p0).life == 23

-- CR 702.177a: Two Exhaust abilities on the same permanent each have their own
-- once-per-lifetime cap (`lifetimeLimit? = some 1`).
#guard
  let doubleExhaust : CardDef := {
    name := "P5 Twin Exhaust"
    types := #[.artifact]
    activatedAbilities := #[
      { cost := CostSpec.empty
        effect := Effect.gainLife 1
        lifetimeLimit? := some 1
        tag? := some .exhaust },
      { cost := CostSpec.empty
        effect := Effect.gainLife 3
        lifetimeLimit? := some 1
        tag? := some .exhaust }
    ]
  }
  let g0 := addPermanent afterDraw doubleExhaust p0 p0
  let aid := (namedPerm g0 doubleExhaust.name).id
  let g1 := passBothPlayers (mustOk (g0.apply p0 (.activate aid 0)))
  let firstBlocked := !(g1.apply p0 (.activate aid 0)).isOk
  let g2 := passBothPlayers (mustOk (g1.apply p0 (.activate aid 1)))
  let secondBlocked := !(g2.apply p0 (.activate aid 1)).isOk
  firstBlocked && secondBlocked && (g2.player p0).life == 24

-- General `turnLimit? := some 2`: activates twice in a single turn and fails on the 3rd!
#guard
  let twicePerTurn : CardDef := {
    name := "P5 Twice Engine"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.empty
      effect := Effect.gainLife 1
      turnLimit? := some 2
    }]
  }
  let g0 := addPermanent afterDraw twicePerTurn p0 p0
  let aid := (namedPerm g0 twicePerTurn.name).id
  let g1 := passBothPlayers (mustOk (g0.apply p0 (.activate aid 0)))
  let g2 := passBothPlayers (mustOk (g1.apply p0 (.activate aid 0)))
  let thirdBlocked := !(g2.apply p0 (.activate aid 0)).isOk
  thirdBlocked && (g2.player p0).life == 22

-- CR 702.193a–b: Power-up entered-this-turn cost reduction + Wonder Man extra activation.
#guard
  let heroDef : CardDef := {
    name := "P5 Power Hero"
    manaCost := ManaCost.ofGenericAndColor 1 .blue
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    activatedAbilities := #[{
      cost := CostSpec.ofMana (ManaCost.ofGenericAndColor 3 .blue)
      effect := Effect.gainLife 1
      lifetimeLimit? := some 1
      tag? := some .powerUp
    }]
  }
  let gHand := insertObject (addPermanent afterDraw wonderManHollywoodHero p0 p0) heroDef p0 (.hand p0)
  let hid := (gHand.player p0).hand.back!
  let (gEnt, _) := gHand.move hid .battlefield (some p0) (cause := some testCause)
  let hObj := namedPerm gEnt heroDef.name
  let ab := hObj.printed.activatedAbilities[0]!
  -- `{3}{U}` reduced by `{1}{U}` = `{2}` while entered this turn; Wonder Man allows 2 activations.
  let reducedCost := gEnt.activationManaCost p0 ab (some hObj)
  let gPool := gEnt.addMana p0 .colorless 4
  let g1 := passBothPlayers (mustOk (mustOk (gPool.apply p0 (.activate hObj.id 0)) |>.apply p0 .pay))
  let g2 := passBothPlayers (mustOk (mustOk (g1.apply p0 (.activate hObj.id 0)) |>.apply p0 .pay))
  let thirdBlocked := !(g2.apply p0 (.activate hObj.id 0)).isOk
  reducedCost == ManaCost.ofGeneric 2 &&
    gEnt.powerUpActivationLimit p0 == 2 &&
    thirdBlocked &&
    (g2.player p0).life == 22

/-! ### 5. Extended `SpellRiderSpec` (`.cantBeCountered`, `.gainsHaste`, `.entersWithPlusOneCounters`) -/

-- `.gainsHaste` rider spent to cast a creature spell grants indefinite haste on ETB
-- (clearing summoning sickness immediately).
#guard
  let hasteLand : CardDef := {
    name := "P5 Hall of Haste"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne (.colored .green)) (riders := #[.gainsHaste])
    ]
  }
  let g0 :=
    (insertObject (addPermanent afterDraw hasteLand p0 p0) grizzlyBears p0 (.hand p0)).addMana
      p0 .colorless 1
  let lid := (namedPerm g0 hasteLand.name).id
  let bearCardId := (g0.player p0).hand.back!
  let g1 := mustOk (g0.apply p0 (.activateManaAbility lid 0 #[.colored .green] #[]))
  let gCast := mustOk (mustOk (g1.apply p0 (.cast bearCardId)) |>.apply p0 .pay)
  let gRes := passBothPlayers gCast
  let bear := namedPerm gRes "Grizzly Bears"
  gRes.hasHaste bear && !gRes.hasSummoningSickness bear

-- `.entersWithPlusOneCounters n` riders stack across multiple mana units AND stack with
-- a creature's own printed `entersWithPlusOneCounters`!
#guard
  let counterLand1 : CardDef := {
    name := "P5 Forge One"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne (.colored .green))
        (riders := #[.entersWithPlusOneCounters 1])
    ]
  }
  let counterLand2 : CardDef := {
    name := "P5 Forge Two"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne .colorless)
        (riders := #[.entersWithPlusOneCounters 2])
    ]
  }
  let alreadyBigBear : CardDef := {
    name := "P5 Counter Bear"
    manaCost := ManaCost.ofGenericAndColor 1 .green
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    staticAbilities := #[.entersWithPlusOneCounters 1]
  }
  let g0 :=
    insertObject
      (addPermanent (addPermanent afterDraw counterLand1 p0 p0) counterLand2 p0 p0)
      alreadyBigBear p0 (.hand p0)
  let l1 := (namedPerm g0 counterLand1.name).id
  let l2 := (namedPerm g0 counterLand2.name).id
  let cid := (g0.player p0).hand.back!
  let g1 := mustOk (g0.apply p0 (.activateManaAbility l1 0 #[.colored .green] #[]))
  let g2 := mustOk (g1.apply p0 (.activateManaAbility l2 0 #[.colorless] #[]))
  let gCast := mustOk (mustOk (g2.apply p0 (.cast cid)) |>.apply p0 .pay)
  let gRes := passBothPlayers gCast
  let bear := namedPerm gRes alreadyBigBear.name
  -- 1 printed + 1 from Forge One + 2 from Forge Two = 4 counters -> 6/6!
  bear.status.plusOnePlusOne == 4 &&
    gRes.power bear == 6 &&
    gRes.toughness bear == 6

-- `.cantBeCountered` rider on `Delighted Halfling` makes the cast legendary spell uncounterable.
#guard
  let legBear : CardDef := {
    name := "P5 Legendary Bear"
    manaCost := ManaCost.ofColor .green
    supertypes := #[.legendary]
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  let g0 :=
    insertObject (addPermanent afterDraw delightedHalfling p0 p0) legBear p0 (.hand p0)
  let halflingId := (namedPerm g0 delightedHalfling.name).id
  let cid := (g0.player p0).hand.back!
  -- Def 1 on Delighted Halfling is `{T}: Add one mana of any color` (legendary-only + cantBeCountered).
  let g1 := mustOk (g0.apply p0 (.activateManaAbility halflingId 1 #[.colored .green] #[]))
  let gCast := mustOk (mustOk (g1.apply p0 (.cast cid)) |>.apply p0 .pay)
  let spellId := gCast.stack[0]!.objectId
  GameEvent.riderManaSpentOn gCast.events spellId .cantBeCountered &&
    gCast.uncounterableThisCast (gCast.object! spellId)

/-! ### 6. Compositional `ActivationCostReduction` & `ActivatedAbility.condition?` -/

-- Static (`ifControlLegendary`, `perEquipment`) and target-dependent
-- (`ifTargetPowerAtMost`, `perPlusOneOnTarget`) declarative cost reductions.
#guard
  let equipCard : CardDef := {
    name := "P5 Test Sword"
    types := #[.artifact]
    subtypes := #[.equipment]
  }
  let legCard : CardDef := {
    name := "P5 Legend"
    supertypes := #[.legendary]
    types := #[.creature]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
  }
  let abStatic : ActivatedAbility := {
    cost := CostSpec.ofGeneric 5
    effect := Effect.gainLife 1
    costReductions := #[
      ActivationCostReduction.ifControlLegendary 2,
      ActivationCostReduction.perEquipment 1
    ]
  }
  let abTarget : ActivatedAbility := {
    cost := CostSpec.ofGeneric 5
    effect := { targets := TargetSpec.creature, body := Instruction.gainLifeFixed 1 }
    costReductions := #[
      ActivationCostReduction.ifTargetPowerAtMost 2 2,
      ActivationCostReduction.perPlusOneOnTarget
    ]
  }
  let gBase := addPermanent afterDraw grizzlyBears p0 p0
  let bearId := (namedPerm gBase "Grizzly Bears").id
  let gRich :=
    (addPermanent (addPermanent (addPermanent gBase equipCard p0 p0) equipCard p0 p0) legCard p0 p0)
      |>.recordPutCounters bearId .plusOnePlusOne 1 (some p0) (cause := some testCause)
  let legId := (namedPerm gRich legCard.name).id
  -- Static reductions: base = {5}, with 1 legend (-2) + 2 Equipment (-2) = {1}.
  gBase.activationManaCost p0 abStatic none == ManaCost.ofGeneric 5 &&
    gRich.activationManaCost p0 abStatic none == ManaCost.ofGeneric 1 &&
    -- Target reductions: before target = {5}; targeting 3/3 Bear (with +1/+1) -> power 3 > 2,
    -- only perPlusOneOnTarget (-1) -> {4}; targeting 2/2 Bear (base) -> ifTargetPowerAtMost (-2) -> {3};
    -- targeting 4/4 Legend (0 counters) -> {5}.
    gRich.activationManaCost p0 abTarget none == ManaCost.ofGeneric 5 &&
    gRich.activationManaCost p0 abTarget none (targets := #[.permanent bearId]) == ManaCost.ofGeneric 4 &&
    gBase.activationManaCost p0 abTarget none (targets := #[.permanent bearId]) == ManaCost.ofGeneric 3 &&
    gRich.activationManaCost p0 abTarget none (targets := #[.permanent legId]) == ManaCost.ofGeneric 5

-- Compositional `ActivatedAbility.condition?` (`condEnteredThisTurnOrControlBasicLand`).
#guard
  let condLand : CardDef := {
    name := "P5 Cond Dual"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility
        (.oneOf (.explicit #[.colored .blue, .colored .red]) (.const 1))
        (condition? := some ActivatedAbility.condEnteredThisTurnOrControlBasicLand)
    ]
  }
  -- Placed directly on battlefield (not entered this turn) with NO basic land -> unusable!
  let gNoBasic := addPermanent afterDraw condLand p0 p0
  let cid := (namedPerm gNoBasic condLand.name).id
  let unusableWithoutBasic := (gNoBasic.manaAbilitiesOf (gNoBasic.object! cid)).isEmpty
  -- Adding a basic Forest satisfies the condition -> produces `{U}` and `{R}`!
  let gWithBasic := addPermanent gNoBasic forest p0 p0
  let usableWithBasic :=
    let ms := gWithBasic.manaAbilitiesOf (gWithBasic.object! cid)
    ms.contains (.colored .blue) && ms.contains (.colored .red)
  -- Entering this turn without any basic land ALSO satisfies the condition!
  let gHand := insertObject afterDraw condLand p0 (.hand p0)
  let hid := (gHand.player p0).hand.back!
  let (gEntered, _) := gHand.move hid .battlefield (some p0) (cause := some testCause)
  let enteredId := (namedPerm gEntered condLand.name).id
  let usableWhenEntered :=
    let ms := gEntered.manaAbilitiesOf (gEntered.object! enteredId)
    ms.contains (.colored .blue) && ms.contains (.colored .red)
  unusableWithoutBasic && usableWithBasic && usableWhenEntered

/-! ### 7. CR 106.7 `Reflecting Pool`, `Exotic Orchard`, Cycle Safety & `Mox Amber` -/

-- Two Reflecting Pools alone do not recurse infinitely and produce no mana;
-- alongside a colorless land, Reflecting Pool produces `{C}` (`includeColorless := true`),
-- whereas Exotic Orchard (`includeColorless := false`) ignores colorless and produces `{G}`
-- only once an opponent controls a Forest.
#guard
  let wastesLand : CardDef := {
    name := "P5 Wastes"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaSimple .colorless]
  }
  let gTwoPools :=
    addPermanent (addPermanent afterDraw reflectingPool p0 p0) reflectingPool p0 p0
  let pool0 := (gTwoPools.permanentsOf p0)[0]!
  let emptyPoolsOk := (gTwoPools.manaAbilityDefs pool0)[0]!.output.producibleTypes.isEmpty
  let gPoolWastes := addPermanent gTwoPools wastesLand p0 p0
  let poolWithWastes := (gPoolWastes.permanentsOf p0).find? (·.name == reflectingPool.name) |>.get!
  let poolProducesColorless :=
    (gPoolWastes.manaAbilityDefs poolWithWastes)[0]!.output.producibleTypes == #[.colorless]
  let gOrchardWastes :=
    addPermanent (addPermanent afterDraw exoticOrchard p0 p0) wastesLand p1 p1
  let orch0 := namedPerm gOrchardWastes exoticOrchard.name
  let orchardIgnoresColorless :=
    (gOrchardWastes.manaAbilityDefs orch0)[0]!.output.producibleTypes.isEmpty
  let gOrchardForest := addPermanent gOrchardWastes forest p1 p1
  let orch1 := namedPerm gOrchardForest exoticOrchard.name
  let orchardProducesGreen :=
    (gOrchardForest.manaAbilityDefs orch1)[0]!.output.producibleTypes == #[.colored .green]
  emptyPoolsOk && poolProducesColorless && orchardIgnoresColorless && orchardProducesGreen

-- `Mox Amber` produces colors only among legendary creatures and planeswalkers you control.
#guard
  let redLegend : CardDef := {
    name := "P5 Red Legend"
    manaCost := ManaCost.ofColor .red
    supertypes := #[.legendary]
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  let gEmpty := addPermanent afterDraw moxAmber p0 p0
  let m0 := namedPerm gEmpty moxAmber.name
  let emptyOk := (gEmpty.manaAbilityDefs m0)[0]!.output.producibleTypes.isEmpty
  let gNonLeg := addPermanent gEmpty grizzlyBears p0 p0
  let m1 := namedPerm gNonLeg moxAmber.name
  let nonLegStillEmpty := (gNonLeg.manaAbilityDefs m1)[0]!.output.producibleTypes.isEmpty
  let gWithLeg := addPermanent gNonLeg redLegend p0 p0
  let m2 := namedPerm gWithLeg moxAmber.name
  let withLegRed := (gWithLeg.manaAbilityDefs m2)[0]!.output.producibleTypes == #[.colored .red]
  emptyOk && nonLegStillEmpty && withLegRed

/-! ### 8. CR 305.7 Layer-4 Overwrites & Full CR 605.1a Modal / Zone / Extra-Cost Mana Abilities -/

-- CR 305.7 / 613.7: Later `.set` to a non-basic land subtype (`Locus`) clears
-- `strippedRulesTextByBasicLandSet` and restores printed abilities; mixed
-- `.set #[.mountain, .locus]` does NOT strip printed abilities; Blood Moon
-- followed by Yavimaya `.addDedup #[.forest]` preserves stripping and grants
-- both `{R}` and `{G}`; removing `.land` clears stripping.
#guard
  let utilityLand : CardDef := {
    name := "P5 Overwrite Land"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaSimple .colorless,
      { cost := CostSpec.ofGeneric 1, effect := Effect.gainLife 1 }
    ]
    staticAbilities := #[.otherCreaturesGet #[.elf] 1 1]
  }
  let g0 := addPermanent afterDraw utilityLand p0 p0
  let lid := (namedPerm g0 utilityLand.name).id
  -- Blood Moon (ts 1) then Locus-setter (ts 2): final subtype is Locus, printed abilities intact.
  let gMoon := g0.createEffect
    (.layered (.objects #[lid]) (.types .set #[] #[.mountain] #[]) .indefinite)
    (cause := some testCause)
  let gLocus := gMoon.createEffect
    (.layered (.objects #[lid]) (.types .set #[] #[.locus] #[]) .indefinite)
    (cause := some testCause)
  let oLocus := gLocus.object! lid
  let l4Locus := gLocus.evalLayer4Full oLocus
  let locusRestoresPrinted :=
    !l4Locus.strippedRulesTextByBasicLandSet &&
      l4Locus.subtypes == #[.locus] &&
      !(gLocus.staticAbilities oLocus).isEmpty &&
      gLocus.manaAbilitiesOf oLocus == #[.colorless]
  -- Mixed basic + non-basic `.set #[.mountain, .locus]` does NOT strip printed abilities.
  let gMixed := g0.createEffect
    (.layered (.objects #[lid]) (.types .set #[] #[.mountain, .locus] #[]) .indefinite)
    (cause := some testCause)
  let oMixed := gMixed.object! lid
  let l4Mixed := gMixed.evalLayer4Full oMixed
  let mixedKeepsPrinted :=
    !l4Mixed.strippedRulesTextByBasicLandSet &&
      !(gMixed.staticAbilities oMixed).isEmpty &&
      (gMixed.manaAbilitiesOf oMixed).contains .colorless &&
      (gMixed.manaAbilitiesOf oMixed).contains (.colored .red)
  -- Blood Moon (ts 1) + Yavimaya `.addDedup #[.forest]` (ts 2): stays stripped, adds `{R}` + `{G}`.
  let gMoonYav := gMoon.createEffect
    (.layered (.objects #[lid]) (.types .addDedup #[] #[.forest] #[]) .indefinite)
    (cause := some testCause)
  let oMoonYav := gMoonYav.object! lid
  let l4MoonYav := gMoonYav.evalLayer4Full oMoonYav
  let moonYavStripped :=
    l4MoonYav.strippedRulesTextByBasicLandSet &&
      (gMoonYav.staticAbilities oMoonYav).isEmpty &&
      !(gMoonYav.manaAbilitiesOf oMoonYav).contains .colorless &&
      (gMoonYav.manaAbilitiesOf oMoonYav).contains (.colored .red) &&
      (gMoonYav.manaAbilitiesOf oMoonYav).contains (.colored .green)
  -- Blood Moon (ts 1) + turn into non-land Artifact (ts 2): clears stripping, restores printed abilities.
  let gArt := gMoon.createEffect
    (.layered (.objects #[lid]) (.types .set #[.artifact] #[] #[]) .indefinite)
    (cause := some testCause)
  let oArt := gArt.object! lid
  let artClearsStripped :=
    !(gArt.evalLayer4Full oArt).strippedRulesTextByBasicLandSet &&
      !(gArt.staticAbilities oArt).isEmpty &&
      gArt.manaAbilitiesOf oArt == #[.colorless]
  locusRestoresPrinted && mixedKeepsPrinted && moonYavStripped && artClearsStripped

-- CR 605.1a modal mana abilities resolve immediately without using the stack
-- (both mana-producing modes and non-mana modes), whereas modal abilities with
-- a targeted or library-moving mode use the stack.
#guard
  let dualModalMana : CardDef := {
    name := "P5 Dual Modal Rock"
    types := #[.artifact]
    activatedAbilities := #[
      ActivatedAbility.mkModal CostSpec.tapOnly
        #[Effect.addMana #[.colored .red], Effect.addMana #[.colored .green]]
    ]
  }
  let hybridModalMana : CardDef := {
    name := "P5 Hybrid Modal Rock"
    types := #[.artifact]
    activatedAbilities := #[
      ActivatedAbility.mkModal CostSpec.tapOnly
        #[Effect.gainLife 2, Effect.addMana #[.colored .green]]
    ]
  }
  let badModalTarget : ActivatedAbility :=
    ActivatedAbility.mkModal CostSpec.tapOnly
      #[Effect.addMana #[.colored .green],
        { targets := TargetSpec.creature, body := Instruction.gainLifeFixed 1 }]
  let badModalDraw : ActivatedAbility :=
    ActivatedAbility.mkModal CostSpec.tapOnly
      #[Effect.addMana #[.colored .green], Effect.draw 1]
  let gDual := addPermanent afterDraw dualModalMana p0 p0
  let dualId := (namedPerm gDual dualModalMana.name).id
  let gDualRed := mustOk (gDual.apply p0 (.activateManaAbility dualId 0 #[.colored .red] #[]))
  let gDualGreen := mustOk (gDual.apply p0 (.activateManaAbility dualId 0 #[.colored .green] #[]))
  let dualRejectsBlue := !(gDual.apply p0 (.activateManaAbility dualId 0 #[.colored .blue] #[])).isOk
  let gHyb := addPermanent afterDraw hybridModalMana p0 p0
  let hybId := (namedPerm gHyb hybridModalMana.name).id
  let gHybMana := mustOk (gHyb.apply p0 (.activateManaAbility hybId 0 #[.colored .green] #[]))
  let gHybLife := mustOk (gHyb.apply p0 (.activateManaAbility hybId 0 #[] #[]))
  gDualRed.stack.isEmpty && (gDualRed.player p0).manaPool.red == 1 &&
    gDualGreen.stack.isEmpty && (gDualGreen.player p0).manaPool.green == 1 &&
    dualRejectsBlue &&
    gHybMana.stack.isEmpty && (gHybMana.player p0).manaPool.green == 1 &&
    gHybLife.stack.isEmpty && (gHybLife.player p0).life == 22 &&
    !Game.isManaActivation badModalTarget &&
    !Game.isManaActivation badModalDraw

-- CR 605.1a / 605.3a hand exile (`Elvish Spirit Guide` style), hand discard,
-- and graveyard exile mana abilities resolve immediately without the stack
-- and work during CR 601.2g spell payment!
#guard
  let spiritGuide : CardDef := {
    name := "P5 Spirit Guide"
    manaCost := ManaCost.ofGenericAndColor 2 .green
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.exile (.exact 1) .yourHand .self]
      activeZones := #[.hand]
      effect := { body := Instruction.addMana { spec := .fixedOne (.colored .green) } }
    }]
  }
  let cheapGreenSpell : CardDef := {
    name := "P5 Tiny Elf"
    manaCost := ManaCost.ofColor .green
    types := #[.creature]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
  }
  let discardMana : CardDef := {
    name := "P5 Red Simian"
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.discard (.exact 1) .self]
      activeZones := #[.hand]
      effect := { body := Instruction.addMana { spec := .fixedOne (.colored .red) } }
    }]
  }
  let gyMana : CardDef := {
    name := "P5 Crypt Spirit"
    types := #[.creature]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.exile (.exact 1) .yourGraveyard .self]
      activeZones := #[.graveyard]
      effect := Effect.addMana #[.colorless]
    }]
  }
  -- Hand exile during CR 601.2g spell casting (0 lands on battlefield!):
  let g0 := insertObject (insertObject afterDraw spiritGuide p0 (.hand p0)) cheapGreenSpell p0 (.hand p0)
  let guideId := (g0.player p0).hand.find? (fun id => (g0.object! id).name == spiritGuide.name) |>.get!
  let elfId := (g0.player p0).hand.find? (fun id => (g0.object! id).name == cheapGreenSpell.name) |>.get!
  let gCastStart := mustOk (g0.apply p0 (.cast elfId))
  let gExiledGuide := mustOk (gCastStart.apply p0 (.activateManaAbility guideId 0 #[.colored .green] #[]))
  let gPaid := mustOk (gExiledGuide.apply p0 .pay)
  let guideInExile := (gPaid.followMovedToZone? guideId (· == .exile)).isSome
  -- Hand discard mana ability (direct without stack):
  let gDisc0 := insertObject afterDraw discardMana p0 (.hand p0)
  let discId := (gDisc0.player p0).hand.back!
  let gDisc1 := mustOk (gDisc0.apply p0 (.activate discId 0))
  let discInGy := (gDisc1.followMovedToZone? discId (· == .graveyard p0)).isSome
  -- Graveyard exile mana ability (direct without stack):
  let gGy0 := insertObject afterDraw gyMana p0 (.graveyard p0)
  let gyId := (gGy0.player p0).graveyard.back!
  let gGy1 := mustOk (gGy0.apply p0 (.activateManaAbility gyId 0 #[.colorless] #[]))
  let gyInExile := (gGy1.followMovedToZone? gyId (· == .exile)).isSome
  g0.hasUsableNonPlainManaAbility p0 &&
    gCastStart.pending == .activateManaAbilities p0 &&
    gExiledGuide.pending == .activateManaAbilities p0 &&
    (gExiledGuide.player p0).manaPool.green == 1 &&
    gPaid.stack.size == 1 &&
    guideInExile &&
    gDisc1.stack.isEmpty && (gDisc1.player p0).manaPool.red == 1 && discInGy &&
    gGy1.stack.isEmpty && (gGy1.player p0).manaPool.colorless == 1 && gyInExile

-- CR 605.1a extra-cost mana abilities (`removeAnyNumberPlusOne`, `crewPower?`,
-- and `exileManaSymbols?`) all pay their costs and add mana without the stack.
#guard
  let counterManaCreature : CardDef := {
    name := "P5 Crystalline Crawler"
    types := #[.artifact, .creature]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .removeCounters .anyNumber (some .plusOnePlusOne) .self]
      effect := { body := Instruction.addMana { spec := .sequence #[(.colored .green, .chosenX)] } }
    }]
  }
  let crewManaVehicle : CardDef := {
    name := "P5 Solar Barge"
    types := #[.artifact]
    subtypes := #[.vehicle]
    activatedAbilities := #[{
      cost := CostSpec.crewCost 2
      effect := { body := Instruction.addMana { spec := .fixed #[.colored .red, .colored .red] } }
    }]
  }
  let exileSymMana : CardDef := {
    name := "P5 Shadow Altar"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.exile (.totalManaSymbolsAtLeast (some .black) (.const 2)) .yourGraveyard (.filter (.all #[.hasColor (.literal .black), .isKind .card]))]
      effect := { body := Instruction.addMana { spec := .fixed #[.colored .black, .colored .black, .colored .black] } }
    }]
  }
  let bbCard : CardDef := {
    name := "P5 Dark Ritualist"
    manaCost := { symbols := #[.colored .black, .colored .black] }
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  -- `removeAnyNumberPlusOne`: 3 counters -> remove 2 for `{G}{G}` (leaves 1), reject 4.
  let gCnt0 := addPermanent afterDraw counterManaCreature p0 p0
  let cntId := (namedPerm gCnt0 counterManaCreature.name).id
  let gCnt3 := gCnt0.recordPutCounters cntId .plusOnePlusOne 3 (some p0) (cause := some testCause)
  let cntTooMany := !(gCnt3.apply p0 (.activateManaAbility cntId 0 #[.colored .green, .colored .green, .colored .green, .colored .green] #[])).isOk
  let gCnt2 := mustOk (gCnt3.apply p0 (.activateManaAbility cntId 0 #[.colored .green, .colored .green] #[]))
  -- `crewPower?`: tap 2/2 Grizzly Bears -> adds `{R}{R}` without stack; empty costIds fails.
  let gCrew0 := addPermanent (addPermanent afterDraw crewManaVehicle p0 p0) grizzlyBears p0 p0
  let bargeId := (namedPerm gCrew0 crewManaVehicle.name).id
  let bearId := (namedPerm gCrew0 "Grizzly Bears").id
  let crewNoIdsFails := !(gCrew0.apply p0 (.activateManaAbility bargeId 0 #[.colored .red, .colored .red] #[])).isOk
  let gCrew1 := mustOk (gCrew0.apply p0 (.activateManaAbility bargeId 0 #[.colored .red, .colored .red] #[bearId]))
  -- `exileManaSymbols?`: exile `{B}{B}` card from graveyard -> adds `{B}{B}{B}` without stack; empty fails.
  let gSym0 := insertObject (addPermanent afterDraw exileSymMana p0 p0) bbCard p0 (.graveyard p0)
  let altarId := (namedPerm gSym0 exileSymMana.name).id
  let bbId := (gSym0.player p0).graveyard.back!
  let symNoIdsFails := !(gSym0.apply p0 (.activateManaAbility altarId 0 #[.colored .black, .colored .black, .colored .black] #[])).isOk
  let gSym1 := mustOk (gSym0.apply p0 (.activateManaAbility altarId 0 #[.colored .black, .colored .black, .colored .black] #[bbId]))
  cntTooMany &&
    gCnt2.stack.isEmpty && (gCnt2.player p0).manaPool.green == 2 &&
    (gCnt2.object! cntId).status.plusOnePlusOne == 1 && (gCnt2.object! cntId).status.tapped &&
    crewNoIdsFails &&
    gCrew1.stack.isEmpty && (gCrew1.player p0).manaPool.red == 2 && (gCrew1.object! bearId).status.tapped &&
    symNoIdsFails &&
    gSym1.stack.isEmpty && (gSym1.player p0).manaPool.black == 3 &&
    (gSym1.followMovedToZone? bbId (· == .exile)).isSome

end Mtg.Engine.Tests.ActivatedManaSuite
end
