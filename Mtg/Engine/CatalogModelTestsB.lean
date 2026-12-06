import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common

/-!
# Catalog cards: abilities that used to have no effect (Part B)

Game-state checks for extort, improvise/sneak, ward/target triggers, ETB watchers,
intervening-if clauses, and triggered ability resolutions (part 1).
-/

namespace Mtg.Engine.CatalogModelTestsB

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def treasures (g : Game) (p : PlayerId) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.hasSubtype o .treasure)).size

private def pick (g : Game) (ids : Array ObjectId) : Game := mustApply g me (.choosePermanents ids)

private def idOf (g : Game) (name : String) : ObjectId := (namedPermanent g name).id

private def pool (g : Game) : ManaPool := (g.player me).manaPool

private def tapFor (g : Game) (name : String) (m : ManaType) : Game :=
  mustApply g me (.tapForMana (idOf g name) m)

/-! ## Extort and “you may pay … When you do” triggers -/

/- The Kingpin of Crime: extort triggers on cast, and paying {W/B} drains each
opponent for 1. -/
#guard
  let g := addPermanent afterDraw theKingpinOfCrime me me
  let g := castFra g shock [.target (.player opp)]
  let g := passBoth (stackTriggers g)
  let offered := match g.pending with
    | .resolutionChoice _ (.chooseBool _ (some cost) 1 _ (.interp ..) _ _) =>
      cost == CostSpec.ofMana { symbols := #[.hybrid .white .black] }
    | _ => false
  let g := settle (mustApply g me .accept)
  offered && life g opp == 17 && life g me == 21
#guard
  let g := addPermanent afterDraw theKingpinOfCrime me me
  let g := castFra g shock [.target (.player opp)]
  let g := settle (mustApply (passBoth (stackTriggers g)) me .decline)
  life g opp == 18 && life g me == 20

/- Spider-Man, To the Rescue: tapping him is optional; the reflexive ability
targets another nonattacking creature you control. -/
#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := resolveTop (stackTriggers (enterPermanent g spiderManToTheRescue me))
  let g := mustApply g me .accept
  let selfRejected :=
    match g.apply me (tgt g "Spider-Man, To the Rescue") with
    | .error _ => true
    | .ok _ => false
  let g := passBoth (mustApply g me (tgt g "Grizzly Bears"))
  selfRejected && (namedPermanent g "Spider-Man, To the Rescue").status.tapped &&
    KeywordAbility.hasIndestructible (kw g "Grizzly Bears")
#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := resolveTop (stackTriggers (enterPermanent g spiderManToTheRescue me))
  let g := mustApply g me .decline
  !(namedPermanent g "Spider-Man, To the Rescue").status.tapped && g.stack.isEmpty

/- Killmonger: the player chooses which other creature to sacrifice, then
targets a nonland permanent an opponent controls. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears me me) hillGiant me me
  let g := addPermanent g crawWurm opp opp
  let g := resolveTop (stackTriggers (enterPermanent g killmongerScourgeOfWakanda me))
  let g := mustApply g me (.choosePermanents #[idOf g "Hill Giant"])
  let g := passBoth (mustApply g me (tgt g "Craw Wurm"))
  !onBattlefield g "Hill Giant" && onBattlefield g "Grizzly Bears" && !onBattlefield g "Craw Wurm"

/- Hawkeye, Master Marksman: paying {1} once allows one mode; Net stops the
target creature from blocking. -/
#guard
  let g := addPermanent (addPermanent afterDraw hawkeyeMasterMarksman me me) grizzlyBears opp opp
  let hawk := namedPermanent g "Hawkeye, Master Marksman"
  let g := g.applyTriggeredAbility me (.onWatch Effect.watchHawkeyeModes) (some hawk.id)
  let g := withMana g me .red 1
  let g := mustApply g me .accept
  let g := mustApply g me (.chooseMode 0)
  let g := passBoth (mustApply g me (tgt g "Grizzly Bears"))
  g.cantBlockUntilEot (namedPermanent g "Grizzly Bears") && (pool g).red == 0

/-! ## Improvise and sneak -/

/- Arc Reactor has improvise: each untapped artifact tapped pays {1}. -/
#guard
  let g := addPermanent (addPermanent afterDraw murmuringVolume me me) murmuringVolume me me
  let vols := ((g.permanentsOf me).filter (·.name == "Murmuring Volume")).map (·.id)
  let g := withMana (addToHand g arcReactor me) me .red 3
  let g := mustApply g me (.cast (handObj g me "Arc Reactor").id)
  let g := mustApply g me (.choosePermanents vols)
  let g := settle (mustApply g me .pay)
  onBattlefield g "Arc Reactor" && vols.all (fun id => (g.object! id).status.tapped) &&
    (pool g).red == 0
/- Improvise pays only generic mana, and a creature spell without improvise
can't use it even with Ironheart granting it to noncreature spells. -/
#guard
  let g := addPermanent (addPermanent afterDraw murmuringVolume me me) ironheartCleverChampion me me
  let g := withMana (addToHand g grizzlyBears me) me .green 4
  let g := mustApply g me (.cast (handObj g me "Grizzly Bears").id)
  match g.apply me (.choosePermanents #[idOf g "Murmuring Volume"]) with
  | .error _ => true
  | .ok _ => false

/- Elektra, Daughter of the Hand: cast for her sneak cost during the declare
blockers step by returning an unblocked attacker; she enters tapped and
attacking. -/
#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := addToHand g elektraDaughterOfTheHand me
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g me (.declareAttackers #[idOf g "Grizzly Bears"])
  let g := skipToPending g .declareBlockers 80
  let g := mustApply g opp (.declareBlockers #[])
  let g := withMana (withMana g me .black 2) me .white 1
  let g := mustApply g me (.castWithSneak (handObj g me "Elektra, Daughter of the Hand").id
    (idOf g "Grizzly Bears"))
  let g := mustApply g me .pay
  let g := settle g
  let e := namedPermanent g "Elektra, Daughter of the Hand"
  inHand g me "Grizzly Bears" && e.status.tapped && e.status.attacking
/- Cascade: the player may cast the exiled card without paying its mana cost;
the other exiled cards go to the bottom of the library. -/
#guard
  let g := addToLibraryTop (addToLibraryTop afterDraw lightningBolt me) forest me
  let g := g.resolveCascade me 8
  let g := mustApply g me .accept
  let g := settle (mustApply g me (.target (.player opp)))
  life g opp == 17 && ((g.player me).library[0]?.map (fun id => (g.object! id).name)) == some "Forest"
#guard
  let g := addToLibraryTop afterDraw lightningBolt me
  let g := mustApply (g.resolveCascade me 8) me .decline
  life g opp == 20 && ((g.player me).library[0]?.map (fun id => (g.object! id).name)) == some "Lightning Bolt"

/-! ## Triggered abilities that target: ward and “becomes the target” -/

def killmongerTargets (g : Game) (victim : String) : Game :=
  let g := addPermanent g grizzlyBears me me
  let g := resolveTop (stackTriggers (enterPermanent g killmongerScourgeOfWakanda me))
  let g := mustApply g me (.choosePermanents #[idOf g "Grizzly Bears"])
  mustApply g me (.target (.permanent (theirs g victim).id))

/- Old Fat Spider draws when a triggered ability an opponent controls targets
it. -/
#guard
  let g := addPermanent afterDraw oldFatSpider opp opp
  let before := handSize g opp
  let g := settle (killmongerTargets g "Old Fat Spider")
  handSize g opp == before + 1 && !onBattlefield g "Old Fat Spider"

/- Ward counters a triggered ability unless its controller pays. -/
#guard
  let g := addPermanent afterDraw lakeTownMariners opp opp
  let g := resolveTop (killmongerTargets g "Lake-town Mariners")
  let warded := match g.pending with
    | .payWard q _ cost _ => (q == me) && cost.soleGenericMana? == some 2
    | _ => false
  let g := settle (mustApply g me .decline)
  warded && onBattlefield g "Lake-town Mariners"

/-! ## Who triggers on entering -/

/- Thranduil, the Elvenking loots only for another legendary Elf. -/
#guard
  let g := addPermanent afterDraw thranduilTheElvenking me me
  let before := handSize g me
  let g := settle (enterPermanent g llanowarElves me)
  let noLoot := handSize g me == before
  let g := settle (enterPermanent g celebornTheWise me)
  noLoot && handSize g me == before + 1

/- Chief of the Wilds grows only for another Wolf. -/
#guard
  let g := addPermanent afterDraw chiefOfTheWilds me me
  let g := settle (enterPermanent g grizzlyBears me)
  let none_ := counters g "Chief of the Wilds" == 0
  let g := settle (enterPermanent g wargling me)
  none_ && counters g "Chief of the Wilds" == 2

/- Machinesmith Automaton doesn't trigger on itself entering. -/
#guard
  let g := settle (enterPermanent afterDraw machinesmithAutomaton me)
  let alone := counters g "Machinesmith Automaton" == 0
  let g := settle (enterPermanent g murmuringVolume me)
  alone && counters g "Machinesmith Automaton" == 1

/- Mister Fantastic: several tokens entering together trigger once. -/
#guard
  let g := addPermanent afterDraw misterFantasticReedRichards me me
  let g := g.createKindTokens me .treasure 2
  ((g.waitingTriggers.filter (·.source.name == "Mister Fantastic, Reed Richards")).size == 1)

/- Tokens created by a resolving ability trigger “whenever a token you
control enters” (Belladonna Took). -/
#guard
  let g := addPermanent (addPermanent (addPermanent afterDraw theShire me me) grizzlyBears me me) belladonnaTook me me
  let g := activateNamed g "The Shire" "Food"
  let g := settle (pick g #[idOf g "Grizzly Bears"])
  life g me == 21

/- Part in Friendship triggers only once each turn. -/
#guard
  let g := addPermanent (addPermanent (addPermanent afterDraw partInFriendship me me) grizzlyBears me me) hillGiant me me
  let g := g.destroyPermanent (namedPermanent g "Grizzly Bears")
  let g := stackTriggers g
  let g := g.destroyPermanent (namedPermanent g "Hill Giant")
  let g := stackTriggers g
  (g.stack.filter (fun e => (g.object! e.objectId).name.startsWith "Part in Friendship")).size == 1

/- Landfall works from the graveyard only for Silvan Reveler's “return this
card from your graveyard”, and that ability doesn't work on the battlefield. -/
#guard
  let g := addToGraveyard (addToGraveyard afterDraw attercop me) silvanReveler me
  let (g, f) := g.allocObject forest me (.outside me) none
  let (g, _) := g.putOntoBattlefield f.id me (summoningSick := false)
  g.waitingTriggers.all (·.source.name == "Silvan Reveler") && g.waitingTriggers.size == 1
#guard
  let g := addPermanent afterDraw silvanReveler me me
  let (g, f) := g.allocObject forest me (.outside me) none
  let (g, _) := g.putOntoBattlefield f.id me (summoningSick := false)
  g.waitingTriggers.isEmpty

/- Getaway Barrel triggers when it's put into a graveyard from the
battlefield, though it isn't a creature. -/
#guard
  let g := addPermanent afterDraw getawayBarrel me me
  let g := g.destroyPermanent (namedPermanent g "Getaway Barrel")
  g.waitingTriggers.any (·.source.name == "Getaway Barrel")

def inLibrary (g : Game) (name : String) : Bool :=
  (g.player me).library.any (fun id => (g.object! id).name == name)

def onlyLib (g : Game) (cards : Array CardDef) : Game :=
  let g := emptyLibrary g me
  cards.foldl (fun g c => addToLibraryTop g c me) g

/-! ## Intervening “if” clauses (CR 603.4) -/

/- The One Ring gives protection only if it was cast. -/
#guard
  let g := settle (enterPermanent afterDraw theOneRing me)
  !g.protectionFromEverything me
#guard
  let g := resolved (castFra afterDraw theOneRing)
  g.protectionFromEverything me

/- Lake-town Toymaker doesn't trigger unless you've drawn two cards. -/
#guard
  let g := addPermanent (addPermanent afterDraw lakeTownToymaker me me) grizzlyBears me me
  let g := g.record (GameEvent.stepBegan g.turnNumber .beginningOfCombat me)
  !g.waitingTriggers.any (·.source.name == "Lake-town Toymaker")
/- After two draws, another creature gets +3/+0 and first strike. -/
#guard
  let g := addPermanent (addPermanent afterDraw lakeTownToymaker me me) grizzlyBears me me
  let g := (g.record (GameEvent.drew g.turnNumber me ⟨61⟩ 1 (cause := .turnBased .drawStepDraw))).record
    (GameEvent.drew g.turnNumber me ⟨62⟩ 2 (cause := .oneShotEffect none none (some me)))
  let g := settle (passBoth (skipTo g .beginningOfCombat 80))
  power g "Grizzly Bears" == 5 &&
    g.hasFirstStrike (namedPermanent g "Grizzly Bears") &&
    power g "Lake-town Toymaker" == 3 &&
    !g.hasFirstStrike (namedPermanent g "Lake-town Toymaker")

/- Uncover the Moon-Letters: you may draw X, X being the mana spent on the
spell, then discard two. -/
#guard
  let g := addPermanent afterDraw uncoverTheMoonLetters me me
  let g := addToHand (addToHand g grizzlyBears me) hillGiant me
  let g := castFra g shock [.target (.player opp)]
  let g := passBoth (stackTriggers g)
  let offered := match g.pending with
    | .resolutionChoice q (.chooseBool _ none 1 .accept (.interp ..) _ _) => q == me
    | _ => false
  let before := handSize g me
  let accepted := mustApply g me .accept
  offered && handSize accepted me == before + 1 && accepted.pendingDiscardsLeft == 2

/-- Resolve the top of the stack until a choice is pending. -/
def untilFraChoice (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice .. => g
    | .chooseTriggerToStack q => untilFraChoice (mustApply g q (.stackTriggers (g.defaultTriggerSourceIds q))) n
    | _ => if g.stack.isEmpty then g else untilFraChoice (passBoth g) n

/- The Serpent Society: another creature with deathtouch dying makes each
opponent sacrifice a nontoken creature of their choice. -/
#guard
  let g := addPermanent (addPermanent afterDraw theSerpentSociety me me) theMasterOfLakeTown me me
  let g := addPermanent (addPermanent g grizzlyBears opp opp) hillGiant opp opp
  let g := g.destroyPermanent (namedPermanent g "The Master of Lake-town")
  let g := untilFraChoice (stackTriggers g) 6
  let asked := match g.pending with
    | .resolutionChoice q (.chooseObjects { policy := .range 1 1 false _, action := .resumeInterp, acceptSacrificeAlias := true, .. }) => q == opp
    | _ => false
  let g := settle (mustApply g opp (.choosePermanents #[(theirs g "Hill Giant").id]))
  asked && !g.objects.any (fun o => o.name == "Hill Giant" && o.isOnBattlefield) &&
    (theirs g "Grizzly Bears").isOnBattlefield
#guard
  let g := addPermanent (addPermanent afterDraw theSerpentSociety me me) grizzlyBears me me
  let g := stackTriggers (g.destroyPermanent (namedPermanent g "Grizzly Bears"))
  !g.stack.any (fun e => (g.object! e.objectId).name.startsWith "The Serpent Society")

/- Knight of Wundagore: counters on another creature, not on itself. -/
#guard
  let g := addPermanent (addPermanent afterDraw knightOfWundagore me me) grizzlyBears me me
  let self := g.addPlusOnePlusOneTo (namedPermanent g "Knight of Wundagore") 1
  let other := g.addPlusOnePlusOneTo (namedPermanent g "Grizzly Bears") 1
  !self.waitingTriggers.any (·.source.name == "Knight of Wundagore") &&
    other.waitingTriggers.any (·.source.name == "Knight of Wundagore")

/- Invisible Woman: only counters on other Heroes you control, and the Wall
is optional. -/
#guard
  let g := addPermanent (addPermanent afterDraw invisibleWomanSueStorm me me) grizzlyBears me me
  let g := g.addPlusOnePlusOneTo (namedPermanent g "Grizzly Bears") 1
  !g.waitingTriggers.any (·.source.name == "Invisible Woman, Sue Storm")

/- Storm, Windrider: a spell that targets any creature gives it flying. -/
#guard
  let g := addPermanent (addPermanent afterDraw stormWindrider me me) grizzlyBears opp opp
  let g := castFra g giantGrowth [.target (.permanent (theirs g "Grizzly Bears").id)]
  let g := passBoth (stackTriggers g)
  KeywordAbility.hasFlying (kw g "Grizzly Bears") || KeywordAbility.hasFlying (g.currentKeywords (theirs g "Grizzly Bears"))

/- Fin Fang Foom copies an instant or sorcery that targets an artifact or land;
the copy may get a new target. -/
#guard
  let g := addPermanent afterDraw finFangFoom me me
  let g := addPermanent (addPermanent g murmuringVolume opp opp) forest opp opp
  let g := castFra g fireOfOrthanc [.target (.permanent (theirs g "Murmuring Volume").id)]
  let g := passBoth (stackTriggers g)
  let offered := match g.pending with
    | .resolutionChoice _ (.retargetStackObjects ..) => true
    | _ => false
  let g := settle (mustApply g me (.choosePermanents #[(theirs g "Forest").id]))
  offered && counters g "Fin Fang Foom" == 2 &&
    !g.objects.any (fun o => o.isOnBattlefield && (o.name == "Forest" || o.name == "Murmuring Volume") && g.controlledBy o opp)
#guard
  let g := addPermanent (addPermanent afterDraw finFangFoom me me) grizzlyBears opp opp
  let g := stackTriggers (castFra g shock [.target (.permanent (theirs g "Grizzly Bears").id)])
  !g.stack.any (fun e => (g.object! e.objectId).name.startsWith "Fin Fang Foom")

/-! ## Triggered ability resolutions -/

/-- Put triggered ability `idx` of permanent `name` on the stack. -/
def fireTrigger (g : Game) (name : String) (idx : Nat := 0) : Game :=
  let o := namedPermanent g name
  (g.putTriggeredAbilityOnStack me o o.printed.triggeredAbilities[idx]! "test trigger").promptTriggerTargetsIfNeeded

/- Getaway Barrel puts one random revealed creature onto the battlefield and
the other revealed cards on the bottom. The rest of the library stays. -/
#guard
  let g := onlyLib (addPermanent afterDraw getawayBarrel me me) #[grizzlyBears, forest, mountain]
  let n := g.log.size
  let g := passBoth (fireTrigger g "Getaway Barrel")
  onBattlefield g "Grizzly Bears" && inLibrary g "Forest" && inLibrary g "Mountain" &&
    !inLibrary g "Grizzly Bears" &&
    (g.log.extract n g.log.size).any (fun s => mentions s "bottom") &&
    !(g.log.extract n g.log.size).any (fun s => mentions s "shuffles their library")
#guard
  let g := onlyLib (addPermanent afterDraw getawayBarrel me me) #[forest, mountain]
  let g := passBoth (fireTrigger g "Getaway Barrel")
  inLibrary g "Forest" && inLibrary g "Mountain" &&
    g.log.any (fun s => mentions s "No creature card was revealed")
#guard
  let g := onlyLib (addPermanent afterDraw getawayBarrel me me) #[grizzlyBears, hillGiant, forest]
  let g := (fireTrigger g "Getaway Barrel").resolveTop
  let choosing :=
    match g.pending with
    | .resolveRandom (.chooseObject ids) => ids.size == 2
    | _ => false
  let gid := ((g.player me).library.find? (fun id => (g.object! id).name == "Grizzly Bears")).get!
  let g := mustApply g me (.supplyOrder #[gid])
  choosing && onBattlefield g "Grizzly Bears" &&
    match g.pending with
    | .resolveRandom (.orderInto _ (.library _) _) => true
    | _ => false

/- Part in Friendship puts the revealed noncreatures on the bottom at random,
and the creature into the hand when it costs more than the lands you control. -/
#guard
  let g := onlyLib (addPermanent afterDraw partInFriendship me me) #[grizzlyBears, forest]
  let n := g.log.size
  let g := passBoth (fireTrigger g "Part in Friendship")
  inHand g me "Grizzly Bears" && inLibrary g "Forest" &&
    (g.log.extract n g.log.size).any (fun s => mentions s "bottom")

/- Tom Bombadil puts the revealed Saga onto the battlefield and the other
revealed cards on the bottom at random. -/
#guard
  let g := onlyLib (addPermanent afterDraw tomBombadil me me) #[burnBurnTreeAndFern, mountain]
  let n := g.log.size
  let g := passBoth (fireTrigger g "Tom Bombadil")
  onBattlefield g "Burn, Burn, Tree and Fern" && inLibrary g "Mountain" &&
    (g.log.extract n g.log.size).any (fun s => mentions s "bottom")

/- Galadriel's Alliance mode is chosen by the player. Scry 2 then draw
really scries, and the counters are put by the counter action. -/
#guard
  let g := addPermanent afterDraw galadrielLightOfValinor me me
  let sid := (namedPermanent g "Galadriel, Light of Valinor").id
  let g := g.applyTriggeredAbility me .onAnotherCreatureYouControlEntersAlliance (some sid)
  let offered :=
    match g.pending with
    | .resolutionChoice _ (.chooseOption (.mode (.interp ..) available _)) => available == #[0, 1, 2]
    | _ => false
  let g := mustApply g me (.chooseMode 0)
  offered && (g.player me).manaPool.green == 3
#guard
  let g := addPermanent (addPermanent afterDraw galadrielLightOfValinor me me) grizzlyBears me me
  let sid := (namedPermanent g "Galadriel, Light of Valinor").id
  let before := handSize g me
  let g := g.applyTriggeredAbility me .onAnotherCreatureYouControlEntersAlliance (some sid)
  let g := mustApply g me (.chooseMode 2)
  let scried := match g.pending with | .scry _ 2 _ => true | _ => false
  let g := applyIdle g
  scried && handSize g me == before + 1
#guard
  let (g, gollumObj) := afterDraw.allocObject gollumRiddleMaster me (.outside me) none
  let (g, _) := g.putOntoBattlefield gollumObj.id me (summoningSick := false)
  let g := mustApply g me (.chooseMode 0)
  let sid := (namedPermanent g "Gollum, Riddle Master").id
  let g := g.applyTriggeredAbility me .onOpponentCastsChosenParityModes (some sid)
  let g := mustApply g me (.chooseMode 1)
  life g opp == 18 && life g me == 22 &&
    g.log.any (fun s => mentions s "loses 2 life") &&
    g.log.any (fun s => mentions s "gains 2 life")

/- Orcrist creates a Treasure for each creature you control of the chosen type. -/
#guard
  let g := addPermanent (addPermanent afterDraw orcristGoblinCleaver me me) grizzlyBears me me
  let g := addPermanent g llanowarElves me me
  let g := g.applyTriggeredAbility me .onEquippedCombatDamageTreasuresPerChosenType
    (some (idOf g "Orcrist, Goblin-cleaver"))
  let elf :=
    match g.pending with
    | .resolutionChoice _ (.chooseOption (.subtype types ..)) => types.findIdx? (· == CardSubtype.elf)
    | _ => none
  let g := mustApply g me (.chooseMode elf.get!)
  elf.isSome && treasures g me == 1

/- Rhovanion Rampager may sacrifice another creature for +1/+1 counters
equal to its power. Declining does nothing. -/
#guard
  let g := addPermanent (addPermanent afterDraw rhovanionRampager me me) grizzlyBears me me
  let g := g.applyTriggeredAbility me .onAttackMaySacAnotherPlusOneEqualPower
    (some (idOf g "Rhovanion Rampager"))
  let g := mustApply g me .decline
  onBattlefield g "Grizzly Bears" && counters g "Rhovanion Rampager" == 0
#guard
  let g := addPermanent (addPermanent afterDraw rhovanionRampager me me) grizzlyBears me me
  let g := g.applyTriggeredAbility me .onAttackMaySacAnotherPlusOneEqualPower
    (some (idOf g "Rhovanion Rampager"))
  let g := mustApply g me (.choosePermanents #[idOf g "Grizzly Bears"])
  !onBattlefield g "Grizzly Bears" && counters g "Rhovanion Rampager" == 2

/- The Sackville-Bagginses may sacrifice another creature or artifact to
draw and create a Treasure. -/
#guard
  let before := handSize (addPermanent afterDraw theSackvilleBagginses me me) me
  let g := addPermanent (addPermanent afterDraw theSackvilleBagginses me me) grizzlyBears me me
  let g := g.applyTriggeredAbility me .onEnterMaySacDrawTreasure
    (some (idOf g "The Sackville-Bagginses"))
  let g := mustApply g me (.choosePermanents #[idOf g "Grizzly Bears"])
  !onBattlefield g "Grizzly Bears" && treasures g me == 1 && handSize g me == before + 1

/- Silvan Reveler puts a discarded land onto the battlefield tapped, and
its graveyard ability asks to pay {1}{G}{U}. -/
#guard
  let g := addPermanent afterDraw silvanReveler me me
  let g := emptyHand g me
  let g := onlyLib g #[forest]
  let g := g.applyTriggeredAbility me .onEnterLootLandEntersTapped
    (some (idOf g "Silvan Reveler"))
  let fid := (g.player me).hand.back!
  let g := mustApply g me (.discard fid)
  onBattlefield g "Forest" && (namedPermanent g "Forest").status.tapped
#guard
  let g := addPermanent afterDraw silvanReveler me me
  let g := emptyHand g me
  let g := onlyLib g #[lightningBolt]
  let g := g.applyTriggeredAbility me .onEnterLootLandEntersTapped
    (some (idOf g "Silvan Reveler"))
  let bolt := (g.player me).hand.back!
  let g := mustApply g me (.discard bolt)
  !onBattlefield g "Lightning Bolt" && inGraveyard g me "Lightning Bolt"
#guard
  let g := addToGraveyard afterDraw silvanReveler me
  let id := (graveyardObj g me "Silvan Reveler").id
  let g := withMana (withMana g me .green 2) me .blue 1
  let g := g.applyTriggeredAbility me .onLandYouControlEntersPayReturnFromGy (some id)
  let g := mustApply g me .accept
  inHand g me "Silvan Reveler"

/- Beorn the Fierce puts a trample counter on the chosen creature and makes
it a Bear. Three Bears, counting that one, draw two cards. Choosing nothing
with fewer than three Bears draws nothing. -/
#guard
  let g := addPermanent afterDraw beornTheFierce me me
  let g := addPermanent (addPermanent g grizzlyBears me me) llanowarElves me me
  let before := handSize g me
  let g := g.applyTriggeredAbility me .onYourBeginCombatTrampleCounterBecomeBear
    (some (idOf g "Beorn the Fierce")) #[.permanent (idOf g "Llanowar Elves")]
  let elf := namedPermanent g "Llanowar Elves"
  g.hasSubtype elf .bear && elf.status.trampleCounters == 1 &&
    handSize g me == before + 2
#guard
  let g := addPermanent afterDraw beornTheFierce me me
  let before := handSize g me
  let g := g.applyTriggeredAbility me .onYourBeginCombatTrampleCounterBecomeBear
    (some (idOf g "Beorn the Fierce"))
  handSize g me == before &&
    (namedPermanent g "Beorn the Fierce").status.trampleCounters == 0

/- Teyo grants hexproof, then a +1/+1 counter on a creature or a loyalty
counter on a planeswalker. -/
#guard
  let g := addPermanent (addPermanent afterDraw teyoLightshieldExpert me me) grizzlyBears me me
  let ab : TriggeredAbility :=
    TriggeredAbility.mkTrigger .thisEnters (Effect.triggerGrantThenCounterByType #[Keyword.hexproof])
  let g := g.applyTriggeredAbility me ab (some (idOf g "Teyo, Lightshield Expert"))
    #[.permanent (idOf g "Grizzly Bears")]
  let bears := namedPermanent g "Grizzly Bears"
  g.hasHexproof bears && counters g "Grizzly Bears" == 1 &&
    bears.status.loyaltyCounters == 0
#guard
  let g := addPermanent (addPermanent afterDraw teyoLightshieldExpert me me) ajaniResolute me me
  let before := loyaltyOf g "Ajani Resolute"
  let ab : TriggeredAbility :=
    TriggeredAbility.mkTrigger .thisEnters (Effect.triggerGrantThenCounterByType #[Keyword.hexproof])
  let g := g.applyTriggeredAbility me ab (some (idOf g "Teyo, Lightshield Expert"))
    #[.permanent (idOf g "Ajani Resolute")]
  let ajani := namedPermanent g "Ajani Resolute"
  g.hasHexproof ajani && counters g "Ajani Resolute" == 0 &&
    loyaltyOf g "Ajani Resolute" == before + 1

/- Sting's enters ability counts a target opponent's creatures and attaches
to a creature you choose. -/
#guard
  let g := addPermanent (addPermanent afterDraw stingBilboSSword me me) grizzlyBears opp opp
  let g := addPermanent (addPermanent g grayOgre opp opp) llanowarElves me me
  let src := namedPermanent g "Sting, Bilbo's Sword"
  let g := (g.putTriggeredAbilityOnStack me src src.printed.triggeredAbilities[0]! "enters").promptTriggerTargetsIfNeeded
  let g := mustApply g me (.target (.player opp))
  let g := passBoth (mustApply g me (.target (.permanent (idOf g "Llanowar Elves"))))
  (namedPermanent g "Sting, Bilbo's Sword").status.hone == 2 &&
    (namedPermanent g "Sting, Bilbo's Sword").attachedTo == some (idOf g "Llanowar Elves")

/- Thorin attaches only the chosen Equipment, then the creature's damage
is a reflexive ability. -/
#guard
  let g := addPermanent (addPermanent afterDraw thorinMountainKing me me) huntersAxe me me
  let g := addPermanent (addPermanent g grizzlyBears me me) hillGiant opp opp
  let giant := idOf g "Hill Giant"
  let g := g.applyTriggeredAbility me .onEnterAttachEquipmentThenFight
    (some (idOf g "Thorin, Mountain-king")) #[.permanent (idOf g "Grizzly Bears")]
  let g := mustApply g me (.choosePermanents #[idOf g "Hunter's Axe"])
  let g := passBoth (mustApply g me (.target (.permanent giant)))
  (namedPermanent g "Hunter's Axe").attachedTo == some (idOf g "Grizzly Bears") &&
    (inGraveyard g opp "Hill Giant" ||
      (g.findObject? giant).any (fun o => o.status.damage > 0))

/- Dawn of a New Age is sacrificed and you gain 4 life when its last hope
counter is removed. -/
#guard
  let g := enterPermanent (addPermanent afterDraw grizzlyBears me me) dawnOfANewAge me
  let lifeBefore := life g me
  let g := g.applyTriggeredAbility me .onYourEndStepRemoveHopeDrawSac
    (some (idOf g "Dawn of a New Age"))
  !onBattlefield g "Dawn of a New Age" && life g me == lifeBefore + 4

/-- Three seats. Witch-king attacks Liliana, who is not the seat opponent. -/
def witchKingAttacksLiliana : Game :=
  let liliana : Player := { id := ⟨2⟩, name := "Liliana" }
  let g := afterDraw.change (.addPlayer liliana)
  let g := addPermanent g witchKingBringerOfRuin ⟨0⟩ ⟨0⟩
  let g := addPermanent g grizzlyBears ⟨1⟩ ⟨1⟩
  let g := addPermanent g grayOgre ⟨2⟩ ⟨2⟩
  let wk := namedPermanent g "Witch-king, Bringer of Ruin"
  let g := g.markAttacking wk.id (some (.player ⟨2⟩))
  g.applyTriggeredAbility ⟨0⟩ .onAttackDefenderSacsLeastPower (some wk.id)

/- Witch-king, Bringer of Ruin makes the player it is attacking sacrifice,
even when that player is not the seat opponent. -/
#guard
  !witchKingAttacksLiliana.battlefield.any (fun o => o.name == "Gray Ogre") &&
    witchKingAttacksLiliana.battlefield.any (fun o => o.name == "Grizzly Bears") &&
    witchKingAttacksLiliana.pending == .none &&
    witchKingAttacksLiliana.log.any (fun s => mentions s "Liliana sacrifices Gray Ogre")

/- Gríma asks before casting. Declining puts every exiled card on the bottom;
accepting casts the instant and bottoms only the cards that weren't cast. -/
#guard
  let g := addPermanent afterDraw grimaSarumanSFootman me me
  let g := addToLibraryTop (addToLibraryTop g lightningBolt opp) mountain opp
  let g := g.noteCombatDamageTo opp (g.snapshot (namedPermanent g "Gríma, Saruman's Footman"))
  let g := g.applyTriggeredAbility me .onCombatDamageImpulseInstantSorcery
    (some (idOf g "Gríma, Saruman's Footman"))
  let offered :=
    match g.pending with
    | .resolutionChoice p (.castDuringResolution { cleanup := .bottomExiledRandom v _, .. }) => p == me && v == opp
    | _ => false
  let g := mustApply g me .decline
  offered &&
    (g.player opp).library.any (fun id => (g.object! id).name == "Lightning Bolt") &&
    (g.player opp).library.any (fun id => (g.object! id).name == "Mountain") &&
    !inExile g "Lightning Bolt" && !inExile g "Mountain" &&
    !g.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack) &&
    g.log.any (fun s => mentions s "face up")
#guard
  let g := addPermanent afterDraw grimaSarumanSFootman me me
  let g := addToLibraryTop (addToLibraryTop g lightningBolt opp) mountain opp
  let g := g.noteCombatDamageTo opp (g.snapshot (namedPermanent g "Gríma, Saruman's Footman"))
  let g := g.applyTriggeredAbility me .onCombatDamageImpulseInstantSorcery
    (some (idOf g "Gríma, Saruman's Footman"))
  let g := mustApply g me .accept
  let midProposalOk :=
    g.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack) &&
      g.log.any (fun s => mentions s "as the ability resolves") &&
      inExile g "Mountain" &&
      (match g.pending with | .chooseTargets _ => true | _ => false)
  let g := mustApply g me (.target (.player opp))
  midProposalOk &&
    g.objects.any (fun o => o.name == "Lightning Bolt" && o.zone == .stack) &&
    (g.object! (g.player opp).library[0]!).name == "Mountain" &&
    !inExile g "Mountain" &&
    g.pending == .none

/- Palantír scries, then the targeted opponent chooses the draw. Declining
mills and loses life equal to the milled cards' mana values. -/
#guard
  let g := onlyLib (addPermanent afterDraw palantirOfOrthanc me me) #[mountain, lightningBolt]
  let g := g.applyTriggeredAbility me .onYourEndStepPalantir
    (some (idOf g "Palantír of Orthanc")) #[.player opp]
  let scried := match g.pending with | .scry _ 2 _ => true | _ => false
  let g := applyIdle g
  let choosing :=
    match g.pending with
    | .resolutionChoice p (.chooseBool _ none 1 .decline (.interp ..) _ { subjectPlayer? := some c, .. }) => p == opp && c == me
    | _ => false
  let g := mustApply g opp .decline
  scried && choosing &&
    (namedPermanent g "Palantír of Orthanc").status.influence == 1 &&
    inGraveyard g me "Lightning Bolt" && life g opp == 19
#guard
  let g := onlyLib (addPermanent afterDraw palantirOfOrthanc me me) #[mountain, lightningBolt]
  let before := handSize g me
  let g := g.applyTriggeredAbility me .onYourEndStepPalantir
    (some (idOf g "Palantír of Orthanc")) #[.player opp]
  let g := applyIdle g
  let g := mustApply g opp .accept
  handSize g me == before + 1 && inHand g me "Lightning Bolt" &&
    life g opp == 20 && !inGraveyard g me "Lightning Bolt"
#guard
  let g := onlyLib (addPermanent afterDraw palantirOfOrthanc me me) #[]
  let g := g.applyTriggeredAbility me .onYourEndStepPalantir
    (some (idOf g "Palantír of Orthanc")) #[.player opp]
  match g.pending with
  | .resolutionChoice p (.chooseBool _ none 1 .decline (.interp ..) _ { subjectPlayer? := some c, .. }) =>
    p == opp && c == me &&
      (namedPermanent g "Palantír of Orthanc").status.influence == 1
  | _ => false


end Mtg.Engine.CatalogModelTestsB
