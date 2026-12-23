import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common

/-! ## Consolidated from `CatalogModelTestsA.lean` -/

section
/-!
# Catalog cards: abilities that used to have no effect (Part A)

Game-state checks for abilities of HOB, HOC, and MSH cards (ETB, cast, combat,
tapping, leaving/draw/discard, Crew, modal spells, activation costs, and mana abilities).
-/

namespace Mtg.Engine.CatalogModelTestsA

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

def creatureTokens (g : Game) (p : PlayerId) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.isCreature o && o.printed.isToken)).size

def treasures (g : Game) (p : PlayerId) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.hasSubtype o .treasure)).size

/-! ## “This or another [subtype] you control enters” -/

/- Fíli the Pathfinder makes a Dwarf for a nontoken Dwarf, not for other
permanents. -/
#guard
  let g := addPermanent afterDraw filiThePathfinder me me
  let g := settle (enterPermanent g grizzlyBears me)
  creatureTokens g me == 0
#guard
  let g := addPermanent afterDraw filiThePathfinder me me
  let g := settle (enterPermanent g bofurReliableGuardian me)
  creatureTokens g me == 1

/- Thorin, King of Durin's Folk makes a Treasure for himself and other
Dwarves only. -/
#guard
  let g := settle (enterPermanent afterDraw thorinKingOfDurinsFolk me)
  let one := treasures g me == 1
  let g := settle (enterPermanent g grizzlyBears me)
  let g := settle (enterPermanent g bofurReliableGuardian me)
  one && treasures g me == 2

/- Kíli the Resourceful draws for another Dwarf or an Equipment. -/
#guard
  let g := addPermanent afterDraw kiliTheResourceful me me
  let before := handSize g me
  let g := settle (enterPermanent g grizzlyBears me)
  let none_ := handSize g me == before
  let g := settle (enterPermanent g dunedainBlade me)
  none_ && handSize g me == before + 1

/-! ## Cast triggers -/

/- Necklace of Girion: casting a green spell puts a +1/+1 counter on target
creature you control. -/
#guard
  let g := addPermanent (addPermanent afterDraw necklaceOfGirion me me) grizzlyBears me me
  let g := settle (castFra g giantGrowth [tgt g "Grizzly Bears"])
  counters g "Grizzly Bears" == 1

/- Smaug, Wicked Worm: a spell paid with Treasure mana draws a card and loses
1 life. -/
#guard
  let g := addPermanent afterDraw smaugWickedWorm me me
  let g := g.createKindTokens me .treasure 1
  let g := mustApply g me (.tapForMana (namedPermanent g "Treasure").id (.colored .red))
  let before := handSize g me
  let g := addToHand g shock me
  let g := mustApply g me (.cast (handObj g me "Shock").id)
  let g := mustApply g me (.target (.player opp))
  let g := settle (mustApply g me .pay)
  handSize g me == before + 1 && life g me == 19 && life g opp == 18
/- Without Treasure mana, nothing happens. -/
#guard
  let g := addPermanent afterDraw smaugWickedWorm me me
  let g := settle (castFra g shock [.target (.player opp)])
  life g me == 20

/- Baron Helmut Zemo connives when you cast a black spell from your hand. -/
#guard
  let g := addPermanent afterDraw baronHelmutZemo me me
  let before := (g.player me).graveyard.size
  let g := settle (castFra g nightsWhisper)
  (g.player me).graveyard.size ≥ before + 2

/-! ## Combat, upkeep, and tapping -/

/- Bolg, Erebor's Reckoning: at the beginning of each combat, other Goblins and
Orcs you control get +2/+2 and opponents' creatures shrink by one. Bolg
himself and a non-Goblin you control are unchanged. An opposing Goblin
shrinks rather than growing. -/
#guard
  let g := addPermanent (addPermanent withBears bolgEreborsReckoning me me) bolgsCompany me me
  let g := addPermanent (addPermanent g hillGiant me me) frontPorchSentries opp opp
  let g := settle (passBoth (skipTo g .beginningOfCombat 80))
  power g "Bolg's Company" == 4 && toughness g "Bolg's Company" == 4 &&
    power g "Grizzly Bears" == 1 && toughness g "Grizzly Bears" == 1 &&
    power g "Bolg, Erebor's Reckoning" == 6 &&
    toughness g "Bolg, Erebor's Reckoning" == 6 &&
    power g "Hill Giant" == 3 && toughness g "Hill Giant" == 3 &&
    power g "Front Porch Sentries" == 1 && toughness g "Front Porch Sentries" == 1

/- Rewrite History: tapping creatures loots and adds a plan counter. -/
#guard
  let g := addPermanent (addPermanent afterDraw rewriteHistory me me) grizzlyBears me me
  let g := g.becomeTapped (namedPermanent g "Grizzly Bears")
  let g := settle g
  (namedPermanent g "Rewrite History").status.plan == 1

/- Super Intelligence: the enchanted creature's controller draws at their
upkeep. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears me me) superIntelligence me me
  let g := equip g "Super Intelligence" "Grizzly Bears"
  let g := skipTo (skipTo g .end 300) .upkeep 300
  let g := skipTo (skipTo (applyIdle g) .end 300) .upkeep 300
  let before := handSize g me
  let g := settle g
  g.activePlayer == me && handSize g me == before + 1

/- Super-Soldier Serum attaches your Equipment when the creature attacks. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears me me) superSoldierSerum me me
  let g := addPermanent g dunedainBlade me me
  let g := equip g "Super-Soldier Serum" "Grizzly Bears"
  let g := passBoth (skipTo g .beginningOfCombat 80)
  let g := mustApply g me (.declareAttackers #[(namedPermanent g "Grizzly Bears").id])
  let g := stackTriggers g
  let g := mustApply g me (.targets #[perm g "Dúnedain Blade"])
  let g := settle g
  (namedPermanent g "Dúnedain Blade").attachedTo == some (namedPermanent g "Grizzly Bears").id

/- The Thing, Ben Grimm gets two counters when Heroes you control deal damage
to a player. -/
#guard
  let g := addPermanent (addPermanent afterDraw theThingBenGrimm me me) braveBrawler me me
  let g := attackThen g #["Brave Brawler"]
  counters g "The Thing, Ben Grimm" == 2

/-! ## Leaving the battlefield, drawing, and discarding -/

/- Thunderbolts Conspiracy returns a dying Villain with a finality counter as
a Hero. -/
#guard
  let g := addPermanent (addPermanent afterDraw thunderboltsConspiracy me me) aerialDoombot me me
  let g := settle (g.sacrificeToGraveyard (namedPermanent g "Aerial Doombot") "sacrificed")
  let bot := namedPermanent g "Aerial Doombot"
  bot.status.finality == 1 && g.hasSubtype bot .hero

/- Justice, Vance Astrovik gets a counter when another nonland permanent you
control returns to hand. -/
#guard
  let g := addPermanent (addPermanent afterDraw justiceVanceAstrovik me me) grizzlyBears me me
  let g := settle (g.returnToHand (namedPermanent g "Grizzly Bears").id me)
  counters g "Justice, Vance Astrovik" == 1

/- King T'Challa: when any player draws their second card each turn, you draw. -/
#guard
  let g := addPermanent afterDraw kingTChalla me me
  let before := handSize g me
  let g := settle (g.draw opp 2)
  handSize g me == before + 1

/- Moonstone, Harsh Mistress may exile a discarded card. Accepting exiles it
and lets you play it; the idle answer declines. -/
#guard
  let g := addPermanent (addToHand afterDraw shock me) moonstoneHarshMistress me me
  let g := g.discardFromHand me (handObj g me "Shock").id
  let g := g.receivePriority me
  let g := applyIdle (applyIdle g)
  match g.pending with
  | .resolutionChoice _ (.chooseBool _ none 1 .decline (.interp ..) _ _) =>
    let declined := settle g
    let accepted := mustApply g me .accept
    inGraveyard declined me "Shock" && !inExile declined "Shock" &&
      inExile accepted "Shock" &&
      accepted.canCast me
        ((accepted.objects.find? (fun o => o.zone == .exile && o.name == "Shock")).get!)
  | _ => false

/-! ## Crew -/

/- Dependable Quinjet (Crew 4) becomes an artifact creature after tapping
creatures with total power 4 or more; not enough power can't crew it. -/
#guard
  let g := addPermanent (addPermanent afterDraw dependableQuinjet me me) grizzlyBears me me
  let quinjet := namedPermanent g "Dependable Quinjet"
  !g.isCreature quinjet && activationRejected g quinjet "Crew"
#guard
  let g := addPermanent afterDraw dependableQuinjet me me
  let g := addPermanent (addPermanent g grizzlyBears me me) grayOgre me me
  let quinjet := namedPermanent g "Dependable Quinjet"
  let g := mustApply g me (.activate quinjet.id (abIdx g quinjet "Crew"))
  let g := mustApply g me (.choosePermanents #[(namedPermanent g "Grizzly Bears").id,
    (namedPermanent g "Gray Ogre").id])
  let g := resolved g
  let quinjet := namedPermanent g "Dependable Quinjet"
  g.isCreature quinjet && g.power quinjet == 3 && (namedPermanent g "Gray Ogre").status.tapped &&
    g.canAttack quinjet

/-! ## Modal spells with more than one mode -/

/- Pinecone Strike (choose one or both): 3 damage to a creature and destroy an
artifact token, each with its own target. -/
#guard
  let g := withGiant.createKindTokens opp .treasure 1
  let g := resolved (castFra g pineconeStrike
    [.chooseMode 0, .chooseMode 1, tgt g "Hill Giant", tgt g "Treasure"])
  inExile g "Hill Giant" && treasures g opp == 0
/- Choosing just one mode still works; declining stops after the first mode,
and a mode with no legal target isn't offered. -/
#guard
  let g := withGiant.createKindTokens opp .treasure 1
  let g := resolved (castFra g pineconeStrike [.chooseMode 0, .decline, tgt g "Hill Giant"])
  inExile g "Hill Giant" && treasures g opp == 1
#guard
  let g := resolved (castFra withGiant pineconeStrike [.chooseMode 0, tgt withGiant "Hill Giant"])
  inExile g "Hill Giant"

/- Flame of Anor: two modes only while you control a Wizard. -/
#guard
  let g := addPermanent withGiant gandalfSparkStarter me me
  let before := handSize g me
  let g := resolved (castFra g flameOfAnor
    [.chooseMode 0, .chooseMode 2, .target (.player me), tgt g "Hill Giant"])
  !onBattlefield g "Hill Giant" && handSize g me == before + 2
#guard
  let g := everyColor (addToHand withGiant flameOfAnor me) me
  let g := mustApply g me (.cast (handObj g me "Flame of Anor").id)
  let g := mustApply g me (.chooseMode 2)
  match g.pending with
  | .chooseTargets _ => true
  | _ => false

/- Murdock's Crusade: paying teamwork chooses both modes. -/
#guard
  let g := addPermanent (addPermanent afterDraw hillGiant me me) grizzlyBears me me
  let g := addPermanent (addPermanent g crawWurm opp opp) wayOfTheWildspeaker opp opp
  let g := everyColor (addToHand g murdockSCrusade me) me
  let g := mustApply g me (.cast (handObj g me "Murdock's Crusade").id)
  let g := mustApply g me (.chooseMode 0)
  let g := mustApply g me (.announceTeamwork true)
  let g := mustApply g me (.choosePermanents #[(namedPermanent g "Hill Giant").id,
    (namedPermanent g "Grizzly Bears").id])
  let g := mustApply g me (tgt g "Craw Wurm")
  let g := mustApply g me (tgt g "Way of the Wildspeaker")
  let g := resolved (mustApply g me .pay)
  inExile g "Craw Wurm" && inExile g "Way of the Wildspeaker"

/-! ## Activation costs paid with chosen objects (CR 601.2h / 602.2b) -/

def pick (g : Game) (ids : Array ObjectId) : Game := mustApply g me (.choosePermanents ids)

def pickRejected (g : Game) (ids : Array ObjectId) : Bool :=
  match g.apply me (.choosePermanents ids) with
  | .error _ => true
  | .ok _ => false

def choosingCost (g : Game) : Bool :=
  match g.pending with
  | .resolutionChoice q (.payProposalCost _ (.costPicks ..)) => q == me
  | _ => false

def idOf (g : Game) (name : String) : ObjectId := (namedPermanent g name).id

def choosingPick (g : Game) : Bool :=
  match g.pending with
  | .resolutionChoice q (.chooseObjects { action := .payPickThen .., .. }) => q == me
  | _ => false

/- Kingpin's Enforcers: the player chooses the artifact or creature to
sacrifice. -/
def enforcersBoard : Game :=
  let g := addPermanent (addPermanent afterDraw kingpinSEnforcers me me) grizzlyBears me me
  addPermanent g murmuringVolume me me
#guard
  let g := activateNamed enforcersBoard "Kingpin's Enforcers" "Draw"
  let before := handSize g me
  let g := resolved (pick g #[idOf g "Grizzly Bears"])
  choosingCost (activateNamed enforcersBoard "Kingpin's Enforcers" "Draw") &&
    !onBattlefield g "Grizzly Bears" && onBattlefield g "Murmuring Volume" &&
    handSize g me == before + 1
/- A land can't pay it, voluntary declining is rejected once mana has been paid
while a legal sacrifice exists (CR 602.2b), and if no legal sacrifice remains
declining reverses the unpayable activation and returns the mana (CR 734.1). -/
#guard
  let g := addPermanent enforcersBoard forest me me
  let g := activateNamed g "Kingpin's Enforcers" "Draw"
  let pool := (g.player me).manaPool.total
  let gNoSac :=
    #["Kingpin's Enforcers", "Grizzly Bears", "Murmuring Volume"].foldl
      (fun acc nm => (acc.move (idOf acc nm) .exile none).1) g
  let undone := mustApply gNoSac me .decline
  pickRejected g #[idOf g "Forest"] && !(g.apply me .decline).isOk && g.stack.size == 1 &&
    undone.stack.isEmpty && (undone.player me).manaPool.total == pool + 3 &&
    undone.pending == .none && onBattlefield undone "Grizzly Bears"

/- Bullseye, Death Dealer: discard a nonland card instead of sacrificing an
artifact. A land card can't be discarded for it. -/
#guard
  let g := addPermanent (addPermanent afterDraw bullseyeDeathDealer me me) murmuringVolume me me
  let g := addToHand (addToHand g shock me) forest me
  let g := activateNamed g "Bullseye, Death Dealer" "2 damage" [.target (.player opp)]
  let forestId := (handObj g me "Forest").id
  let g' := resolved (pick g #[(handObj g me "Shock").id])
  pickRejected g #[forestId] && life g' opp == 18 && inGraveyard g' me "Shock" &&
    onBattlefield g' "Murmuring Volume"

/- The Astonishing Ant-Man removes the chosen number of +1/+1 counters and
creates that many Insects. -/
#guard
  let g := plusOnes (addPermanent afterDraw theAstonishingAntMan me me) "The Astonishing Ant-Man" 3
  let g := resolved (activateNamed g "The Astonishing Ant-Man" "Insect" [.chooseX 2])
  creatureTokens g me == 2 && counters g "The Astonishing Ant-Man" == 1
#guard
  let g := plusOnes (addPermanent afterDraw theAstonishingAntMan me me) "The Astonishing Ant-Man" 3
  activationRejected g (namedPermanent g "The Astonishing Ant-Man") "Insect" [.chooseX 4]

/- Jessica Jones, Private Eye gets a stun counter as the cost is paid. -/
#guard
  let g := addPermanent afterDraw jessicaJonesPrivateEye me me
  let g := activateNamed g "Jessica Jones, Private Eye" "Exile the top"
  (namedPermanent g "Jessica Jones, Private Eye").status.stun == 1 && g.stack.size == 1

/- Ronin, Shadow Stalker sacrifices an Equipment attached to it, not another
Equipment. -/
def roninBoard : Game :=
  let g := addPermanent (addPermanent afterDraw roninShadowStalker me me) dunedainBlade me me
  let g := equip g "Dúnedain Blade" "Ronin, Shadow Stalker"
  addPermanent (addPermanent g huntersAxe me me) grizzlyBears opp opp
#guard
  let g := activateNamed roninBoard "Ronin, Shadow Stalker" "Target creature gets" [tgt roninBoard "Grizzly Bears"]
  let g' := resolved (pick g #[idOf g "Dúnedain Blade"])
  pickRejected g #[idOf g "Hunter's Axe"] && !onBattlefield g' "Grizzly Bears" &&
    !onBattlefield g' "Dúnedain Blade" && onBattlefield g' "Hunter's Axe"
#guard
  let g := addPermanent (addPermanent afterDraw roninShadowStalker me me) huntersAxe me me
  let g := addPermanent g grizzlyBears opp opp
  activationRejected g (namedPermanent g "Ronin, Shadow Stalker") "Target creature gets"

/- The Shire taps the chosen untapped creature. -/
#guard
  let g := addPermanent (addPermanent (addPermanent afterDraw theShire me me) grizzlyBears me me) hillGiant me me
  let g := activateNamed g "The Shire" "Food"
  let g := resolved (pick g #[idOf g "Hill Giant"])
  (namedPermanent g "Hill Giant").status.tapped && !(namedPermanent g "Grizzly Bears").status.tapped &&
    (g.permanentsOf me).any (fun o => g.hasSubtype o .food)

/- Tom, Bert, and William sacrifice another creature (not themselves) and draw
cards equal to its power, then discard a card. -/
#guard
  let g := addPermanent (addPermanent afterDraw tomBertAndWilliam me me) hillGiant me me
  let g := addPermanent g grizzlyBears me me
  let g := activateNamed g "Tom, Bert, and William" "Draw cards"
  let before := handSize g me
  let g' := resolved (pick g #[idOf g "Hill Giant"])
  pickRejected g #[idOf g "Tom, Bert, and William"] && !onBattlefield g' "Hill Giant" &&
    onBattlefield g' "Grizzly Bears" && handSize g' me == before + 3 - 1

/- Misty Knight, Hero for Hire discards the chosen card. -/
#guard
  let g := addPermanent afterDraw mistyKnightHeroForHire me me
  let g := addToHand (addToHand g shock me) giantGrowth me
  let g := activateNamed g "Misty Knight, Hero for Hire" "Draw a card"
  let g := resolved (pick g #[(handObj g me "Giant Growth").id])
  inGraveyard g me "Giant Growth" && inHand g me "Shock"

/- Key to the Side-Door discards a legendary card with the same name as a
legendary permanent you control. -/
#guard
  let g := addPermanent (addPermanent afterDraw keyToTheSideDoor me me) mistyKnightHeroForHire me me
  let g := addToHand (addToHand g mistyKnightHeroForHire me) roninShadowStalker me
  let g := activateNamed g "Key to the Side-Door" "Draw 2"
  let before := handSize g me
  let g' := resolved (pick g #[(handObj g me "Misty Knight, Hero for Hire").id])
  pickRejected g #[(handObj g me "Ronin, Shadow Stalker").id] &&
    inGraveyard g' me "Misty Knight, Hero for Hire" && handSize g' me == before + 1

/-- Mana `p` spends activating ability `idx` of `id` with `steps`. -/
def manaSpent (g : Game) (id : ObjectId) (idx : Nat) (steps : List Action) : Nat :=
  let g := everyColor g me 6
  let before := (g.player me).manaPool.total
  let g := mustApply g me (.activate id idx)
  let g := steps.foldl (fun g a => mustApply g me a) g
  let g := match g.pending with
    | .activateManaAbilities _ => mustApply g me .pay
    | _ => g
  before - (g.player me).manaPool.total

/- Raft Security Officer costs {1} less if it targets a creature with power 3
or less. -/
#guard
  let g := addPermanent (addPermanent afterDraw raftSecurityOfficer me me) grizzlyBears opp opp
  let g := addPermanent g crawWurm opp opp
  let o := namedPermanent g "Raft Security Officer"
  manaSpent g o.id 0 [tgt g "Grizzly Bears"] == 1 && manaSpent g o.id 0 [tgt g "Craw Wurm"] == 2

/- Minas Tirith: two creatures attacked this turn, even after combat ends. -/
#guard
  let g := addPermanent (addPermanent afterDraw minasTirith me me) grizzlyBears me me
  let g := addPermanent g hillGiant me me
  let g := attackThen g #["Grizzly Bears", "Hill Giant"]
  let before := handSize g me
  handSize (resolved (activateNamed g "Minas Tirith" "Draw a card")) me == before + 1
#guard
  let g := addPermanent (addPermanent afterDraw minasTirith me me) grizzlyBears me me
  let g := addPermanent g hillGiant me me
  let g := attackThen g #["Grizzly Bears"]
  activationRejected g (namedPermanent g "Minas Tirith") "Draw a card"

/- Dwarven Mauler: equip abilities targeting it cost {2} less. -/
#guard
  let g := addPermanent (addPermanent afterDraw dwarvenMauler me me) grizzlyBears me me
  let g := addPermanent g huntersAxe me me
  let axe := namedPermanent g "Hunter's Axe"
  manaSpent g axe.id (abIdx g axe "Attach") [tgt g "Dwarven Mauler"] == 0 &&
    manaSpent g axe.id (abIdx g axe "Attach") [tgt g "Grizzly Bears"] == 2

/- Kíli the Resourceful: with an enduring story, the first equip ability each
turn costs {0}; the next one costs its equip cost. -/
#guard
  let g := addPermanent (addPermanent afterDraw kiliTheResourceful me me) grizzlyBears me me
  let g := addPermanent (addPermanent g huntersAxe me me) huntersAxe me me
  let g := g.record (GameEvent.gainedDesignation g.turnNumber me .enduringStory
    (cause := some (.gameRule .staticAbility)))
  let axes := ((g.permanentsOf me).filter (·.name == "Hunter's Axe")).map (·.id)
  let idx := abIdx g (g.object! axes[0]!) "Attach"
  let first := manaSpent g axes[0]! idx [.chooseMode 0, tgt g "Grizzly Bears"]
  let firstPaid := manaSpent g axes[0]! idx [.chooseMode 1, tgt g "Grizzly Bears"]
  let g := resolved (activateId g axes[0]! idx [.chooseMode 0, tgt g "Grizzly Bears"])
  let second := manaSpent g axes[1]! idx [tgt g "Grizzly Bears"]
  first == 0 && firstPaid == 2 && second == 2
#guard
  let g := addPermanent (addPermanent afterDraw kiliTheResourceful me me) grizzlyBears me me
  let g := addPermanent g huntersAxe me me
  let axe := namedPermanent g "Hunter's Axe"
  manaSpent g axe.id (abIdx g axe "Attach") [tgt g "Grizzly Bears"] == 2

/- Allure of Power (My Precious's Adventure) sacrifices a creature as an
additional cost; an artifact can't pay it. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears me me) murmuringVolume me me
  let g := everyColor (addToHand g myPrecious me) me
  let before := handSize g me
  let g := mustApply g me (.castAdventure (handObj g me "My Precious").id)
  let g := mustApply g me .pay
  let rejected :=
    match g.apply me (.sacrifice (idOf g "Murmuring Volume")) with
    | .error _ => true
    | .ok _ => false
  let g := resolved (mustApply g me (.sacrifice (idOf g "Grizzly Bears")))
  rejected && !onBattlefield g "Grizzly Bears" && onBattlefield g "Murmuring Volume" &&
    handSize g me == before - 1 + 2
#guard
  let g := addPermanent afterDraw murmuringVolume me me
  let g := everyColor (addToHand g myPrecious me) me
  match g.apply me (.castAdventure (handObj g me "My Precious").id) with
  | .error _ => true
  | .ok _ => false

/- Bullseye, Death Dealer: when it enters, you may discard a nonland card;
when you do, it deals 2 damage to any target. Declining deals no damage. -/
#guard
  let g := addToHand (addToHand afterDraw shock me) forest me
  let g := stackTriggers (enterPermanent g bullseyeDeathDealer me)
  let g := resolveTop g
  let offered := choosingPick g
  let g := mustApply g me (.choosePermanents #[(handObj g me "Shock").id])
  let g := mustApply (stackTriggers g) me (.target (.player opp))
  let g := settle g
  offered && life g opp == 18 && inGraveyard g me "Shock" && inHand g me "Forest"
#guard
  let g := addToHand afterDraw shock me
  let g := resolveTop (stackTriggers (enterPermanent g bullseyeDeathDealer me))
  let g := settle (mustApply g me .decline)
  life g opp == 20 && inHand g me "Shock"

/-! ## Mana abilities (CR 605) -/

def pool (g : Game) : ManaPool := (g.player me).manaPool

def manaIdx (g : Game) (name : String) (pred : Game.ManaAbilityDef → Bool) : Nat :=
  let defs := g.manaAbilityDefs (namedPermanent g name)
  ((List.range defs.size).find? (fun i => pred defs[i]!)).getD 0

def tapFor (g : Game) (name : String) (m : ManaType) : Game :=
  mustApply g me (.tapForMana (idOf g name) m)

def manaRejected (g : Game) (a : Action) : Bool :=
  match g.apply me a with
  | .error _ => true
  | .ok _ => false

/- Arc Reactor adds {C}{C}{C} immediately, without using the stack. -/
#guard
  let g := tapFor (addPermanent afterDraw arcReactor me me) "Arc Reactor" .colorless
  (pool g).colorless == 3 && g.stack.isEmpty

/- Bolg's Company sacrifices the chosen other Goblin and adds {B}{R}. -/
#guard
  let g := addPermanent (addPermanent afterDraw bolgsCompany me me) bolgsCompany me me
  let ids := ((g.permanentsOf me).filter (·.name == "Bolg's Company")).map (·.id)
  let o := g.object! ids[0]!
  let i := manaIdx g "Bolg's Company" (!·.picks.isEmpty)
  let g' := mustApply g me (.activateManaAbility o.id i #[.colored .black, .colored .red] #[ids[1]!])
  (pool g').black == 1 && (pool g').red == 1 && g'.stack.isEmpty &&
    (g'.object! o.id).status.tapped && !(g'.findObject? ids[1]!).any (·.isOnBattlefield) &&
    manaRejected g (.tapForMana o.id (.colored .black)) &&
    manaRejected g (.activateManaAbility o.id i #[.colored .black, .colored .red] #[o.id])

/- Mount Doom: {T}, Pay 1 life: Add {B} or {R}. -/
#guard
  let g := tapFor (addPermanent afterDraw mountDoom me me) "Mount Doom" (.colored .red)
  (pool g).red == 1 && life g me == 19

/- Fíli and Kíli, Joyous add {R}{R} spendable only on Dwarf, Equipment, and
Saga spells. -/
#guard
  let g := tapFor (addPermanent afterDraw filiAndKiliJoyous me me) "Fíli and Kíli, Joyous" (.colored .red)
  (pool g).red == 2 &&
    (pool g).restrictedEntries == #[(.colored .red, .dwarfEquipmentSagaSpell), (.colored .red, .dwarfEquipmentSagaSpell)]

/- Relic of Sauron adds two mana in any combination of {U}, {B}, and {R}. -/
#guard
  let g := addPermanent afterDraw relicOfSauron me me
  let o := namedPermanent g "Relic of Sauron"
  let g' := mustApply g me (.activateManaAbility o.id 0 #[.colored .blue, .colored .black])
  (pool g').blue == 1 && (pool g').black == 1 &&
    manaRejected g (.activateManaAbility o.id 0 #[.colored .green, .colored .blue])

/- Giant's Boulder spends {1} from the pool to add one mana of any color. -/
#guard
  let g := withMana (addPermanent afterDraw giantsBoulder me me) me .white 1
  let g := tapFor g "Giant's Boulder" (.colored .green)
  (pool g).green == 1 && (pool g).white == 0 && g.stack.isEmpty

/- Baxter Building: {4}, {T}: four mana in any combination of colors. -/
#guard
  let g := withMana (addPermanent afterDraw baxterBuilding me me) me .green 4
  let o := namedPermanent g "Baxter Building"
  let i := manaIdx g "Baxter Building" (·.cost.includesManaPayment)
  let g := mustApply g me (.activateManaAbility o.id i
    #[.colored .white, .colored .blue, .colored .black, .colored .red])
  (pool g).white == 1 && (pool g).blue == 1 && (pool g).black == 1 && (pool g).red == 1 &&
    (pool g).green == 0

/- Ronin, Shadow Stalker: Pay 2 life for two mana of one color spendable on
Equipment; only once each turn. -/
#guard
  let g := addPermanent afterDraw roninShadowStalker me me
  let o := namedPermanent g "Ronin, Shadow Stalker"
  let i := manaIdx g "Ronin, Shadow Stalker" (·.payLife == 2)
  let g := mustApply g me (.activateManaAbility o.id i #[.colored .black, .colored .black])
  (pool g).black == 2 && life g me == 18 && !(namedPermanent g "Ronin, Shadow Stalker").status.tapped &&
    (pool g).restrictedEntries.all (·.2 == .equipmentOrEquip) &&
    manaRejected g (.activateManaAbility o.id i #[.colored .black, .colored .black])

/- Doc Samson adds X mana of one color, X = its power. -/
#guard
  let g := addPermanent afterDraw docSamsonSuperPsychiatrist me me
  let pw := power g "Doc Samson, Super Psychiatrist"
  let g := tapFor g "Doc Samson, Super Psychiatrist" (.colored .blue)
  ((pool g).blue : Int) == pw && pw > 0

/- Hydraulic Helper's {U} can't be spent on a nonartifact spell. -/
#guard
  let g := tapFor (addPermanent afterDraw hydraulicHelper me me) "Hydraulic Helper" (.colored .blue)
  (pool g).cantNonartifactBlue == 1

/- Castle Doom's colored mana may be spent only to cast an artifact spell. -/
#guard
  let g := addPermanent afterDraw castleDoom me me
  let o := namedPermanent g "Castle Doom"
  let i := manaIdx g "Castle Doom" (·.restriction == some .artifactSpell)
  let g := mustApply g me (.activateManaAbility o.id i #[.colored .red])
  (pool g).restrictedEntries == #[(.colored .red, .artifactSpell)]

/- Chandra, Torch of Defiance's +1 that adds {R}{R} is a loyalty ability, so it
uses the stack (CR 605.1a). -/
#guard
  let g := pw chandraTorchOfDefiance 4
  let o := namedPermanent g "Chandra, Torch of Defiance"
  let g := mustApply g me (.activate o.id (abIdx g o "Add"))
  g.stack.size == 1 && (pool g).red == 0 && (pool (passBoth g)).red == 2

/- The Black Gate: pay 3 life as it enters, or it enters tapped. -/
#guard
  let g := addToHand afterDraw theBlackGate me
  let g := mustApply g me (.playLand (handObj g me "The Black Gate").id)
  let paid := mustApply g me .accept
  let tapped := mustApply g me .decline
  life paid me == 17 && !(namedPermanent paid "The Black Gate").status.tapped &&
    life tapped me == 20 && (namedPermanent tapped "The Black Gate").status.tapped

/- Delighted Halfling's legendary-only mana makes the spell uncounterable. -/
#guard
  let g := withMana (addPermanent afterDraw delightedHalfling me me) me .white 3
  let g := tapFor g "Delighted Halfling" (.colored .green)
  let g := addToHand g celebornTheWise me
  let g := mustApply g me (.cast (handObj g me "Celeborn the Wise").id)
  let g := mustApply g me .pay
  let spell := (g.stack.back?.map (·.objectId)).getD ⟨0⟩
  let g := g.counterStackSpell spell
  (g.findObject? spell).any (·.zone == .stack)
/- Its colored mana can't pay for a nonlegendary spell. -/
#guard
  let g := tapFor (addPermanent afterDraw delightedHalfling me me) "Delighted Halfling" (.colored .red)
  (pool g).restrictedEntries == #[(.colored .red, .legendarySpell)]

/- Desolation of Smaug: the player chooses the colors of four mana that can be
spent only on Dragon spells. -/
#guard
  let g := castFra afterDraw desolationOfSmaug
  let g := passBoth g
  let g := [3, 3, 0, 4].foldl (fun g i => mustApply g me (.chooseMode i)) g
  let restricted := (pool g).restrictedEntries.filter (·.2 == .dragonSpell)
  restricted.size == 4 && (restricted.filter (·.1 == .colored .red)).size == 2


end Mtg.Engine.CatalogModelTestsA
end

/-! ## Consolidated from `CatalogModelTestsB.lean` -/

section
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
end

/-! ## Consolidated from `CatalogModelTestsC.lean` -/

section
/-!
# Catalog cards: abilities that used to have no effect (Part C)

Game-state checks for triggered ability resolutions (part 2), life loss,
damage sources, copies, flashback, and kicker.
-/

namespace Mtg.Engine.CatalogModelTestsC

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

private def tapFor (g : Game) (name : String) (m : ManaType) : Game :=
  mustApply g me (.tapForMana (idOf g name) m)

private def onlyLib (g : Game) (cards : Array CardDef) : Game :=
  let g := emptyLibrary g me
  cards.foldl (fun g c => addToLibraryTop g c me) g

private def fireTrigger (g : Game) (name : String) (idx : Nat := 0) : Game :=
  let o := namedPermanent g name
  (g.putTriggeredAbilityOnStack me o o.printed.triggeredAbilities[idx]! "test trigger").promptTriggerTargetsIfNeeded

/-- Saruman's second-spell ability after the opponent's library is only
Banishing Light under Lightning Bolt. The spell's mana value is 1. -/
def sarumanMilled : Game :=
  let g := addPermanent afterDraw sarumanOfManyColors me me
  let g := addToGraveyard g lightningBolt me
  let causeBoltId := (g.player me).graveyard.back!
  let g := emptyLibrary g opp
  let g := addToLibraryTop (addToLibraryTop g banishingLight opp) lightningBolt opp
  let sar := namedPermanent g "Saruman of Many Colors"
  let abId : ObjectId := ⟨g.nextObjectId⟩
  let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot sar) me
    (spec := {
      triggeredAbility := some .onCastSecondSpellMillThenCopy
      sourceId := some sar.id
      triggerCauseId := some causeBoltId }))
  passBoth g

def gyNamed? (g : Game) (p : PlayerId) (name : String) : Option ObjectId :=
  (g.player p).graveyard.find? (fun id => (g.object! id).name == name)

/- Saruman mills, then a reflexive ability targets an opponent's
enchantment, instant, or sorcery of equal or lesser mana value. The copy
is optional. -/
#guard
  match sarumanMilled.stack.back?, gyNamed? sarumanMilled opp "Lightning Bolt",
      gyNamed? sarumanMilled opp "Banishing Light" with
  | some entry, some boltId, some lightId =>
    match sarumanMilled.findObject? entry.objectId with
    | some obj =>
      match obj.abilityEffect with
      | some eff =>
        let legal := sarumanMilled.legalTargetsForSpec me eff.targetSpec
        legal.contains (Target.card boltId) && !legal.contains (Target.card lightId) &&
          (match sarumanMilled.pending with | .chooseTargets _ => true | _ => false)
      | none => false
    | none => false
  | _, _, _ => false
#guard
  match gyNamed? sarumanMilled opp "Lightning Bolt" with
  | some boltId =>
    let g := mustApply sarumanMilled me (.target (Target.card boltId))
    let g := passBoth g
    let offered :=
      match g.pending with
      | .resolutionChoice _ (.castDuringResolution { cleanup := .ceaseCopy, .. }) => true
      | _ => false
    let g := mustApply g me .decline
    offered && inExile g "Lightning Bolt" &&
      !g.objects.any (fun o => o.isCopy && o.name == "Lightning Bolt") &&
      g.log.any (fun s => mentions s "ceases to exist")
  | none => false
#guard
  match gyNamed? sarumanMilled opp "Lightning Bolt" with
  | some boltId =>
    let g := mustApply sarumanMilled me (.target (Target.card boltId))
    let g := passBoth g
    let g := mustApply g me .accept
    g.objects.any (fun o => o.isCopy && o.name == "Lightning Bolt" && o.zone == .stack) &&
      inExile g "Lightning Bolt" &&
      (match g.pending with | .chooseTargets _ => true | _ => false)
  | none => false
#guard
  let g := addPermanent afterDraw sarumanOfManyColors me me
  let g := emptyLibrary g opp
  let g := g.applyTriggeredAbility me .onCastSecondSpellMillThenCopy
    (some (idOf g "Saruman of Many Colors"))
  g.stack.isEmpty && g.pending == .none

/- Sauron may discard a hand, including an empty one, to draw four cards. -/
#guard
  let g := addPermanent afterDraw sauronTheDarkLord me me
  let before := handSize g me
  let g := g.applyTriggeredAbility me (.onRingTemptsMayDiscardDraw 4)
    (some (idOf g "Sauron, the Dark Lord"))
  let g := mustApply g me .decline
  handSize g me == before &&
    g.log.any (fun s => mentions s "does not discard")
#guard
  let g := addPermanent afterDraw sauronTheDarkLord me me
  let g := emptyHand g me
  let g := g.applyTriggeredAbility me (.onRingTemptsMayDiscardDraw 4)
    (some (idOf g "Sauron, the Dark Lord"))
  let g := mustApply g me .accept
  handSize g me == 4 && g.log.any (fun s => mentions s "discards 0")

/- Balin may discard the hand and draw that many. An enduring story makes
him deal that much damage to each opponent. -/
#guard
  let g := addPermanent afterDraw balinLoremaster me me
  let before := handSize g me
  let g := g.applyTriggeredAbility me (.onThisOrAnotherSubtypeEntersDiscardHand "Dwarf")
    (some (idOf g "Balin, Loremaster"))
  let g := mustApply g me .decline
  handSize g me == before && life g opp == 20
#guard
  let g := addPermanent afterDraw balinLoremaster me me
  let n := handSize g me
  let g := g.record (GameEvent.gainedDesignation g.turnNumber me .enduringStory
    (cause := some (.gameRule .staticAbility)))
  let g := g.applyTriggeredAbility me (.onThisOrAnotherSubtypeEntersDiscardHand "Dwarf")
    (some (idOf g "Balin, Loremaster"))
  let g := mustApply g me .accept
  handSize g me == n && life g opp + (n : Int) == 20

/- Witch-king of Angmar sacrifices only a creature that dealt combat damage
to you, then the Ring tempts you. -/
#guard
  let g := addPermanent afterDraw witchKingOfAngmar me me
  let g := addPermanent (addPermanent g grizzlyBears opp opp) grayOgre opp opp
  let bears := namedPermanent g "Grizzly Bears"
  let g := g.record (GameEvent.damagedPlayer g.turnNumber (g.snapshot bears) me 2 true
    (cause := .turnBased (.dealCombatDamage false)))
  let g := g.applyTriggeredAbility me .onCombatDamageToYouSacRingTempts
    (some (idOf g "Witch-king of Angmar"))
  !onBattlefield g "Grizzly Bears" && onBattlefield g "Gray Ogre" &&
    (g.player me).theRingAbilities == 1 && g.pending == .none
#guard
  let g := addPermanent afterDraw witchKingOfAngmar me me
  let g := addPermanent (addPermanent g grizzlyBears opp opp) grayOgre opp opp
  let bears := namedPermanent g "Grizzly Bears"
  let ogre := namedPermanent g "Gray Ogre"
  let g := g.record (GameEvent.damagedPlayer g.turnNumber (g.snapshot bears) me 2 true
    (cause := .turnBased (.dealCombatDamage false)))
  let g := g.record (GameEvent.damagedPlayer g.turnNumber (g.snapshot ogre) me 2 true
    (cause := .turnBased (.dealCombatDamage false)))
  let g := g.applyTriggeredAbility me .onCombatDamageToYouSacRingTempts
    (some (idOf g "Witch-king of Angmar"))
  let choosing :=
    match g.pending with
    | .resolutionChoice p (.chooseObjects { candidates := ids, acceptSacrificeAlias := true, autoResolveOnSingle := true, .. }) =>
      p == opp && g.topInterp?.any (·.ctx.controller == me) &&
        ids.contains (idOf g "Grizzly Bears") &&
        ids.contains (idOf g "Gray Ogre")
    | _ => false
  let waiting := (g.player me).theRingAbilities == 0
  let g := mustApply g opp (.choosePermanents #[idOf g "Gray Ogre"])
  choosing && waiting &&
    !onBattlefield g "Gray Ogre" && onBattlefield g "Grizzly Bears" &&
    (g.player me).theRingAbilities == 1

/- Gandalf, Party Guest may cast an instant or sorcery from hand whose mana
value is at most twice the legendary Wizards you control. -/
#guard
  let g := addToHand (addToHand (addPermanent afterDraw gandalfPartyGuest me me) shock me)
    confusticateAndBebother me
  let g := g.applyTriggeredAbility me .onYourBeginCombatCastInstantSorceryFromHand
    (some (idOf g "Gandalf, Party Guest"))
  let offered :=
    match g.pending with
    | .resolutionChoice _ (.castDuringResolution { eligible, filter := .fromHandInstantOrSorcery _, .. }) =>
      eligible.contains (handObj g me "Shock").id &&
        !eligible.any (fun id => (g.object! id).name == "Confusticate and Bebother")
    | _ => false
  let g := mustApply g me .decline
  offered && inHand g me "Shock" && inHand g me "Confusticate and Bebother"
#guard
  let g := addToHand (addToHand (addPermanent afterDraw gandalfPartyGuest me me) shock me)
    confusticateAndBebother me
  let g := g.applyTriggeredAbility me .onYourBeginCombatCastInstantSorceryFromHand
    (some (idOf g "Gandalf, Party Guest"))
  let g := mustApply g me (.choosePermanents #[(handObj g me "Shock").id])
  g.objects.any (fun o => o.name == "Shock" && o.zone == .stack) &&
    inHand g me "Confusticate and Bebother" &&
    (match g.pending with | .chooseTargets _ => true | _ => false)

/- Glamdring may cast an instant or sorcery whose mana value is at most the
combat damage. -/
#guard
  let g := addToHand (addToHand (addPermanent afterDraw glamdring me me) shock me)
    hithlainKnots me
  let g := g.applyTriggeredAbility me .onEquippedCombatDamageCastInstantSorcery
    (some (idOf g "Glamdring")) (lastKnownPower := some 1)
  match g.pending with
  | .resolutionChoice _ (.castDuringResolution { eligible, filter := .fromHandInstantOrSorcery _, .. }) =>
    eligible.contains (handObj g me "Shock").id &&
      !eligible.any (fun id => (g.object! id).name == "Hithlain Knots")
  | _ => false

/-- Aragorn's red-spell trigger aimed at a third player. -/
def aragornDamagesLiliana : Game :=
  let liliana : Player := { id := ⟨2⟩, name := "Liliana" }
  let g := afterDraw.change (.addPlayer liliana)
  let g := addPermanent g aragornTheUniter ⟨0⟩ ⟨0⟩
  g.applyTriggeredAbility ⟨0⟩ (.onCastColorDamageOpponent .red 3)
    (some (idOf g "Aragorn, the Uniter")) #[Target.player ⟨2⟩]

/- Aragorn deals 3 damage to the targeted opponent, not to every opponent. -/
#guard
  life aragornDamagesLiliana ⟨2⟩ == 17 && life aragornDamagesLiliana ⟨1⟩ == 20

/- Gandalf, Shadow's Foe exiles lands you control, not creatures. -/
#guard
  let g := addPermanent (addPermanent afterDraw gandalfShadowSFoe me me) forest me me
  let g := addPermanent g grizzlyBears me me
  let legal := g.legalTargetsForSpec me
    TriggeredAbility.onEnterExileLandsThenReturnTapped.effect.targetSpec
  let forestOk := legal.contains (Target.permanent (idOf g "Forest"))
  let bearOk := legal.contains (Target.permanent (idOf g "Grizzly Bears"))
  let g := g.applyTriggeredAbility me .onEnterExileLandsThenReturnTapped
    (some (idOf g "Gandalf, Shadow's Foe")) #[Target.permanent (idOf g "Forest")]
  forestOk && !bearOk && onBattlefield g "Forest" &&
    (namedPermanent g "Forest").status.tapped && onBattlefield g "Grizzly Bears"

/- Dáin creates an Axe, then a reflexive ability attaches it to a creature
you choose. -/
#guard
  let g := addPermanent (addPermanent afterDraw dainIronfoot me me) grizzlyBears me me
  let g := g.applyTriggeredAbility me .onEnterCreateAxeAttach
    (some (idOf g "Dáin Ironfoot"))
  let waiting :=
    match g.pending with
    | .chooseTargets _ => (namedPermanent g "Axe").attachedTo.isNone
    | _ => false
  let g := mustApply g me (.target (Target.permanent (idOf g "Grizzly Bears")))
  let g := passBoth g
  waiting && (namedPermanent g "Axe").attachedTo == some (idOf g "Grizzly Bears")

/- Goblin Plate Mail attaches to the Army that was just amassed. -/
#guard
  let g := addPermanent afterDraw goblinPlateMail me me
  let (g, old) := g.createToken me Game.goblinArmyToken
  let (g, newer) := g.createToken me Game.goblinArmyToken
  let g := g.applyTriggeredAbility me (.onEnterAmassThenAttach 1)
    (some (idOf g "Goblin Plate Mail"))
  let g := g.addPlusOnePlusOneTo old 1
  let g := mustApply g me (.choosePermanents #[newer.id])
  (namedPermanent g "Goblin Plate Mail").attachedTo == some newer.id &&
    (g.object! newer.id).status.plusOnePlusOne == 1 &&
    (g.object! old.id).status.plusOnePlusOne == 1

/- Agent Maria Hill's teamwork trigger puts a +1/+1 counter through the
counter action and draws. -/
#guard
  let g := addPermanent afterDraw agentMariaHill me me
  let before := handSize g me
  let g := g.applyTriggeredAbility me .onTappedForTeamworkPlusOneAndDraw
    (some (idOf g "Agent Maria Hill"))
  (namedPermanent g "Agent Maria Hill").status.plusOnePlusOne == 1 &&
    g.gotPlusOneThisTurn (namedPermanent g "Agent Maria Hill").id &&
    handSize g me == before + 1

/- Claim the Kingdom's landfall puts a +1/+1 counter through the counter
action and a plan counter on the enchantment. -/
#guard
  let g := addPermanent (addPermanent afterDraw claimTheKingdom me me) grizzlyBears me me
  let g := g.applyTriggeredAbility me .onLandYouControlEntersPlusOneAndPlan
    (some (idOf g "Claim the Kingdom")) #[Target.permanent (idOf g "Grizzly Bears")]
  g.gotPlusOneThisTurn (namedPermanent g "Grizzly Bears").id &&
    (namedPermanent g "Claim the Kingdom").status.plan == 1

/- Political Triumph's completed Plan puts +1/+1 counters through the
counter action. -/
#guard
  let g := addPermanent (addPermanent afterDraw politicalTriumph me me) grizzlyBears me me
  let g := g.applyTriggeredAbility me .onFourthPlanDrawPlusOneEach
    (some (idOf g "Political Triumph"))
  !onBattlefield g "Political Triumph" &&
    g.gotPlusOneThisTurn (namedPermanent g "Grizzly Bears").id

/- Doom Reigns Supreme drains with the life actions, and its reflexive
ability may cast up to two of the exiled cards. -/
#guard
  let g := addPermanent (addPermanent afterDraw doomReignsSupreme me me) hYDRATroopers me me
  let g := g.applyTriggeredAbility me (.onVillainYouControlEntersDrainAndPlan 1)
    (some (idOf g "Doom Reigns Supreme"))
  life g opp == 19 && life g me == 21 &&
    g.loggedLifeGained me == 1 &&
    (namedPermanent g "Doom Reigns Supreme").status.plan == 1 &&
    g.log.any (fun s => mentions s "gains 1 life")
#guard
  let g := addPermanent afterDraw doomReignsSupreme me me
  let g := emptyLibrary g opp
  let g := addToLibraryTop g grizzlyBears opp
  let g := addToLibraryTop g mountain opp
  let g := addToLibraryTop g forest opp
  let g := addToLibraryTop g lightningBolt opp
  let g := addToLibraryTop g shock opp
  let g := g.applyTriggeredAbility me .onFifthPlanExileTopCast
    (some (idOf g "Doom Reigns Supreme"))
  let g := passBoth (mustApply g me (.target (Target.player opp)))
  let shock := g.objects.find? (fun o => o.zone == .exile && o.name == "Shock")
  let offered :=
    match shock, g.pending with
    | some s, .resolutionChoice _ (.castDuringResolution { eligible, cleanup := .multiExile left, .. }) =>
      left == 2 && eligible.contains s.id &&
        !eligible.any (fun id => (g.object! id).name == "Mountain")
    | _, _ => false
  let g := mustApply g me .decline
  offered && inExile g "Shock" &&
    !g.objects.any (fun o => o.name == "Shock" && o.zone == .stack) &&
    !(g.objects.any (fun o => o.zone == .exile && (g.playPermission o).isSome))

/- Absorbing Man copies an artifact, non-Aura enchantment, or land, and may
copy nothing. -/
#guard
  let g := addPermanent (addPermanent afterDraw absorbingMan me me) forest me me
  let g := addPermanent g grizzlyBears me me
  let legal := g.legalTargetsForSpec me
    Effect.stepCopyAbsorbingMan.targets (some (idOf g "Absorbing Man"))
  let forestOk := legal.contains (Target.permanent (idOf g "Forest"))
  let bearOk := legal.contains (Target.permanent (idOf g "Grizzly Bears"))
  let g := g.applyTriggeredAbility me (.onStep Effect.stepCopyAbsorbingMan)
    (some (idOf g "Absorbing Man")) #[Target.permanent (idOf g "Forest")]
  let copied := namedPermanent g "Absorbing Man"
  forestOk && !bearOk && g.isLand copied && !copied.printed.isLand &&
    g.name copied == "Absorbing Man" &&
    g.power copied == 4 && g.hasVigilance copied
#guard
  let g := addPermanent afterDraw absorbingMan me me
  let g := g.applyTriggeredAbility me (.onStep Effect.stepCopyAbsorbingMan)
    (some (idOf g "Absorbing Man"))
  !g.isLand (namedPermanent g "Absorbing Man") &&
    g.log.any (fun s => mentions s "doesn't become a copy")

/- Taskmaster can copy a creature card in a graveyard, and that copy's type
line is Human Mercenary Villain. -/
#guard
  let g := addPermanent afterDraw taskmasterMercenaryMimic me me
  let g := addToGraveyard g grizzlyBears opp
  let bear :=
    (g.player opp).graveyard.find? (fun id => (g.object! id).name == "Grizzly Bears")
  match bear with
  | some bearId =>
    let g := g.applyTriggeredAbility me (.onStep Effect.stepCopyTaskmaster)
      (some (idOf g "Taskmaster, Mercenary Mimic")) #[Target.card bearId]
    let tm := namedPermanent g "Taskmaster, Mercenary Mimic"
    tm.name == "Taskmaster, Mercenary Mimic" &&
      g.subtypes tm == #[.human, .mercenary, .villain] &&
      !(g.subtypes tm).contains .bear && g.power tm == 2
  | none => false

/- Mister Hyde's upkeep ability asks which mode to use. -/
#guard
  let g := addPermanent afterDraw misterHydeMonsterWithin me me
  let g := g.applyTriggeredAbility me (.onStep Effect.stepHydeChoose)
    (some (idOf g "Mister Hyde, Monster Within"))
  let choosing :=
    match g.pending with
    | .resolutionChoice _ (.chooseOption (.mode (.interp ..) #[0, 1] _)) => true
    | _ => false
  let g := mustApply g me (.chooseMode 0)
  choosing && (namedPermanent g "Mister Hyde, Monster Within").status.plusOnePlusOne == 1

/- The Mind Stone, once harnessed, blinks another nonland you control. -/
#guard
  let g := addPermanent afterDraw theMindStone me me
  let stone := namedPermanent g "The Mind Stone"
  let g := g.record (GameEvent.designation g.turnNumber (g.snapshot stone) .harnessed true
    (cause := .oneShotEffect none (some stone.id) (some me)))
  let g := addPermanent (addPermanent g forest me me) grizzlyBears me me
  let legal := g.legalTargetsForSpec me
    Effect.stepHarnessedFlicker.targets
    (some (idOf g "The Mind Stone"))
  let bearOk := legal.contains (Target.permanent (idOf g "Grizzly Bears"))
  let landOk := legal.contains (Target.permanent (idOf g "Forest"))
  let selfOk := legal.contains (Target.permanent (idOf g "The Mind Stone"))
  let bear := idOf g "Grizzly Bears"
  let g := g.applyTriggeredAbility me (.onStep Effect.stepHarnessedFlicker)
    (some (idOf g "The Mind Stone")) #[Target.permanent bear]
  bearOk && !landOk && !selfOk && onBattlefield g "Grizzly Bears" &&
    (namedPermanent g "The Mind Stone").linkedExile.isEmpty &&
    g.log.any (fun s => mentions s "exiled, then returned")

/- Hellcat's dies ability finds her after the zone change. -/
#guard
  let g := addPermanent afterDraw hellcatUndyingVigilante me me
  let old := idOf g "Hellcat, Undying Vigilante"
  let g := g.destroyPermanent (namedPermanent g "Hellcat, Undying Vigilante")
  let g := g.applyTriggeredAbility me (.onDeath Effect.deathHellcatReturn) (some old)
  onBattlefield g "Hellcat, Undying Vigilante" &&
    (namedPermanent g "Hellcat, Undying Vigilante").status.plusOnePlusOne == 1 &&
    g.hasHaste (namedPermanent g "Hellcat, Undying Vigilante")

/- Enchanted River's Grasp taps the enchanted creature and removes every counter. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears me me) enchantedRiverSGrasp me me
  let g := equip g "Enchanted River's Grasp" "Grizzly Bears"
  let host := namedPermanent g "Grizzly Bears"
  let g := ((g.recordPutCounters host.id .plusOnePlusOne 2).recordPutCounters host.id .stun 1).recordPutCounters host.id .minusOneMinusOne 1
  let g := passBoth (fireTrigger g "Enchanted River's Grasp")
  let h := namedPermanent g "Grizzly Bears"
  h.status.tapped && h.status.plusOnePlusOne == 0 && h.status.stun == 0 &&
    h.status.minusOneMinusOne == 0

/- Desert Were-Worm untaps attackers and schedules another combat phase. -/
#guard
  let g := addPermanent afterDraw desertWereWorm me me
  let w := namedPermanent g "Desert Were-Worm"
  let g := setTapped (g.markAttacking w.id) w.id true
  let g := passBoth (fireTrigger g "Desert Were-Worm")
  !(namedPermanent g "Desert Were-Worm").status.tapped && g.additionalCombatPhases == 1

/- Celebrate the Mountain-king exiles up to one nonland each opponent controls. -/
#guard
  let g := addPermanent (addPermanent afterDraw mountain opp opp) grizzlyBears opp opp
  let g := addPermanent g celebrateTheMountainKing me me
  let g := fireTrigger g "Celebrate the Mountain-king"
  let g := passBoth (mustApply g me (.target (.permanent (idOf g "Grizzly Bears"))))
  inExile g "Grizzly Bears" && onBattlefield g "Mountain"

/- Bejeweled Warg's combat-damage trigger is a real mode choice. -/
#guard
  let g := addPermanent afterDraw bejeweledWarg me me
  let g := fireTrigger g "Bejeweled Warg"
  let g := mustApply g me (.chooseMode 0)
  let g := passBoth (mustApply g me (.target (.permanent (idOf g "Bejeweled Warg"))))
  counters g "Bejeweled Warg" == 1 && treasures g me == 0
#guard
  let g := addPermanent afterDraw bejeweledWarg me me
  let g := fireTrigger g "Bejeweled Warg"
  let g := passBoth (mustApply g me (.chooseMode 1))
  counters g "Bejeweled Warg" == 0 && treasures g me == 1

/- Bilbo, Thief in the Night may cast an artifact, instant, or sorcery from
the graveyard, paying its cost. Instants and sorceries are exiled instead
of going to the graveyard. Creatures are not offered. -/
#guard
  let g := addPermanent afterDraw bilboThiefInTheNight me me
  let g := addToGraveyard g shock me
  let g := passBoth (fireTrigger g "Bilbo, Thief in the Night")
  let g := mustApply g me .decline
  inGraveyard g me "Shock" && g.stack.isEmpty
#guard
  let g := addPermanent afterDraw bilboThiefInTheNight me me
  let g := addToGraveyard (addToGraveyard g shock me) grizzlyBears me
  let g := withMana g me .red 1
  let g := passBoth (fireTrigger g "Bilbo, Thief in the Night")
  let shockId := (graveyardObj g me "Shock").id
  let offered :=
    match g.pending with
    | .resolutionChoice _ (.castDuringResolution { eligible := ids, filter := .fromGraveyardArtifactInstantOrSorcery, .. }) =>
      ids.contains shockId && !ids.any (fun id => (g.object! id).name == "Grizzly Bears")
    | _ => false
  let g := mustApply g me (.cast shockId)
  let g := mustApply g me (.target (.player opp))
  let g := passBoth (mustApply g me .pay)
  offered && inExile g "Shock" && !inGraveyard g me "Shock" && life g opp == 18
#guard
  let before := handSize afterDraw me
  let g := addPermanent afterDraw bilboThiefInTheNight me me
  let g := addToGraveyard g nightsWhisper me
  let g := withMana g me .black 1
  let g := passBoth (fireTrigger g "Bilbo, Thief in the Night")
  let g := mustApply g me (.cast (graveyardObj g me "Night's Whisper").id)
  let g := passBoth (mustApply g me .pay)
  inExile g "Night's Whisper" && handSize g me == before + 2 && life g me == 18
#guard
  let g := addPermanent afterDraw bilboThiefInTheNight me me
  let g := addToGraveyard g wayfarersBauble me
  let g := passBoth (fireTrigger g "Bilbo, Thief in the Night")
  let g := passBoth (mustApply g me (.cast (graveyardObj g me "Wayfarer's Bauble").id))
  onBattlefield g "Wayfarer's Bauble" && !inExile g "Wayfarer's Bauble"

/- Elven Raft-Steerer's landfall is modal: tap an opponent's creature or untap
yours. -/
#guard
  let g := addPermanent (addPermanent afterDraw elvenRaftSteerer me me) grizzlyBears opp opp
  let g := fireTrigger g "Elven Raft-Steerer"
  let g := mustApply g me (.chooseMode 0)
  let g := passBoth (mustApply g me (.target (.permanent (theirs g "Grizzly Bears").id)))
  (theirs g "Grizzly Bears").status.tapped

/- Bilbo, Unexpected Adventurer returns a nonland permanent card with mana
value 3 or less from any graveyard under its owner's control. -/
#guard
  let g := addPermanent afterDraw bilboUnexpectedAdventurer me me
  let g := addToGraveyard g grizzlyBears opp
  let g := fireTrigger g "Bilbo, Unexpected Adventurer"
  let card := graveyardObj g opp "Grizzly Bears"
  let g := passBoth (mustApply g me (.target (.card card.id)))
  (theirs g "Grizzly Bears").isOnBattlefield

/- Mirkwood Meditator's landfall is optional. -/
#guard
  let g := fireTrigger (addPermanent afterDraw mirkwoodMeditator me me) "Mirkwood Meditator"
  let g := passBoth g
  let g := mustApply g me .decline
  (g.setBasePT (namedPermanent g "Mirkwood Meditator")).isNone

/- Mirkwood Nurturer may return any other permanent you control. Choosing
nothing returns nothing and adds no counter. -/
#guard
  let g := addPermanent (addPermanent afterDraw mirkwoodNurturer me me) murmuringVolume me me
  let g := fireTrigger g "Mirkwood Nurturer"
  let g := passBoth (mustApply g me (tgt g "Murmuring Volume"))
  inHand g me "Murmuring Volume" && counters g "Mirkwood Nurturer" == 1
#guard
  let g := addPermanent (addPermanent afterDraw mirkwoodNurturer me me) murmuringVolume me me
  let g := fireTrigger g "Mirkwood Nurturer"
  let n := g.log.size
  let g := passBoth (mustApply g me .decline)
  onBattlefield g "Murmuring Volume" && counters g "Mirkwood Nurturer" == 0 &&
    !(g.log.extract n g.log.size).any (fun s => mentions s "is returned") &&
    !(g.log.extract n g.log.size).any (fun s => mentions s "The target is no longer legal")

/- Boughside Wanderers: the player chooses a permanent card among the top
four; the rest go to the bottom. -/
#guard
  let g := addToLibraryTop (addToLibraryTop (addToLibraryTop afterDraw shock me) grizzlyBears me) hillGiant me
  let g := addPermanent g boughsideWanderers me me
  let g := passBoth (fireTrigger g "Boughside Wanderers")
  let bears := (g.player me).library.find? (fun id => (g.object! id).name == "Grizzly Bears")
  let shockId := (g.player me).library.find? (fun id => (g.object! id).name == "Shock")
  let rejected := match shockId with
    | some id => (match g.apply me (.choosePermanents #[id]) with | .error _ => true | .ok _ => false)
    | none => false
  let g := mustApply g me (.choosePermanents #[bears.getD ⟨0⟩])
  rejected && inHand g me "Grizzly Bears" &&
    ((g.player me).library[0]?.any (fun id => ["Shock", "Hill Giant"].contains (g.object! id).name) ||
     (g.player me).library[1]?.any (fun id => ["Shock", "Hill Giant"].contains (g.object! id).name))

/- Gandalf, Goblins' Bane deals damage (not life loss) to each opponent. -/
#guard
  let g := fireTrigger (addPermanent afterDraw gandalfGoblinsBane me me) "Gandalf, Goblins' Bane"
  let g := passBoth g
  life g opp == 19 && g.loggedNoncombatDamage opp

/- The Black Arrow destroys a Dragon it damaged, but not another creature. -/
#guard
  let g := addPermanent (addPermanent afterDraw theBlackArrow me me) smaugWickedWorm opp opp
  let g := fireTrigger g "The Black Arrow"
  let g := passBoth (mustApply g me (.target (.permanent (theirs g "Smaug, Wicked Worm").id)))
  !g.objects.any (fun o => o.name == "Smaug, Wicked Worm" && o.isOnBattlefield)
#guard
  let g := addPermanent (addPermanent afterDraw theBlackArrow me me) hillGiant opp opp
  let g := fireTrigger g "The Black Arrow"
  let g := passBoth (mustApply g me (.target (.permanent (theirs g "Hill Giant").id)))
  (theirs g "Hill Giant").isOnBattlefield

/-! ## Life loss -/

/- The Master of Lake-town: damage and paying life are losses of life; that
player mills that many. -/
#guard
  let g := addPermanent afterDraw theMasterOfLakeTown me me
  let lib := (g.player opp).library.size
  let g := settle (castFra g lightningBolt [.target (.player opp)])
  (g.player opp).library.size == lib - 3
#guard
  let g := addPermanent (addPermanent afterDraw theMasterOfLakeTown me me) mountDoom me me
  let lib := (g.player me).library.size
  let g := settle (tapFor g "Mount Doom" (.colored .black))
  (g.player me).library.size == lib - 1

/-! ## Damage sources -/

/- Hawkeye, Young Avenger adds his power to noncombat damage a source you
control deals to an opponent, here from Stone-Giant's activated ability. -/
#guard
  let g := addPermanent (addPermanent afterDraw hawkeyeYoungAvenger me me) stoneGiantOfHighPass me me
  let g := addPermanent g murmuringVolume me me
  let g := activateNamed g "Stone-Giant of High Pass" "4 damage" [.target (.player opp)]
  let g := resolved (pick g #[idOf g "Murmuring Volume"])
  life g opp == 20 - 4 - power g "Hawkeye, Young Avenger"
/- It doesn't add to damage dealt to your own permanents. -/
#guard
  let g := addPermanent (addPermanent afterDraw hawkeyeYoungAvenger me me) crawWurm me me
  let g := resolved (castFra g shock [tgt g "Craw Wurm"])
  (namedPermanent g "Craw Wurm").status.damage == 2

/-! ## Copies -/

/- Photon Blast Barrage copies itself X times when cast; each copy may get a
new target. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears opp opp) hillGiant opp opp
  let g := castFra g photonBlastBarrage [.chooseX 2, tgt g "Grizzly Bears"]
  let g := passBoth g
  let offered := match g.pending with
    | .resolutionChoice _ (.retargetStackObjects cs ..) => cs.size == 2
    | _ => false
  let g := mustApply g me (.choosePermanents #[(theirs g "Hill Giant").id])
  let g := settle (mustApply g me .decline)
  offered && !onBattlefield g "Grizzly Bears" && (theirs g "Hill Giant").status.damage == 1

/-! ## Flashback -/

/- A countered flashback spell is exiled instead of going to the graveyard
(CR 702.34a). -/
#guard
  let g := everyColor (addToGraveyard afterDraw tidingsOfWar me) me
  let g := mustApply g me (.cast (graveyardObj g me "Tidings of War").id)
  let g := mustApply g me .pay
  let spell := (g.stack.back?.map (·.objectId)).getD ⟨0⟩
  let g := g.counterStackSpell spell
  inExile g "Tidings of War" && !inGraveyard g me "Tidings of War"

/-! ## Kicker changes targets -/

/- The Eagles Are Coming! targets a creature you own, even one an opponent
controls; kicked, it targets any number of them. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears me opp) hillGiant opp me
  let g := resolved (castFra g theEaglesAreComing [.announceKicker false, tgt g "Grizzly Bears"])
  inHand g me "Grizzly Bears" &&
    g.delayedTriggers.any (fun dt => dt.controller == me &&
      dt.kind == .atNextStep .upkeep { body := Instruction.createTokensFixed .birdSoldier 1 })
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears me opp) hillGiant opp me
  castRejected g theEaglesAreComing [.announceKicker false, tgt g "Hill Giant"]
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears me me) hillGiant me me
  let g := resolved (castFra g theEaglesAreComing
    [.announceKicker true, .targets #[perm g "Grizzly Bears", perm g "Hill Giant"]])
  inHand g me "Grizzly Bears" && inHand g me "Hill Giant" &&
    g.delayedTriggers.any (fun dt => dt.controller == me &&
      dt.kind == .atNextStep .upkeep { body := Instruction.createTokensFixed .birdSoldier 2 })

/- Galadriel's Dismissal kicked targets a player, and each creature that
player controls phases out. -/
#guard
  let g := addPermanent (addPermanent afterDraw grizzlyBears opp opp) hillGiant opp opp
  let g := resolved (castFra g galadrielSDismissal [.announceKicker true, .target (.player opp)])
  let phased (n : String) := g.objects.any (fun o => o.name == n && o.zone == .battlefield && o.status.phasedOut)
  phased "Grizzly Bears" && phased "Hill Giant"

def shuffledSince (before : Nat) (g : Game) : Bool :=
  (g.log.extract before g.log.size).any (fun s => mentions s "shuffles")

/- A library search is the player's choice. Declining finds nothing and still
shuffles; Old Thrush's optional search does not shuffle when declined. -/
#guard
  let g0 := addToLibraryTop afterDraw forest me
  let n := g0.log.size
  let g := g0.beginLibrarySearch me isBasicLandCard "a basic land card" .topAfterShuffle
    (optional := true)
  let g := mustApply g me .decline
  !shuffledSince n g &&
    (g.player me).library.any (fun id => (g.object! id).name == "Forest") &&
    g.log.any (fun s => mentions s "doesn't search")
#guard
  let g := addToLibraryTop afterDraw forest me
  let fid := (g.player me).library.back!
  let g := g.beginLibrarySearch me isBasicLandCard "a basic land card" .topAfterShuffle
    (optional := true)
  let g := mustApply g me .accept
  let g := mustApply g me (.choosePermanents #[fid])
  (g.player me).library.back? == some fid &&
    g.log.any (fun s => mentions s "on top of their library")

/- Troop of Ponies: the first chosen basic enters tapped, the second goes to hand. -/
#guard
  let g := onlyLib afterDraw #[plains, forest]
  let g := applyIdle (g.applyAbilityEffect me Effect.searchTwoBasicsSplit #[])
  let plainsBf := g.battlefield.any (fun o => o.name == "Plains" && o.status.tapped)
  plainsBf && inHand g me "Forest"

/- Elven Passage untaps the found land only when an Elf is beheld. -/
#guard
  let g := onlyLib afterDraw #[forest]
  let g := applyIdle (g.applyAbilityEffect me Effect.searchBasicBeholdElfUntap #[])
  (namedPermanent g "Forest").status.tapped &&
    g.log.any (fun s => mentions s "does not behold")
#guard
  let g := addPermanent afterDraw llanowarElves me me
  let g := onlyLib g #[forest]
  let g := applyIdle (applyIdle (g.applyAbilityEffect me Effect.searchBasicBeholdElfUntap #[]))
  !(namedPermanent g "Forest").status.tapped &&
    g.log.any (fun s => mentions s "beholds a Elf")

/- Last Light shuffles only when the library is searched. -/
#guard
  let g0 := addToHand afterDraw smaugWickedWorm me
  let n := g0.log.size
  let g := g0.beginLibrarySearch me (fun c => c.hasSubtype .dragon) "a Dragon card"
    (.battlefield false) (alsoHand := true)
  let g := mustApply g me .decline
  let g := mustApply g me (.choosePermanents #[(handObj g me "Smaug, Wicked Worm").id])
  onBattlefield g "Smaug, Wicked Worm" && !shuffledSince n g
#guard
  let g0 := onlyLib afterDraw #[smaugWickedWorm]
  let n := g0.log.size
  let g := applyIdle (applyIdle (g0.beginLibrarySearch me (fun c => c.hasSubtype .dragon) "a Dragon card"
    (.battlefield false) (alsoHand := true)))
  onBattlefield g "Smaug, Wicked Worm" && shuffledSince n g

/- Outside the declare blockers step, sneak can't be used. -/
#guard
  let g := addPermanent afterDraw grizzlyBears me me
  let g := withMana (addToHand g elektraDaughterOfTheHand me) me .black 3
  match g.apply me (.castWithSneak (handObj g me "Elektra, Daughter of the Hand").id
      (idOf g "Grizzly Bears")) with
  | .error _ => true
  | .ok _ => false

end Mtg.Engine.CatalogModelTestsC
end
