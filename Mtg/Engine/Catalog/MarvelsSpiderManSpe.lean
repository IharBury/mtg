import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander

/-!
# Magic: The Gathering | Marvel's Spider-Man (SPE) catalog

Oracle characteristics for every unique card in *Magic: The Gathering | Marvel's
Spider-Man* (SPE). Each new card is defined by its official Gatherer Oracle
text, and every rules line is modeled: no card keeps a line as printed text.
Reprints already defined in earlier catalog modules are reused directly.

Source: Gatherer set `SPE` (https://gatherer.wizards.com/sets/SPE; 26 English
printings, all unique; Gatherer titles both `SPM` and `SPE` as *Magic: The
Gathering | Marvel's Spider-Man*, distinguished by set code). When Scryfall does
not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def alchemaxSlayerBots : CardDef :=
  fromOracle [
    "Alchemax Slayer-Bots",
    "{2}{U}",
    "Artifact Creature — Robot Villain",
    "2/2",
    "When this creature enters, tap target creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def amateurHero : CardDef :=
  fromOracle [
    "Amateur Hero",
    "{2}{W}",
    "Creature — Human Hero",
    "3/3",
    "When this creature enters, you gain 2 life."
  ]

def amazingAlliance : CardDef :=
  fromOracle [
    "Amazing Alliance",
    "{1}{W}{W}",
    "Enchantment",
    "Creatures you control get +1/+1.",
    "Whenever you attack with one or more legendary creatures, you gain that much life."
  ]

def docOckEvilInventor : CardDef :=
  fromOracle [
    "Doc Ock, Evil Inventor",
    "{5}{U}{B}",
    "Legendary Creature — Human Scientist Villain",
    "8/8",
    "At the beginning of combat on your turn, target noncreature artifact you control becomes an 8/8 Robot Villain artifact creature in addition to its other types."
  ]

def doubleTrouble : CardDef :=
  fromOracle [
    "Double Trouble",
    "{4}{R}",
    "Instant",
    "Double the power of each creature you control until end of turn."
  ]

def futureFlight : CardDef :=
  fromOracle [
    "Future Flight",
    "{2}{U}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, draw two cards.",
    "Enchanted creature gets +2/+0 and has flying. (It can't be blocked except by creatures with flying or reach.)"
  ]

def ghostSpiderGwenStacy : CardDef :=
  fromOracle [
    "Ghost-Spider, Gwen Stacy",
    "{3}{R}{R}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever Ghost-Spider attacks, she deals X damage to defending player, where X is the number of attacking creatures."
  ]

def graspingTentacles : CardDef :=
  fromOracle [
    "Grasping Tentacles",
    "{1}{U}{B}",
    "Sorcery",
    "Target opponent mills eight cards. You may put an artifact card from that player's graveyard onto the battlefield under your control."
  ]

def greenGoblinNemesis : CardDef :=
  fromOracle [
    "Green Goblin, Nemesis",
    "{2}{B}{R}",
    "Legendary Creature — Goblin Human Villain",
    "3/3",
    "Flying",
    "Whenever you discard a nonland card, put a +1/+1 counter on target Goblin you control.",
    "Whenever you discard a land card, create a tapped Treasure token."
  ]

def grendelSpawnOfKnull : CardDef :=
  fromOracle [
    "Grendel, Spawn of Knull",
    "{3}{B}",
    "Legendary Creature — Symbiote Dragon Villain",
    "3/3",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)"
  ]

def lethalProtection : CardDef :=
  fromOracle [
    "Lethal Protection",
    "{3}{B}",
    "Sorcery",
    "Destroy target creature. Return up to one target creature card from your graveyard to your hand."
  ]

def lylaHolographicAssistant : CardDef :=
  fromOracle [
    "Lyla, Holographic Assistant",
    "{3}{U}",
    "Legendary Artifact Creature — Illusion Advisor",
    "2/2",
    "Whenever you draw a card, put a +1/+1 counter on target creature."
  ]

def prowlerMisguidedMentor : CardDef :=
  fromOracle [
    "Prowler, Misguided Mentor",
    "{2}{G}",
    "Legendary Creature — Human Rogue Villain",
    "3/3",
    "Prowler can't be blocked by creatures with power 2 or less.",
    "Whenever Prowler deals combat damage to a player, put a +1/+1 counter on another target creature you control."
  ]

def pumpkinBombs : CardDef :=
  fromOracle [
    "Pumpkin Bombs",
    "{1}{R}",
    "Artifact",
    "{T}, Discard two cards: Draw three cards, then put a fuse counter on this artifact. It deals damage equal to the number of fuse counters on it to target opponent. They gain control of this artifact."
  ]

def rampagingClassmate : CardDef :=
  fromOracle [
    "Rampaging Classmate",
    "{2}{R}",
    "Creature — Lizard Berserker",
    "3/2",
    "Whenever this creature attacks, it gets +1/+0 until end of turn for each other attacking creature."
  ]

def sensationalSpiderMan : CardDef :=
  fromOracle [
    "Sensational Spider-Man",
    "{1}{W}{U}",
    "Legendary Creature — Spider Human Hero",
    "3/3",
    "Whenever Sensational Spider-Man attacks, tap target creature defending player controls and put a stun counter on it. Then you may remove up to three stun counters from among all permanents. Draw cards equal to the number of stun counters removed this way."
  ]

def spiderMan2099MiguelOHara : CardDef :=
  fromOracle [
    "Spider-Man 2099, Miguel O'Hara",
    "{4}{U}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "When Spider-Man 2099 enters, return up to one target creature to its owner's hand.",
    "Whenever one or more creatures you control deal combat damage to a player, draw a card."
  ]

def spiderManMilesMorales : CardDef :=
  fromOracle [
    "Spider-Man, Miles Morales",
    "{4}{G}{G}",
    "Legendary Creature — Spider Human Hero",
    "5/5",
    "Vigilance, trample (Attacking doesn't cause this creature to tap. He can deal excess combat damage to the player he's attacking.)",
    "Whenever Spider-Man enters or attacks, put a +1/+1 counter on each other creature you control. Those creatures gain trample until end of turn."
  ]

def spiderManPeterParker : CardDef :=
  fromOracle [
    "Spider-Man, Peter Parker",
    "{3}{W}{W}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "Whenever you gain life, put a +1/+1 counter on target creature you control. It gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def symbioteSpawn : CardDef :=
  fromOracle [
    "Symbiote Spawn",
    "{2}{B}",
    "Creature — Symbiote Villain",
    "3/2",
    "When this creature dies, each opponent loses 2 life and you gain 2 life."
  ]

def theMaryJanes : CardDef :=
  fromOracle [
    "The Mary Janes",
    "{3}{R}",
    "Legendary Creature — Human Bard Performer",
    "3/3",
    "This spell costs {1} less to cast for each creature that attacked this turn.",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def twistedSpiderClone : CardDef :=
  fromOracle [
    "Twisted Spider-Clone",
    "{3}{G}",
    "Creature — Spider Human",
    "4/4",
    "When this creature enters, put a +1/+1 counter on each creature you control with a +1/+1 counter on it."
  ]

def venomBlast : CardDef :=
  fromOracle [
    "Venom Blast",
    "{2}{G}{G}",
    "Sorcery",
    "Put two +1/+1 counters on target creature you control. It deals damage equal to its power to up to one other target creature."
  ]

def venomDeadlyDevourer : CardDef :=
  fromOracle [
    "Venom, Deadly Devourer",
    "{2}{B}{G}",
    "Legendary Creature — Symbiote Villain",
    "4/4",
    "Vigilance, menace",
    "{3}: Exile target creature card from a graveyard. When you do, put X +1/+1 counters on target Symbiote, where X is the exiled card's toughness."
  ]

def venomEddieBrock : CardDef :=
  fromOracle [
    "Venom, Eddie Brock",
    "{4}{B}{B}",
    "Legendary Creature — Symbiote Villain",
    "6/4",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever another creature dies, put a +1/+1 counter on Venom. If that creature was a Villain, draw a card."
  ]

/-- Every unique Gatherer card in *Magic: The Gathering | Marvel's Spider-Man* (SPE). -/
@[irreducible, noinline] def marvelsSpiderManSpeCards : Array CardDef := #[
  alchemaxSlayerBots, amateurHero, amazingAlliance, docOckEvilInventor, doubleTrouble,
  futureFlight, ghostSpiderGwenStacy, graspingTentacles, greenGoblinNemesis, grendelSpawnOfKnull,
  lethalProtection, lylaHolographicAssistant, mjRisingStar, prowlerMisguidedMentor, pumpkinBombs,
  rampagingClassmate, sensationalSpiderMan, spiderMan2099MiguelOHara, spiderManMilesMorales, spiderManPeterParker,
  symbioteSpawn, theMaryJanes, twistedSpiderClone, venomBlast, venomDeadlyDevourer,
  venomEddieBrock
]

end Mtg.Engine.Catalog
