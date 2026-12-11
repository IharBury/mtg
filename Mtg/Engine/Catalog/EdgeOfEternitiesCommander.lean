import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtles
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Edge of Eternities Commander catalog

Oracle characteristics for every unique card in *Edge of Eternities Commander* (EOC).
Each new card is defined by its official Gatherer Oracle text, and every rules
line is modeled: no card keeps a line as printed text. Reprints already defined
in earlier catalog modules are reused directly.

Source: Gatherer set `EOC` (https://gatherer.wizards.com/sets/EOC; 191 English
printings deduplicating to 171 unique Oracle cards). When Scryfall does not
match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def adarkarWastes : CardDef :=
  fromOracle [
    "Adarkar Wastes",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {W} or {U}. This land deals 1 damage to you."
  ]

def aftermathAnalyst : CardDef :=
  fromOracle [
    "Aftermath Analyst",
    "{1}{G}",
    "Creature — Elf Detective",
    "1/3",
    "When this creature enters, mill three cards. (Put the top three cards of your library into your graveyard.)",
    "{3}{G}, Sacrifice this creature: Return all land cards from your graveyard to the battlefield tapped."
  ]

def ancientDen : CardDef :=
  fromOracle [
    "Ancient Den",
    "Artifact Land",
    "{T}: Add {W}."
  ]

def angelOfTheRuins : CardDef :=
  fromOracle [
    "Angel of the Ruins",
    "{5}{W}{W}",
    "Artifact Creature — Angel",
    "5/7",
    "Flying",
    "When this creature enters, exile up to two target artifacts and/or enchantments.",
    "Plainscycling {2} ({2}, Discard this card: Search your library for a Plains card, reveal it, put it into your hand, then shuffle.)"
  ]

def balothPrime : CardDef :=
  fromOracle [
    "Baloth Prime",
    "{3}{G}",
    "Creature — Beast",
    "10/10",
    "This creature enters tapped with six stun counters on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Whenever you sacrifice a land, create a tapped 4/4 green Beast creature token and untap this creature.",
    "{4}, Sacrifice a land: You gain 2 life."
  ]

def braidsArisenNightmare : CardDef :=
  fromOracle [
    "Braids, Arisen Nightmare",
    "{1}{B}{B}",
    "Legendary Creature — Nightmare",
    "3/3",
    "At the beginning of your end step, you may sacrifice an artifact, creature, enchantment, land, or planeswalker. If you do, each opponent may sacrifice a permanent of their choice that shares a card type with it. For each opponent who doesn't, that player loses 2 life and you draw a card."
  ]

def buriedRuin : CardDef :=
  fromOracle [
    "Buried Ruin",
    "Land",
    "{T}: Add {C}.",
    "{2}, {T}, Sacrifice this land: Return target artifact card from your graveyard to your hand."
  ]

def cabarettiCourtyard : CardDef :=
  fromOracle [
    "Cabaretti Courtyard",
    "Land",
    "When this land enters, sacrifice it. When you do, search your library for a basic Mountain, Forest, or Plains card, put it onto the battlefield tapped, then shuffle and you gain 1 life."
  ]

def centaurVinecrasher : CardDef :=
  fromOracle [
    "Centaur Vinecrasher",
    "{3}{G}",
    "Creature — Plant Centaur",
    "1/1",
    "Trample",
    "This creature enters with a number of +1/+1 counters on it equal to the number of land cards in all graveyards.",
    "Whenever a land card is put into a graveyard from anywhere, you may pay {G}{G}. If you do, return this card from your graveyard to your hand."
  ]

def chromeHostSeedshark : CardDef :=
  fromOracle [
    "Chrome Host Seedshark",
    "{2}{U}",
    "Creature — Phyrexian Shark",
    "2/4",
    "Flying",
    "Whenever you cast a noncreature spell, incubate X, where X is that spell's mana value. (Create an Incubator token with X +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def coretapper : CardDef :=
  fromOracle [
    "Coretapper",
    "{2}",
    "Artifact Creature — Myr",
    "1/1",
    "{T}: Put a charge counter on target artifact.",
    "Sacrifice this creature: Put two charge counters on target artifact."
  ]

def crystallineCrawler : CardDef :=
  fromOracle [
    "Crystalline Crawler",
    "{4}",
    "Artifact Creature — Construct",
    "1/1",
    "Converge — This creature enters with a +1/+1 counter on it for each color of mana spent to cast it.",
    "Remove a +1/+1 counter from this creature: Add one mana of any color.",
    "{T}: Put a +1/+1 counter on this creature."
  ]

def dakmorSalvage : CardDef :=
  fromOracle [
    "Dakmor Salvage",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B}.",
    "Dredge 2 (If you would draw a card, you may mill two cards instead. If you do, return this card from your graveyard to your hand.)"
  ]

def darksteelReactor : CardDef :=
  fromOracle [
    "Darksteel Reactor",
    "{4}",
    "Artifact",
    "Indestructible (Effects that say \"destroy\" don't destroy this artifact.)",
    "At the beginning of your upkeep, you may put a charge counter on this artifact.",
    "When this artifact has twenty or more charge counters on it, you win the game."
  ]

def deepglowSkate : CardDef :=
  fromOracle [
    "Deepglow Skate",
    "{4}{U}",
    "Creature — Fish",
    "3/3",
    "When this creature enters, double the number of each kind of counter on any number of target permanents."
  ]

def depthshakerTitan : CardDef :=
  fromOracle [
    "Depthshaker Titan",
    "{5}{R}{R}",
    "Artifact Creature — Robot",
    "5/5",
    "When this creature enters, any number of target noncreature artifacts you control become 3/3 artifact creatures. Sacrifice them at the beginning of the next end step.",
    "Each artifact creature you control has melee, trample, and haste. (Whenever a creature with melee attacks, it gets +1/+1 until end of turn for each opponent you attacked this combat.)"
  ]

def empoweredAutogenerator : CardDef :=
  fromOracle [
    "Empowered Autogenerator",
    "{4}",
    "Artifact",
    "This artifact enters tapped.",
    "{T}: Put a charge counter on this artifact. Add X mana of any one color, where X is the number of charge counters on this artifact."
  ]

def emryLurkerOfTheLoch : CardDef :=
  fromOracle [
    "Emry, Lurker of the Loch",
    "{2}{U}",
    "Legendary Creature — Merfolk Wizard",
    "1/2",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "When Emry enters, mill four cards.",
    "{T}: Choose target artifact card in your graveyard. You may cast that card this turn. (You still pay its costs. Timing rules still apply.)"
  ]

def enthusiasticMechanaut : CardDef :=
  fromOracle [
    "Enthusiastic Mechanaut",
    "{U}{R}",
    "Artifact Creature — Goblin Artificer",
    "2/2",
    "Flying",
    "Artifact spells you cast cost {1} less to cast."
  ]

def etchedOracle : CardDef :=
  fromOracle [
    "Etched Oracle",
    "{4}",
    "Artifact Creature — Wizard",
    "0/0",
    "Sunburst (This creature enters with a +1/+1 counter on it for each color of mana spent to cast it.)",
    "{1}, Remove four +1/+1 counters from this creature: Target player draws three cards."
  ]

def etheriumSculptor : CardDef :=
  fromOracle [
    "Etherium Sculptor",
    "{1}{U}",
    "Artifact Creature — Vedalken Artificer",
    "1/2",
    "Artifact spells you cast cost {1} less to cast."
  ]

def eumidianHatchery : CardDef :=
  fromOracle [
    "Eumidian Hatchery",
    "Land",
    "{T}, Pay 1 life: Add {B}. Put a hatchling counter on this land.",
    "When this land is put into a graveyard from the battlefield, for each hatchling counter on it, create a 1/1 black Insect creature token with flying."
  ]

def eumidianWastewaker : CardDef :=
  fromOracle [
    "Eumidian Wastewaker",
    "{2}{B}{B}",
    "Creature — Insect Cleric",
    "4/4",
    "Whenever this creature attacks, you and defending player each discard a card or sacrifice a permanent. You draw a card for each land card put into a graveyard this way.",
    "Encore {6}{B}{B} ({6}{B}{B}, Exile this card from your graveyard: For each opponent, create a token copy that attacks that opponent this turn if able. They gain haste. Sacrifice them at the beginning of the next end step. Activate only as a sorcery.)"
  ]

def evendoBrushrazer : CardDef :=
  fromOracle [
    "Evendo Brushrazer",
    "{2}{R}",
    "Creature — Insect Warrior",
    "2/2",
    "Whenever you sacrifice a nontoken permanent, exile the top card of your library.",
    "During your turn, as long as you've sacrificed a nontoken permanent this turn, you may play cards exiled with this creature.",
    "{T}, Sacrifice a land: Add {R}{R}."
  ]

def experimentalAugury : CardDef :=
  fromOracle [
    "Experimental Augury",
    "{1}{U}",
    "Instant",
    "Look at the top three cards of your library. Put one of them into your hand and the rest on the bottom of your library in any order. Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def explorationBroodship : CardDef :=
  fromOracle [
    "Exploration Broodship",
    "{G}",
    "Artifact — Spacecraft",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 8+.)",
    "3+ | You may play an additional land on each of your turns.",
    "8+ | [4/4] Flying",
    "Once during each of your turns, you may cast a permanent spell from your graveyard by sacrificing a land in addition to paying its other costs."
  ]

def formlessGenesis : CardDef :=
  fromOracle [
    "Formless Genesis",
    "{2}{G}",
    "Kindred Sorcery — Shapeshifter",
    "Changeling (This card is every creature type.)",
    "Create an X/X colorless Shapeshifter creature token with changeling and deathtouch, where X is the number of land cards in your graveyard.",
    "Retrace (You may cast this card from your graveyard by discarding a land card in addition to paying its other costs.)"
  ]

def fumigate : CardDef :=
  fromOracle [
    "Fumigate",
    "{3}{W}{W}",
    "Sorcery",
    "Destroy all creatures. You gain 1 life for each creature destroyed this way."
  ]

def gavelOfTheRighteous : CardDef :=
  fromOracle [
    "Gavel of the Righteous",
    "{2}",
    "Artifact — Equipment",
    "At the beginning of combat on your turn, put a charge counter on this Equipment.",
    "Equipped creature gets +1/+1 for each counter on this Equipment.",
    "As long as this Equipment has four or more counters on it, equipped creature has double strike.",
    "Equip—Pay {3} or remove a counter from this Equipment."
  ]

def gazeOfGranite : CardDef :=
  fromOracle [
    "Gaze of Granite",
    "{X}{B}{B}{G}",
    "Sorcery",
    "Destroy each nonland permanent with mana value X or less."
  ]

def godEternalBontu : CardDef :=
  fromOracle [
    "God-Eternal Bontu",
    "{3}{B}{B}",
    "Legendary Creature — Zombie God",
    "5/6",
    "Menace",
    "When God-Eternal Bontu enters, sacrifice any number of other permanents, then draw that many cards.",
    "When God-Eternal Bontu dies or is put into exile from the battlefield, you may put her into her owner's library third from the top."
  ]

def golemFoundry : CardDef :=
  fromOracle [
    "Golem Foundry",
    "{3}",
    "Artifact",
    "Whenever you cast an artifact spell, you may put a charge counter on this artifact.",
    "Remove three charge counters from this artifact: Create a 3/3 colorless Golem artifact creature token."
  ]

def greatFurnace : CardDef :=
  fromOracle [
    "Great Furnace",
    "Artifact Land",
    "{T}: Add {R}."
  ]

def groundskeeper : CardDef :=
  fromOracle [
    "Groundskeeper",
    "{G}",
    "Creature — Human Druid",
    "1/1",
    "{1}{G}: Return target basic land card from your graveyard to your hand."
  ]

def hammerOfPurphoros : CardDef :=
  fromOracle [
    "Hammer of Purphoros",
    "{1}{R}{R}",
    "Legendary Enchantment Artifact",
    "Creatures you control have haste.",
    "{2}{R}, {T}, Sacrifice a land: Create a 3/3 colorless Golem enchantment artifact creature token."
  ]

def harrow : CardDef :=
  fromOracle [
    "Harrow",
    "{2}{G}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice a land.",
    "Search your library for up to two basic land cards, put them onto the battlefield, then shuffle."
  ]

def hearthhullTheWorldseed : CardDef :=
  fromOracle [
    "Hearthhull, the Worldseed",
    "{1}{B}{R}{G}",
    "Legendary Artifact — Spacecraft",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 8+.)",
    "2+ | {1}, {T}, Sacrifice a land: Draw two cards. You may play an additional land this turn.",
    "8+ | [6/7] Flying, vigilance, haste",
    "Whenever you sacrifice a land, each opponent loses 2 life."
  ]

def horizonExplorer : CardDef :=
  fromOracle [
    "Horizon Explorer",
    "{2}{G}",
    "Creature — Insect Scout",
    "2/4",
    "Lands you control enter untapped.",
    "Whenever you attack a player, create a Lander token. (It's an artifact with \"{2}, {T}, Sacrifice this token: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle.\")"
  ]

def insightEngine : CardDef :=
  fromOracle [
    "Insight Engine",
    "{2}{U}",
    "Artifact",
    "{2}, {T}: Put a charge counter on this artifact, then draw a card for each charge counter on it."
  ]

def inspiritFlagshipVessel : CardDef :=
  fromOracle [
    "Inspirit, Flagship Vessel",
    "{U}{R}{W}",
    "Legendary Artifact — Spacecraft",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 8+.)",
    "1+ | At the beginning of combat on your turn, put your choice of a +1/+1 counter or two charge counters on up to one other target artifact.",
    "8+ | [5/5] Flying",
    "Other artifacts you control have hexproof and indestructible."
  ]

def juriMasterOfTheRevue : CardDef :=
  fromOracle [
    "Juri, Master of the Revue",
    "{B}{R}",
    "Legendary Creature — Human Shaman",
    "1/1",
    "Whenever you sacrifice a permanent, put a +1/+1 counter on Juri.",
    "When Juri dies, it deals damage equal to its power to any target."
  ]

def kappaCannoneer : CardDef :=
  fromOracle [
    "Kappa Cannoneer",
    "{5}{U}",
    "Artifact Creature — Turtle Warrior",
    "4/4",
    "Improvise (Your artifacts can help cast this spell. Each artifact you tap after you're done activating mana abilities pays for {1}.)",
    "Ward {4}",
    "Whenever this creature or another artifact you control enters, put a +1/+1 counter on this creature. It can't be blocked this turn."
  ]

def karnsBastion : CardDef :=
  fromOracle [
    "Karn's Bastion",
    "Land",
    "{T}: Add {C}.",
    "{4}, {T}: Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def karplusanForest : CardDef :=
  fromOracle [
    "Karplusan Forest",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {R} or {G}. This land deals 1 damage to you."
  ]

def kiloApogeeMind : CardDef :=
  fromOracle [
    "Kilo, Apogee Mind",
    "{U}{R}{W}",
    "Legendary Artifact Creature — Robot Artificer",
    "3/3",
    "Haste",
    "Whenever Kilo becomes tapped, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def korvoldFaeCursedKing : CardDef :=
  fromOracle [
    "Korvold, Fae-Cursed King",
    "{2}{B}{R}{G}",
    "Legendary Creature — Dragon Noble",
    "4/4",
    "Flying",
    "Whenever Korvold enters or attacks, sacrifice another permanent.",
    "Whenever you sacrifice a permanent, put a +1/+1 counter on Korvold and draw a card."
  ]

def loamcrafterFaun : CardDef :=
  fromOracle [
    "Loamcrafter Faun",
    "{2}{G}",
    "Creature — Satyr Druid",
    "3/3",
    "When this creature enters, you may discard one or more land cards. When you do, return up to that many target nonland permanent cards from your graveyard to your hand."
  ]

def lonelySandbar : CardDef :=
  fromOracle [
    "Lonely Sandbar",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U}.",
    "Cycling {U} ({U}, Discard this card: Draw a card.)"
  ]

def longRangeSensor : CardDef :=
  fromOracle [
    "Long-Range Sensor",
    "{2}{R}",
    "Artifact",
    "Whenever you attack a player, put a charge counter on this artifact.",
    "{1}, Remove two charge counters from this artifact: Discover 4. Activate only as a sorcery. (Exile cards from the top of your library until you exile a nonland card with mana value 4 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def luxArtillery : CardDef :=
  fromOracle [
    "Lux Artillery",
    "{4}",
    "Artifact",
    "Whenever you cast an artifact creature spell, it gains sunburst. (It enters with a +1/+1 counter on it for each color of mana spent to cast it.)",
    "At the beginning of your end step, if there are thirty or more counters among artifacts and creatures you control, this artifact deals 10 damage to each opponent."
  ]

def luxCannon : CardDef :=
  fromOracle [
    "Lux Cannon",
    "{4}",
    "Artifact",
    "{T}: Put a charge counter on this artifact.",
    "{T}, Remove three charge counters from this artifact: Destroy target permanent."
  ]

def maestrosTheater : CardDef :=
  fromOracle [
    "Maestros Theater",
    "Land",
    "When this land enters, sacrifice it. When you do, search your library for a basic Island, Swamp, or Mountain card, put it onto the battlefield tapped, then shuffle and you gain 1 life."
  ]

def mayhemDevil : CardDef :=
  fromOracle [
    "Mayhem Devil",
    "{1}{B}{R}",
    "Creature — Devil",
    "3/3",
    "Whenever a player sacrifices a permanent, this creature deals 1 damage to any target."
  ]

def mindlessAutomaton : CardDef :=
  fromOracle [
    "Mindless Automaton",
    "{4}",
    "Artifact Creature — Construct",
    "0/0",
    "This creature enters with two +1/+1 counters on it.",
    "{1}, Discard a card: Put a +1/+1 counter on this creature.",
    "Remove two +1/+1 counters from this creature: Draw a card."
  ]

def moraugFuryOfAkoum : CardDef :=
  fromOracle [
    "Moraug, Fury of Akoum",
    "{4}{R}{R}",
    "Legendary Creature — Minotaur Warrior",
    "6/6",
    "Each creature you control gets +1/+0 for each time it has attacked this turn.",
    "Landfall — Whenever a land you control enters, if it's your main phase, there's an additional combat phase after this phase. At the beginning of that combat, untap all creatures you control."
  ]

def mountainValley : CardDef :=
  fromOracle [
    "Mountain Valley",
    "Land",
    "This land enters tapped.",
    "{T}, Sacrifice this land: Search your library for a Mountain or Forest card, put it onto the battlefield, then shuffle."
  ]

def moxiteRefinery : CardDef :=
  fromOracle [
    "Moxite Refinery",
    "{2}",
    "Artifact",
    "{2}, {T}, Remove X counters from an artifact or creature you control: Choose one. Activate only as a sorcery.",
    "• Put X charge counters on target artifact.",
    "• Put X +1/+1 counters on target creature."
  ]

def multaniYavimayasAvatar : CardDef :=
  fromOracle [
    "Multani, Yavimaya's Avatar",
    "{4}{G}{G}",
    "Legendary Creature — Elemental Avatar",
    "0/0",
    "Reach, trample",
    "Multani gets +1/+1 for each land you control and each land card in your graveyard.",
    "{1}{G}, Return two lands you control to their owner's hand: Return this card from your graveyard to your hand."
  ]

def myriadLandscape : CardDef :=
  fromOracle [
    "Myriad Landscape",
    "Land",
    "This land enters tapped.",
    "{T}: Add {C}.",
    "{2}, {T}, Sacrifice this land: Search your library for up to two basic land cards that share a land type, put them onto the battlefield tapped, then shuffle."
  ]

def oracleOfMulDaya : CardDef :=
  fromOracle [
    "Oracle of Mul Daya",
    "{3}{G}",
    "Creature — Elf Shaman",
    "2/2",
    "You may play an additional land on each of your turns.",
    "Play with the top card of your library revealed.",
    "You may play lands from the top of your library."
  ]

def organicExtinction : CardDef :=
  fromOracle [
    "Organic Extinction",
    "{8}{W}{W}",
    "Sorcery",
    "Improvise (Your artifacts can help cast this spell. Each artifact you tap after you're done activating mana abilities pays for {1}.)",
    "Destroy all nonartifact creatures."
  ]

def patrollingPeacemaker : CardDef :=
  fromOracle [
    "Patrolling Peacemaker",
    "{2}{W}",
    "Artifact Creature — Robot Soldier",
    "0/0",
    "This creature enters with two +1/+1 counters on it.",
    "Whenever an opponent commits a crime, proliferate. (They commit a crime if they target an opponent, anything an opponent controls, and/or cards in an opponent's graveyard. To proliferate, you choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def pentadPrism : CardDef :=
  fromOracle [
    "Pentad Prism",
    "{2}",
    "Artifact",
    "Sunburst (This artifact enters with a charge counter on it for each color of mana spent to cast it.)",
    "Remove a charge counter from this artifact: Add one mana of any color."
  ]

def phyrexianMetamorph : CardDef :=
  fromOracle [
    "Phyrexian Metamorph",
    "{3}{U/P}",
    "Artifact Creature — Phyrexian Shapeshifter",
    "0/0",
    "({U/P} can be paid with either {U} or 2 life.)",
    "You may have this creature enter as a copy of any artifact or creature on the battlefield, except it's an artifact in addition to its other types."
  ]

def planetaryAnnihilation : CardDef :=
  fromOracle [
    "Planetary Annihilation",
    "{3}{R}{R}",
    "Sorcery",
    "Each player chooses six lands they control, then sacrifices the rest. Planetary Annihilation deals 6 damage to each creature."
  ]

def rakdosCharm : CardDef :=
  fromOracle [
    "Rakdos Charm",
    "{B}{R}",
    "Instant",
    "Choose one —",
    "• Exile target player's graveyard.",
    "• Destroy target artifact.",
    "• Each creature deals 1 damage to its controller."
  ]

def rampagingBaloths : CardDef :=
  fromOracle [
    "Rampaging Baloths",
    "{4}{G}{G}",
    "Creature — Beast",
    "6/6",
    "Trample",
    "Landfall — Whenever a land you control enters, create a 4/4 green Beast creature token."
  ]

def razortideBridge : CardDef :=
  fromOracle [
    "Razortide Bridge",
    "Artifact Land",
    "This land enters tapped.",
    "Indestructible",
    "{T}: Add {W} or {U}."
  ]

def resourcefulDefense : CardDef :=
  fromOracle [
    "Resourceful Defense",
    "{2}{W}",
    "Enchantment",
    "Whenever a permanent you control leaves the battlefield, if it had counters on it, put those counters on target permanent you control.",
    "{4}{W}: Move any number of counters from target permanent you control onto a second target permanent you control."
  ]

def ripplesOfPotential : CardDef :=
  fromOracle [
    "Ripples of Potential",
    "{1}{U}",
    "Instant",
    "Proliferate, then choose any number of permanents you control that had a counter put on them this way. Those permanents phase out. (To proliferate, choose any number of permanents and/or players, then give each another counter of each kind already there. Treat phased-out permanents and anything attached to them as though they don't exist until their controller's next turn.)"
  ]

def rockyTarPit : CardDef :=
  fromOracle [
    "Rocky Tar Pit",
    "Land",
    "This land enters tapped.",
    "{T}, Sacrifice this land: Search your library for a Swamp or Mountain card, put it onto the battlefield, then shuffle."
  ]

def roilingRegrowth : CardDef :=
  fromOracle [
    "Roiling Regrowth",
    "{2}{G}",
    "Instant",
    "Sacrifice a land. Search your library for up to two basic land cards, put them onto the battlefield tapped, then shuffle."
  ]

def rustvaleBridge : CardDef :=
  fromOracle [
    "Rustvale Bridge",
    "Artifact Land",
    "This land enters tapped.",
    "Indestructible",
    "{T}: Add {R} or {W}."
  ]

def scouringSwarm : CardDef :=
  fromOracle [
    "Scouring Swarm",
    "{1}{B}{G}",
    "Creature — Insect",
    "1/1",
    "Flying",
    "Whenever you sacrifice a land, create a tapped token that's a copy of this creature if seven or more land cards are in your graveyard. Otherwise, create a tapped 1/1 black Insect creature token with flying."
  ]

def seatOfTheSynod : CardDef :=
  fromOracle [
    "Seat of the Synod",
    "Artifact Land",
    "{T}: Add {U}."
  ]

def secludedSteppe : CardDef :=
  fromOracle [
    "Secluded Steppe",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W}.",
    "Cycling {W} ({W}, Discard this card: Draw a card.)"
  ]

def silverbluffBridge : CardDef :=
  fromOracle [
    "Silverbluff Bridge",
    "Artifact Land",
    "This land enters tapped.",
    "Indestructible",
    "{T}: Add {U} or {R}."
  ]

def skyshroudClaim : CardDef :=
  fromOracle [
    "Skyshroud Claim",
    "{3}{G}",
    "Sorcery",
    "Search your library for up to two Forest cards, put them onto the battlefield, then shuffle."
  ]

def solarArray : CardDef :=
  fromOracle [
    "Solar Array",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color. When you next cast an artifact spell this turn, that spell gains sunburst. (If it's a creature, it enters with a +1/+1 counter on it for each color of mana spent to cast it. Otherwise, it enters with that many charge counters on it.)"
  ]

def soulOfWindgrace : CardDef :=
  fromOracle [
    "Soul of Windgrace",
    "{1}{B}{R}{G}",
    "Legendary Creature — Cat Avatar",
    "5/4",
    "Whenever Soul of Windgrace enters or attacks, you may put a land card from a graveyard onto the battlefield tapped under your control.",
    "{G}, Discard a land card: You gain 3 life.",
    "{1}{R}, Discard a land card: Draw a card.",
    "{2}{B}, Discard a land card: Soul of Windgrace gains indestructible until end of turn. Tap it."
  ]

def splendidReclamation : CardDef :=
  fromOracle [
    "Splendid Reclamation",
    "{3}{G}",
    "Sorcery",
    "Return all land cards from your graveyard to the battlefield tapped."
  ]

def sproutingGoblin : CardDef :=
  fromOracle [
    "Sprouting Goblin",
    "{1}{R}",
    "Creature — Goblin Druid",
    "2/2",
    "Kicker {G} (You may pay an additional {G} as you cast this spell.)",
    "When this creature enters, if it was kicked, search your library for a land card with a basic land type, reveal it, put it into your hand, then shuffle.",
    "{R}, {T}, Sacrifice a land: Draw a card."
  ]

def steelOverseer : CardDef :=
  fromOracle [
    "Steel Overseer",
    "{2}",
    "Artifact Creature — Construct",
    "1/1",
    "{T}: Put a +1/+1 counter on each artifact creature you control."
  ]

def surgeConductor : CardDef :=
  fromOracle [
    "Surge Conductor",
    "{3}",
    "Artifact Creature — Robot",
    "3/2",
    "Whenever another nontoken artifact you control enters, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def swanSong : CardDef :=
  fromOracle [
    "Swan Song",
    "{U}",
    "Instant",
    "Counter target enchantment, instant, or sorcery spell. Its controller creates a 2/2 blue Bird creature token with flying."
  ]

def szarelGenesisShepherd : CardDef :=
  fromOracle [
    "Szarel, Genesis Shepherd",
    "{2}{B}{R}{G}",
    "Legendary Creature — Insect Druid",
    "2/5",
    "Flying",
    "You may play lands from your graveyard.",
    "Whenever you sacrifice another nontoken permanent during your turn, put a number of +1/+1 counters equal to Szarel's power on up to one other target creature."
  ]

def tearAsunder : CardDef :=
  fromOracle [
    "Tear Asunder",
    "{1}{G}",
    "Instant",
    "Kicker {1}{B} (You may pay an additional {1}{B} as you cast this spell.)",
    "Exile target artifact or enchantment. If this spell was kicked, exile target nonland permanent instead."
  ]

def tekuthalInquiryDominus : CardDef :=
  fromOracle [
    "Tekuthal, Inquiry Dominus",
    "{2}{U}{U}",
    "Legendary Creature — Phyrexian Horror",
    "3/5",
    "Flying",
    "If you would proliferate, proliferate twice instead.",
    "{1}{U/P}{U/P}, Remove three counters from among other artifacts, creatures, and planeswalkers you control: Put an indestructible counter on Tekuthal. ({U/P} can be paid with either {U} or 2 life.)"
  ]

def tezzeretsGambit : CardDef :=
  fromOracle [
    "Tezzeret's Gambit",
    "{3}{U/P}",
    "Sorcery",
    "({U/P} can be paid with either {U} or 2 life.)",
    "Draw two cards, then proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def theGitrogMonster : CardDef :=
  fromOracle [
    "The Gitrog Monster",
    "{3}{B}{G}",
    "Legendary Creature — Frog Horror",
    "6/6",
    "Deathtouch",
    "At the beginning of your upkeep, sacrifice The Gitrog Monster unless you sacrifice a land.",
    "You may play an additional land on each of your turns.",
    "Whenever one or more land cards are put into your graveyard from anywhere, draw a card."
  ]

def theMycosynthGardens : CardDef :=
  fromOracle [
    "The Mycosynth Gardens",
    "Land — Sphere",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color.",
    "{X}, {T}: This land becomes a copy of target nontoken artifact you control with mana value X."
  ]

def thoughtMonitor : CardDef :=
  fromOracle [
    "Thought Monitor",
    "{6}{U}",
    "Artifact Creature — Construct",
    "2/2",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "Flying",
    "When this creature enters, draw two cards."
  ]

def threefoldThunderhulk : CardDef :=
  fromOracle [
    "Threefold Thunderhulk",
    "{7}",
    "Artifact Creature — Gnome",
    "0/0",
    "This creature enters with three +1/+1 counters on it.",
    "Whenever this creature enters or attacks, create a number of 1/1 colorless Gnome artifact creature tokens equal to its power.",
    "{2}, Sacrifice another artifact: Put a +1/+1 counter on this creature."
  ]

def titanForge : CardDef :=
  fromOracle [
    "Titan Forge",
    "{3}",
    "Artifact",
    "{3}, {T}: Put a charge counter on this artifact.",
    "{T}, Remove three charge counters from this artifact: Create a 9/9 colorless Golem artifact creature token."
  ]

def titaniaProtectorOfArgoth : CardDef :=
  fromOracle [
    "Titania, Protector of Argoth",
    "{3}{G}{G}",
    "Legendary Creature — Elemental",
    "5/3",
    "When Titania enters, return target land card from your graveyard to the battlefield.",
    "Whenever a land you control is put into a graveyard from the battlefield, create a 5/3 green Elemental creature token."
  ]

def universalSurveillance : CardDef :=
  fromOracle [
    "Universal Surveillance",
    "{X}{U}{U}{U}",
    "Sorcery",
    "Improvise (Your artifacts can help cast this spell. Each artifact you tap after you're done activating mana abilities pays for {1}.)",
    "Draw X cards."
  ]

def uthrosResearchCraft : CardDef :=
  fromOracle [
    "Uthros Research Craft",
    "{2}{U}",
    "Artifact — Spacecraft",
    "Station (Tap another creature you control: Put charge counters equal to its power on this Spacecraft. Station only as a sorcery. It's an artifact creature at 12+.)",
    "3+ | Whenever you cast an artifact spell, draw a card. Put a charge counter on this Spacecraft.",
    "12+ | [0/8] Flying",
    "This Spacecraft gets +1/+0 for each artifact you control."
  ]

def uurgSpawnOfTurg : CardDef :=
  fromOracle [
    "Uurg, Spawn of Turg",
    "{B}{B}{G}",
    "Legendary Creature — Frog Beast",
    "*/5",
    "Uurg's power is equal to the number of land cards in your graveyard.",
    "At the beginning of your upkeep, surveil 1. (Look at the top card of your library. You may put that card into your graveyard.)",
    "{B}{G}, Sacrifice a land: You gain 2 life."
  ]

def wakeThePast : CardDef :=
  fromOracle [
    "Wake the Past",
    "{5}{R}{W}",
    "Sorcery",
    "Return all artifact cards from your graveyard to the battlefield. They gain haste until end of turn."
  ]

def wastes : CardDef :=
  fromOracle [
    "Wastes",
    "Basic Land",
    "{T}: Add {C}."
  ]

def windgracesJudgment : CardDef :=
  fromOracle [
    "Windgrace's Judgment",
    "{3}{B}{G}",
    "Instant",
    "For any number of opponents, destroy target nonland permanent that player controls."
  ]

def worldBreaker : CardDef :=
  fromOracle [
    "World Breaker",
    "{6}{G}",
    "Creature — Eldrazi",
    "5/7",
    "Devoid (This card has no color.)",
    "When you cast this spell, exile target artifact, enchantment, or land.",
    "Reach",
    "{2}{C}, Sacrifice a land: Return this card from your graveyard to your hand. ({C} represents colorless mana.)"
  ]

def worldsoulsRage : CardDef :=
  fromOracle [
    "Worldsoul's Rage",
    "{X}{R}{G}",
    "Sorcery",
    "Worldsoul's Rage deals X damage to any target. Put up to X land cards from your hand and/or graveyard onto the battlefield tapped."
  ]

/-- Every unique card in *Edge of Eternities Commander* (EOC). -/
def edgeOfEternitiesCommanderCards : Array CardDef := #[
  adarkarWastes,
  aftermathAnalyst,
  alibouAncientWitness,
  ancientDen,
  angelOfTheRuins,
  arcaneSignet,
  astralCornucopia,
  augurOfAutumn,
  balothPrime,
  battlefieldForge,
  beastWithin,
  bindingTheOldGods,
  blasphemousAct,
  bojukaBog,
  braidsArisenNightmare,
  buriedRuin,
  cabarettiCourtyard,
  canyonSlough,
  cascadeBluffs,
  centaurVinecrasher,
  chainReaction,
  chaosWarp,
  chromeHostSeedshark,
  cinderGlade,
  clifftopRetreat,
  cloudKey,
  commandTower,
  coretapper,
  crystallineCrawler,
  cultivate,
  cyberdriveAwakener,
  dakmorSalvage,
  darksteelReactor,
  deepglowSkate,
  depthshakerTitan,
  dispatch,
  empoweredAutogenerator,
  emryLurkerOfTheLoch,
  enthusiasticMechanaut,
  escapeToTheWilds,
  escapeTunnel,
  etchedOracle,
  etheriumSculptor,
  eumidianHatchery,
  eumidianWastewaker,
  evendoBrushrazer,
  everflowingChalice,
  evolvingWilds,
  exoticOrchard,
  experimentalAugury,
  explorationBroodship,
  fabledPassage,
  farseek,
  festeringThicket,
  formlessGenesis,
  fumigate,
  gavelOfTheRighteous,
  gazeOfGranite,
  glacialFortress,
  glitteringMassif,
  godEternalBontu,
  golemFoundry,
  greatFurnace,
  groundskeeper,
  hammerOfPurphoros,
  hangarbackWalker,
  harrow,
  hearthhullTheWorldseed,
  horizonExplorer,
  infernalGrasp,
  insightEngine,
  inspiritFlagshipVessel,
  irrigatedFarmland,
  jhoiraWeatherlightCaptain,
  juriMasterOfTheRevue,
  kappaCannoneer,
  karnsBastion,
  karplusanForest,
  kiloApogeeMind,
  korvoldFaeCursedKing,
  llanowarWastes,
  loamcrafterFaun,
  lonelySandbar,
  longRangeSensor,
  luxArtillery,
  luxCannon,
  maestrosTheater,
  mayhemDevil,
  mazirekKraulDeathPriest,
  mindlessAutomaton,
  moraugFuryOfAkoum,
  mountainValley,
  moxiteRefinery,
  multaniYavimayasAvatar,
  myriadLandscape,
  mysticMonastery,
  naturesLore,
  nightsWhisper,
  omnathLocusOfRage,
  oracleOfMulDaya,
  organicExtinction,
  patrollingPeacemaker,
  pentadPrism,
  pestInfestation,
  phyrexianMetamorph,
  planetaryAnnihilation,
  pullFromTomorrow,
  putrefy,
  radiantSummit,
  rakdosCharm,
  rampagingBaloths,
  razortideBridge,
  resourcefulDefense,
  ripplesOfPotential,
  riveteersOverlook,
  rockyTarPit,
  roilingRegrowth,
  ruggedPrairie,
  rustvaleBridge,
  satyrWayfinder,
  scouringSwarm,
  seatOfTheSynod,
  secludedSteppe,
  shelteredThicket,
  shivanReef,
  silverbluffBridge,
  skycloudExpanse,
  skyshroudClaim,
  smolderingMarsh,
  solRing,
  solarArray,
  soulOfWindgrace,
  soulGuideLantern,
  spireOfIndustry,
  splendidReclamation,
  springbloomDruid,
  sproutingGoblin,
  steelOverseer,
  sulfurFalls,
  sulfurousSprings,
  surgeConductor,
  swanSong,
  swordsToPlowshares,
  szarelGenesisShepherd,
  tearAsunder,
  tekuthalInquiryDominus,
  templeOfEnlightenment,
  templeOfEpiphany,
  templeOfTriumph,
  terramorphicExpanse,
  tezzeretsGambit,
  theGitrogMonster,
  theMycosynthGardens,
  thirstForKnowledge,
  thoughtMonitor,
  threefoldThunderhulk,
  thrummingbird,
  tirelessTracker,
  titanForge,
  titaniaProtectorOfArgoth,
  twilightMire,
  universalSurveillance,
  uthrosResearchCraft,
  uurgSpawnOfTurg,
  vernalFen,
  viridescentBog,
  wakeThePast,
  wastes,
  windgracesJudgment,
  worldBreaker,
  worldsoulsRage
]

end Mtg.Engine.Catalog
