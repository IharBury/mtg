import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Aetherdrift
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Bloomburrow Commander catalog

Oracle characteristics for every unique playable card in *Bloomburrow Commander*
(BLC). Each new card is defined by its official Gatherer Oracle text, and every
rules line is modeled: no card keeps a line as printed text. Reprints already
defined in earlier catalog modules are reused directly.

Source: Gatherer set `BLC` (https://gatherer.wizards.com/sets/BLC; 360 English
entries deduplicating to 312 unique Oracle cards: 111 new cards including 2
Adventure cards, plus 201 reprints).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def academyManufactor : CardDef :=
  fromOracle [
    "Academy Manufactor",
    "{3}",
    "Artifact Creature — Assembly-Worker",
    "1/3",
    "If you would create a Clue, Food, or Treasure token, instead create one of each."
  ]

def agateInstigator : CardDef :=
  fromOracle [
    "Agate Instigator",
    "{1}{R}",
    "Creature — Lizard Rogue",
    "1/3",
    "Offspring {1}{R} (You may pay an additional {1}{R} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "Whenever another creature you control enters, this creature deals 1 damage to each opponent."
  ]

def alchemistsTalent : CardDef :=
  fromOracle [
    "Alchemist's Talent",
    "{3}{R}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "When this Class enters, create two tapped Treasure tokens.",
    "{1}{R}: Level 2",
    "Treasures you control have \"{T}, Sacrifice this artifact: Add two mana of any one color.\"",
    "{4}{R}: Level 3",
    "Whenever you cast a spell, if mana from a Treasure was spent to cast it, this Class deals damage equal to that spell's mana value to each opponent."
  ]

def antQueen : CardDef :=
  fromOracle [
    "Ant Queen",
    "{3}{G}{G}",
    "Creature — Insect",
    "5/5",
    "{1}{G}: Create a 1/1 green Insect creature token."
  ]

def arthurMarigoldKnight : CardDef :=
  fromOracle [
    "Arthur, Marigold Knight",
    "{2}{U}{R}{W}",
    "Legendary Creature — Mouse Knight",
    "4/5",
    "Haste",
    "Whenever Arthur and at least one other creature attack, look at the top six cards of your library. You may put a creature card from among them onto the battlefield tapped and attacking. Put the rest on the bottom of your library in a random order. Return that creature to its owner's hand at end of combat."
  ]

def bairdStewardOfArgive : CardDef :=
  fromOracle [
    "Baird, Steward of Argive",
    "{2}{W}{W}",
    "Legendary Creature — Human Soldier",
    "2/4",
    "Vigilance",
    "Creatures can't attack you or planeswalkers you control unless their controller pays {1} for each of those creatures."
  ]

def belloBardOfTheBrambles : CardDef :=
  fromOracle [
    "Bello, Bard of the Brambles",
    "{1}{R}{G}",
    "Legendary Creature — Raccoon Bard",
    "3/3",
    "During your turn, each non-Equipment artifact and non-Aura enchantment you control with mana value 4 or greater is a 4/4 Elemental creature in addition to its other types and has indestructible, haste, and \"Whenever this creature deals combat damage to a player, draw a card.\""
  ]

def berserkersOnslaught : CardDef :=
  fromOracle [
    "Berserkers' Onslaught",
    "{3}{R}{R}",
    "Enchantment",
    "Attacking creatures you control have double strike."
  ]

def bidentOfThassa : CardDef :=
  fromOracle [
    "Bident of Thassa",
    "{2}{U}{U}",
    "Legendary Enchantment Artifact",
    "Whenever a creature you control deals combat damage to a player, you may draw a card.",
    "{1}{U}, {T}: Creatures your opponents control attack this turn if able."
  ]

def bladeSplicer : CardDef :=
  fromOracle [
    "Blade Splicer",
    "{2}{W}",
    "Creature — Phyrexian Human Artificer",
    "1/1",
    "When this creature enters, create a 3/3 colorless Phyrexian Golem artifact creature token.",
    "Golems you control have first strike."
  ]

def bloodrootApothecary : CardDef :=
  fromOracle [
    "Bloodroot Apothecary",
    "{2}{G}",
    "Creature — Squirrel Druid",
    "3/3",
    "Toxic 2 (Players dealt combat damage by this creature also get two poison counters. A player with ten or more poison counters loses the game.)",
    "When this creature enters, you and target opponent each create a Treasure token.",
    "Whenever an opponent sacrifices a noncreature token, that player gets two poison counters."
  ]

def bosssChauffeur : CardDef :=
  fromOracle [
    "Boss's Chauffeur",
    "{4}{W}",
    "Creature — Elf Citizen",
    "0/0",
    "This creature enters with a number of +1/+1 counters on it equal to one plus the number of other creatures you control.",
    "Alliance — Whenever another creature you control enters, put a +1/+1 counter on this creature.",
    "When this creature dies, create a 1/1 green and white Citizen creature token for each +1/+1 counter on it."
  ]

def brightcapBadger : CardDef :=
  fromOracle [
    "Brightcap Badger",
    "{3}{G}",
    "Creature — Badger Druid",
    "3/4",
    "Each Fungus and Saproling you control has \"{T}: Add {G}.\"",
    "At the beginning of your end step, create a 1/1 green Saproling creature token.",
    "//ADV//",
    "Fungus Frolic",
    "{2}{G}",
    "Instant — Adventure",
    "Create two 1/1 green Saproling creature tokens. (Then exile this card. You may cast the creature later from exile.)"
  ]

def calamityOfCinders : CardDef :=
  fromOracle [
    "Calamity of Cinders",
    "{5}{R}{R}",
    "Sorcery",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Calamity of Cinders deals 6 damage to each untapped creature."
  ]

def chatterfangSquirrelGeneral : CardDef :=
  fromOracle [
    "Chatterfang, Squirrel General",
    "{2}{G}",
    "Legendary Creature — Squirrel Warrior",
    "3/3",
    "Forestwalk (This creature can't be blocked as long as defending player controls a Forest.)",
    "If one or more tokens would be created under your control, those tokens plus that many 1/1 green Squirrel creature tokens are created instead.",
    "{B}, Sacrifice X Squirrels: Target creature gets +X/-X until end of turn."
  ]

def chitterspitter : CardDef :=
  fromOracle [
    "Chitterspitter",
    "{2}{G}",
    "Artifact",
    "At the beginning of your upkeep, you may sacrifice a token. If you do, put an acorn counter on this artifact.",
    "Squirrels you control get +1/+1 for each acorn counter on this artifact.",
    "{G}, {T}: Create a 1/1 green Squirrel creature token."
  ]

def circuitMender : CardDef :=
  fromOracle [
    "Circuit Mender",
    "{3}",
    "Artifact Creature — Insect",
    "2/3",
    "When this creature enters, you gain 2 life.",
    "When this creature leaves the battlefield, draw a card."
  ]

def coilingOracle : CardDef :=
  fromOracle [
    "Coiling Oracle",
    "{G}{U}",
    "Creature — Snake Elf Druid",
    "1/1",
    "When this creature enters, reveal the top card of your library. If it's a land card, put it onto the battlefield. Otherwise, put that card into your hand."
  ]

def communalBrewing : CardDef :=
  fromOracle [
    "Communal Brewing",
    "{2}{G}",
    "Enchantment",
    "When this enchantment enters, any number of target opponents each draw a card. Put an ingredient counter on this enchantment, then put an ingredient counter on it for each card drawn this way.",
    "Whenever you cast a creature spell, that creature enters with X additional +1/+1 counters on it, where X is the number of ingredient counters on this enchantment."
  ]

def copperlineGorge : CardDef :=
  fromOracle [
    "Copperline Gorge",
    "Land",
    "This land enters tapped unless you control two or fewer other lands.",
    "{T}: Add {R} or {G}."
  ]

def deepForestHermit : CardDef :=
  fromOracle [
    "Deep Forest Hermit",
    "{3}{G}{G}",
    "Creature — Elf Druid",
    "1/1",
    "Vanishing 3 (This creature enters with three time counters on it. At the beginning of your upkeep, remove a time counter from it. When the last is removed, sacrifice it.)",
    "When this creature enters, create four 1/1 green Squirrel creature tokens.",
    "Squirrels you control get +1/+1."
  ]

def dereviEmpyrialTactician : CardDef :=
  fromOracle [
    "Derevi, Empyrial Tactician",
    "{G}{W}{U}",
    "Legendary Creature — Bird Wizard",
    "2/3",
    "Flying",
    "When Derevi enters and whenever a creature you control deals combat damage to a player, you may tap or untap target permanent.",
    "{1}{G}{W}{U}: Put Derevi onto the battlefield from the command zone."
  ]

def devilishValet : CardDef :=
  fromOracle [
    "Devilish Valet",
    "{2}{R}",
    "Creature — Devil Warrior",
    "1/3",
    "Trample, haste",
    "Alliance — Whenever another creature you control enters, double this creature's power until end of turn."
  ]

def domriAnarchOfBolas : CardDef :=
  fromOracle [
    "Domri, Anarch of Bolas",
    "{1}{R}{G}",
    "Legendary Planeswalker — Domri",
    "Loyalty: 3",
    "Creatures you control get +1/+0.",
    "+1: Add {R} or {G}. Creature spells you cast this turn can't be countered.",
    "−2: Target creature you control fights target creature you don't control."
  ]

def echoingAssault : CardDef :=
  fromOracle [
    "Echoing Assault",
    "{4}{R}",
    "Enchantment",
    "Creature tokens you control have menace.",
    "Whenever you attack a player, choose target nontoken creature that's attacking that player. Create a token that's a copy of that creature, except it's 1/1. The token enters tapped and attacking that player. Sacrifice it at the beginning of the next end step."
  ]

def endRazeForerunners : CardDef :=
  fromOracle [
    "End-Raze Forerunners",
    "{5}{G}{G}{G}",
    "Creature — Boar",
    "7/7",
    "Vigilance, trample, haste",
    "When this creature enters, other creatures you control get +2/+2 and gain vigilance and trample until end of turn."
  ]

def esikasChariot : CardDef :=
  fromOracle [
    "Esika's Chariot",
    "{3}{G}",
    "Legendary Artifact — Vehicle",
    "4/4",
    "When Esika's Chariot enters, create two 2/2 green Cat creature tokens.",
    "Whenever Esika's Chariot attacks, create a token that's a copy of target token you control.",
    "Crew 4"
  ]

def evercoatUrsine : CardDef :=
  fromOracle [
    "Evercoat Ursine",
    "{4}{G}",
    "Creature — Elemental Bear",
    "6/5",
    "Trample",
    "Hideaway 3, hideaway 3 (When this creature enters, look at the top three cards of your library, exile one face down, then put the rest on the bottom in a random order. Then do it again.)",
    "Whenever this creature deals combat damage to a player, if there are cards exiled with it, you may play one of them without paying its mana cost."
  ]

def fishersTalent : CardDef :=
  fromOracle [
    "Fisher's Talent",
    "{2}{G}{U}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "At the beginning of your upkeep, look at the top card of your library. You may reveal it if it's a land card. Create a 1/1 blue Fish creature token if you revealed it this way. Then draw a card.",
    "{G}{U}: Level 2",
    "If you would create a Fish token, create a 3/3 blue Shark creature token instead.",
    "{2}{G}{U}: Level 3",
    "If you would create a Shark token, create an 8/8 blue Octopus creature token instead."
  ]

def flubsTheFool : CardDef :=
  fromOracle [
    "Flubs, the Fool",
    "{G}{U}{R}",
    "Legendary Creature — Frog Scout",
    "0/5",
    "You may play an additional land on each of your turns.",
    "Whenever you play a land or cast a spell, draw a card if you have no cards in hand. Otherwise, discard a card."
  ]

def fortuneTellersTalent : CardDef :=
  fromOracle [
    "Fortune Teller's Talent",
    "{U}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "You may look at the top card of your library any time.",
    "{3}{U}: Level 2",
    "As long as you've cast a spell this turn, you may play cards from the top of your library.",
    "{2}{U}: Level 3",
    "Spells you cast from anywhere other than your hand cost {2} less to cast."
  ]

def garrukCursedHuntsman : CardDef :=
  fromOracle [
    "Garruk, Cursed Huntsman",
    "{4}{B}{G}",
    "Legendary Planeswalker — Garruk",
    "Loyalty: 5",
    "0: Create two 2/2 black and green Wolf creature tokens with \"When this token dies, put a loyalty counter on each Garruk you control.\"",
    "−3: Destroy target creature. Draw a card.",
    "−6: You get an emblem with \"Creatures you control get +3/+3 and have trample.\""
  ]

def ghirapurOrrery : CardDef :=
  fromOracle [
    "Ghirapur Orrery",
    "{4}",
    "Artifact",
    "Each player may play an additional land on each of their turns.",
    "At the beginning of each player's upkeep, if that player has no cards in hand, that player draws three cards."
  ]

def gourmandsTalent : CardDef :=
  fromOracle [
    "Gourmand's Talent",
    "{G}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "During your turn, artifacts you control are Foods in addition to their other types and have \"{2}, {T}, Sacrifice this artifact: You gain 3 life.\"",
    "{2}{G}: Level 2",
    "Whenever you gain life for the first time each turn, create a 3/3 green Raccoon creature token.",
    "{3}{G}: Level 3",
    "Whenever you gain life for the first time each turn, put a +1/+1 counter on each creature you control."
  ]

def grothamaAllDevouring : CardDef :=
  fromOracle [
    "Grothama, All-Devouring",
    "{3}{G}{G}",
    "Legendary Creature — Wurm",
    "10/8",
    "Other creatures have \"Whenever this creature attacks, you may have it fight Grothama, All-Devouring.\"",
    "When Grothama leaves the battlefield, each player draws cards equal to the amount of damage dealt to Grothama this turn by sources they controlled."
  ]

def grumgullyTheGenerous : CardDef :=
  fromOracle [
    "Grumgully, the Generous",
    "{1}{R}{G}",
    "Legendary Creature — Goblin Shaman",
    "3/3",
    "Each other non-Human creature you control enters with an additional +1/+1 counter on it."
  ]

def gruulSignet : CardDef :=
  fromOracle [
    "Gruul Signet",
    "{2}",
    "Artifact",
    "{1}, {T}: Add {R}{G}."
  ]

def hangedExecutioner : CardDef :=
  fromOracle [
    "Hanged Executioner",
    "{2}{W}",
    "Creature — Spirit",
    "1/1",
    "Flying",
    "When this creature enters, create a 1/1 white Spirit creature token with flying.",
    "{3}{W}, Exile this creature: Exile target creature."
  ]

def hazelOfTheRootbloom : CardDef :=
  fromOracle [
    "Hazel of the Rootbloom",
    "{2}{B}{G}",
    "Legendary Creature — Squirrel Druid",
    "3/5",
    "{T}, Pay 2 life, Tap X untapped tokens you control: Add X mana in any combination of colors.",
    "At the beginning of your end step, create a token that's a copy of target token you control. If that token is a Squirrel, instead create two tokens that are copies of it."
  ]

def hazelsBrewmaster : CardDef :=
  fromOracle [
    "Hazel's Brewmaster",
    "{3}{B}",
    "Creature — Squirrel Warlock",
    "3/4",
    "Menace",
    "Whenever this creature enters or attacks, exile up to one target card from a graveyard and create a Food token.",
    "Foods you control have all activated abilities of all creature cards exiled with this creature."
  ]

def illusionistsGambit : CardDef :=
  fromOracle [
    "Illusionist's Gambit",
    "{2}{U}{U}",
    "Instant",
    "Cast this spell only during the declare blockers step on an opponent's turn.",
    "Remove all attacking creatures from combat and untap them. After this phase, there is an additional combat phase. Each of those creatures attacks that combat if able. They can't attack you or planeswalkers you control that combat."
  ]

def illusoryAmbusher : CardDef :=
  fromOracle [
    "Illusory Ambusher",
    "{4}{U}",
    "Creature — Cat Illusion",
    "4/1",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Whenever this creature is dealt damage, draw that many cards."
  ]

def inkEyesServantOfOni : CardDef :=
  fromOracle [
    "Ink-Eyes, Servant of Oni",
    "{4}{B}{B}",
    "Legendary Creature — Rat Ninja",
    "5/4",
    "Ninjutsu {3}{B}{B} ({3}{B}{B}, Return an unblocked attacker you control to hand: Put this card onto the battlefield from your hand tapped and attacking.)",
    "Whenever Ink-Eyes deals combat damage to a player, you may put target creature card from that player's graveyard onto the battlefield under your control.",
    "{1}{B}: Regenerate Ink-Eyes."
  ]

def insatiableFrugivore : CardDef :=
  fromOracle [
    "Insatiable Frugivore",
    "{3}{B}",
    "Creature — Rat Berserker",
    "2/4",
    "When this creature enters, create a Food token, then you may exile three cards from your graveyard. If you do, repeat this process.",
    "{3}{B}, Sacrifice X Foods: Creatures you control get +X/+0 and gain menace until end of turn."
  ]

def intellectualOffering : CardDef :=
  fromOracle [
    "Intellectual Offering",
    "{4}{U}",
    "Instant",
    "Choose an opponent. You and that player each draw three cards.",
    "Choose an opponent. Untap all nonland permanents you control and all nonland permanents that player controls."
  ]

def jaceTheMindSculptor : CardDef :=
  fromOracle [
    "Jace, the Mind Sculptor",
    "{2}{U}{U}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 3",
    "+2: Look at the top card of target player's library. You may put that card on the bottom of that player's library.",
    "0: Draw three cards, then put two cards from your hand on top of your library in any order.",
    "−1: Return target creature to its owner's hand.",
    "−12: Exile all cards from target player's library, then that player shuffles their hand into their library."
  ]

def jackedRabbit : CardDef :=
  fromOracle [
    "Jacked Rabbit",
    "{X}{1}{W}",
    "Creature — Rabbit Warrior",
    "1/2",
    "Ravenous (This creature enters with X +1/+1 counters on it. If X is 5 or more, draw a card when it enters.)",
    "Whenever this creature attacks, create a number of 1/1 white Rabbit creature tokens equal to this creature's power."
  ]

def jolraelMwonvuliRecluse : CardDef :=
  fromOracle [
    "Jolrael, Mwonvuli Recluse",
    "{1}{G}",
    "Legendary Creature — Human Druid",
    "1/2",
    "Whenever you draw your second card each turn, create a 2/2 green Cat creature token.",
    "{4}{G}{G}: Until end of turn, creatures you control have base power and toughness X/X, where X is the number of cards in your hand."
  ]

def junkWinder : CardDef :=
  fromOracle [
    "Junk Winder",
    "{5}{U}{U}",
    "Creature — Serpent",
    "5/6",
    "Affinity for tokens (This spell costs {1} less to cast for each token you control.)",
    "Whenever a token you control enters, tap target nonland permanent an opponent controls. It doesn't untap during its controller's next untap step."
  ]

def kalonianHydra : CardDef :=
  fromOracle [
    "Kalonian Hydra",
    "{3}{G}{G}",
    "Creature — Hydra",
    "0/0",
    "Trample",
    "This creature enters with four +1/+1 counters on it.",
    "Whenever this creature attacks, double the number of +1/+1 counters on each creature you control."
  ]

def kodamaOfTheEastTree : CardDef :=
  fromOracle [
    "Kodama of the East Tree",
    "{4}{G}{G}",
    "Legendary Creature — Spirit",
    "6/6",
    "Reach",
    "Whenever another permanent you control enters, if it wasn't put onto the battlefield with this ability, you may put a permanent card with equal or lesser mana value from your hand onto the battlefield.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def kwainItinerantMeddler : CardDef :=
  fromOracle [
    "Kwain, Itinerant Meddler",
    "{W}{U}",
    "Legendary Creature — Rabbit Wizard",
    "1/3",
    "{T}: Each player may draw a card, then each player who drew a card this way gains 1 life."
  ]

def kykarWindsFury : CardDef :=
  fromOracle [
    "Kykar, Wind's Fury",
    "{1}{U}{R}{W}",
    "Legendary Creature — Bird Wizard",
    "3/3",
    "Flying",
    "Whenever you cast a noncreature spell, create a 1/1 white Spirit creature token with flying.",
    "Sacrifice a Spirit: Add {R}."
  ]

def lilianaOfTheDarkRealms : CardDef :=
  fromOracle [
    "Liliana of the Dark Realms",
    "{2}{B}{B}",
    "Legendary Planeswalker — Liliana",
    "Loyalty: 3",
    "+1: Search your library for a Swamp card, reveal it, put it into your hand, then shuffle.",
    "−3: Target creature gets +X/+X or -X/-X until end of turn, where X is the number of Swamps you control.",
    "−6: You get an emblem with \"Swamps you control have '{T}: Add {B}{B}{B}{B}.'\""
  ]

def llanowarLoamspeaker : CardDef :=
  fromOracle [
    "Llanowar Loamspeaker",
    "{1}{G}",
    "Creature — Elf Druid",
    "1/3",
    "{T}: Add one mana of any color.",
    "{T}: Target land you control becomes a 3/3 Elemental creature with haste until end of turn. It's still a land. Activate only as a sorcery."
  ]

def loyalWarhound : CardDef :=
  fromOracle [
    "Loyal Warhound",
    "{1}{W}",
    "Creature — Dog",
    "3/1",
    "Vigilance",
    "When this creature enters, if an opponent controls more lands than you, search your library for a basic Plains card, put it onto the battlefield tapped, then shuffle."
  ]

def marrowGnawer : CardDef :=
  fromOracle [
    "Marrow-Gnawer",
    "{3}{B}{B}",
    "Legendary Creature — Rat Rogue",
    "2/3",
    "All Rats have fear.",
    "{T}, Sacrifice a Rat: Create X 1/1 black Rat creature tokens, where X is the number of Rats you control."
  ]

def moonstoneEulogist : CardDef :=
  fromOracle [
    "Moonstone Eulogist",
    "{3}{B}{B}",
    "Creature — Bat Warlock",
    "4/4",
    "Flying",
    "Whenever a creature an opponent controls dies, you create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")",
    "Whenever you sacrifice an artifact, put a +1/+1 counter on this creature and you gain 1 life."
  ]

def mrFoxglove : CardDef :=
  fromOracle [
    "Mr. Foxglove",
    "{2}{G}{W}{U}",
    "Legendary Creature — Fox Rogue",
    "3/5",
    "Lifelink",
    "Whenever Mr. Foxglove attacks, draw cards equal to the number of cards in defending player's hand minus the number of cards in your hand. If you didn't draw cards this way, you may put a creature card from your hand onto the battlefield."
  ]

def msBumbleflower : CardDef :=
  fromOracle [
    "Ms. Bumbleflower",
    "{1}{G}{W}{U}",
    "Legendary Creature — Rabbit Citizen",
    "1/5",
    "Vigilance",
    "Whenever you cast a spell, target opponent draws a card. Put a +1/+1 counter on target creature. It gains flying until end of turn. If this is the second time this ability has resolved this turn, you draw two cards."
  ]

def murmuration : CardDef :=
  fromOracle [
    "Murmuration",
    "{4}{W}",
    "Enchantment",
    "Birds you control get +1/+1 and have vigilance.",
    "At the beginning of your end step, for each spell you've cast this turn, create a 1/2 blue Bird creature token with flying named Storm Crow."
  ]

def nadiersNightblade : CardDef :=
  fromOracle [
    "Nadier's Nightblade",
    "{2}{B}",
    "Creature — Elf Warrior",
    "1/3",
    "Whenever a token you control leaves the battlefield, each opponent loses 1 life and you gain 1 life."
  ]

def nestedShambler : CardDef :=
  fromOracle [
    "Nested Shambler",
    "{B}",
    "Creature — Zombie",
    "1/1",
    "When this creature dies, create X tapped 1/1 green Squirrel creature tokens, where X is this creature's power."
  ]

def nissaWhoShakesTheWorld : CardDef :=
  fromOracle [
    "Nissa, Who Shakes the World",
    "{3}{G}{G}",
    "Legendary Planeswalker — Nissa",
    "Loyalty: 5",
    "Whenever you tap a Forest for mana, add an additional {G}.",
    "+1: Put three +1/+1 counters on up to one target noncreature land you control. Untap it. It becomes a 0/0 Elemental creature with vigilance and haste that's still a land.",
    "−8: You get an emblem with \"Lands you control have indestructible.\" Search your library for any number of Forest cards, put them onto the battlefield tapped, then shuffle."
  ]

def octomancer : CardDef :=
  fromOracle [
    "Octomancer",
    "{3}{G}{U}",
    "Creature — Frog Druid",
    "3/3",
    "Gift an Octopus (You may promise an opponent a gift as you cast this spell. If you do, when it enters, they create an 8/8 blue Octopus creature token.)",
    "At the beginning of each end step, create a token that's a copy of target creature token that entered the battlefield this turn."
  ]

def ogreSlumlord : CardDef :=
  fromOracle [
    "Ogre Slumlord",
    "{3}{B}{B}",
    "Creature — Ogre Rogue",
    "3/3",
    "Whenever another nontoken creature dies, you may create a 1/1 black Rat creature token.",
    "Rats you control have deathtouch."
  ]

def perchProtection : CardDef :=
  fromOracle [
    "Perch Protection",
    "{4}{W}{W}",
    "Instant",
    "Gift an extra turn (You may promise an opponent a gift as you cast this spell. If you do, they take an extra turn after this one.)",
    "Create four 2/2 blue Bird creature tokens with flying. If the gift was promised, all permanents you control phase out, and until your next turn, your life total can't change and you gain protection from everything.",
    "Exile Perch Protection."
  ]

def plaguecrafter : CardDef :=
  fromOracle [
    "Plaguecrafter",
    "{2}{B}",
    "Creature — Human Shaman",
    "3/2",
    "When this creature enters, each player sacrifices a creature or planeswalker of their choice. Each player who can't discards a card."
  ]

def poisonTipArcher : CardDef :=
  fromOracle [
    "Poison-Tip Archer",
    "{2}{B}{G}",
    "Creature — Elf Archer",
    "2/3",
    "Reach (This creature can block creatures with flying.)",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "Whenever another creature dies, each opponent loses 1 life."
  ]

def pollywogProdigy : CardDef :=
  fromOracle [
    "Pollywog Prodigy",
    "{1}{U}",
    "Creature — Frog Wizard",
    "1/3",
    "Evolve (Whenever a creature you control enters, if that creature has greater power or toughness than this creature, put a +1/+1 counter on this creature.)",
    "Whenever an opponent casts a noncreature spell with mana value less than this creature's power, draw a card."
  ]

def prosperousBandit : CardDef :=
  fromOracle [
    "Prosperous Bandit",
    "{2}{R}",
    "Creature — Raccoon Rogue",
    "2/2",
    "Offspring {1} (You may pay an additional {1} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "First strike",
    "Whenever this creature deals combat damage to a player, create that many tapped Treasure tokens."
  ]

def prosperousInnkeeper : CardDef :=
  fromOracle [
    "Prosperous Innkeeper",
    "{1}{G}",
    "Creature — Halfling Citizen",
    "1/1",
    "When this creature enters, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Whenever another creature you control enters, you gain 1 life."
  ]

def pyreswipeHawk : CardDef :=
  fromOracle [
    "Pyreswipe Hawk",
    "{3}{R}{R}",
    "Creature — Elemental Bird",
    "4/4",
    "Flying, haste",
    "Whenever this creature attacks, it gets +X/+0 until end of turn, where X is the greatest mana value among artifacts you control.",
    "Whenever you expend 6, gain control of up to one target artifact for as long as you control this creature. (You expend 6 as you spend your sixth total mana to cast spells during a turn.)"
  ]

def rainOfRiches : CardDef :=
  fromOracle [
    "Rain of Riches",
    "{3}{R}{R}",
    "Enchantment",
    "When this enchantment enters, create two Treasure tokens.",
    "The first spell you cast each turn that mana from a Treasure was spent to cast has cascade. (When you cast the spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order.)"
  ]

def rapidAugmenter : CardDef :=
  fromOracle [
    "Rapid Augmenter",
    "{1}{U}{R}",
    "Creature — Otter Artificer",
    "1/3",
    "Haste",
    "Whenever another creature you control with base power 1 enters, it gains haste until end of turn.",
    "Whenever another creature you control enters, if it wasn't cast, put a +1/+1 counter on this creature and this creature can't be blocked this turn."
  ]

def ravenousSquirrel : CardDef :=
  fromOracle [
    "Ravenous Squirrel",
    "{B/G}",
    "Creature — Squirrel",
    "1/1",
    "Whenever you sacrifice an artifact or creature, put a +1/+1 counter on this creature.",
    "{1}{B}{G}, Sacrifice an artifact or creature: You gain 1 life and draw a card."
  ]

def realmCloakedGiant : CardDef :=
  fromOracle [
    "Realm-Cloaked Giant",
    "{5}{W}{W}",
    "Creature — Giant",
    "7/7",
    "Vigilance",
    "//ADV//",
    "Cast Off",
    "{3}{W}{W}",
    "Sorcery — Adventure",
    "Destroy all non-Giant creatures. (Then exile this card. You may cast the creature later from exile.)"
  ]

def riotControl : CardDef :=
  fromOracle [
    "Riot Control",
    "{2}{W}",
    "Instant",
    "You gain 1 life for each creature your opponents control. Prevent all damage that would be dealt to you this turn."
  ]

def rollingHamsphere : CardDef :=
  fromOracle [
    "Rolling Hamsphere",
    "{7}",
    "Artifact — Vehicle",
    "4/4",
    "This Vehicle gets +1/+1 for each Hamster you control.",
    "Whenever this Vehicle attacks, create three 1/1 red Hamster creature tokens, then it deals X damage to any target, where X is the number of Hamsters you control.",
    "Crew 3"
  ]

def rootcastApprenticeship : CardDef :=
  fromOracle [
    "Rootcast Apprenticeship",
    "{3}{G}",
    "Sorcery",
    "Choose three. You may choose the same mode more than once.",
    "• Put two +1/+1 counters on target creature.",
    "• Create a token that's a copy of target token you control.",
    "• Target player creates a 1/1 green Squirrel creature token.",
    "• Target opponent sacrifices a nontoken artifact of their choice."
  ]

def roseRoomTreasurer : CardDef :=
  fromOracle [
    "Rose Room Treasurer",
    "{3}{R}",
    "Creature — Ogre Warrior",
    "4/3",
    "Alliance — Whenever another creature you control enters, create a Treasure token if this is the first or second time this ability has resolved this turn. Otherwise, you may pay {X}. When you do, this creature deals X damage to any target."
  ]

def rowdyResearch : CardDef :=
  fromOracle [
    "Rowdy Research",
    "{6}{U}",
    "Instant",
    "This spell costs {1} less to cast for each creature that attacked this turn.",
    "Draw three cards."
  ]

def scurryOfSquirrels : CardDef :=
  fromOracle [
    "Scurry of Squirrels",
    "{2}{G}",
    "Creature — Squirrel Scout",
    "2/2",
    "Myriad, myriad (Whenever this creature attacks, for each opponent other than defending player, you may create a token that's a copy of this creature that's tapped and attacking that player or a planeswalker they control. Then do it again. Exile the tokens at end of combat.)",
    "Whenever this creature deals combat damage to a player, put a +1/+1 counter on target creature you control."
  ]

def seachromeCoast : CardDef :=
  fromOracle [
    "Seachrome Coast",
    "Land",
    "This land enters tapped unless you control two or fewer other lands.",
    "{T}: Add {W} or {U}."
  ]

def selvalaExplorerReturned : CardDef :=
  fromOracle [
    "Selvala, Explorer Returned",
    "{1}{G}{W}",
    "Legendary Creature — Elf Scout",
    "2/4",
    "Parley — {T}: Each player reveals the top card of their library. For each nonland card revealed this way, add {G} and you gain 1 life. Then each player draws a card. (Activate only as an instant.)"
  ]

def shieldBroker : CardDef :=
  fromOracle [
    "Shield Broker",
    "{3}{U}{U}",
    "Creature — Octopus Advisor",
    "3/4",
    "When this creature enters, put a shield counter on target noncommander creature you don't control. You gain control of that creature for as long as it has a shield counter on it. (If it would be dealt damage or destroyed, remove a shield counter from it instead.)"
  ]

def simicAscendancy : CardDef :=
  fromOracle [
    "Simic Ascendancy",
    "{G}{U}",
    "Enchantment",
    "{1}{G}{U}: Put a +1/+1 counter on target creature you control.",
    "Whenever one or more +1/+1 counters are put on a creature you control, put that many growth counters on this enchantment.",
    "At the beginning of your upkeep, if this enchantment has twenty or more growth counters on it, you win the game."
  ]

def skyfisherSpider : CardDef :=
  fromOracle [
    "Skyfisher Spider",
    "{2}{B}{G}",
    "Creature — Spider",
    "3/3",
    "Reach",
    "When this creature enters, you may sacrifice another creature. When you do, destroy target nonland permanent.",
    "When this creature dies, you may gain 1 life for each creature card in your graveyard. If you do, exile this card from your graveyard."
  ]

def spineOfIshSah : CardDef :=
  fromOracle [
    "Spine of Ish Sah",
    "{7}",
    "Artifact",
    "When this artifact enters, destroy target permanent.",
    "When this artifact is put into a graveyard from the battlefield, return it to its owner's hand."
  ]

def sporeFrog : CardDef :=
  fromOracle [
    "Spore Frog",
    "{G}",
    "Creature — Frog",
    "1/1",
    "Sacrifice this creature: Prevent all combat damage that would be dealt this turn."
  ]

def squirrelMob : CardDef :=
  fromOracle [
    "Squirrel Mob",
    "{1}{G}{G}",
    "Creature — Squirrel",
    "2/2",
    "This creature gets +1/+1 for each other Squirrel on the battlefield."
  ]

def squirrelNest : CardDef :=
  fromOracle [
    "Squirrel Nest",
    "{1}{G}{G}",
    "Enchantment — Aura",
    "Enchant land",
    "Enchanted land has \"{T}: Create a 1/1 green Squirrel creature token.\""
  ]

def squirrelSovereign : CardDef :=
  fromOracle [
    "Squirrel Sovereign",
    "{1}{G}",
    "Creature — Squirrel Noble",
    "2/2",
    "Other Squirrels you control get +1/+1."
  ]

def starstorm : CardDef :=
  fromOracle [
    "Starstorm",
    "{X}{R}{R}",
    "Instant",
    "Starstorm deals X damage to each creature.",
    "Cycling {3} ({3}, Discard this card: Draw a card.)"
  ]

def steelburrChampion : CardDef :=
  fromOracle [
    "Steelburr Champion",
    "{2}{W}",
    "Creature — Mouse Soldier",
    "1/1",
    "Offspring {1}{W} (You may pay an additional {1}{W} as you cast this spell. If you do, when this creature enters, create a 1/1 token copy of it.)",
    "Vigilance",
    "Whenever an opponent casts a noncreature spell, put a +1/+1 counter on this creature."
  ]

def stormOfSouls : CardDef :=
  fromOracle [
    "Storm of Souls",
    "{4}{W}{W}",
    "Sorcery",
    "Return all creature cards from your graveyard to the battlefield. Each of them is a 1/1 Spirit with flying in addition to its other types. Exile Storm of Souls."
  ]

def sunbirdsInvocation : CardDef :=
  fromOracle [
    "Sunbird's Invocation",
    "{5}{R}",
    "Enchantment",
    "Whenever you cast a spell from your hand, reveal the top X cards of your library, where X is that spell's mana value. You may cast a spell with mana value X or less from among cards revealed this way without paying its mana cost. Put the rest on the bottom of your library in a random order."
  ]

def swarmyardMassacre : CardDef :=
  fromOracle [
    "Swarmyard Massacre",
    "{3}{B}{B}",
    "Sorcery",
    "Create two 1/1 green Squirrel creature tokens. Then each creature that isn't an Insect, Rat, Spider, or Squirrel gets -1/-1 until end of turn for each creature you control that's an Insect, Rat, Spider, or Squirrel."
  ]

def swordOfTheSqueak : CardDef :=
  fromOracle [
    "Sword of the Squeak",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 for each creature you control with base power or toughness 1.",
    "Whenever a Hamster, Mouse, Rat, or Squirrel you control enters, you may attach this Equipment to that creature.",
    "Equip {2}"
  ]

def temptWithBunnies : CardDef :=
  fromOracle [
    "Tempt with Bunnies",
    "{2}{W}",
    "Sorcery",
    "Tempting Offer — Draw a card and create a 1/1 white Rabbit creature token. Then each opponent may draw a card and create a 1/1 white Rabbit creature token. For each opponent who does, you draw a card and you create a 1/1 white Rabbit creature token."
  ]

def temptWithDiscovery : CardDef :=
  fromOracle [
    "Tempt with Discovery",
    "{3}{G}",
    "Sorcery",
    "Tempting offer — Search your library for a land card and put it onto the battlefield. Each opponent may search their library for a land card and put it onto the battlefield. For each opponent who searches a library this way, search your library for a land card and put it onto the battlefield. Then each player who searched a library this way shuffles."
  ]

def tenuousTruce : CardDef :=
  fromOracle [
    "Tenuous Truce",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant opponent",
    "At the beginning of enchanted opponent's end step, you and that player each draw a card.",
    "When you attack enchanted opponent or a planeswalker they control or when they attack you or a planeswalker you control, sacrifice this Aura."
  ]

def theOddAcornGang : CardDef :=
  fromOracle [
    "The Odd Acorn Gang",
    "{3}{B}{G}",
    "Legendary Creature — Squirrel Warrior",
    "5/5",
    "Reach, menace, trample",
    "Squirrels you control have \"{T}: Target Squirrel gets +2/+2 and gains trample until end of turn. Activate only as a sorcery.\"",
    "Whenever one or more Squirrels you control deal combat damage to a player, draw a card."
  ]

def thopterEngineer : CardDef :=
  fromOracle [
    "Thopter Engineer",
    "{2}{R}",
    "Creature — Human Artificer",
    "1/3",
    "When this creature enters, create a 1/1 colorless Thopter artifact creature token with flying.",
    "Artifact creatures you control have haste. (They can attack and {T} as soon as they come under your control.)"
  ]

def trailtrackerScout : CardDef :=
  fromOracle [
    "Trailtracker Scout",
    "{1}{G}",
    "Creature — Raccoon Scout",
    "1/3",
    "{T}: Add one mana of any color.",
    "Whenever you expend 8, return up to one target permanent card from your graveyard to your hand. (You expend 8 as you spend your eighth total mana to cast spells during a turn.)"
  ]

def triskaidekaphile : CardDef :=
  fromOracle [
    "Triskaidekaphile",
    "{1}{U}",
    "Creature — Human Wizard",
    "1/3",
    "You have no maximum hand size.",
    "At the beginning of your upkeep, if you have exactly thirteen cards in your hand, you win the game.",
    "{3}{U}: Draw a card."
  ]

def twentyToedToad : CardDef :=
  fromOracle [
    "Twenty-Toed Toad",
    "{3}{U}",
    "Creature — Frog Wizard",
    "3/3",
    "Your maximum hand size is twenty.",
    "Whenever you attack with two or more creatures, put a +1/+1 counter on this creature and draw a card.",
    "Whenever this creature attacks, you win the game if there are twenty or more counters on it or you have twenty or more cards in hand."
  ]

def wildsearScouringMaw : CardDef :=
  fromOracle [
    "Wildsear, Scouring Maw",
    "{3}{R}{G}",
    "Legendary Creature — Elemental Wolf",
    "6/6",
    "Trample",
    "Enchantment spells you cast from your hand have cascade. (Whenever you cast an enchantment spell from your hand, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order.)"
  ]

def wizardClass : CardDef :=
  fromOracle [
    "Wizard Class",
    "{U}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "You have no maximum hand size.",
    "{2}{U}: Level 2",
    "When this Class becomes level 2, draw two cards.",
    "{4}{U}: Level 3",
    "Whenever you draw a card, put a +1/+1 counter on target creature you control."
  ]

def wolfwillowHaven : CardDef :=
  fromOracle [
    "Wolfwillow Haven",
    "{1}{G}",
    "Enchantment — Aura",
    "Enchant land",
    "Whenever enchanted land is tapped for mana, its controller adds an additional {G}.",
    "{4}{G}, Sacrifice this Aura: Create a 2/2 green Wolf creature token. Activate only during your turn."
  ]

def zinniaValleysVoice : CardDef :=
  fromOracle [
    "Zinnia, Valley's Voice",
    "{U}{R}{W}",
    "Legendary Creature — Bird Bard",
    "1/3",
    "Flying",
    "Zinnia gets +X/+0, where X is the number of other creatures you control with base power 1.",
    "Creature spells you cast gain offspring {2} as you cast them. (You may pay an additional {2} as you cast a creature spell. If you do, when that creature enters, create a 1/1 token copy of it.)"
  ]

/-- Every unique playable card in *Bloomburrow Commander* (BLC). -/
def bloomburrowCommanderCards : Array CardDef := #[
  abrade,
  academyManufactor,
  adarkarWastes,
  aetherChanneler,
  aetherize,
  agateInstigator,
  alchemistsTalent,
  anOfferYouCantRefuse,
  angelOfTheRuins,
  antQueen,
  arastaOfTheEndlessWeb,
  arcaneSignet,
  arthurMarigoldKnight,
  azoriusSignet,
  bairdStewardOfArgive,
  balefulStrix,
  barrenMoor,
  bastionOfRemembrance,
  battlefieldForge,
  beastWithin,
  beastmasterAscension,
  beledrosWitherbloom,
  belloBardOfTheBrambles,
  berserkersOnslaught,
  bidentOfThassa,
  bigScore,
  bindingTheOldGods,
  birdsOfParadise,
  bladeSplicer,
  blasphemousAct,
  bloodrootApothecary,
  bodyOfKnowledge,
  bojukaBog,
  bootleggersStash,
  borosSignet,
  bosssChauffeur,
  brightcapBadger,
  brokenWings,
  brushland,
  burnishedHart,
  calamityOfCinders,
  canopyVista,
  cascadeBluffs,
  castleArdenvale,
  casualtiesOfWar,
  chaosWarp,
  chartACourse,
  chasmSkulker,
  chatterfangSquirrelGeneral,
  chatterstorm,
  chitteringWitch,
  chitterspitter,
  cinderGlade,
  circuitMender,
  clifftopRetreat,
  cloudblazer,
  coilingOracle,
  combatCelebrant,
  commandTower,
  communalBrewing,
  copperlineGorge,
  covetedJewel,
  cultivate,
  curiosityCrafter,
  cutADeal,
  deadlyDispute,
  decimate,
  decreeOfPain,
  deepForestHermit,
  dereviEmpyrialTactician,
  devilishValet,
  domriAnarchOfBolas,
  duskDawn,
  echoingAssault,
  elspethSunsChampion,
  endRazeForerunners,
  esikasChariot,
  etaliPrimalStorm,
  evercoatUrsine,
  evolvingWilds,
  exoticOrchard,
  explore,
  faeburrowElder,
  farseek,
  fellwarStone,
  ferrousLake,
  fishersTalent,
  floodedGrove,
  flubsTheFool,
  forgottenAncient,
  forgottenCave,
  fortuneTellersTalent,
  gameTrail,
  garruksPackleader,
  garruksUprising,
  garrukCursedHuntsman,
  generousGift,
  ghaltaPrimalHunger,
  ghirapurOrrery,
  gildedGoose,
  gildedLotus,
  glacialFortress,
  golgariRotFarm,
  golgariSignet,
  goreclawTerrorOfQalSisma,
  gourmandsTalent,
  gratuitousViolence,
  greaterGood,
  grimBackwoods,
  grothamaAllDevouring,
  grumgullyTheGenerous,
  gruulSignet,
  gruulTurf,
  hangedExecutioner,
  harmonize,
  hauntedMire,
  haywireMite,
  hazelOfTheRootbloom,
  hazelsBrewmaster,
  hedronArchive,
  helmOfTheHost,
  hinterlandHarbor,
  hoofprintsOfTheStag,
  idolOfOblivion,
  illusionistsGambit,
  illusoryAmbusher,
  infernoTitan,
  inkEyesServantOfOni,
  insatiableFrugivore,
  inspiringOverseer,
  intellectualOffering,
  ishaiOjutaiDragonspeaker,
  izzetSignet,
  jaceTheMindSculptor,
  jackedRabbit,
  jazalGoldmane,
  jolraelMwonvuliRecluse,
  jungleHollow,
  junkWinder,
  kalonianHydra,
  karnTheGreatCreator,
  karplusanForest,
  kodamaOfTheEastTree,
  kwainItinerantMeddler,
  kykarWindsFury,
  lilianaOfTheDarkRealms,
  llanowarLoamspeaker,
  llanowarWastes,
  loranOfTheThirdPath,
  lotusCobra,
  loyalWarhound,
  luminousBroodmoth,
  maelstromPulse,
  managorgerHydra,
  mangaraTheDiplomat,
  marrowGnawer,
  martialCoup,
  martialImpetus,
  maskwoodNexus,
  mindStone,
  moldervineReclamation,
  moonstoneEulogist,
  morbidOpportunist,
  mossfireValley,
  mosswortBridge,
  mrFoxglove,
  msBumbleflower,
  murmuration,
  mysticMonastery,
  nadiersNightblade,
  narsetParterOfVeils,
  necroblossomSnarl,
  nestedShambler,
  nissaWhoShakesTheWorld,
  octomancer,
  ogreSlumlord,
  oranRiefTheVastwood,
  ornithopterOfParadise,
  outpostSiege,
  overflowingBasin,
  pathOfAncestry,
  pathOfDiscovery,
  pathToExile,
  perchProtection,
  perplexingTest,
  plaguecrafter,
  plumbTheForbidden,
  poisonTipArcher,
  pollywogProdigy,
  prairieStream,
  primevalBounty,
  promiseOfLoyalty,
  prosperousBandit,
  prosperousInnkeeper,
  psychosisCrawler,
  pullFromTomorrow,
  putrefy,
  pyreswipeHawk,
  ragingRavine,
  rainOfRiches,
  rampagingBaloths,
  rampantGrowth,
  rapidAugmenter,
  rapidHybridization,
  ravenousSquirrel,
  razorvergeThicket,
  realmCloakedGiant,
  reliquaryTower,
  restorationAngel,
  riotControl,
  rishkarPeemaRenegade,
  ritesOfFlourishing,
  rollingHamsphere,
  rootboundCrag,
  rootcastApprenticeship,
  roseRoomTreasurer,
  rowdyResearch,
  ruggedPrairie,
  sakuraTribeElder,
  sawInHalf,
  scurryOfSquirrels,
  seachromeCoast,
  seasideCitadel,
  secondHarvest,
  secretRendezvous,
  selflessSpirit,
  selvalaExplorerReturned,
  shamanicRevelation,
  shelteredThicket,
  shieldBroker,
  shivanReef,
  siegeGangCommander,
  simicAscendancy,
  skullclamp,
  skyclaveApparition,
  skycloudExpanse,
  skyfisherSpider,
  solRing,
  solemnSimulacrum,
  sphinxOfEnlightenment,
  spineOfIshSah,
  spiritedCompanion,
  sporeFrog,
  squirrelMob,
  squirrelNest,
  squirrelSovereign,
  starstorm,
  steelburrChampion,
  stolenByTheFae,
  stormOfSouls,
  sulfurFalls,
  sunTitan,
  sunbirdsInvocation,
  sungrassPrairie,
  sunpetalGrove,
  sunscorchRegent,
  sunscorchedDivide,
  swarmyard,
  swarmyardMassacre,
  swiftfootBoots,
  swordOfTheSqueak,
  swordsToPlowshares,
  taintedWood,
  talismanOfImpulse,
  talismanOfResilience,
  tamiyoFieldResearcher,
  tearAsunder,
  teferiTimeRaveler,
  templeOfAbandon,
  templeOfEnlightenment,
  templeOfEpiphany,
  templeOfMalady,
  templeOfMystery,
  templeOfPlenty,
  templeOfTriumph,
  temptWithBunnies,
  temptWithDiscovery,
  tendershootDryad,
  tenuousTruce,
  terramorphicExpanse,
  tetsukoUmezawaFugitive,
  theGitrogMonster,
  theOddAcornGang,
  thickestInTheThicket,
  thopterEngineer,
  thoughtVessel,
  thranDynamo,
  thrivingBluff,
  thrivingGrove,
  thrivingHeath,
  thrivingIsle,
  timeWipe,
  tirelessProvisioner,
  toskiBearerOfSecrets,
  trailtrackerScout,
  tranquilThicket,
  triskaidekaphile,
  twentyToedToad,
  twilightMire,
  unnaturalGrowth,
  viridescentBog,
  warstormSurge,
  wildsearScouringMaw,
  windgracesJudgment,
  wizardClass,
  woeStrider,
  wolfwillowHaven,
  woodedRidgeline,
  woodlandCemetery,
  yavimayaCoast,
  zinniaValleysVoice,
  zulaportCutthroat
]

end Mtg.Engine.Catalog
