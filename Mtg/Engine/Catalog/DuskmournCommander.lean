import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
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
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Duskmourn: House of Horror Commander catalog

Oracle characteristics for every unique playable card (including Archenemy
schemes) in *Duskmourn: House of Horror Commander* (DSC). Each new card is
defined by its official Gatherer Oracle text, and every rules line is modeled:
no card keeps a line as printed text. Reprints already defined in earlier
catalog modules are reused directly.

Source: Gatherer set `DSC` (https://gatherer.wizards.com/sets/DSC; 379 English
entries deduplicating to 346 unique Oracle cards: 191 new cards including 5 Room
split cards, 1 Adventure card, and 40 Archenemy Scheme cards, plus 155 reprints).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aPremonitionOfYourDemise : CardDef :=
  fromOracle [
    "A Premonition of Your Demise",
    "Scheme",
    "When you set this scheme in motion, reveal the top two cards of your library and put them into your hand. When you reveal one or more nonland cards this way, this scheme deals damage equal to their total mana value to any target."
  ]

def aesiTyrantOfGyreStrait : CardDef :=
  fromOracle [
    "Aesi, Tyrant of Gyre Strait",
    "{4}{G}{U}",
    "Legendary Creature — Serpent",
    "5/5",
    "You may play an additional land on each of your turns.",
    "Landfall — Whenever a land you control enters, you may draw a card."
  ]

def aminatousAugury : CardDef :=
  fromOracle [
    "Aminatou's Augury",
    "{6}{U}{U}",
    "Sorcery",
    "Exile the top eight cards of your library. You may put a land card from among them onto the battlefield. Until end of turn, for each nonland card type, you may cast a spell of that type from among the exiled cards without paying its mana cost."
  ]

def aminatouVeilPiercer : CardDef :=
  fromOracle [
    "Aminatou, Veil Piercer",
    "{1}{W}{U}{B}",
    "Legendary Creature — Human Wizard",
    "2/4",
    "At the beginning of your upkeep, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "Each enchantment card in your hand has miracle. Its miracle cost is equal to its mana cost reduced by {4}. (You may cast a card for its miracle cost when you draw it if it's the first card you drew this turn.)"
  ]

def ancientCellarspawn : CardDef :=
  fromOracle [
    "Ancient Cellarspawn",
    "{1}{B}{B}",
    "Enchantment Creature — Horror",
    "3/3",
    "Each spell you cast that's a Demon, Horror, or Nightmare costs {1} less to cast.",
    "Whenever you cast a spell, if the amount of mana spent to cast it was less than its mana value, target opponent loses life equal to the difference."
  ]

def archetypeOfImagination : CardDef :=
  fromOracle [
    "Archetype of Imagination",
    "{4}{U}{U}",
    "Enchantment Creature — Human Wizard",
    "3/2",
    "Creatures you control have flying.",
    "Creatures your opponents control lose flying and can't have or gain flying."
  ]

def arixmethesSlumberingIsle : CardDef :=
  fromOracle [
    "Arixmethes, Slumbering Isle",
    "{2}{G}{U}",
    "Legendary Creature — Kraken",
    "12/12",
    "Arixmethes enters tapped with five slumber counters on it.",
    "As long as Arixmethes has a slumber counter on it, it's a land. (It's not a creature.)",
    "Whenever you cast a spell, you may remove a slumber counter from Arixmethes.",
    "{T}: Add {G}{U}."
  ]

def arvinoxTheMindFlail : CardDef :=
  fromOracle [
    "Arvinox, the Mind Flail",
    "{4}{B}{B}{B}",
    "Legendary Enchantment Creature — Horror",
    "9/9",
    "Arvinox isn't a creature unless you control three or more permanents you don't own.",
    "At the beginning of your end step, exile the bottom card of each opponent's library face down. For as long as those cards remain exiled, you may look at them, you may cast permanent spells from among them, and you may spend mana as though it were mana of any color to cast those spells."
  ]

def ashayaSoulOfTheWild : CardDef :=
  fromOracle [
    "Ashaya, Soul of the Wild",
    "{3}{G}{G}",
    "Legendary Creature — Elemental",
    "*/*",
    "Ashaya's power and toughness are each equal to the number of lands you control.",
    "Nontoken creatures you control are Forest lands in addition to their other types. (They're still affected by summoning sickness.)"
  ]

def athreosShroudVeiled : CardDef :=
  fromOracle [
    "Athreos, Shroud-Veiled",
    "{4}{W}{B}",
    "Legendary Enchantment Creature — God",
    "4/7",
    "Indestructible",
    "As long as your devotion to white and black is less than seven, Athreos isn't a creature.",
    "At the beginning of your end step, put a coin counter on another target creature.",
    "Whenever a creature with a coin counter on it dies or is put into exile, return that card to the battlefield under your control."
  ]

def auramancer : CardDef :=
  fromOracle [
    "Auramancer",
    "{2}{W}",
    "Creature — Human Wizard",
    "2/2",
    "When this creature enters, you may return target enchantment card from your graveyard to your hand."
  ]

def azoriusChancery : CardDef :=
  fromOracle [
    "Azorius Chancery",
    "Land",
    "This land enters tapped.",
    "When this land enters, return a land you control to its owner's hand.",
    "{T}: Add {W}{U}."
  ]

def barbflareGremlin : CardDef :=
  fromOracle [
    "Barbflare Gremlin",
    "{3}{R}",
    "Creature — Gremlin",
    "3/2",
    "First strike, haste",
    "Whenever a player taps a land for mana, if this creature is tapped, that player adds one mana of any type that land produced. Then that land deals 1 damage to that player."
  ]

def beanstalkGiant : CardDef :=
  fromOracle [
    "Beanstalk Giant",
    "{6}{G}",
    "Creature — Giant",
    "*/*",
    "Beanstalk Giant's power and toughness are each equal to the number of lands you control.",
    "//ADV//",
    "Fertile Footsteps",
    "{2}{G}",
    "Sorcery — Adventure",
    "Search your library for a basic land card, put it onto the battlefield, then shuffle. (Then exile this card. You may cast the creature later from exile.)"
  ]

def beholdThePowerOfDestruction : CardDef :=
  fromOracle [
    "Behold the Power of Destruction",
    "Scheme",
    "When you set this scheme in motion, destroy all nonland permanents target opponent controls."
  ]

def blackcleaveCliffs : CardDef :=
  fromOracle [
    "Blackcleave Cliffs",
    "Land",
    "This land enters tapped unless you control two or fewer other lands.",
    "{T}: Add {B} or {R}."
  ]

def bloodPact : CardDef :=
  fromOracle [
    "Blood Pact",
    "{2}{B}",
    "Instant",
    "Target player draws two cards and loses 2 life."
  ]

def bloodSeeker : CardDef :=
  fromOracle [
    "Blood Seeker",
    "{1}{B}",
    "Creature — Vampire Shaman",
    "1/1",
    "Whenever a creature an opponent controls enters, you may have that player lose 1 life."
  ]

def bodyOfKnowledge : CardDef :=
  fromOracle [
    "Body of Knowledge",
    "{3}{U}{U}",
    "Creature — Avatar",
    "*/*",
    "Body of Knowledge's power and toughness are each equal to the number of cards in your hand.",
    "You have no maximum hand size.",
    "Whenever this creature is dealt damage, draw that many cards."
  ]

def brainstone : CardDef :=
  fromOracle [
    "Brainstone",
    "{1}",
    "Artifact",
    "{2}, {T}, Sacrifice this artifact: Draw three cards, then put two cards from your hand on top of your library in any order."
  ]

def brashTaunter : CardDef :=
  fromOracle [
    "Brash Taunter",
    "{4}{R}",
    "Creature — Goblin",
    "1/1",
    "Indestructible",
    "Whenever this creature is dealt damage, it deals that much damage to target opponent.",
    "{2}{R}, {T}: This creature fights another target creature."
  ]

def carrionGrub : CardDef :=
  fromOracle [
    "Carrion Grub",
    "{3}{B}",
    "Creature — Insect",
    "0/5",
    "This creature gets +X/+0, where X is the greatest power among creature cards in your graveyard.",
    "When this creature enters, mill four cards. (Put the top four cards of your library into your graveyard.)"
  ]

def castleVantress : CardDef :=
  fromOracle [
    "Castle Vantress",
    "Land",
    "This land enters tapped unless you control an Island.",
    "{T}: Add {U}.",
    "{2}{U}{U}, {T}: Scry 2."
  ]

def cemeteryTampering : CardDef :=
  fromOracle [
    "Cemetery Tampering",
    "{2}{B}",
    "Enchantment",
    "Hideaway 5 (When this enchantment enters, look at the top five cards of your library, exile one face down, then put the rest on the bottom in a random order.)",
    "At the beginning of your upkeep, you may mill three cards. Then if there are twenty or more cards in your graveyard, you may play the exiled card without paying its mana cost."
  ]

def chaosIsMyPlaything : CardDef :=
  fromOracle [
    "Chaos Is My Plaything",
    "Scheme",
    "When you set this scheme in motion, for each opponent, exile target permanent that player controls. Then each player reveals cards from the top of their library until they reveal a permanent card, puts it onto the battlefield, and puts the rest on the bottom of their library in a random order."
  ]

def chooseYourChampion : CardDef :=
  fromOracle [
    "Choose Your Champion",
    "Scheme",
    "When you set this scheme in motion, target opponent chooses a player. Until your next turn, only you and the chosen player can cast spells and attack with creatures."
  ]

def chooseYourDemise : CardDef :=
  fromOracle [
    "Choose Your Demise",
    "Scheme",
    "When you set this scheme in motion, look at the top four cards of your library and separate them into a face-down pile and a face-up pile. An opponent chooses one of those piles. Put the cards in that pile into your hand and the rest on the bottom of your library in any order."
  ]

def citanulHierophants : CardDef :=
  fromOracle [
    "Citanul Hierophants",
    "{3}{G}",
    "Creature — Human Druid",
    "3/2",
    "Creatures you control have \"{T}: Add {G}.\""
  ]

def convertToSlime : CardDef :=
  fromOracle [
    "Convert to Slime",
    "{3}{B}{G}",
    "Sorcery",
    "Destroy up to one target artifact, up to one target creature, and up to one target enchantment.",
    "Delirium — Then if there are four or more card types among cards in your graveyard, create an X/X green Ooze creature token, where X is the total mana value of permanents destroyed this way."
  ]

def crampedVentsAccessMaze : CardDef :=
  fromOracle [
    "Cramped Vents",
    "{3}{B}",
    "Enchantment — Room",
    "When you unlock this door, this Room deals 6 damage to target creature an opponent controls. You gain life equal to the excess damage dealt this way.",
    "//SPLIT//",
    "Access Maze",
    "{5}{B}{B}",
    "Enchantment — Room",
    "Once during each of your turns, you may cast a spell from your hand by paying life equal to its mana value rather than paying its mana cost."
  ]

def cryptGhast : CardDef :=
  fromOracle [
    "Crypt Ghast",
    "{3}{B}",
    "Creature — Spirit",
    "2/2",
    "Extort (Whenever you cast a spell, you may pay {W/B}. If you do, each opponent loses 1 life and you gain that much life.)",
    "Whenever you tap a Swamp for mana, add an additional {B}."
  ]

def curatorBeastie : CardDef :=
  fromOracle [
    "Curator Beastie",
    "{4}{G}{G}",
    "Creature — Beast",
    "6/6",
    "Reach",
    "Colorless creatures you control enter with two additional +1/+1 counters on them.",
    "Whenever this creature enters or attacks, manifest dread. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def darkWingsBringYourDownfall : CardDef :=
  fromOracle [
    "Dark Wings Bring Your Downfall",
    "Ongoing Scheme",
    "(An ongoing scheme remains face up until it's abandoned.)",
    "Whenever you attack, create a 5/5 black Demon creature token with flying that's tapped and attacking.",
    "At the beginning of each end step, if two or more creatures died under your control this turn, abandon this scheme."
  ]

def darkmossBridge : CardDef :=
  fromOracle [
    "Darkmoss Bridge",
    "Artifact Land",
    "This land enters tapped.",
    "Indestructible",
    "{T}: Add {B} or {G}."
  ]

def deadbridgeChant : CardDef :=
  fromOracle [
    "Deadbridge Chant",
    "{4}{B}{G}",
    "Enchantment",
    "When this enchantment enters, mill ten cards.",
    "At the beginning of your upkeep, choose a card at random in your graveyard. If it's a creature card, put it onto the battlefield. Otherwise, put it into your hand."
  ]

def deathcapCultivator : CardDef :=
  fromOracle [
    "Deathcap Cultivator",
    "{1}{G}",
    "Creature — Human Druid",
    "2/1",
    "{T}: Add {B} or {G}.",
    "Delirium — This creature has deathtouch as long as there are four or more card types among cards in your graveyard."
  ]

def deathmistRaptor : CardDef :=
  fromOracle [
    "Deathmist Raptor",
    "{1}{G}{G}",
    "Creature — Dinosaur Beast",
    "3/3",
    "Deathtouch",
    "Whenever a permanent you control is turned face up, you may return this card from your graveyard to the battlefield face up or face down.",
    "Megamorph {4}{G} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its megamorph cost and put a +1/+1 counter on it.)"
  ]

def deathreapRitual : CardDef :=
  fromOracle [
    "Deathreap Ritual",
    "{2}{B}{G}",
    "Enchantment",
    "Morbid — At the beginning of each end step, if a creature died this turn, you may draw a card."
  ]

def delugeOfDoom : CardDef :=
  fromOracle [
    "Deluge of Doom",
    "{2}{B}",
    "Sorcery",
    "All creatures get -X/-X until end of turn, where X is the number of card types among cards in your graveyard."
  ]

def demolisherSpawn : CardDef :=
  fromOracle [
    "Demolisher Spawn",
    "{5}{G}{G}",
    "Enchantment Creature — Horror",
    "7/7",
    "Trample, haste",
    "Delirium — Whenever this creature attacks, if there are four or more card types among cards in your graveyard, other attacking creatures get +4/+4 until end of turn."
  ]

def demonOfFatesDesign : CardDef :=
  fromOracle [
    "Demon of Fate's Design",
    "{4}{B}{B}",
    "Enchantment Creature — Demon",
    "6/6",
    "Flying, trample",
    "Once during each of your turns, you may cast an enchantment spell by paying life equal to its mana value rather than paying its mana cost.",
    "{2}{B}, Sacrifice another enchantment: This creature gets +X/+0 until end of turn, where X is the sacrificed enchantment's mana value."
  ]

def demonicCovenant : CardDef :=
  fromOracle [
    "Demonic Covenant",
    "{4}{B}{B}",
    "Kindred Enchantment — Demon",
    "Whenever one or more Demons you control attack a player, you draw a card and lose 1 life.",
    "At the beginning of your end step, create a 5/5 black Demon creature token with flying, then mill two cards. If two cards that share all their card types were milled this way, sacrifice this enchantment."
  ]

def diabolicVision : CardDef :=
  fromOracle [
    "Diabolic Vision",
    "{U}{B}",
    "Sorcery",
    "Look at the top five cards of your library. Put one of them into your hand and the rest on top of your library in any order."
  ]

def dimirAqueduct : CardDef :=
  fromOracle [
    "Dimir Aqueduct",
    "Land",
    "This land enters tapped.",
    "When this land enters, return a land you control to its owner's hand.",
    "{T}: Add {U}{B}."
  ]

def disorientingChoice : CardDef :=
  fromOracle [
    "Disorienting Choice",
    "{3}{G}",
    "Sorcery",
    "For each opponent, choose up to one target artifact or enchantment that player controls. For each permanent chosen this way, its controller may exile it. Then if one or more of the chosen permanents are still on the battlefield, you search your library for up to that many land cards, put them onto the battlefield tapped, then shuffle."
  ]

def dreamEater : CardDef :=
  fromOracle [
    "Dream Eater",
    "{4}{U}{U}",
    "Creature — Nightmare Sphinx",
    "4/3",
    "Flash",
    "Flying",
    "When this creature enters, surveil 4. When you do, you may return target nonland permanent an opponent controls to its owner's hand. (To surveil 4, look at the top four cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def enchantersBane : CardDef :=
  fromOracle [
    "Enchanter's Bane",
    "{1}{R}",
    "Enchantment",
    "At the beginning of your end step, target enchantment deals damage equal to its mana value to its controller unless that player sacrifices it."
  ]

def entreatTheAngels : CardDef :=
  fromOracle [
    "Entreat the Angels",
    "{X}{X}{W}{W}{W}",
    "Sorcery",
    "Create X 4/4 white Angel creature tokens with flying.",
    "Miracle {X}{W}{W} (You may cast this card for its miracle cost when you draw it if it's the first card you drew this turn.)"
  ]

def exhume : CardDef :=
  fromOracle [
    "Exhume",
    "{1}{B}",
    "Sorcery",
    "Each player puts a creature card from their graveyard onto the battlefield."
  ]

def experimentalLabStaffRoom : CardDef :=
  fromOracle [
    "Experimental Lab",
    "{3}{G}",
    "Enchantment — Room",
    "When you unlock this door, manifest dread, then put two +1/+1 counters and a trample counter on that creature.",
    "//SPLIT//",
    "Staff Room",
    "{2}{G}",
    "Enchantment — Room",
    "Whenever a creature you control deals combat damage to a player, turn that creature face up or put a +1/+1 counter on it."
  ]

def fateUnraveler : CardDef :=
  fromOracle [
    "Fate Unraveler",
    "{3}{B}",
    "Enchantment Creature — Hag",
    "3/4",
    "Whenever an opponent draws a card, this creature deals 1 damage to that player."
  ]

def fearMyAuthority : CardDef :=
  fromOracle [
    "Fear My Authority",
    "Ongoing Scheme",
    "(An ongoing scheme remains face up until it's abandoned.)",
    "Creatures you control get +2/+2 and have fear. (They can't be blocked except by artifact creatures and/or black creatures.)",
    "At the beginning of your upkeep, abandon this scheme unless you discard a card or pay 3 life."
  ]

def fearOfSleepParalysis : CardDef :=
  fromOracle [
    "Fear of Sleep Paralysis",
    "{5}{U}",
    "Enchantment Creature — Nightmare",
    "6/6",
    "Flying",
    "Eerie — Whenever this creature or another enchantment you control enters and whenever you fully unlock a Room, tap up to one target creature and put a stun counter on it.",
    "Stun counters can't be removed from permanents your opponents control. (They won't untap if they have stun counters.)"
  ]

def florianVoldarenScion : CardDef :=
  fromOracle [
    "Florian, Voldaren Scion",
    "{1}{B}{R}",
    "Legendary Creature — Vampire Noble",
    "3/3",
    "First strike",
    "At the beginning of each of your postcombat main phases, look at the top X cards of your library, where X is the total amount of life your opponents lost this turn. Exile one of those cards and put the rest on the bottom of your library in a random order. You may play the exiled card this turn."
  ]

def giantAdephage : CardDef :=
  fromOracle [
    "Giant Adephage",
    "{5}{G}{G}",
    "Creature — Insect",
    "7/7",
    "Trample",
    "Whenever this creature deals combat damage to a player, create a token that's a copy of this creature."
  ]

def gigglingSkitterspike : CardDef :=
  fromOracle [
    "Giggling Skitterspike",
    "{4}",
    "Artifact Creature — Toy",
    "1/1",
    "Indestructible",
    "Whenever this creature attacks, blocks, or becomes the target of a spell, it deals damage equal to its power to each opponent.",
    "{5}: Monstrosity 5. (If this creature isn't monstrous, put five +1/+1 counters on it and it becomes monstrous.)"
  ]

def gleefulArsonist : CardDef :=
  fromOracle [
    "Gleeful Arsonist",
    "{2}{R}",
    "Creature — Human Wizard",
    "1/2",
    "Whenever an opponent casts a noncreature spell, this creature deals damage equal to its power to that player.",
    "Undying (When this creature dies, if it had no +1/+1 counters on it, return it to the battlefield under its owner's control with a +1/+1 counter on it.)"
  ]

def glitchInterpreter : CardDef :=
  fromOracle [
    "Glitch Interpreter",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/3",
    "When this creature enters, if you control no face-down permanents, return this creature to its owner's hand and manifest dread.",
    "Whenever one or more colorless creatures you control deal combat damage to a player, draw a card."
  ]

def gnarlwoodDryad : CardDef :=
  fromOracle [
    "Gnarlwood Dryad",
    "{G}",
    "Creature — Dryad Horror",
    "1/1",
    "Deathtouch",
    "Delirium — This creature gets +2/+2 as long as there are four or more card types among cards in your graveyard."
  ]

def golgariSignet : CardDef :=
  fromOracle [
    "Golgari Signet",
    "{2}",
    "Artifact",
    "{1}, {T}: Add {B}{G}."
  ]

def goryosVengeance : CardDef :=
  fromOracle [
    "Goryo's Vengeance",
    "{1}{B}",
    "Instant — Arcane",
    "Return target legendary creature card from your graveyard to the battlefield. That creature gains haste. Exile it at the beginning of the next end step.",
    "Splice onto Arcane {2}{B} (As you cast an Arcane spell, you may reveal this card from your hand and pay its splice cost. If you do, add this card's effects to that spell.)"
  ]

def greaterTanuki : CardDef :=
  fromOracle [
    "Greater Tanuki",
    "{4}{G}{G}",
    "Enchantment Creature — Dog",
    "6/5",
    "Trample",
    "Channel — {2}{G}, Discard this card: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def grimFlayer : CardDef :=
  fromOracle [
    "Grim Flayer",
    "{B}{G}",
    "Creature — Human Warrior",
    "2/2",
    "Trample",
    "Whenever this creature deals combat damage to a player, surveil 3. (Look at the top three cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "Delirium — This creature gets +2/+2 as long as there are four or more card types among cards in your graveyard."
  ]

def gristTheHungerTide : CardDef :=
  fromOracle [
    "Grist, the Hunger Tide",
    "{1}{B}{G}",
    "Legendary Planeswalker — Grist",
    "Loyalty: 3",
    "As long as Grist isn't on the battlefield, it's a 1/1 Insect creature in addition to its other types.",
    "+1: Create a 1/1 black and green Insect creature token, then mill a card. If an Insect card was milled this way, put a loyalty counter on Grist and repeat this process.",
    "−2: You may sacrifice a creature. When you do, destroy target creature or planeswalker.",
    "−5: Each opponent loses life equal to the number of creature cards in your graveyard."
  ]

def halimarDepths : CardDef :=
  fromOracle [
    "Halimar Depths",
    "Land",
    "This land enters tapped.",
    "When this land enters, look at the top three cards of your library, then put them back in any order.",
    "{T}: Add {U}."
  ]

def hallOfHeliodsGenerosity : CardDef :=
  fromOracle [
    "Hall of Heliod's Generosity",
    "Legendary Land",
    "{T}: Add {C}.",
    "{1}{W}, {T}: Put target enchantment card from your graveyard on top of your library."
  ]

def harshMentor : CardDef :=
  fromOracle [
    "Harsh Mentor",
    "{1}{R}",
    "Creature — Human Cleric",
    "2/2",
    "Whenever an opponent activates an ability of an artifact, creature, or land on the battlefield, if it isn't a mana ability, this creature deals 2 damage to that player."
  ]

def hydraOmnivore : CardDef :=
  fromOracle [
    "Hydra Omnivore",
    "{4}{G}{G}",
    "Creature — Hydra",
    "8/8",
    "Whenever this creature deals combat damage to an opponent, it deals that much damage to each other opponent."
  ]

def iAmDuskmourn : CardDef :=
  fromOracle [
    "I Am Duskmourn",
    "Ongoing Scheme",
    "(An ongoing scheme remains face up until it's abandoned.)",
    "At the beginning of your end step, you may cast a spell from your hand without paying its mana cost. If you do, abandon this scheme."
  ]

def iAmNeverAlone : CardDef :=
  fromOracle [
    "I Am Never Alone",
    "Scheme",
    "When you set this scheme in motion, create a token that's a copy of your commander, except it's not legendary."
  ]

def iAmUntouchable : CardDef :=
  fromOracle [
    "I Am Untouchable",
    "Ongoing Scheme",
    "(An ongoing scheme remains face up until it's abandoned.)",
    "You and permanents you control have hexproof.",
    "When combat damage is dealt to you, create a 4/4 colorless Scarecrow artifact creature token with vigilance, then abandon this scheme."
  ]

def iCallForSlaughter : CardDef :=
  fromOracle [
    "I Call for Slaughter",
    "Scheme",
    "When you set this scheme in motion, create three 1/1 red Devil creature tokens with \"When this token dies, it deals 1 damage to any target.\" They gain haste until end of turn. If a source you control would deal damage this turn, it deals that much damage plus 1 instead."
  ]

def iWillSavorYourAgony : CardDef :=
  fromOracle [
    "I Will Savor Your Agony",
    "Scheme",
    "When you set this scheme in motion, choose three. You may choose the same mode more than once.",
    "• Destroy target creature.",
    "• Target player draws a card.",
    "• Target player gains 5 life."
  ]

def inscriptionOfAbundance : CardDef :=
  fromOracle [
    "Inscription of Abundance",
    "{1}{G}",
    "Instant",
    "Kicker {2}{G}",
    "Choose one. If this spell was kicked, choose any number instead.",
    "• Put two +1/+1 counters on target creature.",
    "• Target player gains X life, where X is the greatest power among creatures they control.",
    "• Target creature you control fights target creature you don't control."
  ]

def intoThePit : CardDef :=
  fromOracle [
    "Into the Pit",
    "{2}{B}",
    "Enchantment",
    "You may look at the top card of your library any time.",
    "You may cast spells from the top of your library by sacrificing a nonland permanent in addition to paying their other costs."
  ]

def ishkanahGrafwidow : CardDef :=
  fromOracle [
    "Ishkanah, Grafwidow",
    "{4}{G}",
    "Legendary Creature — Spider",
    "3/5",
    "Reach",
    "Delirium — When Ishkanah enters, if there are four or more card types among cards in your graveyard, create three 1/2 green Spider creature tokens with reach.",
    "{6}{B}: Target opponent loses 1 life for each Spider you control."
  ]

def kaervekTheMerciless : CardDef :=
  fromOracle [
    "Kaervek the Merciless",
    "{5}{B}{R}",
    "Legendary Creature — Human Shaman",
    "5/4",
    "Whenever an opponent casts a spell, Kaervek deals damage equal to that spell's mana value to any target."
  ]

def kardurDoomscourge : CardDef :=
  fromOracle [
    "Kardur, Doomscourge",
    "{2}{B}{R}",
    "Legendary Creature — Demon Berserker",
    "4/3",
    "When Kardur enters, until your next turn, creatures your opponents control attack each combat if able and attack a player other than you if able.",
    "Whenever an attacking creature dies, each opponent loses 1 life and you gain 1 life."
  ]

def kederektParasite : CardDef :=
  fromOracle [
    "Kederekt Parasite",
    "{B}",
    "Creature — Horror",
    "1/1",
    "Whenever an opponent draws a card, if you control a red permanent, you may have this creature deal 1 damage to that player."
  ]

def kefnetTheMindful : CardDef :=
  fromOracle [
    "Kefnet the Mindful",
    "{2}{U}",
    "Legendary Creature — God",
    "5/5",
    "Flying, indestructible",
    "Kefnet can't attack or block unless you have seven or more cards in hand.",
    "{3}{U}: Draw a card, then you may return a land you control to its owner's hand."
  ]

def kheruSpellsnatcher : CardDef :=
  fromOracle [
    "Kheru Spellsnatcher",
    "{3}{U}",
    "Creature — Snake Wizard",
    "3/3",
    "Morph {4}{U}{U} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its morph cost.)",
    "When this creature is turned face up, counter target spell. If that spell is countered this way, exile it instead of putting it into its owner's graveyard. You may cast that card without paying its mana cost for as long as it remains exiled."
  ]

def kianneCorruptedMemory : CardDef :=
  fromOracle [
    "Kianne, Corrupted Memory",
    "{2}{G}{U}",
    "Legendary Creature — Illusion",
    "2/2",
    "As long as Kianne's power is even, you may cast noncreature spells as though they had flash.",
    "As long as Kianne's power is odd, you may cast creature spells as though they had flash.",
    "Whenever you draw a card, put a +1/+1 counter on Kianne."
  ]

def kneelBeforeMyLegions : CardDef :=
  fromOracle [
    "Kneel Before My Legions",
    "Scheme",
    "When you set this scheme in motion, choose one —",
    "• Create a 4/4 colorless Scarecrow artifact creature token with vigilance.",
    "• Creatures you control get +3/+3 and gain vigilance and trample until end of turn."
  ]

def leechriddenSwamp : CardDef :=
  fromOracle [
    "Leechridden Swamp",
    "Land — Swamp",
    "({T}: Add {B}.)",
    "This land enters tapped.",
    "{B}, {T}: Each opponent loses 1 life. Activate only if you control two or more black permanents."
  ]

def lifeInsurance : CardDef :=
  fromOracle [
    "Life Insurance",
    "{3}{W}{B}",
    "Enchantment",
    "Extort (Whenever you cast a spell, you may pay {W/B}. If you do, each opponent loses 1 life and you gain that much life.)",
    "Whenever a nontoken creature dies, you lose 1 life and create a Treasure token."
  ]

def maskOfGriselbrand : CardDef :=
  fromOracle [
    "Mask of Griselbrand",
    "{1}{B}{B}",
    "Legendary Artifact — Equipment",
    "Equipped creature has flying and lifelink.",
    "Whenever equipped creature dies, you may pay X life, where X is its power. If you do, draw X cards.",
    "Equip {3}"
  ]

def mesaEnchantress : CardDef :=
  fromOracle [
    "Mesa Enchantress",
    "{1}{W}{W}",
    "Creature — Human Druid",
    "0/2",
    "Whenever you cast an enchantment spell, you may draw a card."
  ]

def metamorphosisFanatic : CardDef :=
  fromOracle [
    "Metamorphosis Fanatic",
    "{4}{B}{B}",
    "Creature — Human Cleric",
    "4/4",
    "Lifelink",
    "When this creature enters, return up to one target creature card from your graveyard to the battlefield with a lifelink counter on it.",
    "Miracle {1}{B} (You may cast this card for its miracle cost when you draw it if it's the first card you drew this turn.)"
  ]

def mineIsTheOnlyTruth : CardDef :=
  fromOracle [
    "Mine Is the Only Truth",
    "Ongoing Scheme",
    "(An ongoing scheme remains face up until it's abandoned.)",
    "Whenever a player casts a spell, you draw a card.",
    "At the beginning of your upkeep, if you drew a card last turn, abandon this scheme."
  ]

def mirrormade : CardDef :=
  fromOracle [
    "Mirrormade",
    "{1}{U}{U}",
    "Enchantment",
    "You may have this enchantment enter as a copy of any artifact or enchantment on the battlefield."
  ]

def moldgrafMonstrosity : CardDef :=
  fromOracle [
    "Moldgraf Monstrosity",
    "{4}{G}{G}{G}",
    "Creature — Insect",
    "8/8",
    "Trample",
    "When this creature dies, exile it, then return two creature cards at random from your graveyard to the battlefield."
  ]

def moonBlessedCleric : CardDef :=
  fromOracle [
    "Moon-Blessed Cleric",
    "{2}{W}",
    "Creature — Human Elf Cleric",
    "3/2",
    "Divine Intervention — When this creature enters, you may search your library for an enchantment card, reveal it, then shuffle and put that card on top."
  ]

def mulch : CardDef :=
  fromOracle [
    "Mulch",
    "{1}{G}",
    "Sorcery",
    "Reveal the top four cards of your library. Put all land cards revealed this way into your hand and the rest into your graveyard."
  ]

def myChampionStandsSupreme : CardDef :=
  fromOracle [
    "My Champion Stands Supreme",
    "Ongoing Scheme",
    "(An ongoing scheme remains face up until it's abandoned.)",
    "Your commander has ward {2}.",
    "Whenever your commander attacks, put two +1/+1 counters on it.",
    "When your commander leaves the battlefield, abandon this scheme."
  ]

def myCrushingMasterstroke : CardDef :=
  fromOracle [
    "My Crushing Masterstroke",
    "Scheme",
    "When you set this scheme in motion, gain control of all nonland permanents your opponents control until end of turn. Untap those permanents. They gain haste until end of turn. Each of them attacks its owner this turn if able."
  ]

def myFollowersAscend : CardDef :=
  fromOracle [
    "My Followers Ascend",
    "Scheme",
    "When you set this scheme in motion, put five +1/+1 counters on a creature you control and it gains flying and vigilance until end of turn. If you control no creatures, instead create a 4/4 colorless Scarecrow artifact creature token with vigilance."
  ]

def myLaughterEchoes : CardDef :=
  fromOracle [
    "My Laughter Echoes",
    "Ongoing Scheme",
    "(An ongoing scheme remains face up until it's abandoned.)",
    "Whenever you set a non-ongoing scheme in motion, you may abandon this scheme. If you do, set that scheme in motion again."
  ]

def myTendrilsRunDeep : CardDef :=
  fromOracle [
    "My Tendrils Run Deep",
    "Ongoing Scheme",
    "(An ongoing scheme remains face up until it's abandoned.)",
    "You may play an additional land on each of your turns.",
    "At the beginning of your end step, if you control six or more lands, draw two cards, then abandon this scheme."
  ]

def myWealthWillBuryYou : CardDef :=
  fromOracle [
    "My Wealth Will Bury You",
    "Scheme",
    "When you set this scheme in motion, create a number of Treasure tokens equal to the number of artifacts and enchantments your opponents control. If they control fewer than four artifacts and enchantments, create four Treasure tokens instead. (Treasure tokens are artifacts with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def myWillIsIrresistible : CardDef :=
  fromOracle [
    "My Will Is Irresistible",
    "Scheme",
    "When you set this scheme in motion, choose up to three nonland permanents you don't control. Target opponent chooses one of those permanents. You gain control of the rest."
  ]

def myWingsEnfoldAll : CardDef :=
  fromOracle [
    "My Wings Enfold All",
    "Scheme",
    "When you set this scheme in motion, choose one —",
    "• Draw two cards.",
    "• Until end of turn, whenever you cast an instant or sorcery spell, copy it. You may choose new targets for the copy."
  ]

def nightmareShepherd : CardDef :=
  fromOracle [
    "Nightmare Shepherd",
    "{2}{B}{B}",
    "Enchantment Creature — Demon",
    "4/4",
    "Flying",
    "Whenever another nontoken creature you control dies, you may exile it. If you do, create a token that's a copy of that creature, except it's 1/1 and it's a Nightmare in addition to its other types."
  ]

def nightshadeHarvester : CardDef :=
  fromOracle [
    "Nightshade Harvester",
    "{3}{B}",
    "Creature — Elf Shaman",
    "2/2",
    "Whenever a land an opponent controls enters, that player loses 1 life. Put a +1/+1 counter on this creature."
  ]

def noSecretIsHiddenFromMe : CardDef :=
  fromOracle [
    "No Secret Is Hidden from Me",
    "Scheme",
    "When you set this scheme in motion, exile cards from the top of your library until you exile a nonland card. You may cast that card without paying its mana cost. Then if you control six or more lands, repeat this process once."
  ]

def obNixilisReignited : CardDef :=
  fromOracle [
    "Ob Nixilis Reignited",
    "{3}{B}{B}",
    "Legendary Planeswalker — Nixilis",
    "Loyalty: 5",
    "+1: You draw a card and you lose 1 life.",
    "−3: Destroy target creature.",
    "−8: Target opponent gets an emblem with \"Whenever a player draws a card, you lose 2 life.\""
  ]

def obscuraStorefront : CardDef :=
  fromOracle [
    "Obscura Storefront",
    "Land",
    "When this land enters, sacrifice it. When you do, search your library for a basic Plains, Island, or Swamp card, put it onto the battlefield tapped, then shuffle and you gain 1 life."
  ]

def obsessiveSkinner : CardDef :=
  fromOracle [
    "Obsessive Skinner",
    "{1}{G}",
    "Creature — Human Rogue",
    "1/1",
    "When this creature enters, put a +1/+1 counter on target creature.",
    "Delirium — At the beginning of each opponent's upkeep, if there are four or more card types among cards in your graveyard, put a +1/+1 counter on target creature."
  ]

def oldStickfingers : CardDef :=
  fromOracle [
    "Old Stickfingers",
    "{X}{B}{G}",
    "Legendary Creature — Horror",
    "*/*",
    "When you cast this spell, reveal cards from the top of your library until you reveal X creature cards. Put all creature cards revealed this way into your graveyard, then put the rest on the bottom of your library in a random order.",
    "Old Stickfingers's power and toughness are each equal to the number of creature cards in your graveyard."
  ]

def onduSpiritdancer : CardDef :=
  fromOracle [
    "Ondu Spiritdancer",
    "{4}{W}",
    "Creature — Kor Cleric",
    "3/3",
    "Whenever an enchantment you control enters, you may create a token that's a copy of it. Do this only once each turn."
  ]

def oneWithTheMultiverse : CardDef :=
  fromOracle [
    "One with the Multiverse",
    "{6}{U}{U}",
    "Enchantment",
    "You may look at the top card of your library any time.",
    "You may play lands and cast spells from the top of your library.",
    "Once during each of your turns, you may cast a spell from your hand or the top of your library without paying its mana cost."
  ]

def onlyIKnowWhatAwaits : CardDef :=
  fromOracle [
    "Only I Know What Awaits",
    "Scheme",
    "When you set this scheme in motion, for each card type among permanents your opponents control, you may put a permanent card of that type from your hand onto the battlefield."
  ]

def otherworldlyGaze : CardDef :=
  fromOracle [
    "Otherworldly Gaze",
    "{U}",
    "Instant",
    "Surveil 3. (Look at the top three cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "Flashback {1}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def persistentConstrictor : CardDef :=
  fromOracle [
    "Persistent Constrictor",
    "{4}{B}",
    "Creature — Zombie Snake",
    "5/3",
    "At the beginning of each opponent's upkeep, they lose 1 life and you put a -1/-1 counter on up to one target creature they control.",
    "Persist (When this creature dies, if it had no -1/-1 counters on it, return it to the battlefield under its owner's control with a -1/-1 counter on it.)"
  ]

def phenomenonInvestigators : CardDef :=
  fromOracle [
    "Phenomenon Investigators",
    "{2}{U}{B}",
    "Creature — Human Detective",
    "3/4",
    "As this creature enters, choose Believe or Doubt.",
    "• Believe — Whenever a nontoken creature you control dies, create a 2/2 black Horror enchantment creature token.",
    "• Doubt — At the beginning of your end step, you may return a nonland permanent you own to your hand. If you do, draw a card."
  ]

def plotsThatSpanCenturies : CardDef :=
  fromOracle [
    "Plots That Span Centuries",
    "Scheme",
    "When you set this scheme in motion, the next time you would set a scheme in motion, set three schemes in motion instead."
  ]

def pollutedCisternDimOubliette : CardDef :=
  fromOracle [
    "Polluted Cistern",
    "{1}{B}",
    "Enchantment — Room",
    "Whenever one or more cards are put into your graveyard from your library, each opponent loses 1 life for each card type among those cards.",
    "//SPLIT//",
    "Dim Oubliette",
    "{4}{B}",
    "Enchantment — Room",
    "When you unlock this door, mill three cards, then return a creature card from your graveyard to the battlefield."
  ]

def portent : CardDef :=
  fromOracle [
    "Portent",
    "{U}",
    "Sorcery",
    "Look at the top three cards of target player's library, then put them back in any order. You may have that player shuffle.",
    "Draw a card at the beginning of the next turn's upkeep."
  ]

def powerWithoutEqual : CardDef :=
  fromOracle [
    "Power Without Equal",
    "Scheme",
    "When you set this scheme in motion, draw three cards. You have no maximum hand size until your next turn. If you control six or more lands, you may cast up to three spells from your hand without paying their mana costs."
  ]

def primordialMist : CardDef :=
  fromOracle [
    "Primordial Mist",
    "{4}{U}",
    "Enchantment",
    "At the beginning of your end step, you may manifest the top card of your library. (Put it onto the battlefield face down as a 2/2 creature. Turn it face up any time for its mana cost if it's a creature card.)",
    "Exile a face-down permanent you control face up: You may play that card this turn. (You still pay its costs. Timing rules still apply.)"
  ]

def professorOnyx : CardDef :=
  fromOracle [
    "Professor Onyx",
    "{4}{B}{B}",
    "Legendary Planeswalker — Liliana",
    "Loyalty: 5",
    "Magecraft — Whenever you cast or copy an instant or sorcery spell, each opponent loses 2 life and you gain 2 life.",
    "+1: You lose 1 life. Look at the top three cards of your library. Put one of them into your hand and the rest into your graveyard.",
    "−3: Each opponent sacrifices a creature with the greatest power among creatures that player controls.",
    "−8: Each opponent may discard a card. If they don't, they lose 3 life. Repeat this process six more times."
  ]

def prognosticSphinx : CardDef :=
  fromOracle [
    "Prognostic Sphinx",
    "{3}{U}{U}",
    "Creature — Sphinx",
    "3/5",
    "Flying",
    "Discard a card: This creature gains hexproof until end of turn. Tap it.",
    "Whenever this creature attacks, scry 3."
  ]

def rakdosLordOfRiots : CardDef :=
  fromOracle [
    "Rakdos, Lord of Riots",
    "{B}{B}{R}{R}",
    "Legendary Creature — Demon",
    "6/6",
    "You can't cast Rakdos unless an opponent lost life this turn.",
    "Flying, trample",
    "Creature spells you cast cost {1} less to cast for each 1 life your opponents have lost this turn."
  ]

def rashmiEternitiesCrafter : CardDef :=
  fromOracle [
    "Rashmi, Eternities Crafter",
    "{2}{G}{U}",
    "Legendary Creature — Elf Druid",
    "2/3",
    "Whenever you cast your first spell each turn, reveal the top card of your library. You may cast it without paying its mana cost if it's a spell with lesser mana value. If you don't cast it, put it into your hand."
  ]

def realityIsMineToControl : CardDef :=
  fromOracle [
    "Reality Is Mine to Control",
    "Ongoing Scheme",
    "(An ongoing scheme remains face up until it's abandoned.)",
    "Whenever you cast a spell, you may abandon this scheme. If you do, copy that spell, and you may choose new targets for the copy. (A copy of a permanent spell becomes a token.)"
  ]

def redressFate : CardDef :=
  fromOracle [
    "Redress Fate",
    "{6}{W}{W}",
    "Sorcery",
    "Return all artifact and enchantment cards from your graveyard to the battlefield.",
    "Miracle {3}{W} (You may cast this card for its miracle cost when you draw it if it's the first card you drew this turn.)"
  ]

def rendmawCreakingNest : CardDef :=
  fromOracle [
    "Rendmaw, Creaking Nest",
    "{3}{B}{G}",
    "Legendary Artifact Creature — Scarecrow",
    "5/5",
    "Reach, menace",
    "When Rendmaw enters and whenever you play a card with two or more card types, each player creates a tapped 2/2 black Bird creature token with flying. The tokens are goaded for the rest of the game. (They attack each combat if able and attack a player other than you if able.)"
  ]

def retreatToCoralhelm : CardDef :=
  fromOracle [
    "Retreat to Coralhelm",
    "{2}{U}",
    "Enchantment",
    "Landfall — Whenever a land you control enters, choose one —",
    "• You may tap or untap target creature.",
    "• Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def rotLikeTheScumYouAre : CardDef :=
  fromOracle [
    "Rot Like the Scum You Are",
    "Scheme",
    "When you set this scheme in motion, create a 2/2 green Ooze creature token, then put a number of +1/+1 counters on it equal to the number of lands your opponents control."
  ]

def runningIsUseless : CardDef :=
  fromOracle [
    "Running Is Useless",
    "Scheme",
    "When you set this scheme in motion, choose any number of creatures with different mana values. Destroy those creatures."
  ]

def sadisticShellGame : CardDef :=
  fromOracle [
    "Sadistic Shell Game",
    "{4}{B}",
    "Sorcery",
    "Starting with the next opponent in turn order, each player chooses a creature you don't control. Destroy the chosen creatures."
  ]

def sandwurmConvergence : CardDef :=
  fromOracle [
    "Sandwurm Convergence",
    "{6}{G}{G}",
    "Enchantment",
    "Creatures with flying can't attack you or planeswalkers you control.",
    "At the beginning of your end step, create a 5/5 green Wurm creature token."
  ]

def scrollOfFate : CardDef :=
  fromOracle [
    "Scroll of Fate",
    "{3}",
    "Artifact",
    "{T}: Manifest a card from your hand. (Put that card onto the battlefield face down as a 2/2 creature. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def secretArcadeDustyParlor : CardDef :=
  fromOracle [
    "Secret Arcade",
    "{4}{W}",
    "Enchantment — Room",
    "Nonland permanents you control and permanent spells you control are enchantments in addition to their other types.",
    "//SPLIT//",
    "Dusty Parlor",
    "{2}{W}",
    "Enchantment — Room",
    "Whenever you cast an enchantment spell, put a number of +1/+1 counters equal to that spell's mana value on up to one target creature."
  ]

def shivanGorge : CardDef :=
  fromOracle [
    "Shivan Gorge",
    "Legendary Land",
    "{T}: Add {C}.",
    "{2}{R}, {T}: Shivan Gorge deals 1 damage to each opponent."
  ]

def shriekwoodDevourer : CardDef :=
  fromOracle [
    "Shriekwood Devourer",
    "{5}{G}{G}",
    "Creature — Treefolk",
    "7/5",
    "Trample",
    "Whenever you attack with one or more creatures, untap up to X lands, where X is the greatest power among those creatures."
  ]

def sigilOfTheEmptyThrone : CardDef :=
  fromOracle [
    "Sigil of the Empty Throne",
    "{3}{W}{W}",
    "Enchantment",
    "Whenever you cast an enchantment spell, create a 4/4 white Angel creature token with flying."
  ]

def simicGrowthChamber : CardDef :=
  fromOracle [
    "Simic Growth Chamber",
    "Land",
    "This land enters tapped.",
    "When this land enters, return a land you control to its owner's hand.",
    "{T}: Add {G}{U}."
  ]

def simicSignet : CardDef :=
  fromOracle [
    "Simic Signet",
    "{2}",
    "Artifact",
    "{1}, {T}: Add {G}{U}."
  ]

def skaabRuinator : CardDef :=
  fromOracle [
    "Skaab Ruinator",
    "{1}{U}{U}",
    "Creature — Zombie Horror",
    "5/6",
    "As an additional cost to cast this spell, exile three creature cards from your graveyard.",
    "Flying",
    "You may cast this card from your graveyard."
  ]

def skolaGrovedancer : CardDef :=
  fromOracle [
    "Skola Grovedancer",
    "{1}{G}",
    "Enchantment Creature — Satyr Druid",
    "2/2",
    "Whenever a land card is put into your graveyard from anywhere, you gain 1 life.",
    "{2}{G}: Mill a card. (Put the top card of your library into your graveyard.)"
  ]

def soaringLightbringer : CardDef :=
  fromOracle [
    "Soaring Lightbringer",
    "{4}{W}",
    "Enchantment Creature — Bird Glimmer",
    "4/5",
    "Flying",
    "Other enchantment creatures you control have flying.",
    "Whenever you attack a player, create a 1/1 white Glimmer enchantment creature token that's tapped and attacking that player."
  ]

def sphereOfSafety : CardDef :=
  fromOracle [
    "Sphere of Safety",
    "{4}{W}",
    "Enchantment",
    "Creatures can't attack you or planeswalkers you control unless their controller pays {X} for each of those creatures, where X is the number of enchantments you control."
  ]

def spikedCorridorTorturePit : CardDef :=
  fromOracle [
    "Spiked Corridor",
    "{3}{R}",
    "Enchantment — Room",
    "When you unlock this door, create three 1/1 red Devil creature tokens with \"When this token dies, it deals 1 damage to any target.\"",
    "//SPLIT//",
    "Torture Pit",
    "{3}{R}",
    "Enchantment — Room",
    "If a source you control would deal noncombat damage to an opponent, it deals that much damage plus 2 instead."
  ]

def spiritSistersCall : CardDef :=
  fromOracle [
    "Spirit-Sister's Call",
    "{3}{W}{B}",
    "Enchantment",
    "At the beginning of your end step, choose target permanent card in your graveyard. You may sacrifice a permanent that shares a card type with the chosen card. If you do, return the chosen card from your graveyard to the battlefield and it gains \"If this permanent would leave the battlefield, exile it instead of putting it anywhere else.\""
  ]

def spitefulVisions : CardDef :=
  fromOracle [
    "Spiteful Visions",
    "{2}{B/R}{B/R}",
    "Enchantment",
    "At the beginning of each player's draw step, that player draws an additional card.",
    "Whenever a player draws a card, this enchantment deals 1 damage to that player."
  ]

def starAthlete : CardDef :=
  fromOracle [
    "Star Athlete",
    "{1}{R}{R}",
    "Creature — Human Warrior",
    "3/2",
    "Menace",
    "Whenever this creature attacks, choose up to one target nonland permanent. Its controller may sacrifice it. If they don't, this creature deals 5 damage to that player.",
    "Blitz {3}{R} (If you cast this spell for its blitz cost, it gains haste and \"When this creature dies, draw a card.\" Sacrifice it at the beginning of the next end step.)"
  ]

def stormfistCrusader : CardDef :=
  fromOracle [
    "Stormfist Crusader",
    "{B}{R}",
    "Creature — Human Knight",
    "2/2",
    "Menace",
    "At the beginning of your upkeep, each player draws a card and loses 1 life."
  ]

def suspendedSentence : CardDef :=
  fromOracle [
    "Suspended Sentence",
    "{3}{B}",
    "Instant",
    "Destroy target creature an opponent controls. That player loses 3 life. Exile Suspended Sentence with three time counters on it.",
    "Suspend 3—{1}{B} (Rather than cast this card from your hand, you may pay {1}{B} and exile it with three time counters on it. At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost.)"
  ]

def seanceBoard : CardDef :=
  fromOracle [
    "Séance Board",
    "{2}",
    "Artifact",
    "Morbid — At the beginning of each end step, if a creature died this turn, put a soul counter on this artifact.",
    "{T}: Add X mana of any one color, where X is the number of soul counters on this artifact. Spend this mana only to cast instant, sorcery, Demon, and Spirit spells."
  ]

def taintedField : CardDef :=
  fromOracle [
    "Tainted Field",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {W} or {B}. Activate only if you control a Swamp."
  ]

def taintedIsle : CardDef :=
  fromOracle [
    "Tainted Isle",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {U} or {B}. Activate only if you control a Swamp."
  ]

def taintedPeak : CardDef :=
  fromOracle [
    "Tainted Peak",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {B} or {R}. Activate only if you control a Swamp."
  ]

def taintedWood : CardDef :=
  fromOracle [
    "Tainted Wood",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {B} or {G}. Activate only if you control a Swamp."
  ]

def tectonicGiant : CardDef :=
  fromOracle [
    "Tectonic Giant",
    "{2}{R}{R}",
    "Creature — Elemental Giant",
    "3/4",
    "Whenever this creature attacks or becomes the target of a spell an opponent controls, choose one —",
    "• This creature deals 3 damage to each opponent.",
    "• Exile the top two cards of your library. Choose one of them. Until the end of your next turn, you may play that card."
  ]

def tellingTime : CardDef :=
  fromOracle [
    "Telling Time",
    "{1}{U}",
    "Instant",
    "Look at the top three cards of your library. Put one of those cards into your hand, one on top of your library, and one on the bottom of your library."
  ]

def temurWarShaman : CardDef :=
  fromOracle [
    "Temur War Shaman",
    "{4}{G}{G}",
    "Creature — Human Shaman",
    "4/5",
    "When this creature enters, manifest the top card of your library. (Put that card onto the battlefield face down as a 2/2 creature. Turn it face up any time for its mana cost if it's a creature card.)",
    "Whenever a permanent you control is turned face up, if it's a creature, you may have it fight target creature you don't control."
  ]

def terminus : CardDef :=
  fromOracle [
    "Terminus",
    "{4}{W}{W}",
    "Sorcery",
    "Put all creatures on the bottom of their owners' libraries.",
    "Miracle {W} (You may cast this card for its miracle cost when you draw it if it's the first card you drew this turn.)"
  ]

def theEldestReborn : CardDef :=
  fromOracle [
    "The Eldest Reborn",
    "{4}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Each opponent sacrifices a creature or planeswalker of their choice.",
    "II — Each opponent discards a card.",
    "III — Put target creature or planeswalker card from a graveyard onto the battlefield under your control."
  ]

def theLordOfPain : CardDef :=
  fromOracle [
    "The Lord of Pain",
    "{3}{B}{R}",
    "Legendary Creature — Human Assassin",
    "5/5",
    "Menace",
    "Your opponents can't gain life.",
    "Whenever a player casts their first spell each turn, choose another target player. The Lord of Pain deals damage equal to that spell's mana value to the chosen player."
  ]

def theMasterOfKeys : CardDef :=
  fromOracle [
    "The Master of Keys",
    "{X}{W}{U}{B}",
    "Legendary Enchantment Creature — Horror",
    "3/3",
    "Flying",
    "When The Master of Keys enters, put X +1/+1 counters on it and mill twice X cards.",
    "Each enchantment card in your graveyard has escape. The escape cost is equal to the card's mana cost plus exile three other cards from your graveyard. (You may cast cards from your graveyard for their escape cost.)"
  ]

def theaterOfHorrors : CardDef :=
  fromOracle [
    "Theater of Horrors",
    "{1}{B}{R}",
    "Enchantment",
    "At the beginning of your upkeep, exile the top card of your library.",
    "During your turn, if an opponent lost life this turn, you may play lands and cast spells from among cards exiled with this enchantment.",
    "{3}{R}: This enchantment deals 1 damage to target opponent or planeswalker."
  ]

def theyCameFromThePipes : CardDef :=
  fromOracle [
    "They Came from the Pipes",
    "{4}{U}",
    "Enchantment",
    "When this enchantment enters, manifest dread twice. (To manifest dread, look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)",
    "Whenever a face-down creature you control enters, draw a card."
  ]

def thirstForMeaning : CardDef :=
  fromOracle [
    "Thirst for Meaning",
    "{2}{U}",
    "Instant",
    "Draw three cards. Then discard two cards unless you discard an enchantment card."
  ]

def thunderfootBaloth : CardDef :=
  fromOracle [
    "Thunderfoot Baloth",
    "{4}{G}{G}",
    "Creature — Beast",
    "5/5",
    "Trample",
    "Lieutenant — As long as you control your commander, this creature gets +2/+2 and other creatures you control get +2/+2 and have trample."
  ]

def timeBendsToMyWill : CardDef :=
  fromOracle [
    "Time Bends to My Will",
    "Scheme",
    "When you set this scheme in motion, take an extra turn after this one. Skip the untap step of that turn."
  ]

def timelyWard : CardDef :=
  fromOracle [
    "Timely Ward",
    "{2}{W}",
    "Enchantment — Aura",
    "You may cast this spell as though it had flash if it targets a commander.",
    "Enchant creature",
    "Enchanted creature has indestructible."
  ]

def titaniaNaturesForce : CardDef :=
  fromOracle [
    "Titania, Nature's Force",
    "{4}{G}{G}",
    "Legendary Creature — Elemental",
    "6/6",
    "You may play Forests from your graveyard.",
    "Whenever a Forest you control enters, create a 5/3 green Elemental creature token.",
    "Whenever an Elemental you control dies, you may mill three cards."
  ]

def trailOfMystery : CardDef :=
  fromOracle [
    "Trail of Mystery",
    "{1}{G}",
    "Enchantment",
    "Whenever a face-down creature you control enters, you may search your library for a basic land card, reveal it, put it into your hand, then shuffle.",
    "Whenever a permanent you control is turned face up, if it's a creature, it gets +2/+2 until end of turn."
  ]

def treeOfTales : CardDef :=
  fromOracle [
    "Tree of Tales",
    "Artifact Land",
    "{T}: Add {G}."
  ]

def ursineMonstrosity : CardDef :=
  fromOracle [
    "Ursine Monstrosity",
    "{2}{G}",
    "Creature — Bear Mutant",
    "3/3",
    "Trample",
    "At the beginning of combat on your turn, mill a card and choose an opponent at random. This creature attacks that player this combat if able. Until end of turn, this creature gains indestructible and gets +1/+1 for each card type among cards in your graveyard."
  ]

def utterEnd : CardDef :=
  fromOracle [
    "Utter End",
    "{2}{W}{B}",
    "Instant",
    "Exile target nonland permanent."
  ]

def valgavothHarrowerOfSouls : CardDef :=
  fromOracle [
    "Valgavoth, Harrower of Souls",
    "{2}{B}{R}",
    "Legendary Creature — Elder Demon",
    "4/4",
    "Flying",
    "Ward—Pay 2 life.",
    "Whenever an opponent loses life for the first time during each of their turns, put a +1/+1 counter on Valgavoth and draw a card."
  ]

def vergeRangers : CardDef :=
  fromOracle [
    "Verge Rangers",
    "{2}{W}",
    "Creature — Human Scout Ranger",
    "3/3",
    "First strike",
    "You may look at the top card of your library any time.",
    "As long as an opponent controls more lands than you, you may play lands from the top of your library. (You can play a land this way only if you have an available land play remaining.)"
  ]

def whenWillYouLearn : CardDef :=
  fromOracle [
    "When Will You Learn?",
    "Scheme",
    "When you set this scheme in motion, each opponent exiles the top card of their library. You may cast any number of spells from among cards exiled this way without paying their mana costs."
  ]

def whipOfErebos : CardDef :=
  fromOracle [
    "Whip of Erebos",
    "{2}{B}{B}",
    "Legendary Enchantment Artifact",
    "Creatures you control have lifelink.",
    "{2}{B}{B}, {T}: Return target creature card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step. If it would leave the battlefield, exile it instead of putting it anywhere else. Activate only as a sorcery."
  ]

def whisperwoodElemental : CardDef :=
  fromOracle [
    "Whisperwood Elemental",
    "{3}{G}{G}",
    "Creature — Elemental",
    "4/4",
    "At the beginning of your end step, manifest the top card of your library. (Put it onto the battlefield face down as a 2/2 creature. Turn it face up any time for its mana cost if it's a creature card.)",
    "Sacrifice this creature: Until end of turn, face-up nontoken creatures you control gain \"When this creature dies, manifest the top card of your library.\""
  ]

def wildernessReclamation : CardDef :=
  fromOracle [
    "Wilderness Reclamation",
    "{3}{G}",
    "Enchantment",
    "At the beginning of your end step, untap all lands you control."
  ]

def winterCynicalOpportunist : CardDef :=
  fromOracle [
    "Winter, Cynical Opportunist",
    "{2}{B}{G}",
    "Legendary Creature — Human Warlock",
    "2/5",
    "Deathtouch",
    "Whenever Winter attacks, mill three cards.",
    "Delirium — At the beginning of your end step, you may exile any number of cards from your graveyard with four or more card types among them. If you do, put a permanent card from among them onto the battlefield with a finality counter on it."
  ]

def worldspineWurm : CardDef :=
  fromOracle [
    "Worldspine Wurm",
    "{8}{G}{G}{G}",
    "Creature — Wurm",
    "15/15",
    "Trample",
    "When this creature dies, create three 5/5 green Wurm creature tokens with trample.",
    "When Worldspine Wurm is put into a graveyard from anywhere, shuffle it into its owner's library."
  ]

def yavimayaElder : CardDef :=
  fromOracle [
    "Yavimaya Elder",
    "{1}{G}{G}",
    "Creature — Human Druid",
    "2/1",
    "When this creature dies, you may search your library for up to two basic land cards, reveal them, put them into your hand, then shuffle.",
    "{2}, Sacrifice this creature: Draw a card."
  ]

def yedoraGraveGardener : CardDef :=
  fromOracle [
    "Yedora, Grave Gardener",
    "{4}{G}",
    "Legendary Creature — Treefolk Druid",
    "5/5",
    "Whenever another nontoken creature you control dies, you may return it to the battlefield face down under its owner's control. It's a Forest land. (It has no other types or abilities.)"
  ]

def youAreUnworthyOfMercy : CardDef :=
  fromOracle [
    "You Are Unworthy of Mercy",
    "Scheme",
    "When you set this scheme in motion, each opponent sacrifices a nonland permanent of their choice. If you control six or more lands, each opponent sacrifices three nonland permanents of their choice instead."
  ]

def youCannotHideFromMe : CardDef :=
  fromOracle [
    "You Cannot Hide from Me",
    "Ongoing Scheme",
    "(An ongoing scheme remains face up until it's abandoned.)",
    "At the beginning of combat on your turn, up to one target creature gets +2/+2 and gains vigilance until end of turn. It can't be blocked this turn.",
    "At the beginning of each opponent's end step, if that player has less than half their starting life total, abandon this scheme."
  ]

def youExistOnlyToAmuse : CardDef :=
  fromOracle [
    "You Exist Only to Amuse",
    "Scheme",
    "When you set this scheme in motion, choose one. If you control six or more lands, choose both instead.",
    "• Create three 1/1 red Devil creature tokens with \"When this token dies, it deals 1 damage to any target.\"",
    "• Until your next turn, creatures your opponents control have base power and toughness 1/1 and lose all abilities."
  ]

def youLiveOnlyBecauseIWillIt : CardDef :=
  fromOracle [
    "You Live Only Because I Will It",
    "Scheme",
    "When you set this scheme in motion, you may redistribute any number of life totals. (Each affected player or team gets one of those life totals back.)"
  ]

def youWillKnowTrueSuffering : CardDef :=
  fromOracle [
    "You Will Know True Suffering",
    "Scheme",
    "When you set this scheme in motion, it deals damage equal to your commander's mana value to each noncommander creature your opponents control."
  ]

def yourMistakeIsMyTriumph : CardDef :=
  fromOracle [
    "Your Mistake Is My Triumph",
    "Scheme",
    "When you set this scheme in motion, each player mills three cards. Then you put a permanent card from among the milled cards onto the battlefield under your control."
  ]

def yourNightmaresAreDelicious : CardDef :=
  fromOracle [
    "Your Nightmares Are Delicious",
    "Scheme",
    "When you set this scheme in motion, each opponent who has more than five cards in hand discards cards equal to the difference. Then if fewer than three cards were discarded this way, you draw three cards."
  ]

def yourOwnFaceMocksYou : CardDef :=
  fromOracle [
    "Your Own Face Mocks You",
    "Scheme",
    "When you set this scheme in motion, choose up to two target creatures your opponents control. For each one, create a token that's a copy of it. If you created fewer than two tokens this way, create a number of 4/4 colorless Scarecrow artifact creature tokens with vigilance equal to the difference."
  ]

def yourPlansMeanNothing : CardDef :=
  fromOracle [
    "Your Plans Mean Nothing",
    "Scheme",
    "When you set this scheme in motion, any number of target players each discard their hands. Each opponent draws cards equal to the number of cards that player discarded minus one. Then if you discarded a card this way, draw seven cards."
  ]

def zimoneMysteryUnraveler : CardDef :=
  fromOracle [
    "Zimone, Mystery Unraveler",
    "{2}{G}{U}",
    "Legendary Creature — Human Wizard",
    "3/3",
    "Landfall — Whenever a land you control enters, manifest dread if this is the first time this ability has resolved this turn. Otherwise, you may turn a permanent you control face up. (To manifest dread, look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

/-- Every unique card in *Duskmourn: House of Horror Commander* (DSC). -/
def duskmournCommanderCards : Array CardDef := #[
  aPremonitionOfYourDemise,
  adarkarWastes,
  aesiTyrantOfGyreStrait,
  aetherGale,
  aminatousAugury,
  aminatouVeilPiercer,
  ancientCellarspawn,
  arachnogenesis,
  arcaneDenial,
  arcaneSanctum,
  arcaneSignet,
  archetypeOfImagination,
  archonOfCruelty,
  arixmethesSlumberingIsle,
  arvinoxTheMindFlail,
  ashBarrens,
  ashayaSoulOfTheWild,
  athreosShroudVeiled,
  augurOfAutumn,
  auramancer,
  azoriusChancery,
  azoriusSignet,
  barbflareGremlin,
  barrenMoor,
  basiliskCollar,
  bastionOfRemembrance,
  beanstalkGiant,
  beastWithin,
  bedevil,
  beholdThePowerOfDestruction,
  bindingTheOldGods,
  biomassMutation,
  blackcleaveCliffs,
  blasphemousAct,
  bloodArtist,
  bloodPact,
  bloodSeeker,
  bloodfellCaves,
  bodyOfKnowledge,
  bojukaBog,
  braidsArisenNightmare,
  brainstone,
  brainstorm,
  brashTaunter,
  burnishedHart,
  cacklingCounterpart,
  canyonSlough,
  carrionGrub,
  castOut,
  castleVantress,
  cavesOfKoilos,
  cemeteryTampering,
  chaosIsMyPlaything,
  chaosWarp,
  chooseYourChampion,
  chooseYourDemise,
  citanulHierophants,
  combustibleGearhulk,
  commandTower,
  commandersSphere,
  convertToSlime,
  counterspell,
  crampedVentsAccessMaze,
  crawlingSensation,
  cryptGhast,
  cullingRitual,
  cultivate,
  curatorBeastie,
  damn,
  darkWingsBringYourDownfall,
  darkmossBridge,
  deadbridgeChant,
  deathcapCultivator,
  deathmistRaptor,
  deathreapRitual,
  decreeOfPain,
  delugeOfDoom,
  demolisherSpawn,
  demonOfFatesDesign,
  demonicCovenant,
  diabolicVision,
  digThroughTime,
  dimirAqueduct,
  disorientingChoice,
  doomwakeGiant,
  dragonskullSummit,
  dreamEater,
  drownyardTemple,
  dryadArbor,
  enchantersBane,
  entreatTheAngels,
  eurekaMoment,
  evolvingWilds,
  exhume,
  exoticOrchard,
  experimentalLabStaffRoom,
  explosiveVegetation,
  extravagantReplication,
  ezurisPredation,
  falkenrathNoble,
  fateUnraveler,
  fearMyAuthority,
  fearOfSleepParalysis,
  feedTheSwarm,
  fellwarStone,
  floodedGrove,
  florianVoldarenScion,
  forebodingRuins,
  formlessGenesis,
  geothermalBog,
  giantAdephage,
  gigglingSkitterspike,
  gleefulArsonist,
  glitchInterpreter,
  gnarlwoodDryad,
  golgariRotFarm,
  golgariSignet,
  goryosVengeance,
  grappleWithThePast,
  gravenCairns,
  grayMerchantOfAsphodel,
  greaterTanuki,
  grimBackwoods,
  grimFlayer,
  grislySalvage,
  gristTheHungerTide,
  growthSpiral,
  halimarDepths,
  hallOfHeliodsGenerosity,
  harmonize,
  harrow,
  harshMentor,
  haywireMite,
  hinterlandHarbor,
  hornetQueen,
  hydraOmnivore,
  iAmDuskmourn,
  iAmNeverAlone,
  iAmUntouchable,
  iCallForSlaughter,
  iWillSavorYourAgony,
  infernalGrasp,
  inkshield,
  inscriptionOfAbundance,
  intoThePit,
  ishkanahGrafwidow,
  jungleHollow,
  kaervekTheMerciless,
  kardurDoomscourge,
  kederektParasite,
  kefnetTheMindful,
  kheruSpellsnatcher,
  kianneCorruptedMemory,
  kneelBeforeMyLegions,
  leechriddenSwamp,
  lifeInsurance,
  lightUpTheStage,
  lightningGreaves,
  livingDeath,
  llanowarWastes,
  maskOfGriselbrand,
  massacreGirl,
  massacreWurm,
  mayhemDevil,
  mesaEnchantress,
  metamorphosisFanatic,
  mindStone,
  mineIsTheOnlyTruth,
  mirrormade,
  mogisGodOfSlaughter,
  moldgrafMillipede,
  moldgrafMonstrosity,
  monologueTax,
  moonBlessedCleric,
  morbidOpportunist,
  mosswortBridge,
  mulch,
  multaniYavimayasAvatar,
  myChampionStandsSupreme,
  myCrushingMasterstroke,
  myFollowersAscend,
  myLaughterEchoes,
  myTendrilsRunDeep,
  myWealthWillBuryYou,
  myWillIsIrresistible,
  myWingsEnfoldAll,
  myriadLandscape,
  necroblossomSnarl,
  nightsWhisper,
  nightmareShepherd,
  nightshadeHarvester,
  noSecretIsHiddenFromMe,
  noxiousGearhulk,
  nyxWeaver,
  obNixilisReignited,
  obscuraStorefront,
  obsessiveSkinner,
  oldStickfingers,
  onduSpiritdancer,
  oneWithTheMultiverse,
  onlyIKnowWhatAwaits,
  orzhovBasilica,
  orzhovSignet,
  otherworldlyGaze,
  overflowingBasin,
  oversimplify,
  overwhelmingStampede,
  persistentConstrictor,
  phenomenonInvestigators,
  plotsThatSpanCenturies,
  pollutedCisternDimOubliette,
  ponder,
  portent,
  powerWithoutEqual,
  primordialMist,
  professorOnyx,
  prognosticSphinx,
  putrefy,
  quandrixCampus,
  rakdosCharm,
  rakdosSignet,
  rakdosLordOfRiots,
  rampagingFerocidon,
  rampantGrowth,
  rashmiEternitiesCrafter,
  readTheBones,
  realityIsMineToControl,
  realityShift,
  reanimate,
  redressFate,
  reliquaryTower,
  rendmawCreakingNest,
  retreatToCoralhelm,
  returnToDust,
  rotLikeTheScumYouAre,
  runningIsUseless,
  sadisticShellGame,
  sakuraTribeElder,
  sandwurmConvergence,
  scavengingOoze,
  scrollOfFate,
  scuteSwarm,
  secretArcadeDustyParlor,
  shadowbloodRidge,
  sharkTyphoon,
  shigekiJukaiVisionary,
  shivanGorge,
  shriekwoodDevourer,
  sigilOfTheEmptyThrone,
  signInBlood,
  simicGrowthChamber,
  simicSignet,
  skaabRuinator,
  skolaGrovedancer,
  smolderingMarsh,
  soaringLightbringer,
  solRing,
  solemnSimulacrum,
  sphereOfSafety,
  spikedCorridorTorturePit,
  spinerockKnoll,
  spiritSistersCall,
  spitefulVisions,
  starAthlete,
  starfieldMystic,
  stitchersSupplier,
  stormfistCrusader,
  sulfurousSprings,
  suspendedSentence,
  suspiciousBookcase,
  swordsToPlowshares,
  syrKonradTheGrim,
  seanceBoard,
  taintedField,
  taintedIsle,
  taintedPeak,
  taintedWood,
  talismanOfIndulgence,
  talismanOfResilience,
  tangledIslet,
  tatyovaBenthicDruid,
  tectonicGiant,
  tellingTime,
  templeOfDeceit,
  templeOfEnlightenment,
  templeOfMalady,
  templeOfMalice,
  templeOfMystery,
  templeOfSilence,
  templeOfTheFalseGod,
  temurWarShaman,
  terminus,
  theEldestReborn,
  theLordOfPain,
  theMasterOfKeys,
  theaterOfHorrors,
  theyCameFromThePipes,
  thirstForMeaning,
  thornwoodFalls,
  thoughtVessel,
  thrivingHeath,
  thrivingIsle,
  thrivingMoor,
  thunderfootBaloth,
  timeBendsToMyWill,
  timeWipe,
  timelyWard,
  titaniaNaturesForce,
  trailOfMystery,
  tranquilThicket,
  treeOfTales,
  trygonPredator,
  twilightMire,
  undergroundRiver,
  ursineMonstrosity,
  utterEnd,
  valgavothHarrowerOfSouls,
  vaultOfWhispers,
  vergeRangers,
  vialSmasherTheFierce,
  vineglimmerSnarl,
  viridescentBog,
  whenWillYouLearn,
  whipOfErebos,
  whispersilkCloak,
  whisperwoodElemental,
  wildernessReclamation,
  winterCynicalOpportunist,
  witchsClinic,
  woodlandCemetery,
  worldspineWurm,
  wrennAndSeven,
  yavimayaCoast,
  yavimayaElder,
  yedoraGraveGardener,
  youAreUnworthyOfMercy,
  youCannotHideFromMe,
  youExistOnlyToAmuse,
  youLiveOnlyBecauseIWillIt,
  youWillKnowTrueSuffering,
  yourMistakeIsMyTriumph,
  yourNightmaresAreDelicious,
  yourOwnFaceMocksYou,
  yourPlansMeanNothing,
  zimonesHypothesis,
  zimoneMysteryUnraveler
]

end Mtg.Engine.Catalog
