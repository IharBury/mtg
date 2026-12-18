import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Modern Horizons 3 catalog

Oracle characteristics for every unique playable card in *Modern Horizons 3*
(MH3). Each new card is defined by its official Gatherer Oracle text, and every
rules line is modeled: no card keeps a line as printed text. Reprints already
defined in earlier catalog modules are reused directly.

Source: Gatherer set `MH3` (https://gatherer.wizards.com/sets/MH3; 522 English
entries deduplicating to 309 unique Oracle cards: 267 new cards including 20
modal double-faced cards, 5 transforming planeswalker double-faced cards,
adventure card *Ondu Knotmaster // Throw a Line*, and prototype artifact
creature *Frogmyr Enforcer*, plus 42 reprints). When Scryfall does not match
Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def abstruseAppropriation : CardDef :=
  fromOracle [
    "Abstruse Appropriation",
    "{2}{W}{B}",
    "Instant",
    "Devoid (This card has no color.)",
    "Exile target nonland permanent. You may cast that card for as long as it remains exiled, and you may spend colorless mana as though it were mana of any color to cast that spell."
  ]

def accursedMarauder : CardDef :=
  fromOracle [
    "Accursed Marauder",
    "{1}{B}",
    "Creature — Zombie Warrior",
    "2/1",
    "When this creature enters, each player sacrifices a nontoken creature of their choice."
  ]

def aerieAuxiliary : CardDef :=
  fromOracle [
    "Aerie Auxiliary",
    "{3}{W}",
    "Creature — Bird Soldier",
    "3/3",
    "Flying",
    "When this creature enters, support 2. (Put a +1/+1 counter on each of up to two other target creatures.)"
  ]

def aetherRevolt : CardDef :=
  fromOracle [
    "Aether Revolt",
    "{2}{R}{R}",
    "Enchantment",
    "Revolt — As long as a permanent left the battlefield under your control this turn, if a source you control would deal noncombat damage to an opponent or a permanent an opponent controls, it deals that much damage plus 2 instead.",
    "Whenever you get one or more {E}, this enchantment deals that much damage to any target."
  ]

def aetherSpike : CardDef :=
  fromOracle [
    "Aether Spike",
    "{1}{U}",
    "Instant",
    "Choose target spell. You get {E}{E} (two energy counters), then you may pay any amount of {E}. Counter that spell unless its controller pays {1} for each {E} paid this way."
  ]

def ajaniFellsTheGodsire : CardDef :=
  fromOracle [
    "Ajani Fells the Godsire",
    "{3}{W}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Exile target creature an opponent controls with power 3 or greater.",
    "II — Create a 2/1 white Cat Warrior creature token, then put a vigilance counter on a creature you control.",
    "III — Target creature you control gains double strike until end of turn."
  ]

def ajaniNacatlPariah : CardDef :=
  fromOracle [
    "Ajani, Nacatl Pariah",
    "{1}{W}",
    "Legendary Creature — Cat Warrior",
    "1/2",
    "When Ajani enters, create a 2/1 white Cat Warrior creature token.",
    "Whenever one or more other Cats you control die, you may exile Ajani, then return him to the battlefield transformed under his owner's control.",
    "//",
    "Ajani, Nacatl Avenger",
    "Legendary Planeswalker — Ajani",
    "Loyalty: 3",
    "Color indicator: White, Red",
    "+2: Put a +1/+1 counter on each Cat you control.",
    "0: Create a 2/1 white Cat Warrior creature token. When you do, if you control a red permanent other than Ajani, he deals damage equal to the number of creatures you control to any target.",
    "−4: Each opponent chooses an artifact, a creature, an enchantment, and a planeswalker from among the nonland permanents they control, then sacrifices the rest."
  ]

def ampedRaptor : CardDef :=
  fromOracle [
    "Amped Raptor",
    "{1}{R}",
    "Creature — Dinosaur",
    "2/1",
    "First strike",
    "When this creature enters, you get {E}{E} (two energy counters). Then if you cast it from your hand, exile cards from the top of your library until you exile a nonland card. You may cast that card by paying an amount of {E} equal to its mana value rather than paying its mana cost."
  ]

def amphibianDownpour : CardDef :=
  fromOracle [
    "Amphibian Downpour",
    "{2}{U}",
    "Enchantment — Aura",
    "Flash",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn. You may choose new targets for the copies. Copies become tokens.)",
    "Enchant creature",
    "Enchanted creature loses all abilities and is a blue Frog creature with base power and toughness 1/1."
  ]

def annoyedAltisaur : CardDef :=
  fromOracle [
    "Annoyed Altisaur",
    "{5}{G}{G}",
    "Creature — Dinosaur",
    "6/5",
    "Reach, trample",
    "Cascade (When you cast this spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order.)"
  ]

def arcboundCondor : CardDef :=
  fromOracle [
    "Arcbound Condor",
    "{2}{B}{B}",
    "Artifact Creature — Bird",
    "0/0",
    "Flying",
    "Modular 3 (This creature enters with three +1/+1 counters on it. When it dies, you may put its +1/+1 counters on target artifact creature.)",
    "Whenever another artifact you control enters, target creature an opponent controls gets -1/-1 until end of turn."
  ]

def archwayOfInnovation : CardDef :=
  fromOracle [
    "Archway of Innovation",
    "Land",
    "This land enters tapped unless you control an Island.",
    "{T}: Add {U}.",
    "{U}, {T}: The next spell you cast this turn has improvise. (Your artifacts can help cast that spell. Each artifact you tap after you're done activating mana abilities pays for {1}.)"
  ]

def arenaOfGlory : CardDef :=
  fromOracle [
    "Arena of Glory",
    "Land",
    "This land enters tapped unless you control a Mountain.",
    "{T}: Add {R}.",
    "{R}, {T}, Exert this land: Add {R}{R}. If any of that mana is spent on a creature spell, it gains haste until end of turn. (An exerted permanent won't untap during your next untap step.)"
  ]

def argentDais : CardDef :=
  fromOracle [
    "Argent Dais",
    "{1}{W}",
    "Artifact",
    "This artifact enters with two oil counters on it.",
    "Whenever two or more creatures attack, put an oil counter on this artifact.",
    "{2}, {T}, Remove two oil counters from this artifact: Exile another target nonland permanent. Its controller draws two cards."
  ]

def arnaKennerudSkycaptain : CardDef :=
  fromOracle [
    "Arna Kennerüd, Skycaptain",
    "{2}{W}{U}{B}",
    "Legendary Creature — Human Knight",
    "4/4",
    "Flying, lifelink",
    "Ward—Discard a card.",
    "Whenever a modified creature you control attacks, double the number of each kind of counter on it. Then for each nontoken permanent attached to it, create a token that's a copy of that permanent attached to that creature."
  ]

def ashlingFlameDancer : CardDef :=
  fromOracle [
    "Ashling, Flame Dancer",
    "{2}{R}{R}",
    "Legendary Creature — Elemental Shaman",
    "4/4",
    "You don't lose unspent red mana as steps and phases end.",
    "Magecraft — Whenever you cast or copy an instant or sorcery spell, discard a card, then draw a card. If this is the second time this ability has resolved this turn, Ashling deals 2 damage to each opponent and each creature they control. If it's the third time, add {R}{R}{R}{R}."
  ]

def barbarianRing : CardDef :=
  fromOracle [
    "Barbarian Ring",
    "Land",
    "{T}: Add {R}. This land deals 1 damage to you.",
    "Threshold — {R}, {T}, Sacrifice this land: It deals 2 damage to any target. Activate only if there are seven or more cards in your graveyard."
  ]

def baskingBroodscale : CardDef :=
  fromOracle [
    "Basking Broodscale",
    "{1}{G}",
    "Creature — Eldrazi Lizard",
    "2/2",
    "Devoid (This card has no color.)",
    "{1}{G}: Adapt 1. (If this creature has no +1/+1 counters on it, put a +1/+1 counter on it.)",
    "Whenever one or more +1/+1 counters are put on this creature, you may create a 0/1 colorless Eldrazi Spawn creature token with \"Sacrifice this token: Add {C}.\""
  ]

def birthingRitual : CardDef :=
  fromOracle [
    "Birthing Ritual",
    "{1}{G}",
    "Enchantment",
    "At the beginning of your end step, if you control a creature, look at the top seven cards of your library. Then you may sacrifice a creature. If you do, you may put a creature card with mana value X or less from among those cards onto the battlefield, where X is 1 plus the sacrificed creature's mana value. Put the rest on the bottom of your library in a random order."
  ]

def bloodsoakedInsight : CardDef :=
  fromOracle [
    "Bloodsoaked Insight",
    "{5}{B/R}{B/R}",
    "Sorcery",
    "This spell costs {1} less to cast for each 1 life your opponents have lost this turn.",
    "Target opponent exiles the top three cards of their library. Until the end of your next turn, you may play those cards. If you cast a spell this way, mana of any type can be spent to cast it.",
    "//MDFC//",
    "Sanguine Morass",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B} or {R}."
  ]

def bloodstainedMire : CardDef :=
  fromOracle [
    "Bloodstained Mire",
    "Land",
    "{T}, Pay 1 life, Sacrifice this land: Search your library for a Swamp or Mountain card, put it onto the battlefield, then shuffle."
  ]

def boggartTrawler : CardDef :=
  fromOracle [
    "Boggart Trawler",
    "{2}{B}",
    "Creature — Goblin",
    "3/1",
    "When this creature enters, exile target player's graveyard.",
    "//MDFC//",
    "Boggart Bog",
    "Land",
    "As this land enters, you may pay 3 life. If you don't, it enters tapped.",
    "{T}: Add {B}."
  ]

def branchingEvolution : CardDef :=
  fromOracle [
    "Branching Evolution",
    "{2}{G}",
    "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on that creature instead."
  ]

def breakerOfCreation : CardDef :=
  fromOracle [
    "Breaker of Creation",
    "{6}{C}{C}",
    "Creature — Eldrazi",
    "8/4",
    "When you cast this spell, you gain 1 life for each colorless permanent you control.",
    "Hexproof from each color",
    "Annihilator 2 (Whenever this creature attacks, defending player sacrifices two permanents of their choice.)"
  ]

def breatheYourLast : CardDef :=
  fromOracle [
    "Breathe Your Last",
    "{1}{B}{B}",
    "Instant",
    "Destroy target creature or planeswalker. You gain 1 life for each of its colors."
  ]

def breyaEtheriumShaper : CardDef :=
  fromOracle [
    "Breya, Etherium Shaper",
    "{W}{U}{B}{R}",
    "Legendary Artifact Creature — Human",
    "4/4",
    "When Breya enters, create two 1/1 blue Thopter artifact creature tokens with flying.",
    "{2}, Sacrifice two artifacts: Choose one —",
    "• Breya deals 3 damage to target player or planeswalker.",
    "• Target creature gets -4/-4 until end of turn.",
    "• You gain 5 life."
  ]

def bridgeworksBattle : CardDef :=
  fromOracle [
    "Bridgeworks Battle",
    "{2}{G}",
    "Sorcery",
    "Target creature you control gets +2/+2 until end of turn. It fights up to one target creature you don't control. (Each deals damage equal to its power to the other.)",
    "//MDFC//",
    "Tanglespan Bridgeworks",
    "Land",
    "As this land enters, you may pay 3 life. If you don't, it enters tapped.",
    "{T}: Add {G}."
  ]

def buriedAlive : CardDef :=
  fromOracle [
    "Buried Alive",
    "{2}{B}",
    "Sorcery",
    "Search your library for up to three creature cards, put them into your graveyard, then shuffle."
  ]

def charitableLevy : CardDef :=
  fromOracle [
    "Charitable Levy",
    "{1}{W}",
    "Enchantment",
    "Noncreature spells cost {1} more to cast.",
    "Whenever a player casts a noncreature spell, put a collection counter on this enchantment. Then if there are three or more collection counters on it, sacrifice it. If you do, draw a card, then you may search your library for a Plains card, put it onto the battlefield tapped, then shuffle."
  ]

def chthonianNightmare : CardDef :=
  fromOracle [
    "Chthonian Nightmare",
    "{1}{B}",
    "Enchantment",
    "When this enchantment enters, you get {E}{E}{E} (three energy counters).",
    "Pay X {E}, Sacrifice a creature, Return this enchantment to its owner's hand: Return target creature card with mana value X from your graveyard to the battlefield. Activate only as a sorcery."
  ]

def colossalDreadmask : CardDef :=
  fromOracle [
    "Colossal Dreadmask",
    "{4}{G}{G}",
    "Artifact — Equipment",
    "Living weapon (When this Equipment enters, create a 0/0 black Phyrexian Germ creature token, then attach this to it.)",
    "Equipped creature gets +6/+6 and has trample.",
    "Equip {3}{G}{G}"
  ]

def conduitGoblin : CardDef :=
  fromOracle [
    "Conduit Goblin",
    "{R}{W}",
    "Creature — Goblin Warrior",
    "2/2",
    "When this creature enters, you get {E}{E} (two energy counters).",
    "At the beginning of combat on your turn, you may pay {E}. If you do, another target creature you control gets +1/+0 and gains haste until end of turn."
  ]

def copycrook : CardDef :=
  fromOracle [
    "Copycrook",
    "{2}{U}{U}",
    "Creature — Shapeshifter Rogue",
    "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield, except it has \"Whenever this creature attacks, it connives.\" (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on this creature.)"
  ]

def corruptedShapeshifter : CardDef :=
  fromOracle [
    "Corrupted Shapeshifter",
    "{3}{U}",
    "Creature — Eldrazi Shapeshifter",
    "*/*",
    "Devoid (This card has no color.)",
    "As this creature enters, it becomes your choice of a 3/3 creature with flying, a 2/5 creature with vigilance, or a 0/12 creature with defender."
  ]

def crabomination : CardDef :=
  fromOracle [
    "Crabomination",
    "{4}{B}{B}",
    "Creature — Crab Demon",
    "5/5",
    "Emerge from artifact {5}{B}{B} (You may cast this spell by sacrificing an artifact and paying the emerge cost reduced by that artifact's mana value.)",
    "When this creature enters, target opponent exiles the top card of their library, a card at random from their graveyard, and a card at random from their hand. You may cast a spell from among cards exiled this way without paying its mana cost."
  ]

def cranialRam : CardDef :=
  fromOracle [
    "Cranial Ram",
    "{B}{R}",
    "Artifact — Equipment",
    "Living weapon (When this Equipment enters, create a 0/0 black Phyrexian Germ creature token, then attach this to it.)",
    "Equipped creature gets +X/+1, where X is the number of artifacts you control.",
    "Equip {2}"
  ]

def cursedWombat : CardDef :=
  fromOracle [
    "Cursed Wombat",
    "{B}{G}",
    "Creature — Nightmare Wombat",
    "2/3",
    "{2}{B}{G}: Adapt 2. (If this creature has no +1/+1 counters on it, put two +1/+1 counters on it.)",
    "Permanents you control have \"Whenever one or more +1/+1 counters are put on this permanent, put an additional +1/+1 counter on it. This ability triggers only once each turn.\""
  ]

def cyclopsSuperconductor : CardDef :=
  fromOracle [
    "Cyclops Superconductor",
    "{1}{U}{R}",
    "Creature — Cyclops Wizard",
    "2/2",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "When this creature enters, you get {E}{E}{E} (three energy counters).",
    "When this creature dies, you may pay {E}{E}{E}. When you do, this creature deals damage equal to its power to any target."
  ]

def decreeOfJustice : CardDef :=
  fromOracle [
    "Decree of Justice",
    "{X}{X}{2}{W}{W}",
    "Sorcery",
    "Create X 4/4 white Angel creature tokens with flying.",
    "Cycling {2}{W} ({2}{W}, Discard this card: Draw a card.)",
    "When you cycle this card, you may pay {X}. If you do, create X 1/1 white Soldier creature tokens."
  ]

def deemInferior : CardDef :=
  fromOracle [
    "Deem Inferior",
    "{3}{U}",
    "Sorcery",
    "This spell costs {1} less to cast for each card you've drawn this turn.",
    "The owner of target nonland permanent puts it into their library second from the top or on the bottom."
  ]

def depthDefiler : CardDef :=
  fromOracle [
    "Depth Defiler",
    "{3}{U}{U}",
    "Creature — Eldrazi",
    "3/5",
    "Devoid (This card has no color.)",
    "Kicker {C} (You may pay an additional {C} as you cast this spell.)",
    "When you cast this spell, choose one. If it was kicked, choose both instead.",
    "• Return target creature to its owner's hand.",
    "• Target player draws two cards, then discards a card."
  ]

def detectivesPhoenix : CardDef :=
  fromOracle [
    "Detective's Phoenix",
    "{2}{R}",
    "Enchantment Creature — Phoenix",
    "2/2",
    "Bestow—{R}, Collect evidence 6. (To pay this bestow cost, pay {R} and exile cards with total mana value 6 or greater from your graveyard.)",
    "Flying, haste",
    "Enchanted creature gets +2/+2 and has flying and haste.",
    "You may cast this card from your graveyard using its bestow ability."
  ]

def devourerOfDestiny : CardDef :=
  fromOracle [
    "Devourer of Destiny",
    "{5}{C}{C}",
    "Creature — Eldrazi",
    "6/6",
    "You may reveal this card from your opening hand. If you do, at the beginning of your first upkeep, look at the top four cards of your library. You may put one of those cards back on top of your library. Exile the rest.",
    "When you cast this spell, exile target permanent that's one or more colors."
  ]

def discipleOfFreyalise : CardDef :=
  fromOracle [
    "Disciple of Freyalise",
    "{3}{G}{G}{G}",
    "Creature — Elf Druid",
    "3/3",
    "When this creature enters, you may sacrifice another creature. If you do, you gain X life and draw X cards, where X is that creature's power.",
    "//MDFC//",
    "Garden of Freyalise",
    "Land",
    "As this land enters, you may pay 3 life. If you don't, it enters tapped.",
    "{T}: Add {G}."
  ]

def disruptorFlute : CardDef :=
  fromOracle [
    "Disruptor Flute",
    "{2}",
    "Artifact",
    "Flash",
    "As this artifact enters, choose a card name.",
    "Spells with the chosen name cost {3} more to cast.",
    "Activated abilities of sources with the chosen name can't be activated unless they're mana abilities."
  ]

def distinguishedConjurer : CardDef :=
  fromOracle [
    "Distinguished Conjurer",
    "{1}{W}",
    "Creature — Human Wizard",
    "1/2",
    "Whenever another creature you control enters, you gain 1 life.",
    "{4}{W}, {T}: Exile another target creature you control, then return it to the battlefield under its owner's control."
  ]

def dogUmbra : CardDef :=
  fromOracle [
    "Dog Umbra",
    "{1}{W}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "As long as another player controls enchanted creature, it can't attack or block. Otherwise, this Aura has umbra armor. (If enchanted creature would be destroyed, instead remove all damage from it and destroy this Aura.)"
  ]

def dreadmobile : CardDef :=
  fromOracle [
    "Dreadmobile",
    "{2}{B}",
    "Artifact — Vehicle",
    "3/3",
    "Menace",
    "{1}, Sacrifice another artifact or creature: Put a +1/+1 counter on this Vehicle.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def dreamdrinkerVampire : CardDef :=
  fromOracle [
    "Dreamdrinker Vampire",
    "{1}{B}",
    "Creature — Vampire",
    "2/1",
    "Lifelink",
    "{1}{B}: Adapt 1. (If this creature has no +1/+1 counters on it, put a +1/+1 counter on it.)",
    "Whenever one or more +1/+1 counters are put on this creature, it gains menace until end of turn."
  ]

def dreamtideWhale : CardDef :=
  fromOracle [
    "Dreamtide Whale",
    "{2}{U}",
    "Creature — Whale",
    "7/5",
    "Vanishing 2 (This creature enters with two time counters on it. At the beginning of your upkeep, remove a time counter from it. When the last is removed, sacrifice it.)",
    "Whenever a player casts their second spell each turn, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def drossclaw : CardDef :=
  fromOracle [
    "Drossclaw",
    "{1}{B}",
    "Artifact — Equipment",
    "Living weapon (When this Equipment enters, create a 0/0 black Phyrexian Germ creature token, then attach this to it.)",
    "Equipped creature gets +1/+1.",
    "Whenever equipped creature attacks, each opponent loses 1 life.",
    "Equip {2}"
  ]

def drownerOfTruth : CardDef :=
  fromOracle [
    "Drowner of Truth",
    "{5}{G/U}{G/U}",
    "Creature — Eldrazi",
    "7/6",
    "Devoid (This card has no color.)",
    "When you cast this spell, if {C} was spent to cast it, create two 0/1 colorless Eldrazi Spawn creature tokens with \"Sacrifice this token: Add {C}.\"",
    "//MDFC//",
    "Drowned Jungle",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G} or {U}."
  ]

def drownyardLurker : CardDef :=
  fromOracle [
    "Drownyard Lurker",
    "{7}",
    "Creature — Eldrazi Trilobite",
    "7/7",
    "Vigilance",
    "When you cast or cycle Drownyard Lurker, create a 0/1 colorless Eldrazi Spawn creature token with \"Sacrifice this token: Add {C}.\"",
    "Cycling {2}{U} ({2}{U}, Discard this card: Draw a card.)"
  ]

def echoesOfEternity : CardDef :=
  fromOracle [
    "Echoes of Eternity",
    "{3}{C}{C}{C}",
    "Kindred Enchantment — Eldrazi",
    "If a triggered ability of a colorless spell you control or another colorless permanent you control triggers, that ability triggers an additional time.",
    "Whenever you cast a colorless spell, copy it. You may choose new targets for the copy. (A copy of a permanent spell becomes a token.)"
  ]

def eladamriKorvecdal : CardDef :=
  fromOracle [
    "Eladamri, Korvecdal",
    "{1}{G}{G}",
    "Legendary Creature — Elf Warrior",
    "3/3",
    "You may look at the top card of your library any time.",
    "You may cast creature spells from the top of your library.",
    "{G}, {T}, Tap two untapped creatures you control: Reveal a card from your hand or the top card of your library. If you reveal a creature card this way, put it onto the battlefield. Activate only during your turn."
  ]

def eldraziLinebreaker : CardDef :=
  fromOracle [
    "Eldrazi Linebreaker",
    "{1}{C}{R}",
    "Creature — Eldrazi",
    "3/3",
    "Devoid (This card has no color.)",
    "Trample",
    "At the beginning of combat on your turn, target creature you control gains haste and gets +X/+0 until end of turn, where X is the number of Eldrazi you control."
  ]

def eldraziRavager : CardDef :=
  fromOracle [
    "Eldrazi Ravager",
    "{5}{C}",
    "Creature — Eldrazi",
    "6/6",
    "Annihilator 1 (Whenever this creature attacks, defending player sacrifices a permanent of their choice.)",
    "Sacrifice two Eldrazi: Return this card from your graveyard to your hand.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def eldraziRepurposer : CardDef :=
  fromOracle [
    "Eldrazi Repurposer",
    "{2}{G}",
    "Creature — Eldrazi Drone",
    "3/3",
    "Devoid (This card has no color.)",
    "When you cast this spell and when this creature dies, create a 0/1 colorless Eldrazi Spawn creature token with \"Sacrifice this token: Add {C}.\""
  ]

def electrozoa : CardDef :=
  fromOracle [
    "Electrozoa",
    "{2}{U}",
    "Creature — Jellyfish",
    "3/1",
    "Flash",
    "Flying",
    "When this creature enters, you get {E}{E} (two energy counters).",
    "At the beginning of your first main phase, tap this creature unless you pay {E}."
  ]

def emeraldMedallion : CardDef :=
  fromOracle [
    "Emerald Medallion",
    "{2}",
    "Artifact",
    "Green spells you cast cost {1} less to cast."
  ]

def emissaryOfSoulfire : CardDef :=
  fromOracle [
    "Emissary of Soulfire",
    "{1}{W}{U}",
    "Creature — Djinn Monk",
    "1/4",
    "When this creature enters, you get {E}{E}{E} (three energy counters).",
    "Pay {E}{E}: Put an exalted counter on target creature you control. Activate only as a sorcery. (Whenever a creature you control attacks alone, it gets +1/+1 until end of turn for each instance of exalted among permanents you control.)"
  ]

def emperorOfBones : CardDef :=
  fromOracle [
    "Emperor of Bones",
    "{1}{B}",
    "Creature — Skeleton Noble",
    "2/2",
    "At the beginning of combat on your turn, exile up to one target card from a graveyard.",
    "{1}{B}: Adapt 2.",
    "Whenever one or more +1/+1 counters are put on this creature, put a creature card exiled with this creature onto the battlefield under your control with a finality counter on it. It gains haste. Sacrifice it at the beginning of the next end step."
  ]

def emrakulTheWorldAnew : CardDef :=
  fromOracle [
    "Emrakul, the World Anew",
    "{12}",
    "Legendary Creature — Eldrazi",
    "12/12",
    "When you cast this spell, gain control of all creatures target player controls.",
    "Flying, protection from spells and from permanents that were cast this turn",
    "When Emrakul leaves the battlefield, sacrifice all creatures you control.",
    "Madness—Pay six {C}."
  ]

def emrakulsMessenger : CardDef :=
  fromOracle [
    "Emrakul's Messenger",
    "{1}{U}",
    "Creature — Eldrazi Faerie Rogue",
    "2/1",
    "Devoid (This card has no color.)",
    "Flying",
    "Whenever you draw your second card each turn, create a 0/1 colorless Eldrazi Spawn creature token with \"Sacrifice this token: Add {C}.\""
  ]

def envoyOfTheAncestors : CardDef :=
  fromOracle [
    "Envoy of the Ancestors",
    "{2}{W}",
    "Creature — Human Cleric",
    "2/3",
    "Outlast {W} ({W}, {T}: Put a +1/+1 counter on this creature. Outlast only as a sorcery.)",
    "Modified creatures you control have lifelink. (Equipment, Auras you control, and counters are modifications.)"
  ]

def essenceReliquary : CardDef :=
  fromOracle [
    "Essence Reliquary",
    "{2}{W}",
    "Artifact",
    "{T}: Return another target permanent you control and all Auras you control attached to it to their owner's hand. Activate only during your turn."
  ]

def estridsInvocation : CardDef :=
  fromOracle [
    "Estrid's Invocation",
    "{2}{U}",
    "Enchantment",
    "You may have this enchantment enter as a copy of an enchantment you control, except it has \"At the beginning of your upkeep, you may exile this enchantment. If you do, return it to the battlefield under its owner's control.\""
  ]

def etchedSlith : CardDef :=
  fromOracle [
    "Etched Slith",
    "{1}{B}",
    "Artifact Creature — Phyrexian Slith",
    "1/1",
    "Menace",
    "Whenever this creature deals combat damage to a player, put a +1/+1 counter on it. When you do, you may remove a counter from another target permanent or opponent."
  ]

def etheriumPteramander : CardDef :=
  fromOracle [
    "Etherium Pteramander",
    "{B}",
    "Artifact Creature — Salamander Drake",
    "1/1",
    "Flying",
    "This creature can block only creatures with flying.",
    "{6}{B}: Adapt 4. This ability costs {1} less to activate for each other artifact you control. (If this creature has no +1/+1 counters on it, put four +1/+1 counters on it.)"
  ]

def evisceratorsInsight : CardDef :=
  fromOracle [
    "Eviscerator's Insight",
    "{1}{B}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice an artifact or creature.",
    "Draw two cards.",
    "Flashback {4}{B} (You may cast this card from your graveyard for its flashback cost and any additional costs. Then exile it.)"
  ]

def evolutionWitness : CardDef :=
  fromOracle [
    "Evolution Witness",
    "{2}{G}",
    "Creature — Elf Shaman Mutant",
    "2/1",
    "{1}{G}: Adapt 2. (If this creature has no +1/+1 counters on it, put two +1/+1 counters on it.)",
    "Whenever one or more +1/+1 counters are put on this creature, return target permanent card from your graveyard to your hand."
  ]

def expandingOoze : CardDef :=
  fromOracle [
    "Expanding Ooze",
    "{1}{B}{G}",
    "Creature — Ooze",
    "3/3",
    "{B}{G}: Adapt 1. (If this creature has no +1/+1 counters on it, put a +1/+1 counter on it.)",
    "Whenever this creature attacks, put a +1/+1 counter on target modified creature you control. (Equipment, Auras you control, and counters are modifications.)"
  ]

def expelTheUnworthy : CardDef :=
  fromOracle [
    "Expel the Unworthy",
    "{1}{W}",
    "Sorcery",
    "Kicker {2}{W} (You may pay an additional {2}{W} as you cast this spell.)",
    "Choose target creature with mana value 3 or less. If this spell was kicked, instead choose target creature. Exile the chosen creature, then its controller gains life equal to its mana value."
  ]

def faithfulWatchdog : CardDef :=
  fromOracle [
    "Faithful Watchdog",
    "{G}{W}",
    "Creature — Dog",
    "0/0",
    "Vigilance",
    "This creature enters with three +1/+1 counters on it."
  ]

def fanaticOfRhonas : CardDef :=
  fromOracle [
    "Fanatic of Rhonas",
    "{1}{G}",
    "Creature — Snake Druid",
    "1/4",
    "{T}: Add {G}.",
    "Ferocious — {T}: Add {G}{G}{G}{G}. Activate only if you control a creature with power 4 or greater.",
    "Eternalize {2}{G}{G} ({2}{G}{G}, Exile this card from your graveyard: Create a token that's a copy of it, except it's a 4/4 black Zombie Snake Druid with no mana cost. Eternalize only as a sorcery.)"
  ]

def fangedFlames : CardDef :=
  fromOracle [
    "Fanged Flames",
    "{1}{R}",
    "Sorcery",
    "Devoid (This card has no color.)",
    "Fanged Flames deals 4 damage to target creature or planeswalker. If that creature or planeswalker would die this turn, exile it instead."
  ]

def fangsOfKalonia : CardDef :=
  fromOracle [
    "Fangs of Kalonia",
    "{1}{G}",
    "Sorcery",
    "Put a +1/+1 counter on target creature you control, then double the number of +1/+1 counters on each creature that had a +1/+1 counter put on it this way.",
    "Overload {4}{G}{G} (You may cast this spell for its overload cost. If you do, change \"target\" in its text to \"each.\")"
  ]

def fellTheProfane : CardDef :=
  fromOracle [
    "Fell the Profane",
    "{2}{B}{B}",
    "Instant",
    "Destroy target creature or planeswalker.",
    "//MDFC//",
    "Fell Mire",
    "Land",
    "As this land enters, you may pay 3 life. If you don't, it enters tapped.",
    "{T}: Add {B}."
  ]

def fetidGargantua : CardDef :=
  fromOracle [
    "Fetid Gargantua",
    "{4}{B}",
    "Creature — Horror",
    "4/4",
    "{2}{B}: Adapt 2. (If this creature has no +1/+1 counters on it, put two +1/+1 counters on it.)",
    "Whenever one or more +1/+1 counters are put on this creature, you may draw two cards. If you do, you lose 2 life."
  ]

def flareOfCultivation : CardDef :=
  fromOracle [
    "Flare of Cultivation",
    "{1}{G}{G}",
    "Sorcery",
    "You may sacrifice a nontoken green creature rather than pay this spell's mana cost.",
    "Search your library for up to two basic land cards, reveal those cards, put one onto the battlefield tapped and the other into your hand, then shuffle."
  ]

def flareOfDenial : CardDef :=
  fromOracle [
    "Flare of Denial",
    "{1}{U}{U}",
    "Instant",
    "You may sacrifice a nontoken blue creature rather than pay this spell's mana cost.",
    "Counter target spell."
  ]

def flareOfDuplication : CardDef :=
  fromOracle [
    "Flare of Duplication",
    "{1}{R}{R}",
    "Instant",
    "You may sacrifice a nontoken red creature rather than pay this spell's mana cost.",
    "Copy target instant or sorcery spell. You may choose new targets for the copy."
  ]

def flareOfMalice : CardDef :=
  fromOracle [
    "Flare of Malice",
    "{2}{B}{B}",
    "Instant",
    "You may sacrifice a nontoken black creature rather than pay this spell's mana cost.",
    "Each opponent sacrifices a creature or planeswalker with the greatest mana value among creatures and planeswalkers they control."
  ]

def fledglingDragon : CardDef :=
  fromOracle [
    "Fledgling Dragon",
    "{2}{R}{R}",
    "Creature — Dragon",
    "2/2",
    "Flying",
    "Threshold — As long as there are seven or more cards in your graveyard, this creature gets +3/+3 and has \"{R}: This creature gets +1/+0 until end of turn.\""
  ]

def floodedStrand : CardDef :=
  fromOracle [
    "Flooded Strand",
    "Land",
    "{T}, Pay 1 life, Sacrifice this land: Search your library for a Plains or Island card, put it onto the battlefield, then shuffle."
  ]

def fowlStrike : CardDef :=
  fromOracle [
    "Fowl Strike",
    "{1}{G}",
    "Instant",
    "Destroy target creature with flying.",
    "Reinforce 2—{2}{G} ({2}{G}, Discard this card: Put two +1/+1 counters on target creature.)"
  ]

def frogmyrEnforcer : CardDef :=
  fromOracle [
    "Frogmyr Enforcer",
    "{7}",
    "Artifact Creature — Frog Myr",
    "4/4",
    "Prototype {3}{R} — 2/2 (You may cast this spell with different mana cost, color, and size. It keeps its abilities and types.)",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)"
  ]

def furnaceHellkite : CardDef :=
  fromOracle [
    "Furnace Hellkite",
    "{5}{R}{R}",
    "Artifact Creature — Dragon",
    "5/5",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "Flying",
    "{R}: This creature gets +1/+0 until end of turn."
  ]

def galvanicDischarge : CardDef :=
  fromOracle [
    "Galvanic Discharge",
    "{R}",
    "Instant",
    "Choose target creature or planeswalker. You get {E}{E}{E} (three energy counters), then you may pay any amount of {E}. Galvanic Discharge deals that much damage to that permanent."
  ]

def genkuFutureShaper : CardDef :=
  fromOracle [
    "Genku, Future Shaper",
    "{2}{W}{U}",
    "Legendary Creature — Moonfolk Wizard",
    "2/5",
    "Whenever another nontoken permanent you control leaves the battlefield, choose one that hasn't been chosen this turn. Create a creature token with those characteristics.",
    "• 2/2 white Fox with vigilance.",
    "• 1/2 blue Moonfolk with flying.",
    "• 1/1 black Rat with lifelink.",
    "{3}{W}{U}: Put a +1/+1 counter on each creature you control."
  ]

def ghostfireSlice : CardDef :=
  fromOracle [
    "Ghostfire Slice",
    "{2}{R}",
    "Instant",
    "Devoid (This card has no color.)",
    "This spell costs {2} less to cast if an opponent controls a multicolored permanent.",
    "Ghostfire Slice deals 4 damage to any target."
  ]

def giftOfTheViper : CardDef :=
  fromOracle [
    "Gift of the Viper",
    "{G}",
    "Instant",
    "Put a +1/+1 counter, a reach counter, and a deathtouch counter on target creature. Untap it."
  ]

def glaringFleshraker : CardDef :=
  fromOracle [
    "Glaring Fleshraker",
    "{2}{C}",
    "Creature — Eldrazi Drone",
    "2/2",
    "Whenever you cast a colorless spell, create a 0/1 colorless Eldrazi Spawn creature token with \"Sacrifice this token: Add {C}.\"",
    "Whenever another colorless creature you control enters, this creature deals 1 damage to each opponent."
  ]

def glasswingGrace : CardDef :=
  fromOracle [
    "Glasswing Grace",
    "{3}{W/B}{W/B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and has flying and lifelink.",
    "//MDFC//",
    "Age-Graced Chapel",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W} or {B}."
  ]

def glyphElemental : CardDef :=
  fromOracle [
    "Glyph Elemental",
    "{1}{W}",
    "Enchantment Creature — Elemental",
    "2/2",
    "Bestow {1}{W} (If you cast this card for its bestow cost, it's an Aura spell with enchant creature. It becomes a creature again if it's not attached.)",
    "Landfall — Whenever a land you control enters, put a +1/+1 counter on this permanent.",
    "Enchanted creature gets +1/+1 for each +1/+1 counter on this Aura."
  ]

def goldenTailTrainer : CardDef :=
  fromOracle [
    "Golden-Tail Trainer",
    "{1}{G}{W}",
    "Creature — Fox Samurai",
    "1/3",
    "Aura and Equipment spells you cast cost {X} less to cast, where X is this creature's power.",
    "Whenever this creature attacks, other modified creatures you control get +X/+X until end of turn, where X is this creature's power. (Equipment, Auras you control, and counters are modifications.)"
  ]

def gravedig : CardDef :=
  fromOracle [
    "Gravedig",
    "{1}{B}",
    "Sorcery",
    "Choose one —",
    "• Target player creates a 2/2 black Zombie creature token.",
    "• Return target creature card from your graveyard to your hand.",
    "Entwine {2} (Choose both if you pay the entwine cost.)"
  ]

def grimServant : CardDef :=
  fromOracle [
    "Grim Servant",
    "{3}{B}",
    "Creature — Zombie Warlock",
    "3/2",
    "Menace",
    "When this creature enters, search your library for a card with mana value less than or equal to your devotion to black, reveal it, put it into your hand, then shuffle. You lose 3 life. (Each {B} in the mana costs of permanents you control counts toward your devotion to black.)"
  ]

def gristVoraciousLarva : CardDef :=
  fromOracle [
    "Grist, Voracious Larva",
    "{G}",
    "Legendary Creature — Insect",
    "1/2",
    "Deathtouch",
    "Whenever Grist or another creature you control enters, if it entered from your graveyard or you cast it from your graveyard, you may pay {G}. If you do, exile Grist, then return it to the battlefield transformed under its owner's control.",
    "//",
    "Grist, the Plague Swarm",
    "Legendary Planeswalker — Grist",
    "Loyalty: 3",
    "Color indicator: Black, Green",
    "+1: Create a 1/1 black and green Insect creature token, then mill two cards. Put a deathtouch counter on the token if a black card was milled this way.",
    "−2: Destroy target artifact or enchantment.",
    "−6: For each creature card in your graveyard, create a token that's a copy of it, except it's a 1/1 black and green Insect."
  ]

def guardianOfTheForgotten : CardDef :=
  fromOracle [
    "Guardian of the Forgotten",
    "{3}{W}",
    "Creature — Elephant Warrior",
    "4/4",
    "Vigilance",
    "Whenever a modified creature you control dies, manifest the top card of your library. (Equipment, Auras you control, and counters are modifications. To manifest a card, put it onto the battlefield face down as a 2/2 creature. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def guideOfSouls : CardDef :=
  fromOracle [
    "Guide of Souls",
    "{W}",
    "Creature — Human Cleric",
    "1/2",
    "Whenever another creature you control enters, you gain 1 life and get {E} (an energy counter).",
    "Whenever you attack, you may pay {E}{E}{E}. When you do, put two +1/+1 counters and a flying counter on target attacking creature. It becomes an Angel in addition to its other types."
  ]

def herigastEruptingNullkite : CardDef :=
  fromOracle [
    "Herigast, Erupting Nullkite",
    "{9}",
    "Legendary Creature — Eldrazi Dragon",
    "6/6",
    "Emerge {6}{R}{R} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, you may exile your hand. If you do, draw three cards.",
    "Flying",
    "Each creature spell you cast has emerge. The emerge cost is equal to its mana cost."
  ]

def hexgoldSlith : CardDef :=
  fromOracle [
    "Hexgold Slith",
    "{1}{W}",
    "Creature — Slith",
    "2/1",
    "When this creature enters, you get {E}{E} (two energy counters).",
    "Whenever this creature attacks, you may pay {E}{E}. If you do, it gains first strike until end of turn.",
    "Whenever this creature deals combat damage to a player, put a +1/+1 counter on it."
  ]

def hopeEnderCoatl : CardDef :=
  fromOracle [
    "Hope-Ender Coatl",
    "{2}{U}",
    "Creature — Eldrazi Snake",
    "2/2",
    "Devoid (This card has no color.)",
    "Flash",
    "When you cast this spell, counter target spell an opponent controls unless they pay {1}.",
    "Flying"
  ]

def horridShadowspinner : CardDef :=
  fromOracle [
    "Horrid Shadowspinner",
    "{1}{U}{B}",
    "Creature — Horror",
    "2/3",
    "Lifelink",
    "Whenever this creature attacks, you may draw cards equal to its power. If you do, discard that many cards."
  ]

def horrificAssault : CardDef :=
  fromOracle [
    "Horrific Assault",
    "{G}",
    "Sorcery",
    "Target creature you control deals damage equal to its power to target creature or planeswalker you don't control. If you control an Eldrazi, you gain 3 life."
  ]

def hydraTrainer : CardDef :=
  fromOracle [
    "Hydra Trainer",
    "{1}{G}",
    "Creature — Human Warrior",
    "1/1",
    "You may exert this creature as it attacks. When you do, target creature gets +X/+X until end of turn, where X is the number of counters on permanents you control. (An exerted creature won't untap during your next untap step.)",
    "{2}{G}: Adapt 2. (If this creature has no +1/+1 counters on it, put two +1/+1 counters on it.)"
  ]

def hydroelectricSpecimen : CardDef :=
  fromOracle [
    "Hydroelectric Specimen",
    "{2}{U}",
    "Creature — Weird",
    "1/4",
    "Flash",
    "When this creature enters, you may change the target of target instant or sorcery spell with a single target to this creature.",
    "//MDFC//",
    "Hydroelectric Laboratory",
    "Land",
    "As this land enters, you may pay 3 life. If you don't, it enters tapped.",
    "{T}: Add {U}."
  ]

def idolOfFalseGods : CardDef :=
  fromOracle [
    "Idol of False Gods",
    "{2}",
    "Kindred Artifact — Eldrazi",
    "{1}{C}, {T}: Create a 0/1 colorless Eldrazi Spawn creature token with \"Sacrifice this token: Add {C}.\"",
    "Whenever another Eldrazi you control dies, put a +1/+1 counter on this artifact.",
    "As long as this artifact has eight or more +1/+1 counters on it, it's a 0/0 creature in addition to its other types and it has annihilator 2."
  ]

def imskirIronEater : CardDef :=
  fromOracle [
    "Imskir Iron-Eater",
    "{6}{B}{R}",
    "Legendary Creature — Demon",
    "5/5",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "When Imskir enters, you draw X cards and you lose X life, where X is half the number of artifacts you control, rounded down.",
    "{3}{R}, Sacrifice an artifact: Imskir deals damage equal to the sacrificed artifact's mana value to any target."
  ]

def indebtedSpirit : CardDef :=
  fromOracle [
    "Indebted Spirit",
    "{W}",
    "Enchantment Creature — Spirit",
    "1/1",
    "Bestow {2}{W} (If you cast this card for its bestow cost, it's an Aura spell with enchant creature. It becomes a creature again if it's not attached.)",
    "Afterlife 1 (When this permanent is put into a graveyard from the battlefield, create a 1/1 white and black Spirit creature token with flying.)",
    "Enchanted creature gets +1/+1 and has afterlife 1."
  ]

def infernalCaptor : CardDef :=
  fromOracle [
    "Infernal Captor",
    "{3}{R}",
    "Creature — Devil Rogue",
    "3/3",
    "Exploit (When this creature enters, you may sacrifice a creature.)",
    "When this creature exploits a creature, gain control of target artifact or creature until end of turn. Untap that permanent. It gains haste until end of turn."
  ]

def inspiredInventor : CardDef :=
  fromOracle [
    "Inspired Inventor",
    "{2}{W}",
    "Creature — Human Artificer",
    "2/2",
    "When this creature enters, choose one —",
    "• You get {E}{E}{E} (three energy counters).",
    "• Put a +1/+1 counter on target creature.",
    "• Create a 1/1 colorless Servo artifact creature token."
  ]

def inventorsAxe : CardDef :=
  fromOracle [
    "Inventor's Axe",
    "{R}",
    "Artifact — Equipment",
    "Flash",
    "When this Equipment enters, you get {E}{E} (two energy counters).",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +2/+0.",
    "Equip—Pay {E}{E}."
  ]

def invertPolarity : CardDef :=
  fromOracle [
    "Invert Polarity",
    "{U}{U}{R}",
    "Instant",
    "Choose target spell, then flip a coin. If you win the flip, gain control of that spell and you may choose new targets for it. If you lose the flip, counter that spell."
  ]

def itThatHeraldsTheEnd : CardDef :=
  fromOracle [
    "It That Heralds the End",
    "{1}{C}",
    "Creature — Eldrazi Drone",
    "2/2",
    "Colorless spells you cast with mana value 7 or greater cost {1} less to cast.",
    "Other colorless creatures you control get +1/+1."
  ]

def izzetGeneratorium : CardDef :=
  fromOracle [
    "Izzet Generatorium",
    "{U}{R}",
    "Artifact",
    "If you would get one or more {E} (energy counters), you get that many plus one {E} instead.",
    "{T}: Draw a card. Activate only if you've paid or lost four or more {E} this turn."
  ]

def jetMedallion : CardDef :=
  fromOracle [
    "Jet Medallion",
    "{2}",
    "Artifact",
    "Black spells you cast cost {1} less to cast."
  ]

def joltedAwake : CardDef :=
  fromOracle [
    "Jolted Awake",
    "{W}",
    "Sorcery",
    "Choose up to one target artifact or creature card in your graveyard. You get {E}{E} (two energy counters). Then you may pay an amount of {E} equal to that card's mana value. If you do, return it from your graveyard to the battlefield.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def junkDiver : CardDef :=
  fromOracle [
    "Junk Diver",
    "{3}",
    "Artifact Creature — Bird",
    "1/1",
    "Flying",
    "When this creature dies, return another target artifact card from your graveyard to your hand."
  ]

def kaaliaOfTheVast : CardDef :=
  fromOracle [
    "Kaalia of the Vast",
    "{1}{R}{W}{B}",
    "Legendary Creature — Human Cleric",
    "2/2",
    "Flying",
    "Whenever Kaalia attacks an opponent, you may put an Angel, Demon, or Dragon creature card from your hand onto the battlefield tapped and attacking that opponent."
  ]

def kamiOfJealousThirst : CardDef :=
  fromOracle [
    "Kami of Jealous Thirst",
    "{2}{B}",
    "Creature — Spirit",
    "1/3",
    "Deathtouch",
    "{4}{B}: Each opponent loses 2 life and you gain 2 life. This ability costs {4}{B} less to activate if you've drawn three or more cards this turn. Activate only once each turn."
  ]

def kozilekTheBrokenReality : CardDef :=
  fromOracle [
    "Kozilek, the Broken Reality",
    "{9}",
    "Legendary Creature — Eldrazi",
    "9/9",
    "When you cast this spell, up to two target players each manifest two cards from their hands. For each card manifested this way, you draw a card. (To manifest a card, put it onto the battlefield face down as a 2/2 creature. Turn it face up any time for its mana cost if it's a creature card.)",
    "Other colorless creatures you control get +3/+2."
  ]

def kozileksCommand : CardDef :=
  fromOracle [
    "Kozilek's Command",
    "{X}{C}{C}",
    "Kindred Instant — Eldrazi",
    "Choose two —",
    "• Target player creates X 0/1 colorless Eldrazi Spawn creature tokens with \"Sacrifice this token: Add {C}.\"",
    "• Target player scries X, then draws a card.",
    "• Exile target creature with mana value X or less.",
    "• Exile up to X target cards from graveyards."
  ]

def kozileksUnsealing : CardDef :=
  fromOracle [
    "Kozilek's Unsealing",
    "{2}{U}",
    "Enchantment",
    "Devoid (This card has no color.)",
    "Whenever you cast a creature spell with mana value 4, 5, or 6, create two 0/1 colorless Eldrazi Spawn creature tokens with \"Sacrifice this token: Add {C}.\"",
    "Whenever you cast a creature spell with mana value 7 or greater, draw three cards."
  ]

def kudoKingAmongBears : CardDef :=
  fromOracle [
    "Kudo, King Among Bears",
    "{G}{W}",
    "Legendary Creature — Bear",
    "2/2",
    "Other creatures have base power and toughness 2/2 and are Bears in addition to their other types."
  ]

def legionLeadership : CardDef :=
  fromOracle [
    "Legion Leadership",
    "{1}{R/W}",
    "Instant",
    "Until end of turn, double target creature's power and it gains first strike.",
    "//MDFC//",
    "Legion Stronghold",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R} or {W}."
  ]

def lethalThrowdown : CardDef :=
  fromOracle [
    "Lethal Throwdown",
    "{B}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a creature or sacrifice a modified creature. (Equipment, Auras you control, and counters are modifications.)",
    "Destroy target creature or planeswalker. If the modified creature was sacrificed, draw a card."
  ]

def lionUmbra : CardDef :=
  fromOracle [
    "Lion Umbra",
    "{G}{G}",
    "Enchantment — Aura",
    "Enchant modified creature (Equipment, Auras its controller controls, and counters are modifications.)",
    "Enchanted creature gets +3/+3 and has reach and vigilance.",
    "Umbra armor (If enchanted creature would be destroyed, instead remove all damage from it and destroy this Aura.)"
  ]

def malevolentRumble : CardDef :=
  fromOracle [
    "Malevolent Rumble",
    "{1}{G}",
    "Sorcery",
    "Reveal the top four cards of your library. You may put a permanent card from among them into your hand. Put the rest into your graveyard. Create a 0/1 colorless Eldrazi Spawn creature token with \"Sacrifice this token: Add {C}.\""
  ]

def mandibularKite : CardDef :=
  fromOracle [
    "Mandibular Kite",
    "{W}",
    "Artifact — Equipment",
    "Living weapon (When this Equipment enters, create a 0/0 black Phyrexian Germ creature token, then attach this to it.)",
    "Equipped creature gets +1/+1 and has flying.",
    "Equip {3}{W}"
  ]

def marionetteApprentice : CardDef :=
  fromOracle [
    "Marionette Apprentice",
    "{1}{B}",
    "Creature — Human Artificer",
    "1/2",
    "Fabricate 1 (When this creature enters, put a +1/+1 counter on it or create a 1/1 colorless Servo artifact creature token.)",
    "Whenever another creature or artifact you control is put into a graveyard from the battlefield, each opponent loses 1 life."
  ]

def meltdown : CardDef :=
  fromOracle [
    "Meltdown",
    "{X}{R}",
    "Sorcery",
    "Destroy each artifact with mana value X or less."
  ]

def metastaticEvangel : CardDef :=
  fromOracle [
    "Metastatic Evangel",
    "{1}{W}",
    "Creature — Phyrexian Human Cleric",
    "3/1",
    "Whenever another nontoken creature you control enters, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def meteoricMace : CardDef :=
  fromOracle [
    "Meteoric Mace",
    "{4}{R}{R}",
    "Artifact — Equipment",
    "Equipped creature gets +4/+0 and has trample.",
    "Equip {4}",
    "Cascade (When you cast this spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order.)"
  ]

def mindlessConscription : CardDef :=
  fromOracle [
    "Mindless Conscription",
    "{2}{B}",
    "Enchantment",
    "When this enchantment enters and whenever you draw your third card each turn, amass Zombies 3. (Put three +1/+1 counters on an Army you control. It's also a Zombie. If you don't control an Army, create a 0/0 black Zombie Army creature token first.)"
  ]

def moggMob : CardDef :=
  fromOracle [
    "Mogg Mob",
    "{R}{R}{R}",
    "Creature — Goblin",
    "3/3",
    "Sacrifice this creature: It deals 3 damage divided as you choose among one, two, or three targets."
  ]

def moltenGatekeeper : CardDef :=
  fromOracle [
    "Molten Gatekeeper",
    "{2}{R}",
    "Artifact Creature — Golem",
    "2/3",
    "Whenever another creature you control enters, this creature deals 1 damage to each opponent.",
    "Unearth {R} ({R}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def monstrousVortex : CardDef :=
  fromOracle [
    "Monstrous Vortex",
    "{3}{G}",
    "Enchantment",
    "Whenever you cast a creature spell with power 5 or greater, discover X, where X is that spell's mana value. (Exile cards from the top of your library until you exile a nonland card with that mana value or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def monumentalHenge : CardDef :=
  fromOracle [
    "Monumental Henge",
    "Land",
    "This land enters tapped unless you control a Plains.",
    "{T}: Add {W}.",
    "{2}{W}{W}, {T}: Look at the top five cards of your library. You may reveal a historic card from among them and put it into your hand. Put the rest on the bottom of your library in a random order. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def musterTheDeparted : CardDef :=
  fromOracle [
    "Muster the Departed",
    "{2}{W}",
    "Enchantment",
    "When this enchantment enters, create a 1/1 white Spirit creature token with flying.",
    "Morbid — At the beginning of your end step, if a creature died this turn, populate. (Create a token that's a copy of a creature token you control.)"
  ]

def naduWingedWisdom : CardDef :=
  fromOracle [
    "Nadu, Winged Wisdom",
    "{1}{G}{U}",
    "Legendary Creature — Bird Wizard",
    "3/4",
    "Flying",
    "Creatures you control have \"Whenever this creature becomes the target of a spell or ability, reveal the top card of your library. If it's a land card, put it onto the battlefield. Otherwise, put it into your hand. This ability triggers only twice each turn.\""
  ]

def nethergoyf : CardDef :=
  fromOracle [
    "Nethergoyf",
    "{B}",
    "Creature — Lhurgoyf",
    "*/1+*",
    "Nethergoyf's power is equal to the number of card types among cards in your graveyard and its toughness is equal to that number plus 1.",
    "Escape—{2}{B}, Exile any number of other cards from your graveyard with four or more card types among them. (You may cast this card from your graveyard for its escape cost.)"
  ]

def nightshadeDryad : CardDef :=
  fromOracle [
    "Nightshade Dryad",
    "{1}{G}",
    "Creature — Dryad",
    "1/2",
    "Deathtouch",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color."
  ]

def nullElementalBlast : CardDef :=
  fromOracle [
    "Null Elemental Blast",
    "{C}",
    "Instant",
    "Choose one —",
    "• Counter target multicolored spell.",
    "• Destroy target multicolored permanent."
  ]

def nulldrifter : CardDef :=
  fromOracle [
    "Nulldrifter",
    "{7}",
    "Creature — Eldrazi Elemental",
    "4/4",
    "When you cast this spell, draw two cards.",
    "Flying",
    "Annihilator 1 (Whenever this creature attacks, defending player sacrifices a permanent of their choice.)",
    "Evoke {2}{U} (You may cast this spell for its evoke cost. If you do, it's sacrificed when it enters.)"
  ]

def nyxbornHydra : CardDef :=
  fromOracle [
    "Nyxborn Hydra",
    "{X}{G}",
    "Enchantment Creature — Hydra",
    "0/1",
    "Bestow {X}{G}{G} (If you cast this card for its bestow cost, it's an Aura spell with enchant creature. It becomes a creature again if it's not attached.)",
    "Reach, trample",
    "This permanent enters with X +1/+1 counters on it.",
    "Enchanted creature gets +1/+1 for each +1/+1 counter on this Aura and has reach and trample."
  ]

def nyxbornUnicorn : CardDef :=
  fromOracle [
    "Nyxborn Unicorn",
    "{1}{W}",
    "Enchantment Creature — Unicorn",
    "2/2",
    "Bestow {3}{W} (If you cast this card for its bestow cost, it's an Aura spell with enchant creature. It becomes a creature again if it's not attached.)",
    "Mentor (Whenever this creature attacks, put a +1/+1 counter on target attacking creature with lesser power.)",
    "Enchanted creature gets +2/+2 and has mentor."
  ]

def obstinateGargoyle : CardDef :=
  fromOracle [
    "Obstinate Gargoyle",
    "{1}{W}{B}",
    "Artifact Creature — Gargoyle",
    "2/2",
    "This creature has flying as long as it's modified. (Equipment, Auras you control, and counters are modifications.)",
    "Persist (When this creature dies, if it had no -1/-1 counters on it, return it to the battlefield under its owner's control with a -1/-1 counter on it.)"
  ]

def ocelotPride : CardDef :=
  fromOracle [
    "Ocelot Pride",
    "{W}",
    "Creature — Cat",
    "1/1",
    "First strike, lifelink",
    "Ascend (If you control ten or more permanents, you get the city's blessing for the rest of the game.)",
    "At the beginning of your end step, if you gained life this turn, create a 1/1 white Cat creature token. Then if you have the city's blessing, for each token you control that entered this turn, create a token that's a copy of it."
  ]

def onduKnotmaster : CardDef :=
  fromOracle [
    "Ondu Knotmaster",
    "{2}{W}{B}",
    "Creature — Kor Rogue",
    "2/2",
    "Lifelink",
    "Whenever another modified creature you control dies, put two +1/+1 counters on this creature.",
    "//ADV//",
    "Throw a Line",
    "{W}{B}",
    "Sorcery — Adventure",
    "Distribute two +1/+1 counters among one or two target creatures. (Then exile this card. You may cast the creature later from exile.)"
  ]

def orimsChant : CardDef :=
  fromOracle [
    "Orim's Chant",
    "{W}",
    "Instant",
    "Kicker {W} (You may pay an additional {W} as you cast this spell.)",
    "Target player can't cast spells this turn. If this spell was kicked, creatures can't attack this turn."
  ]

def partyThrasher : CardDef :=
  fromOracle [
    "Party Thrasher",
    "{1}{R}",
    "Creature — Lizard Wizard",
    "1/4",
    "Noncreature spells you cast from exile have convoke. (Each creature you tap while casting a noncreature spell from exile pays for {1} or one mana of that creature's color.)",
    "At the beginning of your first main phase, you may discard a card. If you do, exile the top two cards of your library, then choose one of them. You may play that card this turn."
  ]

def pathOfAnnihilation : CardDef :=
  fromOracle [
    "Path of Annihilation",
    "{3}{G}",
    "Enchantment",
    "Devoid (This card has no color.)",
    "When this enchantment enters, create two 0/1 colorless Eldrazi Spawn creature tokens with \"Sacrifice this token: Add {C}.\"",
    "Eldrazi you control have \"{T}: Add one mana of any color.\"",
    "Whenever you cast a creature spell with mana value 7 or greater, you gain 4 life."
  ]

def pearlMedallion : CardDef :=
  fromOracle [
    "Pearl Medallion",
    "{2}",
    "Artifact",
    "White spells you cast cost {1} less to cast."
  ]

def petrifyingMeddler : CardDef :=
  fromOracle [
    "Petrifying Meddler",
    "{4}{U}",
    "Creature — Eldrazi",
    "4/5",
    "Devoid (This card has no color.)",
    "When you cast this spell, tap up to one target creature and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Reach"
  ]

def pheliaExuberantShepherd : CardDef :=
  fromOracle [
    "Phelia, Exuberant Shepherd",
    "{1}{W}",
    "Legendary Creature — Dog",
    "2/2",
    "Flash",
    "Whenever Phelia attacks, exile up to one other target nonland permanent. At the beginning of the next end step, return that card to the battlefield under its owner's control. If it entered under your control, put a +1/+1 counter on Phelia."
  ]

def phlageTitanOfFiresFury : CardDef :=
  fromOracle [
    "Phlage, Titan of Fire's Fury",
    "{1}{R}{W}",
    "Legendary Creature — Elder Giant",
    "6/6",
    "When Phlage enters, sacrifice it unless it escaped.",
    "Whenever Phlage enters or attacks, it deals 3 damage to any target and you gain 3 life.",
    "Escape—{R}{R}{W}{W}, Exile five other cards from your graveyard. (You may cast this card from your graveyard for its escape cost.)"
  ]

def phyrexianIronworks : CardDef :=
  fromOracle [
    "Phyrexian Ironworks",
    "{2}{R}",
    "Artifact",
    "Whenever you attack, you get {E} (an energy counter).",
    "{T}, Pay {E}{E}{E}: Create a 3/3 colorless Phyrexian Golem artifact creature token. Activate only as a sorcery."
  ]

def pinnacleMonk : CardDef :=
  fromOracle [
    "Pinnacle Monk",
    "{3}{R}{R}",
    "Creature — Djinn Monk",
    "2/2",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "When this creature enters, return target instant or sorcery card from your graveyard to your hand.",
    "//MDFC//",
    "Mystic Peak",
    "Land",
    "As this land enters, you may pay 3 life. If you don't, it enters tapped.",
    "{T}: Add {R}."
  ]

def planarGenesis : CardDef :=
  fromOracle [
    "Planar Genesis",
    "{G}{U}",
    "Instant",
    "Look at the top four cards of your library. You may put a land card from among them onto the battlefield tapped. If you don't, put a card from among them into your hand. Put the rest on the bottom of your library in a random order."
  ]

def pollutedDelta : CardDef :=
  fromOracle [
    "Polluted Delta",
    "Land",
    "{T}, Pay 1 life, Sacrifice this land: Search your library for an Island or Swamp card, put it onto the battlefield, then shuffle."
  ]

def powerbalance : CardDef :=
  fromOracle [
    "Powerbalance",
    "{R}{R}",
    "Enchantment",
    "Whenever an opponent casts a spell, you may reveal the top card of your library. If you do, you may cast that card without paying its mana cost if the two spells have the same mana value."
  ]

def priestOfTitania : CardDef :=
  fromOracle [
    "Priest of Titania",
    "{1}{G}",
    "Creature — Elf Druid",
    "1/1",
    "{T}: Add {G} for each Elf on the battlefield."
  ]

def primalPrayers : CardDef :=
  fromOracle [
    "Primal Prayers",
    "{2}{G}{G}",
    "Enchantment",
    "When this enchantment enters, you get {E}{E} (two energy counters).",
    "You may cast creature spells with mana value 3 or less by paying {E} rather than paying their mana costs. If you cast a spell this way, you may cast it as though it had flash."
  ]

def propagatorDrone : CardDef :=
  fromOracle [
    "Propagator Drone",
    "{1}{G}",
    "Creature — Eldrazi Drone",
    "2/2",
    "Devoid (This card has no color.)",
    "Creature tokens you control have evolve. (They have \"Whenever a creature you control enters, if it has greater power or toughness than this token, put a +1/+1 counter on this token.\" They see this creature enter.)",
    "{3}{G}: Create a 0/1 colorless Eldrazi Spawn creature token with \"Sacrifice this token: Add {C}.\""
  ]

def proudPackRhino : CardDef :=
  fromOracle [
    "Proud Pack-Rhino",
    "{2}{W}",
    "Creature — Rhino",
    "3/3",
    "When this creature enters, choose one —",
    "• Put a shield counter on target permanent. (If it would be dealt damage or destroyed, remove a shield counter from it instead.)",
    "• Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def psychicFrog : CardDef :=
  fromOracle [
    "Psychic Frog",
    "{U}{B}",
    "Creature — Frog",
    "1/2",
    "Whenever this creature deals combat damage to a player or planeswalker, draw a card.",
    "Discard a card: Put a +1/+1 counter on this creature.",
    "Exile three cards from your graveyard: This creature gains flying until end of turn."
  ]

def pyreticRebirth : CardDef :=
  fromOracle [
    "Pyretic Rebirth",
    "{2}{B}{R}",
    "Instant",
    "Return target artifact or creature card from your graveyard to your hand. Pyretic Rebirth deals damage equal to that card's mana value to up to one target creature or planeswalker."
  ]

def questForTheNecropolis : CardDef :=
  fromOracle [
    "Quest for the Necropolis",
    "{B}",
    "Enchantment",
    "Landfall — Whenever a land you control enters, put a quest counter on this enchantment.",
    "{5}{B}, Sacrifice this enchantment: Put target creature card from a graveyard onto the battlefield under your control. This ability costs {1} less to activate for each quest counter on this enchantment. Activate only as a sorcery."
  ]

def ralAndTheImplicitMaze : CardDef :=
  fromOracle [
    "Ral and the Implicit Maze",
    "{3}{R}{R}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — This Saga deals 2 damage to each creature and planeswalker your opponents control.",
    "II — You may discard a card. If you do, exile the top two cards of your library. You may play them until the end of your next turn.",
    "III — Create a Spellgorger Weird token. (It's a {2}{R} 2/2 Weird creature with \"Whenever you cast a noncreature spell, put a +1/+1 counter on Spellgorger Weird.\")"
  ]

def ralMonsoonMage : CardDef :=
  fromOracle [
    "Ral, Monsoon Mage",
    "{1}{R}",
    "Legendary Creature — Human Wizard",
    "1/3",
    "Instant and sorcery spells you cast cost {1} less to cast.",
    "Whenever you cast an instant or sorcery spell during your turn, flip a coin. If you lose the flip, Ral deals 1 damage to you. If you win the flip, you may exile Ral. If you do, return him to the battlefield transformed under his owner's control.",
    "//",
    "Ral, Leyline Prodigy",
    "Legendary Planeswalker — Ral",
    "Loyalty: 2",
    "Color indicator: Blue, Red",
    "Ral enters with an additional loyalty counter on him for each instant and sorcery spell you've cast this turn.",
    "+1: Until your next turn, instant and sorcery spells you cast cost {1} less to cast.",
    "−2: Ral deals 2 damage divided as you choose among one or two targets. Draw a card if you control a blue permanent other than Ral.",
    "−8: Exile the top eight cards of your library. You may cast instant and sorcery spells from among them this turn without paying their mana costs."
  ]

def razorgrassAmbush : CardDef :=
  fromOracle [
    "Razorgrass Ambush",
    "{1}{W}",
    "Instant",
    "Razorgrass Ambush deals 3 damage to target attacking or blocking creature.",
    "//MDFC//",
    "Razorgrass Field",
    "Land",
    "As this land enters, you may pay 3 life. If you don't, it enters tapped.",
    "{T}: Add {W}."
  ]

def recklessPyrosurfer : CardDef :=
  fromOracle [
    "Reckless Pyrosurfer",
    "{1}{R}",
    "Creature — Human Scout",
    "2/2",
    "Haste",
    "Landfall — Whenever a land you control enters, this creature gains battle cry until end of turn. (Whenever this creature attacks, each other attacking creature gets +1/+0 until end of turn. Each instance of battle cry triggers separately.)"
  ]

def recruiterOfTheGuard : CardDef :=
  fromOracle [
    "Recruiter of the Guard",
    "{2}{W}",
    "Creature — Human Soldier",
    "1/1",
    "When this creature enters, you may search your library for a creature card with toughness 2 or less, reveal it, put it into your hand, then shuffle."
  ]

def reefWorm : CardDef :=
  fromOracle [
    "Reef Worm",
    "{3}{U}",
    "Creature — Worm",
    "0/1",
    "When this creature dies, create a 3/3 blue Fish creature token with \"When this token dies, create a 6/6 blue Whale creature token with 'When this token dies, create a 9/9 blue Kraken creature token.'\""
  ]

def refurbishedFamiliar : CardDef :=
  fromOracle [
    "Refurbished Familiar",
    "{3}{B}",
    "Artifact Creature — Zombie Rat",
    "2/1",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "Flying",
    "When this creature enters, each opponent discards a card. For each opponent who can't, you draw a card."
  ]

def reiteratingBolt : CardDef :=
  fromOracle [
    "Reiterating Bolt",
    "{1}{R}",
    "Sorcery",
    "Replicate—Pay {E}{E}{E}. (When you cast this spell, copy it for each time you paid its replicate cost. You may choose new targets for the copies.)",
    "Reiterating Bolt deals 3 damage to target creature or planeswalker."
  ]

def retrofittedTransmogrant : CardDef :=
  fromOracle [
    "Retrofitted Transmogrant",
    "{B}",
    "Artifact Creature — Zombie",
    "1/1",
    "{3}{B}: Return this card from your graveyard to the battlefield tapped with two +1/+1 counters on it."
  ]

def revitalizingRepast : CardDef :=
  fromOracle [
    "Revitalizing Repast",
    "{B/G}",
    "Instant",
    "Put a +1/+1 counter on target creature. It gains indestructible until end of turn.",
    "//MDFC//",
    "Old-Growth Grove",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B} or {G}."
  ]

def riddleGateGargoyle : CardDef :=
  fromOracle [
    "Riddle Gate Gargoyle",
    "{W}{U}",
    "Artifact Creature — Gargoyle",
    "2/2",
    "Flying",
    "When this creature enters, you get {E}{E}{E} (three energy counters).",
    "Whenever you attack, you may pay {E}{E}. When you do, target creature you control gains lifelink until end of turn."
  ]

def ripplesOfUndeath : CardDef :=
  fromOracle [
    "Ripples of Undeath",
    "{1}{B}",
    "Enchantment",
    "At the beginning of your first main phase, mill three cards. Then you may pay {1} and 3 life. If you do, put a card from among those cards into your hand."
  ]

def roilCartographer : CardDef :=
  fromOracle [
    "Roil Cartographer",
    "{1}{U}",
    "Creature — Merfolk Rogue",
    "1/3",
    "Landfall — Whenever a land you control enters, you get {E} (an energy counter).",
    "{T}, Pay six {E}: Draw three cards."
  ]

def rosecotKnight : CardDef :=
  fromOracle [
    "Rosecot Knight",
    "{4}{W}",
    "Creature — Human Knight",
    "3/4",
    "Vigilance",
    "When this creature enters, look at the top six cards of your library. You may reveal an artifact or enchantment card from among them and put it into your hand. Put the rest on the bottom of your library in a random order. If you didn't put a card into your hand this way, put a +1/+1 counter on this creature."
  ]

def rosheenRoaringProphet : CardDef :=
  fromOracle [
    "Rosheen, Roaring Prophet",
    "{2}{R}{G}",
    "Legendary Creature — Giant Shaman",
    "4/4",
    "When Rosheen enters, mill six cards. You may put a card with {X} in its mana cost from among them into your hand.",
    "{T}: Reveal any number of cards with {X} in their mana cost in your hand. Add {C}{C} for each card revealed this way. Spend this mana only on costs that contain {X}."
  ]

def rubyMedallion : CardDef :=
  fromOracle [
    "Ruby Medallion",
    "{2}",
    "Artifact",
    "Red spells you cast cost {1} less to cast."
  ]

def rushOfInspiration : CardDef :=
  fromOracle [
    "Rush of Inspiration",
    "{1}{U/R}{U/R}",
    "Instant",
    "Draw two cards. Then discard a card at random unless you pay {E}{E} (two energy counters).",
    "//MDFC//",
    "Crackling Falls",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U} or {R}."
  ]

def sageOfTheUnknowable : CardDef :=
  fromOracle [
    "Sage of the Unknowable",
    "{1}{U}",
    "Creature — Human Wizard",
    "0/4",
    "{T}: Add {C}. Spend this mana only to cast a colorless spell or to activate an ability."
  ]

def sapphireMedallion : CardDef :=
  fromOracle [
    "Sapphire Medallion",
    "{2}",
    "Artifact",
    "Blue spells you cast cost {1} less to cast."
  ]

def sarpadianSimulacrum : CardDef :=
  fromOracle [
    "Sarpadian Simulacrum",
    "{R}",
    "Artifact Creature — Goblin",
    "1/1",
    "Haste",
    "{3}{R}, Sacrifice this creature: It deals 4 damage to target creature."
  ]

def scurrilousSentry : CardDef :=
  fromOracle [
    "Scurrilous Sentry",
    "{3}{B}",
    "Creature — Human Knight Rogue",
    "2/3",
    "Menace",
    "Whenever this creature enters or attacks, it connives. (Draw a card, then discard a card. If you discarded a nonland card, put a +1/+1 counter on this creature.)"
  ]

def scurryOfGremlins : CardDef :=
  fromOracle [
    "Scurry of Gremlins",
    "{2}{R}{W}",
    "Enchantment",
    "When this enchantment enters, create two 1/1 red Gremlin creature tokens. Then you get an amount of {E} (energy counters) equal to the number of creatures you control.",
    "Pay {E}{E}{E}{E}: Creatures you control get +1/+0 and gain haste until end of turn."
  ]

def seethingLandscape : CardDef :=
  fromOracle [
    "Seething Landscape",
    "Land",
    "{T}: Add {C}.",
    "{T}, Sacrifice this land: Search your library for a basic Island, Swamp, or Mountain card, put it onto the battlefield tapped, then shuffle.",
    "Cycling {U}{B}{R} ({U}{B}{R}, Discard this card: Draw a card.)"
  ]

def serumVisionary : CardDef :=
  fromOracle [
    "Serum Visionary",
    "{2}{U}",
    "Creature — Vedalken Wizard",
    "2/2",
    "When this creature enters, draw a card, then scry 2."
  ]

def shadowOfTheSecondSun : CardDef :=
  fromOracle [
    "Shadow of the Second Sun",
    "{4}{U}{U}",
    "Enchantment — Aura",
    "Enchant player",
    "At the beginning of each of enchanted player's postcombat main phases, there is an additional beginning phase after this phase. (The end step happens after the added untap, upkeep, and draw steps.)"
  ]

def shelteringLandscape : CardDef :=
  fromOracle [
    "Sheltering Landscape",
    "Land",
    "{T}: Add {C}.",
    "{T}, Sacrifice this land: Search your library for a basic Mountain, Forest, or Plains card, put it onto the battlefield tapped, then shuffle.",
    "Cycling {R}{G}{W} ({R}{G}{W}, Discard this card: Draw a card.)"
  ]

def shiftingWoodland : CardDef :=
  fromOracle [
    "Shifting Woodland",
    "Land",
    "This land enters tapped unless you control a Forest.",
    "{T}: Add {G}.",
    "Delirium — {2}{G}{G}: This land becomes a copy of target permanent card in your graveyard until end of turn. Activate only if there are four or more card types among cards in your graveyard."
  ]

def shilgengarSireOfFamine : CardDef :=
  fromOracle [
    "Shilgengar, Sire of Famine",
    "{3}{B}{B}",
    "Legendary Creature — Elder Demon",
    "6/6",
    "Flying",
    "Sacrifice another creature: Create a Blood token. If you sacrificed an Angel this way, create a number of Blood tokens equal to its toughness instead.",
    "{W/B}{W/B}{W/B}, Sacrifice six Blood tokens: Return each creature card from your graveyard to the battlefield with a finality counter on it. Those creatures are Vampires in addition to their other types."
  ]

def shriekingDrake : CardDef :=
  fromOracle [
    "Shrieking Drake",
    "{U}",
    "Creature — Drake",
    "1/1",
    "Flying",
    "When this creature enters, return a creature you control to its owner's hand."
  ]

def siegeSmash : CardDef :=
  fromOracle [
    "Siege Smash",
    "{1}{R}",
    "Instant",
    "Split second (As long as this spell is on the stack, players can't cast spells or activate abilities that aren't mana abilities.)",
    "Choose one —",
    "• Destroy target artifact.",
    "• Target creature gets +3/+2 and gains trample until end of turn."
  ]

def signatureSlam : CardDef :=
  fromOracle [
    "Signature Slam",
    "{2}{G}",
    "Instant",
    "Put a +1/+1 counter on target creature you control, then each modified creature you control deals damage equal to its power to target creature you don't control. (Equipment, Auras you control, and counters are modifications.)"
  ]

def sinkIntoStupor : CardDef :=
  fromOracle [
    "Sink into Stupor",
    "{1}{U}{U}",
    "Instant",
    "Return target spell or nonland permanent an opponent controls to its owner's hand.",
    "//MDFC//",
    "Soporific Springs",
    "Land",
    "As this land enters, you may pay 3 life. If you don't, it enters tapped.",
    "{T}: Add {U}."
  ]

def six : CardDef :=
  fromOracle [
    "Six",
    "{2}{G}",
    "Legendary Creature — Treefolk",
    "2/4",
    "Reach",
    "Whenever Six attacks, mill three cards. You may put a land card from among them into your hand.",
    "During your turn, nonland permanent cards in your graveyard have retrace. (You may cast permanent cards from your graveyard by discarding a land card in addition to paying their other costs.)"
  ]

def skitteringPrecursor : CardDef :=
  fromOracle [
    "Skittering Precursor",
    "{2}{R}",
    "Creature — Eldrazi Drone",
    "3/3",
    "Devoid (This card has no color.)",
    "Menace",
    "Whenever you sacrifice a nontoken permanent, create a 0/1 colorless Eldrazi Spawn creature token with \"Sacrifice this token: Add {C}.\""
  ]

def skoaEmbermage : CardDef :=
  fromOracle [
    "Skoa, Embermage",
    "{4}{R}{R}",
    "Legendary Creature — Goblin Wizard",
    "4/4",
    "When Skoa enters, it deals 4 damage to any target.",
    "Grandeur — Discard another card named Skoa, Embermage, Sacrifice two Mountains: Skoa deals 4 damage to any target."
  ]

def smeltedChargebug : CardDef :=
  fromOracle [
    "Smelted Chargebug",
    "{1}{R}",
    "Artifact Creature — Insect",
    "1/3",
    "Menace",
    "When this creature enters, you get {E}{E} (two energy counters).",
    "Whenever this creature attacks, you may pay {E}. If you do, another target attacking creature gets +1/+0 and gains menace until end of turn."
  ]

def snappingVoidcraw : CardDef :=
  fromOracle [
    "Snapping Voidcraw",
    "{1}{G}{U}",
    "Creature — Eldrazi Turtle",
    "1/3",
    "Devoid (This card has no color.)",
    "{T}: Add {C}{C}.",
    "{3}{C}, {T}: Draw a card."
  ]

def sneakySnacker : CardDef :=
  fromOracle [
    "Sneaky Snacker",
    "{U}{B}",
    "Creature — Faerie Rogue",
    "2/1",
    "Flying",
    "When you draw your third card in a turn, return this card from your graveyard to the battlefield tapped."
  ]

def solsticeZealot : CardDef :=
  fromOracle [
    "Solstice Zealot",
    "{2}{W}",
    "Creature — Rhino Cleric",
    "2/3",
    "When this creature enters, you get {E}{E} (two energy counters).",
    "{T}, Pay {E}: Tap target creature."
  ]

def sorinOfHouseMarkov : CardDef :=
  fromOracle [
    "Sorin of House Markov",
    "{1}{B}",
    "Legendary Creature — Human Noble",
    "1/4",
    "Lifelink",
    "Extort (Whenever you cast a spell, you may pay {W/B}. If you do, each opponent loses 1 life and you gain that much life.)",
    "At the beginning of each of your postcombat main phases, if you gained 3 or more life this turn, exile Sorin, then return him to the battlefield transformed under his owner's control.",
    "//",
    "Sorin, Ravenous Neonate",
    "Legendary Planeswalker — Sorin",
    "Loyalty: 3",
    "Color indicator: White, Black",
    "Extort (Whenever you cast a spell, you may pay {W/B}. If you do, each opponent loses 1 life and you gain that much life.)",
    "+2: Create a Food token.",
    "−1: Sorin deals damage equal to the amount of life you gained this turn to any target.",
    "−6: Gain control of target creature. It becomes a Vampire in addition to its other types. Put a lifelink counter on it if you control a white permanent other than that creature or Sorin."
  ]

def sowingMycospawn : CardDef :=
  fromOracle [
    "Sowing Mycospawn",
    "{3}{G}",
    "Creature — Eldrazi Fungus",
    "3/3",
    "Devoid (This card has no color.)",
    "Kicker {1}{C} (You may pay an additional {1}{C} as you cast this spell.)",
    "When you cast this spell, search your library for a land card, put it onto the battlefield, then shuffle.",
    "When you cast this spell, if it was kicked, exile target land."
  ]

def spawnGangCommander : CardDef :=
  fromOracle [
    "Spawn-Gang Commander",
    "{3}{R}{R}",
    "Creature — Eldrazi Goblin",
    "2/2",
    "Devoid (This card has no color.)",
    "When you cast this spell, create three 0/1 colorless Eldrazi Spawn creature tokens with \"Sacrifice this token: Add {C}.\"",
    "{1}{C}, Sacrifice an Eldrazi: This creature deals 2 damage to any target."
  ]

def springheartNantuko : CardDef :=
  fromOracle [
    "Springheart Nantuko",
    "{1}{G}",
    "Enchantment Creature — Insect Monk",
    "1/1",
    "Bestow {1}{G}",
    "Enchanted creature gets +1/+1.",
    "Landfall — Whenever a land you control enters, you may pay {1}{G} if this permanent is attached to a creature you control. If you do, create a token that's a copy of that creature. If you didn't create a token this way, create a 1/1 green Insect creature token."
  ]

def spymastersVault : CardDef :=
  fromOracle [
    "Spymaster's Vault",
    "Land",
    "This land enters tapped unless you control a Swamp.",
    "{T}: Add {B}.",
    "{B}, {T}: Target creature you control connives X, where X is the number of creatures that died this turn. (Draw X cards, then discard X cards. Put a +1/+1 counter on that creature for each nonland card discarded this way.)"
  ]

def staticPrison : CardDef :=
  fromOracle [
    "Static Prison",
    "{W}",
    "Enchantment",
    "When this enchantment enters, exile target nonland permanent an opponent controls until this enchantment leaves the battlefield. You get {E}{E} (two energy counters).",
    "At the beginning of your first main phase, sacrifice this enchantment unless you pay {E}."
  ]

def strengthOfTheHarvest : CardDef :=
  fromOracle [
    "Strength of the Harvest",
    "{2}{G/W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 for each creature and/or enchantment you control.",
    "//MDFC//",
    "Haven of the Harvest",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G} or {W}."
  ]

def strixSerenade : CardDef :=
  fromOracle [
    "Strix Serenade",
    "{U}",
    "Instant",
    "Counter target artifact, creature, or planeswalker spell. Its controller creates a 2/2 blue Bird creature token with flying."
  ]

def stumpStomp : CardDef :=
  fromOracle [
    "Stump Stomp",
    "{1}{R/G}",
    "Sorcery",
    "Target creature you control deals damage equal to its power to target creature or planeswalker you don't control.",
    "//MDFC//",
    "Burnwillow Clearing",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R} or {G}."
  ]

def sunderingEruption : CardDef :=
  fromOracle [
    "Sundering Eruption",
    "{2}{R}",
    "Sorcery",
    "Destroy target land. Its controller may search their library for a basic land card, put it onto the battlefield tapped, then shuffle. Creatures without flying can't block this turn.",
    "//MDFC//",
    "Volcanic Fissure",
    "Land",
    "As this land enters, you may pay 3 life. If you don't, it enters tapped.",
    "{T}: Add {R}."
  ]

def suppressionRay : CardDef :=
  fromOracle [
    "Suppression Ray",
    "{3}{W/U}{W/U}",
    "Sorcery",
    "Tap all creatures target player controls. You may pay any amount of {E}. If you do, choose up to that many creatures tapped this way. Put a stun counter on each of them. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "//MDFC//",
    "Orderly Plaza",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W} or {U}."
  ]

def sylvanSafekeeper : CardDef :=
  fromOracle [
    "Sylvan Safekeeper",
    "{G}",
    "Creature — Human Wizard",
    "1/1",
    "Sacrifice a land: Target creature you control gains shroud until end of turn. (It can't be the target of spells or abilities.)"
  ]

def tamiyoInquisitiveStudent : CardDef :=
  fromOracle [
    "Tamiyo, Inquisitive Student",
    "{U}",
    "Legendary Creature — Moonfolk Wizard",
    "0/3",
    "Flying",
    "Whenever Tamiyo attacks, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "When you draw your third card in a turn, exile Tamiyo, then return her to the battlefield transformed under her owner's control.",
    "//",
    "Tamiyo, Seasoned Scholar",
    "Legendary Planeswalker — Tamiyo",
    "Loyalty: 2",
    "Color indicator: Blue, Green",
    "+2: Until your next turn, whenever a creature attacks you or a planeswalker you control, it gets -1/-0 until end of turn.",
    "−3: Return target instant or sorcery card from your graveyard to your hand. If it's a green card, add one mana of any color.",
    "−7: Draw cards equal to half the number of cards in your library, rounded up. You get an emblem with \"You have no maximum hand size.\""
  ]

def tamiyoMeetsTheStoryCircle : CardDef :=
  fromOracle [
    "Tamiyo Meets the Story Circle",
    "{1}{U}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Until your next turn, whenever a creature attacks you or a planeswalker you control, it gets -2/-0 until end of turn.",
    "II — Discard any number of cards, then investigate twice for each card discarded this way.",
    "III — Shuffle up to three target cards from your graveyard into your library."
  ]

def temperamentalOozewagg : CardDef :=
  fromOracle [
    "Temperamental Oozewagg",
    "{3}{G}",
    "Creature — Ooze Brushwagg",
    "4/4",
    "{2}{G}: Adapt 2. (If this creature has no +1/+1 counters on it, put two +1/+1 counters on it.)",
    "Modified creatures you control have trample. (Equipment, Auras you control, and counters are modifications.)"
  ]

def tempestHarvester : CardDef :=
  fromOracle [
    "Tempest Harvester",
    "{1}{U}",
    "Creature — Merfolk Wizard",
    "2/1",
    "When this creature enters, you get {E}{E} (two energy counters).",
    "{T}, Pay {E}: Draw a card, then discard a card."
  ]

def territoryCuller : CardDef :=
  fromOracle [
    "Territory Culler",
    "{4}{G}",
    "Creature — Eldrazi",
    "7/5",
    "Devoid (This card has no color.)",
    "Reach",
    "Landfall — Whenever a land you control enters, look at the top card of your library. If it's a creature card, you may reveal it and put it into your hand. If you don't put the card into your hand, you may put it into your graveyard."
  ]

def theCreationOfAvacyn : CardDef :=
  fromOracle [
    "The Creation of Avacyn",
    "{1}{B}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Search your library for a card, exile it face down, then shuffle.",
    "II — Turn the exiled card face up. If it's a creature card, you lose life equal to its mana value.",
    "III — You may put the exiled card onto the battlefield if it's a creature card. If you don't put it onto the battlefield, put it into its owner's hand."
  ]

def theHungerTideRises : CardDef :=
  fromOracle [
    "The Hunger Tide Rises",
    "{2}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I, II, III — Create a 1/1 black and green Insect creature token.",
    "IV — Sacrifice any number of creatures. Search your library and/or graveyard for a creature card with mana value less than or equal to the number of creatures sacrificed this way and put it onto the battlefield. If you search your library this way, shuffle."
  ]

def theNecrobloom : CardDef :=
  fromOracle [
    "The Necrobloom",
    "{1}{W}{B}{G}",
    "Legendary Creature — Plant",
    "2/7",
    "Landfall — Whenever a land you control enters, create a 0/1 green Plant creature token. If you control seven or more lands with different names, create a 2/2 black Zombie creature token instead.",
    "Land cards in your graveyard have dredge 2. (You may return a land card from your graveyard to your hand and mill two cards instead of drawing a card.)"
  ]

def thiefOfExistence : CardDef :=
  fromOracle [
    "Thief of Existence",
    "{1}{C}{G}",
    "Creature — Eldrazi",
    "3/4",
    "Devoid (This card has no color.)",
    "When you cast this spell, exile up to one target noncreature, nonland permanent an opponent controls with mana value 4 or less. If you do, Thief of Existence gains \"When this creature leaves the battlefield, target opponent draws a card.\""
  ]

def thrabenCharm : CardDef :=
  fromOracle [
    "Thraben Charm",
    "{1}{W}",
    "Instant",
    "Choose one —",
    "• Thraben Charm deals damage equal to twice the number of creatures you control to target creature.",
    "• Destroy target enchantment.",
    "• Exile any number of target players' graveyards."
  ]

def thrivingSkyclaw : CardDef :=
  fromOracle [
    "Thriving Skyclaw",
    "{2}{R}{R}",
    "Creature — Cat Dragon",
    "3/2",
    "Flying",
    "When this creature enters, you get {E}{E}{E} (three energy counters).",
    "Whenever this creature attacks, you may pay {E}{E}{E}. If you do, put a +1/+1 counter on it."
  ]

def titansVanguard : CardDef :=
  fromOracle [
    "Titans' Vanguard",
    "{3}{R}{G}",
    "Creature — Eldrazi",
    "5/5",
    "Devoid (This card has no color.)",
    "When you cast this spell and whenever this creature attacks, put a +1/+1 counter on each colorless creature you control.",
    "Trample"
  ]

def trickstersElk : CardDef :=
  fromOracle [
    "Trickster's Elk",
    "{2}{G}",
    "Enchantment Creature — Elk",
    "3/3",
    "Bestow {1}{G} (If you cast this card for its bestow cost, it's an Aura spell with enchant creature. It becomes a creature again if it's not attached.)",
    "Enchanted creature loses all abilities and is a green Elk creature with base power and toughness 3/3."
  ]

def tritonWavebreaker : CardDef :=
  fromOracle [
    "Triton Wavebreaker",
    "{U}",
    "Enchantment Creature — Merfolk Wizard",
    "1/1",
    "Bestow {1}{U} (If you cast this card for its bestow cost, it's an Aura spell with enchant creature. It becomes a creature again if it's not attached.)",
    "As long as this permanent is a creature, it has prowess. (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "Enchanted creature gets +1/+1 and has prowess."
  ]

def tuneTheNarrative : CardDef :=
  fromOracle [
    "Tune the Narrative",
    "{U}",
    "Instant",
    "Draw a card. You get {E}{E} (two energy counters)."
  ]

def twistedLandscape : CardDef :=
  fromOracle [
    "Twisted Landscape",
    "Land",
    "{T}: Add {C}.",
    "{T}, Sacrifice this land: Search your library for a basic Swamp, Mountain, or Forest card, put it onto the battlefield tapped, then shuffle.",
    "Cycling {B}{R}{G} ({B}{R}{G}, Discard this card: Draw a card.)"
  ]

def twistedRiddlekeeper : CardDef :=
  fromOracle [
    "Twisted Riddlekeeper",
    "{8}",
    "Creature — Eldrazi Sphinx",
    "5/5",
    "Emerge {5}{C}{U} (You may cast this spell by sacrificing a creature and paying the emerge cost reduced by that creature's mana value.)",
    "When you cast this spell, tap up to two target permanents. Put a stun counter on each of them. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Flying"
  ]

def uginsBinding : CardDef :=
  fromOracle [
    "Ugin's Binding",
    "{2}{U}",
    "Instant",
    "Devoid (This card has no color.)",
    "Return target nonland permanent you don't control to its owner's hand.",
    "Whenever you cast a colorless spell with mana value 7 or greater, you may exile this card from your graveyard. When you do, return each nonland permanent you don't control to its owner's hand."
  ]

def uginsLabyrinth : CardDef :=
  fromOracle [
    "Ugin's Labyrinth",
    "Land",
    "Imprint — When this land enters, you may exile a colorless card with mana value 7 or greater from your hand.",
    "{T}: Add {C}. If a card is exiled with this land, add {C}{C} instead.",
    "{T}: Return the exiled card to its owner's hand."
  ]

def ulamogTheDefiler : CardDef :=
  fromOracle [
    "Ulamog, the Defiler",
    "{10}",
    "Legendary Creature — Eldrazi",
    "7/7",
    "When you cast this spell, target opponent exiles the top half of their library, rounded up.",
    "Ward—Sacrifice two permanents.",
    "Ulamog enters with a number of +1/+1 counters on it equal to the greatest mana value among cards in exile.",
    "Ulamog has annihilator X, where X is the number of +1/+1 counters on it."
  ]

def unfathomableTruths : CardDef :=
  fromOracle [
    "Unfathomable Truths",
    "{4}{U}",
    "Instant",
    "Devoid (This card has no color.)",
    "Draw three cards and create a 0/1 colorless Eldrazi Spawn creature token with \"Sacrifice this token: Add {C}.\""
  ]

def unstableAmulet : CardDef :=
  fromOracle [
    "Unstable Amulet",
    "{1}{R}",
    "Artifact",
    "When this artifact enters, you get {E}{E} (two energy counters).",
    "Whenever you cast a spell from anywhere other than your hand, this artifact deals 1 damage to each opponent.",
    "{T}, Pay {E}{E}: Exile the top card of your library. You may play it until you exile another card with this artifact."
  ]

def urzasCave : CardDef :=
  fromOracle [
    "Urza's Cave",
    "Land — Urza's Cave",
    "{T}: Add {C}.",
    "{3}, {T}, Sacrifice this land: Search your library for a land card, put it onto the battlefield tapped, then shuffle."
  ]

def urzasIncubator : CardDef :=
  fromOracle [
    "Urza's Incubator",
    "{3}",
    "Artifact",
    "As this artifact enters, choose a creature type.",
    "Creature spells of the chosen type cost {2} less to cast."
  ]

def utterInsignificance : CardDef :=
  fromOracle [
    "Utter Insignificance",
    "{1}{U}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "Enchanted creature loses all abilities and has base power and toughness 1/1.",
    "{2}{C}: Exile enchanted creature."
  ]

def vexingBauble : CardDef :=
  fromOracle [
    "Vexing Bauble",
    "{1}",
    "Artifact",
    "Whenever a player casts a spell, if no mana was spent to cast it, counter that spell.",
    "{1}, {T}, Sacrifice this artifact: Draw a card."
  ]

def voidpouncer : CardDef :=
  fromOracle [
    "Voidpouncer",
    "{1}{R}",
    "Creature — Eldrazi",
    "3/1",
    "Devoid (This card has no color.)",
    "Kicker {2}{C} (You may pay an additional {2}{C} as you cast this spell.)",
    "If this creature was kicked, it enters with two +1/+1 counters and a trample counter on it and with haste."
  ]

def volatileStormdrake : CardDef :=
  fromOracle [
    "Volatile Stormdrake",
    "{1}{U}",
    "Creature — Drake",
    "3/2",
    "Flying, hexproof from activated and triggered abilities",
    "When this creature enters, exchange control of this creature and target creature an opponent controls. If you do, you get {E}{E}{E}{E}, then sacrifice that creature unless you pay an amount of {E} equal to its mana value."
  ]

def voltstormAngel : CardDef :=
  fromOracle [
    "Voltstorm Angel",
    "{3}{W}{W}",
    "Creature — Angel",
    "4/4",
    "Flying",
    "When this creature enters, you get {E}{E}{E} (three energy counters).",
    "At the beginning of combat on your turn, you may pay {E}{E}. When you do, choose one —",
    "• This creature gains vigilance and lifelink until end of turn.",
    "• Other creatures you control get +1/+1 until end of turn."
  ]

def warpedTusker : CardDef :=
  fromOracle [
    "Warped Tusker",
    "{7}",
    "Creature — Eldrazi Boar Beast",
    "6/8",
    "Reach",
    "When you cast or cycle Warped Tusker, create a 0/1 colorless Eldrazi Spawn creature token with \"Sacrifice this token: Add {C}.\"",
    "Cycling {2}{G} ({2}{G}, Discard this card: Draw a card.)"
  ]

def warrenSoultrader : CardDef :=
  fromOracle [
    "Warren Soultrader",
    "{2}{B}",
    "Creature — Zombie Goblin Wizard",
    "3/3",
    "Pay 1 life, Sacrifice another creature: Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def wastescapeBattlemage : CardDef :=
  fromOracle [
    "Wastescape Battlemage",
    "{1}{C}",
    "Creature — Eldrazi Wizard",
    "2/2",
    "Kicker {G} and/or {1}{U}",
    "When you cast this spell, if it was kicked with its {G} kicker, exile target artifact or enchantment an opponent controls.",
    "When you cast this spell, if it was kicked with its {1}{U} kicker, return target creature an opponent controls to its owner's hand."
  ]

def waterloggedTeachings : CardDef :=
  fromOracle [
    "Waterlogged Teachings",
    "{3}{U/B}",
    "Instant",
    "Search your library for an instant card or a card with flash, reveal it, put it into your hand, then shuffle.",
    "//MDFC//",
    "Inundated Archive",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U} or {B}."
  ]

def wheelOfPotential : CardDef :=
  fromOracle [
    "Wheel of Potential",
    "{2}{R}",
    "Sorcery",
    "You get {E}{E}{E} (three energy counters), then you may pay any amount of {E}.",
    "Each player may exile their hand and draw a number of cards equal to the amount of {E} paid this way. If seven or more {E} was paid this way, you may play cards you own exiled this way until the end of your next turn."
  ]

def windsweptHeath : CardDef :=
  fromOracle [
    "Windswept Heath",
    "Land",
    "{T}, Pay 1 life, Sacrifice this land: Search your library for a Forest or Plains card, put it onto the battlefield, then shuffle."
  ]

def wingIt : CardDef :=
  fromOracle [
    "Wing It",
    "{1}{W}",
    "Instant",
    "Target creature gets +2/+2 until end of turn. Put a flying counter on it. Scry 1."
  ]

def winterMoon : CardDef :=
  fromOracle [
    "Winter Moon",
    "{2}",
    "Artifact",
    "Players can't untap more than one nonbasic land during their untap steps."
  ]

def wirewoodSymbiote : CardDef :=
  fromOracle [
    "Wirewood Symbiote",
    "{G}",
    "Creature — Insect",
    "1/1",
    "Return an Elf you control to its owner's hand: Untap target creature. Activate only once each turn."
  ]

def witchEnchanter : CardDef :=
  fromOracle [
    "Witch Enchanter",
    "{3}{W}",
    "Creature — Human Warlock",
    "2/2",
    "When this creature enters, destroy target artifact or enchantment an opponent controls.",
    "//MDFC//",
    "Witch-Blessed Meadow",
    "Land",
    "As this land enters, you may pay 3 life. If you don't, it enters tapped.",
    "{T}: Add {W}."
  ]

def witherAndBloom : CardDef :=
  fromOracle [
    "Wither and Bloom",
    "{1}{B}",
    "Instant",
    "Target creature gets -3/-3 until end of turn.",
    "{1}{B}, Exile this card from your graveyard: Put a +1/+1 counter on target creature you control. Activate only as a sorcery."
  ]

def woodedFoothills : CardDef :=
  fromOracle [
    "Wooded Foothills",
    "Land",
    "{T}, Pay 1 life, Sacrifice this land: Search your library for a Mountain or Forest card, put it onto the battlefield, then shuffle."
  ]

def wornPowerstone : CardDef :=
  fromOracle [
    "Worn Powerstone",
    "{3}",
    "Artifact",
    "This artifact enters tapped.",
    "{T}: Add {C}{C}."
  ]

def wrathOfTheSkies : CardDef :=
  fromOracle [
    "Wrath of the Skies",
    "{X}{W}{W}",
    "Sorcery",
    "You get X {E} (energy counters), then you may pay any amount of {E}. Destroy each artifact, creature, and enchantment with mana value less than or equal to the amount of {E} paid this way."
  ]

def writhingChrysalis : CardDef :=
  fromOracle [
    "Writhing Chrysalis",
    "{2}{R}{G}",
    "Creature — Eldrazi Drone",
    "2/3",
    "Devoid (This card has no color.)",
    "When you cast this spell, create two 0/1 colorless Eldrazi Spawn creature tokens with \"Sacrifice this token: Add {C}.\"",
    "Reach",
    "Whenever you sacrifice another Eldrazi, put a +1/+1 counter on this creature."
  ]

def wumpusAberration : CardDef :=
  fromOracle [
    "Wumpus Aberration",
    "{3}{G}",
    "Creature — Eldrazi Beast",
    "6/6",
    "Devoid (This card has no color.)",
    "When you cast this spell, if {C} wasn't spent to cast it, target opponent may put a creature card from their hand onto the battlefield.",
    "Trample"
  ]

def wurmcoilLarva : CardDef :=
  fromOracle [
    "Wurmcoil Larva",
    "{3}{B}{B}",
    "Artifact Creature — Phyrexian Wurm",
    "3/3",
    "Deathtouch, lifelink",
    "When this creature dies, create a 1/2 black Phyrexian Wurm artifact creature token with deathtouch and a 2/1 black Phyrexian Wurm artifact creature token with lifelink."
  ]

/-- Every unique playable card in *Modern Horizons 3* (MH3). -/
def modernHorizons3Cards : Array CardDef := #[
  abstruseAppropriation, accursedMarauder, aerieAuxiliary, aetherRevolt,
  aetherSpike, ajaniFellsTheGodsire, ajaniNacatlPariah, ampedRaptor,
  amphibianDownpour, angelOfTheRuins, annoyedAltisaur, arcboundCondor,
  archwayOfInnovation, arenaOfGlory, argentDais, arnaKennerudSkycaptain,
  ashlingFlameDancer, barbarianRing, baskingBroodscale, bespokeBattlewagon,
  birthingRitual, bloodsoakedInsight, bloodstainedMire, boggartTrawler,
  bountifulLandscape, brainsurge, branchingEvolution, breakerOfCreation,
  breatheYourLast, breyaEtheriumShaper, bridgeworksBattle, buriedAlive,
  cephalidColiseum, charitableLevy, chthonianNightmare, collectiveResistance,
  colossalDreadmask, conduitGoblin, consignToMemory, consumingCorruption,
  contaminatedLandscape, copycrook, corruptedShapeshifter, crabomination,
  cranialRam, cursedMirror, cursedWombat, cyclopsSuperconductor,
  deceptiveLandscape, decreeOfJustice, deemInferior, deepAnalysis,
  depthDefiler, desertedTemple, detectivesPhoenix, devourerOfDestiny,
  discipleOfFreyalise, disruptorFlute, distinguishedConjurer, dogUmbra,
  dreadmobile, dreamdrinkerVampire, dreamtideWhale, drossclaw,
  drownerOfTruth, drownyardLurker, echoesOfEternity, eladamriKorvecdal,
  eldraziLinebreaker, eldraziRavager, eldraziRepurposer, electrozoa,
  emeraldMedallion, emissaryOfSoulfire, emperorOfBones, emrakulTheWorldAnew,
  emrakulsMessenger, envoyOfTheAncestors, essenceReliquary, estridsInvocation,
  etchedSlith, etheriumPteramander, evisceratorsInsight, evolutionWitness,
  expandingOoze, expelTheUnworthy, faithfulWatchdog, fanaticOfRhonas,
  fangedFlames, fangsOfKalonia, fellTheProfane, fetidGargantua,
  flareOfCultivation, flareOfDenial, flareOfDuplication, flareOfFortitude,
  flareOfMalice, fledglingDragon, floodedStrand, flusterstorm,
  forebodingLandscape, forest, fowlStrike, frogmyrEnforcer,
  furnaceHellkite, galvanicDischarge, genkuFutureShaper, ghostfireSlice,
  giftOfTheViper, glaringFleshraker, glasswingGrace, glimpseTheImpossible,
  glyphElemental, goldenTailTrainer, gravedig, grimServant,
  gristVoraciousLarva, guardianOfTheForgotten, guideOfSouls, harbingerOfTheSeas,
  herigastEruptingNullkite, hexgoldSlith, hopeEnderCoatl, horridShadowspinner,
  horrificAssault, hydraTrainer, hydroelectricSpecimen, idolOfFalseGods,
  imskirIronEater, indebtedSpirit, infernalCaptor, inspiredInventor,
  inventorsAxe, invertPolarity, island, itThatHeraldsTheEnd,
  izzetGeneratorium, jetMedallion, joltedAwake, junkDiver,
  kaaliaOfTheVast, kamiOfJealousThirst, kappaCannoneer, kozilekTheBrokenReality,
  kozileksCommand, kozileksUnsealing, krrikSonOfYawgmoth, kudoKingAmongBears,
  laeliaTheBladeReforged, legionLeadership, lethalThrowdown, lionUmbra,
  malevolentRumble, mandibularKite, marionetteApprentice, meltdown,
  metastaticEvangel, meteoricMace, mindlessConscription, moggMob,
  moltenGatekeeper, monstrousVortex, monumentalHenge, mountain,
  musterTheDeparted, nadiersNightblade, naduWingedWisdom, necrodominance,
  nestingGrounds, nethergoyf, nightshadeDryad, nullElementalBlast,
  nulldrifter, nyxbornHydra, nyxbornUnicorn, obstinateGargoyle,
  ocelotPride, onduKnotmaster, ophiomancer, orimsChant,
  partyThrasher, pathOfAnnihilation, pearlEarImperialAdvisor, pearlMedallion,
  perilousLandscape, petrifyingMeddler, pheliaExuberantShepherd, phlageTitanOfFiresFury,
  phyrexianIronworks, phyrexianTower, pinnacleMonk, plains,
  planarGenesis, pollutedDelta, powerbalance, priestOfTitania,
  primalPrayers, propagatorDrone, proudPackRhino, psychicFrog,
  pyreticRebirth, questForTheNecropolis, ralAndTheImplicitMaze, ralMonsoonMage,
  razorgrassAmbush, recklessPyrosurfer, recruiterOfTheGuard, reefWorm,
  refurbishedFamiliar, reiteratingBolt, retrofittedTransmogrant, revitalizingRepast,
  riddleGateGargoyle, ripplesOfUndeath, roilCartographer, rosecotKnight,
  rosheenRoaringProphet, rubyMedallion, rushOfInspiration, sageOfTheUnknowable,
  sapphireMedallion, sarpadianSimulacrum, scurrilousSentry, scurryOfGremlins,
  seethingLandscape, serumVisionary, sevinnesReclamation, shadowOfTheSecondSun,
  shatteredLandscape, shelteringLandscape, shiftingWoodland, shilgengarSireOfFamine,
  shriekingDrake, siegeSmash, signatureSlam, sinkIntoStupor,
  six, skitteringPrecursor, skoaEmbermage, smeltedChargebug,
  snappingVoidcraw, sneakySnacker, snowCoveredWastes, solarTransformer,
  solsticeZealot, sorinOfHouseMarkov, sowingMycospawn, spawnGangCommander,
  springheartNantuko, spymastersVault, staticPrison, strengthOfTheHarvest,
  strixSerenade, stumpStomp, sunderingEruption, suppressionRay,
  swamp, sylvanSafekeeper, tamiyoInquisitiveStudent, tamiyoMeetsTheStoryCircle,
  temperamentalOozewagg, tempestHarvester, territoryCuller, theCreationOfAvacyn,
  theHungerTideRises, theNecrobloom, thiefOfExistence, thrabenCharm,
  thrivingSkyclaw, titansVanguard, toxicDeluge, tranquilLandscape,
  trickstersElk, tritonWavebreaker, tuneTheNarrative, twistedLandscape,
  twistedRiddlekeeper, uginsBinding, uginsLabyrinth, ulamogTheDefiler,
  unfathomableTruths, unstableAmulet, urzasCave, urzasIncubator,
  utterInsignificance, vexingBauble, victimize, voidpouncer,
  volatileStormdrake, voltstormAngel, warpedTusker, warrenSoultrader,
  wastescapeBattlemage, waterloggedTeachings, wheelOfPotential, whiteOrchidPhantom,
  wightOfTheReliquary, windsweptHeath, wingIt, winterMoon,
  wirewoodSymbiote, witchEnchanter, witherAndBloom, woodedFoothills,
  wornPowerstone, wrathOfTheSkies, writhingChrysalis, wumpusAberration,
  wurmcoilLarva
]

end Mtg.Engine.Catalog
