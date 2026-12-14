import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Aetherdrift Commander catalog

Oracle characteristics for every unique playable card in
*Aetherdrift Commander* (DRC). Each new card is defined by its official
Gatherer Oracle text, and every rules line is modeled: no card keeps a line as
printed text. Reprints already defined in earlier catalog modules are reused
directly.

Source: Gatherer set `DRC` (https://gatherer.wizards.com/sets/DRC; 187 English
entries across 184 printings deduplicating to 163 unique playable Oracle cards:
61 reprints and 102 new cards). When Scryfall does not match Gatherer,
Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def accursedDuneyard : CardDef :=
  fromOracle [
    "Accursed Duneyard",
    "Land",
    "{T}: Add {C}.",
    "{2}, {T}: Regenerate target Shade, Skeleton, Specter, Spirit, Vampire, Wraith, or Zombie. (The next time it would be destroyed this turn, instead tap it, remove it from combat, and heal all damage on it.)"
  ]

def adaptiveOmnitool : CardDef :=
  fromOracle [
    "Adaptive Omnitool",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 for each artifact you control.",
    "Whenever equipped creature attacks, look at the top six cards of your library. You may reveal an artifact card from among them and put it into your hand. Put the rest on the bottom of your library in a random order.",
    "Equip {3}"
  ]

def aetherHub : CardDef :=
  fromOracle [
    "Aether Hub",
    "Land",
    "When this land enters, you get {E} (an energy counter).",
    "{T}: Add {C}.",
    "{T}, Pay {E}: Add one mana of any color."
  ]

def aetherfluxConduit : CardDef :=
  fromOracle [
    "Aetherflux Conduit",
    "{6}",
    "Artifact",
    "Whenever you cast a spell, you get an amount of {E} (energy counters) equal to the amount of mana spent to cast that spell.",
    "{T}, Pay fifty {E}: Draw seven cards. You may cast any number of spells from your hand without paying their mana costs."
  ]

def aethericAmplifier : CardDef :=
  fromOracle [
    "Aetheric Amplifier",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color.",
    "{4}, {T}: Choose one. Activate only as a sorcery.",
    "• Double the number of each kind of counter on target permanent.",
    "• Double the number of each kind of counter you have."
  ]

def aethersquallAncient : CardDef :=
  fromOracle [
    "Aethersquall Ancient",
    "{5}{U}{U}",
    "Creature — Leviathan",
    "6/6",
    "Flying",
    "At the beginning of your upkeep, you get {E}{E}{E} (three energy counters).",
    "Pay eight {E}: Return all other creatures to their owners' hands. Activate only as a sorcery."
  ]

def aethertideWhale : CardDef :=
  fromOracle [
    "Aethertide Whale",
    "{4}{U}{U}",
    "Creature — Whale",
    "6/4",
    "Flying",
    "When this creature enters, you get six {E} (energy counters).",
    "Pay {E}{E}{E}{E}: Return this creature to its owner's hand."
  ]

def aetherwindBasker : CardDef :=
  fromOracle [
    "Aetherwind Basker",
    "{4}{G}{G}{G}",
    "Creature — Lizard",
    "7/7",
    "Trample",
    "Whenever this creature enters or attacks, you get {E} (an energy counter) for each creature you control.",
    "Pay {E}: This creature gets +1/+1 until end of turn."
  ]

def aetherworksMarvel : CardDef :=
  fromOracle [
    "Aetherworks Marvel",
    "{4}",
    "Legendary Artifact",
    "Whenever a permanent you control is put into a graveyard, you get {E} (an energy counter).",
    "{T}, Pay six {E}: Look at the top six cards of your library. You may cast a spell from among them without paying its mana cost. Put the rest on the bottom of your library in a random order."
  ]

def angelOfSanctions : CardDef :=
  fromOracle [
    "Angel of Sanctions",
    "{3}{W}{W}",
    "Creature — Angel",
    "3/4",
    "Flying",
    "When this creature enters, you may exile target nonland permanent an opponent controls until this creature leaves the battlefield.",
    "Embalm {5}{W} ({5}{W}, Exile this card from your graveyard: Create a token that's a copy of it, except it's a white Zombie Angel with no mana cost. Embalm only as a sorcery.)"
  ]

def architectOfTheUntamed : CardDef :=
  fromOracle [
    "Architect of the Untamed",
    "{2}{G}",
    "Creature — Elf Artificer Druid",
    "2/3",
    "Landfall — Whenever a land you control enters, you get {E} (an energy counter).",
    "Pay eight {E}: Create a 6/6 colorless Beast artifact creature token."
  ]

def attuneWithAether : CardDef :=
  fromOracle [
    "Attune with Aether",
    "{G}",
    "Sorcery",
    "Search your library for a basic land card, reveal it, put it into your hand, then shuffle. You get {E}{E} (two energy counters)."
  ]

def bespokeBattlewagon : CardDef :=
  fromOracle [
    "Bespoke Battlewagon",
    "{3}{U}",
    "Artifact — Vehicle",
    "5/6",
    "{T}: You get {E}{E} (two energy counters).",
    "{T}, Pay {E}{E}: Tap target creature.",
    "{T}, Pay {E}{E}{E}: Draw a card.",
    "Pay {E}{E}{E}{E}: This Vehicle becomes an artifact creature until end of turn.",
    "Crew 4"
  ]

def bindingMummy : CardDef :=
  fromOracle [
    "Binding Mummy",
    "{1}{W}",
    "Creature — Zombie",
    "2/2",
    "Whenever another Zombie you control enters, you may tap target artifact or creature."
  ]

def bontusMonument : CardDef :=
  fromOracle [
    "Bontu's Monument",
    "{3}",
    "Legendary Artifact",
    "Black creature spells you cast cost {1} less to cast.",
    "Whenever you cast a creature spell, each opponent loses 1 life and you gain 1 life."
  ]

def bootleggersStash : CardDef :=
  fromOracle [
    "Bootleggers' Stash",
    "{5}{G}",
    "Artifact",
    "Lands you control have \"{T}: Create a Treasure token.\""
  ]

def castOut : CardDef :=
  fromOracle [
    "Cast Out",
    "{3}{W}",
    "Enchantment",
    "Flash",
    "When this enchantment enters, exile target nonland permanent an opponent controls until this enchantment leaves the battlefield.",
    "Cycling {W} ({W}, Discard this card: Draw a card.)"
  ]

def cemeteryReaper : CardDef :=
  fromOracle [
    "Cemetery Reaper",
    "{1}{B}{B}",
    "Creature — Zombie",
    "2/2",
    "Other Zombie creatures you control get +1/+1.",
    "{2}{B}, {T}: Exile target creature card from a graveyard. Create a 2/2 black Zombie creature token."
  ]

def championOfWits : CardDef :=
  fromOracle [
    "Champion of Wits",
    "{2}{U}",
    "Creature — Snake Wizard",
    "2/1",
    "When this creature enters, you may draw cards equal to its power. If you do, discard two cards.",
    "Eternalize {5}{U}{U} ({5}{U}{U}, Exile this card from your graveyard: Create a token that's a copy of it, except it's a 4/4 black Zombie Snake Wizard with no mana cost. Eternalize only as a sorcery.)"
  ]

def commenceTheEndgame : CardDef :=
  fromOracle [
    "Commence the Endgame",
    "{4}{U}{U}",
    "Instant",
    "This spell can't be countered.",
    "Draw two cards, then amass Zombies X, where X is the number of cards in your hand. (Put X +1/+1 counters on an Army you control. It's also a Zombie. If you don't control an Army, create a 0/0 black Zombie Army creature token first.)"
  ]

def confiscationCoup : CardDef :=
  fromOracle [
    "Confiscation Coup",
    "{3}{U}{U}",
    "Sorcery",
    "Choose target artifact or creature. You get {E}{E}{E}{E} (four energy counters), then you may pay an amount of {E} equal to that permanent's mana value. If you do, gain control of it."
  ]

def conjurersCloset : CardDef :=
  fromOracle [
    "Conjurer's Closet",
    "{5}",
    "Artifact",
    "At the beginning of your end step, you may exile target creature you control, then return that card to the battlefield under your control."
  ]

def corpseAugur : CardDef :=
  fromOracle [
    "Corpse Augur",
    "{3}{B}",
    "Creature — Zombie Wizard",
    "4/2",
    "When this creature dies, you draw X cards and you lose X life, where X is the number of creature cards in target player's graveyard."
  ]

def corpseKnight : CardDef :=
  fromOracle [
    "Corpse Knight",
    "{W}{B}",
    "Creature — Zombie Knight",
    "2/2",
    "Whenever another creature you control enters, each opponent loses 1 life."
  ]

def crowdedCrypt : CardDef :=
  fromOracle [
    "Crowded Crypt",
    "{2}{B}",
    "Artifact",
    "{T}: Add {B}.",
    "Whenever a creature you control dies, put a corpse counter on this artifact.",
    "{4}{B}{B}, {T}, Sacrifice this artifact: Create a 2/2 black Zombie creature token with decayed for each corpse counter on this artifact. (A creature with decayed can't block. When it attacks, sacrifice it at end of combat.)"
  ]

def cryptbreaker : CardDef :=
  fromOracle [
    "Cryptbreaker",
    "{B}",
    "Creature — Zombie",
    "1/1",
    "{1}{B}, {T}, Discard a card: Create a 2/2 black Zombie creature token.",
    "Tap three untapped Zombies you control: You draw a card and lose 1 life."
  ]

def cultivatorsCaravan : CardDef :=
  fromOracle [
    "Cultivator's Caravan",
    "{3}",
    "Artifact — Vehicle",
    "5/5",
    "{T}: Add one mana of any color.",
    "Crew 3 (Tap any number of creatures you control with total power 3 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def damn : CardDef :=
  fromOracle [
    "Damn",
    "{B}{B}",
    "Sorcery",
    "Destroy target creature. A creature destroyed this way can't be regenerated.",
    "Overload {2}{W}{W} (You may cast this spell for its overload cost. If you do, change \"target\" in its text to \"each.\")"
  ]

def decoctionModule : CardDef :=
  fromOracle [
    "Decoction Module",
    "{2}",
    "Artifact",
    "Whenever a creature you control enters, you get {E} (an energy counter).",
    "{4}, {T}: Return target creature you control to its owner's hand."
  ]

def desertOfTheGlorified : CardDef :=
  fromOracle [
    "Desert of the Glorified",
    "Land — Desert",
    "This land enters tapped.",
    "{T}: Add {B}.",
    "Cycling {1}{B} ({1}{B}, Discard this card: Draw a card.)"
  ]

def desertOfTheMindful : CardDef :=
  fromOracle [
    "Desert of the Mindful",
    "Land — Desert",
    "This land enters tapped.",
    "{T}: Add {U}.",
    "Cycling {1}{U} ({1}{U}, Discard this card: Draw a card.)"
  ]

def desertOfTheTrue : CardDef :=
  fromOracle [
    "Desert of the True",
    "Land — Desert",
    "This land enters tapped.",
    "{T}: Add {W}.",
    "Cycling {1}{W} ({1}{W}, Discard this card: Draw a card.)"
  ]

def dreadSummons : CardDef :=
  fromOracle [
    "Dread Summons",
    "{X}{B}{B}",
    "Sorcery",
    "Each player mills X cards. For each creature card put into a graveyard this way, you create a tapped 2/2 black Zombie creature token. (To mill a card, a player puts the top card of their library into their graveyard.)"
  ]

def druidOfPurification : CardDef :=
  fromOracle [
    "Druid of Purification",
    "{3}{G}",
    "Creature — Human Druid",
    "2/3",
    "When this creature enters, starting with you, each player may choose an artifact or enchantment you don't control. Destroy each permanent chosen this way."
  ]

def duplicant : CardDef :=
  fromOracle [
    "Duplicant",
    "{6}",
    "Artifact Creature — Shapeshifter",
    "2/4",
    "Imprint — When this creature enters, you may exile target nontoken creature.",
    "As long as a card exiled with this creature is a creature card, this creature has the power, toughness, and creature types of the last creature card exiled with it. It's still a Shapeshifter."
  ]

def duskDawn : CardDef :=
  fromOracle [
    "Dusk",
    "{2}{W}{W}",
    "Sorcery",
    "Destroy all creatures with power 3 or greater.",
    "//SPLIT//",
    "Dawn",
    "{3}{W}{W}",
    "Sorcery",
    "Aftermath (Cast this spell only from your graveyard. Then exile it.)",
    "Return all creature cards with power 2 or less from your graveyard to your hand."
  ]

def elderGargaroth : CardDef :=
  fromOracle [
    "Elder Gargaroth",
    "{3}{G}{G}",
    "Creature — Beast",
    "6/6",
    "Reach, vigilance, trample",
    "Whenever this creature attacks or blocks, choose one —",
    "• Create a 3/3 green Beast creature token.",
    "• You gain 3 life.",
    "• Draw a card."
  ]

def eraOfInnovation : CardDef :=
  fromOracle [
    "Era of Innovation",
    "{1}{U}",
    "Enchantment",
    "Whenever an artifact or Artificer you control enters, you may pay {1}. If you do, you get {E}{E} (two energy counters).",
    "Pay six {E}, Sacrifice this enchantment: Draw three cards."
  ]

def eternalSkylord : CardDef :=
  fromOracle [
    "Eternal Skylord",
    "{4}{U}",
    "Creature — Zombie Wizard",
    "3/3",
    "When this creature enters, amass Zombies 2. (Put two +1/+1 counters on an Army you control. It's also a Zombie. If you don't control an Army, create a 0/0 black Zombie Army creature token first.)",
    "Zombie tokens you control have flying."
  ]

def explosiveVegetation : CardDef :=
  fromOracle [
    "Explosive Vegetation",
    "{3}{G}",
    "Sorcery",
    "Search your library for up to two basic land cards, put them onto the battlefield tapped, then shuffle."
  ]

def fleshbagMarauder : CardDef :=
  fromOracle [
    "Fleshbag Marauder",
    "{2}{B}",
    "Creature — Zombie Warrior",
    "3/1",
    "When this creature enters, each player sacrifices a creature of their choice."
  ]

def forgottenCreation : CardDef :=
  fromOracle [
    "Forgotten Creation",
    "{3}{U}",
    "Creature — Zombie Horror",
    "3/3",
    "Skulk (This creature can't be blocked by creatures with greater power.)",
    "At the beginning of your upkeep, you may discard all the cards in your hand. If you do, draw that many cards."
  ]

def gateToTheAfterlife : CardDef :=
  fromOracle [
    "Gate to the Afterlife",
    "{3}",
    "Artifact",
    "Whenever a nontoken creature you control dies, you gain 1 life. Then you may draw a card. If you do, discard a card.",
    "{2}, {T}, Sacrifice this artifact: Search your graveyard, hand, and/or library for a card named God-Pharaoh's Gift and put it onto the battlefield. If you search your library this way, shuffle. Activate only if there are six or more creature cards in your graveyard."
  ]

def gempalmPolluter : CardDef :=
  fromOracle [
    "Gempalm Polluter",
    "{5}{B}",
    "Creature — Zombie",
    "4/3",
    "Cycling {B}{B} ({B}{B}, Discard this card: Draw a card.)",
    "When you cycle this card, you may have target player lose life equal to the number of Zombies on the battlefield."
  ]

def gleamingOverseer : CardDef :=
  fromOracle [
    "Gleaming Overseer",
    "{1}{U}{B}",
    "Creature — Zombie Wizard",
    "1/4",
    "When this creature enters, amass Zombies 1. (Put a +1/+1 counter on an Army you control. It's also a Zombie. If you don't control an Army, create a 0/0 black Zombie Army creature token first.)",
    "Zombie tokens you control have hexproof and menace."
  ]

def glimmerOfGenius : CardDef :=
  fromOracle [
    "Glimmer of Genius",
    "{3}{U}",
    "Instant",
    "Scry 2, then draw two cards. You get {E}{E} (two energy counters)."
  ]

def godEternalOketra : CardDef :=
  fromOracle [
    "God-Eternal Oketra",
    "{3}{W}{W}",
    "Legendary Creature — Zombie God",
    "3/6",
    "Double strike",
    "Whenever you cast a creature spell, create a 4/4 black Zombie Warrior creature token with vigilance.",
    "When God-Eternal Oketra dies or is put into exile from the battlefield, you may put it into its owner's library third from the top."
  ]

def godPharaohsGift : CardDef :=
  fromOracle [
    "God-Pharaoh's Gift",
    "{7}",
    "Artifact",
    "At the beginning of combat on your turn, you may exile a creature card from your graveyard. If you do, create a token that's a copy of that card, except it's a 4/4 black Zombie. It gains haste until end of turn."
  ]

def hashatonScarabsFist : CardDef :=
  fromOracle [
    "Hashaton, Scarab's Fist",
    "{W}{B}",
    "Legendary Creature — Zombie Wizard",
    "1/3",
    "Whenever you discard a creature card, you may pay {2}{U}. If you do, create a tapped token that's a copy of that card, except it's a 4/4 black Zombie."
  ]

def lazotepChancellor : CardDef :=
  fromOracle [
    "Lazotep Chancellor",
    "{U}{B}",
    "Creature — Zombie Wizard",
    "1/3",
    "Whenever you discard a card, you may pay {1}. If you do, amass Zombies 2. (Put two +1/+1 counters on an Army you control. It's also a Zombie. If you don't control an Army, create a 0/0 black Zombie Army creature token first.)"
  ]

def lightningRunner : CardDef :=
  fromOracle [
    "Lightning Runner",
    "{3}{R}{R}",
    "Creature — Human Warrior",
    "2/2",
    "Double strike, haste",
    "Whenever this creature attacks, you get {E}{E} (two energy counters), then you may pay eight {E}. If you pay, untap all creatures you control, and after this phase, there is an additional combat phase."
  ]

def lilianaDeathsMajesty : CardDef :=
  fromOracle [
    "Liliana, Death's Majesty",
    "{3}{B}{B}",
    "Legendary Planeswalker — Liliana",
    "Loyalty: 5",
    "+1: Create a 2/2 black Zombie creature token. Mill two cards.",
    "−3: Return target creature card from your graveyard to the battlefield. That creature is a black Zombie in addition to its other colors and types.",
    "−7: Destroy all non-Zombie creatures."
  ]

def lordOfTheAccursed : CardDef :=
  fromOracle [
    "Lord of the Accursed",
    "{2}{B}",
    "Creature — Zombie",
    "2/3",
    "Other Zombies you control get +1/+1.",
    "{1}{B}, {T}: All Zombies gain menace until end of turn."
  ]

def lostMonarchOfIfnir : CardDef :=
  fromOracle [
    "Lost Monarch of Ifnir",
    "{3}{B}",
    "Creature — Zombie Noble",
    "4/4",
    "Afflict 3 (Whenever this creature becomes blocked, defending player loses 3 life.)",
    "Other Zombies you control have afflict 3.",
    "At the beginning of your second main phase, if a player was dealt combat damage by a Zombie this turn, mill three cards, then you may return a creature card from your graveyard to your hand."
  ]

def maskwoodNexus : CardDef :=
  fromOracle [
    "Maskwood Nexus",
    "{4}",
    "Artifact",
    "Creatures you control are every creature type. The same is true for creature spells you control and creature cards you own that aren't on the battlefield.",
    "{3}, {T}: Create a 2/2 blue Shapeshifter creature token with changeling. (It is every creature type.)"
  ]

def midnightClock : CardDef :=
  fromOracle [
    "Midnight Clock",
    "{2}{U}",
    "Artifact",
    "{T}: Add {U}.",
    "{2}{U}: Put an hour counter on this artifact.",
    "At the beginning of each upkeep, put an hour counter on this artifact.",
    "When the twelfth hour counter is put on this artifact, shuffle your hand and graveyard into your library, then draw seven cards. Exile this artifact."
  ]

def midnightReaper : CardDef :=
  fromOracle [
    "Midnight Reaper",
    "{2}{B}",
    "Creature — Zombie Knight",
    "3/2",
    "Whenever a nontoken creature you control dies, this creature deals 1 damage to you and you draw a card."
  ]

def neverReturn : CardDef :=
  fromOracle [
    "Never",
    "{1}{B}{B}",
    "Sorcery",
    "Destroy target creature or planeswalker.",
    "//SPLIT//",
    "Return",
    "{3}{B}",
    "Sorcery",
    "Aftermath (Cast this spell only from your graveyard. Then exile it.)",
    "Exile target card from a graveyard. Create a 2/2 black Zombie creature token."
  ]

def nissaWorldsoulSpeaker : CardDef :=
  fromOracle [
    "Nissa, Worldsoul Speaker",
    "{3}{G}",
    "Legendary Creature — Elf Druid",
    "3/3",
    "Landfall — Whenever a land you control enters, you get {E}{E} (two energy counters).",
    "You may pay eight {E} rather than pay the mana cost for permanent spells you cast."
  ]

def onWingsOfGold : CardDef :=
  fromOracle [
    "On Wings of Gold",
    "{3}{W}",
    "Enchantment",
    "Creatures you control that are Zombies and/or tokens get +1/+1 and have flying.",
    "Whenever one or more cards leave your graveyard, create a 1/1 white Zombie creature token."
  ]

def oneWithTheMachine : CardDef :=
  fromOracle [
    "One with the Machine",
    "{3}{U}",
    "Sorcery",
    "Draw cards equal to the greatest mana value among artifacts you control."
  ]

def ornithopterOfParadise : CardDef :=
  fromOracle [
    "Ornithopter of Paradise",
    "{2}",
    "Artifact Creature — Thopter",
    "0/2",
    "Flying",
    "{T}: Add one mana of any color."
  ]

def orzhovBasilica : CardDef :=
  fromOracle [
    "Orzhov Basilica",
    "Land",
    "This land enters tapped.",
    "When this land enters, return a land you control to its owner's hand.",
    "{T}: Add {W}{B}."
  ]

def panharmonicon : CardDef :=
  fromOracle [
    "Panharmonicon",
    "{4}",
    "Artifact",
    "If an artifact or creature entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

def peemaAetherSeer : CardDef :=
  fromOracle [
    "Peema Aether-Seer",
    "{3}{G}",
    "Creature — Elf Druid",
    "3/2",
    "When this creature enters, you get an amount of {E} (energy counters) equal to the greatest power among creatures you control.",
    "Pay {E}{E}{E}: Target creature blocks this turn if able."
  ]

def peemaTrailblazer : CardDef :=
  fromOracle [
    "Peema Trailblazer",
    "{2}{G}",
    "Creature — Elephant Warrior",
    "3/3",
    "Trample",
    "Whenever this creature deals combat damage to a player, you get that many {E} (energy counters).",
    "Exhaust — Pay six {E}: Put two +1/+1 counters on this creature. Then draw cards equal to the greatest power among creatures you control. (Activate each exhaust ability only once.)"
  ]

def piaAndKiranNalaar : CardDef :=
  fromOracle [
    "Pia and Kiran Nalaar",
    "{2}{R}{R}",
    "Legendary Creature — Human Artificer",
    "2/2",
    "When Pia and Kiran Nalaar enters, create two 1/1 colorless Thopter artifact creature tokens with flying.",
    "{2}{R}, Sacrifice an artifact: Pia and Kiran Nalaar deals 2 damage to any target."
  ]

def piaNalaarChiefMechanic : CardDef :=
  fromOracle [
    "Pia Nalaar, Chief Mechanic",
    "{G}{U}{R}",
    "Legendary Creature — Human Artificer",
    "2/4",
    "Whenever one or more artifact creatures you control deal combat damage to a player, you get {E}{E} (two energy counters).",
    "At the beginning of your end step, you may pay one or more {E}. If you do, create an X/X colorless Vehicle artifact token named Nalaar Aetherjet with flying and crew 2, where X is the amount of {E} paid this way."
  ]

def plagueBelcher : CardDef :=
  fromOracle [
    "Plague Belcher",
    "{2}{B}",
    "Creature — Zombie Beast",
    "5/4",
    "Menace",
    "When this creature enters, put two -1/-1 counters on target creature you control.",
    "Whenever another Zombie you control dies, each opponent loses 1 life."
  ]

def priestOfTheCrossing : CardDef :=
  fromOracle [
    "Priest of the Crossing",
    "{3}{W}",
    "Creature — Zombie Bird Cleric",
    "3/3",
    "Flying",
    "At the beginning of each end step, put X +1/+1 counters on each creature you control, where X is the number of creatures that died under your control this turn."
  ]

def prophetOfTheScarab : CardDef :=
  fromOracle [
    "Prophet of the Scarab",
    "{4}{U}",
    "Creature — Zombie Wizard",
    "3/4",
    "Vigilance",
    "When this creature enters, draw cards equal to the number of Zombies you control or the number of Zombie cards in your graveyard, whichever is greater."
  ]

def rampagingAetherhood : CardDef :=
  fromOracle [
    "Rampaging Aetherhood",
    "{4}{G}",
    "Creature — Snake Hydra",
    "4/4",
    "Trample, ward {2}",
    "At the beginning of your upkeep, you get an amount of {E} (energy counters) equal to this creature's power. Then you may pay one or more {E}. If you do, put that many +1/+1 counters on this creature."
  ]

def recklessFireweaver : CardDef :=
  fromOracle [
    "Reckless Fireweaver",
    "{1}{R}",
    "Creature — Human Artificer",
    "1/3",
    "Whenever an artifact you control enters, this creature deals 1 damage to each opponent."
  ]

def renewedSolidarity : CardDef :=
  fromOracle [
    "Renewed Solidarity",
    "{2}{W}",
    "Enchantment",
    "As this enchantment enters, choose a creature type.",
    "Creatures you control of the chosen type get +1/+0.",
    "At the beginning of your end step, for each token you control of the chosen type that entered this turn, create a token that's a copy of it."
  ]

def retrofitterFoundry : CardDef :=
  fromOracle [
    "Retrofitter Foundry",
    "{1}",
    "Artifact",
    "{3}: Untap this artifact.",
    "{2}, {T}: Create a 1/1 colorless Servo artifact creature token.",
    "{1}, {T}, Sacrifice a Servo: Create a 1/1 colorless Thopter artifact creature token with flying.",
    "{T}, Sacrifice a Thopter: Create a 4/4 colorless Construct artifact creature token."
  ]

def rhetTombMystic : CardDef :=
  fromOracle [
    "Rhet-Tomb Mystic",
    "{1}{U}",
    "Creature — Zombie Bird Wizard",
    "2/1",
    "Flying",
    "Each creature card in your hand has cycling {1}{U}. ({1}{U}, Discard that card: Draw a card.)"
  ]

def rogueRefiner : CardDef :=
  fromOracle [
    "Rogue Refiner",
    "{1}{G}{U}",
    "Creature — Human Rogue",
    "3/2",
    "When this creature enters, draw a card and you get {E}{E} (two energy counters)."
  ]

def rotHulk : CardDef :=
  fromOracle [
    "Rot Hulk",
    "{5}{B}{B}",
    "Creature — Zombie",
    "5/5",
    "Menace",
    "When this creature enters, return up to X target Zombie cards from your graveyard to the battlefield, where X is the number of opponents you have."
  ]

def saheeliRadiantCreator : CardDef :=
  fromOracle [
    "Saheeli, Radiant Creator",
    "{1}{G}{U}{R}",
    "Legendary Creature — Human Artificer",
    "4/4",
    "Whenever you cast an Artificer or artifact spell, you get {E} (an energy counter).",
    "At the beginning of combat on your turn, you may pay {E}{E}{E}. When you do, create a token that's a copy of target permanent you control, except it's a 5/5 artifact creature in addition to its other types and has haste. Sacrifice it at the beginning of the next end step."
  ]

def saheeliSublimeArtificer : CardDef :=
  fromOracle [
    "Saheeli, Sublime Artificer",
    "{1}{U/R}{U/R}",
    "Legendary Planeswalker — Saheeli",
    "Loyalty: 5",
    "Whenever you cast a noncreature spell, create a 1/1 colorless Servo artifact creature token.",
    "−2: Target artifact you control becomes a copy of another target artifact or creature you control until end of turn, except it's an artifact in addition to its other types."
  ]

def saiMasterThopterist : CardDef :=
  fromOracle [
    "Sai, Master Thopterist",
    "{2}{U}",
    "Legendary Creature — Human Artificer",
    "1/4",
    "Whenever you cast an artifact spell, create a 1/1 colorless Thopter artifact creature token with flying.",
    "{1}{U}, Sacrifice two artifacts: Draw a card."
  ]

def servantOfTheConduit : CardDef :=
  fromOracle [
    "Servant of the Conduit",
    "{1}{G}",
    "Creature — Elf Druid",
    "2/2",
    "When this creature enters, you get {E}{E} (two energy counters).",
    "{T}, Pay {E}: Add one mana of any color."
  ]

def slagwoodsBridge : CardDef :=
  fromOracle [
    "Slagwoods Bridge",
    "Artifact Land",
    "This land enters tapped.",
    "Indestructible",
    "{T}: Add {R} or {G}."
  ]

def solarTransformer : CardDef :=
  fromOracle [
    "Solar Transformer",
    "{2}",
    "Artifact",
    "This artifact enters tapped.",
    "When this artifact enters, you get {E}{E}{E} (three energy counters).",
    "{T}: Add {C}.",
    "{T}, Pay {E}: Add one mana of any color."
  ]

def stridehangarAutomaton : CardDef :=
  fromOracle [
    "Stridehangar Automaton",
    "{3}",
    "Artifact Creature — Construct",
    "1/4",
    "Thopters you control get +1/+1.",
    "If one or more artifact tokens would be created under your control, those tokens plus an additional 1/1 colorless Thopter artifact creature token with flying are created instead."
  ]

def tanglepoolBridge : CardDef :=
  fromOracle [
    "Tanglepool Bridge",
    "Artifact Land",
    "This land enters tapped.",
    "Indestructible",
    "{T}: Add {G} or {U}."
  ]

def temmetNaktamunsWill : CardDef :=
  fromOracle [
    "Temmet, Naktamun's Will",
    "{2}{W}{U}{B}",
    "Legendary Creature — Zombie Wizard",
    "4/4",
    "Vigilance, menace",
    "Whenever you attack, draw a card, then discard a card.",
    "Whenever you draw a card, Zombies you control get +1/+1 until end of turn."
  ]

def templeOfDeceit : CardDef :=
  fromOracle [
    "Temple of Deceit",
    "Land",
    "This land enters tapped.",
    "When this land enters, scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "{T}: Add {U} or {B}."
  ]

def territorialAetherkite : CardDef :=
  fromOracle [
    "Territorial Aetherkite",
    "{4}{R}{R}",
    "Creature — Cat Dragon",
    "6/5",
    "Flying, haste",
    "When this creature enters, you get {E}{E} (two energy counters). Then you may pay one or more {E}. When you do, this creature deals that much damage to each other creature."
  ]

def theScarabGod : CardDef :=
  fromOracle [
    "The Scarab God",
    "{3}{U}{B}",
    "Legendary Creature — God",
    "5/5",
    "At the beginning of your upkeep, each opponent loses X life and you scry X, where X is the number of Zombies you control.",
    "{2}{U}{B}: Exile target creature card from a graveyard. Create a token that's a copy of it, except it's a 4/4 black Zombie.",
    "When The Scarab God dies, return it to its owner's hand at the beginning of the next end step."
  ]

def thopterSpyNetwork : CardDef :=
  fromOracle [
    "Thopter Spy Network",
    "{2}{U}{U}",
    "Enchantment",
    "At the beginning of your upkeep, if you control an artifact, create a 1/1 colorless Thopter artifact creature token with flying.",
    "Whenever one or more artifact creatures you control deal combat damage to a player, draw a card."
  ]

def timelessDragon : CardDef :=
  fromOracle [
    "Timeless Dragon",
    "{3}{W}{W}",
    "Creature — Dragon",
    "5/5",
    "Flying",
    "Plainscycling {2} ({2}, Discard this card: Search your library for a Plains card, reveal it, put it into your hand, then shuffle.)",
    "Eternalize {2}{W}{W} ({2}{W}{W}, Exile this card from your graveyard: Create a token that's a copy of it, except it's a 4/4 black Zombie Dragon with no mana cost. Eternalize only as a sorcery.)"
  ]

def triplicateTitan : CardDef :=
  fromOracle [
    "Triplicate Titan",
    "{9}",
    "Artifact Creature — Golem",
    "9/9",
    "Flying, vigilance, trample",
    "When this creature dies, create a 3/3 colorless Golem artifact creature token with flying, a 3/3 colorless Golem artifact creature token with vigilance, and a 3/3 colorless Golem artifact creature token with trample."
  ]

def twistedAbomination : CardDef :=
  fromOracle [
    "Twisted Abomination",
    "{5}{B}",
    "Creature — Zombie Mutant",
    "5/3",
    "{B}: Regenerate this creature. (The next time this creature would be destroyed this turn, instead tap it, remove it from combat, and heal all damage on it.)",
    "Swampcycling {2} ({2}, Discard this card: Search your library for a Swamp card, reveal it, put it into your hand, then shuffle.)"
  ]

def undeadAugur : CardDef :=
  fromOracle [
    "Undead Augur",
    "{B}{B}",
    "Creature — Zombie Wizard",
    "2/2",
    "Whenever this creature or another Zombie you control dies, you draw a card and lose 1 life."
  ]

def unholyGrotto : CardDef :=
  fromOracle [
    "Unholy Grotto",
    "Land",
    "{T}: Add {C}.",
    "{B}, {T}: Put target Zombie card from your graveyard on top of your library."
  ]

def vizierOfManyFaces : CardDef :=
  fromOracle [
    "Vizier of Many Faces",
    "{2}{U}{U}",
    "Creature — Shapeshifter Cleric",
    "0/0",
    "You may have this creature enter as a copy of any creature on the battlefield, except if this creature was embalmed, the token has no mana cost, it's white, and it's a Zombie in addition to its other types.",
    "Embalm {3}{U}{U}"
  ]

def waywardServant : CardDef :=
  fromOracle [
    "Wayward Servant",
    "{W}{B}",
    "Creature — Zombie",
    "2/2",
    "Whenever another Zombie you control enters, each opponent loses 1 life and you gain 1 life."
  ]

def whirlerRogue : CardDef :=
  fromOracle [
    "Whirler Rogue",
    "{2}{U}{U}",
    "Creature — Human Rogue Artificer",
    "2/2",
    "When this creature enters, create two 1/1 colorless Thopter artifact creature tokens with flying.",
    "Tap two untapped artifacts you control: Target creature can't be blocked this turn."
  ]

def whirlerVirtuoso : CardDef :=
  fromOracle [
    "Whirler Virtuoso",
    "{1}{U}{R}",
    "Creature — Vedalken Artificer",
    "2/3",
    "When this creature enters, you get {E}{E}{E} (three energy counters).",
    "Pay {E}{E}{E}: Create a 1/1 colorless Thopter artifact creature token with flying."
  ]

def wizenedMentor : CardDef :=
  fromOracle [
    "Wizened Mentor",
    "{1}{W}",
    "Creature — Zombie Cleric",
    "2/2",
    "Whenever an opponent activates an ability of a permanent that isn't a mana ability, you create a 1/1 white Zombie creature token. This ability triggers only once each turn."
  ]

def zombieMaster : CardDef :=
  fromOracle [
    "Zombie Master",
    "{1}{B}{B}",
    "Creature — Zombie",
    "2/3",
    "Other Zombie creatures have swampwalk. (They can't be blocked as long as defending player controls a Swamp.)",
    "Other Zombies have \"{B}: Regenerate this permanent.\""
  ]

/-- All unique playable cards in *Aetherdrift Commander* (DRC). -/
@[irreducible, noinline] def aetherdriftCommanderCards : Array CardDef := #[
  academyRuins,
  accursedDuneyard,
  adaptiveOmnitool,
  adarkarWastes,
  aetherHub,
  aetherfluxConduit,
  aethericAmplifier,
  aethersquallAncient,
  aethertideWhale,
  aetherwindBasker,
  aetherworksMarvel,
  angelOfSanctions,
  arcaneDenial,
  arcaneSanctum,
  arcaneSignet,
  archfiendOfIfnir,
  architectOfTheUntamed,
  ashBarrens,
  attuneWithAether,
  bespokeBattlewagon,
  bindingMummy,
  blasphemousAct,
  bontusMonument,
  bootleggersStash,
  castOut,
  cavesOfKoilos,
  cemeteryReaper,
  chainReaction,
  championOfWits,
  chaosWarp,
  chromaticLantern,
  combustibleGearhulk,
  commandTower,
  commandersSphere,
  commenceTheEndgame,
  confiscationCoup,
  conjurersCloset,
  corpseAugur,
  corpseKnight,
  crowdedCrypt,
  cryptbreaker,
  cultivatorsCaravan,
  damn,
  decoctionModule,
  desertOfTheGlorified,
  desertOfTheMindful,
  desertOfTheTrue,
  despark,
  dimirSignet,
  disallow,
  dreadSummons,
  dreadhordeInvasion,
  drownedCatacomb,
  druidOfPurification,
  duplicant,
  duskDawn,
  elderGargaroth,
  eraOfInnovation,
  eternalSkylord,
  evolvingWilds,
  exoticOrchard,
  explosiveVegetation,
  fetidPools,
  fleshbagMarauder,
  forgottenCreation,
  frontierBivouac,
  frostboilSnarl,
  gateToTheAfterlife,
  gempalmPolluter,
  glacialFortress,
  gleamingOverseer,
  glimmerOfGenius,
  godEternalOketra,
  godPharaohsGift,
  graveTitan,
  gravecrawler,
  hashatonScarabsFist,
  hinterlandHarbor,
  irrigatedFarmland,
  isolatedChapel,
  karplusanForest,
  lazotepChancellor,
  lightningGreaves,
  lightningRunner,
  lilianaDeathsMajesty,
  lordOfTheAccursed,
  lostMonarchOfIfnir,
  loyalApprentice,
  maskwoodNexus,
  midnightClock,
  midnightReaper,
  murderousRider,
  neverReturn,
  nissaWorldsoulSpeaker,
  onWingsOfGold,
  oneWithTheMachine,
  ornithopterOfParadise,
  orzhovBasilica,
  orzhovSignet,
  overflowingBasin,
  panharmonicon,
  pathOfAncestry,
  peemaAetherSeer,
  peemaTrailblazer,
  piaAndKiranNalaar,
  piaNalaarChiefMechanic,
  plagueBelcher,
  prairieStream,
  priestOfTheCrossing,
  prophetOfTheScarab,
  pullFromTomorrow,
  rampagingAetherhood,
  realityShift,
  recklessFireweaver,
  renewedSolidarity,
  retrofitterFoundry,
  rhetTombMystic,
  rogueRefiner,
  rootboundCrag,
  rotHulk,
  saheeliRadiantCreator,
  saheeliSublimeArtificer,
  saiMasterThopterist,
  servantOfTheConduit,
  shelteredThicket,
  shivanReef,
  slagwoodsBridge,
  solRing,
  solarTransformer,
  solemnSimulacrum,
  soulGuideLantern,
  spireOfIndustry,
  stridehangarAutomaton,
  sulfurFalls,
  sunkenHollow,
  swordsToPlowshares,
  talismanOfCuriosity,
  talismanOfDominance,
  talismanOfHierarchy,
  tanglepoolBridge,
  temmetNaktamunsWill,
  templeOfDeceit,
  templeOfEpiphany,
  templeOfSilence,
  terramorphicExpanse,
  territorialAetherkite,
  theScarabGod,
  thopterSpyNetwork,
  timelessDragon,
  treasureVault,
  triplicateTitan,
  twistedAbomination,
  undeadAugur,
  undergroundRiver,
  unholyGrotto,
  vineglimmerSnarl,
  vizierOfManyFaces,
  waywardServant,
  whirlerRogue,
  whirlerVirtuoso,
  wizenedMentor,
  yavimayaCoast,
  zombieMaster
]

end Mtg.Engine.Catalog
