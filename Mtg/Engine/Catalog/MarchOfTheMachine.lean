import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.CommanderMasters
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunction
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.WildsOfEldraineCommander

/-!
# March of the Machine catalog

Oracle characteristics for every unique playable card in *March of the
Machine* (MOM). Each new card is defined by its official Gatherer Oracle
text, and every rules line is modeled: no card keeps a line as printed
text. Reprints already defined in earlier catalog modules are reused
directly.

Source: Gatherer set `MOM` (https://gatherer.wizards.com/sets/MOM; 453 English
entries across 382 collector numbers deduplicating to 296 unique playable
Oracle cards: 262 new cards, plus 34 reprints).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aerialBoost : CardDef :=
  fromOracle [
    "Aerial Boost",
    "{1}{W}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Target creature gets +2/+2 and gains flying until end of turn."
  ]

def aetherbladeAgent : CardDef :=
  fromOracle [
    "Aetherblade Agent",
    "{1}{B}",
    "Creature — Human Rogue",
    "1/1",
    "Deathtouch",
    "{4}{U/P}: Transform this creature. Activate only as a sorcery. ({U/P} can be paid with either {U} or 2 life.)",
    "//",
    "Gitaxian Mindstinger",
    "Creature — Phyrexian Rogue",
    "3/3",
    "Color indicator: Blue, Black",
    "Deathtouch",
    "Whenever this creature deals combat damage to a player or battle, draw a card."
  ]

def akkiScrapchomper : CardDef :=
  fromOracle [
    "Akki Scrapchomper",
    "{R}",
    "Creature — Phyrexian Goblin",
    "1/1",
    "{1}{R}, {T}, Sacrifice an artifact or land: Draw a card."
  ]

def alabasterHostIntercessor : CardDef :=
  fromOracle [
    "Alabaster Host Intercessor",
    "{5}{W}",
    "Creature — Phyrexian Samurai",
    "3/4",
    "When this creature enters, exile target creature an opponent controls until this creature leaves the battlefield.",
    "Plainscycling {2} ({2}, Discard this card: Search your library for a Plains card, reveal it, put it into your hand, then shuffle.)"
  ]

def alabasterHostSanctifier : CardDef :=
  fromOracle [
    "Alabaster Host Sanctifier",
    "{1}{W}",
    "Creature — Phyrexian Cleric",
    "2/2",
    "Lifelink"
  ]

def ancientImperiosaur : CardDef :=
  fromOracle [
    "Ancient Imperiosaur",
    "{5}{G}{G}",
    "Creature — Dinosaur",
    "6/6",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Trample, ward {2}",
    "This creature enters with two +1/+1 counters on it for each creature that convoked it."
  ]

def angelicIntervention : CardDef :=
  fromOracle [
    "Angelic Intervention",
    "{1}{W}",
    "Instant",
    "Target creature or planeswalker you control gains protection from colorless or from the color of your choice until end of turn. If it's a creature, put a +1/+1 counter on it. (It can't be blocked, targeted, dealt damage, enchanted, or equipped by anything with that quality.)"
  ]

def arachnoidAdaptation : CardDef :=
  fromOracle [
    "Arachnoid Adaptation",
    "{G}",
    "Instant",
    "Target creature gets +2/+2 and gains reach until end of turn. Untap it."
  ]

def archangelElspeth : CardDef :=
  fromOracle [
    "Archangel Elspeth",
    "{2}{W}{W}",
    "Legendary Planeswalker — Elspeth",
    "Loyalty: 4",
    "+1: Create a 1/1 white Soldier creature token with lifelink.",
    "−2: Put two +1/+1 counters on target creature. It becomes an Angel in addition to its other types and gains flying.",
    "−6: Return all nonland permanent cards with mana value 3 or less from your graveyard to the battlefield."
  ]

def archpriestOfShadows : CardDef :=
  fromOracle [
    "Archpriest of Shadows",
    "{3}{B}{B}",
    "Creature — Human Warlock",
    "4/4",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following abilities until end of turn.)",
    "Deathtouch",
    "Whenever this creature deals combat damage to a player or battle, return target creature card from your graveyard to the battlefield."
  ]

def artisticRefusal : CardDef :=
  fromOracle [
    "Artistic Refusal",
    "{4}{U}{U}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Choose one or both —",
    "• Counter target spell.",
    "• Draw two cards, then discard a card."
  ]

def assimilateEssence : CardDef :=
  fromOracle [
    "Assimilate Essence",
    "{1}{U}",
    "Instant",
    "Counter target creature or battle spell unless its controller pays {4}. If they do, you incubate 2. (Create an Incubator token with two +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def astralWingspan : CardDef :=
  fromOracle [
    "Astral Wingspan",
    "{4}{U}",
    "Enchantment — Aura",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Enchant creature",
    "When this Aura enters, draw a card.",
    "Enchanted creature gets +2/+2 and has flying."
  ]

def atraxasFall : CardDef :=
  fromOracle [
    "Atraxa's Fall",
    "{1}{G}",
    "Sorcery",
    "Destroy target artifact, battle, enchantment, or creature with flying."
  ]

def attentiveSkywarden : CardDef :=
  fromOracle [
    "Attentive Skywarden",
    "{2}{W}",
    "Creature — Phyrexian Kor",
    "2/2",
    "Flying",
    "Whenever this creature deals combat damage to a player or battle, transform up to one target Incubator token you control."
  ]

def axgardArtisan : CardDef :=
  fromOracle [
    "Axgard Artisan",
    "{1}{R}",
    "Creature — Dwarf Artificer",
    "2/1",
    "Whenever one or more +1/+1 counters are put on this creature for the first time each turn, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def ayaraWidowOfTheRealm : CardDef :=
  fromOracle [
    "Ayara, Widow of the Realm",
    "{1}{B}{B}",
    "Legendary Creature — Elf Noble",
    "3/3",
    "{T}, Sacrifice another creature or artifact: Ayara deals X damage to target opponent or battle and you gain X life, where X is the sacrificed permanent's mana value.",
    "{5}{R/P}: Transform Ayara. Activate only as a sorcery. ({R/P} can be paid with either {R} or 2 life.)",
    "//",
    "Ayara, Furnace Queen",
    "Legendary Creature — Phyrexian Elf Noble",
    "4/4",
    "Color indicator: Black, Red",
    "At the beginning of combat on your turn, return up to one target artifact or creature card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step."
  ]

def beamtownBeatstick : CardDef :=
  fromOracle [
    "Beamtown Beatstick",
    "{R}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+0 and has menace. (It can't be blocked except by two or more creatures.)",
    "Whenever equipped creature deals combat damage to a player or battle, create a Treasure token.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def bladedBattleFan : CardDef :=
  fromOracle [
    "Bladed Battle-Fan",
    "{1}{B}",
    "Artifact — Equipment",
    "Flash",
    "When this Equipment enters, attach it to target creature you control. That creature gains indestructible until end of turn.",
    "Equipped creature gets +1/+0.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def blightedBurgeoning : CardDef :=
  fromOracle [
    "Blighted Burgeoning",
    "{2}{G}",
    "Enchantment — Aura",
    "Enchant land",
    "When this Aura enters, incubate 2. (Create an Incubator token with two +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)",
    "Whenever enchanted land is tapped for mana, its controller adds an additional one mana of any color."
  ]

def blightreaperThallid : CardDef :=
  fromOracle [
    "Blightreaper Thallid",
    "{1}{B}",
    "Creature — Fungus",
    "2/2",
    "{3}{G/P}: Transform this creature. Activate only as a sorcery. ({G/P} can be paid with either {G} or 2 life.)",
    "//",
    "Blightsower Thallid",
    "Creature — Phyrexian Fungus",
    "3/3",
    "Color indicator: Black, Green",
    "When this creature transforms into Blightsower Thallid or dies, create a 1/1 green Phyrexian Saproling creature token."
  ]

def bloatedProcessor : CardDef :=
  fromOracle [
    "Bloated Processor",
    "{2}{B}",
    "Creature — Phyrexian",
    "3/2",
    "Sacrifice another Phyrexian: Put a +1/+1 counter on this creature.",
    "When this creature dies, incubate X, where X is its power. (Create an Incubator token with X +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def bloodfeatherPhoenix : CardDef :=
  fromOracle [
    "Bloodfeather Phoenix",
    "{1}{R}",
    "Creature — Phoenix",
    "2/2",
    "Flying",
    "This creature can't block.",
    "Whenever an instant or sorcery spell you control deals damage to an opponent or battle, you may pay {R}. If you do, return this card from your graveyard to the battlefield. It gains haste until end of turn."
  ]

def bolaSlinger : CardDef :=
  fromOracle [
    "Bola Slinger",
    "{3}{W}",
    "Creature — Cat Soldier",
    "2/2",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "Whenever this creature attacks, tap target artifact or creature an opponent controls."
  ]

def bondedHerdbeast : CardDef :=
  fromOracle [
    "Bonded Herdbeast",
    "{4}{G}",
    "Creature — Beast",
    "4/5",
    "{4}{R/P}: Transform this creature. Activate only as a sorcery. ({R/P} can be paid with either {R} or 2 life.)",
    "//",
    "Plated Kilnbeast",
    "Creature — Phyrexian Beast",
    "7/5",
    "Color indicator: Red, Green",
    "Menace (This creature can't be blocked except by two or more creatures.)"
  ]

def boonBringerValkyrie : CardDef :=
  fromOracle [
    "Boon-Bringer Valkyrie",
    "{3}{W}{W}",
    "Creature — Angel Warrior",
    "4/4",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following abilities until end of turn.)",
    "Flying, first strike, lifelink"
  ]

def borborygmosAndFblthp : CardDef :=
  fromOracle [
    "Borborygmos and Fblthp",
    "{2}{G}{U}{R}",
    "Legendary Creature — Cyclops Homunculus",
    "6/5",
    "Whenever Borborygmos and Fblthp enters or attacks, draw a card, then you may discard any number of land cards. When you discard one or more cards this way, Borborygmos and Fblthp deals twice that much damage to target creature.",
    "{1}{U}: Put Borborygmos and Fblthp into its owner's library third from the top."
  ]

def botanicalBrawler : CardDef :=
  fromOracle [
    "Botanical Brawler",
    "{G}{W}",
    "Creature — Elemental Warrior",
    "0/0",
    "Trample",
    "This creature enters with two +1/+1 counters on it.",
    "Whenever one or more +1/+1 counters are put on another permanent you control, if it's the first time +1/+1 counters have been put on that permanent this turn, put a +1/+1 counter on this creature."
  ]

def breachTheMultiverse : CardDef :=
  fromOracle [
    "Breach the Multiverse",
    "{5}{B}{B}",
    "Sorcery",
    "Each player mills ten cards. For each player, choose a creature or planeswalker card in that player's graveyard. Put those cards onto the battlefield under your control. Then each creature you control becomes a Phyrexian in addition to its other types."
  ]

def burningSunsFury : CardDef :=
  fromOracle [
    "Burning Sun's Fury",
    "{1}{R}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Up to two target creatures each get +2/+0 and gain haste until end of turn."
  ]

def captiveWeird : CardDef :=
  fromOracle [
    "Captive Weird",
    "{U}",
    "Creature — Weird",
    "1/3",
    "Defender",
    "{3}{R/P}: Transform this creature. Activate only as a sorcery. ({R/P} can be paid with either {R} or 2 life.)",
    "//",
    "Compleated Conjurer",
    "Creature — Phyrexian Weird",
    "3/3",
    "Color indicator: Blue, Red",
    "When this creature transforms into Compleated Conjurer, exile the top card of your library. Until the end of your next turn, you may play that card."
  ]

def chandraHopesBeacon : CardDef :=
  fromOracle [
    "Chandra, Hope's Beacon",
    "{4}{R}{R}",
    "Legendary Planeswalker — Chandra",
    "Loyalty: 5",
    "Whenever you cast an instant or sorcery spell, copy it. You may choose new targets for the copy. This ability triggers only once each turn.",
    "+2: Add two mana in any combination of colors.",
    "+1: Exile the top five cards of your library. Until the end of your next turn, you may cast an instant or sorcery spell from among those exiled cards.",
    "−X: Chandra deals X damage to each of up to two targets."
  ]

def changeTheEquation : CardDef :=
  fromOracle [
    "Change the Equation",
    "{1}{U}",
    "Instant",
    "Choose one —",
    "• Counter target spell with mana value 2 or less.",
    "• Counter target red or green spell with mana value 6 or less."
  ]

def chompingKavu : CardDef :=
  fromOracle [
    "Chomping Kavu",
    "{3}{G}",
    "Creature — Kavu",
    "3/3",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "This creature can't be blocked by creatures with power 2 or less."
  ]

def cityOnFire : CardDef :=
  fromOracle [
    "City on Fire",
    "{5}{R}{R}{R}",
    "Enchantment",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "If a source you control would deal damage to a permanent or player, it deals triple that damage instead."
  ]

def collectiveNightmare : CardDef :=
  fromOracle [
    "Collective Nightmare",
    "{2}{B}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Target creature gets -3/-3 until end of turn."
  ]

def comingInHot : CardDef :=
  fromOracle [
    "Coming In Hot",
    "{R}",
    "Instant",
    "Target creature gets +1/+0 and gains first strike until end of turn. Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def compleatedHuntmaster : CardDef :=
  fromOracle [
    "Compleated Huntmaster",
    "{2}{B}",
    "Creature — Phyrexian Elf Warrior",
    "2/3",
    "{1}, {T}, Sacrifice another creature or artifact: Incubate 3. (Create an Incubator token with three +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def completeTheCircuit : CardDef :=
  fromOracle [
    "Complete the Circuit",
    "{5}{U}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "You may cast sorcery spells this turn as though they had flash.",
    "When you next cast an instant or sorcery spell this turn, copy that spell twice. You may choose new targets for the copies."
  ]

def consumingAetherborn : CardDef :=
  fromOracle [
    "Consuming Aetherborn",
    "{3}{B}",
    "Creature — Aetherborn Vampire",
    "2/2",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "Lifelink"
  ]

def converterBeast : CardDef :=
  fromOracle [
    "Converter Beast",
    "{3}{G}",
    "Creature — Phyrexian Beast",
    "0/1",
    "When this creature enters, incubate 5. (Create an Incubator token with five +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def copperHostCrusher : CardDef :=
  fromOracle [
    "Copper Host Crusher",
    "{6}{G}{G}",
    "Creature — Phyrexian Bear Rhino",
    "8/8",
    "Trample",
    "Hexproof (This creature can't be the target of spells or abilities your opponents control.)"
  ]

def corruptionOfTowashi : CardDef :=
  fromOracle [
    "Corruption of Towashi",
    "{4}{U}",
    "Enchantment",
    "When this enchantment enters, incubate 4. (Create an Incubator token with four +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)",
    "Whenever a permanent you control transforms or a permanent you control enters transformed, you may draw a card. Do this only once each turn."
  ]

def cosmicHunger : CardDef :=
  fromOracle [
    "Cosmic Hunger",
    "{1}{G}",
    "Instant",
    "Target creature you control deals damage equal to its power to another target creature, planeswalker, or battle."
  ]

def cragsmasherYeti : CardDef :=
  fromOracle [
    "Cragsmasher Yeti",
    "{4}{R}{R}",
    "Creature — Yeti",
    "4/2",
    "Mountaincycling {2} ({2}, Discard this card: Search your library for a Mountain card, reveal it, put it into your hand, then shuffle.)",
    "Backup 2 (When this creature enters, put two +1/+1 counters on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "Trample"
  ]

def crystalCarapace : CardDef :=
  fromOracle [
    "Crystal Carapace",
    "{3}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +3/+3 and has ward {2}.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def cutShort : CardDef :=
  fromOracle [
    "Cut Short",
    "{2}{W}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Destroy target planeswalker that was activated this turn or tapped creature."
  ]

def deadlyDerision : CardDef :=
  fromOracle [
    "Deadly Derision",
    "{2}{B}{B}",
    "Instant",
    "Destroy target creature or planeswalker. Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def deeprootWayfinder : CardDef :=
  fromOracle [
    "Deeproot Wayfinder",
    "{1}{G}",
    "Creature — Merfolk Scout",
    "2/3",
    "Whenever this creature deals combat damage to a player or battle, surveil 1, then you may return a land card from your graveyard to the battlefield tapped. (To surveil 1, look at the top card of your library. You may put that card into your graveyard.)"
  ]

def disturbingConversion : CardDef :=
  fromOracle [
    "Disturbing Conversion",
    "{1}{U}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "When this Aura enters, each player mills two cards.",
    "Enchanted creature gets -X/-0, where X is the number of cards in its controller's graveyard."
  ]

def djeruAndHazoret : CardDef :=
  fromOracle [
    "Djeru and Hazoret",
    "{2}{R}{R}{W}",
    "Legendary Creature — Human God",
    "5/4",
    "As long as you have one or fewer cards in hand, Djeru and Hazoret has vigilance and haste.",
    "Whenever Djeru and Hazoret attacks, look at the top six cards of your library. You may exile a legendary creature card from among them. Put the rest on the bottom of your library in a random order. Until end of turn, you may cast the exiled card without paying its mana cost."
  ]

def doomskarWarrior : CardDef :=
  fromOracle [
    "Doomskar Warrior",
    "{2}{G}{G}",
    "Creature — Human Warrior",
    "4/3",
    "Backup 1",
    "Trample",
    "Whenever this creature deals combat damage to a player or battle, look at that many cards from the top of your library. You may reveal a creature or land card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def dranaAndLinvala : CardDef :=
  fromOracle [
    "Drana and Linvala",
    "{1}{W}{W}{B}",
    "Legendary Creature — Vampire Angel",
    "3/4",
    "Flying, vigilance",
    "Activated abilities of creatures your opponents control can't be activated.",
    "Drana and Linvala has all activated abilities of all creatures your opponents control. You may spend mana as though it were mana of any color to activate those abilities."
  ]

def dregRecycler : CardDef :=
  fromOracle [
    "Dreg Recycler",
    "{1}{B}",
    "Creature — Phyrexian Beast",
    "2/2",
    "{T}, Sacrifice an artifact or creature: Each opponent loses 1 life and you gain 1 life."
  ]

def duskLegionDuelist : CardDef :=
  fromOracle [
    "Dusk Legion Duelist",
    "{1}{W}",
    "Creature — Vampire Soldier",
    "2/2",
    "Vigilance",
    "Whenever one or more +1/+1 counters are put on this creature, draw a card. This ability triggers only once each turn."
  ]

def eleshNorn : CardDef :=
  fromOracle [
    "Elesh Norn",
    "{2}{W}{W}",
    "Legendary Creature — Phyrexian Praetor",
    "3/5",
    "Vigilance",
    "Whenever a source an opponent controls deals damage to you or a permanent you control, that source's controller loses 2 life unless they pay {1}.",
    "{2}{W}, Sacrifice three other creatures: Exile Elesh Norn, then return it to the battlefield transformed under its owner's control. Activate only as a sorcery.",
    "//",
    "The Argent Etchings",
    "Enchantment — Saga",
    "Color indicator: White",
    "(As this Saga enters and after your draw step, add a lore counter.)",
    "I — Incubate 2 five times, then transform all Incubator tokens you control.",
    "II — Creatures you control get +1/+1 and gain double strike until end of turn.",
    "III — Destroy all other permanents except for artifacts, lands, and Phyrexians. Exile this Saga, then return it to the battlefield (front face up)."
  ]

def elvishVatkeeper : CardDef :=
  fromOracle [
    "Elvish Vatkeeper",
    "{1}{B}{G}",
    "Creature — Phyrexian Elf",
    "3/3",
    "When this creature enters, incubate 2. (Create an Incubator token with two +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)",
    "{5}: Transform target Incubator token you control. Double the number of +1/+1 counters on it."
  ]

def enduringBondwarden : CardDef :=
  fromOracle [
    "Enduring Bondwarden",
    "{W}",
    "Creature — Human Scout",
    "0/1",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "When this creature dies, put its counters on target creature you control."
  ]

def errantAndGiada : CardDef :=
  fromOracle [
    "Errant and Giada",
    "{1}{W}{U}",
    "Legendary Creature — Human Angel",
    "2/3",
    "Flash",
    "Flying",
    "You may look at the top card of your library any time.",
    "You may cast spells with flash or flying from the top of your library."
  ]

def essenceOfOrthodoxy : CardDef :=
  fromOracle [
    "Essence of Orthodoxy",
    "{3}{W}{W}",
    "Creature — Phyrexian",
    "3/3",
    "Flying",
    "Whenever this creature or another Phyrexian you control enters, incubate 2. (Create an Incubator token with two +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def etaliPrimalConqueror : CardDef :=
  fromOracle [
    "Etali, Primal Conqueror",
    "{5}{R}{R}",
    "Legendary Creature — Elder Dinosaur",
    "7/7",
    "Trample",
    "When Etali enters, each player exiles cards from the top of their library until they exile a nonland card. You may cast any number of spells from among the nonland cards exiled this way without paying their mana costs.",
    "{9}{G/P}: Transform Etali. Activate only as a sorcery.",
    "//",
    "Etali, Primal Sickness",
    "Legendary Creature — Phyrexian Elder Dinosaur",
    "11/11",
    "Color indicator: Red, Green",
    "Trample, indestructible",
    "Whenever Etali deals combat damage to a player, they get that many poison counters. (A player with ten or more poison counters loses the game.)"
  ]

def etchedFamiliar : CardDef :=
  fromOracle [
    "Etched Familiar",
    "{2}{B}",
    "Artifact Creature — Phyrexian Fox",
    "3/2",
    "When this creature dies, each opponent loses 2 life and you gain 2 life."
  ]

def etchedHostDoombringer : CardDef :=
  fromOracle [
    "Etched Host Doombringer",
    "{4}{B}",
    "Creature — Phyrexian Demon",
    "3/5",
    "When this creature enters, choose one —",
    "• Target opponent loses 2 life and you gain 2 life.",
    "• Choose target battle. If an opponent protects it, remove three defense counters from it. Otherwise, put three defense counters on it."
  ]

def expeditionLookout : CardDef :=
  fromOracle [
    "Expedition Lookout",
    "{1}{U}",
    "Creature — Merfolk Rogue",
    "2/3",
    "Defender",
    "As long as an opponent has eight or more cards in their graveyard, this creature can attack as though it didn't have defender and it can't be blocked."
  ]

def eyesOfGitaxias : CardDef :=
  fromOracle [
    "Eyes of Gitaxias",
    "{2}{U}",
    "Sorcery",
    "Incubate 3. (Create an Incubator token with three +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)",
    "Draw a card."
  ]

def failedConversion : CardDef :=
  fromOracle [
    "Failed Conversion",
    "{4}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets -4/-4.",
    "When enchanted creature dies, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def fairgroundsTrumpeter : CardDef :=
  fromOracle [
    "Fairgrounds Trumpeter",
    "{2}{G}",
    "Creature — Elephant",
    "2/2",
    "At the beginning of each end step, if a +1/+1 counter was put on a permanent under your control this turn, put a +1/+1 counter on this creature."
  ]

def fearlessSkald : CardDef :=
  fromOracle [
    "Fearless Skald",
    "{4}{R}",
    "Creature — Dwarf Berserker",
    "3/2",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "Double strike"
  ]

def fertilidsFavor : CardDef :=
  fromOracle [
    "Fertilid's Favor",
    "{3}{G}",
    "Instant",
    "Target player searches their library for a basic land card, puts it onto the battlefield tapped, then shuffles. Put two +1/+1 counters on up to one target artifact or creature."
  ]

def finalFlourish : CardDef :=
  fromOracle [
    "Final Flourish",
    "{1}{B}",
    "Instant",
    "Kicker—Sacrifice an artifact or creature. (You may sacrifice an artifact or creature in addition to any other costs as you cast this spell.)",
    "Target creature gets -2/-2 until end of turn. If this spell was kicked, that creature gets -6/-6 until end of turn instead."
  ]

def flittingGuerrilla : CardDef :=
  fromOracle [
    "Flitting Guerrilla",
    "{2}{B}",
    "Creature — Faerie Rogue",
    "2/2",
    "Flying",
    "When this creature dies, each player mills two cards. Then you may exile this card. When you do, put target creature or battle card from your graveyard on top of your library. (To mill two cards, a player puts the top two cards of their library into their graveyard.)"
  ]

def flywheelRacer : CardDef :=
  fromOracle [
    "Flywheel Racer",
    "{2}",
    "Artifact — Vehicle",
    "3/2",
    "Vigilance",
    "{T}: Add one mana of any color. Activate only if this permanent is a creature.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def furnaceGremlin : CardDef :=
  fromOracle [
    "Furnace Gremlin",
    "{1}{R}",
    "Creature — Phyrexian Gremlin",
    "1/2",
    "{1}{R}: This creature gets +1/+0 until end of turn.",
    "When this creature dies, incubate X, where X is its power. (Create an Incubator token with X +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def furnaceHostCharger : CardDef :=
  fromOracle [
    "Furnace Host Charger",
    "{5}{R}",
    "Creature — Phyrexian Giant",
    "5/5",
    "Haste",
    "Mountaincycling {2} ({2}, Discard this card: Search your library for a Mountain card, reveal it, put it into your hand, then shuffle.)"
  ]

def furnaceReins : CardDef :=
  fromOracle [
    "Furnace Reins",
    "{2}{R}",
    "Sorcery",
    "Gain control of target creature until end of turn. Untap that creature. Until end of turn, it gains haste and \"Whenever this creature deals combat damage to a player or battle, create a Treasure token.\" (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def furtiveAnalyst : CardDef :=
  fromOracle [
    "Furtive Analyst",
    "{2}{U}",
    "Creature — Human Wizard",
    "1/4",
    "Vigilance",
    "{2}, {T}: Draw a card, then discard a card."
  ]

def ghaltaAndMavren : CardDef :=
  fromOracle [
    "Ghalta and Mavren",
    "{3}{G}{G}{W}{W}",
    "Legendary Creature — Dinosaur Vampire",
    "12/12",
    "Trample",
    "Whenever you attack, choose one —",
    "• Create a tapped and attacking X/X green Dinosaur creature token with trample, where X is the greatest power among other attacking creatures.",
    "• Create X 1/1 white Vampire creature tokens with lifelink, where X is the number of other attacking creatures."
  ]

def giftOfCompleation : CardDef :=
  fromOracle [
    "Gift of Compleation",
    "{1}{B}",
    "Enchantment",
    "When this enchantment enters, incubate 3. (Create an Incubator token with three +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)",
    "Whenever a Phyrexian you control dies, surveil 1. (Look at the top card of your library. You may put that card into your graveyard.)"
  ]

def glissaHeraldOfPredation : CardDef :=
  fromOracle [
    "Glissa, Herald of Predation",
    "{3}{B}{G}",
    "Legendary Creature — Phyrexian Zombie Elf",
    "3/5",
    "At the beginning of combat on your turn, choose one —",
    "• Incubate 2 twice. (To incubate 2, create an Incubator token with two +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)",
    "• Transform all Incubator tokens you control.",
    "• Phyrexians you control gain first strike and deathtouch until end of turn."
  ]

def glisteningDawn : CardDef :=
  fromOracle [
    "Glistening Dawn",
    "{2}{G}{G}",
    "Sorcery",
    "Incubate X twice, where X is the number of lands you control. (To incubate X, create an Incubator token with X +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def glisteningDeluge : CardDef :=
  fromOracle [
    "Glistening Deluge",
    "{1}{B}{B}",
    "Sorcery",
    "All creatures get -1/-1 until end of turn. Creatures that are green and/or white get an additional -2/-2 until end of turn."
  ]

def gloomfangMauler : CardDef :=
  fromOracle [
    "Gloomfang Mauler",
    "{5}{B}{B}",
    "Creature — Nightmare",
    "5/5",
    "Swampcycling {2} ({2}, Discard this card: Search your library for a Swamp card, reveal it, put it into your hand, then shuffle.)",
    "Backup 2 (When this creature enters, put two +1/+1 counters on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "Menace"
  ]

def gnottvoldHermit : CardDef :=
  fromOracle [
    "Gnottvold Hermit",
    "{3}{G}",
    "Creature — Troll",
    "4/4",
    "{5}{U/P}: Transform this creature. Activate only as a sorcery. ({U/P} can be paid with either {U} or 2 life.)",
    "//",
    "Chrome Host Hulk",
    "Creature — Phyrexian Troll",
    "5/5",
    "Color indicator: Blue, Green",
    "Whenever this creature attacks, up to one other target creature has base power and toughness 5/5 until end of turn."
  ]

def goldenScaleAeronaut : CardDef :=
  fromOracle [
    "Golden-Scale Aeronaut",
    "{4}{W}",
    "Creature — Dwarf Pilot",
    "2/3",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "Flying"
  ]

def graftedButcher : CardDef :=
  fromOracle [
    "Grafted Butcher",
    "{1}{B}",
    "Creature — Phyrexian Samurai",
    "2/2",
    "When this creature enters, Phyrexians you control gain menace until end of turn.",
    "Other Phyrexians you control get +1/+1.",
    "{3}{B}, Sacrifice an artifact or creature: Return this card from your graveyard to the battlefield. Activate only as a sorcery."
  ]

def guardianOfGhirapur : CardDef :=
  fromOracle [
    "Guardian of Ghirapur",
    "{2}{W}",
    "Creature — Angel",
    "3/3",
    "Flying",
    "When this creature enters, exile up to one other target creature or artifact you control. Return it to the battlefield under its owner's control at the beginning of the next end step."
  ]

def haloHopper : CardDef :=
  fromOracle [
    "Halo Hopper",
    "{3}",
    "Artifact Creature — Frog",
    "3/2",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)"
  ]

def haloChargedSkaab : CardDef :=
  fromOracle [
    "Halo-Charged Skaab",
    "{4}{U}",
    "Creature — Zombie",
    "4/4",
    "When this creature enters, each player mills two cards. Then you may put an instant, sorcery, or battle card from your graveyard on top of your library. (To mill two cards, a player puts the top two cards of their library into their graveyard.)"
  ]

def hangarScrounger : CardDef :=
  fromOracle [
    "Hangar Scrounger",
    "{2}{R}",
    "Creature — Dwarf Pilot",
    "2/1",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "Whenever this creature becomes tapped, you may discard a card. If you do, draw a card."
  ]

def harriedArtisan : CardDef :=
  fromOracle [
    "Harried Artisan",
    "{2}{R}",
    "Creature — Human Artificer",
    "2/3",
    "Haste",
    "{3}{W/P}: Transform this creature. Activate only as a sorcery. ({W/P} can be paid with either {W} or 2 life.)",
    "//",
    "Phyrexian Skyflayer",
    "Creature — Phyrexian Artificer",
    "3/4",
    "Color indicator: White, Red",
    "Flying, haste"
  ]

def heliodTheRadiantDawn : CardDef :=
  fromOracle [
    "Heliod, the Radiant Dawn",
    "{2}{W}{W}",
    "Legendary Enchantment Creature — God",
    "4/4",
    "When Heliod enters, return target enchantment card that isn't a God from your graveyard to your hand.",
    "{3}{U/P}: Transform Heliod. Activate only as a sorcery. ({U/P} can be paid with either {U} or 2 life.)",
    "//",
    "Heliod, the Warped Eclipse",
    "Legendary Enchantment Creature — Phyrexian God",
    "4/6",
    "Color indicator: White, Blue",
    "You may cast spells as though they had flash.",
    "Spells you cast cost {1} less to cast for each card your opponents have drawn this turn."
  ]

def herbologyInstructor : CardDef :=
  fromOracle [
    "Herbology Instructor",
    "{1}{G}",
    "Creature — Treefolk Druid",
    "1/3",
    "When this creature enters, you gain 3 life.",
    "{6}{B/P}: Transform this creature. Activate only as a sorcery. ({B/P} can be paid with either {B} or 2 life.)",
    "//",
    "Malady Invoker",
    "Creature — Phyrexian Treefolk",
    "3/3",
    "Color indicator: Black, Green",
    "When this creature transforms into Malady Invoker, target creature an opponent controls gets -0/-X until end of turn, where X is this creature's power."
  ]

def hidetsuguAndKairi : CardDef :=
  fromOracle [
    "Hidetsugu and Kairi",
    "{2}{U}{U}{B}",
    "Legendary Creature — Ogre Demon Dragon",
    "5/4",
    "Flying",
    "When Hidetsugu and Kairi enters, draw three cards, then put two cards from your hand on top of your library in any order.",
    "When Hidetsugu and Kairi dies, exile the top card of your library. Target opponent loses life equal to its mana value. If it's an instant or sorcery card, you may cast it without paying its mana cost."
  ]

def hoardingBroodlord : CardDef :=
  fromOracle [
    "Hoarding Broodlord",
    "{5}{B}{B}{B}",
    "Creature — Dragon",
    "7/6",
    "Convoke",
    "Flying",
    "When this creature enters, search your library for a card, exile it face down, then shuffle. For as long as that card remains exiled, you may play it.",
    "Spells you cast from exile have convoke."
  ]

def ichorDrinker : CardDef :=
  fromOracle [
    "Ichor Drinker",
    "{B}",
    "Creature — Phyrexian Vampire",
    "1/1",
    "Lifelink",
    "{B}, Exile this card from your graveyard: Incubate 2. Activate only as a sorcery. (Create an Incubator token with two +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def ichorShade : CardDef :=
  fromOracle [
    "Ichor Shade",
    "{2}{B}",
    "Creature — Phyrexian Shade",
    "2/3",
    "At the beginning of your end step, if an artifact or creature was put into a graveyard from the battlefield this turn, put a +1/+1 counter on this creature."
  ]

def infectedDefector : CardDef :=
  fromOracle [
    "Infected Defector",
    "{4}{W}",
    "Creature — Phyrexian Knight",
    "4/3",
    "When this creature dies, incubate 3. (Create an Incubator token with three +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def ingaAndEsika : CardDef :=
  fromOracle [
    "Inga and Esika",
    "{2}{G}{U}",
    "Legendary Creature — Human God",
    "4/4",
    "Creatures you control have vigilance and \"{T}: Add one mana of any color. Spend this mana only to cast a creature spell.\"",
    "Whenever you cast a creature spell, if three or more mana from creatures was spent to cast it, draw a card."
  ]

def injectorCrocodile : CardDef :=
  fromOracle [
    "Injector Crocodile",
    "{4}{B}{B}",
    "Creature — Phyrexian Crocodile",
    "5/5",
    "When this creature dies, incubate 3. (Create an Incubator token with three +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)",
    "Swampcycling {2} ({2}, Discard this card: Search your library for a Swamp card, reveal it, put it into your hand, then shuffle.)"
  ]

def inspiredCharge : CardDef :=
  fromOracle [
    "Inspired Charge",
    "{2}{W}{W}",
    "Instant",
    "Creatures you control get +2/+1 until end of turn."
  ]

def interdisciplinaryMascot : CardDef :=
  fromOracle [
    "Interdisciplinary Mascot",
    "{6}{U}{U}",
    "Creature — Elemental Fractal",
    "5/5",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Ward {3}",
    "When this creature enters, look at the top four cards of your library. Put one of them into your hand and the rest on the bottom of your library in a random order."
  ]

def intoTheFire : CardDef :=
  fromOracle [
    "Into the Fire",
    "{2}{R}",
    "Sorcery",
    "Choose one —",
    "• Into the Fire deals 2 damage to each creature, planeswalker, and battle.",
    "• Put any number of cards from your hand on the bottom of your library, then draw that many cards plus one."
  ]

def invasionOfAlara : CardDef :=
  fromOracle [
    "Invasion of Alara",
    "{W}{U}{B}{R}{G}",
    "Battle — Siege",
    "Defense: 7",
    "When this Siege enters, exile cards from the top of your library until you exile two nonland cards with mana value 4 or less. You may cast one of those two cards without paying its mana cost. Put one of them into your hand. Then put the other cards exiled this way on the bottom of your library in a random order.",
    "//",
    "Awaken the Maelstrom",
    "Sorcery",
    "Awaken the Maelstrom is all colors.",
    "Target player draws two cards. You may put an artifact card from your hand onto the battlefield. Create a token that's a copy of a permanent you control. Distribute three +1/+1 counters among one, two, or three creatures you control. Destroy target permanent an opponent controls."
  ]

def invasionOfAmonkhet : CardDef :=
  fromOracle [
    "Invasion of Amonkhet",
    "{1}{U}{B}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, each player mills three cards, then each opponent discards a card and you draw a card. (To mill three cards, a player puts the top three cards of their library into their graveyard.)",
    "//",
    "Lazotep Convert",
    "Creature — Zombie",
    "4/4",
    "Color indicator: Blue, Black",
    "You may have this creature enter as a copy of any creature card in a graveyard, except it's a 4/4 black Zombie in addition to its other colors and types."
  ]

def invasionOfArcavios : CardDef :=
  fromOracle [
    "Invasion of Arcavios",
    "{3}{U}{U}",
    "Battle — Siege",
    "Defense: 7",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, search your library, graveyard, and/or outside the game for an instant or sorcery card you own, reveal it, and put it into your hand. If you search your library this way, shuffle.",
    "//",
    "Invocation of the Founders",
    "Enchantment",
    "Color indicator: Blue",
    "Whenever you cast an instant or sorcery spell from your hand, you may copy that spell. You may choose new targets for the copy."
  ]

def invasionOfAzgol : CardDef :=
  fromOracle [
    "Invasion of Azgol",
    "{B}{R}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, target player sacrifices a creature or planeswalker of their choice and loses 1 life.",
    "//",
    "Ashen Reaper",
    "Creature — Zombie Elemental",
    "2/1",
    "Color indicator: Black, Red",
    "Menace",
    "At the beginning of your end step, put a +1/+1 counter on this creature if a permanent was put into a graveyard from the battlefield this turn."
  ]

def invasionOfBelenon : CardDef :=
  fromOracle [
    "Invasion of Belenon",
    "{2}{W}",
    "Battle — Siege",
    "Defense: 5",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, create a 2/2 white and blue Knight creature token with vigilance.",
    "//",
    "Belenon War Anthem",
    "Enchantment",
    "Color indicator: White",
    "Creatures you control get +1/+1."
  ]

def invasionOfDominaria : CardDef :=
  fromOracle [
    "Invasion of Dominaria",
    "{2}{W}",
    "Battle — Siege",
    "Defense: 5",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, you gain 4 life and draw a card.",
    "//",
    "Serra Faithkeeper",
    "Creature — Angel",
    "4/4",
    "Color indicator: White",
    "Flying, vigilance"
  ]

def invasionOfEldraine : CardDef :=
  fromOracle [
    "Invasion of Eldraine",
    "{3}{B}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, target opponent discards two cards.",
    "//",
    "Prickle Faeries",
    "Creature — Faerie",
    "2/2",
    "Color indicator: Black",
    "Flying",
    "At the beginning of each opponent's upkeep, if that player has two or fewer cards in hand, this creature deals 2 damage to them."
  ]

def invasionOfErgamon : CardDef :=
  fromOracle [
    "Invasion of Ergamon",
    "{R}{G}",
    "Battle — Siege",
    "Defense: 5",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, create a Treasure token. Then you may discard a card. If you do, draw a card.",
    "//",
    "Truga Cliffcharger",
    "Creature — Rhino",
    "3/4",
    "Color indicator: Red, Green",
    "Trample",
    "When this creature enters, you may discard a card. If you do, search your library for a land or battle card, reveal it, put it into your hand, then shuffle."
  ]

def invasionOfFiora : CardDef :=
  fromOracle [
    "Invasion of Fiora",
    "{4}{B}{B}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, choose one or both —",
    "• Destroy all legendary creatures.",
    "• Destroy all nonlegendary creatures.",
    "//",
    "Marchesa, Resolute Monarch",
    "Legendary Creature — Human Noble",
    "3/6",
    "Color indicator: Black",
    "Menace, deathtouch",
    "Whenever Marchesa attacks, remove all counters from up to one target permanent.",
    "At the beginning of your upkeep, if you haven't been dealt combat damage since your last turn, you draw a card and you lose 1 life."
  ]

def invasionOfGobakhan : CardDef :=
  fromOracle [
    "Invasion of Gobakhan",
    "{1}{W}",
    "Battle — Siege",
    "Defense: 3",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, look at target opponent's hand. You may exile a nonland card from it. For as long as that card remains exiled, its owner may play it. A spell cast this way costs {2} more to cast.",
    "//",
    "Lightshield Array",
    "Enchantment",
    "Color indicator: White",
    "At the beginning of your end step, put a +1/+1 counter on each creature that attacked this turn.",
    "Sacrifice this enchantment: Creatures you control gain hexproof and indestructible until end of turn."
  ]

def invasionOfIkoria : CardDef :=
  fromOracle [
    "Invasion of Ikoria",
    "{X}{G}{G}",
    "Battle — Siege",
    "Defense: 6",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, search your library and/or graveyard for a non-Human creature card with mana value X or less and put it onto the battlefield. If you search your library this way, shuffle.",
    "//",
    "Zilortha, Apex of Ikoria",
    "Legendary Creature — Dinosaur",
    "8/8",
    "Color indicator: Green",
    "Reach",
    "For each non-Human creature you control, you may have that creature assign its combat damage as though it weren't blocked."
  ]

def invasionOfIxalan : CardDef :=
  fromOracle [
    "Invasion of Ixalan",
    "{1}{G}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, look at the top five cards of your library. You may reveal a permanent card from among them and put it into your hand. Put the rest on the bottom of your library in a random order.",
    "//",
    "Belligerent Regisaur",
    "Creature — Dinosaur",
    "4/3",
    "Color indicator: Green",
    "Trample",
    "Whenever you cast a spell, this creature gains indestructible until end of turn."
  ]

def invasionOfKaladesh : CardDef :=
  fromOracle [
    "Invasion of Kaladesh",
    "{U}{R}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, create a 1/1 colorless Thopter artifact creature token with flying.",
    "//",
    "Aetherwing, Golden-Scale Flagship",
    "Legendary Artifact — Vehicle",
    "*/4",
    "Color indicator: Blue, Red",
    "Flying",
    "Aetherwing's power is equal to the number of artifacts you control.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def invasionOfKaldheim : CardDef :=
  fromOracle [
    "Invasion of Kaldheim",
    "{3}{R}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, exile all cards from your hand, then draw that many cards. Until the end of your next turn, you may play cards exiled this way.",
    "//",
    "Pyre of the World Tree",
    "Enchantment",
    "Color indicator: Red",
    "Discard a land card: This enchantment deals 2 damage to any target.",
    "Whenever you discard a land card, exile the top card of your library. You may play that card this turn."
  ]

def invasionOfKamigawa : CardDef :=
  fromOracle [
    "Invasion of Kamigawa",
    "{3}{U}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, tap target artifact or creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "//",
    "Rooftop Saboteurs",
    "Creature — Moonfolk Ninja",
    "2/3",
    "Color indicator: Blue",
    "Flying",
    "Whenever this creature deals combat damage to a player or battle, draw a card."
  ]

def invasionOfKarsus : CardDef :=
  fromOracle [
    "Invasion of Karsus",
    "{2}{R}{R}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, it deals 3 damage to each creature and each planeswalker.",
    "//",
    "Refraction Elemental",
    "Creature — Elemental",
    "4/4",
    "Color indicator: Red",
    "Ward—Pay 2 life.",
    "Whenever you cast a spell, this creature deals 2 damage to each opponent."
  ]

def invasionOfKylem : CardDef :=
  fromOracle [
    "Invasion of Kylem",
    "{2}{R}{W}",
    "Battle — Siege",
    "Defense: 5",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, up to two target creatures each get +2/+0 and gain vigilance and haste until end of turn.",
    "//",
    "Valor's Reach Tag Team",
    "Sorcery",
    "Color indicator: White, Red",
    "Create two 3/2 red and white Warrior creature tokens with \"Whenever this token and at least one other creature token attack, put a +1/+1 counter on this token.\""
  ]

def invasionOfLorwyn : CardDef :=
  fromOracle [
    "Invasion of Lorwyn",
    "{4}{B}{G}",
    "Battle — Siege",
    "Defense: 5",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, destroy target non-Elf creature an opponent controls with power X or less, where X is the number of lands you control.",
    "//",
    "Winnowing Forces",
    "Creature — Elf Warrior",
    "*/*",
    "Color indicator: Black, Green",
    "Winnowing Forces's power and toughness are each equal to the number of lands you control."
  ]

def invasionOfMercadia : CardDef :=
  fromOracle [
    "Invasion of Mercadia",
    "{1}{R}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, you may discard a card. If you do, draw two cards.",
    "//",
    "Kyren Flamewright",
    "Creature — Goblin Spellshaper",
    "3/3",
    "Color indicator: Red",
    "{2}{R}, {T}, Discard a card: Create two 1/1 blue and red Elemental creature tokens. Creatures you control get +1/+0 and gain haste until end of turn."
  ]

def invasionOfMoag : CardDef :=
  fromOracle [
    "Invasion of Moag",
    "{2}{G}{W}",
    "Battle — Siege",
    "Defense: 5",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, put a +1/+1 counter on each creature you control.",
    "//",
    "Bloomwielder Dryads",
    "Creature — Dryad",
    "3/3",
    "Color indicator: White, Green",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "At the beginning of your end step, put a +1/+1 counter on target creature you control."
  ]

def invasionOfMuraganda : CardDef :=
  fromOracle [
    "Invasion of Muraganda",
    "{4}{G}",
    "Battle — Siege",
    "Defense: 6",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, put a +1/+1 counter on target creature you control. Then that creature fights up to one target creature you don't control.",
    "//",
    "Primordial Plasm",
    "Creature — Ooze",
    "4/4",
    "Color indicator: Green",
    "At the beginning of combat on your turn, another target creature gets +2/+2 and loses all abilities until end of turn."
  ]

def invasionOfNewCapenna : CardDef :=
  fromOracle [
    "Invasion of New Capenna",
    "{W}{B}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, you may sacrifice an artifact or creature. When you do, exile target artifact or creature an opponent controls.",
    "//",
    "Holy Frazzle-Cannon",
    "Artifact — Equipment",
    "Color indicator: White, Black",
    "Whenever equipped creature attacks, put a +1/+1 counter on that creature and each other creature you control that shares a creature type with it.",
    "Equip {1}"
  ]

def invasionOfNewPhyrexia : CardDef :=
  fromOracle [
    "Invasion of New Phyrexia",
    "{X}{W}{U}",
    "Battle — Siege",
    "Defense: 6",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, create X 2/2 white and blue Knight creature tokens with vigilance.",
    "//",
    "Teferi Akosa of Zhalfir",
    "Legendary Planeswalker — Teferi",
    "Loyalty: 4",
    "Color indicator: White, Blue",
    "+1: Draw two cards. Then discard two cards unless you discard a creature card.",
    "−2: You get an emblem with \"Knights you control get +1/+0 and have ward {1}.\"",
    "−3: Tap any number of untapped creatures you control. When you do, shuffle target nonland permanent an opponent controls with mana value X or less into its owner's library, where X is the number of creatures tapped this way."
  ]

def invasionOfPyrulea : CardDef :=
  fromOracle [
    "Invasion of Pyrulea",
    "{G}{U}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, scry 3, then reveal the top card of your library. If it's a land or double-faced card, draw a card.",
    "//",
    "Gargantuan Slabhorn",
    "Creature — Beast",
    "4/4",
    "Color indicator: Blue, Green",
    "Trample, ward {2}",
    "Other transformed permanents you control have trample and ward {2}."
  ]

def invasionOfRavnica : CardDef :=
  fromOracle [
    "Invasion of Ravnica",
    "{5}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, exile target nonland permanent an opponent controls that isn't exactly two colors.",
    "//",
    "Guildpact Paragon",
    "Artifact Creature — Construct",
    "5/5",
    "Whenever you cast a spell that's exactly two colors, look at the top six cards of your library. You may reveal a card that's exactly two colors from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def invasionOfRegatha : CardDef :=
  fromOracle [
    "Invasion of Regatha",
    "{2}{R}",
    "Battle — Siege",
    "Defense: 5",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, it deals 4 damage to another target battle or opponent and 1 damage to up to one target creature.",
    "//",
    "Disciples of the Inferno",
    "Creature — Human Monk",
    "4/4",
    "Color indicator: Red",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "If a noncreature source you control would deal damage to a creature, battle, or opponent, it deals that much damage plus 2 instead."
  ]

def invasionOfSegovia : CardDef :=
  fromOracle [
    "Invasion of Segovia",
    "{2}{U}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, create two 1/1 blue Kraken creature tokens with trample.",
    "//",
    "Caetus, Sea Tyrant of Segovia",
    "Legendary Creature — Serpent",
    "3/3",
    "Color indicator: Blue",
    "Noncreature spells you cast have convoke. (Your creatures can help cast those spells. Each creature you tap while casting a noncreature spell pays for {1} or one mana of that creature's color.)",
    "At the beginning of your end step, untap up to four target creatures."
  ]

def invasionOfShandalar : CardDef :=
  fromOracle [
    "Invasion of Shandalar",
    "{3}{G}{G}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, return up to three target permanent cards from your graveyard to your hand.",
    "//",
    "Leyline Surge",
    "Enchantment",
    "Color indicator: Green",
    "At the beginning of your upkeep, you may put a permanent card from your hand onto the battlefield."
  ]

def invasionOfTarkir : CardDef :=
  fromOracle [
    "Invasion of Tarkir",
    "{1}{R}",
    "Battle — Siege",
    "Defense: 5",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, reveal any number of Dragon cards from your hand. When you do, this Siege deals X plus 2 damage to any other target, where X is the number of cards revealed this way. (X can be 0.)",
    "//",
    "Defiant Thundermaw",
    "Creature — Dragon",
    "4/4",
    "Color indicator: Red",
    "Flying, trample",
    "Whenever a Dragon you control attacks, it deals 2 damage to any target."
  ]

def invasionOfTheros : CardDef :=
  fromOracle [
    "Invasion of Theros",
    "{2}{W}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, search your library for an Aura, God, or Demigod card, reveal it, put it into your hand, then shuffle.",
    "//",
    "Ephara, Ever-Sheltering",
    "Legendary Enchantment Creature — God",
    "4/4",
    "Color indicator: White, Blue",
    "Ephara has lifelink and indestructible as long as you control at least three other enchantments.",
    "Whenever another enchantment you control enters, draw a card."
  ]

def invasionOfTolvada : CardDef :=
  fromOracle [
    "Invasion of Tolvada",
    "{3}{W}{B}",
    "Battle — Siege",
    "Defense: 5",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, return target nonbattle permanent card from your graveyard to the battlefield.",
    "//",
    "The Broken Sky",
    "Enchantment",
    "Color indicator: White, Black",
    "Creature tokens you control get +1/+0 and have lifelink.",
    "At the beginning of your end step, create a 1/1 white and black Spirit creature token with flying."
  ]

def invasionOfUlgrotha : CardDef :=
  fromOracle [
    "Invasion of Ulgrotha",
    "{4}{B}",
    "Battle — Siege",
    "Defense: 5",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, it deals 3 damage to any other target and you gain 3 life.",
    "//",
    "Grandmother Ravi Sengir",
    "Legendary Creature — Human Wizard",
    "3/3",
    "Color indicator: Black",
    "Flying",
    "Whenever a creature an opponent controls dies, put a +1/+1 counter on Grandmother Ravi Sengir and you gain 1 life."
  ]

def invasionOfVryn : CardDef :=
  fromOracle [
    "Invasion of Vryn",
    "{3}{U}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, draw three cards, then discard a card.",
    "//",
    "Overloaded Mage-Ring",
    "Artifact",
    "Color indicator: Blue",
    "{1}, {T}, Sacrifice this artifact: Copy target spell you control. You may choose new targets for the copy. (A copy of a permanent spell becomes a token.)"
  ]

def invasionOfXerex : CardDef :=
  fromOracle [
    "Invasion of Xerex",
    "{2}{W}{U}",
    "Battle — Siege",
    "Defense: 4",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, return up to one target creature to its owner's hand.",
    "//",
    "Vertex Paladin",
    "Creature — Angel Knight",
    "*/*",
    "Color indicator: White, Blue",
    "Flying",
    "Vertex Paladin's power and toughness are each equal to the number of creatures you control."
  ]

def invasionOfZendikar : CardDef :=
  fromOracle [
    "Invasion of Zendikar",
    "{3}{G}",
    "Battle — Siege",
    "Defense: 3",
    "(As a Siege enters, choose an opponent to protect it. You and others can attack it. When it's defeated, exile it, then cast it transformed.)",
    "When this Siege enters, search your library for up to two basic land cards, put them onto the battlefield tapped, then shuffle.",
    "//",
    "Awakened Skyclave",
    "Creature — Elemental",
    "4/4",
    "Color indicator: Green",
    "Vigilance, haste",
    "As long as this creature is on the battlefield, it's a land in addition to its other types.",
    "{T}: Add one mana of any color."
  ]

def iridescentBlademaster : CardDef :=
  fromOracle [
    "Iridescent Blademaster",
    "{1}{G}",
    "Creature — Elf Warrior",
    "2/2",
    "{3}{G}: This creature gets +2/+2 until end of turn."
  ]

def jinGitaxias : CardDef :=
  fromOracle [
    "Jin-Gitaxias",
    "{3}{U}{U}",
    "Legendary Creature — Phyrexian Praetor",
    "5/5",
    "Ward {2}",
    "Whenever you cast a noncreature spell with mana value 3 or greater, draw a card.",
    "{3}{U}: Exile Jin-Gitaxias, then return it to the battlefield transformed under its owner's control. Activate only as a sorcery and only if you have seven or more cards in hand.",
    "//",
    "The Great Synthesis",
    "Enchantment — Saga",
    "Color indicator: Blue",
    "(As this Saga enters and after your draw step, add a lore counter.)",
    "I — Draw cards equal to the number of cards in your hand. You have no maximum hand size for as long as you control this Saga.",
    "II — Return all non-Phyrexian creatures to their owners' hands.",
    "III — You may cast any number of spells from your hand without paying their mana costs. Exile this Saga, then return it to the battlefield (front face up)."
  ]

def joyfulStormsculptor : CardDef :=
  fromOracle [
    "Joyful Stormsculptor",
    "{3}{U}{R}",
    "Creature — Human Shaman",
    "2/3",
    "When this creature enters, create two 1/1 blue and red Elemental creature tokens.",
    "Whenever you cast a spell that has convoke, this creature deals 1 damage to each opponent and each battle they protect."
  ]

def karsusDepthguard : CardDef :=
  fromOracle [
    "Karsus Depthguard",
    "{2}{R}",
    "Creature — Lizard Warrior",
    "4/3",
    "Defender",
    "As long as this creature's power is 5 or greater, it can attack as though it didn't have defender."
  ]

def khenraSpellspear : CardDef :=
  fromOracle [
    "Khenra Spellspear",
    "{1}{R}",
    "Creature — Jackal Warrior",
    "2/2",
    "Trample",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "{3}{U/P}: Transform this creature. Activate only as a sorcery. ({U/P} can be paid with either {U} or 2 life.)",
    "//",
    "Gitaxian Spellstalker",
    "Creature — Phyrexian Jackal",
    "3/3",
    "Color indicator: Blue, Red",
    "Trample, ward {2}, prowess, prowess (Each instance of prowess triggers separately.)"
  ]

def kitesail : CardDef :=
  fromOracle [
    "Kitesail",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+0 and has flying.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def kithkinBillyrider : CardDef :=
  fromOracle [
    "Kithkin Billyrider",
    "{2}{W}",
    "Creature — Kithkin Knight",
    "1/3",
    "Double strike"
  ]

def knightOfTheNewCoalition : CardDef :=
  fromOracle [
    "Knight of the New Coalition",
    "{3}{W}",
    "Creature — Human Knight",
    "2/2",
    "Vigilance",
    "When this creature enters, create a 2/2 white and blue Knight creature token with vigilance."
  ]

def knightErrantOfEos : CardDef :=
  fromOracle [
    "Knight-Errant of Eos",
    "{4}{W}",
    "Creature — Human Knight",
    "4/4",
    "Convoke",
    "When this creature enters, look at the top six cards of your library. You may reveal up to two creature cards with mana value X or less from among them, where X is the number of creatures that convoked this creature. Put the revealed cards into your hand, then shuffle."
  ]

def koglaAndYidaro : CardDef :=
  fromOracle [
    "Kogla and Yidaro",
    "{2}{R}{R}{G}{G}",
    "Legendary Creature — Ape Dinosaur Turtle",
    "7/7",
    "When Kogla and Yidaro enters, choose one —",
    "• It gains trample and haste until end of turn.",
    "• It fights target creature you don't control.",
    "{2}{R}{G}, Discard this card: Destroy up to one target artifact or enchantment. Shuffle this card into your library from your graveyard, then draw a card."
  ]

def korHalberd : CardDef :=
  fromOracle [
    "Kor Halberd",
    "{W}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 and has vigilance.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def kroxaAndKunoros : CardDef :=
  fromOracle [
    "Kroxa and Kunoros",
    "{3}{R}{W}{B}",
    "Legendary Creature — Elder Giant Dog",
    "6/6",
    "Vigilance, menace, lifelink",
    "Whenever Kroxa and Kunoros enters or attacks, you may exile five cards from your graveyard. When you do, return target creature card from your graveyard to the battlefield."
  ]

def lithomanticBarrage : CardDef :=
  fromOracle [
    "Lithomantic Barrage",
    "{R}",
    "Sorcery",
    "This spell can't be countered.",
    "Lithomantic Barrage deals 1 damage to target creature or planeswalker. It deals 5 damage instead if that target is white and/or blue."
  ]

def maraudingDreadship : CardDef :=
  fromOracle [
    "Marauding Dreadship",
    "{2}{R}",
    "Artifact — Vehicle",
    "4/1",
    "Haste",
    "When this Vehicle enters, incubate 2. (Create an Incubator token with two +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)",
    "Crew 2 (Tap any number of creatures you control with total power 2 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def marshalOfZhalfir : CardDef :=
  fromOracle [
    "Marshal of Zhalfir",
    "{W}{U}",
    "Creature — Human Knight",
    "2/2",
    "Other Knights you control get +1/+1.",
    "{W}{U}, {T}: Tap another target creature."
  ]

def meetingOfMinds : CardDef :=
  fromOracle [
    "Meeting of Minds",
    "{3}{U}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Draw two cards."
  ]

def mercilessRepurposing : CardDef :=
  fromOracle [
    "Merciless Repurposing",
    "{4}{B}{B}",
    "Instant",
    "Exile target creature. Incubate 3. (Create an Incubator token with three +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def mirranBanesplitter : CardDef :=
  fromOracle [
    "Mirran Banesplitter",
    "{R}",
    "Artifact — Equipment",
    "Flash",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +2/+0.",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def mirrodinAvenged : CardDef :=
  fromOracle [
    "Mirrodin Avenged",
    "{B}",
    "Instant",
    "Destroy target creature that was dealt damage this turn.",
    "Draw a card."
  ]

def mirrorShieldHoplite : CardDef :=
  fromOracle [
    "Mirror-Shield Hoplite",
    "{R}{W}",
    "Creature — Human Soldier",
    "2/2",
    "Vigilance",
    "Whenever a creature you control becomes the target of a backup ability, copy that ability. You may choose new targets for the copy. This ability triggers only once each turn."
  ]

def momentOfTruth : CardDef :=
  fromOracle [
    "Moment of Truth",
    "{1}{U}",
    "Instant",
    "Look at the top three cards of your library. Put one of those cards into your hand, one into your graveyard, and one on the bottom of your library."
  ]

def mutagenConnoisseur : CardDef :=
  fromOracle [
    "Mutagen Connoisseur",
    "{1}{G}{U}",
    "Creature — Vedalken Mutant",
    "0/5",
    "Flying, vigilance",
    "This creature gets +1/+0 for each transformed permanent you control."
  ]

def nahirisWarcrafting : CardDef :=
  fromOracle [
    "Nahiri's Warcrafting",
    "{1}{R}{R}",
    "Sorcery",
    "Nahiri's Warcrafting deals 5 damage to target creature, planeswalker, or battle. Look at the top X cards of your library, where X is the excess damage dealt this way. You may exile one of those cards. Put the rest on the bottom of your library in a random order. You may play the exiled card this turn."
  ]

def nezumiFreewheeler : CardDef :=
  fromOracle [
    "Nezumi Freewheeler",
    "{3}{B}",
    "Creature — Rat Samurai",
    "3/3",
    "Menace",
    "When this creature enters, each player mills three cards. (To mill three cards, a player puts the top three cards of their library into their graveyard.)",
    "{5}{W/P}: Transform this creature. Activate only as a sorcery. ({W/P} can be paid with either {W} or 2 life.)",
    "//",
    "Hideous Fleshwheeler",
    "Creature — Phyrexian Rat",
    "4/5",
    "Color indicator: White, Black",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "When this creature transforms into Hideous Fleshwheeler, put target permanent card with mana value 2 or less from a graveyard onto the battlefield under your control."
  ]

def nezumiInformant : CardDef :=
  fromOracle [
    "Nezumi Informant",
    "{1}{B}",
    "Creature — Rat Rogue",
    "1/1",
    "When this creature enters, each opponent discards a card."
  ]

def nornsInquisitor : CardDef :=
  fromOracle [
    "Norn's Inquisitor",
    "{1}{W}",
    "Creature — Phyrexian Knight",
    "1/1",
    "When this creature enters, incubate 2. (Create an Incubator token with two +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)",
    "Whenever a permanent you control transforms into a Phyrexian, put a +1/+1 counter on it."
  ]

def oculusWhelp : CardDef :=
  fromOracle [
    "Oculus Whelp",
    "{3}{U}",
    "Creature — Phyrexian Dragon",
    "3/2",
    "Flying",
    "As long as you control a transformed permanent, this creature has \"When this creature dies, draw a card.\""
  ]

def omenHawker : CardDef :=
  fromOracle [
    "Omen Hawker",
    "{U}",
    "Creature — Octopus Advisor",
    "1/1",
    "{T}: Add {C}{U}. Spend this mana only to activate abilities."
  ]

def omnathLocusOfAll : CardDef :=
  fromOracle [
    "Omnath, Locus of All",
    "{W}{U}{B/P}{R}{G}",
    "Legendary Creature — Phyrexian Elemental",
    "4/4",
    "If you would lose unspent mana, that mana becomes black instead.",
    "At the beginning of your first main phase, look at the top card of your library. You may reveal that card if it has three or more colored mana symbols in its mana cost. If you do, add three mana in any combination of its colors and put it into your hand. If you don't reveal it, put it into your hand."
  ]

def onakkeJavelineer : CardDef :=
  fromOracle [
    "Onakke Javelineer",
    "{4}{R}",
    "Creature — Ogre Spirit",
    "5/4",
    "Reach",
    "{T}: This creature deals 2 damage to target player or battle."
  ]

def oracleOfTragedy : CardDef :=
  fromOracle [
    "Oracle of Tragedy",
    "{1}{U}",
    "Creature — Human Wizard",
    "1/3",
    "When this creature enters or dies, choose one —",
    "• Draw a card, then discard a card.",
    "• Shuffle up to four target cards with mana value 3 or greater from your graveyard into your library."
  ]

def orderOfTheMirror : CardDef :=
  fromOracle [
    "Order of the Mirror",
    "{1}{U}",
    "Creature — Human Knight",
    "2/1",
    "{3}{W/P}: Transform this creature. Activate only as a sorcery. ({W/P} can be paid with either {W} or 2 life.)",
    "//",
    "Order of the Alabaster Host",
    "Creature — Phyrexian Knight",
    "3/3",
    "Color indicator: White, Blue",
    "Whenever this creature becomes blocked by a creature, the blocking creature gets -1/-1 until end of turn."
  ]

def orthionHeroOfLavabrink : CardDef :=
  fromOracle [
    "Orthion, Hero of Lavabrink",
    "{3}{R}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "{1}{R}, {T}: Create a token that's a copy of another target creature you control. It gains haste. Sacrifice it at the beginning of the next end step. Activate only as a sorcery.",
    "{6}{R}{R}{R}, {T}: Create five tokens that are copies of another target creature you control. They gain haste. Sacrifice them at the beginning of the next end step. Activate only as a sorcery."
  ]

def overgrownPest : CardDef :=
  fromOracle [
    "Overgrown Pest",
    "{2}{G}",
    "Creature — Pest",
    "2/2",
    "When this creature enters, look at the top five cards of your library. You may reveal a land or double-faced card from among them and put that card into your hand. Put the rest on the bottom of your library in a random order."
  ]

def phyrexianArchivist : CardDef :=
  fromOracle [
    "Phyrexian Archivist",
    "{6}",
    "Artifact Creature — Phyrexian Construct",
    "4/5",
    "Reach",
    "{2}, {T}: Put target card from a graveyard on the bottom of its owner's library."
  ]

def phyrexianAwakening : CardDef :=
  fromOracle [
    "Phyrexian Awakening",
    "{2}{W}",
    "Enchantment",
    "When this enchantment enters, incubate 4. (Create an Incubator token with four +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)",
    "Phyrexians you control have vigilance."
  ]

def phyrexianCensor : CardDef :=
  fromOracle [
    "Phyrexian Censor",
    "{2}{W}",
    "Creature — Phyrexian Wizard",
    "3/3",
    "Each player can't cast more than one non-Phyrexian spell each turn.",
    "Non-Phyrexian creatures enter tapped."
  ]

def phyrexianPegasus : CardDef :=
  fromOracle [
    "Phyrexian Pegasus",
    "{2}{W}",
    "Creature — Phyrexian Pegasus",
    "2/2",
    "Flying",
    "Whenever this creature attacks, another target attacking creature without flying gains flying until end of turn."
  ]

def placidRottentail : CardDef :=
  fromOracle [
    "Placid Rottentail",
    "{G}",
    "Creature — Fungus Rabbit",
    "1/1",
    "Vigilance",
    "{2}{G}, Exile this card from your graveyard: Put two +1/+1 counters on target creature. Activate only as a sorcery."
  ]

def polukranosReborn : CardDef :=
  fromOracle [
    "Polukranos Reborn",
    "{G}{G}{G}",
    "Legendary Creature — Hydra",
    "4/5",
    "Reach",
    "{6}{W/P}: Transform Polukranos Reborn. Activate only as a sorcery. ({W/P} can be paid with either {W} or 2 life.)",
    "//",
    "Polukranos, Engine of Ruin",
    "Legendary Creature — Phyrexian Hydra",
    "6/6",
    "Color indicator: White, Green",
    "Reach, lifelink",
    "Whenever Polukranos or another nontoken Hydra you control dies, create a 3/3 green and white Phyrexian Hydra creature token with reach and a 3/3 green and white Phyrexian Hydra creature token with lifelink."
  ]

def portentTracker : CardDef :=
  fromOracle [
    "Portent Tracker",
    "{1}{G}",
    "Creature — Satyr Scout",
    "1/1",
    "{T}: Untap target land.",
    "{T}: Choose target battle. If an opponent protects it, remove a defense counter from it. Otherwise, put a defense counter on it. Activate only as a sorcery."
  ]

def preeningChampion : CardDef :=
  fromOracle [
    "Preening Champion",
    "{2}{U}",
    "Creature — Bird Knight",
    "2/2",
    "Flying",
    "When this creature enters, create a 1/1 blue and red Elemental creature token."
  ]

def progenitorExarch : CardDef :=
  fromOracle [
    "Progenitor Exarch",
    "{X}{X}{W}",
    "Creature — Phyrexian Cat Cleric",
    "1/2",
    "When this creature enters, incubate 3 X times. (To incubate 3, create an Incubator token with three +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)",
    "{T}: Transform target Incubator token you control."
  ]

def protocolKnight : CardDef :=
  fromOracle [
    "Protocol Knight",
    "{3}{U}",
    "Creature — Human Knight",
    "3/4",
    "When this creature enters, tap target creature an opponent controls. Put a stun counter on that creature if you control another Knight. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def pyreticPrankster : CardDef :=
  fromOracle [
    "Pyretic Prankster",
    "{1}{R}",
    "Creature — Devil",
    "2/1",
    "{3}{B/P}: Transform this creature. Activate only as a sorcery. ({B/P} can be paid with either {B} or 2 life.)",
    "//",
    "Glistening Goremonger",
    "Creature — Phyrexian Devil",
    "3/2",
    "Color indicator: Black, Red",
    "When this creature dies, each opponent sacrifices an artifact or creature of their choice."
  ]

def ralsReinforcements : CardDef :=
  fromOracle [
    "Ral's Reinforcements",
    "{1}{R}",
    "Sorcery",
    "Create two 1/1 blue and red Elemental creature tokens."
  ]

def ramosianGreatsword : CardDef :=
  fromOracle [
    "Ramosian Greatsword",
    "{4}{R}",
    "Artifact — Equipment",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Equipped creature gets +3/+1 and has trample.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def rampagingGeoderm : CardDef :=
  fromOracle [
    "Rampaging Geoderm",
    "{2}{R}{G}",
    "Creature — Dinosaur Beast",
    "3/3",
    "Trample, haste",
    "Whenever you attack, target attacking creature gets +1/+1 until end of turn. If it's attacking a battle, put a +1/+1 counter on it instead."
  ]

def rampagingRaptor : CardDef :=
  fromOracle [
    "Rampaging Raptor",
    "{2}{R}{R}",
    "Creature — Dinosaur",
    "4/4",
    "Trample, haste",
    "{2}{R}: This creature gets +2/+0 until end of turn.",
    "Whenever this creature deals combat damage to an opponent, it deals that much damage to target planeswalker that player controls or battle that player protects."
  ]

def rankleAndTorbran : CardDef :=
  fromOracle [
    "Rankle and Torbran",
    "{1}{B}{B}{R}{R}",
    "Legendary Creature — Faerie Dwarf",
    "3/4",
    "Flying, first strike, haste",
    "Whenever Rankle and Torbran deals combat damage to a player or battle, choose any number —",
    "• Each player creates a Treasure token.",
    "• Each player sacrifices a creature of their choice.",
    "• If a source would deal damage to a player or battle this turn, it deals that much damage plus 2 instead."
  ]

def ravenousSailback : CardDef :=
  fromOracle [
    "Ravenous Sailback",
    "{4}{G}",
    "Creature — Dinosaur",
    "3/4",
    "When this creature enters, choose one —",
    "• This creature gains haste until end of turn.",
    "• Destroy target artifact or enchantment."
  ]

def realmbreakersGrasp : CardDef :=
  fromOracle [
    "Realmbreaker's Grasp",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant artifact or creature",
    "Enchanted permanent can't attack or block, and its activated abilities can't be activated unless they're mana abilities."
  ]

def realmbreakerTheInvasionTree : CardDef :=
  fromOracle [
    "Realmbreaker, the Invasion Tree",
    "{3}",
    "Legendary Artifact",
    "{2}, {T}: Target opponent mills three cards. Put a land card from their graveyard onto the battlefield tapped under your control. It gains \"If this land would leave the battlefield, exile it instead of putting it anywhere else.\"",
    "{10}, {T}, Sacrifice Realmbreaker: Search your library for any number of Praetor cards, put them onto the battlefield, then shuffle."
  ]

def redcapHeelslasher : CardDef :=
  fromOracle [
    "Redcap Heelslasher",
    "{3}{R}",
    "Creature — Goblin Rogue",
    "2/3",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "First strike"
  ]

def refereeSquad : CardDef :=
  fromOracle [
    "Referee Squad",
    "{2}{U}",
    "Creature — Homunculus",
    "2/2",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Vigilance",
    "When this creature enters, tap target creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def renderInert : CardDef :=
  fromOracle [
    "Render Inert",
    "{2}{B}",
    "Sorcery",
    "Remove up to five counters from target permanent.",
    "Draw a card."
  ]

def ronaHeraldOfInvasion : CardDef :=
  fromOracle [
    "Rona, Herald of Invasion",
    "{1}{U}",
    "Legendary Creature — Human Wizard",
    "1/3",
    "Whenever you cast a legendary spell, untap Rona.",
    "{T}: Draw a card, then discard a card.",
    "{5}{B/P}: Transform Rona. Activate only as a sorcery. ({B/P} can be paid with either {B} or 2 life.)",
    "//",
    "Rona, Tolarian Obliterator",
    "Legendary Creature — Phyrexian Wizard",
    "5/5",
    "Color indicator: Blue, Black",
    "Trample",
    "Whenever a source deals damage to Rona, that source's controller exiles a card from their hand at random. If it's a land card, you may put it onto the battlefield under your control. Otherwise, you may cast it without paying its mana cost."
  ]

def ruinsRecluse : CardDef :=
  fromOracle [
    "Ruins Recluse",
    "{1}{G}",
    "Creature — Spider",
    "1/1",
    "Reach, deathtouch",
    "{3}{G}: Put a +1/+1 counter on this creature."
  ]

def saibaCryptomancer : CardDef :=
  fromOracle [
    "Saiba Cryptomancer",
    "{1}{U}",
    "Creature — Moonfolk Ninja",
    "0/1",
    "Flash",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "Hexproof"
  ]

def sandstalkerMoloch : CardDef :=
  fromOracle [
    "Sandstalker Moloch",
    "{1}{G}{G}",
    "Creature — Lizard",
    "4/2",
    "Flash",
    "When this creature enters, if an opponent cast a blue and/or black spell this turn, look at the top four cards of your library. You may reveal a permanent card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def scornBladeBerserker : CardDef :=
  fromOracle [
    "Scorn-Blade Berserker",
    "{B}",
    "Creature — Human Berserker",
    "0/1",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "{1}, Sacrifice this creature: Draw a card."
  ]

def scrappyBruiser : CardDef :=
  fromOracle [
    "Scrappy Bruiser",
    "{3}{R}",
    "Creature — Raccoon Warrior",
    "3/4",
    "Whenever this creature attacks, up to one target attacking creature gets +2/+0 and gains trample until end of turn. Return that creature to its owner's hand at end of combat. (Return it only if it's on the battlefield.)"
  ]

def scrollshift : CardDef :=
  fromOracle [
    "Scrollshift",
    "{2}{W}",
    "Instant",
    "Exile up to one target artifact, creature, or enchantment you control, then return it to the battlefield under its owner's control.",
    "Draw a card."
  ]

def sculptedPerfection : CardDef :=
  fromOracle [
    "Sculpted Perfection",
    "{2}{W}{B}",
    "Enchantment",
    "When this enchantment enters, incubate 2. (Create an Incubator token with two +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)",
    "Phyrexians you control get +1/+1."
  ]

def sealFromExistence : CardDef :=
  fromOracle [
    "Seal from Existence",
    "{1}{W}{W}",
    "Enchantment",
    "Ward {3} (Whenever this enchantment becomes the target of a spell or ability an opponent controls, counter it unless that player pays {3}.)",
    "When this enchantment enters, exile target nonland permanent an opponent controls until this enchantment leaves the battlefield."
  ]

def searingBarb : CardDef :=
  fromOracle [
    "Searing Barb",
    "{2}{R}",
    "Sorcery",
    "Searing Barb deals 2 damage to any target. If it's a creature, it can't block this turn. Incubate 1. (Create an Incubator token with a +1/+1 counter on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def seeDouble : CardDef :=
  fromOracle [
    "See Double",
    "{2}{U}{U}",
    "Instant",
    "This spell can't be copied.",
    "Choose one. If an opponent has eight or more cards in their graveyard, you may choose both instead.",
    "• Copy target spell. You may choose new targets for the copy. (A copy of a permanent spell becomes a token.)",
    "• Create a token that's a copy of target creature."
  ]

def seedOfHope : CardDef :=
  fromOracle [
    "Seed of Hope",
    "{G}",
    "Instant",
    "Mill two cards. You may put a permanent card from among the milled cards into your hand. You gain 2 life. (To mill two cards, put the top two cards of your library into your graveyard.)"
  ]

def seedpodCaretaker : CardDef :=
  fromOracle [
    "Seedpod Caretaker",
    "{2}{W}",
    "Creature — Phyrexian Cleric",
    "2/2",
    "When this creature enters, choose one —",
    "• Put a +1/+1 counter on target artifact or creature you control.",
    "• Transform target Incubator token you control."
  ]

def seerOfStolenSight : CardDef :=
  fromOracle [
    "Seer of Stolen Sight",
    "{2}{B}",
    "Creature — Phyrexian Warlock",
    "2/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever one or more artifacts and/or creatures you control are put into a graveyard from the battlefield, surveil 1. (Look at the top card of your library. You may put that card into your graveyard.)"
  ]

def seraphOfNewCapenna : CardDef :=
  fromOracle [
    "Seraph of New Capenna",
    "{2}{W}",
    "Creature — Angel Soldier",
    "2/2",
    "Flying",
    "{4}{B/P}: Transform this creature. Activate only as a sorcery. ({B/P} can be paid with either {B} or 2 life.)",
    "//",
    "Seraph of New Phyrexia",
    "Creature — Phyrexian Angel",
    "3/3",
    "Color indicator: White, Black",
    "Flying",
    "Whenever this creature attacks, you may sacrifice another creature or artifact. If you do, this creature gets +2/+1 until end of turn."
  ]

def serpentBladeAssailant : CardDef :=
  fromOracle [
    "Serpent-Blade Assailant",
    "{2}{G}",
    "Creature — Elf Warrior",
    "2/1",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "Deathtouch"
  ]

def shatterTheSource : CardDef :=
  fromOracle [
    "Shatter the Source",
    "{5}{R}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Choose one —",
    "• Shatter the Source deals 6 damage to target creature, planeswalker, or battle.",
    "• Destroy target artifact."
  ]

def sheoldred : CardDef :=
  fromOracle [
    "Sheoldred",
    "{3}{B}{B}",
    "Legendary Creature — Phyrexian Praetor",
    "4/5",
    "Menace",
    "When Sheoldred enters, each opponent sacrifices a nontoken creature or planeswalker of their choice.",
    "{4}{B}: Exile Sheoldred, then return it to the battlefield transformed under its owner's control. Activate only as a sorcery and only if an opponent has eight or more cards in their graveyard.",
    "//",
    "The True Scriptures",
    "Enchantment — Saga",
    "Color indicator: Black",
    "(As this Saga enters and after your draw step, add a lore counter.)",
    "I — For each opponent, destroy up to one target creature or planeswalker that player controls.",
    "II — Each opponent discards three cards, then mills three cards.",
    "III — Put all creature cards from all graveyards onto the battlefield under your control. Exile this Saga, then return it to the battlefield (front face up)."
  ]

def shivanBranchBurner : CardDef :=
  fromOracle [
    "Shivan Branch-Burner",
    "{5}{R}{R}",
    "Creature — Dragon",
    "4/4",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Flying, haste"
  ]

def sigiledSentinel : CardDef :=
  fromOracle [
    "Sigiled Sentinel",
    "{2}{W}",
    "Creature — Human Knight",
    "2/2",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "Vigilance"
  ]

def skitteringSurveyor : CardDef :=
  fromOracle [
    "Skittering Surveyor",
    "{3}",
    "Artifact Creature — Construct",
    "1/2",
    "When this creature enters, you may search your library for a basic land card, reveal it, put it into your hand, then shuffle."
  ]

def skyclaveAerialist : CardDef :=
  fromOracle [
    "Skyclave Aerialist",
    "{1}{U}",
    "Creature — Merfolk Scout",
    "2/1",
    "Flying",
    "{4}{G/P}: Transform this creature. Activate only as a sorcery. ({G/P} can be paid with either {G} or 2 life.)",
    "//",
    "Skyclave Invader",
    "Creature — Phyrexian Merfolk Scout",
    "2/4",
    "Color indicator: Blue, Green",
    "Flying",
    "When this creature transforms into Skyclave Invader, look at the top card of your library. If it's a land card, you may put it onto the battlefield. If you don't put the card onto the battlefield, put it into your hand."
  ]

def stasisField : CardDef :=
  fromOracle [
    "Stasis Field",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has base power and toughness 0/2, has defender, and loses all other abilities."
  ]

def stokeTheFlames : CardDef :=
  fromOracle [
    "Stoke the Flames",
    "{2}{R}{R}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Stoke the Flames deals 4 damage to any target."
  ]

def stormTheSeedcore : CardDef :=
  fromOracle [
    "Storm the Seedcore",
    "{2}{G}{G}",
    "Sorcery",
    "Distribute four +1/+1 counters among up to four target creatures you control. Creatures you control gain vigilance and trample until end of turn."
  ]

def stormclawRager : CardDef :=
  fromOracle [
    "Stormclaw Rager",
    "{1}{B}{R}",
    "Creature — Ogre Warrior",
    "2/2",
    "{1}, Sacrifice another creature or artifact: Put a +1/+1 counter on this creature and draw a card. Activate only as a sorcery."
  ]

def streetwiseNegotiator : CardDef :=
  fromOracle [
    "Streetwise Negotiator",
    "{1}{G}",
    "Creature — Cat Citizen",
    "0/2",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "This creature assigns combat damage equal to its toughness rather than its power."
  ]

def sunBlessedGuardian : CardDef :=
  fromOracle [
    "Sun-Blessed Guardian",
    "{1}{W}",
    "Creature — Human Cleric",
    "2/2",
    "{5}{R/P}: Transform this creature. Activate only as a sorcery. ({R/P} can be paid with either {R} or 2 life.)",
    "//",
    "Furnace-Blessed Conqueror",
    "Creature — Phyrexian Cleric",
    "3/3",
    "Color indicator: White, Red",
    "Whenever this creature attacks, create a tapped and attacking token that's a copy of it. Put a +1/+1 counter on that token for each +1/+1 counter on this creature. Sacrifice that token at the beginning of the next end step."
  ]

def sunderTheGateway : CardDef :=
  fromOracle [
    "Sunder the Gateway",
    "{1}{W}",
    "Sorcery",
    "Choose one —",
    "• Destroy target nontoken artifact or enchantment an opponent controls. Incubate 2. (Create an Incubator token with two +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)",
    "• Incubate 2, then transform an Incubator token you control."
  ]

def surgeOfSalvation : CardDef :=
  fromOracle [
    "Surge of Salvation",
    "{W}",
    "Instant",
    "You and permanents you control gain hexproof until end of turn. Prevent all damage that black and/or red sources would deal to creatures you control this turn."
  ]

def swordOfOnceAndFuture : CardDef :=
  fromOracle [
    "Sword of Once and Future",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2 and has protection from blue and from black.",
    "Whenever equipped creature deals combat damage to a player, surveil 2. Then you may cast an instant or sorcery spell with mana value 2 or less from your graveyard without paying its mana cost. If that spell would be put into your graveyard, exile it instead.",
    "Equip {2}"
  ]

def swordswornCavalier : CardDef :=
  fromOracle [
    "Swordsworn Cavalier",
    "{1}{W}",
    "Creature — Human Knight",
    "3/1",
    "This creature has first strike as long as another Knight entered the battlefield under your control this turn."
  ]

def tandemTakedown : CardDef :=
  fromOracle [
    "Tandem Takedown",
    "{1}{G}{G}",
    "Instant",
    "Up to two target creatures you control each get +1/+0 until end of turn. They each deal damage equal to their power to another target creature, planeswalker, or battle."
  ]

def tangledSkyline : CardDef :=
  fromOracle [
    "Tangled Skyline",
    "{4}{G}",
    "Enchantment",
    "When this enchantment enters, you gain 5 life and incubate 5. (Create an Incubator token with five +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)",
    "Phyrexians you control have reach."
  ]

def tarkirDuneshaper : CardDef :=
  fromOracle [
    "Tarkir Duneshaper",
    "{W}",
    "Creature — Dog Warrior",
    "1/2",
    "{4}{G/P}: Transform this creature. Activate only as a sorcery. ({G/P} can be paid with either {G} or 2 life.)",
    "//",
    "Burnished Dunestomper",
    "Creature — Phyrexian Dog Warrior",
    "4/3",
    "Color indicator: White, Green",
    "Trample"
  ]

def tenuredOilcaster : CardDef :=
  fromOracle [
    "Tenured Oilcaster",
    "{3}{B}",
    "Creature — Phyrexian Wizard",
    "2/4",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "This creature gets +3/+0 as long as an opponent has eight or more cards in their graveyard.",
    "Whenever this creature attacks or blocks, each player mills a card."
  ]

def terrorOfTowashi : CardDef :=
  fromOracle [
    "Terror of Towashi",
    "{2}{B}{B}",
    "Creature — Phyrexian Ogre",
    "4/3",
    "Deathtouch",
    "Whenever this creature attacks, you may pay {3}{B}. When you do, return target creature card from your graveyard to the battlefield. It's a Phyrexian in addition to its other types."
  ]

def thaliaAndTheGitrogMonster : CardDef :=
  fromOracle [
    "Thalia and The Gitrog Monster",
    "{1}{W}{B}{G}",
    "Legendary Creature — Human Frog Horror",
    "4/4",
    "First strike, deathtouch",
    "You may play an additional land on each of your turns.",
    "Creatures and nonbasic lands your opponents control enter tapped.",
    "Whenever Thalia and The Gitrog Monster attacks, sacrifice a creature or land, then draw a card."
  ]

def thrashingFrontliner : CardDef :=
  fromOracle [
    "Thrashing Frontliner",
    "{1}{R}",
    "Creature — Phyrexian Lizard",
    "2/2",
    "Trample",
    "Whenever this creature attacks a battle, it gets +1/+1 until end of turn."
  ]

def thunderheadSquadron : CardDef :=
  fromOracle [
    "Thunderhead Squadron",
    "{5}{U}",
    "Creature — Human Knight",
    "3/4",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Flying"
  ]

def tidalTerror : CardDef :=
  fromOracle [
    "Tidal Terror",
    "{4}{U}{U}",
    "Creature — Octopus",
    "5/6",
    "Whenever this creature attacks, you may tap two other untapped creatures you control. If you do, this creature can't be blocked this turn.",
    "Islandcycling {2} ({2}, Discard this card: Search your library for an Island card, reveal it, put it into your hand, then shuffle.)"
  ]

def tillerOfFlesh : CardDef :=
  fromOracle [
    "Tiller of Flesh",
    "{3}{W}",
    "Creature — Phyrexian Knight",
    "2/4",
    "Whenever you cast a spell that targets one or more permanents, incubate 2. (Create an Incubator token with two +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def timberlandAncient : CardDef :=
  fromOracle [
    "Timberland Ancient",
    "{4}{G}{G}",
    "Creature — Treefolk",
    "6/5",
    "Reach, trample",
    "Forestcycling {2} ({2}, Discard this card: Search your library for a Forest card, reveal it, put it into your hand, then shuffle.)"
  ]

def trailblazingHistorian : CardDef :=
  fromOracle [
    "Trailblazing Historian",
    "{1}{R}",
    "Creature — Human Shaman",
    "1/3",
    "Haste",
    "{T}: Another target creature gains haste until end of turn."
  ]

def transcendentMessage : CardDef :=
  fromOracle [
    "Transcendent Message",
    "{X}{U}{U}{U}{U}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Draw X cards."
  ]

def traumaticRevelation : CardDef :=
  fromOracle [
    "Traumatic Revelation",
    "{1}{B}",
    "Sorcery",
    "Target opponent reveals their hand. You may choose a creature or battle card from it. If you do, that player discards that card. If you don't, incubate 3. (Create an Incubator token with three +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def tributeToTheWorldTree : CardDef :=
  fromOracle [
    "Tribute to the World Tree",
    "{G}{G}{G}",
    "Enchantment",
    "Whenever a creature you control enters, draw a card if its power is 3 or greater. Otherwise, put two +1/+1 counters on it."
  ]

def unsealTheNecropolis : CardDef :=
  fromOracle [
    "Unseal the Necropolis",
    "{2}{B}",
    "Instant",
    "Each player mills three cards. Then you return up to two creature cards from your graveyard to your hand. (To mill three cards, a player puts the top three cards of their library into their graveyard.)"
  ]

def urabrask : CardDef :=
  fromOracle [
    "Urabrask",
    "{2}{R}{R}",
    "Legendary Creature — Phyrexian Praetor",
    "4/4",
    "First strike",
    "Whenever you cast an instant or sorcery spell, Urabrask deals 1 damage to target opponent. Add {R}.",
    "{R}: Exile Urabrask, then return it to the battlefield transformed under its owner's control. Activate only as a sorcery and only if you've cast three or more instant and/or sorcery spells this turn.",
    "//",
    "The Great Work",
    "Enchantment — Saga",
    "Color indicator: Red",
    "(As this Saga enters and after your draw step, add a lore counter.)",
    "I — This Saga deals 3 damage to target opponent and each creature they control.",
    "II — Create three Treasure tokens.",
    "III — Until end of turn, you may cast instant and sorcery spells from any graveyard. If a spell cast this way would be put into a graveyard, exile it instead. Exile this Saga, then return it to the battlefield (front face up)."
  ]

def urnOfGodfire : CardDef :=
  fromOracle [
    "Urn of Godfire",
    "{1}",
    "Artifact",
    "{2}: Add one mana of any color.",
    "{6}, {T}, Sacrifice this artifact: Destroy target creature or enchantment."
  ]

def vanquishTheWeak : CardDef :=
  fromOracle [
    "Vanquish the Weak",
    "{2}{B}",
    "Instant",
    "Destroy target creature with power 3 or less."
  ]

def vengeantEarth : CardDef :=
  fromOracle [
    "Vengeant Earth",
    "{1}{G}",
    "Instant",
    "Target creature or land you control becomes a 4/4 Elemental creature with haste in addition to its other types until end of turn. It must be blocked this turn if able."
  ]

def volcanicSpite : CardDef :=
  fromOracle [
    "Volcanic Spite",
    "{1}{R}",
    "Instant",
    "Volcanic Spite deals 3 damage to target creature, planeswalker, or battle. You may put a card from your hand on the bottom of your library. If you do, draw a card."
  ]

def voldarenThrillseeker : CardDef :=
  fromOracle [
    "Voldaren Thrillseeker",
    "{2}{R}",
    "Creature — Vampire Warrior",
    "1/1",
    "Backup 2 (When this creature enters, put two +1/+1 counters on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "{1}, Sacrifice this creature: It deals damage equal to its power to any target."
  ]

def vorinclex : CardDef :=
  fromOracle [
    "Vorinclex",
    "{3}{G}{G}",
    "Legendary Creature — Phyrexian Praetor",
    "6/6",
    "Reach, trample",
    "When Vorinclex enters, search your library for up to two Forest cards, reveal them, put them into your hand, then shuffle.",
    "{6}{G}{G}: Exile Vorinclex, then return it to the battlefield transformed under its owner's control. Activate only as a sorcery.",
    "//",
    "The Grand Evolution",
    "Enchantment — Saga",
    "Color indicator: Green",
    "(As this Saga enters and after your draw step, add a lore counter.)",
    "I — Mill ten cards. Put up to two creature cards from among the milled cards onto the battlefield.",
    "II — Distribute seven +1/+1 counters among any number of target creatures you control.",
    "III — Until end of turn, creatures you control gain \"{1}: This creature fights target creature you don't control.\" Exile this Saga, then return it to the battlefield (front face up)."
  ]

def warHistorian : CardDef :=
  fromOracle [
    "War Historian",
    "{2}{G}",
    "Creature — Human Monk",
    "3/3",
    "Reach",
    "This creature has indestructible as long as it attacked a battle this turn."
  ]

def warTrainedSlasher : CardDef :=
  fromOracle [
    "War-Trained Slasher",
    "{3}{R}",
    "Creature — Wolverine Dinosaur",
    "4/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever this creature attacks a battle, double its power until end of turn."
  ]

def wickedSlumber : CardDef :=
  fromOracle [
    "Wicked Slumber",
    "{3}{U}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Tap up to two target creatures. Put a stun counter on either of them. Then put a stun counter on either of them. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def wildwoodEscort : CardDef :=
  fromOracle [
    "Wildwood Escort",
    "{4}{G}",
    "Creature — Elf Warrior",
    "3/3",
    "When this creature enters, return target creature or battle card from your graveyard to your hand.",
    "If this creature would die, exile it instead."
  ]

def wrennAndRealmbreaker : CardDef :=
  fromOracle [
    "Wrenn and Realmbreaker",
    "{1}{G}{G}",
    "Legendary Planeswalker — Wrenn",
    "Loyalty: 4",
    "Lands you control have \"{T}: Add one mana of any color.\"",
    "+1: Up to one target land you control becomes a 3/3 Elemental creature with vigilance, hexproof, and haste until your next turn. It's still a land.",
    "−2: Mill three cards. You may put a permanent card from among the milled cards into your hand.",
    "−7: You get an emblem with \"You may play lands and cast permanent spells from your graveyard.\""
  ]

def wrennsResolve : CardDef :=
  fromOracle [
    "Wrenn's Resolve",
    "{1}{R}",
    "Sorcery",
    "Exile the top two cards of your library. Until the end of your next turn, you may play those cards."
  ]

def xerexStrobeKnight : CardDef :=
  fromOracle [
    "Xerex Strobe-Knight",
    "{2}{U}",
    "Creature — Human Knight",
    "2/2",
    "Flying, vigilance",
    "{T}: Create a 2/2 white and blue Knight creature token with vigilance. Activate only if you've cast two or more spells this turn."
  ]

def yargleAndMultani : CardDef :=
  fromOracle [
    "Yargle and Multani",
    "{3}{B}{B}{G}",
    "Legendary Creature — Frog Spirit Elemental",
    "18/6"
  ]

def zephyrSinger : CardDef :=
  fromOracle [
    "Zephyr Singer",
    "{2}{U}{U}",
    "Creature — Siren Pirate",
    "3/4",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Flying, vigilance",
    "When this creature enters, put a flying counter on each creature that convoked it."
  ]

def zephyrWinder : CardDef :=
  fromOracle [
    "Zephyr Winder",
    "{1}{U}",
    "Creature — Elemental",
    "2/1",
    "Flying",
    "Whenever this creature deals combat damage to a player, untap up to one target creature."
  ]

def zhalfirinLancer : CardDef :=
  fromOracle [
    "Zhalfirin Lancer",
    "{2}{W}",
    "Creature — Human Knight",
    "3/3",
    "Whenever another Knight you control enters, this creature gets +1/+1 and gains vigilance until end of turn."
  ]

def zhalfirinShapecraft : CardDef :=
  fromOracle [
    "Zhalfirin Shapecraft",
    "{1}{U}",
    "Instant",
    "Target creature has base power and toughness 4/3 until end of turn.",
    "Draw a card."
  ]

def zimoneAndDina : CardDef :=
  fromOracle [
    "Zimone and Dina",
    "{B}{G}{U}",
    "Legendary Creature — Human Dryad",
    "3/4",
    "Whenever you draw your second card each turn, target opponent loses 2 life and you gain 2 life.",
    "{T}, Sacrifice another creature: Draw a card. You may put a land card from your hand onto the battlefield tapped. If you control eight or more lands, repeat this process once."
  ]

def zurgoAndOjutai : CardDef :=
  fromOracle [
    "Zurgo and Ojutai",
    "{2}{U}{R}{W}",
    "Legendary Creature — Orc Dragon",
    "4/4",
    "Flying, haste",
    "Zurgo and Ojutai has hexproof as long as it entered this turn.",
    "Whenever one or more Dragons you control deal combat damage to a player or battle, look at the top three cards of your library. Put one of them into your hand and the rest on the bottom of your library in any order. You may return one of those Dragons to its owner's hand."
  ]

/-- Every unique playable card in *March of the Machine* (MOM). -/
@[irreducible, noinline] def marchOfTheMachineCards : Array CardDef := #[
  aerialBoost,
  aetherbladeAgent,
  akkiScrapchomper,
  alabasterHostIntercessor,
  alabasterHostSanctifier,
  ancientImperiosaur,
  angelicIntervention,
  arachnoidAdaptation,
  archangelElspeth,
  archpriestOfShadows,
  artisticRefusal,
  assimilateEssence,
  astralWingspan,
  atraxasFall,
  attentiveSkywarden,
  axgardArtisan,
  ayaraWidowOfTheRealm,
  baralAndKariZev,
  beamtownBeatstick,
  bladedBattleFan,
  blightedBurgeoning,
  blightreaperThallid,
  bloatedProcessor,
  bloodfeatherPhoenix,
  bloodfellCaves,
  blossomingSands,
  bolaSlinger,
  bondedHerdbeast,
  boonBringerValkyrie,
  borborygmosAndFblthp,
  botanicalBrawler,
  breachTheMultiverse,
  burningSunsFury,
  captiveWeird,
  chandraHopesBeacon,
  changeTheEquation,
  chompingKavu,
  chromeHostSeedshark,
  cityOnFire,
  collectiveNightmare,
  comingInHot,
  compleatedHuntmaster,
  completeTheCircuit,
  consumingAetherborn,
  converterBeast,
  copperHostCrusher,
  corruptedConviction,
  corruptionOfTowashi,
  cosmicHunger,
  cragsmasherYeti,
  crystalCarapace,
  cutShort,
  deadlyDerision,
  deeprootWayfinder,
  dismalBackwater,
  disturbingConversion,
  djeruAndHazoret,
  doomskarWarrior,
  dranaAndLinvala,
  dregRecycler,
  duskLegionDuelist,
  eleshNorn,
  elspethsSmite,
  elvishVatkeeper,
  enduringBondwarden,
  epharasDispersal,
  errantAndGiada,
  essenceOfOrthodoxy,
  etaliPrimalConqueror,
  etchedFamiliar,
  etchedHostDoombringer,
  expeditionLookout,
  eyesOfGitaxias,
  faerieMastermind,
  failedConversion,
  fairgroundsTrumpeter,
  fearlessSkald,
  fertilidsFavor,
  finalFlourish,
  flittingGuerrilla,
  flywheelRacer,
  realityFractureForest,
  furnaceGremlin,
  furnaceHostCharger,
  furnaceReins,
  furtiveAnalyst,
  ghaltaAndMavren,
  giftOfCompleation,
  glissaHeraldOfPredation,
  glisteningDawn,
  glisteningDeluge,
  gloomfangMauler,
  gnottvoldHermit,
  goldenScaleAeronaut,
  graftedButcher,
  guardianOfGhirapur,
  haloForager,
  haloHopper,
  haloChargedSkaab,
  hangarScrounger,
  harriedArtisan,
  heliodTheRadiantDawn,
  herbologyInstructor,
  hidetsuguAndKairi,
  hoardingBroodlord,
  ichorDrinker,
  ichorShade,
  infectedDefector,
  ingaAndEsika,
  injectorCrocodile,
  inspiredCharge,
  interdisciplinaryMascot,
  intoTheFire,
  invasionOfAlara,
  invasionOfAmonkhet,
  invasionOfArcavios,
  invasionOfAzgol,
  invasionOfBelenon,
  invasionOfDominaria,
  invasionOfEldraine,
  invasionOfErgamon,
  invasionOfFiora,
  invasionOfGobakhan,
  invasionOfIkoria,
  invasionOfInnistrad,
  invasionOfIxalan,
  invasionOfKaladesh,
  invasionOfKaldheim,
  invasionOfKamigawa,
  invasionOfKarsus,
  invasionOfKylem,
  invasionOfLorwyn,
  invasionOfMercadia,
  invasionOfMoag,
  invasionOfMuraganda,
  invasionOfNewCapenna,
  invasionOfNewPhyrexia,
  invasionOfPyrulea,
  invasionOfRavnica,
  invasionOfRegatha,
  invasionOfSegovia,
  invasionOfShandalar,
  invasionOfTarkir,
  invasionOfTheros,
  invasionOfTolvada,
  invasionOfUlgrotha,
  invasionOfVryn,
  invasionOfXerex,
  invasionOfZendikar,
  iridescentBlademaster,
  realityFractureIsland,
  jinGitaxias,
  joyfulStormsculptor,
  jungleHollow,
  kamiOfWhisperedHopes,
  karsusDepthguard,
  khenraSpellspear,
  kitesail,
  kithkinBillyrider,
  knightOfTheNewCoalition,
  knightErrantOfEos,
  koglaAndYidaro,
  korHalberd,
  kroxaAndKunoros,
  lithomanticBarrage,
  maraudingDreadship,
  marshalOfZhalfir,
  meetingOfMinds,
  mercilessRepurposing,
  mirranBanesplitter,
  mirrodinAvenged,
  mirrorShieldHoplite,
  momentOfTruth,
  monasteryMentor,
  realityFractureMountain,
  mutagenConnoisseur,
  nahirisWarcrafting,
  negate,
  nezumiFreewheeler,
  nezumiInformant,
  nornsInquisitor,
  oculusWhelp,
  omenHawker,
  omnathLocusOfAll,
  onakkeJavelineer,
  oracleOfTragedy,
  orderOfTheMirror,
  orthionHeroOfLavabrink,
  overgrownPest,
  ozolithTheShatteredSpire,
  phyrexianArchivist,
  phyrexianAwakening,
  phyrexianCensor,
  phyrexianGargantua,
  phyrexianPegasus,
  pileOn,
  placidRottentail,
  realityFracturePlains,
  polukranosReborn,
  portentTracker,
  preeningChampion,
  progenitorExarch,
  protocolKnight,
  pyreticPrankster,
  quintoriusLoremaster,
  ralsReinforcements,
  ramosianGreatsword,
  rampagingGeoderm,
  rampagingRaptor,
  rankleAndTorbran,
  ravenousSailback,
  realmbreakersGrasp,
  realmbreakerTheInvasionTree,
  redcapHeelslasher,
  refereeSquad,
  renderInert,
  ronaHeraldOfInvasion,
  ruggedHighlands,
  ruinsRecluse,
  saibaCryptomancer,
  sandstalkerMoloch,
  scornBladeBerserker,
  scouredBarrens,
  scrappyBruiser,
  scrollshift,
  sculptedPerfection,
  sealFromExistence,
  searingBarb,
  seeDouble,
  seedOfHope,
  seedpodCaretaker,
  seerOfStolenSight,
  seraphOfNewCapenna,
  serpentBladeAssailant,
  shatterTheSource,
  sheoldred,
  shivanBranchBurner,
  sigiledSentinel,
  skitteringSurveyor,
  skyclaveAerialist,
  stasisField,
  stokeTheFlames,
  stormTheSeedcore,
  stormclawRager,
  streetwiseNegotiator,
  sunBlessedGuardian,
  sunderTheGateway,
  sunfall,
  surgeOfSalvation,
  surrakAndGoreclaw,
  realityFractureSwamp,
  swiftwaterCliffs,
  swordOfOnceAndFuture,
  swordswornCavalier,
  tandemTakedown,
  tangledSkyline,
  tarkirDuneshaper,
  temporalCleansing,
  tenuredOilcaster,
  terrorOfTowashi,
  thaliaAndTheGitrogMonster,
  thornwoodFalls,
  thrashingFrontliner,
  thunderheadSquadron,
  tidalTerror,
  tillerOfFlesh,
  timberlandAncient,
  trailblazingHistorian,
  tranquilCove,
  transcendentMessage,
  traumaticRevelation,
  tributeToTheWorldTree,
  unsealTheNecropolis,
  urabrask,
  urnOfGodfire,
  vanquishTheWeak,
  vengeantEarth,
  volcanicSpite,
  voldarenThrillseeker,
  vorinclex,
  warHistorian,
  warTrainedSlasher,
  waryThespian,
  wickedSlumber,
  wildwoodEscort,
  windScarredCrag,
  wrennAndRealmbreaker,
  wrennsResolve,
  xerexStrobeKnight,
  yargleAndMultani,
  zephyrSinger,
  zephyrWinder,
  zhalfirinLancer,
  zhalfirinShapecraft,
  zimoneAndDina,
  zurgoAndOjutai
]

end Mtg.Engine.Catalog
