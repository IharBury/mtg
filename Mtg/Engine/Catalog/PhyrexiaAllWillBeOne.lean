import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Catalog.WildsOfEldraine

/-!
# Phyrexia: All Will Be One catalog

Oracle characteristics for every unique playable card in *Phyrexia: All Will Be
One* (ONE). Each new card is defined by its official Gatherer Oracle text, and
every rules line is modeled: no card keeps a line as printed text. Reprints
already defined in earlier catalog modules are reused directly.

Source: Gatherer set `ONE` (https://gatherer.wizards.com/sets/ONE; 390 English
entries across collector numbers 1–415 deduplicating to 271 unique playable
Oracle cards: 229 new cards plus 42 reprints, including the 5 Jumpstart-only
rares 404–408 and 5 basic lands). When Scryfall does not match Gatherer,
Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def adaptiveSporesinger : CardDef :=
  fromOracle [
    "Adaptive Sporesinger",
    "{2}{G}",
    "Creature — Phyrexian Druid",
    "2/2",
    "Vigilance",
    "When this creature enters, choose one —",
    "• Target creature gets +2/+2 and gains vigilance until end of turn.",
    "• Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def againstAllOdds : CardDef :=
  fromOracle [
    "Against All Odds",
    "{3}{W}",
    "Sorcery",
    "Choose one or both —",
    "• Exile target artifact or creature you control, then return it to the battlefield under its owner's control.",
    "• Return target artifact or creature card with mana value 3 or less from your graveyard to the battlefield."
  ]

def ambulatoryEdifice : CardDef :=
  fromOracle [
    "Ambulatory Edifice",
    "{2}{B}",
    "Artifact Creature — Phyrexian Construct",
    "3/2",
    "When this creature enters, you may pay 2 life. When you do, target creature gets -1/-1 until end of turn."
  ]

def annexSentry : CardDef :=
  fromOracle [
    "Annex Sentry",
    "{2}{W}",
    "Artifact Creature — Phyrexian Cleric",
    "1/4",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "When this creature enters, exile target artifact or creature an opponent controls with mana value 3 or less until this creature leaves the battlefield."
  ]

def annihilatingGlare : CardDef :=
  fromOracle [
    "Annihilating Glare",
    "{B}",
    "Sorcery",
    "As an additional cost to cast this spell, pay {4} or sacrifice an artifact or creature.",
    "Destroy target creature or planeswalker."
  ]

def anointWithAffliction : CardDef :=
  fromOracle [
    "Anoint with Affliction",
    "{1}{B}",
    "Instant",
    "Exile target creature if it has mana value 3 or less.",
    "Corrupted — Exile that creature instead if its controller has three or more poison counters."
  ]

def apostleOfInvasion : CardDef :=
  fromOracle [
    "Apostle of Invasion",
    "{4}{W}{W}",
    "Creature — Phyrexian Angel",
    "4/4",
    "Flying",
    "Corrupted — As long as an opponent has three or more poison counters, this creature has double strike."
  ]

def archfiendOfTheDross : CardDef :=
  fromOracle [
    "Archfiend of the Dross",
    "{2}{B}{B}",
    "Creature — Phyrexian Demon",
    "6/6",
    "Flying",
    "This creature enters with four oil counters on it.",
    "At the beginning of your upkeep, remove an oil counter from this creature. Then if it has no oil counters on it, you lose the game.",
    "Whenever a creature an opponent controls dies, its controller loses 2 life."
  ]

def argentumMasticore : CardDef :=
  fromOracle [
    "Argentum Masticore",
    "{5}",
    "Artifact Creature — Phyrexian Masticore",
    "5/5",
    "First strike, protection from multicolored",
    "At the beginning of your upkeep, sacrifice this creature unless you discard a card. When you discard a card this way, destroy target nonland permanent an opponent controls with mana value less than or equal to the mana value of the discarded card."
  ]

def armoredScrapgorger : CardDef :=
  fromOracle [
    "Armored Scrapgorger",
    "{1}{G}",
    "Creature — Phyrexian Beast",
    "0/3",
    "This creature gets +3/+0 as long as it has three or more oil counters on it.",
    "{T}: Add one mana of any color.",
    "Whenever this creature becomes tapped, exile target card from a graveyard and put an oil counter on this creature."
  ]

def aspirantsAscent : CardDef :=
  fromOracle [
    "Aspirant's Ascent",
    "{U}",
    "Instant",
    "Until end of turn, target creature gets +1/+3 and gains flying and toxic 1. (Players dealt combat damage by that creature also get a poison counter.)"
  ]

def atmosphereSurgeon : CardDef :=
  fromOracle [
    "Atmosphere Surgeon",
    "{1}{U}",
    "Creature — Phyrexian Wizard",
    "2/1",
    "Whenever you cast a noncreature spell, put an oil counter on this creature.",
    "Remove an oil counter from this creature: Target creature gains flying until end of turn. Activate only as a sorcery."
  ]

def atraxasSkitterfang : CardDef :=
  fromOracle [
    "Atraxa's Skitterfang",
    "{3}",
    "Artifact Creature — Phyrexian Insect",
    "2/2",
    "This creature enters with three oil counters on it.",
    "At the beginning of combat on your turn, you may remove an oil counter from this creature. When you do, target creature you control gains your choice of flying, vigilance, deathtouch, or lifelink until end of turn."
  ]

def awakenTheSleeper : CardDef :=
  fromOracle [
    "Awaken the Sleeper",
    "{3}{R}",
    "Sorcery",
    "Gain control of target creature until end of turn. Untap that creature. It gains haste until end of turn. If it's equipped, you may destroy all Equipment attached to that creature."
  ]

def axiomEngraver : CardDef :=
  fromOracle [
    "Axiom Engraver",
    "{1}{R}",
    "Creature — Phyrexian Wizard",
    "1/3",
    "This creature enters with two oil counters on it.",
    "{T}, Remove an oil counter from this creature, Discard a card: Draw a card."
  ]

def barbedBatterfist : CardDef :=
  fromOracle [
    "Barbed Batterfist",
    "{1}{R}",
    "Artifact — Equipment",
    "For Mirrodin! (When this Equipment enters, create a 2/2 red Rebel creature token, then attach this to it.)",
    "Equipped creature gets +1/-1.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def basilicaShepherd : CardDef :=
  fromOracle [
    "Basilica Shepherd",
    "{3}{W}{W}",
    "Creature — Phyrexian Angel",
    "3/3",
    "Flying",
    "When this creature enters, create two 1/1 colorless Phyrexian Mite artifact creature tokens with toxic 1 and \"This token can't block.\" (Players dealt combat damage by them also get a poison counter.)"
  ]

def basilicaSkullbomb : CardDef :=
  fromOracle [
    "Basilica Skullbomb",
    "{1}",
    "Artifact",
    "{1}, Sacrifice this artifact: Draw a card.",
    "{2}{W}, Sacrifice this artifact: Target creature you control gets +2/+2 and gains flying until end of turn. Draw a card. Activate only as a sorcery."
  ]

def biliousSkulldweller : CardDef :=
  fromOracle [
    "Bilious Skulldweller",
    "{B}",
    "Creature — Phyrexian Insect",
    "1/1",
    "Deathtouch",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)"
  ]

def blackSunsTwilight : CardDef :=
  fromOracle [
    "Black Sun's Twilight",
    "{X}{B}",
    "Instant",
    "Up to one target creature gets -X/-X until end of turn. If X is 5 or more, return a creature card with mana value X or less from your graveyard to the battlefield tapped."
  ]

def bladeOfSharedSouls : CardDef :=
  fromOracle [
    "Blade of Shared Souls",
    "{2}{U}",
    "Artifact — Equipment",
    "For Mirrodin! (When this Equipment enters, create a 2/2 red Rebel creature token, then attach this to it.)",
    "Whenever this Equipment becomes attached to a creature, for as long as this Equipment remains attached to it, you may have that creature become a copy of another target creature you control.",
    "Equip {2}"
  ]

def bladedAmbassador : CardDef :=
  fromOracle [
    "Bladed Ambassador",
    "{1}{W}",
    "Creature — Phyrexian Soldier",
    "3/1",
    "This creature enters with an oil counter on it.",
    "{1}, Remove an oil counter from this creature: This creature gains indestructible until end of turn."
  ]

def bladegraftAspirant : CardDef :=
  fromOracle [
    "Bladegraft Aspirant",
    "{2}{R}",
    "Creature — Phyrexian Warrior",
    "2/3",
    "Menace",
    "Equipment spells you cast cost {1} less to cast.",
    "Activated abilities of Equipment you control that target this creature cost {1} less to activate."
  ]

def bladeholdWarWhip : CardDef :=
  fromOracle [
    "Bladehold War-Whip",
    "{1}{R}{W}",
    "Artifact — Equipment",
    "For Mirrodin! (When this Equipment enters, create a 2/2 red Rebel creature token, then attach this to it.)",
    "Equip abilities you activate of other Equipment cost {1} less to activate.",
    "Equipped creature has double strike.",
    "Equip {3}{R}{W}"
  ]

def blightbellyRat : CardDef :=
  fromOracle [
    "Blightbelly Rat",
    "{1}{B}",
    "Creature — Phyrexian Rat",
    "2/2",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "When this creature dies, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def bloatedContaminator : CardDef :=
  fromOracle [
    "Bloated Contaminator",
    "{2}{G}",
    "Creature — Phyrexian Beast",
    "4/4",
    "Trample",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "Whenever this creature deals combat damage to a player, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def blueSunsTwilight : CardDef :=
  fromOracle [
    "Blue Sun's Twilight",
    "{X}{U}{U}",
    "Sorcery",
    "Gain control of target creature with mana value X or less. If X is 5 or more, create a token that's a copy of that creature."
  ]

def bonepickerSkirge : CardDef :=
  fromOracle [
    "Bonepicker Skirge",
    "{2}{B}",
    "Creature — Phyrexian Imp",
    "2/2",
    "Flying",
    "Corrupted — As long as an opponent has three or more poison counters, this creature has deathtouch and lifelink."
  ]

def branchblightStalker : CardDef :=
  fromOracle [
    "Branchblight Stalker",
    "{1}{G}",
    "Creature — Phyrexian Elf Scout",
    "3/1",
    "Toxic 2 (Players dealt combat damage by this creature also get two poison counters.)"
  ]

def bringTheEnding : CardDef :=
  fromOracle [
    "Bring the Ending",
    "{1}{U}",
    "Instant",
    "Counter target spell unless its controller pays {2}.",
    "Corrupted — Counter that spell instead if its controller has three or more poison counters."
  ]

def cacophonyScamp : CardDef :=
  fromOracle [
    "Cacophony Scamp",
    "{R}",
    "Creature — Phyrexian Goblin Warrior",
    "1/1",
    "Whenever this creature deals combat damage to a player, you may sacrifice it. If you do, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)",
    "When this creature dies, it deals damage equal to its power to any target."
  ]

def cankerbloom : CardDef :=
  fromOracle [
    "Cankerbloom",
    "{1}{G}",
    "Creature — Phyrexian Fungus",
    "3/2",
    "{1}, Sacrifice this creature: Choose one —",
    "• Destroy target artifact.",
    "• Destroy target enchantment.",
    "• Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def capriciousHellraiser : CardDef :=
  fromOracle [
    "Capricious Hellraiser",
    "{3}{R}{R}{R}",
    "Creature — Phyrexian Dragon",
    "4/4",
    "This spell costs {3} less to cast if you have nine or more cards in your graveyard.",
    "Flying",
    "When this creature enters, exile three cards at random from your graveyard. Choose a noncreature, nonland card from among them and copy it. You may cast the copy without paying its mana cost."
  ]

def carnivorousCanopy : CardDef :=
  fromOracle [
    "Carnivorous Canopy",
    "{2}{G}",
    "Sorcery",
    "Destroy target artifact, enchantment, or creature with flying. If that permanent's mana value was 3 or less, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def cephalopodSentry : CardDef :=
  fromOracle [
    "Cephalopod Sentry",
    "{2}{W}{U}",
    "Artifact Creature — Phyrexian Squid",
    "*/5",
    "Flying",
    "Cephalopod Sentry's power is equal to the number of artifacts you control."
  ]

def charforger : CardDef :=
  fromOracle [
    "Charforger",
    "{1}{B}{R}",
    "Creature — Phyrexian Beast",
    "2/3",
    "When this creature enters, create a 1/1 red Phyrexian Goblin creature token.",
    "Whenever another creature or artifact you control is put into a graveyard from the battlefield, put an oil counter on this creature.",
    "Remove three oil counters from this creature: Exile the top card of your library. You may play that card this turn."
  ]

def chargeOfTheMites : CardDef :=
  fromOracle [
    "Charge of the Mites",
    "{2}{W}",
    "Instant",
    "Choose one —",
    "• Charge of the Mites deals damage equal to the number of creatures you control to target creature or planeswalker.",
    "• Create two 1/1 colorless Phyrexian Mite artifact creature tokens with toxic 1 and \"This token can't block.\" (Players dealt combat damage by them also get a poison counter.)"
  ]

def chimneyRabble : CardDef :=
  fromOracle [
    "Chimney Rabble",
    "{3}{R}",
    "Creature — Phyrexian Goblin Warrior",
    "3/3",
    "Haste",
    "When this creature enters, create a 1/1 red Phyrexian Goblin creature token."
  ]

def chitteringSkitterling : CardDef :=
  fromOracle [
    "Chittering Skitterling",
    "{2}{B}",
    "Creature — Phyrexian Rat",
    "1/4",
    "Corrupted — Sacrifice an artifact or creature: Draw a card. Activate only if an opponent has three or more poison counters and only once each turn."
  ]

def churningReservoir : CardDef :=
  fromOracle [
    "Churning Reservoir",
    "{R}",
    "Artifact",
    "At the beginning of your upkeep, put an oil counter on another target nontoken artifact or creature you control.",
    "{2}, {T}: Create a 1/1 red Phyrexian Goblin creature token. Activate only if an oil counter was removed from a permanent you controlled this turn or a permanent with an oil counter on it was put into a graveyard this turn."
  ]

def cinderslashRavager : CardDef :=
  fromOracle [
    "Cinderslash Ravager",
    "{4}{R}{G}",
    "Creature — Phyrexian Warrior",
    "5/5",
    "This spell costs {1} less to cast for each permanent you control with oil counters on it.",
    "Vigilance",
    "When this creature enters, it deals 1 damage to each creature your opponents control."
  ]

def compleatDevotion : CardDef :=
  fromOracle [
    "Compleat Devotion",
    "{1}{W}",
    "Instant",
    "Target creature you control gets +2/+2 until end of turn. If that creature has toxic, draw a card."
  ]

def contagiousVorrac : CardDef :=
  fromOracle [
    "Contagious Vorrac",
    "{2}{G}",
    "Creature — Phyrexian Boar Beast",
    "3/3",
    "When this creature enters, look at the top four cards of your library. You may reveal a land card from among them and put it into your hand. Put the rest on the bottom of your library in a random order. If you didn't put a card into your hand this way, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def copperLonglegs : CardDef :=
  fromOracle [
    "Copper Longlegs",
    "{1}{G}",
    "Creature — Phyrexian Spider",
    "1/3",
    "Reach",
    "{1}{G}, Sacrifice this creature: Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def crawlingChorus : CardDef :=
  fromOracle [
    "Crawling Chorus",
    "{W}",
    "Creature — Phyrexian Horror",
    "1/1",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "When this creature dies, create a 1/1 colorless Phyrexian Mite artifact creature token with toxic 1 and \"This token can't block.\""
  ]

def cruelGrimnarch : CardDef :=
  fromOracle [
    "Cruel Grimnarch",
    "{5}{B}",
    "Creature — Phyrexian Cleric",
    "5/5",
    "Deathtouch",
    "When this creature enters, each opponent discards a card. For each opponent who can't, you gain 4 life."
  ]

def cutthroatCenturion : CardDef :=
  fromOracle [
    "Cutthroat Centurion",
    "{2}{B}",
    "Artifact Creature — Phyrexian Warrior",
    "2/2",
    "Sacrifice another artifact or creature: This creature gets +2/+2 until end of turn. Activate only once each turn."
  ]

def distortedCuriosity : CardDef :=
  fromOracle [
    "Distorted Curiosity",
    "{2}{U}",
    "Sorcery",
    "Corrupted — This spell costs {2} less to cast if an opponent has three or more poison counters.",
    "Draw two cards."
  ]

def dragonwingGlider : CardDef :=
  fromOracle [
    "Dragonwing Glider",
    "{3}{R}{R}",
    "Artifact — Equipment",
    "For Mirrodin! (When this Equipment enters, create a 2/2 red Rebel creature token, then attach this to it.)",
    "Equipped creature gets +2/+2 and has flying and haste.",
    "Equip {3}{R}{R}"
  ]

def drossSkullbomb : CardDef :=
  fromOracle [
    "Dross Skullbomb",
    "{1}",
    "Artifact",
    "{1}, Sacrifice this artifact: Draw a card.",
    "{2}{B}, Sacrifice this artifact: Return target creature card from your graveyard to your hand. Draw a card. Activate only as a sorcery."
  ]

def drownInIchor : CardDef :=
  fromOracle [
    "Drown in Ichor",
    "{1}{B}",
    "Sorcery",
    "Target creature gets -4/-4 until end of turn. Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def duelistOfDeepFaith : CardDef :=
  fromOracle [
    "Duelist of Deep Faith",
    "{1}{W}",
    "Creature — Phyrexian Soldier",
    "2/2",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "During your turn, this creature has first strike."
  ]

def duneMover : CardDef :=
  fromOracle [
    "Dune Mover",
    "{2}",
    "Artifact Creature — Phyrexian Golem",
    "2/1",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "When this creature enters, you may search your library for a basic land card, reveal it, then shuffle and put that card on top."
  ]

def eleshNornMotherOfMachines : CardDef :=
  fromOracle [
    "Elesh Norn, Mother of Machines",
    "{4}{W}",
    "Legendary Creature — Phyrexian Praetor",
    "4/7",
    "Vigilance",
    "If a permanent entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time.",
    "Permanents entering don't cause abilities of permanents your opponents control to trigger."
  ]

def encroachingMycosynth : CardDef :=
  fromOracle [
    "Encroaching Mycosynth",
    "{3}{U}",
    "Artifact",
    "Nonland permanents you control are artifacts in addition to their other types. The same is true for permanent spells you control and nonland permanent cards you own that aren't on the battlefield."
  ]

def escapedExperiment : CardDef :=
  fromOracle [
    "Escaped Experiment",
    "{1}{U}",
    "Artifact Creature — Phyrexian Beast",
    "2/1",
    "Whenever this creature attacks, target creature an opponent controls gets -X/-0 until end of turn, where X is the number of artifacts you control."
  ]

def evolvedSpinoderm : CardDef :=
  fromOracle [
    "Evolved Spinoderm",
    "{2}{G}{G}",
    "Creature — Phyrexian Beast",
    "5/5",
    "This creature enters with four oil counters on it.",
    "This creature has trample as long as it has two or fewer oil counters on it. Otherwise, it has hexproof.",
    "At the beginning of your upkeep, remove an oil counter from this creature. Then if it has no oil counters on it, sacrifice it."
  ]

def evolvingAdaptive : CardDef :=
  fromOracle [
    "Evolving Adaptive",
    "{G}",
    "Creature — Phyrexian Warrior",
    "0/0",
    "This creature enters with an oil counter on it.",
    "This creature gets +1/+1 for each oil counter on it.",
    "Whenever another creature you control enters, if that creature has greater power or toughness than this creature, put an oil counter on this creature."
  ]

def expandTheSphere : CardDef :=
  fromOracle [
    "Expand the Sphere",
    "{3}{G}",
    "Sorcery",
    "Look at the top six cards of your library. Put up to two land cards from among them onto the battlefield tapped and the rest on the bottom of your library in a random order. If you put fewer than two lands onto the battlefield this way, proliferate a number of times equal to the difference. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def exuberantFuseling : CardDef :=
  fromOracle [
    "Exuberant Fuseling",
    "{R}",
    "Creature — Phyrexian Goblin Warrior",
    "0/1",
    "Trample",
    "This creature gets +1/+0 for each oil counter on it.",
    "When this creature enters and whenever another creature or artifact you control is put into a graveyard from the battlefield, put an oil counter on this creature."
  ]

def eyeOfMalcator : CardDef :=
  fromOracle [
    "Eye of Malcator",
    "{2}{U}",
    "Artifact",
    "When this artifact enters, scry 2. (Look at the top two cards of your library, then put any number of them on the bottom and the rest on top in any order.)",
    "Whenever another artifact you control enters, this artifact becomes a 4/4 Phyrexian Eye artifact creature until end of turn."
  ]

def ezuriStalkerOfSpheres : CardDef :=
  fromOracle [
    "Ezuri, Stalker of Spheres",
    "{2}{G}{U}",
    "Legendary Creature — Phyrexian Elf Warrior",
    "3/3",
    "When Ezuri enters, you may pay {3}. If you do, proliferate twice.",
    "Whenever you proliferate, draw a card."
  ]

def feedTheInfection : CardDef :=
  fromOracle [
    "Feed the Infection",
    "{3}{B}",
    "Sorcery",
    "You draw three cards and you lose 3 life.",
    "Corrupted — Each opponent who has three or more poison counters loses 3 life."
  ]

def flensingRaptor : CardDef :=
  fromOracle [
    "Flensing Raptor",
    "{2}{W}",
    "Creature — Phyrexian Bird",
    "2/2",
    "Flying",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "When this creature enters, another target creature you control with toxic gets +1/+1 and gains flying until end of turn."
  ]

def fleshlessGladiator : CardDef :=
  fromOracle [
    "Fleshless Gladiator",
    "{1}{B}",
    "Creature — Phyrexian Skeleton",
    "2/2",
    "Corrupted — {2}{B}: Return this card from your graveyard to the battlefield tapped. You lose 1 life. Activate only if an opponent has three or more poison counters."
  ]

def fontOfProgress : CardDef :=
  fromOracle [
    "Font of Progress",
    "{U}",
    "Artifact",
    "This artifact enters with two oil counters on it.",
    "{3}, {T}: Target player mills X cards, where X is the number of oil counters on this artifact."
  ]

def forgehammerCenturion : CardDef :=
  fromOracle [
    "Forgehammer Centurion",
    "{2}{R}",
    "Creature — Phyrexian Warrior",
    "3/2",
    "Whenever another creature or artifact you control is put into a graveyard from the battlefield, put an oil counter on this creature.",
    "Whenever this creature attacks, you may remove two oil counters from it. When you do, target creature can't block this turn."
  ]

def freeFromFlesh : CardDef :=
  fromOracle [
    "Free from Flesh",
    "{R}",
    "Instant",
    "Target creature gets +2/+2 until end of turn. Put two oil counters on it."
  ]

def furnacePunisher : CardDef :=
  fromOracle [
    "Furnace Punisher",
    "{2}{R}",
    "Creature — Phyrexian Warrior",
    "3/3",
    "Menace",
    "At the beginning of each player's upkeep, this creature deals 2 damage to that player unless they control two or more basic lands."
  ]

def furnaceSkullbomb : CardDef :=
  fromOracle [
    "Furnace Skullbomb",
    "{1}",
    "Artifact",
    "{1}, Sacrifice this artifact: Draw a card.",
    "{1}{R}, Sacrifice this artifact: Put two oil counters on target artifact or creature you control. Draw a card. Activate only as a sorcery."
  ]

def furnaceStrider : CardDef :=
  fromOracle [
    "Furnace Strider",
    "{4}{R}",
    "Creature — Phyrexian Beast",
    "4/5",
    "This creature enters with two oil counters on it.",
    "Remove an oil counter from this creature: Target creature you control gains haste until end of turn."
  ]

def gethThaneOfContracts : CardDef :=
  fromOracle [
    "Geth, Thane of Contracts",
    "{1}{B}{B}",
    "Legendary Creature — Phyrexian Zombie",
    "3/4",
    "Other creatures you control get -1/-1.",
    "{1}{B}{B}, {T}: Return target creature card from your graveyard to the battlefield. It gains \"If this creature would leave the battlefield, exile it instead of putting it anywhere else.\" Activate only as a sorcery."
  ]

def gitaxianAnatomist : CardDef :=
  fromOracle [
    "Gitaxian Anatomist",
    "{3}{U}",
    "Creature — Phyrexian Wizard",
    "2/5",
    "When this creature enters, you may tap it. If you do, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def gitaxianRaptor : CardDef :=
  fromOracle [
    "Gitaxian Raptor",
    "{2}{U}",
    "Creature — Phyrexian Bird",
    "1/4",
    "Flying",
    "This creature enters with three oil counters on it.",
    "Remove an oil counter from this creature: This creature gets +1/-1 until end of turn."
  ]

def gleefulDemolition : CardDef :=
  fromOracle [
    "Gleeful Demolition",
    "{R}",
    "Sorcery",
    "Destroy target artifact. If you controlled that artifact, create three 1/1 red Phyrexian Goblin creature tokens."
  ]

def glistenerSeer : CardDef :=
  fromOracle [
    "Glistener Seer",
    "{U}",
    "Creature — Phyrexian Advisor",
    "0/3",
    "This creature enters with three oil counters on it.",
    "{T}, Remove an oil counter from this creature: Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def goldwardensHelm : CardDef :=
  fromOracle [
    "Goldwarden's Helm",
    "{2}{W}",
    "Artifact — Equipment",
    "For Mirrodin! (When this Equipment enters, create a 2/2 red Rebel creature token, then attach this to it.)",
    "Equipped creature gets +0/+1.",
    "Equip {1}{W} ({1}{W}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def goliathHatchery : CardDef :=
  fromOracle [
    "Goliath Hatchery",
    "{4}{G}{G}",
    "Enchantment",
    "When this enchantment enters, create two 3/3 green Phyrexian Beast creature tokens with toxic 1. (Players dealt combat damage by them also get a poison counter.)",
    "Corrupted — At the beginning of your upkeep, if an opponent has three or more poison counters, choose a creature you control, then draw cards equal to its total toxic value."
  ]

def greenSunsTwilight : CardDef :=
  fromOracle [
    "Green Sun's Twilight",
    "{X}{G}",
    "Sorcery",
    "Reveal the top X plus one cards of your library. Choose a creature card and/or a land card from among them. Put those cards into your hand and the rest on the bottom of your library in a random order. If X is 5 or more, instead put the chosen cards onto the battlefield or into your hand and the rest on the bottom of your library in a random order."
  ]

def gulpingScraptrap : CardDef :=
  fromOracle [
    "Gulping Scraptrap",
    "{4}{B}",
    "Creature — Phyrexian Horror",
    "4/4",
    "When this creature enters or dies, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def hazardousBlast : CardDef :=
  fromOracle [
    "Hazardous Blast",
    "{3}{R}",
    "Sorcery",
    "Hazardous Blast deals 1 damage to each creature your opponents control. Creatures your opponents control can't block this turn."
  ]

def hexgoldHalberd : CardDef :=
  fromOracle [
    "Hexgold Halberd",
    "{1}{R}",
    "Artifact — Equipment",
    "For Mirrodin! (When this Equipment enters, create a 2/2 red Rebel creature token, then attach this to it.)",
    "During your turn, equipped creature has first strike and trample.",
    "Equip {2}{R}"
  ]

def hexgoldSlash : CardDef :=
  fromOracle [
    "Hexgold Slash",
    "{R}",
    "Instant",
    "Hexgold Slash deals 2 damage to target creature. If that creature has toxic, Hexgold Slash deals 4 damage to that creature instead."
  ]

def ichorSynthesizer : CardDef :=
  fromOracle [
    "Ichor Synthesizer",
    "{1}{U}",
    "Creature — Phyrexian Wizard",
    "1/3",
    "Whenever you cast a noncreature spell, put an oil counter on this creature.",
    "As long as this creature has four or more oil counters on it, it gets +2/+0 and can't be blocked."
  ]

def ichormoonGauntlet : CardDef :=
  fromOracle [
    "Ichormoon Gauntlet",
    "{2}{U}",
    "Artifact",
    "Planeswalkers you control have \"[0]: Proliferate\" and \"[−12]: Take an extra turn after this one.\"",
    "Whenever you cast a noncreature spell, choose a counter on target permanent. Put an additional counter of that kind on that permanent."
  ]

def ichorplateGolem : CardDef :=
  fromOracle [
    "Ichorplate Golem",
    "{3}",
    "Artifact Creature — Phyrexian Golem",
    "2/3",
    "Whenever a creature you control enters, if it has one or more oil counters on it, put an oil counter on it.",
    "Creatures you control with oil counters on them get +1/+1."
  ]

def ichorspitBasilisk : CardDef :=
  fromOracle [
    "Ichorspit Basilisk",
    "{2}{G}",
    "Creature — Phyrexian Basilisk",
    "1/3",
    "Deathtouch",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)"
  ]

def incisorGlider : CardDef :=
  fromOracle [
    "Incisor Glider",
    "{1}{W}",
    "Artifact Creature — Phyrexian Construct",
    "1/3",
    "Flying",
    "Corrupted — Whenever this creature attacks, if an opponent has three or more poison counters, creatures you control get +1/+1 until end of turn."
  ]

def incubationSac : CardDef :=
  fromOracle [
    "Incubation Sac",
    "{G}",
    "Artifact",
    "This artifact enters with three oil counters on it.",
    "{4}, {T}, Remove an oil counter from this artifact: Create a 3/3 colorless Phyrexian Golem artifact creature token. Activate only as a sorcery."
  ]

def indoctrinationAttendant : CardDef :=
  fromOracle [
    "Indoctrination Attendant",
    "{3}{W}",
    "Creature — Phyrexian Cleric",
    "3/4",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "When this creature enters, you may return another permanent you control to its owner's hand. If you do, create a 1/1 colorless Phyrexian Mite artifact creature token with toxic 1 and \"This token can't block.\""
  ]

def infectiousBite : CardDef :=
  fromOracle [
    "Infectious Bite",
    "{1}{G}",
    "Instant",
    "Target creature you control deals damage equal to its power to target creature you don't control. Each opponent gets a poison counter."
  ]

def infectiousInquiry : CardDef :=
  fromOracle [
    "Infectious Inquiry",
    "{2}{B}",
    "Sorcery",
    "You draw two cards and you lose 2 life. Each opponent gets a poison counter."
  ]

def infestedFleshcutter : CardDef :=
  fromOracle [
    "Infested Fleshcutter",
    "{1}{W}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+0.",
    "Whenever equipped creature attacks, create a 1/1 colorless Phyrexian Mite artifact creature token with toxic 1 and \"This token can't block.\" (Players dealt combat damage by it also get a poison counter.)",
    "Equip {2}{W}"
  ]

def jaceThePerfectedMind : CardDef :=
  fromOracle [
    "Jace, the Perfected Mind",
    "{2}{U}{U/P}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 5",
    "Compleated ({U/P} can be paid with {U} or 2 life. If life was paid, this planeswalker enters with two fewer loyalty counters.)",
    "+1: Until your next turn, up to one target creature gets -3/-0.",
    "−2: Target player mills three cards. Then if a graveyard has twenty or more cards in it, you draw three cards. Otherwise, you draw a card.",
    "−X: Target player mills three times X cards."
  ]

def jawboneDuelist : CardDef :=
  fromOracle [
    "Jawbone Duelist",
    "{1}{W}",
    "Creature — Phyrexian Soldier",
    "1/1",
    "Double strike",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)"
  ]

def jorKadeenFirstGoldwarden : CardDef :=
  fromOracle [
    "Jor Kadeen, First Goldwarden",
    "{R}{W}",
    "Legendary Creature — Human Rebel",
    "2/2",
    "Trample",
    "Whenever Jor Kadeen attacks, it gets +X/+X until end of turn, where X is the number of equipped creatures you control. Then if Jor Kadeen's power is 4 or greater, draw a card."
  ]

def kaitoDancingShadow : CardDef :=
  fromOracle [
    "Kaito, Dancing Shadow",
    "{2}{U}{B}",
    "Legendary Planeswalker — Kaito",
    "Loyalty: 3",
    "Whenever one or more creatures you control deal combat damage to a player, you may return one of them to its owner's hand. If you do, you may activate loyalty abilities of Kaito twice this turn rather than only once.",
    "+1: Up to one target creature can't attack or block until your next turn.",
    "0: Draw a card.",
    "−2: Create a 2/2 colorless Drone artifact creature token with deathtouch and \"When this token leaves the battlefield, each opponent loses 2 life and you gain 2 life.\""
  ]

def karumonixTheRatKing : CardDef :=
  fromOracle [
    "Karumonix, the Rat King",
    "{1}{B}{B}",
    "Legendary Creature — Phyrexian Rat",
    "3/3",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "Other Rats you control have toxic 1.",
    "When Karumonix enters, look at the top five cards of your library. You may reveal any number of Rat cards from among them and put the revealed cards into your hand. Put the rest on the bottom of your library in a random order."
  ]

def kayaIntangibleSlayer : CardDef :=
  fromOracle [
    "Kaya, Intangible Slayer",
    "{3}{W}{W}{B}{B}",
    "Legendary Planeswalker — Kaya",
    "Loyalty: 6",
    "Hexproof",
    "+2: Each opponent loses 3 life and you gain 3 life.",
    "0: You draw two cards. Then each opponent may scry 1.",
    "−3: Exile target creature or enchantment. If it wasn't an Aura, create a token that's a copy of it, except it's a 1/1 white Spirit creature with flying in addition to its other types."
  ]

def kembaKhaEnduring : CardDef :=
  fromOracle [
    "Kemba, Kha Enduring",
    "{1}{W}",
    "Legendary Creature — Cat Cleric",
    "2/2",
    "Whenever Kemba or another Cat you control enters, attach up to one target Equipment you control to that creature.",
    "Equipped creatures you control get +1/+1.",
    "{3}{W}{W}: Create a 2/2 white Cat creature token."
  ]

def kethekCrucibleGoliath : CardDef :=
  fromOracle [
    "Kethek, Crucible Goliath",
    "{2}{B}{R}",
    "Legendary Creature — Phyrexian Beast",
    "4/4",
    "At the beginning of your end step, you may sacrifice another creature. If you do, reveal cards from the top of your library until you reveal a nonlegendary creature card with lesser mana value, put it onto the battlefield, then put the rest on the bottom of your library in a random order."
  ]

def kinzuOfTheBleakCoven : CardDef :=
  fromOracle [
    "Kinzu of the Bleak Coven",
    "{4}{B}",
    "Legendary Creature — Phyrexian Vampire",
    "5/4",
    "Flying",
    "Whenever another nontoken creature you control dies, you may pay 2 life and exile it. If you do, create a token that's a copy of that creature, except it's 1/1 and has toxic 1. (Players dealt combat damage by it also get a poison counter.)"
  ]

def kothFireOfResistance : CardDef :=
  fromOracle [
    "Koth, Fire of Resistance",
    "{2}{R}{R}",
    "Legendary Planeswalker — Koth",
    "Loyalty: 4",
    "+2: Search your library for a basic Mountain card, reveal it, put it into your hand, then shuffle.",
    "−3: Koth deals damage to target creature equal to the number of Mountains you control.",
    "−7: You get an emblem with \"Whenever a Mountain you control enters, this emblem deals 4 damage to any target.\""
  ]

def kuldothaCackler : CardDef :=
  fromOracle [
    "Kuldotha Cackler",
    "{2}{R}",
    "Creature — Phyrexian Hyena",
    "2/3",
    "Trample",
    "Whenever this creature attacks, it gets +X/+0 until end of turn, where X is the number of permanents you control with oil counters on them."
  ]

def latticeBladeMantis : CardDef :=
  fromOracle [
    "Lattice-Blade Mantis",
    "{3}{G}",
    "Creature — Phyrexian Insect",
    "4/3",
    "This creature enters with two oil counters on it.",
    "Whenever this creature attacks, you may remove an oil counter from it. If you do, untap it and it gets +1/+1 until end of turn."
  ]

def leoninLightbringer : CardDef :=
  fromOracle [
    "Leonin Lightbringer",
    "{2}{W}",
    "Creature — Cat Rebel",
    "3/2",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "As long as this creature is equipped, it gets +1/+1."
  ]

def lukkaBoundToRuin : CardDef :=
  fromOracle [
    "Lukka, Bound to Ruin",
    "{2}{R}{R/G/P}{G}",
    "Legendary Planeswalker — Lukka",
    "Loyalty: 5",
    "Compleated ({R/G/P} can be paid with {R}, {G}, or 2 life. If life was paid, this planeswalker enters with two fewer loyalty counters.)",
    "+1: Add {R}{G}. Spend this mana only to cast creature spells or activate abilities of creatures.",
    "−1: Create a 3/3 green Phyrexian Beast creature token with toxic 1.",
    "−4: Lukka deals X damage divided as you choose among any number of target creatures and/or planeswalkers, where X is the greatest power among creatures you control as you activate this ability."
  ]

def magmaticSprinter : CardDef :=
  fromOracle [
    "Magmatic Sprinter",
    "{2}{R}",
    "Creature — Phyrexian Warrior",
    "3/2",
    "Haste",
    "When this creature enters, put two oil counters on target artifact or creature you control.",
    "At the beginning of your end step, return this creature to its owner's hand unless you remove two oil counters from it."
  ]

def malcatorPurityOverseer : CardDef :=
  fromOracle [
    "Malcator, Purity Overseer",
    "{1}{W}{U}",
    "Legendary Creature — Phyrexian Elephant Wizard",
    "1/1",
    "When Malcator enters, create a 3/3 colorless Phyrexian Golem artifact creature token.",
    "At the beginning of your end step, if three or more artifacts entered the battlefield under your control this turn, create a 3/3 colorless Phyrexian Golem artifact creature token."
  ]

def mandibleJusticiar : CardDef :=
  fromOracle [
    "Mandible Justiciar",
    "{1}{W}",
    "Artifact Creature — Phyrexian Cleric",
    "2/1",
    "Lifelink",
    "Whenever another artifact you control enters, this creature gets +1/+1 until end of turn."
  ]

def mazeSkullbomb : CardDef :=
  fromOracle [
    "Maze Skullbomb",
    "{1}",
    "Artifact",
    "{1}, Sacrifice this artifact: Draw a card.",
    "{2}{G}, Sacrifice this artifact: Target creature you control gets +3/+3 and gains trample until end of turn. Draw a card. Activate only as a sorcery."
  ]

def mazesMantle : CardDef :=
  fromOracle [
    "Maze's Mantle",
    "{2}{G}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "When this Aura enters, if enchanted creature has toxic, that creature gains hexproof until end of turn.",
    "Enchanted creature gets +2/+2."
  ]

def meldwebCurator : CardDef :=
  fromOracle [
    "Meldweb Curator",
    "{3}{U}",
    "Creature — Phyrexian Wizard",
    "3/4",
    "When this creature enters, put up to one target instant or sorcery card from your graveyard on top of your library."
  ]

def meldwebStrider : CardDef :=
  fromOracle [
    "Meldweb Strider",
    "{4}{U}",
    "Artifact — Vehicle",
    "5/5",
    "Vigilance",
    "This Vehicle enters with an oil counter on it.",
    "Remove an oil counter from this Vehicle: It becomes an artifact creature until end of turn.",
    "Crew 3 (Tap any number of creatures you control with total power 3 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def meliraTheLivingCure : CardDef :=
  fromOracle [
    "Melira, the Living Cure",
    "{G}{W}",
    "Legendary Creature — Human Scout",
    "3/3",
    "If you would get one or more poison counters, instead you get one poison counter and you can't get additional poison counters this turn.",
    "Exile Melira: Choose another target creature or artifact. When it's put into a graveyard this turn, return that card to the battlefield under its owner's control."
  ]

def mercurialSpelldancer : CardDef :=
  fromOracle [
    "Mercurial Spelldancer",
    "{1}{U}",
    "Creature — Phyrexian Rogue",
    "2/1",
    "This creature can't be blocked.",
    "Whenever you cast a noncreature spell, put an oil counter on this creature.",
    "Whenever this creature deals combat damage to a player, you may remove two oil counters from it. If you do, when you next cast an instant or sorcery spell this turn, copy that spell. You may choose new targets for the copy."
  ]

def mesmerizingDose : CardDef :=
  fromOracle [
    "Mesmerizing Dose",
    "{1}{U}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, tap enchanted creature, then proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)",
    "Enchanted creature doesn't untap during its controller's untap step."
  ]

def miglozMazeCrusher : CardDef :=
  fromOracle [
    "Migloz, Maze Crusher",
    "{1}{R}{G}",
    "Legendary Creature — Phyrexian Beast",
    "4/4",
    "Migloz enters with five oil counters on it.",
    "{1}, Remove an oil counter from Migloz: It gains vigilance and menace until end of turn.",
    "{2}, Remove two oil counters from Migloz: It gets +2/+2 until end of turn.",
    "{3}, Remove three oil counters from Migloz: Destroy target artifact or enchantment."
  ]

def mindspliceApparatus : CardDef :=
  fromOracle [
    "Mindsplice Apparatus",
    "{3}{U}",
    "Artifact",
    "Flash",
    "At the beginning of your upkeep, put an oil counter on this artifact.",
    "Instant and sorcery spells you cast cost {1} less to cast for each oil counter on this artifact."
  ]

def minorMisstep : CardDef :=
  fromOracle [
    "Minor Misstep",
    "{U}",
    "Instant",
    "Counter target spell with mana value 1 or less."
  ]

def mirranSafehouse : CardDef :=
  fromOracle [
    "Mirran Safehouse",
    "{3}",
    "Artifact",
    "As long as this artifact is on the battlefield, it has all activated abilities of all land cards in all graveyards."
  ]

def mirrex : CardDef :=
  fromOracle [
    "Mirrex",
    "Land — Sphere",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color. Activate only if this land entered this turn.",
    "{3}, {T}: Create a 1/1 colorless Phyrexian Mite artifact creature token with toxic 1 and \"This token can't block.\" (Players dealt combat damage by it also get a poison counter.)"
  ]

def miteOverseer : CardDef :=
  fromOracle [
    "Mite Overseer",
    "{3}{W}",
    "Creature — Phyrexian Soldier",
    "4/2",
    "First strike",
    "During your turn, creature tokens you control get +1/+0 and have first strike.",
    "{3}{W/P}: Create a 1/1 colorless Phyrexian Mite artifact creature token with toxic 1 and \"This token can't block.\" (Players dealt combat damage by it also get a poison counter. {W/P} can be paid with either {W} or 2 life.)"
  ]

def moltenRebuke : CardDef :=
  fromOracle [
    "Molten Rebuke",
    "{4}{R}",
    "Sorcery",
    "Choose one or both —",
    "• Molten Rebuke deals 5 damage to target creature or planeswalker.",
    "• Destroy target Equipment."
  ]

def mondrakGloryDominus : CardDef :=
  fromOracle [
    "Mondrak, Glory Dominus",
    "{2}{W}{W}",
    "Legendary Creature — Phyrexian Horror",
    "4/4",
    "If one or more tokens would be created under your control, twice that many of those tokens are created instead.",
    "{1}{W/P}{W/P}, Sacrifice two other artifacts and/or creatures: Put an indestructible counter on Mondrak. ({W/P} can be paid with either {W} or 2 life.)"
  ]

def monumentToPerfection : CardDef :=
  fromOracle [
    "Monument to Perfection",
    "{2}",
    "Artifact",
    "{3}, {T}: Search your library for a basic, Sphere, or Locus land card, reveal it, put it into your hand, then shuffle.",
    "{3}: This artifact becomes a 9/9 Phyrexian Construct artifact creature, loses all abilities, and gains indestructible and toxic 9. Activate only if there are nine or more lands with different names among the basic, Sphere, and Locus lands you control."
  ]

def myrConvert : CardDef :=
  fromOracle [
    "Myr Convert",
    "{2}",
    "Artifact Creature — Phyrexian Myr",
    "2/1",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "{T}, Pay 2 life: Add one mana of any color."
  ]

def myrCustodian : CardDef :=
  fromOracle [
    "Myr Custodian",
    "{3}",
    "Artifact Creature — Myr",
    "2/3",
    "When this creature enters, scry 2. Then each opponent may scry 1. (To scry X, a player looks at the top X cards of their library, then puts any number of them on the bottom and the rest on top in any order.)"
  ]

def myrKinsmith : CardDef :=
  fromOracle [
    "Myr Kinsmith",
    "{4}",
    "Artifact Creature — Myr",
    "3/1",
    "When this creature enters, you may search your library for a Myr card, reveal it, put it into your hand, then shuffle."
  ]

def nahirisSacrifice : CardDef :=
  fromOracle [
    "Nahiri's Sacrifice",
    "{1}{R}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice an artifact or creature with mana value X.",
    "Nahiri's Sacrifice deals X damage divided as you choose among any number of target creatures."
  ]

def nahiriTheUnforgiving : CardDef :=
  fromOracle [
    "Nahiri, the Unforgiving",
    "{1}{R}{R/W/P}{W}",
    "Legendary Planeswalker — Nahiri",
    "Loyalty: 5",
    "Compleated ({R/W/P} can be paid with {R}, {W}, or 2 life. If life was paid, this planeswalker enters with two fewer loyalty counters.)",
    "+1: Until your next turn, up to one target creature attacks a player each combat if able.",
    "+1: Discard a card, then draw a card.",
    "0: Exile target creature or Equipment card with mana value less than Nahiri's loyalty from your graveyard. Create a token that's a copy of it. That token gains haste. Exile it at the beginning of the next end step."
  ]

def necrogenCommunion : CardDef :=
  fromOracle [
    "Necrogen Communion",
    "{1}{B}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "Enchanted creature has toxic 2. (Players dealt combat damage by it also get two poison counters.)",
    "When enchanted creature dies, return that card to the battlefield under your control."
  ]

def necrogenRotpriest : CardDef :=
  fromOracle [
    "Necrogen Rotpriest",
    "{2}{B}{G}",
    "Creature — Phyrexian Zombie Cleric",
    "1/5",
    "Toxic 2 (Players dealt combat damage by this creature also get two poison counters.)",
    "Whenever a creature you control with toxic deals combat damage to a player, that player gets an additional poison counter.",
    "{1}{B}{G}: Target creature you control with toxic gains deathtouch until end of turn."
  ]

def necrosquito : CardDef :=
  fromOracle [
    "Necrosquito",
    "{3}{B}",
    "Creature — Phyrexian Insect",
    "0/0",
    "Flying",
    "This creature enters with two oil counters on it.",
    "This creature gets +1/+1 for each oil counter on it.",
    "Whenever another creature or artifact you control is put into a graveyard from the battlefield, put an oil counter on this creature."
  ]

def nimraiserPaladin : CardDef :=
  fromOracle [
    "Nimraiser Paladin",
    "{4}{B}",
    "Creature — Phyrexian Knight",
    "4/4",
    "Toxic 2 (Players dealt combat damage by this creature also get two poison counters.)",
    "When this creature enters, return target creature card with mana value 3 or less from your graveyard to your hand."
  ]

def nissaAscendedAnimist : CardDef :=
  fromOracle [
    "Nissa, Ascended Animist",
    "{3}{G}{G}{G/P}{G/P}",
    "Legendary Planeswalker — Nissa",
    "Loyalty: 7",
    "Compleated ({G/P} can be paid with {G} or 2 life. For each {G/P} paid with life, this planeswalker enters with two fewer loyalty counters.)",
    "+1: Create an X/X green Phyrexian Horror creature token, where X is Nissa's loyalty.",
    "−1: Destroy target artifact or enchantment.",
    "−7: Until end of turn, creatures you control get +1/+1 for each Forest you control and gain trample."
  ]

def nornsWellspring : CardDef :=
  fromOracle [
    "Norn's Wellspring",
    "{1}{W}",
    "Artifact",
    "Whenever a creature you control dies, scry 1 and put an oil counter on this artifact.",
    "{1}, {T}, Remove two oil counters from this artifact: Draw a card."
  ]

def noxiousAssault : CardDef :=
  fromOracle [
    "Noxious Assault",
    "{3}{G}{G}",
    "Sorcery",
    "Creatures you control get +2/+2 until end of turn. Whenever a creature blocks this turn, its controller gets a poison counter."
  ]

def oilGorgerTroll : CardDef :=
  fromOracle [
    "Oil-Gorger Troll",
    "{3}{G}{G}",
    "Creature — Phyrexian Troll Warrior",
    "3/4",
    "When this creature enters, you gain 3 life. Then if you control a permanent with an oil counter on it, draw a card."
  ]

def orthodoxyEnforcer : CardDef :=
  fromOracle [
    "Orthodoxy Enforcer",
    "{3}{W}",
    "Creature — Phyrexian Cleric",
    "2/4",
    "Vigilance",
    "This creature gets +2/+0 as long as you control two or more artifacts."
  ]

def ossification : CardDef :=
  fromOracle [
    "Ossification",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant basic land you control",
    "When this Aura enters, exile target creature or planeswalker an opponent controls until this Aura leaves the battlefield."
  ]

def oxiddaFinisher : CardDef :=
  fromOracle [
    "Oxidda Finisher",
    "{5}{R}{R}",
    "Creature — Ogre Rebel",
    "7/5",
    "Affinity for Equipment (This spell costs {1} less to cast for each Equipment you control.)",
    "Trample"
  ]

def paladinOfPredation : CardDef :=
  fromOracle [
    "Paladin of Predation",
    "{5}{G}{G}",
    "Creature — Phyrexian Knight",
    "6/7",
    "Toxic 6 (Players dealt combat damage by this creature also get six poison counters.)",
    "This creature can't be blocked by creatures with power 2 or less."
  ]

def pestilentSyphoner : CardDef :=
  fromOracle [
    "Pestilent Syphoner",
    "{1}{B}",
    "Creature — Phyrexian Insect",
    "1/1",
    "Flying",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)"
  ]

def phyrexianAtlas : CardDef :=
  fromOracle [
    "Phyrexian Atlas",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color.",
    "Corrupted — Whenever this artifact becomes tapped, each opponent who has three or more poison counters loses 1 life."
  ]

def phyrexianObliterator : CardDef :=
  fromOracle [
    "Phyrexian Obliterator",
    "{B}{B}{B}{B}",
    "Creature — Phyrexian Horror",
    "5/5",
    "Trample",
    "Whenever a source deals damage to this creature, that source's controller sacrifices that many permanents of their choice."
  ]

def phyrexianVindicator : CardDef :=
  fromOracle [
    "Phyrexian Vindicator",
    "{W}{W}{W}{W}",
    "Creature — Phyrexian Horror",
    "5/5",
    "Flying",
    "If damage would be dealt to this creature, prevent that damage. When damage is prevented this way, this creature deals that much damage to any other target."
  ]

def plagueNurse : CardDef :=
  fromOracle [
    "Plague Nurse",
    "{3}{G}",
    "Creature — Phyrexian Cleric",
    "3/4",
    "Toxic 2",
    "{2}{G}: Each other creature you control with toxic gains toxic 1 until end of turn. Activate only once each turn. (A player dealt combat damage by a creature with toxic also gets poison counters equal to that creature's total toxic value.)"
  ]

def planarDisruption : CardDef :=
  fromOracle [
    "Planar Disruption",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant artifact, creature, or planeswalker",
    "Enchanted permanent can't attack or block, and its activated abilities can't be activated."
  ]

def platedOnslaught : CardDef :=
  fromOracle [
    "Plated Onslaught",
    "{3}{W}{W}",
    "Instant",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "Creatures you control get +2/+1 until end of turn."
  ]

def porcelainZealot : CardDef :=
  fromOracle [
    "Porcelain Zealot",
    "{3}{W}",
    "Creature — Phyrexian Soldier",
    "2/3",
    "At the beginning of combat on your turn, target creature you control gets +1/+1 until end of turn. If that creature has toxic, instead it gets +2/+2 until end of turn."
  ]

def predationSteward : CardDef :=
  fromOracle [
    "Predation Steward",
    "{1}{G}",
    "Creature — Phyrexian Elf Warrior",
    "2/2",
    "This creature enters with two oil counters on it.",
    "{2}{G}, {T}, Remove an oil counter from this creature: Target creature gets +2/+2 until end of turn. Activate only as a sorcery."
  ]

def prologueToPhyresis : CardDef :=
  fromOracle [
    "Prologue to Phyresis",
    "{1}{U}",
    "Instant",
    "Each opponent gets a poison counter.",
    "Draw a card."
  ]

def prostheticInjector : CardDef :=
  fromOracle [
    "Prosthetic Injector",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +0/+2 and has toxic 1. (Players dealt combat damage by equipped creature also get a poison counter.)",
    "Equip {1}"
  ]

def quicksilverFisher : CardDef :=
  fromOracle [
    "Quicksilver Fisher",
    "{3}{U}{U}",
    "Creature — Phyrexian Drake",
    "4/3",
    "Flying",
    "When this creature enters, draw a card, then discard a card."
  ]

def ravenousNecrotitan : CardDef :=
  fromOracle [
    "Ravenous Necrotitan",
    "{2}{B}{B}",
    "Creature — Phyrexian Horror",
    "6/6",
    "Corrupted — When this creature enters, sacrifice a creature unless an opponent has three or more poison counters."
  ]

def rebelSalvo : CardDef :=
  fromOracle [
    "Rebel Salvo",
    "{2}{R}",
    "Instant",
    "Affinity for Equipment (This spell costs {1} less to cast for each Equipment you control.)",
    "Rebel Salvo deals 5 damage to target creature or planeswalker. That permanent loses indestructible until end of turn."
  ]

def redSunsTwilight : CardDef :=
  fromOracle [
    "Red Sun's Twilight",
    "{X}{R}{R}",
    "Sorcery",
    "Destroy up to X target artifacts. If X is 5 or more, for each artifact destroyed this way, create a token that's a copy of it. Those tokens gain haste. Exile them at the beginning of the next end step."
  ]

def rejectImperfection : CardDef :=
  fromOracle [
    "Reject Imperfection",
    "{1}{U}{U}",
    "Instant",
    "Counter target spell. If that spell's mana value was 3 or less, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def rhukHexgoldNabber : CardDef :=
  fromOracle [
    "Rhuk, Hexgold Nabber",
    "{2}{R}",
    "Legendary Creature — Goblin Rebel",
    "2/2",
    "Trample, haste",
    "Whenever an equipped creature you control other than Rhuk attacks or dies, you may attach all Equipment attached to that creature to Rhuk."
  ]

def riaIvorBaneOfBladehold : CardDef :=
  fromOracle [
    "Ria Ivor, Bane of Bladehold",
    "{2}{W}{B}",
    "Legendary Creature — Phyrexian Knight",
    "3/4",
    "Battle cry (Whenever this creature attacks, each other attacking creature gets +1/+0 until end of turn.)",
    "At the beginning of combat on your turn, the next time target creature would deal combat damage to one or more players this combat, prevent that damage. If damage is prevented this way, create that many 1/1 colorless Phyrexian Mite artifact creature tokens with toxic 1 and \"This token can't block.\""
  ]

def ribskiff : CardDef :=
  fromOracle [
    "Ribskiff",
    "{4}",
    "Artifact — Vehicle",
    "4/4",
    "Toxic 2 (Players dealt combat damage by this creature also get two poison counters.)",
    "When this Vehicle enters, draw a card.",
    "Crew 3 (Tap any number of creatures you control with total power 3 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def rustvineCultivator : CardDef :=
  fromOracle [
    "Rustvine Cultivator",
    "{G}",
    "Creature — Phyrexian Elf Druid",
    "1/2",
    "{T}: Put an oil counter on this creature.",
    "{T}, Remove an oil counter from this creature: Untap target land."
  ]

def ruthlessPredation : CardDef :=
  fromOracle [
    "Ruthless Predation",
    "{1}{G}",
    "Sorcery",
    "Target creature you control gets +1/+2 until end of turn. It fights target creature you don't control. (Each deals damage equal to its power to the other.)"
  ]

def sawbladeScamp : CardDef :=
  fromOracle [
    "Sawblade Scamp",
    "{R}",
    "Creature — Phyrexian Beast",
    "1/1",
    "Haste",
    "Whenever you cast a noncreature spell, put an oil counter on this creature.",
    "{T}, Remove an oil counter from this creature: It deals 1 damage to each opponent."
  ]

def schemingAspirant : CardDef :=
  fromOracle [
    "Scheming Aspirant",
    "{1}{B}",
    "Creature — Phyrexian Advisor",
    "1/3",
    "Whenever you proliferate, each opponent loses 2 life and you gain 2 life."
  ]

def serumSnare : CardDef :=
  fromOracle [
    "Serum Snare",
    "{1}{U}",
    "Instant",
    "Return target nonland permanent to its owner's hand. If that permanent had mana value 3 or less, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def serumSovereign : CardDef :=
  fromOracle [
    "Serum Sovereign",
    "{4}{U}",
    "Creature — Phyrexian Sphinx",
    "4/4",
    "Flying",
    "Whenever you cast a noncreature spell, put an oil counter on this creature.",
    "{U}, Remove an oil counter from this creature: Draw a card, then scry 2."
  ]

def serumCoreChimera : CardDef :=
  fromOracle [
    "Serum-Core Chimera",
    "{2}{U}{R}",
    "Creature — Phyrexian Chimera",
    "2/4",
    "Flying",
    "Whenever you cast a noncreature spell, put an oil counter on this creature.",
    "Remove three oil counters from this creature: Draw a card. Then you may discard a nonland card. When you discard a card this way, this creature deals 3 damage to target creature or planeswalker. Activate only as a sorcery."
  ]

def sheoldredsHeadcleaver : CardDef :=
  fromOracle [
    "Sheoldred's Headcleaver",
    "{3}{B}",
    "Creature — Phyrexian Warrior",
    "2/4",
    "Menace",
    "Toxic 2 (Players dealt combat damage by this creature also get two poison counters.)"
  ]

def shrapnelSlinger : CardDef :=
  fromOracle [
    "Shrapnel Slinger",
    "{1}{R}",
    "Artifact Creature — Phyrexian Beast",
    "2/2",
    "When this creature enters, you may sacrifice a creature. When you do, destroy target artifact an opponent controls."
  ]

def sinewDancer : CardDef :=
  fromOracle [
    "Sinew Dancer",
    "{W}",
    "Creature — Phyrexian Soldier",
    "1/1",
    "{3}{W}, {T}: Tap target creature.",
    "Corrupted — {W}, {T}: Tap target creature. Activate only if an opponent has three or more poison counters."
  ]

def skrelvDefectorMite : CardDef :=
  fromOracle [
    "Skrelv, Defector Mite",
    "{W}",
    "Legendary Artifact Creature — Phyrexian Mite",
    "1/1",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "Skrelv can't block.",
    "{W/P}, {T}: Choose a color. Another target creature you control gains toxic 1 and hexproof from that color until end of turn. It can't be blocked by creatures of that color this turn. ({W/P} can be paid with either {W} or 2 life.)"
  ]

def skyscytheEngulfer : CardDef :=
  fromOracle [
    "Skyscythe Engulfer",
    "{5}{G}",
    "Creature — Phyrexian Beast",
    "6/5",
    "Reach, trample",
    "This creature can't be blocked by creatures with flying."
  ]

def slaughterSinger : CardDef :=
  fromOracle [
    "Slaughter Singer",
    "{G}{W}",
    "Creature — Phyrexian Cleric",
    "2/2",
    "Toxic 2 (Players dealt combat damage by this creature also get two poison counters.)",
    "Whenever another creature you control with toxic attacks, it gets +1/+1 until end of turn."
  ]

def slobadIronGoblin : CardDef :=
  fromOracle [
    "Slobad, Iron Goblin",
    "{2}{R}",
    "Legendary Creature — Phyrexian Goblin Artificer",
    "3/3",
    "{T}, Sacrifice an artifact: Add an amount of {R} equal to the sacrificed artifact's mana value. Spend this mana only to cast artifact spells or activate abilities of artifacts."
  ]

def solphimMayhemDominus : CardDef :=
  fromOracle [
    "Solphim, Mayhem Dominus",
    "{2}{R}{R}",
    "Legendary Creature — Phyrexian Horror",
    "5/4",
    "If a source you control would deal noncombat damage to an opponent or a permanent an opponent controls, it deals double that damage to that player or permanent instead.",
    "{1}{R/P}{R/P}, Discard two cards: Put an indestructible counter on Solphim. ({R/P} can be paid with either {R} or 2 life.)"
  ]

def soullessJailer : CardDef :=
  fromOracle [
    "Soulless Jailer",
    "{2}",
    "Artifact Creature — Phyrexian Golem",
    "0/4",
    "Permanent cards in graveyards can't enter the battlefield.",
    "Players can't cast noncreature spells from graveyards or exile."
  ]

def stingingHivemaster : CardDef :=
  fromOracle [
    "Stinging Hivemaster",
    "{2}{B}",
    "Creature — Phyrexian Warlock",
    "3/2",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "When this creature dies, create a 1/1 colorless Phyrexian Mite artifact creature token with toxic 1 and \"This token can't block.\""
  ]

def surgicalSkullbomb : CardDef :=
  fromOracle [
    "Surgical Skullbomb",
    "{1}",
    "Artifact",
    "{1}, Sacrifice this artifact: Draw a card.",
    "{2}{U}, Sacrifice this artifact: Return target creature to its owner's hand. Draw a card. Activate only as a sorcery."
  ]

def swoopingLookout : CardDef :=
  fromOracle [
    "Swooping Lookout",
    "{W}",
    "Artifact Creature — Phyrexian Construct",
    "1/2",
    "Flying, vigilance"
  ]

def swordOfForgeAndFrontier : CardDef :=
  fromOracle [
    "Sword of Forge and Frontier",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2 and has protection from red and from green.",
    "Whenever equipped creature deals combat damage to a player, exile the top two cards of your library. You may play those cards this turn. You may play an additional land this turn.",
    "Equip {2}"
  ]

def sylvokBattleChair : CardDef :=
  fromOracle [
    "Sylvok Battle-Chair",
    "{4}{G}{G}",
    "Artifact — Equipment",
    "For Mirrodin! (When this Equipment enters, create a 2/2 red Rebel creature token, then attach this to it.)",
    "Equipped creature gets +4/+4 and has trample.",
    "Equip {5}{G}{G}"
  ]

def tabletOfCompleation : CardDef :=
  fromOracle [
    "Tablet of Compleation",
    "{2}",
    "Artifact",
    "{T}: Put an oil counter on this artifact.",
    "{T}: Add {C}. Activate only if this artifact has two or more oil counters on it.",
    "{1}, {T}: Draw a card. Activate only if this artifact has five or more oil counters on it."
  ]

def taintedObserver : CardDef :=
  fromOracle [
    "Tainted Observer",
    "{1}{G}{U}",
    "Creature — Phyrexian Bird",
    "2/3",
    "Flying",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "Whenever another creature you control enters, you may pay {2}. If you do, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def tamiyosImmobilizer : CardDef :=
  fromOracle [
    "Tamiyo's Immobilizer",
    "{3}{U}",
    "Artifact",
    "This artifact enters with four oil counters on it.",
    "{T}, Remove an oil counter from this artifact: Tap target artifact or creature."
  ]

def testamentBearer : CardDef :=
  fromOracle [
    "Testament Bearer",
    "{3}{B}",
    "Creature — Phyrexian Warrior",
    "4/1",
    "When this creature dies, look at the top three cards of your library. Put one of them into your hand and the rest into your graveyard."
  ]

def theAutonomousFurnace : CardDef :=
  fromOracle [
    "The Autonomous Furnace",
    "Land — Sphere",
    "This land enters tapped.",
    "{T}: Add {R}.",
    "{1}{R}, {T}, Sacrifice this land: Draw a card."
  ]

def theDrossPits : CardDef :=
  fromOracle [
    "The Dross Pits",
    "Land — Sphere",
    "This land enters tapped.",
    "{T}: Add {B}.",
    "{1}{B}, {T}, Sacrifice this land: Draw a card."
  ]

def theEternalWanderer : CardDef :=
  fromOracle [
    "The Eternal Wanderer",
    "{4}{W}{W}",
    "Legendary Planeswalker",
    "Loyalty: 5",
    "No more than one creature can attack The Eternal Wanderer each combat.",
    "+1: Exile up to one target artifact or creature. Return that card to the battlefield under its owner's control at the beginning of that player's next end step.",
    "0: Create a 2/2 white Samurai creature token with double strike.",
    "−4: For each player, choose a creature that player controls. Each player sacrifices all creatures they control not chosen this way."
  ]

def theFairBasilica : CardDef :=
  fromOracle [
    "The Fair Basilica",
    "Land — Sphere",
    "This land enters tapped.",
    "{T}: Add {W}.",
    "{1}{W}, {T}, Sacrifice this land: Draw a card."
  ]

def theFiligreeSylex : CardDef :=
  fromOracle [
    "The Filigree Sylex",
    "{2}",
    "Legendary Artifact",
    "{T}: Put an oil counter on The Filigree Sylex.",
    "{T}, Sacrifice The Filigree Sylex: Destroy each nonland permanent with mana value equal to the number of oil counters on The Filigree Sylex.",
    "{T}, Remove ten oil counters from among permanents you control and sacrifice The Filigree Sylex: It deals 10 damage to any target."
  ]

def theHunterMaze : CardDef :=
  fromOracle [
    "The Hunter Maze",
    "Land — Sphere",
    "This land enters tapped.",
    "{T}: Add {G}.",
    "{1}{G}, {T}, Sacrifice this land: Draw a card."
  ]

def theMonumentalFacade : CardDef :=
  fromOracle [
    "The Monumental Facade",
    "Land — Sphere",
    "This land enters with two oil counters on it.",
    "{T}: Add {C}.",
    "{T}, Remove an oil counter from this land: Put an oil counter on target artifact or creature you control. Activate only as a sorcery."
  ]

def theSeedcore : CardDef :=
  fromOracle [
    "The Seedcore",
    "Land — Sphere",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color. Spend this mana only to cast Phyrexian creature spells.",
    "Corrupted — {T}: Target 1/1 creature gets +2/+1 until end of turn. Activate only if an opponent has three or more poison counters."
  ]

def theSurgicalBay : CardDef :=
  fromOracle [
    "The Surgical Bay",
    "Land — Sphere",
    "This land enters tapped.",
    "{T}: Add {U}.",
    "{1}{U}, {T}, Sacrifice this land: Draw a card."
  ]

def thirstingRoots : CardDef :=
  fromOracle [
    "Thirsting Roots",
    "{G}",
    "Sorcery",
    "Choose one —",
    "• Search your library for a basic land card, reveal it, put it into your hand, then shuffle.",
    "• Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def thrunBreakerOfSilence : CardDef :=
  fromOracle [
    "Thrun, Breaker of Silence",
    "{3}{G}{G}",
    "Legendary Creature — Troll Shaman",
    "5/5",
    "This spell can't be countered.",
    "Trample",
    "Thrun can't be the target of nongreen spells your opponents control or abilities from nongreen sources your opponents control.",
    "During your turn, Thrun has indestructible."
  ]

def transplantTheorist : CardDef :=
  fromOracle [
    "Transplant Theorist",
    "{3}{U}",
    "Artifact Creature — Phyrexian Artificer",
    "2/4",
    "Whenever this creature or another artifact you control enters, you may draw a card. If you do, discard a card.",
    "{2}: Put target card from your graveyard on the bottom of your library."
  ]

def trawlerDrake : CardDef :=
  fromOracle [
    "Trawler Drake",
    "{2}{U}",
    "Creature — Phyrexian Drake",
    "0/0",
    "Flying",
    "This creature enters with an oil counter on it.",
    "This creature gets +1/+1 for each oil counter on it.",
    "Whenever you cast a noncreature spell, put an oil counter on this creature."
  ]

def tyrranaxAtrocity : CardDef :=
  fromOracle [
    "Tyrranax Atrocity",
    "{3}{G}{G}",
    "Creature — Phyrexian Dinosaur",
    "4/4",
    "Haste",
    "Toxic 3 (Players dealt combat damage by this creature also get three poison counters.)"
  ]

def tyrranaxRex : CardDef :=
  fromOracle [
    "Tyrranax Rex",
    "{4}{G}{G}{G}",
    "Creature — Phyrexian Dinosaur",
    "8/8",
    "This spell can't be countered.",
    "Trample, ward {4}, haste",
    "Toxic 4 (Players dealt combat damage by this creature also get four poison counters.)"
  ]

def tyvarJubilantBrawler : CardDef :=
  fromOracle [
    "Tyvar, Jubilant Brawler",
    "{1}{B}{G}",
    "Legendary Planeswalker — Tyvar",
    "Loyalty: 3",
    "You may activate abilities of creatures you control as though those creatures had haste.",
    "+1: Untap up to one target creature.",
    "−2: Mill three cards, then you may return a creature card with mana value 2 or less from your graveyard to the battlefield."
  ]

def unctussRetrofitter : CardDef :=
  fromOracle [
    "Unctus's Retrofitter",
    "{2}{U}",
    "Creature — Phyrexian Artificer",
    "2/3",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "When this creature enters, up to one target artifact you control becomes an artifact creature with base power and toughness 4/4 for as long as this creature remains on the battlefield."
  ]

def unctusGrandMetatect : CardDef :=
  fromOracle [
    "Unctus, Grand Metatect",
    "{1}{U}{U}",
    "Legendary Artifact Creature — Phyrexian Vedalken",
    "2/4",
    "Other blue creatures you control have \"Whenever this creature becomes tapped, draw a card, then discard a card.\"",
    "Other artifact creatures you control get +1/+1.",
    "{U/P}: Until end of turn, target creature you control becomes a blue artifact in addition to its other colors and types. Activate only as a sorcery. ({U/P} can be paid with either {U} or 2 life.)"
  ]

def unnaturalRestoration : CardDef :=
  fromOracle [
    "Unnatural Restoration",
    "{1}{G}",
    "Sorcery",
    "Return target permanent card from your graveyard to your hand. Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def urabrasksAnointer : CardDef :=
  fromOracle [
    "Urabrask's Anointer",
    "{3}{R}",
    "Artifact Creature — Phyrexian Wizard",
    "4/2",
    "When this creature enters, it deals X damage to any target, where X is the number of permanents you control with oil counters on them."
  ]

def urabrasksForge : CardDef :=
  fromOracle [
    "Urabrask's Forge",
    "{2}{R}",
    "Artifact",
    "At the beginning of combat on your turn, put an oil counter on this artifact, then create an X/1 red Phyrexian Horror creature token with trample and haste, where X is the number of oil counters on this artifact. Sacrifice that token at the beginning of the next end step."
  ]

def vanishIntoEternity : CardDef :=
  fromOracle [
    "Vanish into Eternity",
    "{2}{W}",
    "Instant",
    "This spell costs {3} more to cast if it targets a creature.",
    "Exile target nonland permanent."
  ]

def vatEmergence : CardDef :=
  fromOracle [
    "Vat Emergence",
    "{4}{B}",
    "Sorcery",
    "Put target creature card from a graveyard onto the battlefield under your control. Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def vatOfRebirth : CardDef :=
  fromOracle [
    "Vat of Rebirth",
    "{B}",
    "Artifact",
    "Whenever another artifact or creature you control is put into a graveyard from the battlefield, put an oil counter on this artifact.",
    "{2}{B}, {T}, Remove four oil counters from this artifact: Return target creature card from your graveyard to the battlefield. Activate only as a sorcery."
  ]

def veilOfAssimilation : CardDef :=
  fromOracle [
    "Veil of Assimilation",
    "{1}{W}",
    "Artifact",
    "Whenever this artifact or another artifact you control enters, target creature you control gets +1/+1 and gains vigilance until end of turn."
  ]

def veneratedRotpriest : CardDef :=
  fromOracle [
    "Venerated Rotpriest",
    "{G}",
    "Creature — Phyrexian Druid",
    "1/2",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "Whenever a creature you control becomes the target of a spell, target opponent gets a poison counter."
  ]

def venomousBrutalizer : CardDef :=
  fromOracle [
    "Venomous Brutalizer",
    "{2}{G}{G}",
    "Creature — Phyrexian Knight",
    "4/4",
    "Toxic 3 (Players dealt combat damage by this creature also get three poison counters.)",
    "When this creature enters, you may pay {1}{G}. If you do, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def venserCorpsePuppet : CardDef :=
  fromOracle [
    "Venser, Corpse Puppet",
    "{U}{B}",
    "Legendary Creature — Phyrexian Zombie Wizard",
    "1/3",
    "Lifelink, toxic 1",
    "Whenever you proliferate, choose one —",
    "• If you don't control a creature named The Hollow Sentinel, create The Hollow Sentinel, a legendary 3/3 colorless Phyrexian Golem artifact creature token.",
    "• Target artifact creature you control gains flying and lifelink until end of turn."
  ]

def vindictiveFlamestoker : CardDef :=
  fromOracle [
    "Vindictive Flamestoker",
    "{R}",
    "Creature — Phyrexian Wizard",
    "1/2",
    "Whenever you cast a noncreature spell, put an oil counter on this creature.",
    "{6}{R}, Sacrifice this creature: Discard your hand, then draw four cards. This ability costs {1} less to activate for each oil counter on this creature."
  ]

def viralSpawning : CardDef :=
  fromOracle [
    "Viral Spawning",
    "{2}{G}",
    "Sorcery",
    "Create a 3/3 green Phyrexian Beast creature token with toxic 1. (Players dealt combat damage by it also get a poison counter.)",
    "Corrupted — As long as an opponent has three or more poison counters and this card is in your graveyard, it has flashback {2}{G}. (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def vivisectionEvangelist : CardDef :=
  fromOracle [
    "Vivisection Evangelist",
    "{3}{W}{B}",
    "Creature — Phyrexian Cleric",
    "4/4",
    "Vigilance",
    "Corrupted — When this creature enters, if an opponent has three or more poison counters, destroy target creature or planeswalker an opponent controls."
  ]

def vivisurgeonsInsight : CardDef :=
  fromOracle [
    "Vivisurgeon's Insight",
    "{3}{U}{U}",
    "Sorcery",
    "Draw three cards. Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def voidwingHybrid : CardDef :=
  fromOracle [
    "Voidwing Hybrid",
    "{U}{B}",
    "Creature — Phyrexian Bat",
    "2/1",
    "Flying",
    "Toxic 1 (Players dealt combat damage by this creature also get a poison counter.)",
    "When you proliferate, return this card from your graveyard to your hand."
  ]

def voltCharge : CardDef :=
  fromOracle [
    "Volt Charge",
    "{2}{R}",
    "Instant",
    "Volt Charge deals 3 damage to any target. Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def vraanExecutionerThane : CardDef :=
  fromOracle [
    "Vraan, Executioner Thane",
    "{1}{B}",
    "Legendary Creature — Phyrexian Vampire",
    "2/2",
    "Whenever one or more other creatures you control die, each opponent loses 2 life and you gain 2 life. This ability triggers only once each turn."
  ]

def vraskasFall : CardDef :=
  fromOracle [
    "Vraska's Fall",
    "{2}{B}",
    "Instant",
    "Each opponent sacrifices a creature or planeswalker of their choice and gets a poison counter."
  ]

def vulshokSplitter : CardDef :=
  fromOracle [
    "Vulshok Splitter",
    "{3}{R}",
    "Artifact — Equipment",
    "For Mirrodin! (When this Equipment enters, create a 2/2 red Rebel creature token, then attach this to it.)",
    "Equipped creature gets +2/+0.",
    "Equip {2}{R} ({2}{R}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def watchfulBlisterzoa : CardDef :=
  fromOracle [
    "Watchful Blisterzoa",
    "{4}{U}{U}",
    "Creature — Phyrexian Jellyfish",
    "4/4",
    "Flying",
    "This creature enters with an oil counter on it.",
    "When this creature dies, draw cards equal to the number of oil counters on it."
  ]

def whisperOfTheDross : CardDef :=
  fromOracle [
    "Whisper of the Dross",
    "{B}",
    "Instant",
    "Target creature gets -1/-1 until end of turn. Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def zealotsConviction : CardDef :=
  fromOracle [
    "Zealot's Conviction",
    "{W}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "Enchanted creature gets +1/+1.",
    "Corrupted — As long as an opponent has three or more poison counters, enchanted creature gets an additional +1/+0 and has first strike."
  ]

def zenithChronicler : CardDef :=
  fromOracle [
    "Zenith Chronicler",
    "{2}",
    "Artifact Creature — Phyrexian Construct",
    "3/1",
    "Whenever a player casts their first multicolored spell each turn, each other player draws a card."
  ]

def zopandrelHungerDominus : CardDef :=
  fromOracle [
    "Zopandrel, Hunger Dominus",
    "{5}{G}{G}",
    "Legendary Creature — Phyrexian Horror",
    "4/6",
    "Reach",
    "At the beginning of each combat, double the power and toughness of each creature you control until end of turn.",
    "{G/P}{G/P}, Sacrifice two other creatures: Put an indestructible counter on Zopandrel. ({G/P} can be paid with either {G} or 2 life.)"
  ]

/-- Every unique playable card in *Phyrexia: All Will Be One* (ONE). -/
@[irreducible, noinline] def phyrexiaAllWillBeOneCards : Array CardDef := #[
  adaptiveSporesinger,
  againstAllOdds,
  allWillBeOne,
  ambulatoryEdifice,
  annexSentry,
  annihilatingGlare,
  anointWithAffliction,
  apostleOfInvasion,
  archfiendOfTheDross,
  argentumMasticore,
  armoredScrapgorger,
  aspirantsAscent,
  atmosphereSurgeon,
  atraxasSkitterfang,
  atraxaGrandUnifier,
  awakenTheSleeper,
  axiomEngraver,
  barbedBatterfist,
  basilicaShepherd,
  basilicaSkullbomb,
  biliousSkulldweller,
  blackSunsTwilight,
  blackcleaveCliffs,
  bladeOfSharedSouls,
  bladedAmbassador,
  bladegraftAspirant,
  bladeholdWarWhip,
  blazingCrescendo,
  blightbellyRat,
  bloatedContaminator,
  blueSunsTwilight,
  bonepickerSkirge,
  branchblightStalker,
  bringTheEnding,
  cacophonyScamp,
  cankerbloom,
  capriciousHellraiser,
  carnivorousCanopy,
  cephalopodSentry,
  charforger,
  chargeOfTheMites,
  chimneyRabble,
  chitteringSkitterling,
  chromeProwler,
  churningReservoir,
  cinderslashRavager,
  compleatDevotion,
  conduitOfWorlds,
  contagiousVorrac,
  copperLonglegs,
  copperlineGorge,
  crawlingChorus,
  cruelGrimnarch,
  cutthroatCenturion,
  darkslickShores,
  distortedCuriosity,
  dragonwingGlider,
  drivnodCarnageDominus,
  drossSkullbomb,
  drownInIchor,
  duelistOfDeepFaith,
  duneMover,
  duress,
  eleshNornMotherOfMachines,
  encroachingMycosynth,
  escapedExperiment,
  evolvedSpinoderm,
  evolvingAdaptive,
  expandTheSphere,
  experimentalAugury,
  exuberantFuseling,
  eyeOfMalcator,
  ezuriStalkerOfSpheres,
  feedTheInfection,
  flensingRaptor,
  fleshlessGladiator,
  fontOfProgress,
  forest,
  forgehammerCenturion,
  freeFromFlesh,
  furnacePunisher,
  furnaceSkullbomb,
  furnaceStrider,
  gethThaneOfContracts,
  gitaxianAnatomist,
  gitaxianRaptor,
  gleefulDemolition,
  glissaSunslayer,
  glistenerSeer,
  goldwardensHelm,
  goliathHatchery,
  graazUnstoppableJuggernaut,
  greenSunsTwilight,
  gulpingScraptrap,
  hazardousBlast,
  hexgoldHalberd,
  hexgoldHoverwings,
  hexgoldSlash,
  ichorSynthesizer,
  ichormoonGauntlet,
  ichorplateGolem,
  ichorspitBasilisk,
  incisorGlider,
  incubationSac,
  indoctrinationAttendant,
  infectiousBite,
  infectiousInquiry,
  infestedFleshcutter,
  island,
  jaceThePerfectedMind,
  jawboneDuelist,
  jorKadeenFirstGoldwarden,
  kaitoDancingShadow,
  karumonixTheRatKing,
  kayaIntangibleSlayer,
  kembaKhaEnduring,
  kethekCrucibleGoliath,
  kinzuOfTheBleakCoven,
  kothFireOfResistance,
  kuldothaCackler,
  latticeBladeMantis,
  leoninLightbringer,
  lukkaBoundToRuin,
  magmaticSprinter,
  malcatorsWatcher,
  malcatorPurityOverseer,
  mandibleJusticiar,
  mazeSkullbomb,
  mazesMantle,
  meldwebCurator,
  meldwebStrider,
  meliraTheLivingCure,
  mercurialSpelldancer,
  mesmerizingDose,
  miglozMazeCrusher,
  mindspliceApparatus,
  minorMisstep,
  mirranBardiche,
  mirranSafehouse,
  mirrex,
  miteOverseer,
  moltenRebuke,
  mondrakGloryDominus,
  monumentToPerfection,
  mountain,
  myrConvert,
  myrCustodian,
  myrKinsmith,
  nahirisSacrifice,
  nahiriTheUnforgiving,
  necrogenCommunion,
  necrogenRotpriest,
  necrosquito,
  nimraiserPaladin,
  nissaAscendedAnimist,
  nornsWellspring,
  noxiousAssault,
  offerImmortality,
  oilGorgerTroll,
  orthodoxyEnforcer,
  ossification,
  ovikaEnigmaGoliath,
  oxiddaFinisher,
  paladinOfPredation,
  pestilentSyphoner,
  phyrexianArena,
  phyrexianAtlas,
  phyrexianObliterator,
  phyrexianVindicator,
  plagueNurse,
  plains,
  planarDisruption,
  platedOnslaught,
  porcelainZealot,
  predationSteward,
  prologueToPhyresis,
  propheticPrism,
  prostheticInjector,
  quicksilverFisher,
  ravenousNecrotitan,
  razorvergeThicket,
  rebelSalvo,
  redSunsTwilight,
  rejectImperfection,
  resistanceReunited,
  resistanceSkywarden,
  rhukHexgoldNabber,
  riaIvorBaneOfBladehold,
  ribskiff,
  rustvineCultivator,
  ruthlessPredation,
  sawbladeScamp,
  schemingAspirant,
  seachromeCoast,
  serumSnare,
  serumSovereign,
  serumCoreChimera,
  sheoldredsEdict,
  sheoldredsHeadcleaver,
  shrapnelSlinger,
  sinewDancer,
  skrelvsHive,
  skrelvDefectorMite,
  skyscytheEngulfer,
  slaughterSinger,
  slobadIronGoblin,
  solphimMayhemDominus,
  soullessJailer,
  staffOfCompleation,
  stingingHivemaster,
  surgicalSkullbomb,
  swamp,
  swoopingLookout,
  swordOfForgeAndFrontier,
  sylvokBattleChair,
  tabletOfCompleation,
  taintedObserver,
  tamiyosImmobilizer,
  tamiyosLogbook,
  tekuthalInquiryDominus,
  terramorphicExpanse,
  testamentBearer,
  theAutonomousFurnace,
  theDrossPits,
  theEternalWanderer,
  theFairBasilica,
  theFiligreeSylex,
  theHunterMaze,
  theMonumentalFacade,
  theMycosynthGardens,
  theSeedcore,
  theSurgicalBay,
  thirstingRoots,
  thrillOfPossibility,
  thrummingbird,
  thrunBreakerOfSilence,
  titanicGrowth,
  transplantTheorist,
  trawlerDrake,
  tyrranaxAtrocity,
  tyrranaxRex,
  tyvarsStand,
  tyvarJubilantBrawler,
  unctussRetrofitter,
  unctusGrandMetatect,
  unnaturalRestoration,
  urabrasksAnointer,
  urabrasksForge,
  vanishIntoEternity,
  vatEmergence,
  vatOfRebirth,
  veilOfAssimilation,
  veneratedRotpriest,
  venomousBrutalizer,
  venserCorpsePuppet,
  vindictiveFlamestoker,
  viralSpawning,
  vivisectionEvangelist,
  vivisurgeonsInsight,
  voidwingHybrid,
  voltCharge,
  vraanExecutionerThane,
  vraskasFall,
  vraskaBetrayalsSting,
  vulshokSplitter,
  watchfulBlisterzoa,
  whisperOfTheDross,
  whiteSunsTwilight,
  zealotsConviction,
  zenithChronicler,
  zopandrelHungerDominus
]

end Mtg.Engine.Catalog
