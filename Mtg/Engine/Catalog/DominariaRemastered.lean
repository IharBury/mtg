import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AssassinsCreed
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.CommanderMasters
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.MarchOfTheMachineCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Catalog.WildsOfEldraineCommander
import Mtg.Engine.Catalog.WildsOfEldraineEnchantingTales

/-!
# Dominaria Remastered catalog

Oracle characteristics for every unique playable card in *Dominaria Remastered*
(DMR). Each new card is defined by its official Gatherer Oracle text, and
every rules line is modeled: no card keeps a line as printed text. Reprints
already defined in earlier catalog modules are reused directly.

Source: Gatherer set `DMR` (https://gatherer.wizards.com/sets/DMR; 467 English
entries across collector numbers 1–457, with 10 split cards listed as two face
entries each, deduplicating to 266 unique playable Oracle cards: 182 new cards
including 10 Split cards, plus 84 reprints including the 5 basic lands). When
Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def absorb : CardDef :=
  fromOracle [
    "Absorb",
    "{W}{U}{U}",
    "Instant",
    "Counter target spell. You gain 3 life."
  ]

def aquamoeba : CardDef :=
  fromOracle [
    "Aquamoeba",
    "{1}{U}",
    "Creature — Elemental Beast",
    "1/3",
    "Discard a card: Switch this creature's power and toughness until end of turn."
  ]

def arboria : CardDef :=
  fromOracle [
    "Arboria",
    "{2}{G}{G}",
    "World Enchantment",
    "Creatures can't attack a player unless that player cast a spell or put a nontoken permanent onto the battlefield during their last turn."
  ]

def arcadesSabboth : CardDef :=
  fromOracle [
    "Arcades Sabboth",
    "{2}{G}{G}{W}{W}{U}{U}",
    "Legendary Creature — Elder Dragon",
    "7/7",
    "Flying",
    "At the beginning of your upkeep, sacrifice Arcades Sabboth unless you pay {G}{W}{U}.",
    "Each untapped creature you control gets +0/+2 as long as it's not attacking.",
    "{W}: Arcades Sabboth gets +0/+1 until end of turn."
  ]

def assaultBattery : CardDef :=
  fromOracle [
    "Assault",
    "{R}",
    "Sorcery",
    "Assault deals 2 damage to any target.",
    "//SPLIT//",
    "Battery",
    "{3}{G}",
    "Sorcery",
    "Create a 3/3 green Elephant creature token."
  ]

def avarax : CardDef :=
  fromOracle [
    "Avarax",
    "{3}{R}{R}",
    "Creature — Beast",
    "3/3",
    "Haste",
    "When this creature enters, you may search your library for a card named Avarax, reveal it, put it into your hand, then shuffle.",
    "{1}{R}: This creature gets +1/+0 until end of turn."
  ]

def avenFateshaper : CardDef :=
  fromOracle [
    "Aven Fateshaper",
    "{6}{U}",
    "Creature — Bird Wizard",
    "4/5",
    "Flying",
    "When this creature enters, look at the top four cards of your library, then put them back in any order.",
    "{4}{U}: Look at the top four cards of your library, then put them back in any order."
  ]

def avenFisher : CardDef :=
  fromOracle [
    "Aven Fisher",
    "{3}{U}",
    "Creature — Bird Soldier",
    "2/2",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "When this creature dies, you may draw a card."
  ]

def battlefieldScrounger : CardDef :=
  fromOracle [
    "Battlefield Scrounger",
    "{3}{G}{G}",
    "Creature — Centaur",
    "3/3",
    "Threshold — Put three cards from your graveyard on the bottom of your library: This creature gets +3/+3 until end of turn. Activate only once each turn and only if there are seven or more cards in your graveyard."
  ]

def bodySnatcher : CardDef :=
  fromOracle [
    "Body Snatcher",
    "{2}{B}{B}",
    "Creature — Phyrexian Minion",
    "2/2",
    "When this creature enters, exile it unless you discard a creature card.",
    "When this creature dies, exile it and return target creature card from your graveyard to the battlefield."
  ]

def breakAsunder : CardDef :=
  fromOracle [
    "Break Asunder",
    "{2}{G}{G}",
    "Sorcery",
    "Destroy target artifact or enchantment.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def cacklingFiend : CardDef :=
  fromOracle [
    "Cackling Fiend",
    "{2}{B}{B}",
    "Creature — Zombie",
    "2/1",
    "When this creature enters, each opponent discards a card."
  ]

def callOfTheHerd : CardDef :=
  fromOracle [
    "Call of the Herd",
    "{2}{G}",
    "Sorcery",
    "Create a 3/3 green Elephant creature token.",
    "Flashback {3}{G} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def chainersEdict : CardDef :=
  fromOracle [
    "Chainer's Edict",
    "{1}{B}",
    "Sorcery",
    "Target player sacrifices a creature of their choice.",
    "Flashback {5}{B}{B} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def circularLogic : CardDef :=
  fromOracle [
    "Circular Logic",
    "{2}{U}",
    "Instant",
    "Counter target spell unless its controller pays {1} for each card in your graveyard.",
    "Madness {U} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def clericOfTheForwardOrder : CardDef :=
  fromOracle [
    "Cleric of the Forward Order",
    "{1}{W}",
    "Creature — Human Cleric",
    "2/2",
    "When this creature enters, you gain 2 life for each creature you control named Cleric of the Forward Order."
  ]

def coalStoker : CardDef :=
  fromOracle [
    "Coal Stoker",
    "{3}{R}",
    "Creature — Elemental",
    "3/3",
    "When this creature enters, if you cast it from your hand, add {R}{R}{R}."
  ]

def congregate : CardDef :=
  fromOracle [
    "Congregate",
    "{3}{W}",
    "Instant",
    "Target player gains 2 life for each creature on the battlefield."
  ]

def crawlspace : CardDef :=
  fromOracle [
    "Crawlspace",
    "{3}",
    "Artifact",
    "No more than two creatures can attack you each combat."
  ]

def crosissCatacombs : CardDef :=
  fromOracle [
    "Crosis's Catacombs",
    "Land — Lair",
    "When this land enters, sacrifice it unless you return a non-Lair land you control to its owner's hand.",
    "{T}: Add {U}, {B}, or {R}."
  ]

def crypticGateway : CardDef :=
  fromOracle [
    "Cryptic Gateway",
    "{5}",
    "Artifact",
    "Tap two untapped creatures you control: You may put a creature card from your hand that shares a creature type with each creature tapped this way onto the battlefield."
  ]

def dampingSphere : CardDef :=
  fromOracle [
    "Damping Sphere",
    "{2}",
    "Artifact",
    "If a land is tapped for two or more mana, it produces {C} instead of any other type and amount.",
    "Each spell a player casts costs {1} more to cast for each other spell that player has cast this turn."
  ]

def darigaazsCaldera : CardDef :=
  fromOracle [
    "Darigaaz's Caldera",
    "Land — Lair",
    "When this land enters, sacrifice it unless you return a non-Lair land you control to its owner's hand.",
    "{T}: Add {B}, {R}, or {G}."
  ]

def darkWithering : CardDef :=
  fromOracle [
    "Dark Withering",
    "{4}{B}{B}",
    "Instant",
    "Destroy target nonblack creature.",
    "Madness {B} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def deadapult : CardDef :=
  fromOracle [
    "Deadapult",
    "{2}{R}",
    "Enchantment",
    "{R}, Sacrifice a Zombie: This enchantment deals 2 damage to any target."
  ]

def deadwoodTreefolk : CardDef :=
  fromOracle [
    "Deadwood Treefolk",
    "{5}{G}",
    "Creature — Treefolk",
    "3/6",
    "Vanishing 3 (This creature enters with three time counters on it. At the beginning of your upkeep, remove a time counter from it. When the last is removed, sacrifice it.)",
    "When this creature enters or leaves the battlefield, return another target creature card from your graveyard to your hand."
  ]

def denizenOfTheDeep : CardDef :=
  fromOracle [
    "Denizen of the Deep",
    "{6}{U}{U}",
    "Creature — Serpent",
    "11/11",
    "When this creature enters, return each other creature you control to its owner's hand."
  ]

def divineSacrament : CardDef :=
  fromOracle [
    "Divine Sacrament",
    "{1}{W}{W}",
    "Enchantment",
    "White creatures get +1/+1.",
    "Threshold — White creatures get an additional +1/+1 as long as there are seven or more cards in your graveyard."
  ]

def dodecapod : CardDef :=
  fromOracle [
    "Dodecapod",
    "{4}",
    "Artifact Creature — Golem",
    "3/3",
    "If a spell or ability an opponent controls causes you to discard this card, put it onto the battlefield with two +1/+1 counters on it instead of putting it into your graveyard."
  ]

def dragonBlood : CardDef :=
  fromOracle [
    "Dragon Blood",
    "{3}",
    "Artifact",
    "{3}, {T}: Put a +1/+1 counter on target creature."
  ]

def dragonEngine : CardDef :=
  fromOracle [
    "Dragon Engine",
    "{3}",
    "Artifact Creature — Dragon Construct",
    "1/3",
    "{2}: This creature gets +1/+0 until end of turn."
  ]

def dralnusCrusade : CardDef :=
  fromOracle [
    "Dralnu's Crusade",
    "{1}{B}{R}",
    "Enchantment",
    "All Goblins get +1/+1.",
    "All Goblins are black and are Zombies in addition to their other creature types."
  ]

def driftingMeadow : CardDef :=
  fromOracle [
    "Drifting Meadow",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W}.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def dromarsCavern : CardDef :=
  fromOracle [
    "Dromar's Cavern",
    "Land — Lair",
    "When this land enters, sacrifice it unless you return a non-Lair land you control to its owner's hand.",
    "{T}: Add {W}, {U}, or {B}."
  ]

def elvishAberration : CardDef :=
  fromOracle [
    "Elvish Aberration",
    "{5}{G}",
    "Creature — Elf Mutant",
    "4/5",
    "{T}: Add {G}{G}{G}.",
    "Forestcycling {2} ({2}, Discard this card: Search your library for a Forest card, reveal it, put it into your hand, then shuffle.)"
  ]

def emberBeast : CardDef :=
  fromOracle [
    "Ember Beast",
    "{2}{R}",
    "Creature — Beast",
    "3/4",
    "This creature can't attack or block alone."
  ]

def emeraldCharm : CardDef :=
  fromOracle [
    "Emerald Charm",
    "{G}",
    "Instant",
    "Choose one —",
    "• Untap target permanent.",
    "• Destroy target non-Aura enchantment.",
    "• Target creature loses flying until end of turn."
  ]

def evilEyeOfOrmsByGore : CardDef :=
  fromOracle [
    "Evil Eye of Orms-by-Gore",
    "{4}{B}",
    "Creature — Eye",
    "3/6",
    "Non-Eye creatures you control can't attack.",
    "This creature can't be blocked except by Walls."
  ]

def faadiyahSeer : CardDef :=
  fromOracle [
    "Fa'adiyah Seer",
    "{1}{G}",
    "Creature — Human Shaman",
    "1/1",
    "{T}: Draw a card and reveal it. If it isn't a land card, discard it."
  ]

def facelessButcher : CardDef :=
  fromOracle [
    "Faceless Butcher",
    "{2}{B}{B}",
    "Creature — Nightmare Horror",
    "2/3",
    "When this creature enters, exile another target creature.",
    "When this creature leaves the battlefield, return the exiled card to the battlefield under its owner's control."
  ]

def festeringGoblin : CardDef :=
  fromOracle [
    "Festering Goblin",
    "{B}",
    "Creature — Zombie Goblin",
    "1/1",
    "When this creature dies, target creature gets -1/-1 until end of turn."
  ]

def fireIce : CardDef :=
  fromOracle [
    "Fire",
    "{1}{R}",
    "Instant",
    "Fire deals 2 damage divided as you choose among one or two targets.",
    "//SPLIT//",
    "Ice",
    "{1}{U}",
    "Instant",
    "Tap target permanent.",
    "Draw a card."
  ]

def fireblast : CardDef :=
  fromOracle [
    "Fireblast",
    "{4}{R}{R}",
    "Instant",
    "You may sacrifice two Mountains rather than pay this spell's mana cost.",
    "Fireblast deals 4 damage to any target."
  ]

def flametongueKavu : CardDef :=
  fromOracle [
    "Flametongue Kavu",
    "{3}{R}",
    "Creature — Kavu",
    "4/2",
    "When this creature enters, it deals 4 damage to target creature."
  ]

def fleshReaver : CardDef :=
  fromOracle [
    "Flesh Reaver",
    "{1}{B}",
    "Creature — Phyrexian Horror",
    "4/4",
    "Whenever this creature deals damage to a creature or opponent, this creature deals that much damage to you."
  ]

def floodgate : CardDef :=
  fromOracle [
    "Floodgate",
    "{3}{U}",
    "Creature — Wall",
    "0/5",
    "Defender",
    "When this creature has flying, sacrifice it.",
    "When this creature leaves the battlefield, it deals damage to each nonblue creature without flying equal to half the number of Islands you control, rounded down."
  ]

def gamekeeper : CardDef :=
  fromOracle [
    "Gamekeeper",
    "{3}{G}",
    "Creature — Elf",
    "2/2",
    "When this creature dies, you may exile it. If you do, reveal cards from the top of your library until you reveal a creature card. Put that card onto the battlefield and put all other cards revealed this way into your graveyard."
  ]

def gauntletOfPower : CardDef :=
  fromOracle [
    "Gauntlet of Power",
    "{5}",
    "Artifact",
    "As this artifact enters, choose a color.",
    "Creatures of the chosen color get +1/+1.",
    "Whenever a basic land is tapped for mana of the chosen color, its controller adds an additional one mana of that color."
  ]

def gempalmIncinerator : CardDef :=
  fromOracle [
    "Gempalm Incinerator",
    "{2}{R}",
    "Creature — Goblin",
    "2/1",
    "Cycling {1}{R} ({1}{R}, Discard this card: Draw a card.)",
    "When you cycle this card, you may have it deal X damage to target creature, where X is the number of Goblins on the battlefield."
  ]

def gemstoneMine : CardDef :=
  fromOracle [
    "Gemstone Mine",
    "Land",
    "This land enters with three mining counters on it.",
    "{T}, Remove a mining counter from this land: Add one mana of any color. If there are no mining counters on this land, sacrifice it."
  ]

def gerrardsVerdict : CardDef :=
  fromOracle [
    "Gerrard's Verdict",
    "{W}{B}",
    "Sorcery",
    "Target player discards two cards. You gain 3 life for each land card discarded this way."
  ]

def glintwingInvoker : CardDef :=
  fromOracle [
    "Glintwing Invoker",
    "{4}{U}",
    "Creature — Human Wizard Mutant",
    "3/3",
    "{7}{U}: This creature gets +3/+3 and gains flying until end of turn."
  ]

def glory : CardDef :=
  fromOracle [
    "Glory",
    "{3}{W}{W}",
    "Creature — Incarnation",
    "3/3",
    "Flying",
    "{2}{W}: Choose a color. Creatures you control gain protection from the chosen color until end of turn. Activate only if this card is in your graveyard."
  ]

def goblinMatron : CardDef :=
  fromOracle [
    "Goblin Matron",
    "{2}{R}",
    "Creature — Goblin",
    "1/1",
    "When this creature enters, you may search your library for a Goblin card, reveal that card, put it into your hand, then shuffle."
  ]

def goblinTurncoat : CardDef :=
  fromOracle [
    "Goblin Turncoat",
    "{1}{B}",
    "Creature — Goblin Mercenary",
    "2/1",
    "Sacrifice a Goblin: Regenerate this creature."
  ]

def griffinGuide : CardDef :=
  fromOracle [
    "Griffin Guide",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and has flying.",
    "When enchanted creature dies, create a 2/2 white Griffin creature token with flying."
  ]

def grimLavamancer : CardDef :=
  fromOracle [
    "Grim Lavamancer",
    "{R}",
    "Creature — Human Wizard",
    "1/1",
    "{R}, {T}, Exile two cards from your graveyard: This creature deals 2 damage to any target."
  ]

def helmOfAwakening : CardDef :=
  fromOracle [
    "Helm of Awakening",
    "{2}",
    "Artifact",
    "Spells cost {1} less to cast."
  ]

def hermeticStudy : CardDef :=
  fromOracle [
    "Hermetic Study",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has \"{T}: This creature deals 1 damage to any target.\""
  ]

def horseshoeCrab : CardDef :=
  fromOracle [
    "Horseshoe Crab",
    "{2}{U}",
    "Creature — Crab",
    "1/3",
    "{U}: Untap this creature."
  ]

def howlFromBeyond : CardDef :=
  fromOracle [
    "Howl from Beyond",
    "{X}{B}",
    "Instant",
    "Target creature gets +X/+0 until end of turn."
  ]

def huntingGrounds : CardDef :=
  fromOracle [
    "Hunting Grounds",
    "{G}{W}",
    "Enchantment",
    "Threshold — As long as there are seven or more cards in your graveyard, this enchantment has \"Whenever an opponent casts a spell, you may put a creature card from your hand onto the battlefield.\""
  ]

def hyalopterousLemure : CardDef :=
  fromOracle [
    "Hyalopterous Lemure",
    "{4}{B}",
    "Creature — Spirit",
    "4/3",
    "{0}: This creature gets -1/-0 and gains flying until end of turn."
  ]

def icatianJavelineers : CardDef :=
  fromOracle [
    "Icatian Javelineers",
    "{W}",
    "Creature — Human Soldier",
    "1/1",
    "This creature enters with a javelin counter on it.",
    "{T}, Remove a javelin counter from this creature: It deals 1 damage to any target."
  ]

def ichorSlick : CardDef :=
  fromOracle [
    "Ichor Slick",
    "{2}{B}",
    "Sorcery",
    "Target creature gets -3/-3 until end of turn.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)",
    "Madness {3}{B} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def icyManipulator : CardDef :=
  fromOracle [
    "Icy Manipulator",
    "{4}",
    "Artifact",
    "{1}, {T}: Tap target artifact, creature, or land."
  ]

def illusionReality : CardDef :=
  fromOracle [
    "Illusion",
    "{U}",
    "Instant",
    "Target spell or permanent becomes the color of your choice until end of turn.",
    "//SPLIT//",
    "Reality",
    "{2}{G}",
    "Instant",
    "Destroy target artifact."
  ]

def improvisedArmor : CardDef :=
  fromOracle [
    "Improvised Armor",
    "{3}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+5.",
    "Cycling {3} ({3}, Discard this card: Draw a card.)"
  ]

def impulse : CardDef :=
  fromOracle [
    "Impulse",
    "{1}{U}",
    "Instant",
    "Look at the top four cards of your library. Put one of them into your hand and the rest on the bottom of your library in any order."
  ]

def invigoratingBoon : CardDef :=
  fromOracle [
    "Invigorating Boon",
    "{1}{G}",
    "Enchantment",
    "Whenever a player cycles a card, you may put a +1/+1 counter on target creature."
  ]

def jalumTome : CardDef :=
  fromOracle [
    "Jalum Tome",
    "{3}",
    "Artifact — Book",
    "{2}, {T}: Draw a card, then discard a card."
  ]

def kamahlFistOfKrosa : CardDef :=
  fromOracle [
    "Kamahl, Fist of Krosa",
    "{4}{G}{G}",
    "Legendary Creature — Human Druid",
    "4/3",
    "{G}: Target land becomes a 1/1 creature until end of turn. It's still a land.",
    "{2}{G}{G}{G}: Creatures you control get +3/+3 and gain trample until end of turn."
  ]

def kavuPrimarch : CardDef :=
  fromOracle [
    "Kavu Primarch",
    "{3}{G}",
    "Creature — Kavu",
    "3/3",
    "Kicker {4} (You may pay an additional {4} as you cast this spell.)",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "If this creature was kicked, it enters with four +1/+1 counters on it."
  ]

def kjeldoranGargoyle : CardDef :=
  fromOracle [
    "Kjeldoran Gargoyle",
    "{5}{W}",
    "Creature — Gargoyle",
    "3/3",
    "Flying, first strike",
    "Whenever this creature deals damage, you gain that much life."
  ]

def krosanRestorer : CardDef :=
  fromOracle [
    "Krosan Restorer",
    "{2}{G}",
    "Creature — Human Druid",
    "1/2",
    "{T}: Untap target land.",
    "Threshold — {T}: Untap up to three target lands. Activate only if there are seven or more cards in your graveyard."
  ]

def lastChance : CardDef :=
  fromOracle [
    "Last Chance",
    "{R}{R}",
    "Sorcery",
    "Take an extra turn after this one. At the beginning of that turn's end step, you lose the game."
  ]

def leadenFists : CardDef :=
  fromOracle [
    "Leaden Fists",
    "{2}{U}",
    "Enchantment — Aura",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Enchant creature",
    "Enchanted creature gets +3/+3 and doesn't untap during its controller's untap step."
  ]

def legacyWeapon : CardDef :=
  fromOracle [
    "Legacy Weapon",
    "{7}",
    "Legendary Artifact",
    "{W}{U}{B}{R}{G}: Exile target permanent.",
    "If Legacy Weapon would be put into a graveyard from anywhere, reveal Legacy Weapon and shuffle it into its owner's library instead."
  ]

def lieutenantKirtar : CardDef :=
  fromOracle [
    "Lieutenant Kirtar",
    "{1}{W}{W}",
    "Legendary Creature — Bird Soldier",
    "2/2",
    "Flying",
    "{1}{W}, Sacrifice Lieutenant Kirtar: Exile target attacking creature."
  ]

def lifeDeath : CardDef :=
  fromOracle [
    "Life",
    "{G}",
    "Sorcery",
    "All lands you control become 1/1 creatures until end of turn. They're still lands.",
    "//SPLIT//",
    "Death",
    "{1}{B}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield. You lose life equal to its mana value."
  ]

def lightningReflexes : CardDef :=
  fromOracle [
    "Lightning Reflexes",
    "{1}{R}",
    "Enchantment — Aura",
    "You may cast this spell as though it had flash. If you cast it any time a sorcery couldn't have been cast, the controller of the permanent it becomes sacrifices it at the beginning of the next cleanup step.",
    "Enchant creature",
    "Enchanted creature gets +1/+0 and has first strike."
  ]

def lightningRift : CardDef :=
  fromOracle [
    "Lightning Rift",
    "{1}{R}",
    "Enchantment",
    "Whenever a player cycles a card, you may pay {1}. If you do, this enchantment deals 2 damage to any target."
  ]

def lotusBlossom : CardDef :=
  fromOracle [
    "Lotus Blossom",
    "{2}",
    "Artifact",
    "At the beginning of your upkeep, you may put a petal counter on this artifact.",
    "{T}, Sacrifice this artifact: Add X mana of any one color, where X is the number of petal counters on this artifact."
  ]

def lull : CardDef :=
  fromOracle [
    "Lull",
    "{1}{G}",
    "Instant",
    "Prevent all combat damage that would be dealt this turn.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def macetailHystrodon : CardDef :=
  fromOracle [
    "Macetail Hystrodon",
    "{6}{R}",
    "Creature — Beast",
    "4/4",
    "First strike, haste",
    "Cycling {3} ({3}, Discard this card: Draw a card.)"
  ]

def manOWar : CardDef :=
  fromOracle [
    "Man-o'-War",
    "{2}{U}",
    "Creature — Jellyfish",
    "2/2",
    "When this creature enters, return target creature to its owner's hand."
  ]

def mazeOfIth : CardDef :=
  fromOracle [
    "Maze of Ith",
    "Land",
    "{T}: Untap target attacking creature. Prevent all combat damage that would be dealt to and dealt by that creature this turn."
  ]

def mindslicer : CardDef :=
  fromOracle [
    "Mindslicer",
    "{2}{B}{B}",
    "Creature — Horror",
    "4/3",
    "When this creature dies, each player discards their hand."
  ]

def mishrasFactory : CardDef :=
  fromOracle [
    "Mishra's Factory",
    "Land",
    "{T}: Add {C}.",
    "{1}: This land becomes a 2/2 Assembly-Worker artifact creature until end of turn. It's still a land.",
    "{T}: Target Assembly-Worker creature gets +1/+1 until end of turn."
  ]

def moggWarMarshal : CardDef :=
  fromOracle [
    "Mogg War Marshal",
    "{1}{R}",
    "Creature — Goblin Warrior",
    "1/1",
    "Echo {1}{R} (At the beginning of your upkeep, if this came under your control since the beginning of your last upkeep, sacrifice it unless you pay its echo cost.)",
    "When this creature enters or dies, create a 1/1 red Goblin creature token."
  ]

def momentaryBlink : CardDef :=
  fromOracle [
    "Momentary Blink",
    "{1}{W}",
    "Instant",
    "Exile target creature you control, then return it to the battlefield under its owner's control.",
    "Flashback {3}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def mysticEnforcer : CardDef :=
  fromOracle [
    "Mystic Enforcer",
    "{2}{G}{W}",
    "Creature — Human Nomad Mystic",
    "3/3",
    "Protection from black",
    "Threshold — As long as there are seven or more cards in your graveyard, this creature gets +3/+3 and has flying."
  ]

def mysticZealot : CardDef :=
  fromOracle [
    "Mystic Zealot",
    "{3}{W}",
    "Creature — Human Nomad Mystic",
    "2/4",
    "Threshold — As long as there are seven or more cards in your graveyard, this creature gets +1/+1 and has flying."
  ]

def nantukoMonastery : CardDef :=
  fromOracle [
    "Nantuko Monastery",
    "Land",
    "{T}: Add {C}.",
    "Threshold — {G}{W}: This land becomes a 4/4 green and white Insect Monk creature with first strike until end of turn. It's still a land. Activate only if there are seven or more cards in your graveyard."
  ]

def nantukoShade : CardDef :=
  fromOracle [
    "Nantuko Shade",
    "{B}{B}",
    "Creature — Insect Shade",
    "2/1",
    "{B}: This creature gets +1/+1 until end of turn."
  ]

def necrosavant : CardDef :=
  fromOracle [
    "Necrosavant",
    "{3}{B}{B}{B}",
    "Creature — Zombie Giant",
    "5/5",
    "{3}{B}{B}, Sacrifice a creature: Return this card from your graveyard to the battlefield. Activate only during your upkeep."
  ]

def nightDay : CardDef :=
  fromOracle [
    "Night",
    "{B}",
    "Instant",
    "Target creature gets -1/-1 until end of turn.",
    "//SPLIT//",
    "Day",
    "{2}{W}",
    "Instant",
    "Creatures target player controls get +1/+1 until end of turn."
  ]

def nightscapeFamiliar : CardDef :=
  fromOracle [
    "Nightscape Familiar",
    "{1}{B}",
    "Creature — Zombie",
    "1/1",
    "Blue spells and red spells you cast cost {1} less to cast.",
    "{1}{B}: Regenerate this creature."
  ]

def nomadDecoy : CardDef :=
  fromOracle [
    "Nomad Decoy",
    "{2}{W}",
    "Creature — Human Nomad",
    "1/2",
    "{W}, {T}: Tap target creature.",
    "Threshold — {W}{W}, {T}: Tap two target creatures. Activate only if there are seven or more cards in your graveyard."
  ]

def nutCollector : CardDef :=
  fromOracle [
    "Nut Collector",
    "{5}{G}",
    "Creature — Human Druid",
    "1/1",
    "At the beginning of your upkeep, you may create a 1/1 green Squirrel creature token.",
    "Threshold — All Squirrels get +2/+2 as long as there are seven or more cards in your graveyard."
  ]

def obsessiveSearch : CardDef :=
  fromOracle [
    "Obsessive Search",
    "{U}",
    "Instant",
    "Draw a card.",
    "Madness {U} (If you discard this card, discard it into exile. When you do, cast it for its madness cost or put it into your graveyard.)"
  ]

def opposition : CardDef :=
  fromOracle [
    "Opposition",
    "{2}{U}{U}",
    "Enchantment",
    "Tap an untapped creature you control: Tap target artifact, creature, or land."
  ]

def orderChaos : CardDef :=
  fromOracle [
    "Order",
    "{3}{W}",
    "Instant",
    "Exile target attacking creature.",
    "//SPLIT//",
    "Chaos",
    "{2}{R}",
    "Instant",
    "Creatures can't block this turn."
  ]

def orimsThunder : CardDef :=
  fromOracle [
    "Orim's Thunder",
    "{2}{W}",
    "Instant",
    "Kicker {R} (You may pay an additional {R} as you cast this spell.)",
    "Destroy target artifact or enchantment. If this spell was kicked, it deals damage equal to that permanent's mana value to target creature."
  ]

def overmaster : CardDef :=
  fromOracle [
    "Overmaster",
    "{R}",
    "Sorcery",
    "The next instant or sorcery spell you cast this turn can't be countered.",
    "Draw a card."
  ]

def ovinize : CardDef :=
  fromOracle [
    "Ovinize",
    "{1}{U}",
    "Instant",
    "Until end of turn, target creature loses all abilities and has base power and toughness 0/1."
  ]

def ovinomancer : CardDef :=
  fromOracle [
    "Ovinomancer",
    "{2}{U}",
    "Creature — Human Wizard",
    "0/1",
    "When this creature enters, sacrifice it unless you return three basic lands you control to their owner's hand.",
    "{T}, Return this creature to its owner's hand: Destroy target creature. It can't be regenerated. That creature's controller creates a 0/1 green Sheep creature token."
  ]

def painSuffering : CardDef :=
  fromOracle [
    "Pain",
    "{B}",
    "Sorcery",
    "Target player discards a card.",
    "//SPLIT//",
    "Suffering",
    "{3}{R}",
    "Sorcery",
    "Destroy target land."
  ]

def pashalikMons : CardDef :=
  fromOracle [
    "Pashalik Mons",
    "{2}{R}",
    "Legendary Creature — Goblin Warrior",
    "2/2",
    "Whenever Pashalik Mons or another Goblin you control dies, Pashalik Mons deals 1 damage to any target.",
    "{3}{R}, Sacrifice a Goblin: Create two 1/1 red Goblin creature tokens."
  ]

def penumbraBobcat : CardDef :=
  fromOracle [
    "Penumbra Bobcat",
    "{2}{G}",
    "Creature — Cat",
    "2/1",
    "When this creature dies, create a 2/1 black Cat creature token."
  ]

def peregrineDrake : CardDef :=
  fromOracle [
    "Peregrine Drake",
    "{4}{U}",
    "Creature — Drake",
    "2/3",
    "Flying",
    "When this creature enters, untap up to five lands."
  ]

def phantomFlock : CardDef :=
  fromOracle [
    "Phantom Flock",
    "{3}{W}{W}",
    "Creature — Bird Soldier Spirit",
    "0/0",
    "Flying",
    "This creature enters with three +1/+1 counters on it.",
    "If damage would be dealt to this creature, prevent that damage. Remove a +1/+1 counter from this creature."
  ]

def phantomNishoba : CardDef :=
  fromOracle [
    "Phantom Nishoba",
    "{5}{G}{W}",
    "Creature — Cat Beast Spirit",
    "0/0",
    "Trample",
    "This creature enters with seven +1/+1 counters on it.",
    "Whenever this creature deals damage, you gain that much life.",
    "If damage would be dealt to this creature, prevent that damage. Remove a +1/+1 counter from this creature."
  ]

def phyrexianDebaser : CardDef :=
  fromOracle [
    "Phyrexian Debaser",
    "{3}{B}",
    "Creature — Phyrexian Carrier",
    "2/2",
    "Flying",
    "{T}, Sacrifice this creature: Target creature gets -2/-2 until end of turn."
  ]

def phyrexianScuta : CardDef :=
  fromOracle [
    "Phyrexian Scuta",
    "{3}{B}",
    "Creature — Phyrexian Zombie",
    "3/3",
    "Kicker—Pay 3 life. (You may pay 3 life in addition to any other costs as you cast this spell.)",
    "If this creature was kicked, it enters with two +1/+1 counters on it."
  ]

def pollutedMire : CardDef :=
  fromOracle [
    "Polluted Mire",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B}.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def primalBoost : CardDef :=
  fromOracle [
    "Primal Boost",
    "{2}{G}",
    "Instant",
    "Target creature gets +4/+4 until end of turn.",
    "Cycling {2}{G} ({2}{G}, Discard this card: Draw a card.)",
    "When you cycle this card, you may have target creature get +1/+1 until end of turn."
  ]

def pyreZombie : CardDef :=
  fromOracle [
    "Pyre Zombie",
    "{1}{B}{R}",
    "Creature — Zombie",
    "2/1",
    "At the beginning of your upkeep, if this card is in your graveyard, you may pay {1}{B}{B}. If you do, return it to your hand.",
    "{1}{R}{R}, Sacrifice this creature: It deals 2 damage to any target."
  ]

def quicksilverDagger : CardDef :=
  fromOracle [
    "Quicksilver Dagger",
    "{1}{U}{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has \"{T}: This creature deals 1 damage to target player or planeswalker. You draw a card.\""
  ]

def radhaHeirToKeld : CardDef :=
  fromOracle [
    "Radha, Heir to Keld",
    "{R}{G}",
    "Legendary Creature — Elf Warrior",
    "2/2",
    "Whenever Radha attacks, you may add {R}{R}.",
    "{T}: Add {G}."
  ]

def radiantsJudgment : CardDef :=
  fromOracle [
    "Radiant's Judgment",
    "{2}{W}",
    "Instant",
    "Destroy target creature with power 4 or greater.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def recoil : CardDef :=
  fromOracle [
    "Recoil",
    "{1}{U}{B}",
    "Instant",
    "Return target permanent to its owner's hand. Then that player discards a card."
  ]

def remedy : CardDef :=
  fromOracle [
    "Remedy",
    "{1}{W}",
    "Instant",
    "Prevent the next 5 damage that would be dealt this turn to any number of targets, divided as you choose."
  ]

def renewedFaith : CardDef :=
  fromOracle [
    "Renewed Faith",
    "{2}{W}",
    "Instant",
    "You gain 6 life.",
    "Cycling {1}{W} ({1}{W}, Discard this card: Draw a card.)",
    "When you cycle this card, you may gain 2 life."
  ]

def ridgetopRaptor : CardDef :=
  fromOracle [
    "Ridgetop Raptor",
    "{3}{R}",
    "Creature — Dinosaur Beast",
    "2/1",
    "Double strike (This creature deals both first-strike and regular combat damage.)"
  ]

def rithsGrove : CardDef :=
  fromOracle [
    "Rith's Grove",
    "Land — Lair",
    "When this land enters, sacrifice it unless you return a non-Lair land you control to its owner's hand.",
    "{T}: Add {R}, {G}, or {W}."
  ]

def rithTheAwakener : CardDef :=
  fromOracle [
    "Rith, the Awakener",
    "{3}{R}{G}{W}",
    "Legendary Creature — Dragon",
    "6/6",
    "Flying",
    "Whenever Rith deals combat damage to a player, you may pay {2}{G}. If you do, choose a color, then create a 1/1 green Saproling creature token for each permanent of that color."
  ]

def sandstorm : CardDef :=
  fromOracle [
    "Sandstorm",
    "{G}",
    "Instant",
    "Sandstorm deals 1 damage to each attacking creature."
  ]

def saprolingSymbiosis : CardDef :=
  fromOracle [
    "Saproling Symbiosis",
    "{3}{G}",
    "Sorcery",
    "You may cast this spell as though it had flash if you pay {2} more to cast it. (You may cast it any time you could cast an instant.)",
    "Create a 1/1 green Saproling creature token for each creature you control."
  ]

def sawtoothLoon : CardDef :=
  fromOracle [
    "Sawtooth Loon",
    "{2}{W}{U}",
    "Creature — Bird",
    "2/2",
    "Flying",
    "When this creature enters, return a white or blue creature you control to its owner's hand.",
    "When this creature enters, draw two cards, then put two cards from your hand on the bottom of your library."
  ]

def serraAvatar : CardDef :=
  fromOracle [
    "Serra Avatar",
    "{4}{W}{W}{W}",
    "Creature — Avatar",
    "*/*",
    "Serra Avatar's power and toughness are each equal to your life total.",
    "When Serra Avatar is put into a graveyard from anywhere, shuffle it into its owner's library."
  ]

def setonsDesire : CardDef :=
  fromOracle [
    "Seton's Desire",
    "{2}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2.",
    "Threshold — As long as there are seven or more cards in your graveyard, all creatures able to block enchanted creature do so."
  ]

def skirkProspector : CardDef :=
  fromOracle [
    "Skirk Prospector",
    "{R}",
    "Creature — Goblin",
    "1/1",
    "Sacrifice a Goblin: Add {R}."
  ]

def slipperyKarst : CardDef :=
  fromOracle [
    "Slippery Karst",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G}.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def smolderingCrater : CardDef :=
  fromOracle [
    "Smoldering Crater",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R}.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def solkanarTheSwampKing : CardDef :=
  fromOracle [
    "Sol'kanar the Swamp King",
    "{2}{U}{B}{R}",
    "Legendary Creature — Demon",
    "5/5",
    "Swampwalk (This creature can't be blocked as long as defending player controls a Swamp.)",
    "Whenever a player casts a black spell, you gain 1 life."
  ]

def solarBlast : CardDef :=
  fromOracle [
    "Solar Blast",
    "{3}{R}",
    "Instant",
    "Solar Blast deals 3 damage to any target.",
    "Cycling {1}{R}{R} ({1}{R}{R}, Discard this card: Draw a card.)",
    "When you cycle this card, you may have it deal 1 damage to any target."
  ]

def sparkSpray : CardDef :=
  fromOracle [
    "Spark Spray",
    "{R}",
    "Instant",
    "Spark Spray deals 1 damage to any target.",
    "Cycling {R} ({R}, Discard this card: Draw a card.)"
  ]

def spectralLynx : CardDef :=
  fromOracle [
    "Spectral Lynx",
    "{1}{W}",
    "Creature — Cat Spirit",
    "2/1",
    "Protection from green",
    "{B}: Regenerate this creature."
  ]

def spinalEmbrace : CardDef :=
  fromOracle [
    "Spinal Embrace",
    "{3}{U}{U}{B}",
    "Instant",
    "Cast this spell only during combat.",
    "Untap target creature you don't control and gain control of it. It gains haste until end of turn. At the beginning of the next end step, sacrifice it. If you do, you gain life equal to its toughness."
  ]

def spiritLink : CardDef :=
  fromOracle [
    "Spirit Link",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature (Target a creature as you cast this. This card enters attached to that creature.)",
    "Whenever enchanted creature deals damage, you gain that much life."
  ]

def spiritmonger : CardDef :=
  fromOracle [
    "Spiritmonger",
    "{3}{B}{G}",
    "Creature — Beast",
    "6/6",
    "Whenever this creature deals damage to a creature, put a +1/+1 counter on this creature.",
    "{B}: Regenerate this creature.",
    "{G}: This creature becomes the color of your choice until end of turn."
  ]

def spiteMalice : CardDef :=
  fromOracle [
    "Spite",
    "{3}{U}",
    "Instant",
    "Counter target noncreature spell.",
    "//SPLIT//",
    "Malice",
    "{3}{B}",
    "Instant",
    "Destroy target nonblack creature. It can't be regenerated."
  ]

def standDeliver : CardDef :=
  fromOracle [
    "Stand",
    "{W}",
    "Instant",
    "Prevent the next 2 damage that would be dealt to target creature this turn.",
    "//SPLIT//",
    "Deliver",
    "{2}{U}",
    "Instant",
    "Return target permanent to its owner's hand."
  ]

def stonewoodInvoker : CardDef :=
  fromOracle [
    "Stonewood Invoker",
    "{1}{G}",
    "Creature — Elf Mutant",
    "2/2",
    "{7}{G}: This creature gets +5/+5 until end of turn."
  ]

def stormEntity : CardDef :=
  fromOracle [
    "Storm Entity",
    "{1}{R}",
    "Creature — Elemental",
    "1/1",
    "Haste",
    "This creature enters with a +1/+1 counter on it for each other spell cast this turn."
  ]

def subterraneanScout : CardDef :=
  fromOracle [
    "Subterranean Scout",
    "{1}{R}",
    "Creature — Goblin Scout",
    "2/1",
    "When this creature enters, target creature with power 2 or less can't be blocked this turn."
  ]

def sulfuricVortex : CardDef :=
  fromOracle [
    "Sulfuric Vortex",
    "{1}{R}{R}",
    "Enchantment",
    "At the beginning of each player's upkeep, this enchantment deals 2 damage to that player.",
    "If a player would gain life, that player gains no life instead."
  ]

def sunClasp : CardDef :=
  fromOracle [
    "Sun Clasp",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+3.",
    "{W}: Return enchanted creature to its owner's hand."
  ]

def suqataLancer : CardDef :=
  fromOracle [
    "Suq'Ata Lancer",
    "{2}{R}",
    "Creature — Human Knight",
    "2/2",
    "Haste",
    "Flanking (Whenever a creature without flanking blocks this creature, the blocking creature gets -1/-1 until end of turn.)"
  ]

def symbioticBeast : CardDef :=
  fromOracle [
    "Symbiotic Beast",
    "{4}{G}{G}",
    "Creature — Insect Beast",
    "4/4",
    "When this creature dies, create four 1/1 green Insect creature tokens."
  ]

def terminalMoraine : CardDef :=
  fromOracle [
    "Terminal Moraine",
    "Land",
    "{T}: Add {C}.",
    "{2}, {T}, Sacrifice this land: Search your library for a basic land card, put that card onto the battlefield tapped, then shuffle."
  ]

def terravore : CardDef :=
  fromOracle [
    "Terravore",
    "{1}{G}{G}",
    "Creature — Lhurgoyf",
    "*/*",
    "Trample",
    "Terravore's power and toughness are each equal to the number of land cards in all graveyards."
  ]

def terror : CardDef :=
  fromOracle [
    "Terror",
    "{1}{B}",
    "Instant",
    "Destroy target nonartifact, nonblack creature. It can't be regenerated."
  ]

def testOfEndurance : CardDef :=
  fromOracle [
    "Test of Endurance",
    "{2}{W}{W}",
    "Enchantment",
    "At the beginning of your upkeep, if you have 50 or more life, you win the game."
  ]

def thievingMagpie : CardDef :=
  fromOracle [
    "Thieving Magpie",
    "{2}{U}{U}",
    "Creature — Bird",
    "1/3",
    "Flying (This creature can't be blocked except by creatures with flying or reach.)",
    "Whenever this creature deals damage to an opponent, draw a card."
  ]

def thranGolem : CardDef :=
  fromOracle [
    "Thran Golem",
    "{5}",
    "Artifact Creature — Golem",
    "3/3",
    "As long as this creature is enchanted, it gets +2/+2 and has flying, first strike, and trample."
  ]

def tianaShipsCaretaker : CardDef :=
  fromOracle [
    "Tiana, Ship's Caretaker",
    "{3}{R}{W}",
    "Legendary Creature — Angel Artificer",
    "3/3",
    "Flying, first strike",
    "Whenever an Aura or Equipment you control is put into a graveyard from the battlefield, you may return that card to its owner's hand at the beginning of the next end step."
  ]

def timeStretch : CardDef :=
  fromOracle [
    "Time Stretch",
    "{8}{U}{U}",
    "Sorcery",
    "Target player takes two extra turns after this one."
  ]

def trevasRuins : CardDef :=
  fromOracle [
    "Treva's Ruins",
    "Land — Lair",
    "When this land enters, sacrifice it unless you return a non-Lair land you control to its owner's hand.",
    "{T}: Add {G}, {W}, or {U}."
  ]

def twistedExperiment : CardDef :=
  fromOracle [
    "Twisted Experiment",
    "{1}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +3/-1."
  ]

def umbilicus : CardDef :=
  fromOracle [
    "Umbilicus",
    "{4}",
    "Artifact",
    "At the beginning of each player's upkeep, that player may pay 2 life. If they don't, they return a permanent they control to its owner's hand."
  ]

def undeadGladiator : CardDef :=
  fromOracle [
    "Undead Gladiator",
    "{1}{B}{B}",
    "Creature — Zombie Barbarian",
    "3/1",
    "{1}{B}, Discard a card: Return this card from your graveyard to your hand. Activate only during your upkeep.",
    "Cycling {1}{B} ({1}{B}, Discard this card: Draw a card.)"
  ]

def undyingRage : CardDef :=
  fromOracle [
    "Undying Rage",
    "{2}{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and can't block.",
    "When this Aura is put into a graveyard from the battlefield, return it to its owner's hand."
  ]

def urborgSyphonMage : CardDef :=
  fromOracle [
    "Urborg Syphon-Mage",
    "{2}{B}",
    "Creature — Human Spellshaper",
    "2/2",
    "{2}{B}, {T}, Discard a card: Each other player loses 2 life. You gain life equal to the life lost this way."
  ]

def urborgUprising : CardDef :=
  fromOracle [
    "Urborg Uprising",
    "{4}{B}",
    "Sorcery",
    "Return up to two target creature cards from your graveyard to your hand.",
    "Draw a card."
  ]

def urzasBlueprints : CardDef :=
  fromOracle [
    "Urza's Blueprints",
    "{6}",
    "Artifact",
    "Echo {6} (At the beginning of your upkeep, if this came under your control since the beginning of your last upkeep, sacrifice it unless you pay its echo cost.)",
    "{T}: Draw a card."
  ]

def veiledSerpent : CardDef :=
  fromOracle [
    "Veiled Serpent",
    "{2}{U}",
    "Enchantment",
    "When an opponent casts a spell, if this permanent is an enchantment, it becomes a 4/4 Serpent creature with \"This creature can't attack unless defending player controls an Island.\"",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def vexingSphinx : CardDef :=
  fromOracle [
    "Vexing Sphinx",
    "{1}{U}{U}",
    "Creature — Sphinx",
    "4/4",
    "Flying",
    "Cumulative upkeep—Discard a card. (At the beginning of your upkeep, put an age counter on this permanent, then sacrifice it unless you pay its upkeep cost for each age counter on it.)",
    "When this creature dies, draw a card for each age counter on it."
  ]

def vigilantSentry : CardDef :=
  fromOracle [
    "Vigilant Sentry",
    "{1}{W}{W}",
    "Creature — Human Nomad",
    "2/2",
    "Threshold — As long as there are seven or more cards in your graveyard, this creature gets +1/+1 and has \"{T}: Target attacking or blocking creature gets +3/+3 until end of turn.\""
  ]

def voiceOfAll : CardDef :=
  fromOracle [
    "Voice of All",
    "{2}{W}{W}",
    "Creature — Angel",
    "2/2",
    "Flying",
    "As this creature enters, choose a color.",
    "This creature has protection from the chosen color."
  ]

def wallOfJunk : CardDef :=
  fromOracle [
    "Wall of Junk",
    "{2}",
    "Artifact Creature — Wall",
    "0/7",
    "Defender (This creature can't attack.)",
    "When this creature blocks, return it to its owner's hand at end of combat. (Return it only if it's on the battlefield.)"
  ]

def waxWane : CardDef :=
  fromOracle [
    "Wax",
    "{G}",
    "Instant",
    "Target creature gets +2/+2 until end of turn.",
    "//SPLIT//",
    "Wane",
    "{W}",
    "Instant",
    "Destroy target enchantment."
  ]

def werebear : CardDef :=
  fromOracle [
    "Werebear",
    "{1}{G}",
    "Creature — Human Bear Druid",
    "1/1",
    "{T}: Add {G}.",
    "Threshold — This creature gets +3/+3 as long as there are seven or more cards in your graveyard."
  ]

def whitemaneLion : CardDef :=
  fromOracle [
    "Whitemane Lion",
    "{1}{W}",
    "Creature — Cat",
    "2/2",
    "Flash",
    "When this creature enters, return a creature you control to its owner's hand."
  ]

def wildDogs : CardDef :=
  fromOracle [
    "Wild Dogs",
    "{G}",
    "Creature — Dog",
    "2/1",
    "At the beginning of your upkeep, if a player has more life than each other player, the player with the most life gains control of this creature.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def worldgorgerDragon : CardDef :=
  fromOracle [
    "Worldgorger Dragon",
    "{3}{R}{R}{R}",
    "Creature — Nightmare Dragon",
    "7/7",
    "Flying, trample",
    "When this creature enters, exile all other permanents you control.",
    "When this creature leaves the battlefield, return the exiled cards to the battlefield under their owners' control."
  ]

def wormfangDrake : CardDef :=
  fromOracle [
    "Wormfang Drake",
    "{2}{U}",
    "Creature — Nightmare Drake",
    "3/4",
    "Flying",
    "When this creature enters, sacrifice it unless you exile a creature you control other than this creature.",
    "When this creature leaves the battlefield, return the exiled card to the battlefield under its owner's control."
  ]

def wretchedAnurid : CardDef :=
  fromOracle [
    "Wretched Anurid",
    "{1}{B}",
    "Creature — Zombie Frog Beast",
    "3/3",
    "Whenever another creature enters, you lose 1 life."
  ]

def xiraArien : CardDef :=
  fromOracle [
    "Xira Arien",
    "{B}{R}{G}",
    "Legendary Creature — Insect Wizard",
    "1/2",
    "Flying",
    "{B}{R}{G}, {T}: Target player draws a card."
  ]

def zombieInfestation : CardDef :=
  fromOracle [
    "Zombie Infestation",
    "{1}{B}",
    "Enchantment",
    "Discard two cards: Create a 2/2 black Zombie creature token."
  ]

def zurTheEnchanter : CardDef :=
  fromOracle [
    "Zur the Enchanter",
    "{1}{W}{U}{B}",
    "Legendary Creature — Human Wizard",
    "1/4",
    "Flying",
    "Whenever Zur attacks, you may search your library for an enchantment card with mana value 3 or less, put it onto the battlefield, then shuffle."
  ]

/-- Every unique playable card in *Dominaria Remastered* (DMR). -/
@[irreducible, noinline] def dominariaRemasteredCards : Array CardDef := #[
  absorb,
  aquamoeba,
  arboria,
  arcadesSabboth,
  arcanisTheOmnipotent,
  assaultBattery,
  auramancer,
  avarax,
  avenFateshaper,
  avenFisher,
  battleScreech,
  battlefieldScrounger,
  birdsOfParadise,
  bodySnatcher,
  breakAsunder,
  cacklingFiend,
  callOfTheHerd,
  chainLightning,
  chainersEdict,
  chainerDementiaMaster,
  circularLogic,
  clericOfTheForwardOrder,
  clifftopRetreat,
  cloudOfFaeries,
  coalStoker,
  confiscate,
  congregate,
  counterspell,
  crawlspace,
  cropRotation,
  crosissCatacombs,
  crypticGateway,
  dampingSphere,
  darigaazsCaldera,
  darkDepths,
  darkWithering,
  deadapult,
  deadwoodTreefolk,
  decimate,
  deepAnalysis,
  denizenOfTheDeep,
  divineSacrament,
  dodecapod,
  dragonBlood,
  dragonEngine,
  dragonWhelp,
  dralnusCrusade,
  dreadReturn,
  driftingMeadow,
  dromarsCavern,
  duress,
  elvishAberration,
  elvishSpiritGuide,
  emberBeast,
  emeraldCharm,
  emptyTheWarrens,
  enlightenedTutor,
  entomb,
  evilEyeOfOrmsByGore,
  exploration,
  faadiyahSeer,
  facelessButcher,
  factOrFiction,
  festeringGoblin,
  fireIce,
  fireblast,
  flametongueKavu,
  fleshReaver,
  floodgate,
  forceOfWill,
  forest,
  forgottenAncient,
  franticSearch,
  gamble,
  gamekeeper,
  gauntletOfPower,
  gempalmIncinerator,
  gemstoneMine,
  gerrardsVerdict,
  giantSpider,
  glintwingInvoker,
  glory,
  goblinMatron,
  goblinMedics,
  goblinTurncoat,
  grapeshot,
  griffinGuide,
  grimLavamancer,
  helmOfAwakening,
  hermeticStudy,
  highTide,
  hinterlandHarbor,
  horseshoeCrab,
  howlFromBeyond,
  huntingGrounds,
  hyalopterousLemure,
  icatianJavelineers,
  ichorSlick,
  icyManipulator,
  illusionReality,
  improvisedArmor,
  impulse,
  invigoratingBoon,
  island,
  isolatedChapel,
  jalumTome,
  jestersCap,
  jolraelMwonvuliRecluse,
  juggernaut,
  kamahlFistOfKrosa,
  kavuPrimarch,
  kjeldoranGargoyle,
  krosanRestorer,
  lastChance,
  leadenFists,
  legacyWeapon,
  lieutenantKirtar,
  lifeDeath,
  lightningReflexes,
  lightningRift,
  lotusBlossom,
  lull,
  lyraDawnbringer,
  macetailHystrodon,
  manOWar,
  mazeOfIth,
  mesaEnchantress,
  millikin,
  mindStone,
  mindslicer,
  mishrasFactory,
  moggWarMarshal,
  momentaryBlink,
  mountain,
  mysticEnforcer,
  mysticRemora,
  mysticZealot,
  mysticalTutor,
  nantukoMonastery,
  nantukoShade,
  naturesLore,
  necrosavant,
  nightDay,
  nightscapeFamiliar,
  noMercy,
  nomadDecoy,
  nutCollector,
  obsessiveSearch,
  opposition,
  orderChaos,
  orimsThunder,
  ornithopter,
  overmaster,
  oversoldCemetery,
  ovinize,
  ovinomancer,
  pacifism,
  painSuffering,
  pashalikMons,
  penumbraBobcat,
  peregrineDrake,
  phantomFlock,
  phantomNishoba,
  phyrexianDebaser,
  phyrexianGhoul,
  phyrexianRager,
  phyrexianScuta,
  plains,
  pollutedMire,
  primalBoost,
  pyreZombie,
  quicksilverDagger,
  radhaHeirToKeld,
  radiantsJudgment,
  recoil,
  remedy,
  remoteIsle,
  renewedFaith,
  ridgetopRaptor,
  rithsGrove,
  rithTheAwakener,
  royalAssassin,
  sandstorm,
  saprolingSymbiosis,
  savannahLions,
  sawtoothLoon,
  serraAngel,
  serraAvatar,
  setonsDesire,
  sevinnesReclamation,
  shivanDragon,
  siegeGangCommander,
  skirkProspector,
  sliceAndDice,
  slipperyKarst,
  smolderingCrater,
  snap,
  sneakAttack,
  solkanarTheSwampKing,
  solarBlast,
  sparkSpray,
  spectralLynx,
  spinalEmbrace,
  spiritLink,
  spiritmonger,
  spiteMalice,
  squirrelNest,
  standDeliver,
  stonewoodInvoker,
  stormEntity,
  streetWraith,
  strokeOfGenius,
  subterraneanScout,
  sulfurFalls,
  sulfuricVortex,
  sunClasp,
  suqataLancer,
  swamp,
  swordsToPlowshares,
  sylvanLibrary,
  symbioticBeast,
  tatyovaBenthicDruid,
  terminalMoraine,
  terravore,
  terror,
  testOfEndurance,
  thievingMagpie,
  thranGolem,
  tianaShipsCaretaker,
  timeStretch,
  tormodsCrypt,
  trevasRuins,
  triskelion,
  turnabout,
  twistedExperiment,
  umbilicus,
  undeadGladiator,
  undyingRage,
  urborgSyphonMage,
  urborgUprising,
  urzasBlueprints,
  urzasIncubator,
  urzaLordHighArtificer,
  valdukKeeperOfTheFlame,
  vampiricTutor,
  veiledSerpent,
  vexingSphinx,
  vigilantSentry,
  voiceOfAll,
  wallOfJunk,
  waxWane,
  werebear,
  whitemaneLion,
  wildDogs,
  wildGrowth,
  windbornMuse,
  woodlandCemetery,
  worldgorgerDragon,
  worldlyTutor,
  wormfangDrake,
  wrathOfGod,
  wretchedAnurid,
  xiraArien,
  yawgmothThranPhysician,
  zombieInfestation,
  zurTheEnchanter
]

end Mtg.Engine.Catalog
