import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.CommanderMasters
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.Fallout
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarthCommander
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.LostCavernsOfIxalanCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionBreakingNews
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Catalog.WildsOfEldraineCommander

/-!
# March of the Machine Commander catalog

Oracle characteristics for every unique playable card in *March of the
Machine Commander* (MOC). Each new card is defined by its official Gatherer
Oracle text, and every rules line is modeled: no card keeps a line as
printed text. Reprints already defined in earlier catalog modules are
reused directly.

Source: Gatherer set `MOC` (https://gatherer.wizards.com/sets/MOC; 457 English
entries across 450 collector numbers deduplicating to 388 unique playable
Oracle cards: 193 new cards (143 regular/Commander cards plus 50 Planechase
cards), plus 195 reprints).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def abzanBattlePriest : CardDef :=
  fromOracle [
    "Abzan Battle Priest",
    "{3}{W}",
    "Creature — Human Cleric",
    "3/2",
    "Outlast {W} ({W}, {T}: Put a +1/+1 counter on this creature. Outlast only as a sorcery.)",
    "Each creature you control with a +1/+1 counter on it has lifelink."
  ]

def abzanFalconer : CardDef :=
  fromOracle [
    "Abzan Falconer",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/3",
    "Outlast {W} ({W}, {T}: Put a +1/+1 counter on this creature. Outlast only as a sorcery.)",
    "Each creature you control with a +1/+1 counter on it has flying."
  ]

def acclaimedContender : CardDef :=
  fromOracle [
    "Acclaimed Contender",
    "{2}{W}",
    "Creature — Human Knight",
    "3/3",
    "When this creature enters, if you control another Knight, look at the top five cards of your library. You may reveal a Knight, Aura, Equipment, or legendary artifact card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def aidFromTheCowl : CardDef :=
  fromOracle [
    "Aid from the Cowl",
    "{3}{G}{G}",
    "Enchantment",
    "Revolt — At the beginning of your end step, if a permanent left the battlefield under your control this turn, reveal the top card of your library. If it's a permanent card, you may put it onto the battlefield. Otherwise, you may put it on the bottom of your library."
  ]

def angelOfSalvation : CardDef :=
  fromOracle [
    "Angel of Salvation",
    "{6}{W}{W}",
    "Creature — Angel",
    "5/5",
    "Flash; convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Flying",
    "When this creature enters, prevent the next 5 damage that would be dealt this turn to any number of targets, divided as you choose."
  ]

def arvadTheCursed : CardDef :=
  fromOracle [
    "Arvad the Cursed",
    "{3}{W}{B}",
    "Legendary Creature — Vampire Knight",
    "3/3",
    "Deathtouch, lifelink",
    "Other legendary creatures you control get +2/+2."
  ]

def beginTheInvasion : CardDef :=
  fromOracle [
    "Begin the Invasion",
    "{X}{W}{U}{B}{R}{G}",
    "Sorcery",
    "Search your library for up to X battle cards with different names, put them onto the battlefield, then shuffle."
  ]

def blightTitan : CardDef :=
  fromOracle [
    "Blight Titan",
    "{4}{B}{B}",
    "Creature — Phyrexian Giant",
    "6/6",
    "Deathtouch",
    "Whenever this creature enters or attacks, mill two cards, then incubate X, where X is the number of creature cards in your graveyard. (Create an Incubator token with X +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def bloodhillBastion : CardDef :=
  fromOracle [
    "Bloodhill Bastion",
    "Plane — Equilor",
    "Whenever a creature enters, it gains double strike and haste until end of turn.",
    "Whenever chaos ensues, exile target nontoken creature you control, then return it to the battlefield under your control."
  ]

def bloodlinePretender : CardDef :=
  fromOracle [
    "Bloodline Pretender",
    "{3}",
    "Artifact Creature — Shapeshifter",
    "2/2",
    "Changeling (This card is every creature type.)",
    "As this creature enters, choose a creature type.",
    "Whenever another creature you control of the chosen type enters, put a +1/+1 counter on this creature."
  ]

def boneShredder : CardDef :=
  fromOracle [
    "Bone Shredder",
    "{2}{B}",
    "Creature — Phyrexian Minion",
    "1/1",
    "Flying",
    "Echo {2}{B} (At the beginning of your upkeep, if this came under your control since the beginning of your last upkeep, sacrifice it unless you pay its echo cost.)",
    "When this creature enters, destroy target nonartifact, nonblack creature."
  ]

def bretagardStronghold : CardDef :=
  fromOracle [
    "Bretagard Stronghold",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G}.",
    "{G}{W}{W}, {T}, Sacrifice this land: Put a +1/+1 counter on each of up to two target creatures you control. They gain vigilance and lifelink until end of turn. Activate only as a sorcery."
  ]

def brightPalmSoulAwakener : CardDef :=
  fromOracle [
    "Bright-Palm, Soul Awakener",
    "{1}{R}{G}{W}",
    "Legendary Creature — Fox Shaman",
    "4/3",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "Whenever this creature attacks, double the number of +1/+1 counters on target creature. That creature can't be blocked by creatures with power 2 or less this turn."
  ]

def brimazBlightOfOreskos : CardDef :=
  fromOracle [
    "Brimaz, Blight of Oreskos",
    "{2}{W}{B}",
    "Legendary Creature — Phyrexian Cat",
    "3/4",
    "Whenever you cast a Phyrexian creature or artifact creature spell, incubate X, where X is that spell's mana value. (Create an Incubator token with X +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)",
    "At the beginning of each end step, if a Phyrexian died under your control this turn, proliferate."
  ]

def cataclysmicGearhulk : CardDef :=
  fromOracle [
    "Cataclysmic Gearhulk",
    "{3}{W}{W}",
    "Artifact Creature — Construct",
    "4/5",
    "Vigilance",
    "When this creature enters, each player chooses an artifact, a creature, an enchantment, and a planeswalker from among the nonland permanents they control, then sacrifices the rest."
  ]

def championOfLambholt : CardDef :=
  fromOracle [
    "Champion of Lambholt",
    "{1}{G}{G}",
    "Creature — Human Warrior",
    "1/1",
    "Creatures with power less than this creature's power can't block creatures you control.",
    "Whenever another creature you control enters, put a +1/+1 counter on this creature."
  ]

def chantOfVituGhazi : CardDef :=
  fromOracle [
    "Chant of Vitu-Ghazi",
    "{6}{W}{W}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Prevent all damage that would be dealt by creatures this turn. You gain life equal to the damage prevented this way."
  ]

def chaoticAether : CardDef :=
  fromOracle [
    "Chaotic Aether",
    "Phenomenon",
    "When you encounter Chaotic Aether, each blank roll of the planar die is a {CHAOS} roll until a player planeswalks away from a plane. (Then planeswalk away from this phenomenon.)"
  ]

def chivalricAlliance : CardDef :=
  fromOracle [
    "Chivalric Alliance",
    "{1}{W}",
    "Enchantment",
    "Whenever you attack with two or more creatures, draw a card.",
    "{2}, Discard a card: Create a 2/2 white and blue Knight creature token with vigilance."
  ]

def combineChrysalis : CardDef :=
  fromOracle [
    "Combine Chrysalis",
    "{G}{U}",
    "Artifact",
    "Creature tokens you control have flying.",
    "{2}{G}{U}, {T}, Sacrifice a token: Create a 4/4 green Beast creature token. Activate only as a sorcery."
  ]

def conclaveMentor : CardDef :=
  fromOracle [
    "Conclave Mentor",
    "{G}{W}",
    "Creature — Centaur Cleric",
    "2/2",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on that creature instead.",
    "When this creature dies, you gain life equal to its power."
  ]

def conclaveSledgeCaptain : CardDef :=
  fromOracle [
    "Conclave Sledge-Captain",
    "{5}{G}",
    "Creature — Elephant Soldier",
    "4/4",
    "Backup 1, backup 1, backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following abilities until end of turn. Each backup ability triggers separately.)",
    "Trample",
    "Whenever this creature deals combat damage to a player, put that many +1/+1 counters on it."
  ]

def conjurersMantle : CardDef :=
  fromOracle [
    "Conjurer's Mantle",
    "{1}{W}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 and has vigilance.",
    "Whenever equipped creature attacks, look at the top six cards of your library. You may reveal a card that shares a creature type with that creature from among them and put it into your hand. Put the rest on the bottom of your library in a random order.",
    "Equip {1}"
  ]

def constableOfTheRealm : CardDef :=
  fromOracle [
    "Constable of the Realm",
    "{4}{W}",
    "Creature — Giant Soldier",
    "3/3",
    "Renown 2 (When this creature deals combat damage to a player, if it isn't renowned, put two +1/+1 counters on it and it becomes renowned.)",
    "Whenever one or more +1/+1 counters are put on this creature, exile up to one other target nonland permanent until this creature leaves the battlefield."
  ]

def crackOpen : CardDef :=
  fromOracle [
    "Crack Open",
    "{2}{G}",
    "Sorcery",
    "Destroy target artifact or enchantment. Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def cutthroatNegotiator : CardDef :=
  fromOracle [
    "Cutthroat Negotiator",
    "{2}{U}{R}",
    "Creature — Orc Pirate",
    "4/3",
    "Parley — Whenever this creature attacks, each player reveals the top card of their library. For each nonland card revealed this way, you create a tapped Treasure token. Then each player draws a card."
  ]

def darksteelSplicer : CardDef :=
  fromOracle [
    "Darksteel Splicer",
    "{6}{W}",
    "Creature — Phyrexian Artificer",
    "1/1",
    "Whenever this creature or another nontoken Phyrexian you control enters, create X 3/3 colorless Phyrexian Golem artifact creature tokens, where X is the number of opponents you have.",
    "Golems you control have indestructible."
  ]

def deathGreetersChampion : CardDef :=
  fromOracle [
    "Death-Greeter's Champion",
    "{2}{R}",
    "Creature — Human Warrior",
    "2/1",
    "Dash {3}{R} (You may cast this spell for its dash cost. If you do, it gains haste, and it's returned from the battlefield to its owner's hand at the beginning of the next end step.)",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "Double strike"
  ]

def deluxeDragster : CardDef :=
  fromOracle [
    "Deluxe Dragster",
    "{4}{U}",
    "Artifact — Vehicle",
    "4/3",
    "This Vehicle can't be blocked except by Vehicles.",
    "Whenever this Vehicle deals combat damage to a player, you may cast target instant or sorcery card from that player's graveyard without paying its mana cost. If that spell would be put into a graveyard, exile it instead.",
    "Crew 2"
  ]

def dromokasCommand : CardDef :=
  fromOracle [
    "Dromoka's Command",
    "{G}{W}",
    "Instant",
    "Choose two —",
    "• Prevent all damage target instant or sorcery spell would deal this turn.",
    "• Target player sacrifices an enchantment of their choice.",
    "• Put a +1/+1 counter on target creature.",
    "• Target creature you control fights target creature you don't control."
  ]

def duergarHedgeMage : CardDef :=
  fromOracle [
    "Duergar Hedge-Mage",
    "{2}{R/W}",
    "Creature — Dwarf Shaman",
    "2/2",
    "When this creature enters, if you control two or more Mountains, you may destroy target artifact.",
    "When this creature enters, if you control two or more Plains, you may destroy target enchantment."
  ]

def echoStorm : CardDef :=
  fromOracle [
    "Echo Storm",
    "{3}{U}{U}",
    "Sorcery",
    "When you cast this spell, copy it for each time you've cast your commander from the command zone this game. You may choose new targets for the copies.",
    "Create a token that's a copy of target artifact."
  ]

def elendaAndAzor : CardDef :=
  fromOracle [
    "Elenda and Azor",
    "{3}{W}{U}{B}",
    "Legendary Creature — Vampire Knight Sphinx",
    "6/6",
    "Flying, ward {2}",
    "Whenever Elenda and Azor attacks, you may pay {X}{W}{U}{B}. If you do, draw X cards.",
    "At the beginning of each end step, you may pay 4 life. If you do, create a number of 1/1 black Vampire Knight creature tokens with lifelink equal to the number of cards you've drawn this turn."
  ]

def elspethsTalent : CardDef :=
  fromOracle [
    "Elspeth's Talent",
    "{2}{W}{W}",
    "Enchantment — Aura",
    "Enchant planeswalker",
    "Enchanted planeswalker has \"[+1]: Create three 1/1 white Soldier creature tokens.\"",
    "Whenever you activate a loyalty ability of enchanted planeswalker, creatures you control get +2/+2 and gain vigilance until end of turn."
  ]

def emergentWoodwurm : CardDef :=
  fromOracle [
    "Emergent Woodwurm",
    "{6}{G}",
    "Creature — Wurm",
    "4/4",
    "Backup 3 (When this creature enters, put three +1/+1 counters on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "Whenever this creature attacks, look at the top X cards of your library, where X is its power. You may put a permanent card with mana value X or less from among them onto the battlefield. Put the rest on the bottom of your library in a random order."
  ]

def enduringScalelord : CardDef :=
  fromOracle [
    "Enduring Scalelord",
    "{4}{G}{W}",
    "Creature — Dragon",
    "4/4",
    "Flying",
    "Whenever one or more +1/+1 counters are put on another creature you control, you may put a +1/+1 counter on this creature."
  ]

def enigmaRidges : CardDef :=
  fromOracle [
    "Enigma Ridges",
    "Plane — Echoir",
    "When you planeswalk to Enigma Ridges, each player who controls fewer lands than the player who controls the most lands searches their library for a number of basic land cards less than or equal to the difference, reveals them, puts them into their hand, then shuffles.",
    "Whenever chaos ensues, draw a card, then you may put a land card from your hand onto the battlefield."
  ]

def ephemeralShields : CardDef :=
  fromOracle [
    "Ephemeral Shields",
    "{1}{W}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Target creature gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def esper : CardDef :=
  fromOracle [
    "Esper",
    "Plane — Alara",
    "Artifact spells cost {1} less to cast.",
    "Whenever chaos ensues, creatures you control that are white, blue, and/or black become artifacts in addition to their other types until end of turn. Then each artifact creature you control gains vigilance, menace, and lifelink until end of turn."
  ]

def etherswornAdjudicator : CardDef :=
  fromOracle [
    "Ethersworn Adjudicator",
    "{4}{U}",
    "Artifact Creature — Vedalken Knight",
    "4/4",
    "Flying",
    "{1}{W}{B}, {T}: Destroy target creature or enchantment.",
    "{2}{U}: Untap this creature."
  ]

def everquillPhoenix : CardDef :=
  fromOracle [
    "Everquill Phoenix",
    "{2}{R}{R}",
    "Creature — Phoenix",
    "4/4",
    "Mutate {3}{R} (If you cast this spell for its mutate cost, put it over or under target non-Human creature you own. They mutate into the creature on top plus all abilities from under it.)",
    "Flying",
    "Whenever this creature mutates, create a red artifact token named Feather with \"{1}, Sacrifice this token: Return target Phoenix card from your graveyard to the battlefield tapped.\""
  ]

def exciseTheImperfect : CardDef :=
  fromOracle [
    "Excise the Imperfect",
    "{1}{W}{W}",
    "Instant",
    "Exile target nonland permanent. Its controller incubates X, where X is its mana value. (They create an Incubator token with X +1/+1 counters on it and \"{2}: Transform this token.\" It transforms into a 0/0 Phyrexian artifact creature.)"
  ]

def exsanguinatorCavalry : CardDef :=
  fromOracle [
    "Exsanguinator Cavalry",
    "{2}{B}",
    "Creature — Vampire Knight",
    "2/3",
    "Menace, lifelink",
    "Whenever a Knight you control deals combat damage to a player, put a +1/+1 counter on that creature and create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")"
  ]

def falkenrathExterminator : CardDef :=
  fromOracle [
    "Falkenrath Exterminator",
    "{1}{R}",
    "Creature — Vampire Archer",
    "1/1",
    "Whenever this creature deals combat damage to a player, put a +1/+1 counter on it.",
    "{2}{R}: This creature deals damage to target creature equal to the number of +1/+1 counters on this creature."
  ]

def fallowsage : CardDef :=
  fromOracle [
    "Fallowsage",
    "{3}{U}",
    "Creature — Merfolk Wizard",
    "2/2",
    "Whenever this creature becomes tapped, you may draw a card."
  ]

def feldonOfTheThirdPath : CardDef :=
  fromOracle [
    "Feldon of the Third Path",
    "{1}{R}{R}",
    "Legendary Creature — Human Artificer",
    "2/3",
    "{2}{R}, {T}: Create a token that's a copy of target creature card in your graveyard, except it's an artifact in addition to its other types. It gains haste. Sacrifice it at the beginning of the next end step."
  ]

def fertilid : CardDef :=
  fromOracle [
    "Fertilid",
    "{2}{G}",
    "Creature — Elemental",
    "0/0",
    "This creature enters with two +1/+1 counters on it.",
    "{1}{G}, Remove a +1/+1 counter from this creature: Target player searches their library for a basic land card, puts it onto the battlefield tapped, then shuffles."
  ]

def filigreeVector : CardDef :=
  fromOracle [
    "Filigree Vector",
    "{3}{W}",
    "Artifact Creature — Phyrexian Construct",
    "1/1",
    "When this creature enters, put a +1/+1 counter on each of any number of target creatures and a charge counter on each of any number of target artifacts.",
    "{1}, {T}, Sacrifice another artifact: Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def firstSphereGargantua : CardDef :=
  fromOracle [
    "First-Sphere Gargantua",
    "{4}{B}{B}",
    "Creature — Phyrexian Horror",
    "5/4",
    "When this creature enters, you draw a card and you lose 1 life.",
    "Unearth {2}{B} ({2}{B}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def flameshadowConjuring : CardDef :=
  fromOracle [
    "Flameshadow Conjuring",
    "{3}{R}",
    "Enchantment",
    "Whenever a nontoken creature you control enters, you may pay {R}. If you do, create a token that's a copy of that creature. That token gains haste. Exile it at the beginning of the next end step."
  ]

def flightOfEquenauts : CardDef :=
  fromOracle [
    "Flight of Equenauts",
    "{7}{W}",
    "Creature — Human Knight",
    "4/5",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Flying"
  ]

def flockchaserPhantom : CardDef :=
  fromOracle [
    "Flockchaser Phantom",
    "{4}{W}{U}",
    "Creature — Spirit",
    "5/5",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Flying, vigilance",
    "Whenever this creature attacks, the next spell you cast this turn has convoke."
  ]

def foulmireKnight : CardDef :=
  fromOracle [
    "Foulmire Knight",
    "{B}",
    "Creature — Zombie Knight",
    "1/1",
    "Deathtouch",
    "//ADV//",
    "Profane Insight",
    "{2}{B}",
    "Instant — Adventure",
    "You draw a card and you lose 1 life. (Then exile this card. You may cast the creature later from exile.)"
  ]

def fracturedPowerstone : CardDef :=
  fromOracle [
    "Fractured Powerstone",
    "{2}",
    "Artifact",
    "{T}: Add {C}.",
    "{T}: Roll the planar die. Activate only as a sorcery."
  ]

def gavony : CardDef :=
  fromOracle [
    "Gavony",
    "Plane — Innistrad",
    "All creatures have vigilance.",
    "Whenever chaos ensues, creatures you control gain indestructible until end of turn."
  ]

def gavonyTownship : CardDef :=
  fromOracle [
    "Gavony Township",
    "Land",
    "{T}: Add {C}.",
    "{2}{G}{W}, {T}: Put a +1/+1 counter on each creature you control."
  ]

def ghirapur : CardDef :=
  fromOracle [
    "Ghirapur",
    "Plane — Avishkar",
    "At the beginning of combat on your turn, until end of turn, each noncreature, non-Vehicle artifact you control becomes a 5/3 Vehicle in addition to its other types and gains trample, haste, and crew 2.",
    "Whenever chaos ensues, return target noncreature artifact card from your graveyard to your hand."
  ]

def ghirapurAetherGrid : CardDef :=
  fromOracle [
    "Ghirapur Aether Grid",
    "{2}{R}",
    "Enchantment",
    "Tap two untapped artifacts you control: This enchantment deals 1 damage to any target."
  ]

def gimbalGremlinProdigy : CardDef :=
  fromOracle [
    "Gimbal, Gremlin Prodigy",
    "{2}{G}{U}{R}",
    "Legendary Creature — Gremlin Artificer",
    "4/4",
    "Artifact creatures you control have trample.",
    "At the beginning of your end step, create a 0/0 red Gremlin artifact creature token. Put X +1/+1 counters on it, where X is the number of differently named artifact tokens you control."
  ]

def glimmervoidBasin : CardDef :=
  fromOracle [
    "Glimmervoid Basin",
    "Plane — Mirrodin",
    "Whenever a player casts an instant or sorcery spell with a single target, that player copies that spell for each other spell, permanent, card not on the battlefield, and/or player the spell could target. Each copy targets a different one of them.",
    "Whenever chaos ensues, choose target creature. Each player except that creature's controller creates a token that's a copy of that creature."
  ]

def goblinInstigator : CardDef :=
  fromOracle [
    "Goblin Instigator",
    "{1}{R}",
    "Creature — Goblin Rogue",
    "1/1",
    "When this creature enters, create a 1/1 red Goblin creature token."
  ]

def goblinMedics : CardDef :=
  fromOracle [
    "Goblin Medics",
    "{2}{R}",
    "Creature — Goblin Shaman",
    "1/1",
    "Whenever this creature becomes tapped, it deals 1 damage to any target."
  ]

def goldmireBridge : CardDef :=
  fromOracle [
    "Goldmire Bridge",
    "Artifact Land",
    "This land enters tapped.",
    "Indestructible",
    "{T}: Add {W} or {B}."
  ]

def goroGoroAndSatoru : CardDef :=
  fromOracle [
    "Goro-Goro and Satoru",
    "{U}{B}{R}",
    "Legendary Creature — Goblin Human",
    "3/4",
    "Whenever one or more creatures you control that entered this turn deal combat damage to a player, create a 5/5 red Dragon Spirit creature token with flying.",
    "{1}{R}: Creatures you control gain haste until end of turn."
  ]

def groveOfTheDreampods : CardDef :=
  fromOracle [
    "Grove of the Dreampods",
    "Plane — Fabacin",
    "When you planeswalk to Grove of the Dreampods and at the beginning of your upkeep, reveal cards from the top of your library until you reveal a creature card. Put that card onto the battlefield and the rest on the bottom of your library in a random order.",
    "Whenever chaos ensues, return target creature card from your graveyard to the battlefield."
  ]

def haakonStromgaldScourge : CardDef :=
  fromOracle [
    "Haakon, Stromgald Scourge",
    "{1}{B}{B}",
    "Legendary Creature — Zombie Knight",
    "3/3",
    "You may cast this card from your graveyard, but not from anywhere else.",
    "As long as Haakon is on the battlefield, you may cast Knight spells from your graveyard.",
    "When Haakon dies, you lose 2 life."
  ]

def hedronDetonator : CardDef :=
  fromOracle [
    "Hedron Detonator",
    "{2}{R}",
    "Creature — Goblin Artificer",
    "2/3",
    "Whenever an artifact you control enters, this creature deals 1 damage to target opponent.",
    "{T}, Sacrifice two artifacts: Exile the top card of your library. You may play that card this turn."
  ]

def hedronFieldsOfAgadeem : CardDef :=
  fromOracle [
    "Hedron Fields of Agadeem",
    "Plane — Zendikar",
    "Creatures with power 7 or greater can't attack or block.",
    "Whenever chaos ensues, create a 7/7 colorless Eldrazi creature token with annihilator 1. (Whenever it attacks, defending player sacrifices a permanent of their choice.)"
  ]

def hellkiteIgniter : CardDef :=
  fromOracle [
    "Hellkite Igniter",
    "{5}{R}{R}",
    "Creature — Dragon",
    "5/5",
    "Flying, haste",
    "{1}{R}: This creature gets +X/+0 until end of turn, where X is the number of artifacts you control."
  ]

def heraldOfHoofbeats : CardDef :=
  fromOracle [
    "Herald of Hoofbeats",
    "{3}{U}",
    "Creature — Human Knight",
    "3/3",
    "Horsemanship (This creature can't be blocked except by creatures with horsemanship.)",
    "Other Knights you control have horsemanship."
  ]

def highSentinelsOfArashin : CardDef :=
  fromOracle [
    "High Sentinels of Arashin",
    "{3}{W}",
    "Creature — Bird Soldier",
    "3/4",
    "Flying",
    "This creature gets +1/+1 for each other creature you control with a +1/+1 counter on it.",
    "{3}{W}: Put a +1/+1 counter on target creature."
  ]

def hindervines : CardDef :=
  fromOracle [
    "Hindervines",
    "{2}{G}",
    "Instant",
    "Prevent all combat damage that would be dealt this turn by creatures with no +1/+1 counters on them."
  ]

def ichorElixir : CardDef :=
  fromOracle [
    "Ichor Elixir",
    "{4}",
    "Artifact",
    "If you would roll one or more planar dice, instead roll that many planar dice plus one and ignore one.",
    "{T}: Add {C}{C}."
  ]

def improbableAlliance : CardDef :=
  fromOracle [
    "Improbable Alliance",
    "{U}{R}",
    "Enchantment",
    "Whenever you draw your second card each turn, create a 1/1 blue Faerie creature token with flying.",
    "{4}{U}{R}: Draw a card, then discard a card."
  ]

def infernalSovereign : CardDef :=
  fromOracle [
    "Infernal Sovereign",
    "{4}{B}{B}",
    "Creature — Demon",
    "6/6",
    "Flying, trample",
    "Skip your draw step.",
    "Whenever you play a land or cast a spell, you draw a card and you lose 1 life."
  ]

def inysHaen : CardDef :=
  fromOracle [
    "Inys Haen",
    "Plane — Cridhe",
    "When you planeswalk to Inys Haen and at the beginning of your upkeep, mill three cards.",
    "When you planeswalk away from Inys Haen, each player returns all land cards from their graveyard to the battlefield tapped.",
    "Whenever chaos ensues, return target nonland card from your graveyard to your hand."
  ]

def ionStorm : CardDef :=
  fromOracle [
    "Ion Storm",
    "{2}{R}",
    "Enchantment",
    "{1}{R}, Remove a +1/+1 counter or a charge counter from a permanent you control: This enchantment deals 2 damage to any target."
  ]

def isleOfVesuva : CardDef :=
  fromOracle [
    "Isle of Vesuva",
    "Plane — Dominaria",
    "Whenever a nontoken creature enters, its controller creates a token that's a copy of that creature.",
    "Whenever chaos ensues, destroy target creature and all other creatures with the same name as that creature."
  ]

def jund : CardDef :=
  fromOracle [
    "Jund",
    "Plane — Alara",
    "Whenever a player casts a creature spell that's black, red, or green, it gains devour 5. (As that creature enters, you may sacrifice any number of creatures. It enters with five times that many +1/+1 counters on it.)",
    "Whenever chaos ensues, create two 1/1 red Goblin creature tokens."
  ]

def juniperOrderRanger : CardDef :=
  fromOracle [
    "Juniper Order Ranger",
    "{3}{G}{W}",
    "Creature — Human Knight Ranger",
    "2/4",
    "Whenever another creature you control enters, put a +1/+1 counter on that creature and a +1/+1 counter on this creature."
  ]

def kaslaTheBrokenHalo : CardDef :=
  fromOracle [
    "Kasla, the Broken Halo",
    "{3}{U}{R}{W}",
    "Legendary Creature — Angel Ally",
    "5/4",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Flying, vigilance, haste",
    "Whenever you cast another spell that has convoke, scry 2, then draw a card."
  ]

def katildaAndLier : CardDef :=
  fromOracle [
    "Katilda and Lier",
    "{G}{W}{U}",
    "Legendary Creature — Human",
    "3/3",
    "Whenever you cast a Human spell, target instant or sorcery card in your graveyard gains flashback until end of turn. The flashback cost is equal to its mana cost. (You may cast that card from your graveyard for its flashback cost. Then exile it.)"
  ]

def keskitTheFleshSculptor : CardDef :=
  fromOracle [
    "Keskit, the Flesh Sculptor",
    "{2}{B}",
    "Legendary Creature — Phyrexian Human Artificer",
    "1/3",
    "{T}, Sacrifice three other artifacts and/or creatures: Look at the top three cards of your library. Put two of them into your hand and the other into your graveyard.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def ketria : CardDef :=
  fromOracle [
    "Ketria",
    "Plane — Ikoria",
    "When you planeswalk to Ketria and at the beginning of your upkeep, put your choice of a vigilance, menace, or trample counter on target creature you control.",
    "Whenever chaos ensues, exile cards from the top of your library until you exile a nonland permanent card. Put that card onto the battlefield or into your hand."
  ]

def kharashaFoothills : CardDef :=
  fromOracle [
    "Kharasha Foothills",
    "Plane — Mongseng",
    "Whenever a creature you control attacks a player, for each other opponent, you may create a token that's a copy of that creature, tapped and attacking that opponent. Exile those tokens at the beginning of the next end step.",
    "Whenever chaos ensues, you may sacrifice any number of creatures. If you do, Kharasha Foothills deals that much damage to target creature."
  ]

def knightExemplar : CardDef :=
  fromOracle [
    "Knight Exemplar",
    "{1}{W}{W}",
    "Creature — Human Knight",
    "2/2",
    "First strike (This creature deals combat damage before creatures without first strike.)",
    "Other Knight creatures you control get +1/+1 and have indestructible. (Damage and effects that say \"destroy\" don't destroy them.)"
  ]

def knightOfTheLastBreath : CardDef :=
  fromOracle [
    "Knight of the Last Breath",
    "{5}{W}{B}",
    "Creature — Giant Knight",
    "4/4",
    "{3}, Sacrifice another nontoken creature: Create a 1/1 white and black Spirit creature token with flying.",
    "Afterlife 3 (When this creature dies, create three 1/1 white and black Spirit creature tokens with flying.)"
  ]

def knightOfTheWhiteOrchid : CardDef :=
  fromOracle [
    "Knight of the White Orchid",
    "{W}{W}",
    "Creature — Human Knight",
    "2/2",
    "First strike",
    "When this creature enters, if an opponent controls more lands than you, you may search your library for a Plains card, put it onto the battlefield, then shuffle."
  ]

def knightsCharge : CardDef :=
  fromOracle [
    "Knights' Charge",
    "{1}{W}{B}",
    "Enchantment",
    "Whenever a Knight you control attacks, each opponent loses 1 life and you gain 1 life.",
    "{6}{W}{B}, Sacrifice this enchantment: Return all Knight creature cards from your graveyard to the battlefield."
  ]

def knightsOfTheBlackRose : CardDef :=
  fromOracle [
    "Knights of the Black Rose",
    "{3}{W}{B}",
    "Creature — Human Knight",
    "4/4",
    "When this creature enters, you become the monarch.",
    "Whenever an opponent becomes the monarch, if you were the monarch as the turn began, that player loses 2 life and you gain 2 life."
  ]

def krosa : CardDef :=
  fromOracle [
    "Krosa",
    "Plane — Dominaria",
    "All creatures get +2/+2.",
    "Whenever chaos ensues, you may add {W}{U}{B}{R}{G}."
  ]

def lilianasStandardBearer : CardDef :=
  fromOracle [
    "Liliana's Standard Bearer",
    "{2}{B}",
    "Creature — Zombie Knight",
    "3/1",
    "Flash",
    "When this creature enters, draw X cards, where X is the number of creatures that died under your control this turn."
  ]

def lilianasTalent : CardDef :=
  fromOracle [
    "Liliana's Talent",
    "{B}{B}",
    "Enchantment — Aura",
    "Enchant planeswalker",
    "Enchanted planeswalker has \"[−8]: Put all creature cards from all graveyards onto the battlefield under your control.\"",
    "Whenever a creature deals damage to enchanted planeswalker, destroy that creature."
  ]

def littjara : CardDef :=
  fromOracle [
    "Littjara",
    "Plane — Kaldheim",
    "When you planeswalk to Littjara and at the beginning of your upkeep, create a 2/2 blue Shapeshifter creature token with changeling. (It is every creature type.)",
    "Whenever chaos ensues, choose a creature type. Put a +1/+1 counter on each creature you control of that type."
  ]

def locthwainLancer : CardDef :=
  fromOracle [
    "Locthwain Lancer",
    "{4}{B}",
    "Creature — Human Knight",
    "5/5",
    "Menace",
    "Whenever a nontoken Knight you control dies, each opponent loses 1 life and you draw a card."
  ]

def masterSplicer : CardDef :=
  fromOracle [
    "Master Splicer",
    "{3}{W}",
    "Creature — Phyrexian Human Artificer",
    "1/1",
    "When this creature enters, create a 3/3 colorless Phyrexian Golem artifact creature token.",
    "Golems you control get +1/+1."
  ]

def masterfulReplication : CardDef :=
  fromOracle [
    "Masterful Replication",
    "{5}{U}",
    "Instant",
    "Choose one —",
    "• Create two 3/3 colorless Golem artifact creature tokens.",
    "• Choose target artifact you control. Each other artifact you control becomes a copy of that artifact until end of turn."
  ]

def megafloraJungle : CardDef :=
  fromOracle [
    "Megaflora Jungle",
    "Plane — Gargantikar",
    "Each creature with mana value 2 or less gets +2/+2.",
    "Whenever chaos ensues, create a 1/1 green Insect creature token with flying named Butterfly."
  ]

def migratoryRoute : CardDef :=
  fromOracle [
    "Migratory Route",
    "{3}{W}{U}",
    "Sorcery",
    "Create four 1/1 white Bird creature tokens with flying.",
    "Basic landcycling {2} ({2}, Discard this card: Search your library for a basic land card, reveal it, put it into your hand, then shuffle.)"
  ]

def mirrorStyleMaster : CardDef :=
  fromOracle [
    "Mirror-Style Master",
    "{4}{R}{R}",
    "Creature — Human Warrior",
    "3/3",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following ability until end of turn.)",
    "Whenever this creature attacks, for each attacking modified creature you control, create a tapped and attacking token that's a copy of that creature. Exile those tokens at end of combat. (Equipment, Auras you control, and counters are modifications.)"
  ]

def mistmeadowVanisher : CardDef :=
  fromOracle [
    "Mistmeadow Vanisher",
    "{2}{W/U}",
    "Creature — Kithkin Wizard",
    "3/2",
    "Whenever this creature becomes tapped, exile up to one target nonland, nontoken permanent. Return that card to the battlefield under its owner's control at the beginning of the next end step."
  ]

def moiraAndTeshar : CardDef :=
  fromOracle [
    "Moira and Teshar",
    "{3}{W}{B}",
    "Legendary Creature — Phyrexian Spirit Bird",
    "4/5",
    "Flying",
    "Whenever you cast a historic spell, return target nonland permanent card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step. If it would leave the battlefield, exile it instead of putting it anywhere else. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def mutualEpiphany : CardDef :=
  fromOracle [
    "Mutual Epiphany",
    "Phenomenon",
    "When you encounter Mutual Epiphany, each player draws four cards. (Then planeswalk away from this phenomenon.)"
  ]

def naktamun : CardDef :=
  fromOracle [
    "Naktamun",
    "Plane — Amonkhet",
    "Each creature card in your graveyard has embalm. Its embalm cost is equal to its mana cost. (Exile a creature card from your graveyard and pay its embalm cost: Create a token that's a copy of it, except it's a white Zombie in addition to its other types with no mana cost. Embalm only as a sorcery.)",
    "Whenever chaos ensues, you may discard a card. If you do, draw a card."
  ]

def nestingDovehawk : CardDef :=
  fromOracle [
    "Nesting Dovehawk",
    "{3}{W}",
    "Creature — Bird",
    "2/2",
    "Flying",
    "At the beginning of combat on your turn, populate. (Create a token that's a copy of a creature token you control.)",
    "Whenever a creature token you control enters, put a +1/+1 counter on this creature."
  ]

def newArgive : CardDef :=
  fromOracle [
    "New Argive",
    "Plane — Dominaria",
    "Whenever a historic creature you control attacks, it gets +2/+2 until end of turn. (Artifacts, legendaries, and Sagas are historic.)",
    "Whenever chaos ensues, reveal cards from the top of your library until you reveal a historic card. Put that card into your hand and the rest on the bottom of your library in a random order."
  ]

def nornsSeedcore : CardDef :=
  fromOracle [
    "Norn's Seedcore",
    "Plane — New Phyrexia",
    "When you planeswalk to Norn's Seedcore, chaos ensues.",
    "Whenever chaos ensues, reveal cards from the top of your planar deck until you reveal a plane card. Planeswalk to it, except don't planeswalk away from any plane. Put the rest of the revealed cards on the bottom of your planar deck in any order."
  ]

def nyx : CardDef :=
  fromOracle [
    "Nyx",
    "Plane — Theros",
    "Nontoken creatures are enchantments in addition to their other types.",
    "Constellation — Whenever an enchantment you control enters, you gain 1 life.",
    "Whenever chaos ensues, choose a color. Add an amount of mana of that color equal to your devotion to that color."
  ]

def orderOfMidnight : CardDef :=
  fromOracle [
    "Order of Midnight",
    "{1}{B}",
    "Creature — Human Knight",
    "2/2",
    "Flying",
    "This creature can't block.",
    "//ADV//",
    "Alter Fate",
    "{1}{B}",
    "Sorcery — Adventure",
    "Return target creature card from your graveyard to your hand. (Then exile this card. You may cast the creature later from exile.)"
  ]

def orochiColony : CardDef :=
  fromOracle [
    "Orochi Colony",
    "Plane — Kamigawa",
    "Whenever a creature you control deals combat damage to a player, you may search your library for a basic land card, put it onto the battlefield tapped, then shuffle.",
    "Whenever chaos ensues, target creature can't be blocked this turn."
  ]

def orzhovLocket : CardDef :=
  fromOracle [
    "Orzhov Locket",
    "{3}",
    "Artifact",
    "{T}: Add {W} or {B}.",
    "{W/B}{W/B}{W/B}{W/B}, {T}, Sacrifice this artifact: Draw two cards."
  ]

def painDistributor : CardDef :=
  fromOracle [
    "Pain Distributor",
    "{2}{R}",
    "Creature — Devil Citizen",
    "2/3",
    "Menace",
    "Whenever a player casts their first spell each turn, they create a Treasure token.",
    "Whenever an artifact an opponent controls is put into a graveyard from the battlefield, this creature deals 1 damage to that player."
  ]

def paliano : CardDef :=
  fromOracle [
    "Paliano",
    "Plane — Fiora",
    "When one or more creatures you control deal combat damage to a player, if there is no monarch, you become the monarch.",
    "Whenever chaos ensues, create a 1/1 black Assassin creature token with deathtouch and haste."
  ]

def panopticon : CardDef :=
  fromOracle [
    "Panopticon",
    "Plane — Mirrodin",
    "When you planeswalk to Panopticon, draw a card.",
    "At the beginning of your draw step, draw an additional card.",
    "Whenever chaos ensues, draw a card."
  ]

def pathOfTheAnimist : CardDef :=
  fromOracle [
    "Path of the Animist",
    "{3}{G}",
    "Sorcery",
    "Search your library for up to two basic land cards, put them onto the battlefield tapped, then shuffle.",
    "Will of the Planeswalkers — Starting with you, each player votes for planeswalk or chaos. If planeswalk gets more votes, planeswalk. If chaos gets more votes or the vote is tied, chaos ensues."
  ]

def pathOfTheEnigma : CardDef :=
  fromOracle [
    "Path of the Enigma",
    "{4}{U}",
    "Sorcery",
    "Target player draws four cards.",
    "Will of the Planeswalkers — Starting with you, each player votes for planeswalk or chaos. If planeswalk gets more votes, planeswalk. If chaos gets more votes or the vote is tied, chaos ensues."
  ]

def pathOfTheGhosthunter : CardDef :=
  fromOracle [
    "Path of the Ghosthunter",
    "{X}{1}{W}",
    "Sorcery",
    "Create X 1/1 white Spirit creature tokens with flying.",
    "Will of the Planeswalkers — Starting with you, each player votes for planeswalk or chaos. If planeswalk gets more votes, planeswalk. If chaos gets more votes or the vote is tied, chaos ensues."
  ]

def pathOfThePyromancer : CardDef :=
  fromOracle [
    "Path of the Pyromancer",
    "{4}{R}",
    "Sorcery",
    "Discard all the cards in your hand. Add {R} for each card discarded this way, then draw that many cards plus one.",
    "Will of the Planeswalkers — Starting with you, each player votes for planeswalk or chaos. If planeswalk gets more votes, planeswalk. If chaos gets more votes or the vote is tied, chaos ensues."
  ]

def pathOfTheSchemer : CardDef :=
  fromOracle [
    "Path of the Schemer",
    "{4}{B}",
    "Sorcery",
    "Each player mills two cards. Then you put a creature card from a graveyard onto the battlefield under your control. It's an artifact in addition to its other types.",
    "Will of the Planeswalkers — Starting with you, each player votes for planeswalk or chaos. If planeswalk gets more votes, planeswalk. If chaos gets more votes or the vote is tied, chaos ensues."
  ]

def phyrexianDelver : CardDef :=
  fromOracle [
    "Phyrexian Delver",
    "{3}{B}{B}",
    "Creature — Phyrexian Zombie",
    "3/2",
    "When this creature enters, return target creature card from your graveyard to the battlefield. You lose life equal to that card's mana value."
  ]

def phyrexianGhoul : CardDef :=
  fromOracle [
    "Phyrexian Ghoul",
    "{2}{B}",
    "Creature — Phyrexian Zombie",
    "2/2",
    "Sacrifice a creature: This creature gets +2/+2 until end of turn."
  ]

def phyrexianRager : CardDef :=
  fromOracle [
    "Phyrexian Rager",
    "{2}{B}",
    "Creature — Phyrexian Horror",
    "2/2",
    "When this creature enters, you draw a card and you lose 1 life."
  ]

def phyrexianRebirth : CardDef :=
  fromOracle [
    "Phyrexian Rebirth",
    "{4}{W}{W}",
    "Sorcery",
    "Destroy all creatures, then create an X/X colorless Phyrexian Horror artifact creature token, where X is the number of creatures destroyed this way."
  ]

def phyrexianScriptures : CardDef :=
  fromOracle [
    "Phyrexian Scriptures",
    "{2}{B}{B}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Put a +1/+1 counter on up to one target creature. That creature becomes an artifact in addition to its other types.",
    "II — Destroy all nonartifact creatures.",
    "III — Exile all opponents' graveyards."
  ]

def planewideDisaster : CardDef :=
  fromOracle [
    "Planewide Disaster",
    "Phenomenon",
    "When you encounter Planewide Disaster, destroy all creatures. (Then planeswalk away from this phenomenon.)"
  ]

def rashmiAndRagavan : CardDef :=
  fromOracle [
    "Rashmi and Ragavan",
    "{1}{G}{U}{R}",
    "Legendary Creature — Elf Monkey",
    "2/4",
    "Whenever you cast your first spell during each of your turns, exile the top card of target opponent's library and create a Treasure token. Then you may cast the exiled card without paying its mana cost if it's a spell with mana value less than the number of artifacts you control. If you don't cast it this way, you may cast it this turn."
  ]

def realityShaping : CardDef :=
  fromOracle [
    "Reality Shaping",
    "Phenomenon",
    "When you encounter Reality Shaping, starting with you, each player may put a permanent card from their hand onto the battlefield. (Then planeswalk away from this phenomenon.)"
  ]

def replicatingRing : CardDef :=
  fromOracle [
    "Replicating Ring",
    "{3}",
    "Snow Artifact",
    "{T}: Add one mana of any color.",
    "At the beginning of your upkeep, put a night counter on this artifact. Then if it has eight or more night counters on it, remove all of them and create eight colorless snow artifact tokens named Replicated Ring with \"{T}: Add one mana of any color.\""
  ]

def returnToNature : CardDef :=
  fromOracle [
    "Return to Nature",
    "{1}{G}",
    "Instant",
    "Choose one —",
    "• Destroy target artifact.",
    "• Destroy target enchantment.",
    "• Exile target card from a graveyard."
  ]

def riptideIsland : CardDef :=
  fromOracle [
    "Riptide Island",
    "Plane — Dominaria",
    "When you planeswalk to Riptide Island and at the beginning of your upkeep, create two 1/1 colorless Sliver creature tokens.",
    "Whenever chaos ensues, Slivers you control gain haste and get +X/+X until end of turn, where X is the number of Slivers you control."
  ]

def riseAndShine : CardDef :=
  fromOracle [
    "Rise and Shine",
    "{1}{U}",
    "Sorcery",
    "Target noncreature artifact you control becomes a 0/0 artifact creature. Put four +1/+1 counters on each artifact that became a creature this way.",
    "Overload {4}{U}{U} (You may cast this spell for its overload cost. If you do, change \"target\" in its text to \"each.\")"
  ]

def rootOut : CardDef :=
  fromOracle [
    "Root Out",
    "{2}{G}",
    "Sorcery",
    "Destroy target artifact or enchantment.",
    "Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def rowansTalent : CardDef :=
  fromOracle [
    "Rowan's Talent",
    "{2}{R}{R}",
    "Enchantment — Aura",
    "Enchant planeswalker",
    "Enchanted planeswalker has \"[+1]: Up to one target creature gets +2/+0 and gains first strike and trample until end of turn.\"",
    "Whenever you activate a loyalty ability of enchanted planeswalker, copy that ability. You may choose new targets for the copy."
  ]

def saheelisArtistry : CardDef :=
  fromOracle [
    "Saheeli's Artistry",
    "{4}{U}{U}",
    "Sorcery",
    "Choose one or both —",
    "• Create a token that's a copy of target artifact.",
    "• Create a token that's a copy of target creature, except it's an artifact in addition to its other types."
  ]

def saintTraftAndRemKarolus : CardDef :=
  fromOracle [
    "Saint Traft and Rem Karolus",
    "{U}{R}{W}",
    "Legendary Creature — Spirit Human",
    "3/4",
    "Whenever Saint Traft and Rem Karolus becomes tapped, create a 1/1 red Human creature token if this is the first time this ability has resolved this turn. If it's the second time, create a 1/1 blue Spirit creature token with flying. If it's the third time, create a 4/4 white Angel creature token with flying.",
    "Whenever you cast a spell that has convoke, untap Saint Traft and Rem Karolus."
  ]

def sandsteppeWarRiders : CardDef :=
  fromOracle [
    "Sandsteppe War Riders",
    "{3}{G}",
    "Creature — Human Warrior",
    "4/4",
    "Trample",
    "At the beginning of combat on your turn, bolster X, where X is the number of differently named artifact tokens you control. (Choose a creature with the least toughness among creatures you control and put X +1/+1 counters on it.)"
  ]

def schemaThief : CardDef :=
  fromOracle [
    "Schema Thief",
    "{3}{U}",
    "Creature — Vedalken Rogue Artificer",
    "3/3",
    "Flying",
    "Whenever this creature deals combat damage to a player, create a token that's a copy of target artifact that player controls."
  ]

def scrapTrawler : CardDef :=
  fromOracle [
    "Scrap Trawler",
    "{3}",
    "Artifact Creature — Construct",
    "3/2",
    "Whenever this creature dies or another artifact you control is put into a graveyard from the battlefield, return to your hand target artifact card in your graveyard with lesser mana value."
  ]

def sculptingSteel : CardDef :=
  fromOracle [
    "Sculpting Steel",
    "{3}",
    "Artifact",
    "You may have this artifact enter as a copy of any artifact on the battlefield."
  ]

def selesnyaLoftGardens : CardDef :=
  fromOracle [
    "Selesnya Loft Gardens",
    "Plane — Ravnica",
    "If an effect would create one or more tokens, it creates twice that many of those tokens instead.",
    "If an effect would put one or more counters on a permanent, it puts twice that many of those counters on that permanent instead.",
    "Whenever chaos ensues, until end of turn, whenever you tap a land for mana, add one mana of any type that land produced."
  ]

def seraphOfTheMasses : CardDef :=
  fromOracle [
    "Seraph of the Masses",
    "{5}{W}{W}",
    "Creature — Angel",
    "*/*",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Flying",
    "Seraph of the Masses's power and toughness are each equal to the number of creatures you control."
  ]

def shalaiAndHallar : CardDef :=
  fromOracle [
    "Shalai and Hallar",
    "{1}{R}{G}{W}",
    "Legendary Creature — Angel Elf",
    "3/3",
    "Flying, vigilance",
    "Whenever one or more +1/+1 counters are put on a creature you control, Shalai and Hallar deals that much damage to target opponent."
  ]

def shardingSphinx : CardDef :=
  fromOracle [
    "Sharding Sphinx",
    "{4}{U}{U}",
    "Artifact Creature — Sphinx",
    "4/4",
    "Flying",
    "Whenever an artifact creature you control deals combat damage to a player, you may create a 1/1 blue Thopter artifact creature token with flying."
  ]

def shatteredAngel : CardDef :=
  fromOracle [
    "Shattered Angel",
    "{3}{W}{W}",
    "Creature — Phyrexian Angel",
    "3/3",
    "Flying",
    "Whenever a land an opponent controls enters, you may gain 3 life."
  ]

def sidarJabariOfZhalfir : CardDef :=
  fromOracle [
    "Sidar Jabari of Zhalfir",
    "{1}{W}{U}{B}",
    "Legendary Creature — Human Knight",
    "4/3",
    "Eminence — Whenever you attack with one or more Knights, if Sidar Jabari is in the command zone or on the battlefield, draw a card, then discard a card.",
    "Flying, first strike",
    "Whenever Sidar Jabari deals combat damage to a player, return target Knight creature card from your graveyard to the battlefield."
  ]

def sigiledSwordOfValeron : CardDef :=
  fromOracle [
    "Sigiled Sword of Valeron",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+0, has vigilance, and is a Knight in addition to its other types.",
    "Whenever equipped creature attacks, create a 2/2 white Knight creature token with vigilance that's attacking.",
    "Equip {3}"
  ]

def silverwingSquadron : CardDef :=
  fromOracle [
    "Silverwing Squadron",
    "{5}{W}",
    "Creature — Human Knight",
    "*/*",
    "Flying, vigilance",
    "Silverwing Squadron's power and toughness are each equal to the number of creatures you control.",
    "Whenever this creature attacks, create a number of 2/2 white Knight creature tokens with vigilance equal to the number of opponents you have."
  ]

def skyclaveRelic : CardDef :=
  fromOracle [
    "Skyclave Relic",
    "{3}",
    "Artifact",
    "Kicker {3}",
    "Indestructible",
    "When this artifact enters, if it was kicked, create two tapped tokens that are copies of this artifact.",
    "{T}: Add one mana of any color."
  ]

def slimefootAndSquee : CardDef :=
  fromOracle [
    "Slimefoot and Squee",
    "{B}{R}{G}",
    "Legendary Creature — Fungus Goblin",
    "3/3",
    "Whenever Slimefoot and Squee enters or attacks, create a 1/1 green Saproling creature token.",
    "{1}{B}{R}{G}, Sacrifice a Saproling: Return this card and up to one other target creature card from your graveyard to the battlefield. Activate only as a sorcery."
  ]

def slurrkAllIngesting : CardDef :=
  fromOracle [
    "Slurrk, All-Ingesting",
    "{5}{G}",
    "Legendary Creature — Ooze",
    "0/0",
    "Slurrk enters with five +1/+1 counters on it.",
    "Whenever Slurrk or another creature you control dies, if it had a +1/+1 counter on it, put a +1/+1 counter on each creature you control that has a +1/+1 counter on it.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def smittenSwordmaster : CardDef :=
  fromOracle [
    "Smitten Swordmaster",
    "{1}{B}",
    "Creature — Human Knight",
    "2/1",
    "Lifelink",
    "//ADV//",
    "Curry Favor",
    "{B}",
    "Sorcery — Adventure",
    "You gain X life and each opponent loses X life, where X is the number of Knights you control."
  ]

def sokenzan : CardDef :=
  fromOracle [
    "Sokenzan",
    "Plane — Kamigawa",
    "All creatures get +1/+1 and have haste.",
    "Whenever chaos ensues, untap all creatures that attacked this turn. If it's a main phase, there is an additional combat phase after this phase, followed by an additional main phase."
  ]

def spatialMerging : CardDef :=
  fromOracle [
    "Spatial Merging",
    "Phenomenon",
    "When you encounter Spatial Merging, reveal cards from the top of your planar deck until you reveal two plane cards. Simultaneously planeswalk to both of them. Put all other cards revealed this way on the bottom of your planar deck in any order."
  ]

def spellSwindle : CardDef :=
  fromOracle [
    "Spell Swindle",
    "{3}{U}{U}",
    "Instant",
    "Counter target spell. Create X Treasure tokens, where X is that spell's mana value. (They're artifacts with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def stensia : CardDef :=
  fromOracle [
    "Stensia",
    "Plane — Innistrad",
    "Whenever a creature deals damage to one or more players for the first time each turn, put a +1/+1 counter on it.",
    "Whenever chaos ensues, each creature you control gains \"{T}: This creature deals 1 damage to target player or planeswalker\" until end of turn."
  ]

def strixhaven : CardDef :=
  fromOracle [
    "Strixhaven",
    "Plane — Arcavios",
    "Instant and sorcery spells players cast have demonstrate. (Whenever a player casts an instant or sorcery spell, they may copy it. If they do, they choose an opponent to also copy it. Players may choose new targets for their copies.)",
    "Whenever chaos ensues, return up to one target instant or sorcery card from a graveyard to its owner's hand."
  ]

def strongholdFurnace : CardDef :=
  fromOracle [
    "Stronghold Furnace",
    "Plane — Rath",
    "If a source would deal damage to a permanent or player, it deals double that damage instead.",
    "Whenever chaos ensues, Stronghold Furnace deals 1 damage to any target."
  ]

def struggleSurvive : CardDef :=
  fromOracle [
    "Struggle",
    "{2}{R}",
    "Instant",
    "Struggle deals damage to target creature equal to the number of lands you control.",
    "//SPLIT//",
    "Survive",
    "{1}{G}",
    "Sorcery",
    "Aftermath (Cast this spell only from your graveyard. Then exile it.)",
    "Each player shuffles their graveyard into their library."
  ]

def suturePriest : CardDef :=
  fromOracle [
    "Suture Priest",
    "{1}{W}",
    "Creature — Phyrexian Cleric",
    "1/1",
    "Whenever another creature you control enters, you may gain 1 life.",
    "Whenever a creature an opponent controls enters, you may have that player lose 1 life."
  ]

def teferisTalent : CardDef :=
  fromOracle [
    "Teferi's Talent",
    "{3}{U}{U}",
    "Enchantment — Aura",
    "Enchant planeswalker",
    "Enchanted planeswalker has \"[−12]: You get an emblem with 'You may activate loyalty abilities of planeswalkers you control on any player's turn any time you could cast an instant.'\"",
    "Whenever you draw a card, put a loyalty counter on enchanted planeswalker."
  ]

def tenWizardsMountain : CardDef :=
  fromOracle [
    "Ten Wizards Mountain",
    "Plane — Shenmeng",
    "Whenever you roll the planar die, put a +1/+1 counter on up to one target creature.",
    "Whenever chaos ensues, creatures you control gain flying until end of turn."
  ]

def theAetherFlues : CardDef :=
  fromOracle [
    "The Aether Flues",
    "Plane — Iquatana",
    "When you planeswalk to The Aether Flues and at the beginning of your upkeep, you may sacrifice a creature. If you do, reveal cards from the top of your library until you reveal a creature card, put that card onto the battlefield, then shuffle all other cards revealed this way into your library.",
    "Whenever chaos ensues, you may put a creature card from your hand onto the battlefield."
  ]

def theCaldaia : CardDef :=
  fromOracle [
    "The Caldaia",
    "Plane — Capenna",
    "Creature spells you cast from your hand have blitz {3}. (If you cast a spell for its blitz cost, it gains haste and \"When this creature dies, draw a card.\" Sacrifice it at the beginning of the next end step.)",
    "Whenever chaos ensues, return target creature card from your graveyard to your hand."
  ]

def theFertileLandsOfSaulvinia : CardDef :=
  fromOracle [
    "The Fertile Lands of Saulvinia",
    "Plane — Antausia",
    "Whenever a player taps a land for mana, that player adds one mana of any type that land produced.",
    "Whenever chaos ensues, reveal cards from the top of your planar deck until you reveal a plane card. Chaos ensues on that plane. Then put all cards revealed this way on the bottom of your planar deck in any order."
  ]

def theGoldenCityOfOrazca : CardDef :=
  fromOracle [
    "The Golden City of Orazca",
    "Plane — Ixalan",
    "Ascend (If you control ten or more permanents, you get the city's blessing for the rest of the game.)",
    "Whenever one or more creatures you control deal combat damage to a player, create a Treasure token. Then draw a card if you have the city's blessing.",
    "Whenever chaos ensues, you may put a permanent card from your hand onto the battlefield tapped."
  ]

def theGreatAerie : CardDef :=
  fromOracle [
    "The Great Aerie",
    "Plane — Tarkir",
    "When you planeswalk to The Great Aerie and at the beginning of your upkeep, bolster 3. (Choose a creature with the least toughness among creatures you control and put three +1/+1 counters on it.)",
    "Whenever chaos ensues, choose up to one target creature you control and up to one target creature an opponent controls. Each of those creatures deals damage equal to its toughness to the other."
  ]

def theGreatForest : CardDef :=
  fromOracle [
    "The Great Forest",
    "Plane — Lorwyn",
    "Each creature assigns combat damage equal to its toughness rather than its power.",
    "Whenever chaos ensues, creatures you control get +0/+2 and gain trample until end of turn."
  ]

def theLocustGod : CardDef :=
  fromOracle [
    "The Locust God",
    "{4}{U}{R}",
    "Legendary Creature — God",
    "4/4",
    "Flying",
    "Whenever you draw a card, create a 1/1 blue and red Insect creature token with flying and haste.",
    "{2}{U}{R}: Draw a card, then discard a card.",
    "When The Locust God dies, return it to its owner's hand at the beginning of the next end step."
  ]

def thePit : CardDef :=
  fromOracle [
    "The Pit",
    "Plane — The Abyss",
    "When you planeswalk to The Pit, each player creates their choice of a 3/3 white Angel creature token with flying or a 6/6 black Demon creature token with flying, trample, and \"At the beginning of your upkeep, sacrifice another creature. If you can't, this token deals 6 damage to you.\"",
    "Whenever chaos ensues, each player sacrifices a nonartifact creature of their choice."
  ]

def theWesternCloud : CardDef :=
  fromOracle [
    "The Western Cloud",
    "Plane — Gobakhan",
    "Prevent all damage that would be dealt to creatures and planeswalkers you control.",
    "Whenever chaos ensues, create three tapped Treasure tokens. They each deal 1 damage to each creature and each planeswalker."
  ]

def theWilds : CardDef :=
  fromOracle [
    "The Wilds",
    "Plane — Eldraine",
    "When you planeswalk to The Wilds and at the beginning of your upkeep, create a Food token.",
    "Whenever chaos ensues, target player sacrifices a creature of their choice. If they do, you create a Food token. You create two Food tokens instead if the sacrificed creature's toughness was 4 or greater."
  ]

def thopterAssembly : CardDef :=
  fromOracle [
    "Thopter Assembly",
    "{6}",
    "Artifact Creature — Thopter",
    "5/5",
    "Flying",
    "At the beginning of your upkeep, if you control no Thopters other than this creature, return this creature to its owner's hand and create five 1/1 colorless Thopter artifact creature tokens with flying."
  ]

def towashi : CardDef :=
  fromOracle [
    "Towashi",
    "Plane — Kamigawa",
    "Modified creatures you control have trample and \"Whenever this creature deals combat damage to a player or planeswalker, draw a card.\" (Equipment, Auras you control, and counters are modifications.)",
    "Whenever chaos ensues, distribute three +1/+1 counters among one, two, or three target creatures you control."
  ]

def triskelion : CardDef :=
  fromOracle [
    "Triskelion",
    "{6}",
    "Artifact Creature — Construct",
    "1/1",
    "This creature enters with three +1/+1 counters on it.",
    "Remove a +1/+1 counter from this creature: It deals 1 damage to any target."
  ]

def trugaJungle : CardDef :=
  fromOracle [
    "Truga Jungle",
    "Plane — Ergamon",
    "All lands have \"{T}: Add one mana of any color.\"",
    "Whenever chaos ensues, reveal the top three cards of your library. Put all land cards revealed this way into your hand and the rest on the bottom of your library in any order."
  ]

def turriIsland : CardDef :=
  fromOracle [
    "Turri Island",
    "Plane — Ir",
    "Creature spells cost {2} less to cast.",
    "Whenever chaos ensues, reveal the top three cards of your library. Put all creature cards revealed this way into your hand and the rest into your graveyard."
  ]

def uncivilUnrest : CardDef :=
  fromOracle [
    "Uncivil Unrest",
    "{4}{R}",
    "Enchantment",
    "Nontoken creatures you control have riot. (They enter with your choice of a +1/+1 counter or haste.)",
    "If a creature you control with a +1/+1 counter on it would deal damage to a permanent or player, it deals double that damage instead."
  ]

def undercityReaches : CardDef :=
  fromOracle [
    "Undercity Reaches",
    "Plane — Ravnica",
    "Whenever a creature deals combat damage to a player, its controller may draw a card.",
    "Whenever chaos ensues, you have no maximum hand size for the rest of the game."
  ]

def unyaro : CardDef :=
  fromOracle [
    "Unyaro",
    "Plane — Zhalfir",
    "At the beginning of your end step, if you planeswalked to Unyaro this turn, untap all creatures. They phase out until a player planeswalks. (Treat them and anything attached to them as though they didn't exist.)",
    "Whenever chaos ensues, create two 2/2 white and blue Knight creature tokens with vigilance."
  ]

def valiantKnight : CardDef :=
  fromOracle [
    "Valiant Knight",
    "{3}{W}",
    "Creature — Human Knight",
    "3/4",
    "Other Knights you control get +1/+1.",
    "{3}{W}{W}: Knights you control gain double strike until end of turn."
  ]

def valorsReach : CardDef :=
  fromOracle [
    "Valor's Reach",
    "Plane — Kylem",
    "Whenever your team attacks with exactly two creatures, those creatures gain double strike until end of turn.",
    "Whenever chaos ensues, untap up to two target creatures your team controls. If it's a main phase, there is an additional combat phase after this phase, followed by an additional main phase."
  ]

def vampiresVengeance : CardDef :=
  fromOracle [
    "Vampires' Vengeance",
    "{2}{R}",
    "Instant",
    "Vampires' Vengeance deals 2 damage to each non-Vampire creature. Create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")"
  ]

def vedalkenHumiliator : CardDef :=
  fromOracle [
    "Vedalken Humiliator",
    "{3}{U}",
    "Creature — Vedalken Wizard",
    "3/4",
    "Metalcraft — Whenever this creature attacks, if you control three or more artifacts, creatures your opponents control lose all abilities and have base power and toughness 1/1 until end of turn."
  ]

def viviensTalent : CardDef :=
  fromOracle [
    "Vivien's Talent",
    "{1}{G}{G}",
    "Enchantment — Aura",
    "Enchant planeswalker",
    "Enchanted planeswalker has \"[+1]: Look at the top four cards of your library. You may reveal a creature or land card from among them and put it into your hand. Put the rest on the bottom of your library in a random order.\"",
    "Whenever a nontoken creature you control enters, put a loyalty counter on enchanted planeswalker."
  ]

def vodalianWaveKnight : CardDef :=
  fromOracle [
    "Vodalian Wave-Knight",
    "{2}{W}{U}",
    "Creature — Merfolk Knight",
    "3/3",
    "Whenever you draw a card, put a +1/+1 counter on each other Merfolk and/or Knight you control."
  ]

def vulpineHarvester : CardDef :=
  fromOracle [
    "Vulpine Harvester",
    "{3}{W}",
    "Creature — Phyrexian Fox",
    "3/3",
    "Whenever one or more Phyrexians you control attack, return target artifact card from your graveyard to the battlefield if its mana value is less than or equal to their total power."
  ]

def wandOfTheWorldsoul : CardDef :=
  fromOracle [
    "Wand of the Worldsoul",
    "{2}{W}",
    "Artifact",
    "This artifact enters tapped.",
    "{T}: Add {W}.",
    "{T}: The next spell you cast this turn has convoke."
  ]

def weirdingWood : CardDef :=
  fromOracle [
    "Weirding Wood",
    "{2}{G}",
    "Enchantment — Aura",
    "Enchant land",
    "When this Aura enters, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Enchanted land has \"{T}: Add two mana of any one color.\""
  ]

def wildfireAwakener : CardDef :=
  fromOracle [
    "Wildfire Awakener",
    "{X}{1}{R}{W}",
    "Creature — Human Wizard",
    "3/2",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "When this creature enters, create X 1/1 red Elemental creature tokens with \"Whenever this token becomes tapped, it deals 1 damage to target player.\""
  ]

def wintermoorCommander : CardDef :=
  fromOracle [
    "Wintermoor Commander",
    "{W}{B}",
    "Creature — Human Knight",
    "2/*",
    "Deathtouch",
    "Wintermoor Commander's toughness is equal to the number of Knights you control.",
    "Whenever this creature attacks, another target Knight you control gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def workshopElders : CardDef :=
  fromOracle [
    "Workshop Elders",
    "{6}{U}",
    "Creature — Human Artificer",
    "4/4",
    "Artifact creatures you control have flying.",
    "At the beginning of combat on your turn, you may have target noncreature artifact you control become a 0/0 artifact creature. If you do, put four +1/+1 counters on it."
  ]

def worthyKnight : CardDef :=
  fromOracle [
    "Worthy Knight",
    "{1}{W}",
    "Creature — Human Knight",
    "2/2",
    "Whenever you cast a Knight spell, create a 1/1 white Human creature token."
  ]

def yawgmothsVileOffering : CardDef :=
  fromOracle [
    "Yawgmoth's Vile Offering",
    "{4}{B}",
    "Legendary Sorcery",
    "(You may cast a legendary sorcery only if you control a legendary creature or planeswalker.)",
    "Put up to one target creature or planeswalker card from a graveyard onto the battlefield under your control. Destroy up to one target creature or planeswalker. Exile Yawgmoth's Vile Offering."
  ]

/-- Every unique playable card in *March of the Machine Commander* (MOC). -/
@[irreducible, noinline] def marchOfTheMachineCommanderCards : Array CardDef := #[
  abzanBattlePriest, abzanFalconer, academyManufactor, acclaimedContender,
  adelineResplendentCathar, aidFromTheCowl, alharuSolemnRitualist, ambitionsCost,
  ancientStoneIdol, angelOfFinality, angelOfSalvation, angelOfTheRuins,
  arcaneSanctum, arcaneSignet, armorcraftJudge, arvadTheCursed,
  aryelKnightOfWindgrace, austereCommand, banisherPriest, battleScreech,
  beginTheInvasion, bitterthornNissasAnimus, bladeSplicer, blightTitan,
  bloodforgedBattleAxe, bloodhillBastion, bloodlinePretender, bojukaBog,
  boneShredder, brasssBounty, brawn, bretagardStronghold,
  brightPalmSoulAwakener, brimazBlightOfOreskos, burnishedHart, canopyVista,
  cataclysmicGearhulk, championOfLambholt, chantOfVituGhazi, chaosWarp,
  chaoticAether, chasmSkulker, chivalricAlliance, chokedEstuary,
  cinderGlade, cloudOfFaeries, combineChrysalis, commandTower,
  commandersSphere, conclaveMentor, conclaveSledgeCaptain, conclaveTribunal,
  conjurersMantle, constableOfTheRealm, corpseKnight, covetedJewel,
  crackOpen, cultivate, cultivatorsCaravan, curseOfOpulence,
  cutthroatNegotiator, danceWithCalamity, darksteelSplicer, deathGreetersChampion,
  deluxeDragster, despark, devouringLight, distantMelody,
  dromokasCommand, duergarHedgeMage, duplicant, echoStorm,
  elendaAndAzor, eliteScaleguard, elspethSunsChampion, elspethsTalent,
  emergentWoodwurm, emeriaAngel, enduringScalelord, enigmaRidges,
  ephemeralShields, esper, etherswornAdjudicator, everquillPhoenix,
  evolvingWilds, exciseTheImperfect, exoticOrchard, exsanguinatorCavalry,
  falkenrathExterminator, fallowsage, feldonOfTheThirdPath, fellTheMighty,
  fellwarStone, fertilid, fetidHeath, fieldOfRuin,
  fieryConfluence, filigreeVector, firemaneCommando, firstSphereGargantua,
  flamerushRider, flameshadowConjuring, flightOfEquenauts, flockchaserPhantom,
  forgottenAncient, fortifiedVillage, foulmireKnight, fracturedPowerstone,
  frontierBivouac, frostboilSnarl, furycalmSnarl, gameTrail,
  gavony, gavonyTownship, generousGift, genesisHydra,
  ghirapur, ghirapurAetherGrid, gildedGoose, gimbalGremlinProdigy,
  glimmervoidBasin, goForTheThroat, goblinInstigator, goblinMedics,
  goldmireBridge, goodFortuneUnicorn, goroGoroAndSatoru, graveshifter,
  groveOfTheDreampods, gruulSignet, guardianScalelord, gyreSage,
  haakonStromgaldScourge, hamzaGuardianOfArashin, heavenEarth, hedronArchive,
  hedronDetonator, hedronFieldsOfAgadeem, hellkiteIgniter, heraldOfHoofbeats,
  heraldsHorn, heroOfBladehold, highSentinelsOfArashin, hindervines,
  hourOfReckoning, ichorElixir, impactTremors, imprisonedInTheMoon,
  improbableAlliance, incubationDruid, infernalSovereign, inscriptionOfAbundance,
  inspiringCall, inspiringStatuary, inysHaen, ionStorm,
  isleOfVesuva, izzetSignet, josuVessLichKnight, jund,
  jungleShrine, juniperOrderRanger, junkWinder, kalonianHydra,
  karnsBastion, kaslaTheBrokenHalo, katildaAndLier, keeperOfTheAccord,
  keskitTheFleshSculptor, kessigWolfRun, ketria, kharashaFoothills,
  kherKeep, knightExemplar, knightOfTheLastBreath, knightOfTheWhiteOrchid,
  knightsCharge, knightsOfTheBlackRose, kodamasReach, krenkoTinStreetKingpin,
  krosa, krosanVerge, kykarWindsFury, lilianasStandardBearer,
  lilianasTalent, littjara, llanowarReborn, locthwainLancer,
  managorgerHydra, massacreWurm, masterOfEtherium, masterSplicer,
  masterfulReplication, maulOfTheSkyclaves, megafloraJungle, mentorOfTheMeek,
  meteorGolem, midnightReaper, migratoryRoute, mikaeusTheLunarch,
  mindStone, mindlessAutomaton, mirrorStyleMaster, mistmeadowVanisher,
  moiraAndTeshar, mortify, mossfireValley, mosswortBridge,
  murderousRider, mutualEpiphany, myrBattlesphere, myriadLandscape,
  mysticMonastery, nadirKraken, naktamun, nestingDovehawk,
  nettlecyst, newArgive, nightsWhisper, nornsSeedcore,
  noxiousGearhulk, nyx, orderOfMidnight, orochiColony,
  orzhovLocket, orzhovSignet, painDistributor, painfulTruths,
  paliano, panopticon, pathOfAncestry, pathOfTheAnimist,
  pathOfTheEnigma, pathOfTheGhosthunter, pathOfThePyromancer, pathOfTheSchemer,
  pathToExile, perplexingTest, phyrexianDelver, phyrexianGhoul,
  phyrexianRager, phyrexianRebirth, phyrexianScriptures, phyrexianTriniform,
  piaAndKiranNalaar, planewideDisaster, portTown, prairieStream,
  pridemalkin, promiseOfLoyalty, psychosisCrawler, pullFromTomorrow,
  rashmiAndRagavan, readTheBones, realityShaping, realityShift,
  replicatingRing, restorationAngel, returnToDust, returnToNature,
  reverseEngineer, riptideIsland, riseAndShine, rishkarPeemaRenegade,
  roguesPassage, rootOut, rowansTalent, saheeliSublimeArtificer,
  saheelisArtistry, saintTraftAndRemKarolus, sandsteppeWarRiders, schemaThief,
  scrapTrawler, sculptingSteel, scytheclaw, secureTheWastes,
  selesnyaLoftGardens, semestersEnd, seraphOfTheMasses, shalaiAndHallar,
  shardingSphinx, shatteredAngel, shimmerDragon, shimmerMyr,
  shineshadowSnarl, sidarJabariOfZhalfir, sigiledSwordOfValeron, silverquillCampus,
  silverwingSquadron, simicGrowthChamber, simicSignet, skullclamp,
  skyclaveRelic, skycloudExpanse, slimefootAndSquee, slurrkAllIngesting,
  smittenSwordmaster, sokenzan, solRing, soulOfNewPhyrexia,
  spatialMerging, spellSwindle, spineOfIshSah, spireOfIndustry,
  spiritedCompanion, stensia, strionicResonator, strixhaven,
  strokeOfGenius, strongholdFurnace, struggleSurvive, sungrassPrairie,
  sunkenHollow, sunscorchRegent, suturePriest, swordsToPlowshares,
  syrElenoraTheDiscerning, syrKonradTheGrim, taintedField, talismanOfHierarchy,
  teferisTalent, templeOfAbandon, templeOfDeceit, templeOfEnlightenment,
  templeOfEpiphany, templeOfMystery, templeOfPlenty, templeOfSilence,
  templeOfTheFalseGod, templeOfTriumph, tenWizardsMountain, terramorphicExpanse,
  tetsukoUmezawaFugitive, theAetherFlues, theCaldaia, theFertileLandsOfSaulvinia,
  theGoldenCityOfOrazca, theGreatAerie, theGreatForest, theLocustGod,
  thePit, theWesternCloud, theWilds, thopterAssembly,
  thopterSpyNetwork, thoughtcast, thrivingHeath, thrivingIsle,
  thrivingMoor, timeWipe, tirelessProvisioner, tirelessTracker,
  togetherForever, towashi, triskelion, trugaJungle,
  turriIsland, unbreakableFormation, uncivilUnrest, undercityReaches,
  unyaro, utterEnd, valiantKnight, valorsReach,
  vampiresVengeance, vanquishersBanner, vaultOfTheArchangel, vedalkenHumiliator,
  veneratedLoxodon, victimize, villageBellRinger, vineglimmerSnarl,
  viviensTalent, vodalianWaveKnight, vonaButcherOfMagan, vulpineHarvester,
  wandOfTheWorldsoul, wayfarersBauble, wearTear, weirdingWood,
  whirlerRogue, whirlwindOfThought, wildfireAwakener, wintermoorCommander,
  woodElves, workshopElders, worthyKnight, yawgmothsVileOffering
]

end Mtg.Engine.Catalog
