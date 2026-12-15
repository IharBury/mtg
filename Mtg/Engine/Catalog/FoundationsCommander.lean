import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Aetherdrift
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MysteryBoosterCommander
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
# Foundations Commander catalog

Oracle characteristics for every unique playable card in
*Magic: The Gathering Foundations Commander* (FDC). Each new card is defined by its
official Gatherer Oracle text, and every rules line is modeled: no card keeps a
line as printed text. Reprints already defined in earlier catalog modules are
reused directly.

Source: Gatherer set `FDC` (https://gatherer.wizards.com/sets/FDC; 319 English
entries deduplicating to 317 unique playable Oracle cards: 169 reprints and 148
new cards; Arcane Signet and Sol Ring each appear in two FDC collector numbers).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aetherSpellbomb : CardDef :=
  fromOracle [
    "Aether Spellbomb",
    "{1}",
    "Artifact",
    "{U}, Sacrifice this artifact: Return target creature to its owner's hand.",
    "{1}, Sacrifice this artifact: Draw a card."
  ]

def allIsDust : CardDef :=
  fromOracle [
    "All Is Dust",
    "{7}",
    "Kindred Sorcery — Eldrazi",
    "Each player sacrifices all permanents they control that are one or more colors."
  ]

def alwaysWatching : CardDef :=
  fromOracle [
    "Always Watching",
    "{1}{W}{W}",
    "Enchantment",
    "Nontoken creatures you control get +1/+1 and have vigilance."
  ]

def ambitionsCost : CardDef :=
  fromOracle [
    "Ambition's Cost",
    "{3}{B}",
    "Sorcery",
    "You draw three cards and lose 3 life."
  ]

def angelicFieldMarshal : CardDef :=
  fromOracle [
    "Angelic Field Marshal",
    "{2}{W}{W}",
    "Creature — Angel",
    "3/3",
    "Flying",
    "Lieutenant — As long as you control your commander, this creature gets +2/+2 and creatures you control have vigilance."
  ]

def angelicSleuth : CardDef :=
  fromOracle [
    "Angelic Sleuth",
    "{2}{W}",
    "Creature — Angel Advisor",
    "2/3",
    "Flying",
    "Whenever another permanent you control leaves the battlefield, if it had counters on it, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def archangelOfTithes : CardDef :=
  fromOracle [
    "Archangel of Tithes",
    "{1}{W}{W}{W}",
    "Creature — Angel",
    "3/5",
    "Flying",
    "As long as this creature is untapped, creatures can't attack you or planeswalkers you control unless their controller pays {1} for each of those creatures.",
    "As long as this creature is attacking, creatures can't block unless their controller pays {1} for each of those creatures."
  ]

def ayaraFirstOfLocthwain : CardDef :=
  fromOracle [
    "Ayara, First of Locthwain",
    "{B}{B}{B}",
    "Legendary Creature — Elf Noble",
    "2/3",
    "Whenever Ayara or another black creature you control enters, each opponent loses 1 life and you gain 1 life.",
    "{T}, Sacrifice another black creature: Draw a card."
  ]

def badMoon : CardDef :=
  fromOracle [
    "Bad Moon",
    "{1}{B}",
    "Enchantment",
    "Black creatures get +1/+1."
  ]

def barrenMoor : CardDef :=
  fromOracle [
    "Barren Moor",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B}.",
    "Cycling {B} ({B}, Discard this card: Draw a card.)"
  ]

def beastWhisperer : CardDef :=
  fromOracle [
    "Beast Whisperer",
    "{2}{G}{G}",
    "Creature — Elf Druid",
    "2/3",
    "Whenever you cast a creature spell, draw a card."
  ]

def bishopOfWings : CardDef :=
  fromOracle [
    "Bishop of Wings",
    "{W}{W}",
    "Creature — Human Cleric",
    "1/4",
    "Whenever an Angel you control enters, you gain 4 life.",
    "Whenever an Angel you control dies, create a 1/1 white Spirit creature token with flying."
  ]

def bitterReunion : CardDef :=
  fromOracle [
    "Bitter Reunion",
    "{1}{R}",
    "Enchantment",
    "When this enchantment enters, you may discard a card. If you do, draw two cards.",
    "{1}, Sacrifice this enchantment: Creatures you control gain haste until end of turn."
  ]

def breathWeapon : CardDef :=
  fromOracle [
    "Breath Weapon",
    "{2}{R}",
    "Instant",
    "Breath Weapon deals 2 damage to each non-Dragon creature."
  ]

def broodstar : CardDef :=
  fromOracle [
    "Broodstar",
    "{8}{U}{U}",
    "Creature — Beast",
    "*/*",
    "Affinity for artifacts (This spell costs {1} less to cast for each artifact you control.)",
    "Flying",
    "Broodstar's power and toughness are each equal to the number of artifacts you control."
  ]

def carrionFeeder : CardDef :=
  fromOracle [
    "Carrion Feeder",
    "{B}",
    "Creature — Zombie",
    "1/1",
    "This creature can't block.",
    "Sacrifice a creature: Put a +1/+1 counter on this creature."
  ]

def castleLocthwain : CardDef :=
  fromOracle [
    "Castle Locthwain",
    "Land",
    "This land enters tapped unless you control a Swamp.",
    "{T}: Add {B}.",
    "{1}{B}{B}, {T}: Draw a card, then you lose life equal to the number of cards in your hand."
  ]

def challengerTroll : CardDef :=
  fromOracle [
    "Challenger Troll",
    "{4}{G}",
    "Creature — Troll",
    "6/5",
    "Each creature you control with power 4 or greater can't be blocked by more than one creature."
  ]

def championOfThePerished : CardDef :=
  fromOracle [
    "Champion of the Perished",
    "{B}",
    "Creature — Zombie",
    "1/1",
    "Whenever another Zombie you control enters, put a +1/+1 counter on this creature."
  ]

def charcoalDiamond : CardDef :=
  fromOracle [
    "Charcoal Diamond",
    "{2}",
    "Artifact",
    "This artifact enters tapped.",
    "{T}: Add {B}."
  ]

def clifftopLookout : CardDef :=
  fromOracle [
    "Clifftop Lookout",
    "{2}{G}",
    "Creature — Frog Scout",
    "1/2",
    "Reach",
    "When this creature enters, reveal cards from the top of your library until you reveal a land card. Put that card onto the battlefield tapped and the rest on the bottom of your library in a random order."
  ]

def collectiveResistance : CardDef :=
  fromOracle [
    "Collective Resistance",
    "{1}{G}",
    "Instant",
    "Escalate {G} (Pay this cost for each mode chosen beyond the first.)",
    "Choose one or more —",
    "• Destroy target artifact.",
    "• Destroy target enchantment.",
    "• Target creature gains hexproof and indestructible until end of turn."
  ]

def colossalMajesty : CardDef :=
  fromOracle [
    "Colossal Majesty",
    "{2}{G}",
    "Enchantment",
    "At the beginning of your upkeep, if you control a creature with power 4 or greater, draw a card."
  ]

def consumedByGreed : CardDef :=
  fromOracle [
    "Consumed by Greed",
    "{1}{B}{B}",
    "Instant",
    "Gift a card (You may promise an opponent a gift as you cast this spell. If you do, they draw a card before its other effects.)",
    "Target opponent sacrifices a creature with the greatest power among creatures they control. If the gift was promised, return target creature card from your graveyard to your hand."
  ]

def consumingCorruption : CardDef :=
  fromOracle [
    "Consuming Corruption",
    "{B}{B}",
    "Instant",
    "Consuming Corruption deals X damage to target creature or planeswalker and you gain X life, where X is the number of Swamps you control."
  ]

def courtOfGrace : CardDef :=
  fromOracle [
    "Court of Grace",
    "{2}{W}{W}",
    "Enchantment",
    "When this enchantment enters, you become the monarch.",
    "At the beginning of your upkeep, create a 1/1 white Spirit creature token with flying. If you're the monarch, create a 4/4 white Angel creature token with flying instead."
  ]

def crucibleOfFire : CardDef :=
  fromOracle [
    "Crucible of Fire",
    "{3}{R}",
    "Enchantment",
    "Dragon creatures you control get +3/+3."
  ]

def curiousAltisaur : CardDef :=
  fromOracle [
    "Curious Altisaur",
    "{3}{G}",
    "Creature — Dinosaur",
    "2/5",
    "Reach, vigilance",
    "Whenever a Dinosaur you control deals combat damage to a player, draw a card."
  ]

def darksteelCitadel : CardDef :=
  fromOracle [
    "Darksteel Citadel",
    "Artifact Land",
    "Indestructible",
    "{T}: Add {C}."
  ]

def darksteelJuggernaut : CardDef :=
  fromOracle [
    "Darksteel Juggernaut",
    "{5}",
    "Artifact Creature — Juggernaut",
    "*/*",
    "Indestructible",
    "Darksteel Juggernaut's power and toughness are each equal to the number of artifacts you control.",
    "This creature attacks each combat if able."
  ]

def defyDeath : CardDef :=
  fromOracle [
    "Defy Death",
    "{3}{W}{W}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield. If it's an Angel, put two +1/+1 counters on it."
  ]

def diregrafColossus : CardDef :=
  fromOracle [
    "Diregraf Colossus",
    "{2}{B}",
    "Creature — Zombie Giant",
    "2/2",
    "This creature enters with a +1/+1 counter on it for each Zombie card in your graveyard.",
    "Whenever you cast a Zombie spell, create a tapped 2/2 black Zombie creature token."
  ]

def dragonhawkFatesTempest : CardDef :=
  fromOracle [
    "Dragonhawk, Fate's Tempest",
    "{3}{R}{R}",
    "Legendary Creature — Bird Dragon",
    "5/5",
    "Flying",
    "Whenever Dragonhawk enters or attacks, exile the top X cards of your library, where X is the number of creatures you control with power 4 or greater. You may play those cards until your next end step. At the beginning of your next end step, Dragonhawk deals 2 damage to each opponent for each of those cards that are still exiled."
  ]

def dragonspeakerShaman : CardDef :=
  fromOracle [
    "Dragonspeaker Shaman",
    "{1}{R}{R}",
    "Creature — Human Barbarian Shaman",
    "2/2",
    "Dragon spells you cast cost {2} less to cast."
  ]

def dungroveElder : CardDef :=
  fromOracle [
    "Dungrove Elder",
    "{2}{G}",
    "Creature — Treefolk",
    "*/*",
    "Hexproof (This creature can't be the target of spells or abilities your opponents control.)",
    "Dungrove Elder's power and toughness are each equal to the number of Forests you control."
  ]

def emeriaShepherd : CardDef :=
  fromOracle [
    "Emeria Shepherd",
    "{5}{W}{W}",
    "Creature — Angel",
    "4/4",
    "Flying",
    "Landfall — Whenever a land you control enters, you may return target nonland permanent card from your graveyard to your hand. If that land is a Plains, you may return that nonland permanent card to the battlefield instead."
  ]

def endlessAtlas : CardDef :=
  fromOracle [
    "Endless Atlas",
    "{2}",
    "Artifact",
    "{2}, {T}: Draw a card. Activate only if you control three or more lands with the same name."
  ]

def endlessRanksOfTheDead : CardDef :=
  fromOracle [
    "Endless Ranks of the Dead",
    "{2}{B}{B}",
    "Enchantment",
    "At the beginning of your upkeep, create X 2/2 black Zombie creature tokens, where X is half the number of Zombies you control, rounded down."
  ]

def exorcise : CardDef :=
  fromOracle [
    "Exorcise",
    "{1}{W}",
    "Sorcery",
    "Exile target artifact, enchantment, or creature with power 4 or greater."
  ]

def ezurisPredation : CardDef :=
  fromOracle [
    "Ezuri's Predation",
    "{5}{G}{G}{G}",
    "Sorcery",
    "For each creature your opponents control, create a 4/4 green Phyrexian Beast creature token. Each of those tokens fights a different one of those creatures."
  ]

def fallFromFavor : CardDef :=
  fromOracle [
    "Fall from Favor",
    "{2}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, tap enchanted creature and you become the monarch.",
    "Enchanted creature doesn't untap during its controller's untap step unless that player is the monarch."
  ]

def fatefulAbsence : CardDef :=
  fromOracle [
    "Fateful Absence",
    "{1}{W}",
    "Instant",
    "Destroy target creature or planeswalker. Its controller investigates. (They create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def fireDiamond : CardDef :=
  fromOracle [
    "Fire Diamond",
    "{2}",
    "Artifact",
    "This artifact enters tapped.",
    "{T}: Add {R}."
  ]

def foundryOfTheConsuls : CardDef :=
  fromOracle [
    "Foundry of the Consuls",
    "Land",
    "{T}: Add {C}.",
    "{5}, {T}, Sacrifice this land: Create two 1/1 colorless Thopter artifact creature tokens with flying."
  ]

def fyndhornElves : CardDef :=
  fromOracle [
    "Fyndhorn Elves",
    "{G}",
    "Creature — Elf Druid",
    "1/1",
    "{T}: Add {G}."
  ]

def geierReachSanitarium : CardDef :=
  fromOracle [
    "Geier Reach Sanitarium",
    "Legendary Land",
    "{T}: Add {C}.",
    "{2}, {T}: Each player draws a card, then discards a card."
  ]

def ghoulcallerGisa : CardDef :=
  fromOracle [
    "Ghoulcaller Gisa",
    "{3}{B}{B}",
    "Legendary Creature — Human Wizard",
    "3/4",
    "{B}, {T}, Sacrifice another creature: Create X 2/2 black Zombie creature tokens, where X is the sacrificed creature's power."
  ]

def goddricCloakedReveler : CardDef :=
  fromOracle [
    "Goddric, Cloaked Reveler",
    "{1}{R}{R}",
    "Legendary Creature — Human Noble",
    "3/3",
    "Haste",
    "Celebration — As long as two or more nonland permanents entered the battlefield under your control this turn, Goddric is a Dragon with base power and toughness 4/4, flying, and \"{R}: Dragons you control get +1/+0 until end of turn.\" (He loses all other creature types.)"
  ]

def goreclawTerrorOfQalSisma : CardDef :=
  fromOracle [
    "Goreclaw, Terror of Qal Sisma",
    "{3}{G}",
    "Legendary Creature — Bear",
    "4/3",
    "Creature spells you cast with power 4 or greater cost {2} less to cast.",
    "Whenever Goreclaw attacks, each creature you control with power 4 or greater gets +1/+1 and gains trample until end of turn."
  ]

def graazUnstoppableJuggernaut : CardDef :=
  fromOracle [
    "Graaz, Unstoppable Juggernaut",
    "{8}",
    "Legendary Artifact Creature — Juggernaut",
    "7/5",
    "Juggernauts you control attack each combat if able.",
    "Juggernauts you control can't be blocked by Walls.",
    "Other creatures you control have base power and toughness 5/3 and are Juggernauts in addition to their other creature types."
  ]

def graspOfFate : CardDef :=
  fromOracle [
    "Grasp of Fate",
    "{1}{W}{W}",
    "Enchantment",
    "When this enchantment enters, for each opponent, exile up to one target nonland permanent that player controls until this enchantment leaves the battlefield. (Those permanents return under their owners' control.)"
  ]

def gravebornMuse : CardDef :=
  fromOracle [
    "Graveborn Muse",
    "{2}{B}{B}",
    "Creature — Zombie Spirit",
    "3/3",
    "At the beginning of your upkeep, you draw X cards and lose X life, where X is the number of Zombies you control."
  ]

def hazoretsMonument : CardDef :=
  fromOracle [
    "Hazoret's Monument",
    "{3}",
    "Legendary Artifact",
    "Red creature spells you cast cost {1} less to cast.",
    "Whenever you cast a creature spell, you may discard a card. If you do, draw a card."
  ]

def headlessRider : CardDef :=
  fromOracle [
    "Headless Rider",
    "{2}{B}",
    "Creature — Zombie",
    "3/1",
    "Whenever this creature or another nontoken Zombie you control dies, create a 2/2 black Zombie creature token."
  ]

def hellkiteCharger : CardDef :=
  fromOracle [
    "Hellkite Charger",
    "{4}{R}{R}",
    "Creature — Dragon",
    "5/5",
    "Flying, haste",
    "Whenever this creature attacks, you may pay {5}{R}{R}. If you do, untap all attacking creatures and after this phase, there is an additional combat phase."
  ]

def hitTheMotherLode : CardDef :=
  fromOracle [
    "Hit the Mother Lode",
    "{4}{R}{R}{R}",
    "Sorcery",
    "Discover 10. If the discovered card's mana value is less than 10, create a number of tapped Treasure tokens equal to the difference. (To discover 10, exile cards from the top of your library until you exile a nonland card with mana value 10 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def hulkingRaptor : CardDef :=
  fromOracle [
    "Hulking Raptor",
    "{2}{G}{G}",
    "Creature — Dinosaur",
    "5/3",
    "Ward {2}",
    "At the beginning of your first main phase, add {G}{G}."
  ]

def ichorWellspring : CardDef :=
  fromOracle [
    "Ichor Wellspring",
    "{2}",
    "Artifact",
    "When this artifact enters or is put into a graveyard from the battlefield, draw a card."
  ]

def ilysianCaryatid : CardDef :=
  fromOracle [
    "Ilysian Caryatid",
    "{1}{G}",
    "Creature — Plant",
    "1/1",
    "{T}: Add one mana of any color. If you control a creature with power 4 or greater, add two mana of any one color instead."
  ]

def infernalIdol : CardDef :=
  fromOracle [
    "Infernal Idol",
    "{3}",
    "Artifact",
    "{T}: Add {B}.",
    "{1}{B}{B}, {T}, Sacrifice this artifact: You draw two cards and lose 2 life."
  ]

def invokeTheDivine : CardDef :=
  fromOracle [
    "Invoke the Divine",
    "{2}{W}",
    "Instant",
    "Destroy target artifact or enchantment. You gain 4 life."
  ]

def josuVessLichKnight : CardDef :=
  fromOracle [
    "Josu Vess, Lich Knight",
    "{2}{B}{B}",
    "Legendary Creature — Zombie Knight",
    "4/5",
    "Kicker {5}{B} (You may pay an additional {5}{B} as you cast this spell.)",
    "Menace",
    "When Josu Vess enters, if he was kicked, create eight 2/2 black Zombie Knight creature tokens with menace."
  ]

def kalitasTraitorOfGhet : CardDef :=
  fromOracle [
    "Kalitas, Traitor of Ghet",
    "{2}{B}{B}",
    "Legendary Creature — Vampire Warrior",
    "3/4",
    "Lifelink",
    "If a nontoken creature an opponent controls would die, instead exile that card and create a 2/2 black Zombie creature token.",
    "{2}{B}, Sacrifice another Vampire or Zombie: Put two +1/+1 counters on Kalitas."
  ]

def kenrithsTransformation : CardDef :=
  fromOracle [
    "Kenrith's Transformation",
    "{1}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, draw a card.",
    "Enchanted creature loses all abilities and is a green Elk creature with base power and toughness 3/3. (It loses all other card types and creature types.)"
  ]

def launchMishap : CardDef :=
  fromOracle [
    "Launch Mishap",
    "{2}{U}",
    "Instant",
    "Counter target creature or planeswalker spell. Create a 1/1 colorless Thopter artifact creature token with flying."
  ]

def lilianasMastery : CardDef :=
  fromOracle [
    "Liliana's Mastery",
    "{3}{B}{B}",
    "Enchantment",
    "Zombies you control get +1/+1.",
    "When this enchantment enters, create two 2/2 black Zombie creature tokens."
  ]

def lilianasReaver : CardDef :=
  fromOracle [
    "Liliana's Reaver",
    "{2}{B}{B}",
    "Creature — Zombie",
    "4/3",
    "Deathtouch",
    "Whenever this creature deals combat damage to a player, that player discards a card and you create a tapped 2/2 black Zombie creature token."
  ]

def linvalaThePreserver : CardDef :=
  fromOracle [
    "Linvala, the Preserver",
    "{4}{W}{W}",
    "Legendary Creature — Angel",
    "5/5",
    "Flying",
    "When Linvala enters, if an opponent has more life than you, you gain 5 life.",
    "When Linvala enters, if an opponent controls more creatures than you, create a 3/3 white Angel creature token with flying."
  ]

def llanowarTribe : CardDef :=
  fromOracle [
    "Llanowar Tribe",
    "{G}{G}{G}",
    "Creature — Elf Druid",
    "3/3",
    "{T}: Add {G}{G}{G}."
  ]

def magmaquake : CardDef :=
  fromOracle [
    "Magmaquake",
    "{X}{R}{R}",
    "Instant",
    "Magmaquake deals X damage to each creature without flying and each planeswalker."
  ]

def managorgerHydra : CardDef :=
  fromOracle [
    "Managorger Hydra",
    "{2}{G}",
    "Creature — Hydra",
    "1/1",
    "Trample",
    "Whenever a player casts a spell, put a +1/+1 counter on this creature."
  ]

def marbleDiamond : CardDef :=
  fromOracle [
    "Marble Diamond",
    "{2}",
    "Artifact",
    "This artifact enters tapped.",
    "{T}: Add {W}."
  ]

def marchesasDecree : CardDef :=
  fromOracle [
    "Marchesa's Decree",
    "{3}{B}",
    "Enchantment",
    "When this enchantment enters, you become the monarch.",
    "Whenever a creature attacks you or a planeswalker you control, that creature's controller loses 1 life."
  ]

def masterTransmuter : CardDef :=
  fromOracle [
    "Master Transmuter",
    "{3}{U}",
    "Artifact Creature — Human Artificer",
    "1/2",
    "{U}, {T}, Return an artifact you control to its owner's hand: You may put an artifact card from your hand onto the battlefield."
  ]

def masterOfEtherium : CardDef :=
  fromOracle [
    "Master of Etherium",
    "{2}{U}",
    "Artifact Creature — Vedalken Wizard",
    "*/*",
    "Master of Etherium's power and toughness are each equal to the number of artifacts you control.",
    "Other artifact creatures you control get +1/+1."
  ]

def merchantOfTruth : CardDef :=
  fromOracle [
    "Merchant of Truth",
    "{2}{W}{W}",
    "Creature — Angel Detective",
    "2/5",
    "Flying",
    "Whenever a nontoken creature you control dies, investigate.",
    "Clues you control have exalted. (Whenever a creature you control attacks alone, that creature gets +1/+1 until end of turn for each instance of exalted among permanents you control.)"
  ]

def metropolisReformer : CardDef :=
  fromOracle [
    "Metropolis Reformer",
    "{2}{W}",
    "Creature — Angel Cleric",
    "2/3",
    "Flying, vigilance",
    "You have hexproof.",
    "Whenever this creature is dealt damage, you gain that much life."
  ]

def minionOfTheMighty : CardDef :=
  fromOracle [
    "Minion of the Mighty",
    "{R}",
    "Creature — Kobold",
    "0/1",
    "Menace",
    "Pack tactics — Whenever this creature attacks, if you attacked with creatures with total power 6 or greater this combat, you may put a Dragon creature card from your hand onto the battlefield tapped and attacking."
  ]

def mireTriton : CardDef :=
  fromOracle [
    "Mire Triton",
    "{1}{B}",
    "Creature — Zombie Merfolk",
    "2/1",
    "Deathtouch",
    "When this creature enters, mill two cards and you gain 2 life. (To mill two cards, put the top two cards of your library into your graveyard.)"
  ]

def misleadingSignpost : CardDef :=
  fromOracle [
    "Misleading Signpost",
    "{2}{U}",
    "Artifact",
    "Flash",
    "When this artifact enters during the declare attackers step, you may reselect which player or permanent target attacking creature is attacking. (It can't attack its controller or their permanents.)",
    "{T}: Add {U}."
  ]

def monstrousOnslaught : CardDef :=
  fromOracle [
    "Monstrous Onslaught",
    "{3}{G}{G}",
    "Sorcery",
    "Monstrous Onslaught deals X damage divided as you choose among any number of target creatures, where X is the greatest power among creatures you control as you cast this spell."
  ]

def mutilate : CardDef :=
  fromOracle [
    "Mutilate",
    "{2}{B}{B}",
    "Sorcery",
    "All creatures get -1/-1 until end of turn for each Swamp you control."
  ]

def myrRetriever : CardDef :=
  fromOracle [
    "Myr Retriever",
    "{2}",
    "Artifact Creature — Myr",
    "1/1",
    "When this creature dies, return another target artifact card from your graveyard to your hand."
  ]

def necroticHex : CardDef :=
  fromOracle [
    "Necrotic Hex",
    "{6}{B}",
    "Sorcery",
    "Each player sacrifices six creatures of their choice. You create six tapped 2/2 black Zombie creature tokens."
  ]

def nettlecyst : CardDef :=
  fromOracle [
    "Nettlecyst",
    "{3}",
    "Artifact — Equipment",
    "Living weapon (When this Equipment enters, create a 0/0 black Phyrexian Germ creature token, then attach this to it.)",
    "Equipped creature gets +1/+1 for each artifact and/or enchantment you control.",
    "Equip {2}"
  ]

def nevinyrralsDisk : CardDef :=
  fromOracle [
    "Nevinyrral's Disk",
    "{4}",
    "Artifact",
    "This artifact enters tapped.",
    "{1}, {T}: Destroy all artifacts, creatures, and enchantments."
  ]

def nornsChoirmaster : CardDef :=
  fromOracle [
    "Norn's Choirmaster",
    "{3}{W}{W}",
    "Creature — Phyrexian Angel",
    "5/4",
    "Flying, first strike",
    "Whenever a commander you control enters or attacks, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def noxiousGhoul : CardDef :=
  fromOracle [
    "Noxious Ghoul",
    "{3}{B}{B}",
    "Creature — Zombie",
    "3/3",
    "Whenever this creature or another Zombie enters, all non-Zombie creatures get -1/-1 until end of turn."
  ]

def openTheGraves : CardDef :=
  fromOracle [
    "Open the Graves",
    "{3}{B}{B}",
    "Enchantment",
    "Whenever a nontoken creature you control dies, create a 2/2 black Zombie creature token."
  ]

def orbOfDragonkind : CardDef :=
  fromOracle [
    "Orb of Dragonkind",
    "{1}{R}",
    "Artifact",
    "{1}, {T}: Add two mana in any combination of colors. Spend this mana only to cast Dragon spells or activate abilities of Dragons.",
    "{R}, {T}, Sacrifice this artifact: Look at the top seven cards of your library. You may reveal a Dragon card from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def outpostSiege : CardDef :=
  fromOracle [
    "Outpost Siege",
    "{3}{R}",
    "Enchantment",
    "As this enchantment enters, choose Khans or Dragons.",
    "• Khans — At the beginning of your upkeep, exile the top card of your library. Until end of turn, you may play that card.",
    "• Dragons — Whenever a creature you control leaves the battlefield, this enchantment deals 1 damage to any target."
  ]

def oversoldCemetery : CardDef :=
  fromOracle [
    "Oversold Cemetery",
    "{1}{B}",
    "Enchantment",
    "At the beginning of your upkeep, if you have four or more creature cards in your graveyard, you may return target creature card from your graveyard to your hand."
  ]

def palladiumMyr : CardDef :=
  fromOracle [
    "Palladium Myr",
    "{3}",
    "Artifact Creature — Myr",
    "2/2",
    "{T}: Add {C}{C}."
  ]

def psychosisCrawler : CardDef :=
  fromOracle [
    "Psychosis Crawler",
    "{5}",
    "Artifact Creature — Phyrexian Horror",
    "*/*",
    "Psychosis Crawler's power and toughness are each equal to the number of cards in your hand.",
    "Whenever you draw a card, each opponent loses 1 life."
  ]

def pugnaciousHammerskull : CardDef :=
  fromOracle [
    "Pugnacious Hammerskull",
    "{2}{G}",
    "Creature — Dinosaur",
    "6/6",
    "Whenever this creature attacks while you don't control another Dinosaur, put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def radiantFountain : CardDef :=
  fromOracle [
    "Radiant Fountain",
    "Land",
    "When this land enters, you gain 2 life.",
    "{T}: Add {C}."
  ]

def ramThrough : CardDef :=
  fromOracle [
    "Ram Through",
    "{1}{G}",
    "Instant",
    "Target creature you control deals damage equal to its power to target creature you don't control. If the creature you control has trample, excess damage is dealt to that creature's controller instead."
  ]

def razorlashTransmogrant : CardDef :=
  fromOracle [
    "Razorlash Transmogrant",
    "{2}",
    "Artifact Creature — Zombie",
    "3/1",
    "This creature can't block.",
    "{4}{B}{B}: Return this card from your graveyard to the battlefield with a +1/+1 counter on it. This ability costs {4} less to activate if an opponent controls four or more nonbasic lands."
  ]

def remoteIsle : CardDef :=
  fromOracle [
    "Remote Isle",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U}.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def researchThief : CardDef :=
  fromOracle [
    "Research Thief",
    "{4}{U}",
    "Artifact Creature — Moonfolk Wizard",
    "3/3",
    "Flash",
    "Flying",
    "Whenever an artifact creature you control deals combat damage to a player, draw a card."
  ]

def reyaDawnbringer : CardDef :=
  fromOracle [
    "Reya Dawnbringer",
    "{6}{W}{W}{W}",
    "Legendary Creature — Angel",
    "4/6",
    "Flying",
    "At the beginning of your upkeep, you may return target creature card from your graveyard to the battlefield."
  ]

def rhonasTheIndomitable : CardDef :=
  fromOracle [
    "Rhonas the Indomitable",
    "{2}{G}",
    "Legendary Creature — God",
    "5/5",
    "Deathtouch, indestructible",
    "Rhonas can't attack or block unless you control another creature with power 4 or greater.",
    "{2}{G}: Another target creature gets +2/+0 and gains trample until end of turn."
  ]

def rhonassMonument : CardDef :=
  fromOracle [
    "Rhonas's Monument",
    "{3}",
    "Legendary Artifact",
    "Green creature spells you cast cost {1} less to cast.",
    "Whenever you cast a creature spell, target creature you control gets +2/+2 and gains trample until end of turn."
  ]

def ripjawRaptor : CardDef :=
  fromOracle [
    "Ripjaw Raptor",
    "{2}{G}{G}",
    "Creature — Dinosaur",
    "4/5",
    "Enrage — Whenever this creature is dealt damage, draw a card."
  ]

def rishkarsExpertise : CardDef :=
  fromOracle [
    "Rishkar's Expertise",
    "{4}{G}{G}",
    "Sorcery",
    "Draw cards equal to the greatest power among creatures you control.",
    "You may cast a spell with mana value 5 or less from your hand without paying its mana cost."
  ]

def scourgeOfValkas : CardDef :=
  fromOracle [
    "Scourge of Valkas",
    "{2}{R}{R}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying",
    "Whenever this creature or another Dragon you control enters, it deals X damage to any target, where X is the number of Dragons you control.",
    "{R}: This creature gets +1/+0 until end of turn."
  ]

def scrapshooter : CardDef :=
  fromOracle [
    "Scrapshooter",
    "{1}{G}{G}",
    "Creature — Raccoon Archer",
    "4/4",
    "Gift a card (You may promise an opponent a gift as you cast this spell. If you do, when it enters, they draw a card.)",
    "Reach",
    "When this creature enters, if the gift was promised, destroy target artifact or enchantment an opponent controls."
  ]

def searchThePremises : CardDef :=
  fromOracle [
    "Search the Premises",
    "{3}{W}",
    "Enchantment",
    "Whenever a creature attacks you or a planeswalker you control, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def segovianAngel : CardDef :=
  fromOracle [
    "Segovian Angel",
    "{W}",
    "Creature — Angel",
    "1/1",
    "Flying, vigilance"
  ]

def sepharaSkysBlade : CardDef :=
  fromOracle [
    "Sephara, Sky's Blade",
    "{4}{W}{W}{W}",
    "Legendary Creature — Angel",
    "7/7",
    "You may pay {W} and tap four untapped creatures you control with flying rather than pay this spell's mana cost.",
    "Flying, lifelink",
    "Other creatures you control with flying have indestructible. (Damage and effects that say \"destroy\" don't destroy them.)"
  ]

def seraphSanctuary : CardDef :=
  fromOracle [
    "Seraph Sanctuary",
    "Land",
    "When this land enters, you gain 1 life.",
    "Whenever an Angel you control enters, you gain 1 life.",
    "{T}: Add {C}."
  ]

def seraphOfTheSword : CardDef :=
  fromOracle [
    "Seraph of the Sword",
    "{3}{W}",
    "Creature — Angel",
    "3/3",
    "Flying",
    "Prevent all combat damage that would be dealt to this creature."
  ]

def serraAvenger : CardDef :=
  fromOracle [
    "Serra Avenger",
    "{W}{W}",
    "Creature — Angel",
    "3/3",
    "You can't cast Serra Avenger during your first, second, or third turns of the game.",
    "Flying, vigilance"
  ]

def shimmerMyr : CardDef :=
  fromOracle [
    "Shimmer Myr",
    "{3}",
    "Artifact Creature — Myr",
    "2/2",
    "Flash",
    "You may cast artifact spells as though they had flash."
  ]

def shivanDevastator : CardDef :=
  fromOracle [
    "Shivan Devastator",
    "{X}{R}",
    "Creature — Dragon Hydra",
    "0/0",
    "Flying, haste",
    "This creature enters with X +1/+1 counters on it."
  ]

def signInBlood : CardDef :=
  fromOracle [
    "Sign in Blood",
    "{B}{B}",
    "Sorcery",
    "Target player draws two cards and loses 2 life."
  ]

def silverMyr : CardDef :=
  fromOracle [
    "Silver Myr",
    "{2}",
    "Artifact Creature — Myr",
    "1/1",
    "{T}: Add {U}."
  ]

def skylineDespot : CardDef :=
  fromOracle [
    "Skyline Despot",
    "{5}{R}{R}",
    "Creature — Dragon",
    "5/5",
    "Flying",
    "When this creature enters, you become the monarch.",
    "At the beginning of your upkeep, if you're the monarch, create a 5/5 red Dragon creature token with flying."
  ]

def soullessOne : CardDef :=
  fromOracle [
    "Soulless One",
    "{3}{B}",
    "Creature — Zombie Avatar",
    "*/*",
    "Soulless One's power and toughness are each equal to the number of Zombies on the battlefield plus the number of Zombie cards in all graveyards."
  ]

def spinerockKnoll : CardDef :=
  fromOracle [
    "Spinerock Knoll",
    "Land",
    "Hideaway 4 (When this land enters, look at the top four cards of your library, exile one face down, then put the rest on the bottom in a random order.)",
    "This land enters tapped.",
    "{T}: Add {R}.",
    "{R}, {T}: You may play the exiled card without paying its mana cost if an opponent was dealt 7 or more damage this turn."
  ]

def spireGolem : CardDef :=
  fromOracle [
    "Spire Golem",
    "{6}",
    "Artifact Creature — Golem",
    "2/4",
    "Affinity for Islands (This spell costs {1} less to cast for each Island you control.)",
    "Flying"
  ]

def starnheimAspirant : CardDef :=
  fromOracle [
    "Starnheim Aspirant",
    "{2}{W}",
    "Creature — Human Cleric",
    "2/2",
    "Angel spells you cast cost {2} less to cast."
  ]

def steelLeafChampion : CardDef :=
  fromOracle [
    "Steel Leaf Champion",
    "{G}{G}{G}",
    "Creature — Elf Knight",
    "5/4",
    "This creature can't be blocked by creatures with power 2 or less."
  ]

def sunblastAngel : CardDef :=
  fromOracle [
    "Sunblast Angel",
    "{4}{W}{W}",
    "Creature — Angel",
    "4/5",
    "Flying",
    "When this creature enters, destroy all tapped creatures."
  ]

def surrakAndGoreclaw : CardDef :=
  fromOracle [
    "Surrak and Goreclaw",
    "{4}{G}{G}",
    "Legendary Creature — Human Bear",
    "6/5",
    "Trample",
    "Other creatures you control have trample.",
    "Whenever another nontoken creature you control enters, put a +1/+1 counter on it. It gains haste until end of turn."
  ]

def syphonFlesh : CardDef :=
  fromOracle [
    "Syphon Flesh",
    "{4}{B}",
    "Sorcery",
    "Each other player sacrifices a creature of their choice. You create a 2/2 black Zombie creature token for each creature sacrificed this way."
  ]

def tamiyosLogbook : CardDef :=
  fromOracle [
    "Tamiyo's Logbook",
    "{2}{U}",
    "Artifact — Book",
    "{5}{U}, {T}: Draw a card. This ability costs {1} less to activate for each other artifact you control."
  ]

def tamiyosSafekeeping : CardDef :=
  fromOracle [
    "Tamiyo's Safekeeping",
    "{G}",
    "Instant",
    "Target permanent you control gains hexproof and indestructible until end of turn. You gain 2 life. (A permanent with hexproof and indestructible can't be the target of spells or abilities your opponents control. Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def tangleweaveArmor : CardDef :=
  fromOracle [
    "Tangleweave Armor",
    "{2}{G}{G}",
    "Artifact — Equipment",
    "Living weapon (When this Equipment enters, create a 0/0 black Phyrexian Germ creature token, then attach this to it.)",
    "Equipped creature gets +X/+X, where X is the greatest mana value among your commanders.",
    "Equip {4}"
  ]

def tendrilsOfCorruption : CardDef :=
  fromOracle [
    "Tendrils of Corruption",
    "{3}{B}",
    "Instant",
    "Tendrils of Corruption deals X damage to target creature and you gain X life, where X is the number of Swamps you control."
  ]

def theElderDragonWar : CardDef :=
  fromOracle [
    "The Elder Dragon War",
    "{2}{R}{R}",
    "Enchantment — Saga",
    "Read ahead (Choose a chapter and start with that many lore counters. Add one after your draw step. Skipped chapters don't trigger. Sacrifice after III.)",
    "I — This Saga deals 2 damage to each creature and each opponent.",
    "II — Discard any number of cards, then draw that many cards.",
    "III — Create a 4/4 red Dragon creature token with flying."
  ]

def thickestInTheThicket : CardDef :=
  fromOracle [
    "Thickest in the Thicket",
    "{3}{G}{G}",
    "Enchantment",
    "When this enchantment enters, put X +1/+1 counters on target creature, where X is that creature's power.",
    "At the beginning of your end step, draw two cards if you control the creature with the greatest power or tied for the greatest power."
  ]

def thrabenWatcher : CardDef :=
  fromOracle [
    "Thraben Watcher",
    "{2}{W}{W}",
    "Creature — Angel",
    "2/2",
    "Flying, vigilance",
    "Other nontoken creatures you control get +1/+1 and have vigilance."
  ]

def tranquilThicket : CardDef :=
  fromOracle [
    "Tranquil Thicket",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G}.",
    "Cycling {G} ({G}, Discard this card: Draw a card.)"
  ]

def tyrantsFamiliar : CardDef :=
  fromOracle [
    "Tyrant's Familiar",
    "{5}{R}{R}",
    "Creature — Dragon",
    "5/5",
    "Flying, haste",
    "Lieutenant — As long as you control your commander, this creature gets +2/+2 and has \"Whenever this creature attacks, it deals 7 damage to target creature defending player controls.\""
  ]

def undeadWarchief : CardDef :=
  fromOracle [
    "Undead Warchief",
    "{2}{B}{B}",
    "Creature — Zombie",
    "1/1",
    "Zombie spells you cast cost {1} less to cast.",
    "Zombie creatures you control get +2/+1."
  ]

def utvaraHellkite : CardDef :=
  fromOracle [
    "Utvara Hellkite",
    "{6}{R}{R}",
    "Creature — Dragon",
    "6/6",
    "Flying",
    "Whenever a Dragon you control attacks, create a 6/6 red Dragon creature token with flying."
  ]

def vanquishersBanner : CardDef :=
  fromOracle [
    "Vanquisher's Banner",
    "{5}",
    "Artifact",
    "As this artifact enters, choose a creature type.",
    "Creatures you control of the chosen type get +1/+1.",
    "Whenever you cast a creature spell of the chosen type, draw a card."
  ]

def vedalkenArchmage : CardDef :=
  fromOracle [
    "Vedalken Archmage",
    "{2}{U}{U}",
    "Creature — Vedalken Wizard",
    "0/2",
    "Whenever you cast an artifact spell, draw a card."
  ]

def vengefulDead : CardDef :=
  fromOracle [
    "Vengeful Dead",
    "{3}{B}",
    "Creature — Zombie",
    "3/2",
    "Whenever this creature or another Zombie dies, each opponent loses 1 life."
  ]

def verdantSunsAvatar : CardDef :=
  fromOracle [
    "Verdant Sun's Avatar",
    "{5}{G}{G}",
    "Creature — Dinosaur Avatar",
    "5/5",
    "Whenever this creature or another creature you control enters, you gain life equal to that creature's toughness."
  ]

def whiptongueHydra : CardDef :=
  fromOracle [
    "Whiptongue Hydra",
    "{5}{G}",
    "Creature — Lizard Hydra",
    "4/4",
    "Reach",
    "When this creature enters, destroy all creatures with flying. Put a +1/+1 counter on this creature for each creature destroyed this way."
  ]

def whispererOfTheWilds : CardDef :=
  fromOracle [
    "Whisperer of the Wilds",
    "{1}{G}",
    "Creature — Human Shaman",
    "0/2",
    "{T}: Add {G}.",
    "Ferocious — {T}: Add {G}{G}. Activate only if you control a creature with power 4 or greater."
  ]

def wightOfPrecinctSix : CardDef :=
  fromOracle [
    "Wight of Precinct Six",
    "{1}{B}",
    "Creature — Zombie",
    "1/1",
    "This creature gets +1/+1 for each creature card in your opponents' graveyards."
  ]

def witchsClinic : CardDef :=
  fromOracle [
    "Witch's Clinic",
    "Land",
    "{T}: Add {C}.",
    "{2}, {T}: Target commander gains lifelink until end of turn."
  ]

def witchsCottage : CardDef :=
  fromOracle [
    "Witch's Cottage",
    "Land — Swamp",
    "({T}: Add {B}.)",
    "This land enters tapped unless you control three or more other Swamps.",
    "When this land enters untapped, you may put target creature card from your graveyard on top of your library."
  ]

def wojekInvestigator : CardDef :=
  fromOracle [
    "Wojek Investigator",
    "{2}{W}",
    "Creature — Angel Detective",
    "2/4",
    "Flying, vigilance",
    "At the beginning of your upkeep, investigate once for each opponent who has more cards in hand than you. (To investigate, create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def yevaNaturesHerald : CardDef :=
  fromOracle [
    "Yeva, Nature's Herald",
    "{2}{G}{G}",
    "Legendary Creature — Elf Shaman",
    "4/4",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "You may cast green creature spells as though they had flash."
  ]

/-- Every unique playable card in *Magic: The Gathering Foundations Commander* (FDC). -/
@[irreducible, noinline] def foundationsCommanderCards : Array CardDef := #[
  abrade,
  adaptiveOmnitool,
  aetherSpellbomb,
  aetherize,
  allIsDust,
  alwaysWatching,
  ambitionsCost,
  angelOfFinality,
  angelOfVitality,
  angelOfTheRuins,
  angelicDestiny,
  angelicFieldMarshal,
  angelicSleuth,
  anger,
  arachnogenesis,
  arastaOfTheEndlessWeb,
  arcaneSignet,
  archangelOfTithes,
  armyOfTheDamned,
  atsushiTheBlazingSky,
  austereCommand,
  ayaraFirstOfLocthwain,
  badMoon,
  barrenMoor,
  basiliskCollar,
  beastWhisperer,
  beastWithin,
  birdsOfParadise,
  bishopOfWings,
  biteDown,
  bitterReunion,
  blasphemousAct,
  bojukaBog,
  bondersEnclave,
  bontusMonument,
  breachingDragonstorm,
  breathWeapon,
  broodstar,
  buriedRuin,
  carnageTyrant,
  carnelianOrbOfDragonkind,
  carrionFeeder,
  castleLocthwain,
  cemeteryReaper,
  cemeteryRecruitment,
  chainReaction,
  challengerTroll,
  championOfThePerished,
  chandrasIgnition,
  chaosWarp,
  charcoalDiamond,
  chiefOfTheFoundry,
  cleansingNova,
  clifftopLookout,
  collectiveResistance,
  colossalMajesty,
  commandTower,
  commandersSphere,
  consumedByGreed,
  consumingCorruption,
  countOnLuck,
  counterspell,
  courtOfGrace,
  crucibleOfFire,
  cryptbreaker,
  cultivatorsCaravan,
  curiousAltisaur,
  cursedMirror,
  cutADeal,
  darksteelCitadel,
  darksteelJuggernaut,
  dayOfJudgment,
  dazzlingAngel,
  deathBaron,
  defyDeath,
  destroyEvil,
  diregrafColossus,
  dragonTempest,
  dragonsHoard,
  dragonhawkFatesTempest,
  dragonlordsServant,
  dragonmasterOutcast,
  dragonspeakerShaman,
  dragonstormGlobe,
  drakusethMawOfFlames,
  dungroveElder,
  duplicant,
  elderGargaroth,
  elementalBond,
  elvishMystic,
  emeriaShepherd,
  endlessAtlas,
  endlessRanksOfTheDead,
  eternalTaskmaster,
  etheriumSculptor,
  exemplarOfLight,
  exorcise,
  ezurisPredation,
  fallFromFavor,
  fatefulAbsence,
  fireDiamond,
  firemaneCommando,
  firespitterWhelp,
  fleshbagMarauder,
  forgottenCave,
  forsakenMonument,
  foundryInspector,
  foundryOfTheConsuls,
  fyndhornElves,
  garruksPackleader,
  garruksUprising,
  geierReachSanitarium,
  ghaltaPrimalHunger,
  ghoulcallerGisa,
  giadaFontOfHope,
  gigantosaurus,
  goForTheThroat,
  godEternalBontu,
  goddricCloakedReveler,
  goldlustTriad,
  goreclawTerrorOfQalSisma,
  graazUnstoppableJuggernaut,
  graspOfFate,
  graveTitan,
  gravebornMuse,
  gravecrawler,
  grayMerchantOfAsphodel,
  harmonize,
  havenOfTheSpiritDragon,
  hazoretsMonument,
  headlessRider,
  hedronArchive,
  hellkiteCharger,
  heraldOfEternalDawn,
  heraldOfWar,
  heraldsHorn,
  heraldicBanner,
  hitTheMotherLode,
  hulkingRaptor,
  ichorWellspring,
  ilysianCaryatid,
  infernalIdol,
  inspiringOverseer,
  invokeTheDivine,
  josuVessLichKnight,
  kalitasTraitorOfGhet,
  kappaCannoneer,
  kenrithsTransformation,
  lathlissDragonQueen,
  launchMishap,
  leylineTyrant,
  lightningBolt,
  lilianasMastery,
  lilianasReaver,
  linvalaThePreserver,
  llanowarElves,
  llanowarTribe,
  lonelySandbar,
  lootExuberantExplorer,
  lordOfTheAccursed,
  lordOfTheUndead,
  lyraDawnbringer,
  magmaquake,
  manaGeyser,
  managorgerHydra,
  marbleDiamond,
  marchesasDecree,
  masterTransmuter,
  masterOfEtherium,
  mazemindTome,
  memorialToFolly,
  memoryGuardian,
  merchantOfTruth,
  metallicMimic,
  meteorGolem,
  metropolisReformer,
  midnightReaper,
  mindStone,
  mindsEye,
  minionOfTheMighty,
  mireTriton,
  misleadingSignpost,
  moanOfTheUnhallowed,
  monstrousOnslaught,
  mosswortBridge,
  mutilate,
  myrBattlesphere,
  myrRetriever,
  necroticHex,
  negate,
  nettlecyst,
  nevinyrralsDisk,
  nightsWhisper,
  nogiDracoZealot,
  nornsChoirmaster,
  noxiousGhoul,
  openTheGraves,
  orbOfDragonkind,
  ornithopterOfParadise,
  outpostSiege,
  oversoldCemetery,
  overwhelmingStampede,
  padeemConsulOfInnovation,
  palladiumMyr,
  paradiseDruid,
  parapetThrasher,
  patchworkBanner,
  phyrexianArena,
  propaganda,
  psychosisCrawler,
  pugnaciousHammerskull,
  pullFromTomorrow,
  radiantFountain,
  ramThrough,
  rapaciousDragon,
  razorlashTransmogrant,
  regalImperiosaur,
  remoteIsle,
  researchThief,
  reyaDawnbringer,
  rhonasTheIndomitable,
  rhonassMonument,
  righteousValkyrie,
  ripjawRaptor,
  rishkarsExpertise,
  rishkarPeemaRenegade,
  roguesPassage,
  saiMasterThopterist,
  sarkhanDragonAscendant,
  scavengerGrounds,
  scavengingOoze,
  scourgeOfValkas,
  scourgeOfTheThrone,
  scrapshooter,
  scrawlingCrawler,
  searchThePremises,
  secludedSteppe,
  secretRendezvous,
  segovianAngel,
  sepharaSkysBlade,
  seraphSanctuary,
  seraphOfTheSword,
  serraAvenger,
  shamanicRevelation,
  shimmerDragon,
  shimmerMyr,
  shivanDevastator,
  signInBlood,
  silverMyr,
  skylineDespot,
  skysovereignConsulFlagship,
  solRing,
  soulGuideLantern,
  soullessOne,
  speakerOfTheHeavens,
  spinerockKnoll,
  spireGolem,
  spitFlame,
  starnheimAspirant,
  steelHellkite,
  steelLeafChampion,
  steelOverseer,
  sunblastAngel,
  surrakAndGoreclaw,
  surrakTheHuntCaller,
  swiftfootBoots,
  swordsToPlowshares,
  syphonFlesh,
  tamiyosLogbook,
  tamiyosSafekeeping,
  tangleweaveArmor,
  taureanMauler,
  templeOfTheFalseGod,
  tendrilsOfCorruption,
  terrianWorldTyrant,
  terrorOfMountVelus,
  theElderDragonWar,
  thickestInTheThicket,
  thirstForKnowledge,
  thopterFabricator,
  thopterSpyNetwork,
  thoughtMonitor,
  thoughtVessel,
  thoughtcast,
  thrabenWatcher,
  thrashingBrontodon,
  thrillOfPossibility,
  thunderbreakRegent,
  thundermaneDragon,
  tomeOfLegends,
  tranquilThicket,
  tyrantsFamiliar,
  undeadAugur,
  undeadButler,
  undeadWarchief,
  unexpectedWindfall,
  unnaturalGrowth,
  utvaraHellkite,
  valorousStance,
  vanguardSeraph,
  vanquishersBanner,
  vedalkenArchmage,
  vengefulDead,
  verdantSunsAvatar,
  warRoom,
  warstormSurge,
  whiptongueHydra,
  whirlerRogue,
  whispererOfTheWilds,
  wightOfPrecinctSix,
  witchsClinic,
  witchsCottage,
  witheringTorment,
  wojekInvestigator,
  yevaNaturesHerald,
  youthfulValkyrie,
  zulAshurLichLord
]

end Mtg.Engine.Catalog
