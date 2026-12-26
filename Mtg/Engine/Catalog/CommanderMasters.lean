import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Aetherdrift
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbender
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.Fallout
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarthCommander
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.LostCavernsOfIxalanCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionBreakingNews
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionTheBigScore
import Mtg.Engine.Catalog.RavnicaClueEdition
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Catalog.WildsOfEldraineCommander
import Mtg.Engine.Catalog.WildsOfEldraineEnchantingTales

/-!
# Commander Masters catalog

Oracle characteristics for every unique playable card in *Commander
Masters* (CMM). Each new card is defined by its official Gatherer Oracle text,
and every rules line is modeled: no card keeps a line as printed text. Reprints
already defined in earlier catalog modules are reused directly.

Source: Gatherer set `CMM` (https://gatherer.wizards.com/sets/CMM; 1068 English
entries deduplicating to 737 unique playable Oracle cards: 332 new cards,
plus 405 reprints).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def abstruseArchaic : CardDef :=
  fromOracle [
    "Abstruse Archaic",
    "{4}",
    "Creature — Avatar",
    "3/4",
    "Vigilance",
    "{1}, {T}: Copy target activated or triggered ability you control from a colorless source. You may choose new targets for the copy. (Mana abilities can't be targeted.)"
  ]

def abundance : CardDef :=
  fromOracle [
    "Abundance",
    "{2}{G}{G}",
    "Enchantment",
    "If you would draw a card, you may instead choose land or nonland and reveal cards from the top of your library until you reveal a card of the chosen kind. Put that card into your hand and put all other cards revealed this way on the bottom of your library in any order."
  ]

def abundantHarvest : CardDef :=
  fromOracle [
    "Abundant Harvest",
    "{G}",
    "Sorcery",
    "Choose land or nonland. Reveal cards from the top of your library until you reveal a card of the chosen kind. Put that card into your hand and the rest on the bottom of your library in a random order."
  ]

def ainokBondKin : CardDef :=
  fromOracle [
    "Ainok Bond-Kin",
    "{1}{W}",
    "Creature — Dog Soldier",
    "2/1",
    "Outlast {1}{W} ({1}{W}, {T}: Put a +1/+1 counter on this creature. Outlast only as a sorcery.)",
    "Each creature you control with a +1/+1 counter on it has first strike."
  ]

def ajaniSteadfast : CardDef :=
  fromOracle [
    "Ajani Steadfast",
    "{3}{W}",
    "Legendary Planeswalker — Ajani",
    "Loyalty: 4",
    "+1: Until end of turn, up to one target creature gets +1/+1 and gains first strike, vigilance, and lifelink.",
    "−2: Put a +1/+1 counter on each creature you control and a loyalty counter on each other planeswalker you control.",
    "−7: You get an emblem with \"If a source would deal damage to you or a planeswalker you control, prevent all but 1 of that damage.\""
  ]

def akiriFearlessVoyager : CardDef :=
  fromOracle [
    "Akiri, Fearless Voyager",
    "{1}{R}{W}",
    "Legendary Creature — Kor Warrior",
    "3/3",
    "Whenever you attack a player with one or more equipped creatures, draw a card.",
    "{W}: You may unattach an Equipment from a creature you control. If you do, tap that creature and it gains indestructible until end of turn."
  ]

def alharuSolemnRitualist : CardDef :=
  fromOracle [
    "Alharu, Solemn Ritualist",
    "{4}{W}",
    "Legendary Creature — Human Monk",
    "3/3",
    "When Alharu enters, put a +1/+1 counter on each of up to two other target creatures.",
    "Whenever a nontoken creature you control with a +1/+1 counter on it dies, create a 1/1 white Spirit creature token with flying.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def almsCollector : CardDef :=
  fromOracle [
    "Alms Collector",
    "{3}{W}",
    "Creature — Cat Cleric",
    "3/4",
    "Flash",
    "If an opponent would draw two or more cards, instead you and that player each draw a card."
  ]

def anafenzaKinTreeSpirit : CardDef :=
  fromOracle [
    "Anafenza, Kin-Tree Spirit",
    "{W}{W}",
    "Legendary Creature — Spirit Soldier",
    "2/2",
    "Whenever another nontoken creature you control enters, bolster 1. (Choose a creature with the least toughness among creatures you control and put a +1/+1 counter on it.)"
  ]

def anaxHardenedInTheForge : CardDef :=
  fromOracle [
    "Anax, Hardened in the Forge",
    "{1}{R}{R}",
    "Legendary Enchantment Creature — Demigod",
    "*/3",
    "Anax's power is equal to your devotion to red. (Each {R} in the mana costs of permanents you control counts toward your devotion to red.)",
    "Whenever Anax or another nontoken creature you control dies, create a 1/1 red Satyr creature token with \"This token can't block.\" If the creature had power 4 or greater, create two of those tokens instead."
  ]

def aniktheaHandOfErebos : CardDef :=
  fromOracle [
    "Anikthea, Hand of Erebos",
    "{2}{W}{B}{G}",
    "Legendary Enchantment Creature — Demigod",
    "4/4",
    "Menace",
    "Other enchantment creatures you control have menace.",
    "Whenever Anikthea enters or attacks, exile up to one target non-Aura enchantment card from your graveyard. Create a token that's a copy of that card, except it's a 3/3 black Zombie creature in addition to its other types."
  ]

def animalMagnetism : CardDef :=
  fromOracle [
    "Animal Magnetism",
    "{4}{G}",
    "Sorcery",
    "Reveal the top five cards of your library. An opponent chooses a creature card from among them. Put that card onto the battlefield and the rest into your graveyard."
  ]

def aryelKnightOfWindgrace : CardDef :=
  fromOracle [
    "Aryel, Knight of Windgrace",
    "{2}{W}{B}",
    "Legendary Creature — Human Knight",
    "4/4",
    "Vigilance",
    "{2}{W}, {T}: Create a 2/2 white Knight creature token with vigilance.",
    "{B}, {T}, Tap X untapped Knights you control: Destroy target creature with power X or less."
  ]

def ashlingThePilgrim : CardDef :=
  fromOracle [
    "Ashling the Pilgrim",
    "{1}{R}",
    "Legendary Creature — Elemental Shaman",
    "1/1",
    "{1}{R}: Put a +1/+1 counter on Ashling. If this is the third time this ability has resolved this turn, remove all +1/+1 counters from Ashling, and it deals that much damage to each creature and each player."
  ]

def assaultSuit : CardDef :=
  fromOracle [
    "Assault Suit",
    "{4}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2, has haste, can't attack you or planeswalkers you control, and can't be sacrificed.",
    "At the beginning of each opponent's upkeep, you may have that player gain control of equipped creature until end of turn. If you do, untap it.",
    "Equip {3}"
  ]

def avatarOfSlaughter : CardDef :=
  fromOracle [
    "Avatar of Slaughter",
    "{6}{R}{R}",
    "Creature — Avatar",
    "8/8",
    "All creatures have double strike and attack each combat if able."
  ]

def azamiLadyOfScrolls : CardDef :=
  fromOracle [
    "Azami, Lady of Scrolls",
    "{2}{U}{U}{U}",
    "Legendary Creature — Human Wizard",
    "0/2",
    "Tap an untapped Wizard you control: Draw a card."
  ]

def balanWanderingKnight : CardDef :=
  fromOracle [
    "Balan, Wandering Knight",
    "{2}{W}{W}",
    "Legendary Creature — Cat Knight",
    "3/3",
    "First strike",
    "Balan has double strike as long as two or more Equipment are attached to it.",
    "{1}{W}: Attach all Equipment you control to Balan."
  ]

def baneOfBalaGed : CardDef :=
  fromOracle [
    "Bane of Bala Ged",
    "{7}",
    "Creature — Eldrazi",
    "7/5",
    "Whenever this creature attacks, defending player exiles two permanents they control."
  ]

def battleScreech : CardDef :=
  fromOracle [
    "Battle Screech",
    "{2}{W}{W}",
    "Sorcery",
    "Create two 1/1 white Bird creature tokens with flying.",
    "Flashback—Tap three untapped white creatures you control. (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def battleAtTheHelvault : CardDef :=
  fromOracle [
    "Battle at the Helvault",
    "{4}{W}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — For each player, exile up to one target non-Saga, nonland permanent that player controls until this Saga leaves the battlefield.",
    "III — Create Avacyn, a legendary 8/8 white Angel creature token with flying, vigilance, and indestructible."
  ]

def battleForBretagard : CardDef :=
  fromOracle [
    "Battle for Bretagard",
    "{1}{G}{W}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Create a 1/1 white Human Warrior creature token.",
    "II — Create a 1/1 green Elf Warrior creature token.",
    "III — Choose any number of artifact tokens and/or creature tokens you control with different names. For each of them, create a token that's a copy of it."
  ]

def bladeSliver : CardDef :=
  fromOracle [
    "Blade Sliver",
    "{2}{R}",
    "Creature — Sliver",
    "2/2",
    "All Sliver creatures get +1/+0."
  ]

def bloodAspirant : CardDef :=
  fromOracle [
    "Blood Aspirant",
    "{1}{R}",
    "Creature — Satyr Berserker",
    "1/1",
    "Whenever you sacrifice a permanent, put a +1/+1 counter on this creature.",
    "{1}{R}, {T}, Sacrifice a creature or enchantment: This creature deals 1 damage to target creature. That creature can't block this turn."
  ]

def bloodsporeThrinax : CardDef :=
  fromOracle [
    "Bloodspore Thrinax",
    "{2}{G}{G}",
    "Creature — Lizard",
    "2/2",
    "Devour 1 (As this creature enters, you may sacrifice any number of creatures. It enters with that many +1/+1 counters on it.)",
    "Each other creature you control enters with an additional X +1/+1 counters on it, where X is the number of +1/+1 counters on this creature."
  ]

def blurSliver : CardDef :=
  fromOracle [
    "Blur Sliver",
    "{2}{R}",
    "Creature — Sliver",
    "2/2",
    "Sliver creatures you control have haste. (They can attack and {T} as soon as they come under your control.)"
  ]

def bodyDouble : CardDef :=
  fromOracle [
    "Body Double",
    "{4}{U}",
    "Creature — Shapeshifter",
    "0/0",
    "You may have this creature enter as a copy of any creature card in a graveyard."
  ]

def bondersOrnament : CardDef :=
  fromOracle [
    "Bonder's Ornament",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color.",
    "{4}, {T}: Each player who controls a permanent named Bonder's Ornament draws a card."
  ]

def bonescytheSliver : CardDef :=
  fromOracle [
    "Bonescythe Sliver",
    "{3}{W}",
    "Creature — Sliver",
    "2/2",
    "Sliver creatures you control have double strike. (They deal both first-strike and regular combat damage.)"
  ]

def bonesplitterSliver : CardDef :=
  fromOracle [
    "Bonesplitter Sliver",
    "{3}{R}",
    "Creature — Sliver",
    "2/2",
    "All Sliver creatures get +2/+0."
  ]

def boompile : CardDef :=
  fromOracle [
    "Boompile",
    "{4}",
    "Artifact",
    "{T}: Flip a coin. If you win the flip, destroy all nonland permanents."
  ]

def boonOfTheSpiritRealm : CardDef :=
  fromOracle [
    "Boon of the Spirit Realm",
    "{3}{W}{W}",
    "Enchantment",
    "Constellation — Whenever this enchantment or another enchantment you control enters, put a blessing counter on this enchantment.",
    "Creatures you control get +1/+1 for each blessing counter on this enchantment."
  ]

def braidsConjurerAdept : CardDef :=
  fromOracle [
    "Braids, Conjurer Adept",
    "{2}{U}{U}",
    "Legendary Creature — Human Wizard",
    "2/2",
    "At the beginning of each player's upkeep, that player may put an artifact, creature, or land card from their hand onto the battlefield."
  ]

def brinelinTheMoonKraken : CardDef :=
  fromOracle [
    "Brinelin, the Moon Kraken",
    "{6}{U}{U}",
    "Legendary Creature — Kraken",
    "6/8",
    "When Brinelin enters and whenever you cast a spell with mana value 6 or greater, you may return target nonland permanent to its owner's hand.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def broodSliver : CardDef :=
  fromOracle [
    "Brood Sliver",
    "{4}{G}",
    "Creature — Sliver",
    "3/3",
    "Whenever a Sliver deals combat damage to a player, its controller may create a 1/1 colorless Sliver creature token."
  ]

def cabalPatriarch : CardDef :=
  fromOracle [
    "Cabal Patriarch",
    "{3}{B}{B}{B}",
    "Legendary Creature — Human Wizard",
    "5/5",
    "{2}{B}, Sacrifice a creature: Target creature gets -2/-2 until end of turn.",
    "{2}{B}, Exile a creature card from your graveyard: Target creature gets -2/-2 until end of turn."
  ]

def cacophonyUnleashed : CardDef :=
  fromOracle [
    "Cacophony Unleashed",
    "{5}{B}{B}",
    "Enchantment",
    "When this enchantment enters, if you cast it, destroy all nonenchantment creatures.",
    "Whenever this enchantment or another enchantment you control enters, until end of turn, this enchantment becomes a legendary 6/6 Nightmare God creature with menace and deathtouch. It's still an enchantment."
  ]

def cadaverImp : CardDef :=
  fromOracle [
    "Cadaver Imp",
    "{1}{B}{B}",
    "Creature — Imp",
    "1/1",
    "Flying",
    "When this creature enters, you may return target creature card from your graveyard to your hand."
  ]

def calamityOfTheTitans : CardDef :=
  fromOracle [
    "Calamity of the Titans",
    "{4}{C}{C}",
    "Sorcery",
    "As an additional cost to cast this spell, reveal a colorless creature card from your hand.",
    "Exile each creature and planeswalker with mana value less than the revealed card's mana value."
  ]

def calixDestinysHand : CardDef :=
  fromOracle [
    "Calix, Destiny's Hand",
    "{2}{G}{W}",
    "Legendary Planeswalker — Calix",
    "Loyalty: 4",
    "+1: Look at the top four cards of your library. You may reveal an enchantment card from among them and put that card into your hand. Put the rest on the bottom of your library in a random order.",
    "−3: Exile target creature or enchantment you don't control until target enchantment you control leaves the battlefield.",
    "−7: Return all enchantment cards from your graveyard to the battlefield."
  ]

def campfire : CardDef :=
  fromOracle [
    "Campfire",
    "{1}",
    "Artifact",
    "{1}, {T}: You gain 2 life.",
    "{2}, {T}, Exile this artifact: Put all commanders you own from the command zone and from your graveyard into your hand. Then shuffle your graveyard into your library."
  ]

def capriciousSliver : CardDef :=
  fromOracle [
    "Capricious Sliver",
    "{3}{R}",
    "Creature — Sliver",
    "3/3",
    "Sliver creatures you control have \"Whenever this creature deals combat damage to a player, exile the top card of your library. You may play that card this turn.\""
  ]

def captainRipleyVance : CardDef :=
  fromOracle [
    "Captain Ripley Vance",
    "{2}{R}",
    "Legendary Creature — Human Pirate",
    "3/2",
    "Whenever you cast your third spell each turn, put a +1/+1 counter on Captain Ripley Vance, then it deals damage equal to its power to any target."
  ]

def captureOfJingzhou : CardDef :=
  fromOracle [
    "Capture of Jingzhou",
    "{3}{U}{U}",
    "Sorcery",
    "Take an extra turn after this one."
  ]

def carrierThrall : CardDef :=
  fromOracle [
    "Carrier Thrall",
    "{1}{B}",
    "Creature — Vampire",
    "2/1",
    "When this creature dies, create a 1/1 colorless Eldrazi Scion creature token. It has \"Sacrifice this token: Add {C}.\""
  ]

def cartographersHawk : CardDef :=
  fromOracle [
    "Cartographer's Hawk",
    "{1}{W}",
    "Creature — Bird",
    "2/1",
    "Flying",
    "When this creature deals combat damage to a player who controls more lands than you, return it to its owner's hand. If you do, you may search your library for a Plains card, put it onto the battlefield tapped, then shuffle."
  ]

def chainerDementiaMaster : CardDef :=
  fromOracle [
    "Chainer, Dementia Master",
    "{3}{B}{B}",
    "Legendary Creature — Human Minion",
    "3/3",
    "All Nightmares get +1/+1.",
    "{B}{B}{B}, Pay 3 life: Put target creature card from a graveyard onto the battlefield under your control. That creature is black and is a Nightmare in addition to its other creature types.",
    "When Chainer leaves the battlefield, exile all Nightmares."
  ]

def championOfTheFlame : CardDef :=
  fromOracle [
    "Champion of the Flame",
    "{1}{R}",
    "Creature — Human Warrior",
    "1/1",
    "Trample",
    "This creature gets +2/+2 for each Aura and Equipment attached to it."
  ]

def chandraAwakenedInferno : CardDef :=
  fromOracle [
    "Chandra, Awakened Inferno",
    "{4}{R}{R}",
    "Legendary Planeswalker — Chandra",
    "Loyalty: 6",
    "This spell can't be countered.",
    "+2: Each opponent gets an emblem with \"At the beginning of your upkeep, this emblem deals 1 damage to you.\"",
    "−3: Chandra deals 3 damage to each non-Elemental creature.",
    "−X: Chandra deals X damage to target creature or planeswalker. If a permanent dealt damage this way would die this turn, exile it instead."
  ]

def chandraLegacyOfFire : CardDef :=
  fromOracle [
    "Chandra, Legacy of Fire",
    "{4}{R}",
    "Legendary Planeswalker — Chandra",
    "Loyalty: 3",
    "At the beginning of your end step, Chandra deals X damage to each opponent, where X is the number of planeswalkers you control.",
    "+1: Add {R} for each planeswalker you control.",
    "0: Remove a loyalty counter from each of any number of permanents you control. Exile that many cards from the top of your library. You may play them this turn."
  ]

def cleavingSliver : CardDef :=
  fromOracle [
    "Cleaving Sliver",
    "{3}{R}",
    "Creature — Sliver",
    "2/2",
    "Sliver creatures you control get +2/+0."
  ]

def clotSliver : CardDef :=
  fromOracle [
    "Clot Sliver",
    "{1}{B}",
    "Creature — Sliver",
    "1/1",
    "All Slivers have \"{2}: Regenerate this permanent.\""
  ]

def cloudshredderSliver : CardDef :=
  fromOracle [
    "Cloudshredder Sliver",
    "{R}{W}",
    "Creature — Sliver",
    "1/1",
    "Sliver creatures you control have flying and haste."
  ]

def commodoreGuff : CardDef :=
  fromOracle [
    "Commodore Guff",
    "{1}{U}{R}{W}",
    "Legendary Planeswalker — Guff",
    "Loyalty: 5",
    "At the beginning of your end step, put a loyalty counter on another target planeswalker you control.",
    "+1: Create a 1/1 red Wizard creature token with \"{T}: Add {R}. Spend this mana only to cast a planeswalker spell.\"",
    "−3: You draw X cards and Commodore Guff deals X damage to each opponent, where X is the number of planeswalkers you control.",
    "Commodore Guff can be your commander."
  ]

def composerOfSpring : CardDef :=
  fromOracle [
    "Composer of Spring",
    "{1}{G}",
    "Creature — Satyr Bard",
    "1/3",
    "Constellation — Whenever an enchantment you control enters, you may put a land card from your hand onto the battlefield tapped. If you control six or more enchantments, instead you may put a creature or land card from your hand onto the battlefield tapped."
  ]

def constrictingSliver : CardDef :=
  fromOracle [
    "Constricting Sliver",
    "{5}{W}",
    "Creature — Sliver",
    "3/3",
    "Sliver creatures you control have \"When this creature enters, you may exile target creature an opponent controls until this creature leaves the battlefield.\""
  ]

def courageInCrisis : CardDef :=
  fromOracle [
    "Courage in Crisis",
    "{2}{G}",
    "Sorcery",
    "Put a +1/+1 counter on target creature, then proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def courserOfKruphix : CardDef :=
  fromOracle [
    "Courser of Kruphix",
    "{1}{G}{G}",
    "Enchantment Creature — Centaur",
    "2/4",
    "Play with the top card of your library revealed.",
    "You may play lands from the top of your library.",
    "Landfall — Whenever a land you control enters, you gain 1 life."
  ]

def covetedPeacock : CardDef :=
  fromOracle [
    "Coveted Peacock",
    "{3}{U}{U}",
    "Creature — Bird",
    "3/4",
    "Flying",
    "Whenever this creature attacks, you may goad target creature defending player controls. (Until your next turn, that creature attacks each combat if able and attacks a player other than you if able.)"
  ]

def crashOfRhinoBeetles : CardDef :=
  fromOracle [
    "Crash of Rhino Beetles",
    "{4}{G}",
    "Creature — Insect",
    "5/5",
    "Trample",
    "This creature gets +10/+10 as long as you control ten or more lands."
  ]

def crawlingInfestation : CardDef :=
  fromOracle [
    "Crawling Infestation",
    "{2}{G}",
    "Enchantment",
    "At the beginning of your upkeep, you may mill two cards. (You may put the top two cards of your library into your graveyard.)",
    "Whenever one or more creature cards are put into your graveyard from anywhere during your turn, create a 1/1 green Insect creature token. This ability triggers only once each turn."
  ]

def crimsonFleetCommodore : CardDef :=
  fromOracle [
    "Crimson Fleet Commodore",
    "{3}{R}",
    "Creature — Ogre Pirate",
    "5/2",
    "Trample",
    "When this creature enters, you become the monarch."
  ]

def cripplingFear : CardDef :=
  fromOracle [
    "Crippling Fear",
    "{2}{B}{B}",
    "Sorcery",
    "Choose a creature type. Creatures that aren't of the chosen type get -3/-3 until end of turn."
  ]

def cryptSliver : CardDef :=
  fromOracle [
    "Crypt Sliver",
    "{1}{B}",
    "Creature — Sliver",
    "1/1",
    "All Slivers have \"{T}: Regenerate target Sliver.\""
  ]

def crypticSerpent : CardDef :=
  fromOracle [
    "Cryptic Serpent",
    "{5}{U}{U}",
    "Creature — Serpent",
    "6/5",
    "This spell costs {1} less to cast for each instant and sorcery card in your graveyard."
  ]

def crystallineSliver : CardDef :=
  fromOracle [
    "Crystalline Sliver",
    "{W}{U}",
    "Creature — Sliver",
    "2/2",
    "All Slivers have shroud. (They can't be the targets of spells or abilities.)"
  ]

def custodiSquire : CardDef :=
  fromOracle [
    "Custodi Squire",
    "{4}{W}",
    "Creature — Spirit Cleric",
    "3/3",
    "Flying",
    "Will of the council — When this creature enters, starting with you, each player votes for an artifact, creature, or enchantment card in your graveyard. Return each card with the most votes or tied for most votes to your hand."
  ]

def darettiScrapSavant : CardDef :=
  fromOracle [
    "Daretti, Scrap Savant",
    "{3}{R}",
    "Legendary Planeswalker — Daretti",
    "Loyalty: 3",
    "+2: Discard up to two cards, then draw that many cards.",
    "−2: Sacrifice an artifact. If you do, return target artifact card from your graveyard to the battlefield.",
    "−10: You get an emblem with \"Whenever an artifact is put into your graveyard from the battlefield, return that card to the battlefield at the beginning of the next end step.\"",
    "Daretti, Scrap Savant can be your commander."
  ]

def daysUndoing : CardDef :=
  fromOracle [
    "Day's Undoing",
    "{2}{U}",
    "Sorcery",
    "Each player shuffles their hand and graveyard into their library, then draws seven cards. If it's your turn, end the turn. (Exile all spells and abilities from the stack, including this card. Discard down to your maximum hand size. Damage wears off, and \"this turn\" and \"until end of turn\" effects end.)"
  ]

def deadlyRecluse : CardDef :=
  fromOracle [
    "Deadly Recluse",
    "{1}{G}",
    "Creature — Spider",
    "1/2",
    "Reach (This creature can block creatures with flying.)",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)"
  ]

def demonsDisciple : CardDef :=
  fromOracle [
    "Demon's Disciple",
    "{2}{B}",
    "Creature — Human Cleric",
    "3/1",
    "When this creature enters, each player sacrifices a creature or planeswalker of their choice."
  ]

def demonicTutor : CardDef :=
  fromOracle [
    "Demonic Tutor",
    "{1}{B}",
    "Sorcery",
    "Search your library for a card, put that card into your hand, then shuffle."
  ]

def demonlordBelzenlok : CardDef :=
  fromOracle [
    "Demonlord Belzenlok",
    "{4}{B}{B}",
    "Legendary Creature — Elder Demon",
    "6/6",
    "Flying, trample",
    "When Demonlord Belzenlok enters, exile cards from the top of your library until you exile a nonland card, then put that card into your hand. If the card's mana value is 4 or greater, repeat this process. Demonlord Belzenlok deals 1 damage to you for each card put into your hand this way."
  ]

def deployTheGatewatch : CardDef :=
  fromOracle [
    "Deploy the Gatewatch",
    "{4}{W}{W}",
    "Sorcery",
    "Look at the top seven cards of your library. Put up to two planeswalker cards from among them onto the battlefield. Put the rest on the bottom of your library in a random order."
  ]

def desecrateReality : CardDef :=
  fromOracle [
    "Desecrate Reality",
    "{7}",
    "Instant",
    "For each opponent, exile up to one target permanent that player controls with an even mana value. (Zero is even.)",
    "Adamant — If at least three colorless mana was spent to cast this spell, return a permanent card with an odd mana value from your graveyard to the battlefield."
  ]

def diffusionSliver : CardDef :=
  fromOracle [
    "Diffusion Sliver",
    "{1}{U}",
    "Creature — Sliver",
    "1/1",
    "Whenever a Sliver creature you control becomes the target of a spell or ability an opponent controls, counter that spell or ability unless its controller pays {2}."
  ]

def divergentTransformations : CardDef :=
  fromOracle [
    "Divergent Transformations",
    "{6}{R}",
    "Instant",
    "Undaunted (This spell costs {1} less to cast for each opponent.)",
    "Exile two target creatures. For each of those creatures, its controller reveals cards from the top of their library until they reveal a creature card, puts that card onto the battlefield, then shuffles the rest into their library."
  ]

def dreadDrone : CardDef :=
  fromOracle [
    "Dread Drone",
    "{4}{B}",
    "Creature — Eldrazi Drone",
    "4/1",
    "When this creature enters, create two 0/1 colorless Eldrazi Spawn creature tokens. They have \"Sacrifice this token: Add {C}.\""
  ]

def dreadReturn : CardDef :=
  fromOracle [
    "Dread Return",
    "{2}{B}{B}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield.",
    "Flashback—Sacrifice three creatures. (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def drownInSorrow : CardDef :=
  fromOracle [
    "Drown in Sorrow",
    "{1}{B}{B}",
    "Sorcery",
    "All creatures get -2/-2 until end of turn. Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def dwarvenHammer : CardDef :=
  fromOracle [
    "Dwarven Hammer",
    "{2}{R}",
    "Artifact — Equipment",
    "When this Equipment enters, you may pay {2}. If you do, create a 2/1 red Dwarf Berserker creature token, then attach this Equipment to it.",
    "Equipped creature gets +3/+0 and has trample.",
    "Equip {3}"
  ]

def efficientConstruction : CardDef :=
  fromOracle [
    "Efficient Construction",
    "{3}{U}",
    "Enchantment",
    "Whenever you cast an artifact spell, create a 1/1 colorless Thopter artifact creature token with flying."
  ]

def eliteScaleguard : CardDef :=
  fromOracle [
    "Elite Scaleguard",
    "{4}{W}",
    "Creature — Human Soldier",
    "2/3",
    "When this creature enters, bolster 2. (Choose a creature with the least toughness among creatures you control and put two +1/+1 counters on it.)",
    "Whenever a creature you control with a +1/+1 counter on it attacks, tap target creature defending player controls."
  ]

def endlessOne : CardDef :=
  fromOracle [
    "Endless One",
    "{X}",
    "Creature — Eldrazi",
    "0/0",
    "This creature enters with X +1/+1 counters on it."
  ]

def endrekSahrMasterBreeder : CardDef :=
  fromOracle [
    "Endrek Sahr, Master Breeder",
    "{4}{B}",
    "Legendary Creature — Human Wizard",
    "2/2",
    "Whenever you cast a creature spell, create X 1/1 black Thrull creature tokens, where X is that spell's mana value.",
    "When you control seven or more Thrulls, sacrifice Endrek Sahr."
  ]

def entourageOfTrest : CardDef :=
  fromOracle [
    "Entourage of Trest",
    "{4}{G}",
    "Creature — Elf Soldier",
    "4/4",
    "When this creature enters, you become the monarch.",
    "This creature can block an additional creature each combat as long as you're the monarch."
  ]

def erebosBleakHearted : CardDef :=
  fromOracle [
    "Erebos, Bleak-Hearted",
    "{3}{B}",
    "Legendary Enchantment Creature — God",
    "5/6",
    "Indestructible",
    "As long as your devotion to black is less than five, Erebos isn't a creature.",
    "Whenever another creature you control dies, you may pay 2 life. If you do, draw a card.",
    "{1}{B}, Sacrifice another creature: Target creature gets -2/-1 until end of turn."
  ]

def exclude : CardDef :=
  fromOracle [
    "Exclude",
    "{2}{U}",
    "Instant",
    "Counter target creature spell.",
    "Draw a card."
  ]

def experimentKraj : CardDef :=
  fromOracle [
    "Experiment Kraj",
    "{2}{G}{G}{U}{U}",
    "Legendary Creature — Ooze Mutant",
    "4/6",
    "Experiment Kraj has all activated abilities of each other creature with a +1/+1 counter on it.",
    "{T}: Put a +1/+1 counter on target creature."
  ]

def extinguishAllHope : CardDef :=
  fromOracle [
    "Extinguish All Hope",
    "{4}{B}{B}",
    "Sorcery",
    "Destroy all nonenchantment creatures."
  ]

def extraplanarLens : CardDef :=
  fromOracle [
    "Extraplanar Lens",
    "{3}",
    "Artifact",
    "Imprint — When this artifact enters, you may exile target land you control.",
    "Whenever a land with the same name as the exiled card is tapped for mana, its controller adds one mana of any type that land produced."
  ]

def faerieArtisans : CardDef :=
  fromOracle [
    "Faerie Artisans",
    "{3}{U}",
    "Creature — Faerie Artificer",
    "2/2",
    "Flying",
    "Whenever a nontoken creature an opponent controls enters, create a token that's a copy of that creature except it's an artifact in addition to its other types. Then exile all other tokens created with this creature."
  ]

def feastOfSuccession : CardDef :=
  fromOracle [
    "Feast of Succession",
    "{4}{B}{B}",
    "Sorcery",
    "All creatures get -4/-4 until end of turn. You become the monarch."
  ]

def fiendlash : CardDef :=
  fromOracle [
    "Fiendlash",
    "{1}{R}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+0 and has reach.",
    "Whenever equipped creature is dealt damage, it deals damage equal to its power to target player or planeswalker.",
    "Equip {2}{R}"
  ]

def finalParting : CardDef :=
  fromOracle [
    "Final Parting",
    "{3}{B}{B}",
    "Sorcery",
    "Search your library for two cards. Put one into your hand and the other into your graveyard. Then shuffle."
  ]

def finaleOfDevastation : CardDef :=
  fromOracle [
    "Finale of Devastation",
    "{X}{G}{G}",
    "Sorcery",
    "Search your library and/or graveyard for a creature card with mana value X or less and put it onto the battlefield. If you search your library this way, shuffle. If X is 10 or more, creatures you control get +X/+X and gain haste until end of turn."
  ]

def firemindVessel : CardDef :=
  fromOracle [
    "Firemind Vessel",
    "{4}",
    "Artifact",
    "This artifact enters tapped.",
    "{T}: Add two mana of different colors."
  ]

def firewakeSliver : CardDef :=
  fromOracle [
    "Firewake Sliver",
    "{1}{R}{G}",
    "Creature — Sliver",
    "1/1",
    "All Sliver creatures have haste.",
    "All Slivers have \"{1}, Sacrifice this permanent: Target Sliver creature gets +2/+2 until end of turn.\""
  ]

def flayerOfLoyalties : CardDef :=
  fromOracle [
    "Flayer of Loyalties",
    "{8}{C}{C}",
    "Creature — Eldrazi",
    "10/10",
    "When you cast this spell, gain control of target creature until end of turn. Untap that creature. Until end of turn, it has base power and toughness 10/10 and gains trample, annihilator 2, and haste.",
    "Annihilator 2 (Whenever this creature attacks, defending player sacrifices two permanents of their choice.)",
    "Trample"
  ]

def floodPlain : CardDef :=
  fromOracle [
    "Flood Plain",
    "Land",
    "This land enters tapped.",
    "{T}, Sacrifice this land: Search your library for a Plains or Island card, put it onto the battlefield, then shuffle."
  ]

def fluxChanneler : CardDef :=
  fromOracle [
    "Flux Channeler",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/2",
    "Whenever you cast a noncreature spell, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def fontOfFertility : CardDef :=
  fromOracle [
    "Font of Fertility",
    "{G}",
    "Enchantment",
    "{1}{G}, Sacrifice this enchantment: Search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def forTheAncestors : CardDef :=
  fromOracle [
    "For the Ancestors",
    "{2}{G}",
    "Instant",
    "Choose a creature type. Look at the top six cards of your library. You may reveal any number of cards of the chosen type from among them and put the revealed cards into your hand. Put the rest on the bottom of your library in a random order.",
    "Flashback {3}{G} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def forebearsBlade : CardDef :=
  fromOracle [
    "Forebear's Blade",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+0 and has vigilance and trample.",
    "Whenever equipped creature dies, attach this Equipment to target creature you control.",
    "Equip {3}"
  ]

def freyaliseLlanowarsFury : CardDef :=
  fromOracle [
    "Freyalise, Llanowar's Fury",
    "{3}{G}{G}",
    "Legendary Planeswalker — Freyalise",
    "Loyalty: 3",
    "+2: Create a 1/1 green Elf Druid creature token with \"{T}: Add {G}.\"",
    "−2: Destroy target artifact or enchantment.",
    "−6: Draw a card for each green creature you control.",
    "Freyalise, Llanowar's Fury can be your commander."
  ]

def galeriderSliver : CardDef :=
  fromOracle [
    "Galerider Sliver",
    "{U}",
    "Creature — Sliver",
    "1/1",
    "Sliver creatures you control have flying."
  ]

def gargadon : CardDef :=
  fromOracle [
    "Gargadon",
    "{5}{R}{R}",
    "Creature — Beast",
    "7/5",
    "Trample",
    "Suspend 4—{1}{R} (Rather than cast this card from your hand, you may pay {1}{R} and exile it with four time counters on it. At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost. It has haste.)"
  ]

def gatewatchBeacon : CardDef :=
  fromOracle [
    "Gatewatch Beacon",
    "{2}{W}",
    "Artifact",
    "This artifact enters with three loyalty counters on it.",
    "{T}: Add {W}.",
    "Whenever a planeswalker you control enters, if this artifact has loyalty counters on it, you may move a loyalty counter from this artifact onto that planeswalker."
  ]

def gemhideSliver : CardDef :=
  fromOracle [
    "Gemhide Sliver",
    "{1}{G}",
    "Creature — Sliver",
    "1/1",
    "All Slivers have \"{T}: Add one mana of any color.\""
  ]

def geodeGolem : CardDef :=
  fromOracle [
    "Geode Golem",
    "{5}",
    "Artifact Creature — Golem",
    "5/3",
    "Trample",
    "Whenever this creature deals combat damage to a player, you may cast your commander from the command zone without paying its mana cost. (You still pay any additional costs.)"
  ]

def gideonJura : CardDef :=
  fromOracle [
    "Gideon Jura",
    "{3}{W}{W}",
    "Legendary Planeswalker — Gideon",
    "Loyalty: 6",
    "+2: During target opponent's next turn, creatures that player controls attack Gideon Jura if able.",
    "−2: Destroy target tapped creature.",
    "0: Until end of turn, Gideon Jura becomes a 6/6 Human Soldier creature that's still a planeswalker. Prevent all damage that would be dealt to him this turn."
  ]

def goliathSphinx : CardDef :=
  fromOracle [
    "Goliath Sphinx",
    "{5}{U}{U}",
    "Creature — Sphinx",
    "8/7",
    "Flying"
  ]

def grasslands : CardDef :=
  fromOracle [
    "Grasslands",
    "Land",
    "This land enters tapped.",
    "{T}, Sacrifice this land: Search your library for a Forest or Plains card, put it onto the battlefield, then shuffle."
  ]

def guffRewritesHistory : CardDef :=
  fromOracle [
    "Guff Rewrites History",
    "{2}{R}",
    "Instant",
    "For each player, choose target nonenchantment, nonland permanent that player controls. Those permanents' owners shuffle them into their libraries. Each player who controlled one of those permanents exiles cards from the top of their library until they exile a nonland card, then puts the rest on the bottom of their library in a random order. Each player may cast the nonland card they exiled without paying its mana cost."
  ]

def guildlessCommons : CardDef :=
  fromOracle [
    "Guildless Commons",
    "Land",
    "This land enters tapped.",
    "When this land enters, return a land you control to its owner's hand.",
    "{T}: Add {C}{C}."
  ]

def hamzaGuardianOfArashin : CardDef :=
  fromOracle [
    "Hamza, Guardian of Arashin",
    "{4}{G}{W}",
    "Legendary Creature — Elephant Warrior",
    "5/5",
    "This spell costs {1} less to cast for each creature you control with a +1/+1 counter on it.",
    "Creature spells you cast cost {1} less to cast for each creature you control with a +1/+1 counter on it."
  ]

def hannaShipsNavigator : CardDef :=
  fromOracle [
    "Hanna, Ship's Navigator",
    "{1}{W}{U}",
    "Legendary Creature — Human Artificer",
    "1/2",
    "{1}{W}{U}, {T}: Return target artifact or enchantment card from your graveyard to your hand."
  ]

def harmonicSliver : CardDef :=
  fromOracle [
    "Harmonic Sliver",
    "{1}{G}{W}",
    "Creature — Sliver",
    "1/1",
    "All Slivers have \"When this permanent enters, destroy target artifact or enchantment.\""
  ]

def harshMercy : CardDef :=
  fromOracle [
    "Harsh Mercy",
    "{2}{W}",
    "Sorcery",
    "Each player chooses a creature type. Destroy all creatures that aren't of a type chosen this way. They can't be regenerated."
  ]

def hatcherySliver : CardDef :=
  fromOracle [
    "Hatchery Sliver",
    "{1}{G}",
    "Creature — Sliver",
    "2/2",
    "Replicate {1}{G} (When you cast this spell, copy it for each time you paid its replicate cost.)",
    "Each Sliver spell you cast has replicate. The replicate cost is equal to its mana cost. (A copy of a permanent spell becomes a token.)"
  ]

def hauntedCloak : CardDef :=
  fromOracle [
    "Haunted Cloak",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature has vigilance, trample, and haste.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def heartPiercerBow : CardDef :=
  fromOracle [
    "Heart-Piercer Bow",
    "{2}",
    "Artifact — Equipment",
    "Whenever equipped creature attacks, this Equipment deals 1 damage to target creature defending player controls.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def heartlessHidetsugu : CardDef :=
  fromOracle [
    "Heartless Hidetsugu",
    "{3}{R}{R}",
    "Legendary Creature — Ogre Shaman",
    "4/3",
    "{T}: Heartless Hidetsugu deals damage to each player equal to half that player's life total, rounded down."
  ]

def heavenlyBlademaster : CardDef :=
  fromOracle [
    "Heavenly Blademaster",
    "{5}{W}",
    "Creature — Angel",
    "3/6",
    "Flying, double strike",
    "When this creature enters, you may attach any number of Auras and Equipment you control to it.",
    "Other creatures you control get +1/+1 for each Aura and Equipment attached to this creature."
  ]

def heliodGodOfTheSun : CardDef :=
  fromOracle [
    "Heliod, God of the Sun",
    "{3}{W}",
    "Legendary Enchantment Creature — God",
    "5/6",
    "Indestructible",
    "As long as your devotion to white is less than five, Heliod isn't a creature. (Each {W} in the mana costs of permanents you control counts toward your devotion to white.)",
    "Other creatures you control have vigilance.",
    "{2}{W}{W}: Create a 2/1 white Cleric enchantment creature token."
  ]

def heliodSunCrowned : CardDef :=
  fromOracle [
    "Heliod, Sun-Crowned",
    "{2}{W}",
    "Legendary Enchantment Creature — God",
    "5/5",
    "Indestructible",
    "As long as your devotion to white is less than five, Heliod isn't a creature.",
    "Whenever you gain life, put a +1/+1 counter on target creature or enchantment you control.",
    "{1}{W}: Another target creature gains lifelink until end of turn."
  ]

def heraldOfTheHost : CardDef :=
  fromOracle [
    "Herald of the Host",
    "{3}{W}{W}",
    "Creature — Angel",
    "4/4",
    "Flying, vigilance",
    "Myriad (Whenever this creature attacks, for each opponent other than defending player, you may create a token copy that's tapped and attacking that player or a planeswalker they control. Exile the tokens at end of combat.)"
  ]

def heraldOfThePantheon : CardDef :=
  fromOracle [
    "Herald of the Pantheon",
    "{1}{G}",
    "Creature — Centaur Shaman",
    "2/2",
    "Enchantment spells you cast cost {1} less to cast.",
    "Whenever you cast an enchantment spell, you gain 1 life."
  ]

def hibernationSliver : CardDef :=
  fromOracle [
    "Hibernation Sliver",
    "{U}{B}",
    "Creature — Sliver",
    "2/2",
    "All Slivers have \"Pay 2 life: Return this permanent to its owner's hand.\""
  ]

def hollowheadSliver : CardDef :=
  fromOracle [
    "Hollowhead Sliver",
    "{2}{R}",
    "Creature — Sliver",
    "2/2",
    "Sliver creatures you control have \"{T}, Discard a card: Draw a card.\""
  ]

def honorWornShaku : CardDef :=
  fromOracle [
    "Honor-Worn Shaku",
    "{3}",
    "Artifact",
    "{T}: Add {C}.",
    "Tap an untapped legendary permanent you control: Untap this artifact."
  ]

def ingaRuneEyes : CardDef :=
  fromOracle [
    "Inga Rune-Eyes",
    "{3}{U}",
    "Legendary Creature — Human Wizard",
    "3/3",
    "When Inga Rune-Eyes enters, scry 3.",
    "When Inga Rune-Eyes dies, draw three cards if three or more creatures died this turn."
  ]

def interplanarBeacon : CardDef :=
  fromOracle [
    "Interplanar Beacon",
    "Land",
    "Whenever you cast a planeswalker spell, you gain 1 life.",
    "{T}: Add {C}.",
    "{1}, {T}: Add two mana of different colors. Spend this mana only to cast planeswalker spells."
  ]

def investigatorsJournal : CardDef :=
  fromOracle [
    "Investigator's Journal",
    "{2}",
    "Artifact — Book Clue",
    "This artifact enters with a number of suspect counters on it equal to the greatest number of creatures a player controls.",
    "{2}, {T}, Remove a suspect counter from this artifact: Draw a card.",
    "{2}, Sacrifice this artifact: Draw a card."
  ]

def itThatBetrays : CardDef :=
  fromOracle [
    "It That Betrays",
    "{12}",
    "Creature — Eldrazi",
    "11/11",
    "Annihilator 2 (Whenever this creature attacks, defending player sacrifices two permanents of their choice.)",
    "Whenever an opponent sacrifices a nontoken permanent, put that card onto the battlefield under your control."
  ]

def jaceArchitectOfThought : CardDef :=
  fromOracle [
    "Jace, Architect of Thought",
    "{2}{U}{U}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 4",
    "+1: Until your next turn, whenever a creature an opponent controls attacks, it gets -1/-0 until end of turn.",
    "−2: Reveal the top three cards of your library. An opponent separates those cards into two piles. Put one pile into your hand and the other on the bottom of your library in any order.",
    "−8: For each player, search that player's library for a nonland card and exile it, then that player shuffles. You may cast those cards without paying their mana costs."
  ]

def jaceMirrorMage : CardDef :=
  fromOracle [
    "Jace, Mirror Mage",
    "{1}{U}{U}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 4",
    "Kicker {2}",
    "When Jace enters, if Jace was kicked, create a token that's a copy of Jace, except it's not legendary and its starting loyalty is 1.",
    "+1: Scry 2.",
    "0: Draw a card and reveal it. Remove a number of loyalty counters equal to that card's mana value from Jace."
  ]

def jadeMage : CardDef :=
  fromOracle [
    "Jade Mage",
    "{1}{G}",
    "Creature — Human Shaman",
    "2/1",
    "{2}{G}: Create a 1/1 green Saproling creature token."
  ]

def jayasPhoenix : CardDef :=
  fromOracle [
    "Jaya's Phoenix",
    "{4}{R}",
    "Creature — Phoenix",
    "3/3",
    "Flying, haste",
    "Whenever this creature deals combat damage to a player or planeswalker, copy the next loyalty ability you activate this turn when you activate it. You may choose new targets for the copy.",
    "Whenever you cast a planeswalker spell, you may return this card from your graveyard to the battlefield."
  ]

def jeweledLotus : CardDef :=
  fromOracle [
    "Jeweled Lotus",
    "{0}",
    "Artifact",
    "{T}, Sacrifice this artifact: Add three mana of any one color. Spend this mana only to cast your commander."
  ]

def judithTheScourgeDiva : CardDef :=
  fromOracle [
    "Judith, the Scourge Diva",
    "{1}{B}{R}",
    "Legendary Creature — Human Shaman",
    "2/2",
    "Other creatures you control get +1/+0.",
    "Whenever a nontoken creature you control dies, Judith deals 1 damage to any target."
  ]

def kahoMinamoHistorian : CardDef :=
  fromOracle [
    "Kaho, Minamo Historian",
    "{2}{U}{U}",
    "Legendary Creature — Human Wizard",
    "2/2",
    "When Kaho enters, search your library for up to three instant cards, exile them, then shuffle.",
    "{X}, {T}: You may cast a spell with mana value X from among cards exiled with Kaho without paying its mana cost."
  ]

def kaldraCompleat : CardDef :=
  fromOracle [
    "Kaldra Compleat",
    "{7}",
    "Legendary Artifact — Equipment",
    "Living weapon",
    "Indestructible",
    "Equipped creature gets +5/+5 and has first strike, trample, indestructible, haste, and \"Whenever this creature deals combat damage to a creature, exile that creature.\"",
    "Equip {7}"
  ]

def karadorGhostChieftain : CardDef :=
  fromOracle [
    "Karador, Ghost Chieftain",
    "{5}{W}{B}{G}",
    "Legendary Creature — Centaur Spirit",
    "3/4",
    "This spell costs {1} less to cast for each creature card in your graveyard.",
    "Once during each of your turns, you may cast a creature spell from your graveyard."
  ]

def kelethSunmaneFamiliar : CardDef :=
  fromOracle [
    "Keleth, Sunmane Familiar",
    "{1}{W}",
    "Legendary Creature — Horse",
    "1/1",
    "Whenever a commander you control attacks, put a +1/+1 counter on it.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def kembaKhaRegent : CardDef :=
  fromOracle [
    "Kemba, Kha Regent",
    "{1}{W}{W}",
    "Legendary Creature — Cat Cleric",
    "2/4",
    "At the beginning of your upkeep, create a 2/2 white Cat creature token for each Equipment attached to Kemba."
  ]

def khalniHeartExpedition : CardDef :=
  fromOracle [
    "Khalni Heart Expedition",
    "{1}{G}",
    "Enchantment",
    "Landfall — Whenever a land you control enters, you may put a quest counter on this enchantment.",
    "Remove three quest counters from this enchantment and sacrifice it: Search your library for up to two basic land cards, put them onto the battlefield tapped, then shuffle."
  ]

def kirtarsWrath : CardDef :=
  fromOracle [
    "Kirtar's Wrath",
    "{4}{W}{W}",
    "Sorcery",
    "Destroy all creatures. They can't be regenerated.",
    "Threshold — If there are seven or more cards in your graveyard, instead destroy all creatures, then create two 1/1 white Spirit creature tokens with flying. Creatures destroyed this way can't be regenerated."
  ]

def knightedMyr : CardDef :=
  fromOracle [
    "Knighted Myr",
    "{2}{W}",
    "Artifact Creature — Myr Knight",
    "2/2",
    "{2}{W}: Adapt 1. (If this creature has no +1/+1 counters on it, put a +1/+1 counter on it.)",
    "Whenever one or more +1/+1 counters are put on this creature, it gains double strike until end of turn."
  ]

def kozileksPredator : CardDef :=
  fromOracle [
    "Kozilek's Predator",
    "{3}{G}",
    "Creature — Eldrazi Drone",
    "3/3",
    "When this creature enters, create two 0/1 colorless Eldrazi Spawn creature tokens. They have \"Sacrifice this token: Add {C}.\""
  ]

def kozilekTheGreatDistortion : CardDef :=
  fromOracle [
    "Kozilek, the Great Distortion",
    "{8}{C}{C}",
    "Legendary Creature — Eldrazi",
    "12/12",
    "When you cast this spell, if you have fewer than seven cards in hand, draw cards equal to the difference.",
    "Menace",
    "Discard a card with mana value X: Counter target spell with mana value X."
  ]

def lavabellySliver : CardDef :=
  fromOracle [
    "Lavabelly Sliver",
    "{1}{R}{W}",
    "Creature — Sliver",
    "2/2",
    "Sliver creatures you control have \"When this creature enters, it deals 1 damage to target player or planeswalker and you gain 1 life.\""
  ]

def lazotepSliver : CardDef :=
  fromOracle [
    "Lazotep Sliver",
    "{3}{B}",
    "Creature — Zombie Sliver",
    "4/4",
    "Sliver creatures you control have afflict 2. (Whenever a creature with afflict 2 becomes blocked, defending player loses 2 life.)",
    "Whenever a nontoken Sliver you control dies, amass Slivers 2. (Put two +1/+1 counters on an Army you control. It's also a Sliver. If you don't control an Army, create a 0/0 black Sliver Army creature token first.)"
  ]

def legionVanguard : CardDef :=
  fromOracle [
    "Legion Vanguard",
    "{1}{B}",
    "Creature — Vampire Soldier",
    "2/2",
    "{1}, Sacrifice another creature: This creature explores. (Reveal the top card of your library. Put that card into your hand if it's a land. Otherwise, put a +1/+1 counter on this creature, then put the card back or put it into your graveyard.)"
  ]

def leoriSparktouchedHunter : CardDef :=
  fromOracle [
    "Leori, Sparktouched Hunter",
    "{U}{R}{W}",
    "Legendary Creature — Elemental Cat",
    "3/3",
    "Flying, vigilance",
    "Whenever Leori deals combat damage to a player, choose a planeswalker type. Until end of turn, whenever you activate an ability of a planeswalker of that type, copy that ability. You may choose new targets for the copies."
  ]

def letterOfAcceptance : CardDef :=
  fromOracle [
    "Letter of Acceptance",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color.",
    "{2}, {T}, Sacrifice this artifact: Draw a card."
  ]

def looterIlKor : CardDef :=
  fromOracle [
    "Looter il-Kor",
    "{1}{U}",
    "Creature — Kor Rogue",
    "1/1",
    "Shadow (This creature can block or be blocked by only creatures with shadow.)",
    "Whenever this creature deals damage to an opponent, draw a card, then discard a card."
  ]

def losheelClockworkScholar : CardDef :=
  fromOracle [
    "Losheel, Clockwork Scholar",
    "{2}{W}",
    "Legendary Creature — Elephant Artificer",
    "2/4",
    "Prevent all combat damage that would be dealt to attacking artifact creatures you control.",
    "Whenever one or more artifact creatures you control enter, draw a card. This ability triggers only once each turn."
  ]

def lotlethGiant : CardDef :=
  fromOracle [
    "Lotleth Giant",
    "{6}{B}",
    "Creature — Zombie Giant",
    "6/5",
    "Undergrowth — When this creature enters, it deals 1 damage to target opponent for each creature card in your graveyard."
  ]

def loveSongOfNightAndDay : CardDef :=
  fromOracle [
    "Love Song of Night and Day",
    "{2}{W}",
    "Enchantment — Saga",
    "Read ahead (Choose a chapter and start with that many lore counters. Add one after your draw step. Skipped chapters don't trigger. Sacrifice after III.)",
    "I — You and target opponent each draw two cards.",
    "II — Create a 1/1 white Bird creature token with flying.",
    "III — Put a +1/+1 counter on each of up to two target creatures."
  ]

def loyalDrake : CardDef :=
  fromOracle [
    "Loyal Drake",
    "{2}{U}",
    "Creature — Drake",
    "2/2",
    "Flying",
    "Lieutenant — At the beginning of combat on your turn, if you control your commander, draw a card."
  ]

def loyalSubordinate : CardDef :=
  fromOracle [
    "Loyal Subordinate",
    "{2}{B}",
    "Creature — Zombie",
    "3/1",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Lieutenant — At the beginning of combat on your turn, if you control your commander, each opponent loses 3 life."
  ]

def loyalUnicorn : CardDef :=
  fromOracle [
    "Loyal Unicorn",
    "{3}{W}",
    "Creature — Unicorn",
    "3/4",
    "Vigilance",
    "Lieutenant — At the beginning of combat on your turn, if you control your commander, prevent all combat damage that would be dealt to creatures you control this turn. Other creatures you control gain vigilance until end of turn."
  ]

def mageRingNetwork : CardDef :=
  fromOracle [
    "Mage-Ring Network",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Put a storage counter on this land.",
    "{T}, Remove any number of storage counters from this land: Add {C} for each storage counter removed this way."
  ]

def magusOfTheWheel : CardDef :=
  fromOracle [
    "Magus of the Wheel",
    "{2}{R}",
    "Creature — Human Wizard",
    "3/3",
    "{1}{R}, {T}, Sacrifice this creature: Each player discards their hand, then draws seven cards."
  ]

def makeshiftMunitions : CardDef :=
  fromOracle [
    "Makeshift Munitions",
    "{1}{R}",
    "Enchantment",
    "{1}, Sacrifice an artifact or creature: This enchantment deals 1 damage to any target."
  ]

def manaweftSliver : CardDef :=
  fromOracle [
    "Manaweft Sliver",
    "{1}{G}",
    "Creature — Sliver",
    "1/1",
    "Sliver creatures you control have \"{T}: Add one mana of any color.\""
  ]

def matterReshaper : CardDef :=
  fromOracle [
    "Matter Reshaper",
    "{2}{C}",
    "Creature — Eldrazi",
    "3/2",
    "({C} represents colorless mana.)",
    "When this creature dies, reveal the top card of your library. You may put that card onto the battlefield if it's a permanent card with mana value 3 or less. Otherwise, put that card into your hand."
  ]

def meganticSliver : CardDef :=
  fromOracle [
    "Megantic Sliver",
    "{5}{G}",
    "Creature — Sliver",
    "3/3",
    "Sliver creatures you control get +3/+3."
  ]

def melekIzzetParagon : CardDef :=
  fromOracle [
    "Melek, Izzet Paragon",
    "{4}{U}{R}",
    "Legendary Creature — Weird Wizard",
    "2/4",
    "Play with the top card of your library revealed.",
    "You may cast instant and sorcery spells from the top of your library.",
    "Whenever you cast an instant or sorcery spell from your library, copy it. You may choose new targets for the copy."
  ]

def mightSliver : CardDef :=
  fromOracle [
    "Might Sliver",
    "{4}{G}",
    "Creature — Sliver",
    "2/2",
    "All Sliver creatures get +2/+2."
  ]

def mikaeusTheUnhallowed : CardDef :=
  fromOracle [
    "Mikaeus, the Unhallowed",
    "{3}{B}{B}{B}",
    "Legendary Creature — Zombie Cleric",
    "5/5",
    "Intimidate (This creature can't be blocked except by artifact creatures and/or creatures that share a color with it.)",
    "Whenever a Human deals damage to you, destroy it.",
    "Other non-Human creatures you control get +1/+1 and have undying. (When a creature with undying dies, if it had no +1/+1 counters on it, return it to the battlefield under its owner's control with a +1/+1 counter on it.)"
  ]

def mindsAglow : CardDef :=
  fromOracle [
    "Minds Aglow",
    "{U}",
    "Sorcery",
    "Join forces — Starting with you, each player may pay any amount of mana. Each player draws X cards, where X is the total amount of mana paid this way."
  ]

def mindwrackHarpy : CardDef :=
  fromOracle [
    "Mindwrack Harpy",
    "{3}{B}",
    "Enchantment Creature — Harpy",
    "3/2",
    "Flying",
    "At the beginning of combat on your turn, each player mills three cards."
  ]

def mirarisWake : CardDef :=
  fromOracle [
    "Mirari's Wake",
    "{3}{G}{W}",
    "Enchantment",
    "Creatures you control get +1/+1.",
    "Whenever you tap a land for mana, add one mana of any type that land produced."
  ]

def mizzixOfTheIzmagnus : CardDef :=
  fromOracle [
    "Mizzix of the Izmagnus",
    "{2}{U}{R}",
    "Legendary Creature — Goblin Wizard",
    "2/2",
    "Whenever you cast an instant or sorcery spell with mana value greater than the number of experience counters you have, you get an experience counter.",
    "Instant and sorcery spells you cast cost {1} less to cast for each experience counter you have."
  ]

def mobilizedDistrict : CardDef :=
  fromOracle [
    "Mobilized District",
    "Land",
    "{T}: Add {C}.",
    "{4}: This land becomes a 3/3 Citizen creature with vigilance until end of turn. It's still a land. This ability costs {1} less to activate for each legendary creature and planeswalker you control."
  ]

def molimoMaroSorcerer : CardDef :=
  fromOracle [
    "Molimo, Maro-Sorcerer",
    "{4}{G}{G}{G}",
    "Legendary Creature — Elemental Sorcerer",
    "*/*",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "Molimo's power and toughness are each equal to the number of lands you control."
  ]

def murderOfCrows : CardDef :=
  fromOracle [
    "Murder of Crows",
    "{3}{U}{U}",
    "Creature — Bird",
    "4/4",
    "Flying",
    "Whenever another creature dies, you may draw a card. If you do, discard a card."
  ]

def myrSire : CardDef :=
  fromOracle [
    "Myr Sire",
    "{2}",
    "Artifact Creature — Phyrexian Myr",
    "1/1",
    "When this creature dies, create a 1/1 colorless Phyrexian Myr artifact creature token."
  ]

def myriadConstruct : CardDef :=
  fromOracle [
    "Myriad Construct",
    "{4}",
    "Artifact Creature — Construct",
    "4/4",
    "Kicker {3}",
    "If this creature was kicked, it enters with a +1/+1 counter on it for each nonbasic land your opponents control.",
    "When this creature becomes the target of a spell, sacrifice it and create a number of 1/1 colorless Construct artifact creature tokens equal to its power."
  ]

def myrsmith : CardDef :=
  fromOracle [
    "Myrsmith",
    "{1}{W}",
    "Creature — Human Artificer",
    "2/1",
    "Whenever you cast an artifact spell, you may pay {1}. If you do, create a 1/1 colorless Myr artifact creature token."
  ]

def nahiriTheHarbinger : CardDef :=
  fromOracle [
    "Nahiri, the Harbinger",
    "{2}{R}{W}",
    "Legendary Planeswalker — Nahiri",
    "Loyalty: 4",
    "+2: You may discard a card. If you do, draw a card.",
    "−2: Exile target enchantment, tapped artifact, or tapped creature.",
    "−8: Search your library for an artifact or creature card, put it onto the battlefield, then shuffle. It gains haste. Return it to your hand at the beginning of the next end step."
  ]

def nahiriTheLithomancer : CardDef :=
  fromOracle [
    "Nahiri, the Lithomancer",
    "{3}{W}{W}",
    "Legendary Planeswalker — Nahiri",
    "Loyalty: 3",
    "+2: Create a 1/1 white Kor Soldier creature token. You may attach an Equipment you control to it.",
    "−2: You may put an Equipment card from your hand or graveyard onto the battlefield.",
    "−10: Create a colorless Equipment artifact token named Stoneforged Blade. It has indestructible, \"Equipped creature gets +5/+5 and has double strike,\" and equip {0}.",
    "Nahiri, the Lithomancer can be your commander."
  ]

def narciFableSinger : CardDef :=
  fromOracle [
    "Narci, Fable Singer",
    "{1}{W}{B}{G}",
    "Legendary Creature — Human Bard",
    "3/3",
    "Lifelink",
    "Whenever you sacrifice an enchantment, draw a card.",
    "Whenever the final chapter ability of a Saga you control resolves, each opponent loses X life and you gain X life, where X is that Saga's mana value."
  ]

def narsetOfTheAncientWay : CardDef :=
  fromOracle [
    "Narset of the Ancient Way",
    "{1}{U}{R}{W}",
    "Legendary Planeswalker — Narset",
    "Loyalty: 4",
    "+1: You gain 2 life. Add {U}, {R}, or {W}. Spend this mana only to cast a noncreature spell.",
    "−2: Draw a card, then you may discard a card. When you discard a nonland card this way, Narset deals damage equal to that card's mana value to target creature or planeswalker.",
    "−6: You get an emblem with \"Whenever you cast a noncreature spell, this emblem deals 2 damage to any target.\""
  ]

def narsetEnlightenedMaster : CardDef :=
  fromOracle [
    "Narset, Enlightened Master",
    "{3}{U}{R}{W}",
    "Legendary Creature — Human Monk",
    "3/2",
    "First strike, hexproof",
    "Whenever Narset attacks, exile the top four cards of your library. Until end of turn, you may cast noncreature spells from among those cards without paying their mana costs."
  ]

def necroticSliver : CardDef :=
  fromOracle [
    "Necrotic Sliver",
    "{1}{W}{B}",
    "Creature — Sliver",
    "2/2",
    "All Slivers have \"{3}, Sacrifice this permanent: Destroy target permanent.\""
  ]

def nekusarTheMindrazer : CardDef :=
  fromOracle [
    "Nekusar, the Mindrazer",
    "{2}{U}{B}{R}",
    "Legendary Creature — Zombie Wizard",
    "2/4",
    "At the beginning of each player's draw step, that player draws an additional card.",
    "Whenever an opponent draws a card, Nekusar deals 1 damage to that player."
  ]

def nemataGroveGuardian : CardDef :=
  fromOracle [
    "Nemata, Grove Guardian",
    "{4}{G}{G}",
    "Legendary Creature — Treefolk",
    "4/5",
    "{2}{G}: Create a 1/1 green Saproling creature token.",
    "Sacrifice a Saproling: Saproling creatures get +1/+1 until end of turn."
  ]

def nessianWanderer : CardDef :=
  fromOracle [
    "Nessian Wanderer",
    "{1}{G}",
    "Creature — Satyr Scout",
    "1/3",
    "Constellation — Whenever an enchantment you control enters, look at the top three cards of your library. You may reveal a land card from among them and put that card into your hand. Put the rest on the bottom of your library in a random order."
  ]

def nornsAnnex : CardDef :=
  fromOracle [
    "Norn's Annex",
    "{3}{W/P}{W/P}",
    "Artifact",
    "({W/P} can be paid with either {W} or 2 life.)",
    "Creatures can't attack you or planeswalkers you control unless their controller pays {W/P} for each of those creatures."
  ]

def notOfThisWorld : CardDef :=
  fromOracle [
    "Not of This World",
    "{7}",
    "Kindred Instant — Eldrazi",
    "Counter target spell or ability that targets a permanent you control.",
    "This spell costs {7} less to cast if it targets a spell or ability that targets a creature you control with power 7 or greater."
  ]

def nyxbornBehemoth : CardDef :=
  fromOracle [
    "Nyxborn Behemoth",
    "{10}{G}{G}",
    "Enchantment Creature — Beast",
    "10/10",
    "This spell costs {X} less to cast, where X is the total mana value of noncreature enchantments you control.",
    "Trample",
    "{1}{G}, Sacrifice another enchantment: This creature gains indestructible until end of turn."
  ]

def oathOfGideon : CardDef :=
  fromOracle [
    "Oath of Gideon",
    "{2}{W}",
    "Legendary Enchantment",
    "When Oath of Gideon enters, create two 1/1 white Kor Ally creature tokens.",
    "Each planeswalker you control enters with an additional loyalty counter on it."
  ]

def oathOfJace : CardDef :=
  fromOracle [
    "Oath of Jace",
    "{2}{U}",
    "Legendary Enchantment",
    "When Oath of Jace enters, draw three cards, then discard two cards.",
    "At the beginning of your upkeep, scry X, where X is the number of planeswalkers you control."
  ]

def oathOfTeferi : CardDef :=
  fromOracle [
    "Oath of Teferi",
    "{3}{W}{U}",
    "Legendary Enchantment",
    "When Oath of Teferi enters, exile another target permanent you control. Return it to the battlefield under its owner's control at the beginning of the next end step.",
    "You may activate the loyalty abilities of planeswalkers you control twice each turn rather than only once."
  ]

def obNixilisOfTheBlackOath : CardDef :=
  fromOracle [
    "Ob Nixilis of the Black Oath",
    "{3}{B}{B}",
    "Legendary Planeswalker — Nixilis",
    "Loyalty: 3",
    "+2: Each opponent loses 1 life. You gain life equal to the life lost this way.",
    "−2: Create a 5/5 black Demon creature token with flying. You lose 2 life.",
    "−8: You get an emblem with \"{1}{B}, Sacrifice a creature: You gain X life and draw X cards, where X is the sacrificed creature's power.\"",
    "Ob Nixilis of the Black Oath can be your commander."
  ]

def odricMasterTactician : CardDef :=
  fromOracle [
    "Odric, Master Tactician",
    "{2}{W}{W}",
    "Legendary Creature — Human Soldier",
    "3/4",
    "First strike (This creature deals combat damage before creatures without first strike.)",
    "Whenever Odric and at least three other creatures attack, you choose which creatures block this combat and how those creatures block."
  ]

def omarthisGhostfireInitiate : CardDef :=
  fromOracle [
    "Omarthis, Ghostfire Initiate",
    "{X}{X}",
    "Legendary Creature — Spirit Snake",
    "0/0",
    "Omarthis enters with X +1/+1 counters on it.",
    "Whenever you put one or more +1/+1 counters on another colorless creature, you may put a +1/+1 counter on Omarthis.",
    "When Omarthis dies, manifest a number of cards from the top of your library equal to the number of counters on it."
  ]

def omenOfTheHunt : CardDef :=
  fromOracle [
    "Omen of the Hunt",
    "{2}{G}",
    "Enchantment",
    "Flash",
    "When this enchantment enters, you may search your library for a basic land card, put it onto the battlefield tapped, then shuffle.",
    "{2}{G}, Sacrifice this enchantment: Scry 2."
  ]

def omenOfTheSun : CardDef :=
  fromOracle [
    "Omen of the Sun",
    "{2}{W}",
    "Enchantment",
    "Flash",
    "When this enchantment enters, create two 1/1 white Human Soldier creature tokens and you gain 2 life.",
    "{2}{W}, Sacrifice this enchantment: Scry 2."
  ]

def omnathLocusOfMana : CardDef :=
  fromOracle [
    "Omnath, Locus of Mana",
    "{2}{G}",
    "Legendary Creature — Elemental",
    "1/1",
    "You don't lose unspent green mana as steps and phases end.",
    "Omnath gets +1/+1 for each unspent green mana you have."
  ]

def onakkeOathkeeper : CardDef :=
  fromOracle [
    "Onakke Oathkeeper",
    "{1}{W}",
    "Creature — Ogre Spirit",
    "0/4",
    "Creatures can't attack planeswalkers you control unless their controller pays {1} for each creature they control that's attacking a planeswalker you control.",
    "{4}{W}{W}, Exile this card from your graveyard: Return target planeswalker card from your graveyard to the battlefield."
  ]

def oreskosExplorer : CardDef :=
  fromOracle [
    "Oreskos Explorer",
    "{1}{W}",
    "Creature — Cat Scout",
    "2/2",
    "When this creature enters, search your library for up to X Plains cards, where X is the number of players who control more lands than you. Reveal those cards, put them into your hand, then shuffle."
  ]

def oviyaPashiriSageLifecrafter : CardDef :=
  fromOracle [
    "Oviya Pashiri, Sage Lifecrafter",
    "{G}",
    "Legendary Creature — Human Artificer",
    "1/2",
    "{2}{G}, {T}: Create a 1/1 colorless Servo artifact creature token.",
    "{4}{G}, {T}: Create an X/X colorless Construct artifact creature token, where X is the number of creatures you control."
  ]

def palaceSentinels : CardDef :=
  fromOracle [
    "Palace Sentinels",
    "{3}{W}",
    "Creature — Human Soldier",
    "2/4",
    "When this creature enters, you become the monarch."
  ]

def pathrazerOfUlamog : CardDef :=
  fromOracle [
    "Pathrazer of Ulamog",
    "{11}",
    "Creature — Eldrazi",
    "9/9",
    "Annihilator 3 (Whenever this creature attacks, defending player sacrifices three permanents of their choice.)",
    "This creature can't be blocked except by three or more creatures."
  ]

def perilousVault : CardDef :=
  fromOracle [
    "Perilous Vault",
    "{4}",
    "Artifact",
    "{5}, {T}, Exile this artifact: Exile all nonland permanents."
  ]

def personalTutor : CardDef :=
  fromOracle [
    "Personal Tutor",
    "{U}",
    "Sorcery",
    "Search your library for a sorcery card, reveal it, then shuffle and put that card on top."
  ]

def phyrexianGargantua : CardDef :=
  fromOracle [
    "Phyrexian Gargantua",
    "{4}{B}{B}",
    "Creature — Phyrexian Horror",
    "4/4",
    "When this creature enters, you draw two cards and you lose 2 life."
  ]

def phyrexianIngester : CardDef :=
  fromOracle [
    "Phyrexian Ingester",
    "{6}{U}",
    "Creature — Phyrexian Beast",
    "3/3",
    "Imprint — When this creature enters, you may exile target nontoken creature.",
    "This creature gets +X/+Y, where X is the exiled creature card's power and Y is its toughness."
  ]

def phyrexianTriniform : CardDef :=
  fromOracle [
    "Phyrexian Triniform",
    "{9}",
    "Artifact Creature — Phyrexian Golem",
    "9/9",
    "When this creature dies, create three 3/3 colorless Phyrexian Golem artifact creature tokens.",
    "Encore {12} ({12}, Exile this card from your graveyard: For each opponent, create a token copy that attacks that opponent this turn if able. They gain haste. Sacrifice them at the beginning of the next end step. Activate only as a sorcery.)"
  ]

def piannaNomadCaptain : CardDef :=
  fromOracle [
    "Pianna, Nomad Captain",
    "{1}{W}{W}",
    "Legendary Creature — Human Nomad",
    "2/2",
    "Whenever Pianna attacks, attacking creatures get +1/+1 until end of turn."
  ]

def pilgrimsEye : CardDef :=
  fromOracle [
    "Pilgrim's Eye",
    "{3}",
    "Artifact Creature — Thopter",
    "1/1",
    "Flying",
    "When this creature enters, you may search your library for a basic land card, reveal it, put it into your hand, then shuffle."
  ]

def pillarOfOrigins : CardDef :=
  fromOracle [
    "Pillar of Origins",
    "{2}",
    "Artifact",
    "As this artifact enters, choose a creature type.",
    "{T}: Add one mana of any color. Spend this mana only to cast a creature spell of the chosen type."
  ]

def pollenbrightDruid : CardDef :=
  fromOracle [
    "Pollenbright Druid",
    "{1}{G}",
    "Creature — Elf Druid",
    "1/1",
    "When this creature enters, choose one —",
    "• Put a +1/+1 counter on target creature.",
    "• Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def portalMage : CardDef :=
  fromOracle [
    "Portal Mage",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/2",
    "Flash",
    "When this creature enters during the declare attackers step, you may reselect which player or permanent target attacking creature is attacking. (It can't attack its controller or their permanents.)"
  ]

def predatoryRampage : CardDef :=
  fromOracle [
    "Predatory Rampage",
    "{3}{G}{G}",
    "Sorcery",
    "Creatures you control get +3/+3 until end of turn. Each creature your opponents control blocks this turn if able."
  ]

def priestOfTheBloodRite : CardDef :=
  fromOracle [
    "Priest of the Blood Rite",
    "{3}{B}{B}",
    "Creature — Human Cleric",
    "2/2",
    "When this creature enters, create a 5/5 black Demon creature token with flying.",
    "At the beginning of your upkeep, you lose 2 life."
  ]

def quickSliver : CardDef :=
  fromOracle [
    "Quick Sliver",
    "{1}{G}",
    "Creature — Sliver",
    "1/1",
    "Flash",
    "Any player may cast Sliver spells as though they had flash."
  ]

def raffCapashenShipsMage : CardDef :=
  fromOracle [
    "Raff Capashen, Ship's Mage",
    "{2}{W}{U}",
    "Legendary Creature — Human Wizard",
    "3/3",
    "Flash",
    "Flying",
    "You may cast historic spells as though they had flash. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def rafiqOfTheMany : CardDef :=
  fromOracle [
    "Rafiq of the Many",
    "{1}{G}{W}{U}",
    "Legendary Creature — Human Knight",
    "3/3",
    "Exalted (Whenever a creature you control attacks alone, that creature gets +1/+1 until end of turn.)",
    "Whenever a creature you control attacks alone, it gains double strike until end of turn."
  ]

def rakkaMar : CardDef :=
  fromOracle [
    "Rakka Mar",
    "{2}{R}{R}",
    "Legendary Creature — Human Shaman",
    "2/2",
    "Haste",
    "{R}, {T}: Create a 3/1 red Elemental creature token with haste."
  ]

def rapaciousOne : CardDef :=
  fromOracle [
    "Rapacious One",
    "{5}{R}",
    "Creature — Eldrazi Drone",
    "5/4",
    "Trample",
    "Whenever this creature deals combat damage to a player, create that many 0/1 colorless Eldrazi Spawn creature tokens. They have \"Sacrifice this token: Add {C}.\""
  ]

def ravagingBlaze : CardDef :=
  fromOracle [
    "Ravaging Blaze",
    "{X}{R}{R}",
    "Instant",
    "Ravaging Blaze deals X damage to target creature.",
    "Spell mastery — If there are two or more instant and/or sorcery cards in your graveyard, Ravaging Blaze also deals X damage to that creature's controller."
  ]

def razakethTheFoulblooded : CardDef :=
  fromOracle [
    "Razaketh, the Foulblooded",
    "{5}{B}{B}{B}",
    "Legendary Creature — Demon",
    "8/8",
    "Flying, trample",
    "Pay 2 life, Sacrifice another creature: Search your library for a card, put that card into your hand, then shuffle."
  ]

def regalSliver : CardDef :=
  fromOracle [
    "Regal Sliver",
    "{3}{W}",
    "Creature — Sliver",
    "3/3",
    "Sliver creatures you control have \"When this creature enters, Slivers you control get +1/+1 until end of turn if you're the monarch. Otherwise, you become the monarch.\""
  ]

def renownedWeaponsmith : CardDef :=
  fromOracle [
    "Renowned Weaponsmith",
    "{1}{U}",
    "Creature — Human Artificer",
    "1/3",
    "{T}: Add {C}{C}. Spend this mana only to cast artifact spells or activate abilities of artifacts.",
    "{U}, {T}: Search your library for a card named Heart-Piercer Bow or Vial of Dragonfire, reveal it, put it into your hand, then shuffle."
  ]

def repeatedReverberation : CardDef :=
  fromOracle [
    "Repeated Reverberation",
    "{2}{R}{R}",
    "Instant",
    "When you next cast an instant spell, cast a sorcery spell, or activate a loyalty ability this turn, copy that spell or ability twice. You may choose new targets for the copies."
  ]

def reverseEngineer : CardDef :=
  fromOracle [
    "Reverse Engineer",
    "{3}{U}{U}",
    "Sorcery",
    "Improvise (Your artifacts can help cast this spell. Each artifact you tap after you're done activating mana abilities pays for {1}.)",
    "Draw three cards."
  ]

def righteousConfluence : CardDef :=
  fromOracle [
    "Righteous Confluence",
    "{3}{W}{W}",
    "Sorcery",
    "Choose three. You may choose the same mode more than once.",
    "• Create a 2/2 white Knight creature token with vigilance.",
    "• Exile target enchantment.",
    "• You gain 5 life."
  ]

def riseOfTheEldrazi : CardDef :=
  fromOracle [
    "Rise of the Eldrazi",
    "{9}{C}{C}{C}",
    "Sorcery",
    "This spell can't be countered.",
    "Destroy target permanent. Target player draws four cards. Take an extra turn after this one.",
    "Exile Rise of the Eldrazi."
  ]

def rorixBladewing : CardDef :=
  fromOracle [
    "Rorix Bladewing",
    "{3}{R}{R}{R}",
    "Legendary Creature — Dragon",
    "6/5",
    "Flying, haste"
  ]

def rotShambler : CardDef :=
  fromOracle [
    "Rot Shambler",
    "{1}{G}",
    "Creature — Fungus",
    "1/1",
    "Whenever another creature you control dies, put a +1/+1 counter on this creature."
  ]

def rukarumelBiologist : CardDef :=
  fromOracle [
    "Rukarumel, Biologist",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Human Wizard",
    "3/3",
    "As Rukarumel enters, choose a creature type.",
    "Slivers you control and nontoken creatures you control are the chosen type in addition to their other creature types. The same is true for creature spells you control and creature cards you own that aren't on the battlefield.",
    "{3}, {T}: Create a 1/1 colorless Sliver creature token."
  ]

def sakikoMotherOfSummer : CardDef :=
  fromOracle [
    "Sakiko, Mother of Summer",
    "{4}{G}{G}",
    "Legendary Creature — Snake Shaman",
    "3/3",
    "Whenever a creature you control deals combat damage to a player, add that much {G}. Until end of turn, you don't lose this mana as steps and phases end."
  ]

def sandstoneOracle : CardDef :=
  fromOracle [
    "Sandstone Oracle",
    "{7}",
    "Artifact Creature — Sphinx",
    "4/4",
    "Flying",
    "When this creature enters, choose an opponent. If that player has more cards in hand than you, draw cards equal to the difference."
  ]

def sarkhanTheMasterless : CardDef :=
  fromOracle [
    "Sarkhan the Masterless",
    "{3}{R}{R}",
    "Legendary Planeswalker — Sarkhan",
    "Loyalty: 5",
    "Whenever a creature attacks you or a planeswalker you control, each Dragon you control deals 1 damage to that creature.",
    "+1: Until end of turn, each planeswalker you control becomes a 4/4 red Dragon creature and gains flying.",
    "−3: Create a 4/4 red Dragon creature token with flying."
  ]

def satyrEnchanter : CardDef :=
  fromOracle [
    "Satyr Enchanter",
    "{1}{G}{W}",
    "Creature — Satyr Druid",
    "2/2",
    "Whenever you cast an enchantment spell, draw a card."
  ]

def scytheclaw : CardDef :=
  fromOracle [
    "Scytheclaw",
    "{5}",
    "Artifact — Equipment",
    "Living weapon (When this Equipment enters, create a 0/0 black Phyrexian Germ creature token, then attach this to it.)",
    "Equipped creature gets +1/+1.",
    "Whenever equipped creature deals combat damage to a player, that player loses half their life, rounded up.",
    "Equip {3}"
  ]

def seaGateWreckage : CardDef :=
  fromOracle [
    "Sea Gate Wreckage",
    "Land",
    "{T}: Add {C}. ({C} represents colorless mana.)",
    "{2}{C}, {T}: Draw a card. Activate only if you have no cards in hand."
  ]

def sekkuarDeathkeeper : CardDef :=
  fromOracle [
    "Sek'Kuar, Deathkeeper",
    "{2}{B}{R}{G}",
    "Legendary Creature — Orc Shaman",
    "4/3",
    "Whenever another nontoken creature you control dies, create a 3/1 black and red Graveborn creature token with haste."
  ]

def semestersEnd : CardDef :=
  fromOracle [
    "Semester's End",
    "{3}{W}",
    "Instant",
    "Exile any number of target creatures and/or planeswalkers you control. At the beginning of the next end step, return each of them to the battlefield under its owner's control. Each of them enters with an additional +1/+1 counter on it if it's a creature and an additional loyalty counter on it if it's a planeswalker."
  ]

def sentinelSliver : CardDef :=
  fromOracle [
    "Sentinel Sliver",
    "{1}{W}",
    "Creature — Sliver",
    "2/2",
    "Sliver creatures you control have vigilance. (Attacking doesn't cause them to tap.)"
  ]

def serratedScorpion : CardDef :=
  fromOracle [
    "Serrated Scorpion",
    "{B}",
    "Creature — Scorpion",
    "1/2",
    "When this creature dies, it deals 2 damage to each opponent and you gain 2 life."
  ]

def shelter : CardDef :=
  fromOracle [
    "Shelter",
    "{1}{W}",
    "Instant",
    "Target creature you control gains protection from the color of your choice until end of turn.",
    "Draw a card."
  ]

def shiftingSliver : CardDef :=
  fromOracle [
    "Shifting Sliver",
    "{3}{U}",
    "Creature — Sliver",
    "2/2",
    "Slivers can't be blocked except by Slivers."
  ]

def shireiShizosCaretaker : CardDef :=
  fromOracle [
    "Shirei, Shizo's Caretaker",
    "{4}{B}",
    "Legendary Creature — Spirit",
    "2/2",
    "Whenever a creature with power 1 or less is put into your graveyard from the battlefield, you may return that card to the battlefield at the beginning of the next end step if Shirei is still on the battlefield."
  ]

def sidisiBroodTyrant : CardDef :=
  fromOracle [
    "Sidisi, Brood Tyrant",
    "{1}{B}{G}{U}",
    "Legendary Creature — Snake Shaman",
    "3/3",
    "Whenever Sidisi enters or attacks, mill three cards.",
    "Whenever one or more creature cards are put into your graveyard from your library, create a 2/2 black Zombie creature token."
  ]

def silentArbiter : CardDef :=
  fromOracle [
    "Silent Arbiter",
    "{4}",
    "Artifact Creature — Construct",
    "1/5",
    "No more than one creature can attack each combat.",
    "No more than one creature can block each combat."
  ]

def sinewSliver : CardDef :=
  fromOracle [
    "Sinew Sliver",
    "{1}{W}",
    "Creature — Sliver",
    "1/1",
    "All Sliver creatures get +1/+1."
  ]

def skitteringCicada : CardDef :=
  fromOracle [
    "Skittering Cicada",
    "{3}",
    "Creature — Insect",
    "2/2",
    "Flash",
    "You may cast colorless spells as though they had flash.",
    "Whenever you cast a colorless spell, until end of turn, this creature gains trample and gets +X/+X, where X is that spell's mana value."
  ]

def skysnareSpider : CardDef :=
  fromOracle [
    "Skysnare Spider",
    "{4}{G}{G}",
    "Creature — Spider",
    "6/6",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "Reach (This creature can block creatures with flying.)"
  ]

def sliceAndDice : CardDef :=
  fromOracle [
    "Slice and Dice",
    "{4}{R}{R}",
    "Sorcery",
    "Slice and Dice deals 4 damage to each creature.",
    "Cycling {2}{R} ({2}{R}, Discard this card: Draw a card.)",
    "When you cycle this card, you may have it deal 1 damage to each creature."
  ]

def slimefootTheStowaway : CardDef :=
  fromOracle [
    "Slimefoot, the Stowaway",
    "{1}{B}{G}",
    "Legendary Creature — Fungus",
    "2/3",
    "Whenever a Saproling you control dies, Slimefoot deals 1 damage to each opponent and you gain 1 life.",
    "{4}: Create a 1/1 green Saproling creature token."
  ]

def sliverGravemother : CardDef :=
  fromOracle [
    "Sliver Gravemother",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Sliver",
    "6/6",
    "The \"legend rule\" doesn't apply to Slivers you control.",
    "Each Sliver creature card in your graveyard has encore {X}, where X is its mana value.",
    "Encore {5} ({5}, Exile this card from your graveyard: For each opponent, create a token copy that attacks that opponent this turn if able. They gain haste. Sacrifice them at the beginning of the next end step. Activate only as a sorcery.)"
  ]

def sliverHivelord : CardDef :=
  fromOracle [
    "Sliver Hivelord",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Sliver",
    "5/5",
    "Sliver creatures you control have indestructible. (Damage and effects that say \"destroy\" don't destroy them.)"
  ]

def songOfTheDryads : CardDef :=
  fromOracle [
    "Song of the Dryads",
    "{2}{G}",
    "Enchantment — Aura",
    "Enchant permanent",
    "Enchanted permanent is a colorless Forest land."
  ]

def soulOfNewPhyrexia : CardDef :=
  fromOracle [
    "Soul of New Phyrexia",
    "{6}",
    "Artifact Creature — Phyrexian Avatar",
    "6/6",
    "Trample",
    "{5}: Permanents you control gain indestructible until end of turn.",
    "{5}, Exile this card from your graveyard: Permanents you control gain indestructible until end of turn."
  ]

def sowerOfDiscord : CardDef :=
  fromOracle [
    "Sower of Discord",
    "{4}{B}{B}",
    "Creature — Demon",
    "6/6",
    "Flying",
    "As this creature enters, choose two players.",
    "Whenever damage is dealt to one of the chosen players, the other chosen player also loses that much life."
  ]

def sparkshaperVisionary : CardDef :=
  fromOracle [
    "Sparkshaper Visionary",
    "{2}{U}",
    "Creature — Human Wizard",
    "0/5",
    "At the beginning of combat on your turn, choose any number of target planeswalkers you control. Until end of turn, they become 3/3 blue Bird creatures with flying, hexproof, and \"Whenever this creature deals combat damage to a player, scry 1.\" (They're no longer planeswalkers. Loyalty abilities can still be activated.)"
  ]

def spatialContortion : CardDef :=
  fromOracle [
    "Spatial Contortion",
    "{1}{C}",
    "Instant",
    "({C} represents colorless mana.)",
    "Target creature gets +3/-3 until end of turn."
  ]

def spectralGrasp : CardDef :=
  fromOracle [
    "Spectral Grasp",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature can't attack you or planeswalkers you control.",
    "Enchanted creature can't block creatures you control."
  ]

def spectralSearchlight : CardDef :=
  fromOracle [
    "Spectral Searchlight",
    "{3}",
    "Artifact",
    "{T}: Choose a player. That player adds one mana of any color they choose."
  ]

def spellseeker : CardDef :=
  fromOracle [
    "Spellseeker",
    "{2}{U}",
    "Creature — Human Wizard",
    "1/1",
    "When this creature enters, you may search your library for an instant or sorcery card with mana value 2 or less, reveal it, put it into your hand, then shuffle."
  ]

def spikeshotGoblin : CardDef :=
  fromOracle [
    "Spikeshot Goblin",
    "{2}{R}",
    "Creature — Goblin Shaman",
    "1/2",
    "{R}, {T}: This creature deals damage equal to its power to any target."
  ]

def spitebellows : CardDef :=
  fromOracle [
    "Spitebellows",
    "{5}{R}",
    "Creature — Elemental",
    "6/1",
    "When this creature leaves the battlefield, it deals 6 damage to target creature.",
    "Evoke {1}{R}{R} (You may cast this spell for its evoke cost. If you do, it's sacrificed when it enters.)"
  ]

def spitefulSliver : CardDef :=
  fromOracle [
    "Spiteful Sliver",
    "{2}{R}",
    "Creature — Sliver",
    "2/2",
    "Sliver creatures you control have \"Whenever this creature is dealt damage, it deals that much damage to target player or planeswalker.\""
  ]

def starOfExtinction : CardDef :=
  fromOracle [
    "Star of Extinction",
    "{5}{R}{R}",
    "Sorcery",
    "Destroy target land. Star of Extinction deals 20 damage to each creature and each planeswalker."
  ]

def starfieldOfNyx : CardDef :=
  fromOracle [
    "Starfield of Nyx",
    "{4}{W}",
    "Enchantment",
    "At the beginning of your upkeep, you may return target enchantment card from your graveyard to the battlefield.",
    "As long as you control five or more enchantments, each other non-Aura enchantment you control is a creature in addition to its other types and has base power and base toughness each equal to its mana value."
  ]

def staunchThroneguard : CardDef :=
  fromOracle [
    "Staunch Throneguard",
    "{5}",
    "Artifact Creature — Construct",
    "2/5",
    "Vigilance",
    "When this creature enters, you become the monarch."
  ]

def stitcherGeralf : CardDef :=
  fromOracle [
    "Stitcher Geralf",
    "{3}{U}{U}",
    "Legendary Creature — Human Wizard",
    "3/4",
    "{2}{U}, {T}: Each player mills three cards. Exile up to two creature cards put into graveyards this way. Create an X/X blue Zombie creature token, where X is the total power of the cards exiled this way."
  ]

def stonehoofChieftain : CardDef :=
  fromOracle [
    "Stonehoof Chieftain",
    "{7}{G}",
    "Creature — Centaur Warrior",
    "8/8",
    "Trample, indestructible",
    "Whenever another creature you control attacks, it gains trample and indestructible until end of turn."
  ]

def stormsurgeKraken : CardDef :=
  fromOracle [
    "Stormsurge Kraken",
    "{3}{U}{U}",
    "Creature — Kraken",
    "5/5",
    "Hexproof",
    "Lieutenant — As long as you control your commander, this creature gets +2/+2 and has \"Whenever this creature becomes blocked, you may draw two cards.\""
  ]

def strikingSliver : CardDef :=
  fromOracle [
    "Striking Sliver",
    "{R}",
    "Creature — Sliver",
    "1/1",
    "Sliver creatures you control have first strike. (They deal combat damage before creatures without first strike.)"
  ]

def subiraTulzidiCaravanner : CardDef :=
  fromOracle [
    "Subira, Tulzidi Caravanner",
    "{2}{R}",
    "Legendary Creature — Human Shaman",
    "2/3",
    "Haste",
    "{1}: Another target creature with power 2 or less can't be blocked this turn.",
    "{1}{R}, {T}, Discard your hand: Until end of turn, whenever a creature you control with power 2 or less deals combat damage to a player, draw a card."
  ]

def sublimeExhalation : CardDef :=
  fromOracle [
    "Sublime Exhalation",
    "{6}{W}",
    "Sorcery",
    "Undaunted (This spell costs {1} less to cast for each opponent.)",
    "Destroy all creatures."
  ]

def sulfurousBlast : CardDef :=
  fromOracle [
    "Sulfurous Blast",
    "{2}{R}{R}",
    "Instant",
    "Sulfurous Blast deals 2 damage to each creature and each player. If you cast this spell during your main phase, Sulfurous Blast deals 3 damage to each creature and each player instead."
  ]

def sunQuanLordOfWu : CardDef :=
  fromOracle [
    "Sun Quan, Lord of Wu",
    "{4}{U}{U}",
    "Legendary Creature — Human Soldier",
    "4/4",
    "Creatures you control have horsemanship. (They can't be blocked except by creatures with horsemanship.)"
  ]

def sunbladeAngel : CardDef :=
  fromOracle [
    "Sunblade Angel",
    "{5}{W}",
    "Creature — Angel",
    "3/3",
    "Flying, first strike, vigilance, lifelink"
  ]

def supernaturalStamina : CardDef :=
  fromOracle [
    "Supernatural Stamina",
    "{B}",
    "Instant",
    "Until end of turn, target creature gets +2/+0 and gains \"When this creature dies, return it to the battlefield tapped under its owner's control.\""
  ]

def supplyRunners : CardDef :=
  fromOracle [
    "Supply Runners",
    "{4}{W}",
    "Creature — Dog",
    "2/2",
    "When this creature enters, put a +1/+1 counter on each other creature you control."
  ]

def synapseSliver : CardDef :=
  fromOracle [
    "Synapse Sliver",
    "{4}{U}",
    "Creature — Sliver",
    "3/3",
    "Whenever a Sliver deals combat damage to a player, its controller may draw a card."
  ]

def syphonSliver : CardDef :=
  fromOracle [
    "Syphon Sliver",
    "{2}{B}",
    "Creature — Sliver",
    "2/2",
    "Sliver creatures you control have lifelink. (Damage dealt by a Sliver creature you control also causes you to gain that much life.)"
  ]

def sythisHarvestsHand : CardDef :=
  fromOracle [
    "Sythis, Harvest's Hand",
    "{G}{W}",
    "Legendary Enchantment Creature — Nymph",
    "1/2",
    "Whenever you cast an enchantment spell, you gain 1 life and draw a card."
  ]

def taigamSidisisHand : CardDef :=
  fromOracle [
    "Taigam, Sidisi's Hand",
    "{3}{U}{B}",
    "Legendary Creature — Human Wizard",
    "3/4",
    "Skip your draw step.",
    "At the beginning of your upkeep, look at the top three cards of your library. Put one of them into your hand and the rest into your graveyard.",
    "{B}, {T}, Exile X cards from your graveyard: Target creature gets -X/-X until end of turn."
  ]

def tauntingSliver : CardDef :=
  fromOracle [
    "Taunting Sliver",
    "{3}{U}",
    "Creature — Sliver",
    "3/3",
    "Sliver creatures you control have \"When this creature enters, goad target creature an opponent controls.\" (Until your next turn, that creature attacks each combat if able and attacks a player other than you if able.)"
  ]

def teferiTemporalArchmage : CardDef :=
  fromOracle [
    "Teferi, Temporal Archmage",
    "{4}{U}{U}",
    "Legendary Planeswalker — Teferi",
    "Loyalty: 5",
    "+1: Look at the top two cards of your library. Put one of them into your hand and the other on the bottom of your library.",
    "−1: Untap up to four target permanents.",
    "−10: You get an emblem with \"You may activate loyalty abilities of planeswalkers you control on any player's turn any time you could cast an instant.\"",
    "Teferi, Temporal Archmage can be your commander."
  ]

def temurBattleRage : CardDef :=
  fromOracle [
    "Temur Battle Rage",
    "{1}{R}",
    "Instant",
    "Target creature gains double strike until end of turn.",
    "Ferocious — That creature also gains trample until end of turn if you control a creature with power 4 or greater."
  ]

def teyoGeometricTactician : CardDef :=
  fromOracle [
    "Teyo, Geometric Tactician",
    "{2}{W}",
    "Legendary Planeswalker — Teyo",
    "Loyalty: 3",
    "When Teyo enters, create a 0/4 white Wall creature token with defender and flying.",
    "+1: You and target opponent each draw a card.",
    "−2: Choose left or right. Until your next turn, each player may attack only the nearest opponent in the last chosen direction and planeswalkers controlled by that opponent."
  ]

def teysaKarlov : CardDef :=
  fromOracle [
    "Teysa Karlov",
    "{2}{W}{B}",
    "Legendary Creature — Human Advisor",
    "2/4",
    "If a creature dying causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time.",
    "Creature tokens you control have vigilance and lifelink."
  ]

def theBindingOfTheTitans : CardDef :=
  fromOracle [
    "The Binding of the Titans",
    "{1}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Each player mills three cards.",
    "II — Exile up to two target cards from graveyards. For each creature card exiled this way, you gain 1 life.",
    "III — Return target creature or land card from your graveyard to your hand."
  ]

def theChainVeil : CardDef :=
  fromOracle [
    "The Chain Veil",
    "{4}",
    "Legendary Artifact",
    "At the beginning of your end step, if you didn't activate a loyalty ability of a planeswalker this turn, you lose 2 life.",
    "{4}, {T}: For each planeswalker you control, you may activate one of its loyalty abilities once this turn as though none of its loyalty abilities have been activated this turn."
  ]

def thePrismaticPiper : CardDef :=
  fromOracle [
    "The Prismatic Piper",
    "{5}",
    "Legendary Creature — Shapeshifter",
    "3/3",
    "If The Prismatic Piper is your commander, choose a color before the game begins. The Prismatic Piper is the chosen color.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def theUrDragon : CardDef :=
  fromOracle [
    "The Ur-Dragon",
    "{4}{W}{U}{B}{R}{G}",
    "Legendary Creature — Dragon Avatar",
    "10/10",
    "Eminence — As long as The Ur-Dragon is in the command zone or on the battlefield, other Dragon spells you cast cost {1} less to cast.",
    "Flying",
    "Whenever one or more Dragons you control attack, draw that many cards, then you may put a permanent card from your hand onto the battlefield."
  ]

def theWanderer : CardDef :=
  fromOracle [
    "The Wanderer",
    "{3}{W}",
    "Legendary Planeswalker",
    "Loyalty: 5",
    "Prevent all noncombat damage that would be dealt to you and other permanents you control.",
    "−2: Exile target creature with power 4 or greater."
  ]

def thornOfTheBlackRose : CardDef :=
  fromOracle [
    "Thorn of the Black Rose",
    "{3}{B}",
    "Creature — Human Assassin",
    "1/3",
    "Deathtouch",
    "When this creature enters, you become the monarch."
  ]

def titansPresence : CardDef :=
  fromOracle [
    "Titan's Presence",
    "{3}",
    "Instant",
    "As an additional cost to cast this spell, reveal a colorless creature card from your hand.",
    "Exile target creature if its power is less than or equal to the revealed card's power."
  ]

def toothAndNail : CardDef :=
  fromOracle [
    "Tooth and Nail",
    "{5}{G}{G}",
    "Sorcery",
    "Choose one —",
    "• Search your library for up to two creature cards, reveal them, put them into your hand, then shuffle.",
    "• Put up to two creature cards from your hand onto the battlefield.",
    "Entwine {2} (Choose both if you pay the entwine cost.)"
  ]

def transmogrifyingWand : CardDef :=
  fromOracle [
    "Transmogrifying Wand",
    "{3}",
    "Artifact",
    "This artifact enters with three charge counters on it.",
    "{1}, {T}, Remove a charge counter from this artifact: Destroy target creature. Its controller creates a 2/4 white Ox creature token. Activate only as a sorcery."
  ]

def tromokratis : CardDef :=
  fromOracle [
    "Tromokratis",
    "{5}{U}{U}",
    "Legendary Creature — Kraken",
    "8/8",
    "Tromokratis has hexproof unless it's attacking or blocking.",
    "Tromokratis can't be blocked unless all creatures defending player controls block it. (If any creature that player controls doesn't block this creature, it can't be blocked.)"
  ]

def tuskguardCaptain : CardDef :=
  fromOracle [
    "Tuskguard Captain",
    "{2}{G}",
    "Creature — Human Warrior",
    "2/3",
    "Outlast {G} ({G}, {T}: Put a +1/+1 counter on this creature. Outlast only as a sorcery.)",
    "Each creature you control with a +1/+1 counter on it has trample."
  ]

def tuyaBearclaw : CardDef :=
  fromOracle [
    "Tuya Bearclaw",
    "{1}{R}{G}",
    "Legendary Creature — Human Warrior",
    "2/2",
    "Whenever Tuya Bearclaw attacks, it gets +X/+X until end of turn, where X is the greatest power among other creatures you control."
  ]

def twoHeadedSliver : CardDef :=
  fromOracle [
    "Two-Headed Sliver",
    "{1}{R}",
    "Creature — Sliver",
    "1/1",
    "All Sliver creatures have menace. (They can't be blocked except by two or more creatures.)"
  ]

def tyriteSanctum : CardDef :=
  fromOracle [
    "Tyrite Sanctum",
    "Land",
    "{T}: Add {C}.",
    "{2}, {T}: Target legendary creature becomes a God in addition to its other types. Put a +1/+1 counter on it.",
    "{4}, {T}, Sacrifice this land: Put an indestructible counter on target God."
  ]

def ulamogTheCeaselessHunger : CardDef :=
  fromOracle [
    "Ulamog, the Ceaseless Hunger",
    "{10}",
    "Legendary Creature — Eldrazi",
    "10/10",
    "When you cast this spell, exile two target permanents.",
    "Indestructible",
    "Whenever Ulamog attacks, defending player exiles the top twenty cards of their library."
  ]

def unboundedPotential : CardDef :=
  fromOracle [
    "Unbounded Potential",
    "{1}{W}",
    "Instant",
    "Choose one —",
    "• Put a +1/+1 counter on each of up to two target creatures.",
    "• Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)",
    "Entwine {3}{W} (Choose both if you pay the entwine cost.)"
  ]

def unstableObelisk : CardDef :=
  fromOracle [
    "Unstable Obelisk",
    "{3}",
    "Artifact",
    "{T}: Add {C}.",
    "{7}, {T}, Sacrifice this artifact: Destroy target permanent."
  ]

def urzasRuinousBlast : CardDef :=
  fromOracle [
    "Urza's Ruinous Blast",
    "{4}{W}",
    "Legendary Sorcery",
    "(You may cast a legendary sorcery only if you control a legendary creature or planeswalker.)",
    "Exile all nonland permanents that aren't legendary."
  ]

def valdukKeeperOfTheFlame : CardDef :=
  fromOracle [
    "Valduk, Keeper of the Flame",
    "{2}{R}",
    "Legendary Creature — Human Shaman",
    "3/2",
    "At the beginning of combat on your turn, for each Aura and Equipment attached to Valduk, create a 3/1 red Elemental creature token with trample and haste. Exile those tokens at the beginning of the next end step."
  ]

def venomSliver : CardDef :=
  fromOracle [
    "Venom Sliver",
    "{1}{G}",
    "Creature — Sliver",
    "1/1",
    "Sliver creatures you control have deathtouch. (Any amount of damage a creature with deathtouch deals to a creature is enough to destroy it.)"
  ]

def verdantConfluence : CardDef :=
  fromOracle [
    "Verdant Confluence",
    "{4}{G}{G}",
    "Sorcery",
    "Choose three. You may choose the same mode more than once.",
    "• Put two +1/+1 counters on target creature.",
    "• Return target permanent card from your graveyard to your hand.",
    "• Search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def verduranEnchantress : CardDef :=
  fromOracle [
    "Verduran Enchantress",
    "{1}{G}{G}",
    "Creature — Human Druid",
    "0/2",
    "Whenever you cast an enchantment spell, you may draw a card."
  ]

def vialOfDragonfire : CardDef :=
  fromOracle [
    "Vial of Dragonfire",
    "{2}",
    "Artifact",
    "{2}, {T}, Sacrifice this artifact: It deals 2 damage to target creature."
  ]

def vindictiveLich : CardDef :=
  fromOracle [
    "Vindictive Lich",
    "{3}{B}",
    "Creature — Zombie Wizard",
    "4/1",
    "When this creature dies, choose one or more. Each mode must target a different player.",
    "• Target opponent sacrifices a creature of their choice.",
    "• Target opponent discards two cards.",
    "• Target opponent loses 5 life."
  ]

def vizierOfTumblingSands : CardDef :=
  fromOracle [
    "Vizier of Tumbling Sands",
    "{2}{U}",
    "Creature — Human Cleric",
    "1/3",
    "{T}: Untap another target permanent.",
    "Cycling {1}{U} ({1}{U}, Discard this card: Draw a card.)",
    "When you cycle this card, untap target permanent."
  ]

def vronosMaskedInquisitor : CardDef :=
  fromOracle [
    "Vronos, Masked Inquisitor",
    "{3}{U}{U}",
    "Legendary Planeswalker — Vronos",
    "Loyalty: 5",
    "+1: Up to two other target planeswalkers you control phase out at the beginning of the next end step. (Treat them and anything attached to them as though they don't exist until your next turn.)",
    "−2: For each opponent, return up to one target nonland permanent that player controls to its owner's hand.",
    "−7: Target artifact you control becomes a 9/9 Construct artifact creature and gains vigilance, indestructible, and \"This creature can't be blocked.\""
  ]

def vulshokBattlegear : CardDef :=
  fromOracle [
    "Vulshok Battlegear",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+3.",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def wakeTheDead : CardDef :=
  fromOracle [
    "Wake the Dead",
    "{X}{B}{B}",
    "Instant",
    "Cast this spell only during combat on an opponent's turn.",
    "Return X target creature cards from your graveyard to the battlefield. Sacrifice those creatures at the beginning of the next end step."
  ]

def wallOfDenial : CardDef :=
  fromOracle [
    "Wall of Denial",
    "{1}{W}{U}",
    "Creature — Wall",
    "0/8",
    "Defender, flying",
    "Shroud (This creature can't be the target of spells or abilities.)"
  ]

def wanderersStrike : CardDef :=
  fromOracle [
    "Wanderer's Strike",
    "{4}{W}",
    "Sorcery",
    "Exile target creature, then proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def whisperBloodLiturgist : CardDef :=
  fromOracle [
    "Whisper, Blood Liturgist",
    "{3}{B}",
    "Legendary Creature — Human Cleric",
    "2/2",
    "{T}, Sacrifice two creatures: Return target creature card from your graveyard to the battlefield."
  ]

def windriderWizard : CardDef :=
  fromOracle [
    "Windrider Wizard",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/2",
    "Flying",
    "Whenever you cast an instant, sorcery, or Wizard spell, you may draw a card. If you do, discard a card."
  ]

def wingedSliver : CardDef :=
  fromOracle [
    "Winged Sliver",
    "{1}{U}",
    "Creature — Sliver",
    "1/1",
    "All Sliver creatures have flying."
  ]

def witchsCauldron : CardDef :=
  fromOracle [
    "Witch's Cauldron",
    "{B}",
    "Artifact",
    "{1}{B}, {T}, Sacrifice a creature: You gain 1 life and draw a card."
  ]

def wretchedConfluence : CardDef :=
  fromOracle [
    "Wretched Confluence",
    "{3}{B}{B}",
    "Instant",
    "Choose three. You may choose the same mode more than once.",
    "• Target player draws a card and loses 1 life.",
    "• Target creature gets -2/-2 until end of turn.",
    "• Return target creature card from your graveyard to your hand."
  ]

def yennettCrypticSovereign : CardDef :=
  fromOracle [
    "Yennett, Cryptic Sovereign",
    "{2}{W}{U}{B}",
    "Legendary Creature — Sphinx",
    "3/5",
    "Flying, vigilance, menace",
    "Whenever Yennett attacks, reveal the top card of your library. You may cast it without paying its mana cost if its mana value is odd. If you don't cast it, draw a card."
  ]

def yisanTheWandererBard : CardDef :=
  fromOracle [
    "Yisan, the Wanderer Bard",
    "{2}{G}",
    "Legendary Creature — Human Rogue Bard",
    "2/3",
    "{2}{G}, {T}, Put a verse counter on Yisan: Search your library for a creature card with mana value equal to the number of verse counters on Yisan, put it onto the battlefield, then shuffle."
  ]

def zahidDjinnOfTheLamp : CardDef :=
  fromOracle [
    "Zahid, Djinn of the Lamp",
    "{4}{U}{U}",
    "Legendary Creature — Djinn",
    "5/6",
    "You may pay {3}{U} and tap an untapped artifact you control rather than pay this spell's mana cost.",
    "Flying"
  ]

def zhulodokVoidGorger : CardDef :=
  fromOracle [
    "Zhulodok, Void Gorger",
    "{5}{C}",
    "Legendary Creature — Eldrazi",
    "7/4",
    "Colorless spells you cast from your hand with mana value 7 or greater have \"Cascade, cascade.\" (When you cast one, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order. Then do it again.)"
  ]

def zilorthaStrengthIncarnate : CardDef :=
  fromOracle [
    "Zilortha, Strength Incarnate",
    "{3}{R}{G}",
    "Legendary Creature — Dinosaur",
    "7/3",
    "Trample",
    "Lethal damage dealt to creatures you control is determined by their power rather than their toughness."
  ]

/-- Every unique playable card in *Commander Masters* (CMM). -/
@[irreducible, noinline] def commanderMastersCards : Array CardDef := #[
  abrade,
  abstruseArchaic,
  abundance,
  abundantHarvest,
  acidicSlime,
  aetherGale,
  ainokBondKin,
  ajaniSteadfast,
  akiriFearlessVoyager,
  alharuSolemnRitualist,
  allIsDust,
  allThatGlitters,
  almsCollector,
  aminatousAugury,
  anafenzaKinTreeSpirit,
  anaxHardenedInTheForge,
  ancestralBlade,
  ancientStoneIdol,
  angelicFieldMarshal,
  aniktheaHandOfErebos,
  animalMagnetism,
  arachnogenesis,
  arastaOfTheEndlessWeb,
  arcaneLighthouse,
  arcaneSignet,
  archOfOrazca,
  archfiendOfDespair,
  archonOfSunsGrace,
  armorcraftJudge,
  artisanOfKozilek,
  aryelKnightOfWindgrace,
  ashBarrens,
  ashlingThePilgrim,
  ashnodsAltar,
  assaultSuit,
  avacynAngelOfHope,
  avatarOfSlaughter,
  azamiLadyOfScrolls,
  azoriusSignet,
  azusaLostButSeeking,
  bairdStewardOfArgive,
  balanWanderingKnight,
  balefireDragon,
  baneOfBalaGed,
  bastionOfRemembrance,
  battleScreech,
  battleAtTheHelvault,
  battleForBretagard,
  beanstalkGiant,
  bindingTheOldGods,
  bladeSliver,
  blasphemousAct,
  blastZone,
  bloodAspirant,
  bloodchiefAscension,
  bloodsporeThrinax,
  blurSliver,
  bodyDouble,
  bondersOrnament,
  bondersEnclave,
  bonescytheSliver,
  bonesplitterSliver,
  boompile,
  boonOfTheSpiritRealm,
  borosSignet,
  braidsConjurerAdept,
  brassKnuckles,
  bribery,
  brinelinTheMoonKraken,
  brokenWings,
  broodSliver,
  burnishedHart,
  cabalPatriarch,
  cacophonyUnleashed,
  cadaverImp,
  calamityOfTheTitans,
  calixDestinysHand,
  campfire,
  canopyVista,
  capriciousSliver,
  captainRipleyVance,
  captureOfJingzhou,
  carrierThrall,
  carrionGrub,
  cartographersHawk,
  cascadeBluffs,
  castOut,
  chainerDementiaMaster,
  championOfTheFlame,
  championsHelm,
  chandraAwakenedInferno,
  chandraLegacyOfFire,
  chandraTorchOfDefiance,
  chromaticLantern,
  cinderGlade,
  cleansingNova,
  cleavingSliver,
  clotSliver,
  cloudshredderSliver,
  commandTower,
  commandeer,
  commandersSphere,
  commodoreGuff,
  composerOfSpring,
  constrictingSliver,
  corpseAugur,
  counterspell,
  courageInCrisis,
  courserOfKruphix,
  covetedPeacock,
  crashOfRhinoBeetles,
  crashingDrawbridge,
  craterhoofBehemoth,
  crawlingInfestation,
  crimsonFleetCommodore,
  cripplingFear,
  cryptSliver,
  crypticSerpent,
  crystallineSliver,
  cullingRitual,
  cultivate,
  cunningRhetoric,
  curtainsCall,
  custodiSquire,
  cyclonicRift,
  cyclopsElectromancer,
  danithaCapashenParagon,
  darettiScrapSavant,
  darksteelIngot,
  darksteelMonolith,
  darksteelMutation,
  daysUndoing,
  deadlyRecluse,
  deadlyRollick,
  decimate,
  decreeOfPain,
  deepAnalysis,
  deepglowSkate,
  deflectingSwat,
  demonOfFatesDesign,
  demonsDisciple,
  demonicTutor,
  demonlordBelzenlok,
  deployTheGatewatch,
  derangedAssistant,
  descendantsFury,
  desecrateReality,
  destinySpinner,
  diffusionSliver,
  disruptDecorum,
  distantMelody,
  divergentTransformations,
  doomwakeGiant,
  doublingSeason,
  dragonFodder,
  drakusethMawOfFlames,
  dreadDrone,
  dreadReturn,
  dreadhordeInvasion,
  dreamstoneHedron,
  drownInSorrow,
  dryadOfTheIlysianGrove,
  duplicant,
  dwarvenHammer,
  efficientConstruction,
  eidolonOfBlossoms,
  eldraziTemple,
  eliteScaleguard,
  elspethSunsChampion,
  elvishMystic,
  emeraldMedallion,
  enchantresssPresence,
  endbringer,
  endlessAtlas,
  endlessOne,
  endrekSahrMasterBreeder,
  entourageOfTrest,
  erebosBleakHearted,
  eternalWitness,
  evacuation,
  everflowingChalice,
  exclude,
  exoticOrchard,
  experimentKraj,
  explorersScope,
  exsanguinate,
  extinguishAllHope,
  extraplanarLens,
  ezurisPredation,
  factOrFiction,
  faerieArtisans,
  faithlessLooting,
  fallFromFavor,
  farseek,
  feastOfSuccession,
  feedTheSwarm,
  felidarRetreat,
  fellwarStone,
  fencingAce,
  fiendlash,
  fierceEmpath,
  fierceGuardianship,
  fieryConfluence,
  filigreeAttendant,
  finalParting,
  finaleOfDevastation,
  firemindVessel,
  fireshrieker,
  firewakeSliver,
  fistsOfFlame,
  flawlessManeuver,
  flayerOfLoyalties,
  floodPlain,
  fluxChanneler,
  fogBank,
  fontOfFertility,
  forTheAncestors,
  forebearsBlade,
  forest,
  forgeOfHeroes,
  forsakenMonument,
  fortifiedVillage,
  foundryInspector,
  franticSearch,
  freyaliseLlanowarsFury,
  frontierBivouac,
  frontierWarmonger,
  frostboilSnarl,
  fungalPlots,
  furiousRise,
  furycalmSnarl,
  galeriderSliver,
  gargadon,
  gatewatchBeacon,
  gavonySilversmith,
  geierReachSanitarium,
  gemhideSliver,
  generousGift,
  geodeGolem,
  ghaltaPrimalHunger,
  ghostOfRamirezDepietro,
  ghostlyFlicker,
  ghoulcallerGisa,
  ghoulishImpetus,
  gideonJura,
  gildedLotus,
  giselaBladeOfGoldnight,
  godoBanditWarlord,
  golgariRotFarm,
  goliathSphinx,
  gontiLordOfLuxury,
  goreclawTerrorOfQalSisma,
  goremand,
  gorexTheTombshell,
  grandAbolisher,
  graspOfFate,
  grasslands,
  gratefulApparition,
  gravePact,
  greaterTanuki,
  grenzoHavocRaiser,
  guffRewritesHistory,
  guildlessCommons,
  guttersnipe,
  hammerOfNazahn,
  hamzaGuardianOfArashin,
  hangarbackWalker,
  hannaShipsNavigator,
  harmonicSliver,
  harshMercy,
  hatcherySliver,
  hauntedCloak,
  havocJester,
  heartPiercerBow,
  heartlessAct,
  heartlessHidetsugu,
  heavenlyBlademaster,
  hedronArchive,
  heliodGodOfTheSun,
  heliodSunCrowned,
  hellkiteCharger,
  heraldOfTheHost,
  heraldOfThePantheon,
  heraldsHorn,
  herosBlade,
  heroicIntervention,
  hibernationSliver,
  hoardingDragon,
  hollowheadSliver,
  honorWornShaku,
  huntersInsight,
  iconOfAncestry,
  idolOfOblivion,
  ilysianCaryatid,
  impsMischief,
  impulsivePilferer,
  infernoTitan,
  ingaRuneEyes,
  inspiringStatuary,
  insurrection,
  intangibleVirtue,
  interplanarBeacon,
  investigatorsJournal,
  irrigatedFarmland,
  isarethTheAwakener,
  island,
  itThatBetrays,
  izzetSignet,
  jaceBeleren,
  jaceArchitectOfThought,
  jaceMirrorMage,
  jadeMage,
  jayasPhoenix,
  jazalGoldmane,
  jetMedallion,
  jeweledLotus,
  jolraelMwonvuliRecluse,
  judithTheScourgeDiva,
  jukaiNaturalist,
  jungleShrine,
  kahoMinamoHistorian,
  kaldraCompleat,
  karadorGhostChieftain,
  karnsBastion,
  kazuulTyrantOfTheCliffs,
  kelethSunmaneFamiliar,
  kembaKhaRegent,
  khalniHeartExpedition,
  kindredDominance,
  kirtarsWrath,
  knightedMyr,
  kodamasReach,
  kozileksPredator,
  kozilekTheGreatDistortion,
  krenkoMobBoss,
  krosanTusker,
  krosanVerge,
  kykarWindsFury,
  landTax,
  lavabellySliver,
  lazotepSliver,
  legionVanguard,
  leoriSparktouchedHunter,
  letterOfAcceptance,
  lifebloodHydra,
  lightningGreaves,
  livingLightning,
  looterIlKor,
  lorthosTheTidemaker,
  losheelClockworkScholar,
  lotlethGiant,
  loveSongOfNightAndDay,
  loyalApprentice,
  loyalDrake,
  loyalGuardian,
  loyalRetainers,
  loyalSubordinate,
  loyalUnicorn,
  maceOfTheValiant,
  maelstromWanderer,
  mageRingNetwork,
  magusOfTheWheel,
  makeshiftMunitions,
  manaweftSliver,
  mangaraTheDiplomat,
  matterReshaper,
  mazemindTome,
  meganticSliver,
  melekIzzetParagon,
  merenOfClanNelToth,
  mesaEnchantress,
  metalworkColossus,
  meteorGolem,
  meteoricMace,
  mightSliver,
  mikaeusTheUnhallowed,
  mindStone,
  mindsAglow,
  mindwrackHarpy,
  ministrantOfObligation,
  mirageMirror,
  mirarisWake,
  mireTriton,
  mirriWeatherlightDuelist,
  mirrorpool,
  mizzixOfTheIzmagnus,
  mobilizedDistrict,
  molimoMaroSorcerer,
  morophonTheBoundless,
  mountain,
  mountainValley,
  mowuLoyalCompanion,
  murderOfCrows,
  murmuringMystic,
  myrSire,
  myriadConstruct,
  myriadLandscape,
  myrsmith,
  mysticConfluence,
  mysticForge,
  mysticGate,
  mysticMonastery,
  nadiersNightblade,
  nahiriTheHarbinger,
  nahiriTheLithomancer,
  narciFableSinger,
  narsetOfTheAncientWay,
  narsetEnlightenedMaster,
  narsetParterOfVeils,
  naturesLore,
  necroblossomSnarl,
  necroticSliver,
  nehebTheEternal,
  nekusarTheMindrazer,
  nemataGroveGuardian,
  nessianWanderer,
  nestingDragon,
  nevinyrralsDisk,
  nomadOutpost,
  nornsAnnex,
  notOfThisWorld,
  nyxWeaver,
  nyxbornBehemoth,
  oathOfGideon,
  oathOfJace,
  oathOfTeferi,
  obNixilisOfTheBlackOath,
  oblivionSower,
  obscuringHaze,
  odricMasterTactician,
  ogreSlumlord,
  ohranFrostfang,
  omarthisGhostfireInitiate,
  omenOfTheHunt,
  omenOfTheSun,
  omnathLocusOfMana,
  onakkeOathkeeper,
  onduSpiritdancer,
  opalPalace,
  opulentPalace,
  oreskosExplorer,
  ornithopterOfParadise,
  orzhovBasilica,
  oviyaPashiriSageLifecrafter,
  padeemConsulOfInnovation,
  palaceJailer,
  palaceSentinels,
  palladiumMyr,
  pathOfAncestry,
  pathToExile,
  pathrazerOfUlamog,
  pearlMedallion,
  perilousVault,
  personalTutor,
  phyrexianGargantua,
  phyrexianIngester,
  phyrexianTriniform,
  piannaNomadCaptain,
  pilgrimsEye,
  pillarOfOrigins,
  plains,
  pollenbrightDruid,
  portTown,
  portalMage,
  prairieStream,
  predatoryRampage,
  priestOfTheBloodRite,
  prismaticLens,
  promiseOfLoyalty,
  propheticPrism,
  puresteelPaladin,
  purphorosGodOfTheForge,
  queenMarchesa,
  quickSliver,
  raffCapashenShipsMage,
  rafiqOfTheMany,
  rakkaMar,
  ramThrough,
  rampagingBrontodon,
  rampantGrowth,
  rankleMasterOfPranks,
  rapaciousDragon,
  rapaciousOne,
  ravagingBlaze,
  razakethTheFoulblooded,
  readTheBones,
  realityShift,
  realmwalker,
  reassemblingSkeleton,
  regalBehemoth,
  regalSliver,
  rejuvenatingSprings,
  reliquaryTower,
  renownedWeaponsmith,
  repeatedReverberation,
  resculpt,
  returnToDust,
  reverseEngineer,
  righteousConfluence,
  riseFromTheTides,
  riseOfTheEldrazi,
  rishkarPeemaRenegade,
  rockyTarPit,
  roguesPassage,
  rorixBladewing,
  rotShambler,
  rubyMedallion,
  ruggedPrairie,
  ruinsOfOranRief,
  rukarumelBiologist,
  runeScarredDemon,
  saheeliSublimeArtificer,
  saiMasterThopterist,
  sakikoMotherOfSummer,
  sanctumWeaver,
  sandsteppeCitadel,
  sandstoneOracle,
  sandwurmConvergence,
  sapphireMedallion,
  sarkhanTheMasterless,
  satyrEnchanter,
  savageBeating,
  savageLands,
  scaretiller,
  scatteredGroves,
  scavengerGrounds,
  scourgeOfTheThrone,
  scytheclaw,
  seaGateWreckage,
  seasideCitadel,
  secludedCourtyard,
  sekkuarDeathkeeper,
  selesnyaSanctuary,
  selvalaHeartOfTheWilds,
  semestersEnd,
  sentinelSliver,
  sepharaSkysBlade,
  serratedScorpion,
  setessanChampion,
  sevinnesReclamation,
  shelter,
  shelteredThicket,
  shiftingSliver,
  shimmerMyr,
  shineshadowSnarl,
  shipwreckDowser,
  shireiShizosCaretaker,
  shrineOfTheForsakenGods,
  sidisiBroodTyrant,
  sigilOfTheEmptyThrone,
  silentArbiter,
  sinewSliver,
  skitteringCicada,
  skycloudExpanse,
  skylineDespot,
  skyshroudClaim,
  skysnareSpider,
  sliceAndDice,
  slimefootTheStowaway,
  sliverGravemother,
  sliverHivelord,
  smolderingMarsh,
  smotheringTithe,
  snakeskinVeil,
  solRing,
  solemnSimulacrum,
  songOfTheDryads,
  soulOfNewPhyrexia,
  sowerOfDiscord,
  sparkDouble,
  sparkshaperVisionary,
  spatialContortion,
  spectatorSeating,
  spectralGrasp,
  spectralSearchlight,
  spellseeker,
  spikeshotGoblin,
  spiritedCompanion,
  spitebellows,
  spitefulSliver,
  squeeGoblinNabob,
  starOfExtinction,
  starfieldMystic,
  starfieldOfNyx,
  staunchThroneguard,
  steelHellkite,
  steelshapersGift,
  stitcherGeralf,
  stonecoilSerpent,
  stonehoofChieftain,
  stormKilnArtist,
  stormsurgeKraken,
  strikingSliver,
  subiraTulzidiCaravanner,
  sublimeExhalation,
  sulfurousBlast,
  sunQuanLordOfWu,
  sunbladeAngel,
  sungrassPrairie,
  sunkenHollow,
  sunspearShikari,
  supernaturalStamina,
  supplyRunners,
  surrakTheHuntCaller,
  suspiciousBookcase,
  swamp,
  swiftResponse,
  swordOfTheAnimist,
  swordsToPlowshares,
  synapseSliver,
  syphonSliver,
  sythisHarvestsHand,
  taboraxHopesDemise,
  taigamSidisisHand,
  taintedField,
  taintedWood,
  talismanOfConviction,
  talismanOfCreativity,
  talismanOfProgress,
  talrandSkySummoner,
  tatyovaBenthicDruid,
  tauntingSliver,
  teferiTemporalArchmage,
  templeOfEnlightenment,
  templeOfEpiphany,
  templeOfMalady,
  templeOfPlenty,
  templeOfSilence,
  templeOfTriumph,
  templeOfTheFalseGod,
  temptWithVengeance,
  temurBattleRage,
  terramorphicExpanse,
  tesharAncestorsApostle,
  tetsukoUmezawaFugitive,
  teyoGeometricTactician,
  teysaKarlov,
  theBindingOfTheTitans,
  theChainVeil,
  theEldestReborn,
  theGreatHenge,
  theImmortalSun,
  theMendingOfDominaria,
  thePrismaticPiper,
  theScarabGod,
  theUrDragon,
  theWanderer,
  thornOfTheBlackRose,
  thoughtVessel,
  thrabenInspector,
  thranDynamo,
  threeVisits,
  thrivingBluff,
  thrivingGrove,
  thrivingHeath,
  thrivingIsle,
  thrivingMoor,
  thrummingbird,
  thryxTheSuddenStorm,
  titanOfLittjara,
  titansPresence,
  tombOfTheSpiritDragon,
  toothAndNail,
  torrentialGearhulk,
  toxicDeluge,
  tragicSlip,
  trainingCenter,
  transmogrifyingWand,
  treasureNabber,
  tromokratis,
  tuskguardCaptain,
  tuyaBearclaw,
  twilightProphet,
  twistedAbomination,
  twoHeadedSliver,
  tyriteSanctum,
  uginsMastery,
  uginTheIneffable,
  ulamogsCrusher,
  ulamogTheCeaselessHunger,
  unboundedPotential,
  unclaimedTerritory,
  undergrowthStadium,
  unstableObelisk,
  urzasMine,
  urzasPowerPlant,
  urzasRuinousBlast,
  urzasTower,
  urzaLordHighArtificer,
  valdukKeeperOfTheFlame,
  vandalblast,
  vanquishersBanner,
  vaultOfChampions,
  venomSliver,
  verdantConfluence,
  verdelothTheAncient,
  verduranEnchantress,
  vialOfDragonfire,
  victimize,
  vindictiveLich,
  vizierOfTumblingSands,
  vronosMaskedInquisitor,
  vulshokBattlegear,
  wakeTheDead,
  wakeningSunsAvatar,
  wallOfDenial,
  wanderersStrike,
  warRoom,
  warpingWail,
  wastes,
  wayfarersBauble,
  waywardSwordtooth,
  whirlerRogue,
  whisperBloodLiturgist,
  wildwoodScourge,
  windcallerAven,
  windfall,
  windriderWizard,
  wingedSliver,
  witchsCauldron,
  witchingWell,
  wornPowerstone,
  wrathOfGod,
  wretchedConfluence,
  xantchaSleeperAgent,
  yahenniUndyingPartisan,
  yargleGluttonOfUrborg,
  yedoraGraveGardener,
  yennettCrypticSovereign,
  yisanTheWandererBard,
  yurikoTheTigersShadow,
  zacamaPrimalCalamity,
  zadaHedronGrinder,
  zahidDjinnOfTheLamp,
  zetalpaPrimalDawn,
  zhulodokVoidGorger,
  zilorthaStrengthIncarnate
]

end Mtg.Engine.Catalog
