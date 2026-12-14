import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Aetherdrift
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Foundations catalog

Oracle characteristics for every unique playable card in
*Magic: The Gathering Foundations* (FDN). Each new card is defined by its
official Gatherer Oracle text, and every rules line is modeled: no card keeps a
line as printed text. Reprints already defined in earlier catalog modules are
reused directly.

Source: Gatherer set `FDN` (https://gatherer.wizards.com/sets/FDN; 771 English
entries deduplicating to 517 unique playable Oracle cards: 153 reprints and 364
new cards). When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def abyssalHarvester : CardDef :=
  fromOracle [
    "Abyssal Harvester",
    "{1}{B}{B}",
    "Creature — Demon Warlock",
    "3/2",
    "{T}: Exile target creature card from a graveyard that was put there this turn. Create a token that's a copy of it, except it's a Nightmare in addition to its other types. Then exile all other Nightmare tokens you control."
  ]

def adamantWill : CardDef :=
  fromOracle [
    "Adamant Will",
    "{1}{W}",
    "Instant",
    "Target creature gets +2/+2 and gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def adaptiveAutomaton : CardDef :=
  fromOracle [
    "Adaptive Automaton",
    "{3}",
    "Artifact Creature — Construct",
    "2/2",
    "As this creature enters, choose a creature type.",
    "This creature is the chosen type in addition to its other types.",
    "Other creatures you control of the chosen type get +1/+1."
  ]

def adventuringGear : CardDef :=
  fromOracle [
    "Adventuring Gear",
    "{1}",
    "Artifact — Equipment",
    "Landfall — Whenever a land you control enters, equipped creature gets +2/+2 until end of turn.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def aegisTurtle : CardDef :=
  fromOracle [
    "Aegis Turtle",
    "{U}",
    "Creature — Turtle",
    "0/5"
  ]

def aetherize : CardDef :=
  fromOracle [
    "Aetherize",
    "{3}{U}",
    "Instant",
    "Return all attacking creatures to their owner's hand."
  ]

def affectionateIndrik : CardDef :=
  fromOracle [
    "Affectionate Indrik",
    "{5}{G}",
    "Creature — Beast",
    "4/4",
    "When this creature enters, you may have it fight target creature you don't control. (Each deals damage equal to its power to the other.)"
  ]

def aggressiveMammoth : CardDef :=
  fromOracle [
    "Aggressive Mammoth",
    "{3}{G}{G}{G}",
    "Creature — Elephant",
    "8/8",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "Other creatures you control have trample."
  ]

def ajaniCallerOfThePride : CardDef :=
  fromOracle [
    "Ajani, Caller of the Pride",
    "{1}{W}{W}",
    "Legendary Planeswalker — Ajani",
    "Loyalty: 4",
    "+1: Put a +1/+1 counter on up to one target creature.",
    "−3: Target creature gains flying and double strike until end of turn.",
    "−8: Create X 2/2 white Cat creature tokens, where X is your life total."
  ]

def aleshaWhoLaughsAtFate : CardDef :=
  fromOracle [
    "Alesha, Who Laughs at Fate",
    "{1}{B}{R}",
    "Legendary Creature — Human Warrior",
    "2/2",
    "First strike",
    "Whenever Alesha attacks, put a +1/+1 counter on it.",
    "Raid — At the beginning of your end step, if you attacked this turn, return target creature card with mana value less than or equal to Alesha's power from your graveyard to the battlefield."
  ]

def ambushWolf : CardDef :=
  fromOracle [
    "Ambush Wolf",
    "{2}{G}",
    "Creature — Wolf",
    "4/2",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "When this creature enters, exile up to one target card from a graveyard."
  ]

def ancestorDragon : CardDef :=
  fromOracle [
    "Ancestor Dragon",
    "{4}{W}{W}",
    "Creature — Dragon",
    "5/6",
    "Flying",
    "Whenever one or more creatures you control attack, you gain 1 life for each attacking creature."
  ]

def angelOfFinality : CardDef :=
  fromOracle [
    "Angel of Finality",
    "{3}{W}",
    "Creature — Angel",
    "3/4",
    "Flying",
    "When this creature enters, exile target player's graveyard."
  ]

def apothecaryStomper : CardDef :=
  fromOracle [
    "Apothecary Stomper",
    "{4}{G}{G}",
    "Creature — Elephant",
    "4/4",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "When this creature enters, choose one —",
    "• Put two +1/+1 counters on target creature you control.",
    "• You gain 4 life."
  ]

def arahboTheFirstFang : CardDef :=
  fromOracle [
    "Arahbo, the First Fang",
    "{2}{W}",
    "Legendary Creature — Cat Avatar",
    "2/2",
    "Other Cats you control get +1/+1.",
    "Whenever Arahbo or another nontoken Cat you control enters, create a 1/1 white Cat creature token."
  ]

def arbiterOfWoe : CardDef :=
  fromOracle [
    "Arbiter of Woe",
    "{4}{B}{B}",
    "Creature — Demon",
    "5/4",
    "As an additional cost to cast this spell, sacrifice a creature.",
    "Flying",
    "When this creature enters, each opponent discards a card and loses 2 life. You draw a card and gain 2 life."
  ]

def arcaneEpiphany : CardDef :=
  fromOracle [
    "Arcane Epiphany",
    "{3}{U}{U}",
    "Instant",
    "This spell costs {1} less to cast if you control a Wizard.",
    "Draw three cards."
  ]

def arcanisTheOmnipotent : CardDef :=
  fromOracle [
    "Arcanis the Omnipotent",
    "{3}{U}{U}{U}",
    "Legendary Creature — Wizard",
    "3/4",
    "{T}: Draw three cards.",
    "{2}{U}{U}: Return Arcanis to its owner's hand."
  ]

def archmageOfRunes : CardDef :=
  fromOracle [
    "Archmage of Runes",
    "{3}{U}{U}",
    "Creature — Giant Wizard",
    "3/6",
    "Instant and sorcery spells you cast cost {1} less to cast.",
    "Whenever you cast an instant or sorcery spell, draw a card."
  ]

def archwayAngel : CardDef :=
  fromOracle [
    "Archway Angel",
    "{5}{W}",
    "Creature — Angel",
    "3/4",
    "Flying",
    "When this creature enters, you gain 2 life for each Gate you control."
  ]

def armasaurGuide : CardDef :=
  fromOracle [
    "Armasaur Guide",
    "{4}{W}",
    "Creature — Dinosaur",
    "4/4",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "Whenever you attack with three or more creatures, put a +1/+1 counter on target creature you control."
  ]

def ashrootAnimist : CardDef :=
  fromOracle [
    "Ashroot Animist",
    "{2}{R}{G}",
    "Creature — Lizard Druid",
    "4/4",
    "Trample",
    "Whenever this creature attacks, another target creature you control gains trample and gets +X/+X until end of turn, where X is this creature's power."
  ]

def axgardCavalry : CardDef :=
  fromOracle [
    "Axgard Cavalry",
    "{1}{R}",
    "Creature — Dwarf Berserker",
    "2/2",
    "{T}: Target creature gains haste until end of turn. (It can attack and {T} this turn.)"
  ]

def ayliEternalPilgrim : CardDef :=
  fromOracle [
    "Ayli, Eternal Pilgrim",
    "{W}{B}",
    "Legendary Creature — Kor Cleric",
    "2/3",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "{1}, Sacrifice another creature: You gain life equal to the sacrificed creature's toughness.",
    "{1}{W}{B}, Sacrifice another creature: Exile target nonland permanent. Activate only if you have at least 10 life more than your starting life total."
  ]

def azoriusGuildgate : CardDef :=
  fromOracle [
    "Azorius Guildgate",
    "Land — Gate",
    "This land enters tapped.",
    "{T}: Add {W} or {U}."
  ]

def bakeIntoAPie : CardDef :=
  fromOracle [
    "Bake into a Pie",
    "{2}{B}{B}",
    "Instant",
    "Destroy target creature. Create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def ballLightning : CardDef :=
  fromOracle [
    "Ball Lightning",
    "{R}{R}{R}",
    "Creature — Elemental",
    "6/1",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)",
    "At the beginning of the end step, sacrifice this creature."
  ]

def ballyrushBanneret : CardDef :=
  fromOracle [
    "Ballyrush Banneret",
    "{1}{W}",
    "Creature — Kithkin Soldier",
    "2/1",
    "Kithkin spells and Soldier spells you cast cost {1} less to cast."
  ]

def balmorBattlemageCaptain : CardDef :=
  fromOracle [
    "Balmor, Battlemage Captain",
    "{U}{R}",
    "Legendary Creature — Bird Wizard",
    "1/3",
    "Flying",
    "Whenever you cast an instant or sorcery spell, creatures you control get +1/+0 and gain trample until end of turn."
  ]

def bannerOfKinship : CardDef :=
  fromOracle [
    "Banner of Kinship",
    "{5}",
    "Artifact",
    "As this artifact enters, choose a creature type. This artifact enters with a fellowship counter on it for each creature you control of the chosen type.",
    "Creatures you control of the chosen type get +1/+1 for each fellowship counter on this artifact."
  ]

def basiliskCollar : CardDef :=
  fromOracle [
    "Basilisk Collar",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature has deathtouch and lifelink. (Any amount of damage it deals to a creature is enough to destroy it. Damage dealt by this creature also causes you to gain that much life.)",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def battlesongBerserker : CardDef :=
  fromOracle [
    "Battlesong Berserker",
    "{3}{R}",
    "Creature — Human Berserker",
    "3/4",
    "Whenever you attack, target creature you control gets +1/+0 and gains menace until end of turn. (It can't be blocked except by two or more creatures.)"
  ]

def bearCub : CardDef :=
  fromOracle [
    "Bear Cub",
    "{1}{G}",
    "Creature — Bear",
    "2/2"
  ]

def beastKinRanger : CardDef :=
  fromOracle [
    "Beast-Kin Ranger",
    "{2}{G}",
    "Creature — Elf Ranger",
    "3/3",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "Whenever another creature you control enters, this creature gets +1/+0 until end of turn."
  ]

def bigfinBouncer : CardDef :=
  fromOracle [
    "Bigfin Bouncer",
    "{3}{U}",
    "Creature — Shark Pirate",
    "3/2",
    "When this creature enters, return target creature an opponent controls to its owner's hand."
  ]

def billowingShriekmass : CardDef :=
  fromOracle [
    "Billowing Shriekmass",
    "{3}{B}",
    "Creature — Spirit",
    "2/3",
    "Flying",
    "When this creature enters, mill three cards. (Put the top three cards of your library into your graveyard.)",
    "Threshold — This creature gets +2/+1 as long as there are seven or more cards in your graveyard."
  ]

def blanchwoodArmor : CardDef :=
  fromOracle [
    "Blanchwood Armor",
    "{2}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 for each Forest you control."
  ]

def blasphemousEdict : CardDef :=
  fromOracle [
    "Blasphemous Edict",
    "{3}{B}{B}",
    "Sorcery",
    "You may pay {B} rather than pay this spell's mana cost if there are thirteen or more creatures on the battlefield.",
    "Each player sacrifices thirteen creatures of their choice."
  ]

def bloodthirstyConqueror : CardDef :=
  fromOracle [
    "Bloodthirsty Conqueror",
    "{3}{B}{B}",
    "Creature — Vampire Knight",
    "5/5",
    "Flying, deathtouch",
    "Whenever an opponent loses life, you gain that much life. (Damage causes loss of life.)"
  ]

def boltwave : CardDef :=
  fromOracle [
    "Boltwave",
    "{R}",
    "Sorcery",
    "Boltwave deals 3 damage to each opponent."
  ]

def borosCharm : CardDef :=
  fromOracle [
    "Boros Charm",
    "{R}{W}",
    "Instant",
    "Choose one —",
    "• Boros Charm deals 4 damage to target player or planeswalker.",
    "• Permanents you control gain indestructible until end of turn.",
    "• Target creature gains double strike until end of turn."
  ]

def borosGuildgate : CardDef :=
  fromOracle [
    "Boros Guildgate",
    "Land — Gate",
    "This land enters tapped.",
    "{T}: Add {R} or {W}."
  ]

def brasssBounty : CardDef :=
  fromOracle [
    "Brass's Bounty",
    "{6}{R}",
    "Sorcery",
    "For each land you control, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def brazenScourge : CardDef :=
  fromOracle [
    "Brazen Scourge",
    "{1}{R}{R}",
    "Creature — Gremlin",
    "3/3",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)"
  ]

def burglarRat : CardDef :=
  fromOracle [
    "Burglar Rat",
    "{1}{B}",
    "Creature — Rat",
    "1/1",
    "When this creature enters, each opponent discards a card."
  ]

def burnishedHart : CardDef :=
  fromOracle [
    "Burnished Hart",
    "{3}",
    "Artifact Creature — Elk",
    "2/2",
    "{3}, Sacrifice this creature: Search your library for up to two basic land cards, put them onto the battlefield tapped, then shuffle."
  ]

def burrogBefuddler : CardDef :=
  fromOracle [
    "Burrog Befuddler",
    "{1}{U}",
    "Creature — Frog Wizard",
    "2/1",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "When this creature enters, target creature an opponent controls gets -1/-0 until end of turn."
  ]

def cacklingProwler : CardDef :=
  fromOracle [
    "Cackling Prowler",
    "{3}{G}",
    "Creature — Hyena Rogue",
    "4/3",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "Morbid — At the beginning of your end step, if a creature died this turn, put a +1/+1 counter on this creature."
  ]

def campusGuide : CardDef :=
  fromOracle [
    "Campus Guide",
    "{2}",
    "Artifact Creature — Golem",
    "2/1",
    "When this creature enters, you may search your library for a basic land card, reveal it, then shuffle and put that card on top."
  ]

def cancel : CardDef :=
  fromOracle [
    "Cancel",
    "{1}{U}{U}",
    "Instant",
    "Counter target spell."
  ]

def catCollector : CardDef :=
  fromOracle [
    "Cat Collector",
    "{2}{W}",
    "Creature — Human Citizen",
    "3/2",
    "When this creature enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Whenever you gain life for the first time during each of your turns, create a 1/1 white Cat creature token."
  ]

def celestialArmor : CardDef :=
  fromOracle [
    "Celestial Armor",
    "{2}{W}",
    "Artifact — Equipment",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "When this Equipment enters, attach it to target creature you control. That creature gains hexproof and indestructible until end of turn.",
    "Equipped creature gets +2/+0 and has flying.",
    "Equip {3}{W} ({3}{W}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def cemeteryRecruitment : CardDef :=
  fromOracle [
    "Cemetery Recruitment",
    "{1}{B}",
    "Sorcery",
    "Return target creature card from your graveyard to your hand. If it's a Zombie card, draw a card."
  ]

def cephalidInkmage : CardDef :=
  fromOracle [
    "Cephalid Inkmage",
    "{2}{U}",
    "Creature — Octopus Wizard",
    "2/2",
    "When this creature enters, surveil 3. (Look at the top three cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "Threshold — This creature can't be blocked as long as there are seven or more cards in your graveyard."
  ]

def chandraFlameshaper : CardDef :=
  fromOracle [
    "Chandra, Flameshaper",
    "{5}{R}{R}",
    "Legendary Planeswalker — Chandra",
    "Loyalty: 6",
    "+2: Add {R}{R}{R}. Exile the top three cards of your library. Choose one. You may play that card this turn.",
    "+1: Create a token that's a copy of target creature you control, except it has haste and \"At the beginning of the end step, sacrifice this token.\"",
    "−4: Chandra deals 8 damage divided as you choose among any number of target creatures and/or planeswalkers."
  ]

def charmingPrince : CardDef :=
  fromOracle [
    "Charming Prince",
    "{1}{W}",
    "Creature — Human Noble",
    "2/2",
    "When this creature enters, choose one —",
    "• Scry 2.",
    "• You gain 3 life.",
    "• Exile another target creature you own. Return it to the battlefield under your control at the beginning of the next end step."
  ]

def chartACourse : CardDef :=
  fromOracle [
    "Chart a Course",
    "{1}{U}",
    "Sorcery",
    "Draw two cards. Then discard a card unless you attacked this turn."
  ]

def circuitousRoute : CardDef :=
  fromOracle [
    "Circuitous Route",
    "{3}{G}",
    "Sorcery",
    "Search your library for up to two basic land cards and/or Gate cards, put them onto the battlefield tapped, then shuffle."
  ]

def clawsOut : CardDef :=
  fromOracle [
    "Claws Out",
    "{3}{W}{W}",
    "Instant",
    "Affinity for Cats (This spell costs {1} less to cast for each Cat you control.)",
    "Creatures you control get +2/+2 until end of turn."
  ]

def clinquantSkymage : CardDef :=
  fromOracle [
    "Clinquant Skymage",
    "{3}{U}",
    "Creature — Bird Wizard",
    "1/1",
    "Flying",
    "Whenever you draw a card, put a +1/+1 counter on this creature."
  ]

def cloudblazer : CardDef :=
  fromOracle [
    "Cloudblazer",
    "{3}{W}{U}",
    "Creature — Human Scout",
    "2/2",
    "Flying",
    "When this creature enters, you gain 2 life and draw two cards."
  ]

def confiscate : CardDef :=
  fromOracle [
    "Confiscate",
    "{4}{U}{U}",
    "Enchantment — Aura",
    "Enchant permanent",
    "You control enchanted permanent."
  ]

def corsairCaptain : CardDef :=
  fromOracle [
    "Corsair Captain",
    "{2}{U}",
    "Creature — Human Pirate",
    "2/2",
    "When this creature enters, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Other Pirates you control get +1/+1."
  ]

def courageousGoblin : CardDef :=
  fromOracle [
    "Courageous Goblin",
    "{1}{R}",
    "Creature — Goblin",
    "2/2",
    "Whenever this creature attacks while you control a creature with power 4 or greater, this creature gets +1/+0 and gains menace until end of turn. (It can't be blocked except by two or more creatures.)"
  ]

def cracklingCyclops : CardDef :=
  fromOracle [
    "Crackling Cyclops",
    "{2}{R}",
    "Creature — Cyclops Wizard",
    "0/4",
    "Whenever you cast a noncreature spell, this creature gets +3/+0 until end of turn."
  ]

def crashThrough : CardDef :=
  fromOracle [
    "Crash Through",
    "{R}",
    "Sorcery",
    "Creatures you control gain trample until end of turn. (Each of those creatures can deal excess combat damage to the player or planeswalker it's attacking.)",
    "Draw a card."
  ]

def crawlingBarrens : CardDef :=
  fromOracle [
    "Crawling Barrens",
    "Land",
    "{T}: Add {C}.",
    "{4}: Put two +1/+1 counters on this land. Then you may have it become a 0/0 Elemental creature until end of turn. It's still a land."
  ]

def crowOfDarkTidings : CardDef :=
  fromOracle [
    "Crow of Dark Tidings",
    "{2}{B}",
    "Creature — Zombie Bird",
    "2/1",
    "Flying",
    "When this creature enters or dies, mill two cards. (Put the top two cards of your library into your graveyard.)"
  ]

def cryptFeaster : CardDef :=
  fromOracle [
    "Crypt Feaster",
    "{3}{B}",
    "Creature — Zombie",
    "3/4",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Threshold — Whenever this creature attacks, if there are seven or more cards in your graveyard, this creature gets +2/+0 until end of turn."
  ]

def crypticCaves : CardDef :=
  fromOracle [
    "Cryptic Caves",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}, Sacrifice this land: Draw a card. Activate only if you control five or more lands."
  ]

def crystalBarricade : CardDef :=
  fromOracle [
    "Crystal Barricade",
    "{1}{W}",
    "Artifact Creature — Wall",
    "0/4",
    "Defender (This creature can't attack.)",
    "You have hexproof. (You can't be the target of spells or abilities your opponents control.)",
    "Prevent all noncombat damage that would be dealt to other creatures you control."
  ]

def curatorOfDestinies : CardDef :=
  fromOracle [
    "Curator of Destinies",
    "{4}{U}{U}",
    "Creature — Sphinx",
    "5/5",
    "This spell can't be countered.",
    "Flying",
    "When this creature enters, look at the top five cards of your library and separate them into a face-down pile and a face-up pile. An opponent chooses one of those piles. Put that pile into your hand and the other into your graveyard."
  ]

def darksteelColossus : CardDef :=
  fromOracle [
    "Darksteel Colossus",
    "{11}",
    "Artifact Creature — Golem",
    "11/11",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "Indestructible (Damage and effects that say \"destroy\" don't destroy this creature.)",
    "If Darksteel Colossus would be put into a graveyard from anywhere, reveal Darksteel Colossus and shuffle it into its owner's library instead."
  ]

def dauntlessVeteran : CardDef :=
  fromOracle [
    "Dauntless Veteran",
    "{1}{W}{W}",
    "Creature — Human Soldier",
    "2/2",
    "Whenever this creature attacks, creatures you control get +1/+1 until end of turn."
  ]

def dayOfJudgment : CardDef :=
  fromOracle [
    "Day of Judgment",
    "{2}{W}{W}",
    "Sorcery",
    "Destroy all creatures."
  ]

def dazzlingAngel : CardDef :=
  fromOracle [
    "Dazzling Angel",
    "{2}{W}",
    "Creature — Angel",
    "2/3",
    "Flying",
    "Whenever another creature you control enters, you gain 1 life."
  ]

def deadlyPlot : CardDef :=
  fromOracle [
    "Deadly Plot",
    "{3}{B}",
    "Instant",
    "Choose one —",
    "• Destroy target creature or planeswalker.",
    "• Return target Zombie creature card from your graveyard to the battlefield tapped."
  ]

def deathBaron : CardDef :=
  fromOracle [
    "Death Baron",
    "{1}{B}{B}",
    "Creature — Zombie Wizard",
    "2/2",
    "Skeletons you control and other Zombies you control get +1/+1 and have deathtouch. (Any amount of damage they deal to a creature is enough to destroy it.)"
  ]

def deathmark : CardDef :=
  fromOracle [
    "Deathmark",
    "{B}",
    "Sorcery",
    "Destroy target green or white creature."
  ]

def demonicPact : CardDef :=
  fromOracle [
    "Demonic Pact",
    "{2}{B}{B}",
    "Enchantment",
    "At the beginning of your upkeep, choose one that hasn't been chosen —",
    "• This enchantment deals 4 damage to any target and you gain 4 life.",
    "• Target opponent discards two cards.",
    "• Draw two cards.",
    "• You lose the game."
  ]

def desecrationDemon : CardDef :=
  fromOracle [
    "Desecration Demon",
    "{2}{B}{B}",
    "Creature — Demon",
    "6/6",
    "Flying",
    "At the beginning of each combat, any opponent may sacrifice a creature of their choice. If a player does, tap this creature and put a +1/+1 counter on it."
  ]

def devoutDecree : CardDef :=
  fromOracle [
    "Devout Decree",
    "{1}{W}",
    "Sorcery",
    "Exile target creature or planeswalker that's black or red. Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def diamondMare : CardDef :=
  fromOracle [
    "Diamond Mare",
    "{2}",
    "Artifact Creature — Horse",
    "1/3",
    "As this creature enters, choose a color.",
    "Whenever you cast a spell of the chosen color, you gain 1 life."
  ]

def dictateOfKruphix : CardDef :=
  fromOracle [
    "Dictate of Kruphix",
    "{1}{U}{U}",
    "Enchantment",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "At the beginning of each player's draw step, that player draws an additional card."
  ]

def dimirGuildgate : CardDef :=
  fromOracle [
    "Dimir Guildgate",
    "Land — Gate",
    "This land enters tapped.",
    "{T}: Add {U} or {B}."
  ]

def diregrafGhoul : CardDef :=
  fromOracle [
    "Diregraf Ghoul",
    "{B}",
    "Creature — Zombie",
    "2/2",
    "This creature enters tapped."
  ]

def disenchant : CardDef :=
  fromOracle [
    "Disenchant",
    "{1}{W}",
    "Instant",
    "Destroy target artifact or enchantment."
  ]

def diveDown : CardDef :=
  fromOracle [
    "Dive Down",
    "{U}",
    "Instant",
    "Target creature you control gets +0/+3 and gains hexproof until end of turn. (It can't be the target of spells or abilities your opponents control.)"
  ]

def divineResilience : CardDef :=
  fromOracle [
    "Divine Resilience",
    "{W}",
    "Instant",
    "Kicker {2}{W} (You may pay an additional {2}{W} as you cast this spell.)",
    "Target creature you control gains indestructible until end of turn. If this spell was kicked, instead any number of target creatures you control gain indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy them.)"
  ]

def dragonFodder : CardDef :=
  fromOracle [
    "Dragon Fodder",
    "{1}{R}",
    "Sorcery",
    "Create two 1/1 red Goblin creature tokens."
  ]

def dragonMage : CardDef :=
  fromOracle [
    "Dragon Mage",
    "{5}{R}{R}",
    "Creature — Dragon Wizard",
    "5/5",
    "Flying",
    "Whenever this creature deals combat damage to a player, each player discards their hand, then draws seven cards."
  ]

def dragonTrainer : CardDef :=
  fromOracle [
    "Dragon Trainer",
    "{3}{R}{R}",
    "Creature — Human",
    "1/1",
    "When this creature enters, create a 4/4 red Dragon creature token with flying."
  ]

def drakeHatcher : CardDef :=
  fromOracle [
    "Drake Hatcher",
    "{1}{U}",
    "Creature — Human Wizard",
    "1/3",
    "Vigilance, prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "Whenever this creature deals combat damage to a player, put that many incubation counters on it.",
    "Remove three incubation counters from this creature: Create a 2/2 blue Drake creature token with flying."
  ]

def drakusethMawOfFlames : CardDef :=
  fromOracle [
    "Drakuseth, Maw of Flames",
    "{4}{R}{R}{R}",
    "Legendary Creature — Dragon",
    "7/7",
    "Flying",
    "Whenever Drakuseth attacks, Drakuseth deals 4 damage to any target and 3 damage to each of up to two other targets."
  ]

def dreadwingScavenger : CardDef :=
  fromOracle [
    "Dreadwing Scavenger",
    "{1}{U}{B}",
    "Creature — Nightmare Bird",
    "2/2",
    "Flying",
    "Whenever this creature enters or attacks, draw a card, then discard a card.",
    "Threshold — This creature gets +1/+1 and has deathtouch as long as there are seven or more cards in your graveyard."
  ]

def driverOfTheDead : CardDef :=
  fromOracle [
    "Driver of the Dead",
    "{3}{B}",
    "Creature — Vampire",
    "3/2",
    "When this creature dies, return target creature card with mana value 2 or less from your graveyard to the battlefield."
  ]

def drogskolReaver : CardDef :=
  fromOracle [
    "Drogskol Reaver",
    "{5}{W}{U}",
    "Creature — Spirit",
    "3/5",
    "Flying",
    "Double strike (This creature deals both first-strike and regular combat damage.)",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "Whenever you gain life, draw a card."
  ]

def druidOfTheCowl : CardDef :=
  fromOracle [
    "Druid of the Cowl",
    "{1}{G}",
    "Creature — Elf Druid",
    "1/3",
    "{T}: Add {G}."
  ]

def dryadMilitant : CardDef :=
  fromOracle [
    "Dryad Militant",
    "{G/W}",
    "Creature — Dryad Soldier",
    "2/1",
    "({G/W} can be paid with either {G} or {W}.)",
    "If an instant or sorcery card would be put into a graveyard from anywhere, exile it instead."
  ]

def dwynenGiltLeafDaen : CardDef :=
  fromOracle [
    "Dwynen, Gilt-Leaf Daen",
    "{2}{G}{G}",
    "Legendary Creature — Elf Warrior",
    "3/4",
    "Reach (This creature can block creatures with flying.)",
    "Other Elf creatures you control get +1/+1.",
    "Whenever Dwynen attacks, you gain 1 life for each attacking Elf you control."
  ]

def eagerTrufflesnout : CardDef :=
  fromOracle [
    "Eager Trufflesnout",
    "{2}{G}",
    "Creature — Boar",
    "4/2",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "Whenever this creature deals combat damage to a player, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def eatenByPiranhas : CardDef :=
  fromOracle [
    "Eaten by Piranhas",
    "{1}{U}",
    "Enchantment — Aura",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Enchant creature",
    "Enchanted creature loses all abilities and is a black Skeleton creature with base power and toughness 1/1. (It loses all other colors, card types, and creature types.)"
  ]

def electroduplicate : CardDef :=
  fromOracle [
    "Electroduplicate",
    "{2}{R}",
    "Sorcery",
    "Create a token that's a copy of target creature you control, except it has haste and \"At the beginning of the end step, sacrifice this token.\"",
    "Flashback {2}{R}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def elementalistAdept : CardDef :=
  fromOracle [
    "Elementalist Adept",
    "{1}{U}",
    "Creature — Human Wizard",
    "2/1",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)"
  ]

def elendaSaintOfDusk : CardDef :=
  fromOracle [
    "Elenda, Saint of Dusk",
    "{2}{W}{B}",
    "Legendary Creature — Vampire Knight",
    "4/4",
    "Lifelink, hexproof from instants",
    "As long as your life total is greater than your starting life total, Elenda gets +1/+1 and has menace. Elenda gets an additional +5/+5 as long as your life total is at least 10 greater than your starting life total."
  ]

def elfswornGiant : CardDef :=
  fromOracle [
    "Elfsworn Giant",
    "{3}{G}{G}",
    "Creature — Giant",
    "5/3",
    "Reach (This creature can block creatures with flying.)",
    "Landfall — Whenever a land you control enters, create a 1/1 green Elf Warrior creature token."
  ]

def elspethsSmite : CardDef :=
  fromOracle [
    "Elspeth's Smite",
    "{W}",
    "Instant",
    "Elspeth's Smite deals 3 damage to target attacking or blocking creature. If that creature would die this turn, exile it instead."
  ]

def elvishRegrower : CardDef :=
  fromOracle [
    "Elvish Regrower",
    "{2}{G}{G}",
    "Creature — Elf Druid",
    "4/3",
    "When this creature enters, return target permanent card from your graveyard to your hand."
  ]

def empyreanEagle : CardDef :=
  fromOracle [
    "Empyrean Eagle",
    "{1}{W}{U}",
    "Creature — Bird Spirit",
    "2/3",
    "Flying",
    "Other creatures you control with flying get +1/+1."
  ]

def enigmaDrake : CardDef :=
  fromOracle [
    "Enigma Drake",
    "{1}{U}{R}",
    "Creature — Drake",
    "*/4",
    "Flying",
    "Enigma Drake's power is equal to the number of instant and sorcery cards in your graveyard."
  ]

def eruditeWizard : CardDef :=
  fromOracle [
    "Erudite Wizard",
    "{2}{U}",
    "Creature — Human Wizard",
    "2/3",
    "Whenever you draw your second card each turn, put a +1/+1 counter on this creature."
  ]

def etaliPrimalStorm : CardDef :=
  fromOracle [
    "Etali, Primal Storm",
    "{4}{R}{R}",
    "Legendary Creature — Elder Dinosaur",
    "6/6",
    "Whenever Etali attacks, exile the top card of each player's library, then you may cast any number of spells from among those cards without paying their mana costs."
  ]

def exemplarOfLight : CardDef :=
  fromOracle [
    "Exemplar of Light",
    "{2}{W}{W}",
    "Creature — Angel",
    "3/3",
    "Flying",
    "Whenever you gain life, put a +1/+1 counter on this creature.",
    "Whenever you put one or more +1/+1 counters on this creature, draw a card. This ability triggers only once each turn."
  ]

def expeditionMap : CardDef :=
  fromOracle [
    "Expedition Map",
    "{1}",
    "Artifact",
    "{2}, {T}, Sacrifice this artifact: Search your library for a land card, reveal it, put it into your hand, then shuffle."
  ]

def extravagantReplication : CardDef :=
  fromOracle [
    "Extravagant Replication",
    "{4}{U}{U}",
    "Enchantment",
    "At the beginning of your upkeep, create a token that's a copy of another target nonland permanent you control."
  ]

def faebloomTrick : CardDef :=
  fromOracle [
    "Faebloom Trick",
    "{2}{U}",
    "Instant",
    "Create two 1/1 blue Faerie creature tokens with flying. When you do, tap target creature an opponent controls."
  ]

def feldonsCane : CardDef :=
  fromOracle [
    "Feldon's Cane",
    "{1}",
    "Artifact",
    "{T}, Exile this artifact: Shuffle your graveyard into your library."
  ]

def felidarCub : CardDef :=
  fromOracle [
    "Felidar Cub",
    "{1}{W}",
    "Creature — Cat Beast",
    "2/2",
    "Sacrifice this creature: Destroy target enchantment."
  ]

def felidarRetreat : CardDef :=
  fromOracle [
    "Felidar Retreat",
    "{3}{W}",
    "Enchantment",
    "Landfall — Whenever a land you control enters, choose one —",
    "• Create a 2/2 white Cat Beast creature token.",
    "• Put a +1/+1 counter on each creature you control. Those creatures gain vigilance until end of turn."
  ]

def felidarSavior : CardDef :=
  fromOracle [
    "Felidar Savior",
    "{3}{W}",
    "Creature — Cat Beast",
    "2/3",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "When this creature enters, put a +1/+1 counter on each of up to two other target creatures you control."
  ]

def fellingBlow : CardDef :=
  fromOracle [
    "Felling Blow",
    "{2}{G}",
    "Sorcery",
    "Put a +1/+1 counter on target creature you control. Then that creature deals damage equal to its power to target creature an opponent controls."
  ]

def fiendishPanda : CardDef :=
  fromOracle [
    "Fiendish Panda",
    "{2}{W}{B}",
    "Creature — Bear Demon",
    "3/2",
    "Whenever you gain life, put a +1/+1 counter on this creature.",
    "When this creature dies, return another target non-Bear creature card with mana value less than or equal to this creature's power from your graveyard to the battlefield."
  ]

def fierceEmpath : CardDef :=
  fromOracle [
    "Fierce Empath",
    "{2}{G}",
    "Creature — Elf",
    "1/1",
    "When this creature enters, you may search your library for a creature card with mana value 6 or greater, reveal it, put it into your hand, then shuffle."
  ]

def fieryAnnihilation : CardDef :=
  fromOracle [
    "Fiery Annihilation",
    "{2}{R}",
    "Instant",
    "Fiery Annihilation deals 5 damage to target creature. Exile up to one target Equipment attached to that creature. If that creature would die this turn, exile it instead."
  ]

def finaleOfRevelation : CardDef :=
  fromOracle [
    "Finale of Revelation",
    "{X}{U}{U}",
    "Sorcery",
    "Draw X cards. If X is 10 or more, instead shuffle your graveyard into your library, draw X cards, untap up to five lands, and you have no maximum hand size for the rest of the game.",
    "Exile Finale of Revelation."
  ]

def fireElemental : CardDef :=
  fromOracle [
    "Fire Elemental",
    "{3}{R}{R}",
    "Creature — Elemental",
    "5/4"
  ]

def fishingPole : CardDef :=
  fromOracle [
    "Fishing Pole",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature has \"{1}, {T}, Tap Fishing Pole: Put a bait counter on Fishing Pole.\"",
    "Whenever equipped creature becomes untapped, remove a bait counter from this Equipment. If you do, create a 1/1 blue Fish creature token.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def flamewakePhoenix : CardDef :=
  fromOracle [
    "Flamewake Phoenix",
    "{1}{R}{R}",
    "Creature — Phoenix",
    "2/2",
    "Flying, haste",
    "This creature attacks each combat if able.",
    "Ferocious — At the beginning of combat on your turn, if you control a creature with power 4 or greater, you may pay {R}. If you do, return this card from your graveyard to the battlefield."
  ]

def flashfreeze : CardDef :=
  fromOracle [
    "Flashfreeze",
    "{1}{U}",
    "Instant",
    "Counter target red or green spell."
  ]

def fleetingDistraction : CardDef :=
  fromOracle [
    "Fleeting Distraction",
    "{U}",
    "Instant",
    "Target creature gets -1/-0 until end of turn.",
    "Draw a card."
  ]

def fleetingFlight : CardDef :=
  fromOracle [
    "Fleeting Flight",
    "{W}",
    "Instant",
    "Put a +1/+1 counter on target creature. It gains flying until end of turn. Prevent all combat damage that would be dealt to it this turn."
  ]

def fogBank : CardDef :=
  fromOracle [
    "Fog Bank",
    "{1}{U}",
    "Creature — Wall",
    "0/2",
    "Defender (This creature can't attack.)",
    "Flying",
    "Prevent all combat damage that would be dealt to and dealt by this creature."
  ]

def frenziedGoblin : CardDef :=
  fromOracle [
    "Frenzied Goblin",
    "{R}",
    "Creature — Goblin Berserker",
    "1/1",
    "Whenever this creature attacks, you may pay {R}. If you do, target creature can't block this turn."
  ]

def garnaBloodfistOfKeld : CardDef :=
  fromOracle [
    "Garna, Bloodfist of Keld",
    "{1}{B}{R}{R}",
    "Legendary Creature — Human Berserker",
    "4/3",
    "Whenever another creature you control dies, draw a card if it was attacking. Otherwise, Garna deals 1 damage to each opponent."
  ]

def gateColossus : CardDef :=
  fromOracle [
    "Gate Colossus",
    "{8}",
    "Artifact Creature — Construct",
    "8/8",
    "Affinity for Gates (This spell costs {1} less to cast for each Gate you control.)",
    "This creature can't be blocked by creatures with power 2 or less.",
    "Whenever a Gate you control enters, you may put this card from your graveyard on top of your library."
  ]

def gatekeeperOfMalakir : CardDef :=
  fromOracle [
    "Gatekeeper of Malakir",
    "{B}{B}",
    "Creature — Vampire Warrior",
    "2/2",
    "Kicker {B} (You may pay an additional {B} as you cast this spell.)",
    "When this creature enters, if it was kicked, target player sacrifices a creature of their choice."
  ]

def gatewaySneak : CardDef :=
  fromOracle [
    "Gateway Sneak",
    "{2}{U}",
    "Creature — Vedalken Rogue",
    "1/3",
    "Whenever a Gate you control enters, this creature can't be blocked this turn.",
    "Whenever this creature deals combat damage to a player, draw a card."
  ]

def genesisWave : CardDef :=
  fromOracle [
    "Genesis Wave",
    "{X}{G}{G}{G}",
    "Sorcery",
    "Reveal the top X cards of your library. You may put any number of permanent cards with mana value X or less from among them onto the battlefield. Then put all cards revealed this way that weren't put onto the battlefield into your graveyard."
  ]

def ghituLavarunner : CardDef :=
  fromOracle [
    "Ghitu Lavarunner",
    "{R}",
    "Creature — Human Wizard",
    "1/2",
    "As long as there are two or more instant and/or sorcery cards in your graveyard, this creature gets +1/+0 and has haste. (It can attack and {T} as soon as it comes under your control.)"
  ]

def giantCindermaw : CardDef :=
  fromOracle [
    "Giant Cindermaw",
    "{2}{R}",
    "Creature — Dinosaur Beast",
    "4/3",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "Players can't gain life."
  ]

def gleamingBarrier : CardDef :=
  fromOracle [
    "Gleaming Barrier",
    "{2}",
    "Artifact Creature — Wall",
    "0/4",
    "Defender",
    "When this creature dies, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def gnarlbackRhino : CardDef :=
  fromOracle [
    "Gnarlback Rhino",
    "{2}{G}{G}",
    "Creature — Rhino",
    "4/4",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "Whenever you cast a spell that targets this creature, draw a card."
  ]

def goblinBoarders : CardDef :=
  fromOracle [
    "Goblin Boarders",
    "{2}{R}",
    "Creature — Goblin Pirate",
    "3/2",
    "Raid — This creature enters with a +1/+1 counter on it if you attacked this turn."
  ]

def goblinFirebomb : CardDef :=
  fromOracle [
    "Goblin Firebomb",
    "{1}",
    "Artifact",
    "Flash",
    "{7}, {T}, Sacrifice this artifact: Destroy target permanent."
  ]

def goblinNegotiation : CardDef :=
  fromOracle [
    "Goblin Negotiation",
    "{X}{R}{R}",
    "Sorcery",
    "Goblin Negotiation deals X damage to target creature. Create a number of 1/1 red Goblin creature tokens equal to the amount of excess damage dealt to that creature this way."
  ]

def goblinOriflamme : CardDef :=
  fromOracle [
    "Goblin Oriflamme",
    "{1}{R}",
    "Enchantment",
    "Attacking creatures you control get +1/+0."
  ]

def goldveinPick : CardDef :=
  fromOracle [
    "Goldvein Pick",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1.",
    "Whenever equipped creature deals combat damage to a player, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def golgariGuildgate : CardDef :=
  fromOracle [
    "Golgari Guildgate",
    "Land — Gate",
    "This land enters tapped.",
    "{T}: Add {B} or {G}."
  ]

def goodFortuneUnicorn : CardDef :=
  fromOracle [
    "Good-Fortune Unicorn",
    "{1}{G}{W}",
    "Creature — Unicorn",
    "2/2",
    "Whenever another creature you control enters, put a +1/+1 counter on that creature."
  ]

def gorehornRaider : CardDef :=
  fromOracle [
    "Gorehorn Raider",
    "{4}{R}",
    "Creature — Minotaur Pirate",
    "4/4",
    "Raid — When this creature enters, if you attacked this turn, this creature deals 2 damage to any target."
  ]

def grapplingKraken : CardDef :=
  fromOracle [
    "Grappling Kraken",
    "{4}{U}{U}",
    "Creature — Kraken",
    "5/6",
    "Landfall — Whenever a land you control enters, tap target creature an opponent controls and put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def gratuitousViolence : CardDef :=
  fromOracle [
    "Gratuitous Violence",
    "{2}{R}{R}{R}",
    "Enchantment",
    "If a creature you control would deal damage to a permanent or player, it deals double that damage instead."
  ]

def growFromTheAshes : CardDef :=
  fromOracle [
    "Grow from the Ashes",
    "{2}{G}",
    "Sorcery",
    "Kicker {2} (You may pay an additional {2} as you cast this spell.)",
    "Search your library for a basic land card, put it onto the battlefield, then shuffle. If this spell was kicked, instead search your library for two basic land cards, put them onto the battlefield, then shuffle."
  ]

def gruulGuildgate : CardDef :=
  fromOracle [
    "Gruul Guildgate",
    "Land — Gate",
    "This land enters tapped.",
    "{T}: Add {R} or {G}."
  ]

def guardedHeir : CardDef :=
  fromOracle [
    "Guarded Heir",
    "{5}{W}",
    "Creature — Human Noble",
    "1/1",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "When this creature enters, create two 3/3 white Knight creature tokens."
  ]

def gutlessPlunderer : CardDef :=
  fromOracle [
    "Gutless Plunderer",
    "{2}{B}",
    "Creature — Skeleton Pirate",
    "2/2",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "Raid — When this creature enters, if you attacked this turn, look at the top three cards of your library. You may put one of those cards back on top of your library. Put the rest into your graveyard."
  ]

def halanaAndAlenaPartners : CardDef :=
  fromOracle [
    "Halana and Alena, Partners",
    "{2}{R}{G}",
    "Legendary Creature — Human Ranger",
    "2/3",
    "Reach (This creature can block creatures with flying.)",
    "First strike (This creature deals combat damage before creatures without first strike.)",
    "At the beginning of combat on your turn, put X +1/+1 counters on another target creature you control, where X is Halana and Alena's power. That creature gains haste until end of turn."
  ]

def harbingerOfTheTides : CardDef :=
  fromOracle [
    "Harbinger of the Tides",
    "{U}{U}",
    "Creature — Merfolk Wizard",
    "2/2",
    "You may cast this spell as though it had flash if you pay {2} more to cast it. (You may cast it any time you could cast an instant.)",
    "When this creature enters, you may return target tapped creature an opponent controls to its owner's hand."
  ]

def hareApparent : CardDef :=
  fromOracle [
    "Hare Apparent",
    "{1}{W}",
    "Creature — Rabbit Noble",
    "2/2",
    "When this creature enters, create a number of 1/1 white Rabbit creature tokens equal to the number of other creatures you control named Hare Apparent.",
    "A deck can have any number of cards named Hare Apparent."
  ]

def harmlessOffering : CardDef :=
  fromOracle [
    "Harmless Offering",
    "{2}{R}",
    "Sorcery",
    "Target opponent gains control of target permanent you control."
  ]

def healersHawk : CardDef :=
  fromOracle [
    "Healer's Hawk",
    "{W}",
    "Creature — Bird",
    "1/1",
    "Flying",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)"
  ]

def heartfireImmolator : CardDef :=
  fromOracle [
    "Heartfire Immolator",
    "{1}{R}",
    "Creature — Human Wizard",
    "2/2",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "{R}, Sacrifice this creature: It deals damage equal to its power to target creature or planeswalker."
  ]

def helpfulHunter : CardDef :=
  fromOracle [
    "Helpful Hunter",
    "{1}{W}",
    "Creature — Cat",
    "1/1",
    "When this creature enters, draw a card."
  ]

def heraldOfEternalDawn : CardDef :=
  fromOracle [
    "Herald of Eternal Dawn",
    "{4}{W}{W}{W}",
    "Creature — Angel",
    "6/6",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Flying",
    "You can't lose the game and your opponents can't win the game."
  ]

def heraldOfFaith : CardDef :=
  fromOracle [
    "Herald of Faith",
    "{3}{W}{W}",
    "Creature — Angel",
    "4/3",
    "Flying",
    "Whenever this creature attacks, you gain 2 life."
  ]

def heraldicBanner : CardDef :=
  fromOracle [
    "Heraldic Banner",
    "{3}",
    "Artifact",
    "As this artifact enters, choose a color.",
    "Creatures you control of the chosen color get +1/+0.",
    "{T}: Add one mana of the chosen color."
  ]

def herosDownfall : CardDef :=
  fromOracle [
    "Hero's Downfall",
    "{1}{B}{B}",
    "Instant",
    "Destroy target creature or planeswalker."
  ]

def heroesBane : CardDef :=
  fromOracle [
    "Heroes' Bane",
    "{3}{G}{G}",
    "Creature — Hydra",
    "0/0",
    "This creature enters with four +1/+1 counters on it.",
    "{2}{G}{G}: Put X +1/+1 counters on this creature, where X is its power."
  ]

def heroicReinforcements : CardDef :=
  fromOracle [
    "Heroic Reinforcements",
    "{2}{R}{W}",
    "Sorcery",
    "Create two 1/1 white Soldier creature tokens. Until end of turn, creatures you control get +1/+1 and gain haste. (They can attack and {T} this turn.)"
  ]

def hidetsugusSecondRite : CardDef :=
  fromOracle [
    "Hidetsugu's Second Rite",
    "{3}{R}",
    "Instant",
    "If target player has exactly 10 life, Hidetsugu's Second Rite deals 10 damage to that player."
  ]

def highFaeTrickster : CardDef :=
  fromOracle [
    "High Fae Trickster",
    "{3}{U}",
    "Creature — Faerie Wizard",
    "4/2",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Flying",
    "You may cast spells as though they had flash."
  ]

def highSocietyHunter : CardDef :=
  fromOracle [
    "High-Society Hunter",
    "{3}{B}{B}",
    "Creature — Vampire Noble",
    "5/3",
    "Flying",
    "Whenever this creature attacks, you may sacrifice another creature. If you do, put a +1/+1 counter on this creature.",
    "Whenever another nontoken creature dies, draw a card."
  ]

def highbornVampire : CardDef :=
  fromOracle [
    "Highborn Vampire",
    "{3}{B}",
    "Creature — Vampire Warrior",
    "4/3"
  ]

def hoardingDragon : CardDef :=
  fromOracle [
    "Hoarding Dragon",
    "{3}{R}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying",
    "When this creature enters, you may search your library for an artifact card, exile it, then shuffle.",
    "When this creature dies, you may put the exiled card into its owner's hand."
  ]

def homunculusHorde : CardDef :=
  fromOracle [
    "Homunculus Horde",
    "{3}{U}",
    "Creature — Homunculus",
    "2/2",
    "Whenever you draw your second card each turn, create a token that's a copy of this creature."
  ]

def hungryGhoul : CardDef :=
  fromOracle [
    "Hungry Ghoul",
    "{1}{B}",
    "Creature — Zombie",
    "2/2",
    "{1}, Sacrifice another creature: Put a +1/+1 counter on this creature."
  ]

def icewindElemental : CardDef :=
  fromOracle [
    "Icewind Elemental",
    "{4}{U}",
    "Creature — Elemental",
    "3/4",
    "Flying",
    "When this creature enters, draw a card, then discard a card."
  ]

def immersturmPredator : CardDef :=
  fromOracle [
    "Immersturm Predator",
    "{2}{B}{R}",
    "Creature — Vampire Dragon",
    "3/3",
    "Flying",
    "Whenever this creature becomes tapped, exile up to one target card from a graveyard and put a +1/+1 counter on this creature.",
    "Sacrifice another creature: This creature gains indestructible until end of turn. Tap it."
  ]

def impactTremors : CardDef :=
  fromOracle [
    "Impact Tremors",
    "{1}{R}",
    "Enchantment",
    "Whenever a creature you control enters, this enchantment deals 1 damage to each opponent."
  ]

def imperiousPerfect : CardDef :=
  fromOracle [
    "Imperious Perfect",
    "{2}{G}",
    "Creature — Elf Warrior",
    "2/2",
    "Other Elves you control get +1/+1.",
    "{G}, {T}: Create a 1/1 green Elf Warrior creature token."
  ]

def incineratingBlast : CardDef :=
  fromOracle [
    "Incinerating Blast",
    "{4}{R}",
    "Sorcery",
    "Incinerating Blast deals 6 damage to target creature.",
    "You may discard a card. If you do, draw a card."
  ]

def infernalVessel : CardDef :=
  fromOracle [
    "Infernal Vessel",
    "{2}{B}",
    "Creature — Human Cleric",
    "2/1",
    "When this creature dies, if it wasn't a Demon, return it to the battlefield under its owner's control with two +1/+1 counters on it. It's a Demon in addition to its other types."
  ]

def infestationSage : CardDef :=
  fromOracle [
    "Infestation Sage",
    "{B}",
    "Creature — Elf Warlock",
    "1/1",
    "When this creature dies, create a 1/1 black and green Insect creature token with flying."
  ]

def inspirationFromBeyond : CardDef :=
  fromOracle [
    "Inspiration from Beyond",
    "{2}{U}",
    "Sorcery",
    "Mill three cards, then return an instant or sorcery card from your graveyard to your hand.",
    "Flashback {5}{U}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def inspiringPaladin : CardDef :=
  fromOracle [
    "Inspiring Paladin",
    "{2}{W}",
    "Creature — Human Knight",
    "3/3",
    "During your turn, this creature has first strike. (It deals combat damage before creatures without first strike.)",
    "During your turn, creatures you control with +1/+1 counters on them have first strike."
  ]

def intoTheRoil : CardDef :=
  fromOracle [
    "Into the Roil",
    "{1}{U}",
    "Instant",
    "Kicker {1}{U} (You may pay an additional {1}{U} as you cast this spell.)",
    "Return target nonland permanent to its owner's hand. If this spell was kicked, draw a card."
  ]

def involuntaryEmployment : CardDef :=
  fromOracle [
    "Involuntary Employment",
    "{3}{R}",
    "Sorcery",
    "Gain control of target creature until end of turn. Untap that creature. It gains haste until end of turn. Create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def izzetGuildgate : CardDef :=
  fromOracle [
    "Izzet Guildgate",
    "Land — Gate",
    "This land enters tapped.",
    "{T}: Add {U} or {R}."
  ]

def jazalGoldmane : CardDef :=
  fromOracle [
    "Jazal Goldmane",
    "{2}{W}{W}",
    "Legendary Creature — Cat Warrior",
    "4/4",
    "First strike (This creature deals combat damage before creatures without first strike.)",
    "{3}{W}{W}: Attacking creatures you control get +X/+X until end of turn, where X is the number of attacking creatures."
  ]

def joragaInvocation : CardDef :=
  fromOracle [
    "Joraga Invocation",
    "{4}{G}{G}",
    "Sorcery",
    "Each creature you control gets +3/+3 until end of turn and must be blocked this turn if able."
  ]

def joustThrough : CardDef :=
  fromOracle [
    "Joust Through",
    "{W}",
    "Instant",
    "Joust Through deals 3 damage to target attacking or blocking creature. You gain 1 life."
  ]

def juggernaut : CardDef :=
  fromOracle [
    "Juggernaut",
    "{4}",
    "Artifact Creature — Juggernaut",
    "5/3",
    "This creature attacks each combat if able.",
    "This creature can't be blocked by Walls."
  ]

def kaitoCunningInfiltrator : CardDef :=
  fromOracle [
    "Kaito, Cunning Infiltrator",
    "{1}{U}{U}",
    "Legendary Planeswalker — Kaito",
    "Loyalty: 3",
    "Whenever a creature you control deals combat damage to a player, put a loyalty counter on Kaito.",
    "+1: Up to one target creature you control can't be blocked this turn. Draw a card, then discard a card.",
    "−2: Create a 2/1 blue Ninja creature token.",
    "−9: You get an emblem with \"Whenever a player casts a spell, you create a 2/1 blue Ninja creature token.\""
  ]

def kalastriaHighborn : CardDef :=
  fromOracle [
    "Kalastria Highborn",
    "{B}{B}",
    "Creature — Vampire Shaman",
    "2/2",
    "Whenever this creature or another Vampire you control dies, you may pay {B}. If you do, target player loses 2 life and you gain 2 life."
  ]

def karganDragonrider : CardDef :=
  fromOracle [
    "Kargan Dragonrider",
    "{1}{R}",
    "Creature — Human Warrior",
    "2/2",
    "As long as you control a Dragon, this creature has flying."
  ]

def kellanPlanarTrailblazer : CardDef :=
  fromOracle [
    "Kellan, Planar Trailblazer",
    "{R}",
    "Legendary Creature — Human Faerie Scout",
    "2/1",
    "{1}{R}: If Kellan is a Scout, it becomes a Human Faerie Detective and gains \"Whenever Kellan deals combat damage to a player, exile the top card of your library. You may play that card this turn.\"",
    "{2}{R}: If Kellan is a Detective, it becomes a 3/2 Human Faerie Rogue and gains double strike."
  ]

def kioraTheRisingTide : CardDef :=
  fromOracle [
    "Kiora, the Rising Tide",
    "{2}{U}",
    "Legendary Creature — Merfolk Noble",
    "3/2",
    "When Kiora enters, draw two cards, then discard two cards.",
    "Threshold — Whenever Kiora attacks, if there are seven or more cards in your graveyard, you may create Scion of the Deep, a legendary 8/8 blue Octopus creature token."
  ]

def kitesailCorsair : CardDef :=
  fromOracle [
    "Kitesail Corsair",
    "{1}{U}",
    "Creature — Human Pirate",
    "2/1",
    "This creature has flying as long as it's attacking."
  ]

def knightOfGrace : CardDef :=
  fromOracle [
    "Knight of Grace",
    "{1}{W}",
    "Creature — Human Knight",
    "2/2",
    "First strike (This creature deals combat damage before creatures without first strike.)",
    "Hexproof from black (This creature can't be the target of black spells or abilities your opponents control.)",
    "This creature gets +1/+0 as long as any player controls a black permanent."
  ]

def knightOfMalice : CardDef :=
  fromOracle [
    "Knight of Malice",
    "{1}{B}",
    "Creature — Human Knight",
    "2/2",
    "First strike (This creature deals combat damage before creatures without first strike.)",
    "Hexproof from white (This creature can't be the target of white spells or abilities your opponents control.)",
    "This creature gets +1/+0 as long as any player controls a white permanent."
  ]

def komaWorldEater : CardDef :=
  fromOracle [
    "Koma, World-Eater",
    "{3}{G}{G}{U}{U}",
    "Legendary Creature — Serpent",
    "8/12",
    "This spell can't be countered.",
    "Trample, ward {4}",
    "Whenever Koma deals combat damage to a player, create four 3/3 blue Serpent creature tokens named Koma's Coil."
  ]

def krenkoMobBoss : CardDef :=
  fromOracle [
    "Krenko, Mob Boss",
    "{2}{R}{R}",
    "Legendary Creature — Goblin Warrior",
    "3/3",
    "{T}: Create X 1/1 red Goblin creature tokens, where X is the number of Goblins you control."
  ]

def kykarZephyrAwakener : CardDef :=
  fromOracle [
    "Kykar, Zephyr Awakener",
    "{2}{W}{U}",
    "Legendary Creature — Bird Wizard",
    "3/4",
    "Flying",
    "Whenever you cast a noncreature spell, choose one —",
    "• Exile another target creature you control. Return that card to the battlefield under its owner's control at the beginning of the next end step.",
    "• Create a 1/1 white Spirit creature token with flying."
  ]

def lathrilBladeOfTheElves : CardDef :=
  fromOracle [
    "Lathril, Blade of the Elves",
    "{2}{B}{G}",
    "Legendary Creature — Elf Noble",
    "2/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever Lathril deals combat damage to a player, create that many 1/1 green Elf Warrior creature tokens.",
    "{T}, Tap ten untapped Elves you control: Each opponent loses 10 life and you gain 10 life."
  ]

def leoninSkyhunter : CardDef :=
  fromOracle [
    "Leonin Skyhunter",
    "{W}{W}",
    "Creature — Cat Knight",
    "2/2",
    "Flying"
  ]

def leylineAxe : CardDef :=
  fromOracle [
    "Leyline Axe",
    "{4}",
    "Artifact — Equipment",
    "If this card is in your opening hand, you may begin the game with it on the battlefield.",
    "Equipped creature gets +1/+1 and has double strike and trample.",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def lightshellDuo : CardDef :=
  fromOracle [
    "Lightshell Duo",
    "{3}{U}",
    "Creature — Rat Otter",
    "3/4",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "When this creature enters, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def lilianaDreadhordeGeneral : CardDef :=
  fromOracle [
    "Liliana, Dreadhorde General",
    "{4}{B}{B}",
    "Legendary Planeswalker — Liliana",
    "Loyalty: 6",
    "Whenever a creature you control dies, draw a card.",
    "+1: Create a 2/2 black Zombie creature token.",
    "−4: Each player sacrifices two creatures of their choice.",
    "−9: Each opponent chooses a permanent they control of each permanent type and sacrifices the rest."
  ]

def lindenTheSteadfastQueen : CardDef :=
  fromOracle [
    "Linden, the Steadfast Queen",
    "{W}{W}{W}",
    "Legendary Creature — Human Noble",
    "3/3",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "Whenever a white creature you control attacks, you gain 1 life."
  ]

def luminousRebuke : CardDef :=
  fromOracle [
    "Luminous Rebuke",
    "{4}{W}",
    "Instant",
    "This spell costs {3} less to cast if it targets a tapped creature.",
    "Destroy target creature."
  ]

def lunarInsight : CardDef :=
  fromOracle [
    "Lunar Insight",
    "{2}{U}",
    "Sorcery",
    "Draw a card for each different mana value among nonland permanents you control."
  ]

def lyraDawnbringer : CardDef :=
  fromOracle [
    "Lyra Dawnbringer",
    "{3}{W}{W}",
    "Legendary Creature — Angel",
    "5/5",
    "Flying",
    "First strike (This creature deals combat damage before creatures without first strike.)",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "Other Angels you control get +1/+1 and have lifelink."
  ]

def maalfeldTwins : CardDef :=
  fromOracle [
    "Maalfeld Twins",
    "{5}{B}",
    "Creature — Zombie",
    "4/4",
    "When this creature dies, create two 2/2 black Zombie creature tokens."
  ]

def macabreWaltz : CardDef :=
  fromOracle [
    "Macabre Waltz",
    "{1}{B}",
    "Sorcery",
    "Return up to two target creature cards from your graveyard to your hand, then discard a card."
  ]

def magnigothSentry : CardDef :=
  fromOracle [
    "Magnigoth Sentry",
    "{3}{G}",
    "Creature — Treefolk",
    "4/4",
    "Reach (This creature can block creatures with flying.)"
  ]

def maraudingBlightPriest : CardDef :=
  fromOracle [
    "Marauding Blight-Priest",
    "{2}{B}",
    "Creature — Vampire Cleric",
    "3/2",
    "Whenever you gain life, each opponent loses 1 life."
  ]

def massacreWurm : CardDef :=
  fromOracle [
    "Massacre Wurm",
    "{3}{B}{B}{B}",
    "Creature — Phyrexian Wurm",
    "6/5",
    "When this creature enters, creatures your opponents control get -2/-2 until end of turn.",
    "Whenever a creature an opponent controls dies, that player loses 2 life."
  ]

def mazesEnd : CardDef :=
  fromOracle [
    "Maze's End",
    "Land",
    "This land enters tapped.",
    "{T}: Add {C}.",
    "{3}, {T}, Return this land to its owner's hand: Search your library for a Gate card, put it onto the battlefield, then shuffle. If you control ten or more Gates with different names, you win the game."
  ]

def mazemindTome : CardDef :=
  fromOracle [
    "Mazemind Tome",
    "{2}",
    "Artifact — Book",
    "{T}, Put a page counter on this artifact: Scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "{2}, {T}, Put a page counter on this artifact: Draw a card.",
    "When there are four or more page counters on this artifact, exile it. If you do, you gain 4 life."
  ]

def micromancer : CardDef :=
  fromOracle [
    "Micromancer",
    "{3}{U}",
    "Creature — Human Wizard",
    "3/3",
    "When this creature enters, you may search your library for an instant or sorcery card with mana value 1, reveal it, put it into your hand, then shuffle."
  ]

def midnightSnack : CardDef :=
  fromOracle [
    "Midnight Snack",
    "{2}{B}",
    "Enchantment",
    "Raid — At the beginning of your end step, if you attacked this turn, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "{2}{B}, Sacrifice this enchantment: Target opponent loses X life, where X is the amount of life you gained this turn."
  ]

def mildManneredLibrarian : CardDef :=
  fromOracle [
    "Mild-Mannered Librarian",
    "{G}",
    "Creature — Human",
    "1/1",
    "{3}{G}: This creature becomes a Werewolf. Put two +1/+1 counters on it and you draw a card. Activate only once."
  ]

def mindsparker : CardDef :=
  fromOracle [
    "Mindsparker",
    "{1}{R}{R}",
    "Creature — Elemental",
    "3/2",
    "First strike (This creature deals combat damage before creatures without first strike.)",
    "Whenever an opponent casts a white or blue instant or sorcery spell, this creature deals 2 damage to that player."
  ]

def mischievousMystic : CardDef :=
  fromOracle [
    "Mischievous Mystic",
    "{1}{U}",
    "Creature — Human Wizard",
    "2/1",
    "Flying",
    "Whenever you draw your second card each turn, create a 1/1 blue Faerie creature token with flying."
  ]

def mischievousPup : CardDef :=
  fromOracle [
    "Mischievous Pup",
    "{2}{W}",
    "Creature — Dog",
    "3/1",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "When this creature enters, return up to one other target permanent you control to its owner's hand."
  ]

def mockingSprite : CardDef :=
  fromOracle [
    "Mocking Sprite",
    "{2}{U}",
    "Creature — Faerie Rogue",
    "2/1",
    "Flying",
    "Instant and sorcery spells you cast cost {1} less to cast."
  ]

def moldAdder : CardDef :=
  fromOracle [
    "Mold Adder",
    "{G}",
    "Creature — Fungus Snake",
    "1/1",
    "Whenever an opponent casts a blue or black spell, you may put a +1/+1 counter on this creature."
  ]

def mossbornHydra : CardDef :=
  fromOracle [
    "Mossborn Hydra",
    "{2}{G}",
    "Creature — Elemental Hydra",
    "0/0",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "This creature enters with a +1/+1 counter on it.",
    "Landfall — Whenever a land you control enters, double the number of +1/+1 counters on this creature."
  ]

def myojinOfNightsReach : CardDef :=
  fromOracle [
    "Myojin of Night's Reach",
    "{5}{B}{B}{B}",
    "Legendary Creature — Spirit",
    "5/2",
    "Myojin of Night's Reach enters with a divinity counter on it if you cast it from your hand.",
    "Myojin of Night's Reach has indestructible as long as it has a divinity counter on it.",
    "Remove a divinity counter from Myojin of Night's Reach: Each opponent discards their hand."
  ]

def mysticArchaeologist : CardDef :=
  fromOracle [
    "Mystic Archaeologist",
    "{1}{U}",
    "Creature — Human Wizard",
    "2/1",
    "{3}{U}{U}: Draw two cards."
  ]

def mysticalTeachings : CardDef :=
  fromOracle [
    "Mystical Teachings",
    "{3}{U}",
    "Instant",
    "Search your library for an instant card or a card with flash, reveal it, put it into your hand, then shuffle.",
    "Flashback {5}{B} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def needletoothPack : CardDef :=
  fromOracle [
    "Needletooth Pack",
    "{3}{G}{G}",
    "Creature — Dinosaur",
    "4/5",
    "Morbid — At the beginning of your end step, if a creature died this turn, put two +1/+1 counters on target creature you control."
  ]

def nessianHornbeetle : CardDef :=
  fromOracle [
    "Nessian Hornbeetle",
    "{1}{G}",
    "Creature — Insect",
    "2/2",
    "At the beginning of combat on your turn, if you control another creature with power 4 or greater, put a +1/+1 counter on this creature."
  ]

def newHorizons : CardDef :=
  fromOracle [
    "New Horizons",
    "{2}{G}",
    "Enchantment — Aura",
    "Enchant land",
    "When this Aura enters, put a +1/+1 counter on target creature you control.",
    "Enchanted land has \"{T}: Add two mana of any one color.\""
  ]

def nineLivesFamiliar : CardDef :=
  fromOracle [
    "Nine-Lives Familiar",
    "{1}{B}{B}",
    "Creature — Cat",
    "1/1",
    "This creature enters with eight revival counters on it if you cast it.",
    "When this creature dies, if it had a revival counter on it, return it to the battlefield with one fewer revival counter on it at the beginning of the next end step."
  ]

def nivMizzetVisionary : CardDef :=
  fromOracle [
    "Niv-Mizzet, Visionary",
    "{4}{U}{R}",
    "Legendary Creature — Dragon Wizard",
    "5/5",
    "Flying",
    "You have no maximum hand size.",
    "Whenever a source you control deals noncombat damage to an opponent, you draw that many cards."
  ]

def obliteratingBolt : CardDef :=
  fromOracle [
    "Obliterating Bolt",
    "{1}{R}",
    "Sorcery",
    "Obliterating Bolt deals 4 damage to target creature or planeswalker. If that creature or planeswalker would die this turn, exile it instead."
  ]

def offerImmortality : CardDef :=
  fromOracle [
    "Offer Immortality",
    "{1}{B}",
    "Instant",
    "Target creature gains deathtouch and indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def omniscience : CardDef :=
  fromOracle [
    "Omniscience",
    "{7}{U}{U}{U}",
    "Enchantment",
    "You may cast spells from your hand without paying their mana costs."
  ]

def ordealOfNylea : CardDef :=
  fromOracle [
    "Ordeal of Nylea",
    "{1}{G}",
    "Enchantment — Aura",
    "Enchant creature",
    "Whenever enchanted creature attacks, put a +1/+1 counter on it. Then if it has three or more +1/+1 counters on it, sacrifice this Aura.",
    "When you sacrifice this Aura, search your library for up to two basic land cards, put them onto the battlefield tapped, then shuffle."
  ]

def orzhovGuildgate : CardDef :=
  fromOracle [
    "Orzhov Guildgate",
    "Land — Gate",
    "This land enters tapped.",
    "{T}: Add {W} or {B}."
  ]

def overrun : CardDef :=
  fromOracle [
    "Overrun",
    "{2}{G}{G}{G}",
    "Sorcery",
    "Creatures you control get +3/+3 and gain trample until end of turn. (Each of those creatures can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def ovikaEnigmaGoliath : CardDef :=
  fromOracle [
    "Ovika, Enigma Goliath",
    "{5}{U}{R}",
    "Legendary Creature — Phyrexian Nightmare",
    "6/6",
    "Flying",
    "Ward—{3}, Pay 3 life.",
    "Whenever you cast a noncreature spell, create X 1/1 red Phyrexian Goblin creature tokens, where X is the mana value of that spell. They gain haste until end of turn."
  ]

def painfulQuandary : CardDef :=
  fromOracle [
    "Painful Quandary",
    "{3}{B}{B}",
    "Enchantment",
    "Whenever an opponent casts a spell, that player loses 5 life unless they discard a card."
  ]

def pelakkaWurm : CardDef :=
  fromOracle [
    "Pelakka Wurm",
    "{4}{G}{G}{G}",
    "Creature — Wurm",
    "7/7",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)",
    "When this creature enters, you gain 7 life.",
    "When this creature dies, draw a card."
  ]

def perforatingArtist : CardDef :=
  fromOracle [
    "Perforating Artist",
    "{1}{B}{R}",
    "Creature — Devil",
    "3/2",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "Raid — At the beginning of your end step, if you attacked this turn, each opponent loses 3 life unless that player sacrifices a nonland permanent of their choice or discards a card."
  ]

def phyrexianArena : CardDef :=
  fromOracle [
    "Phyrexian Arena",
    "{1}{B}{B}",
    "Enchantment",
    "At the beginning of your upkeep, you draw a card and lose 1 life."
  ]

def pilfer : CardDef :=
  fromOracle [
    "Pilfer",
    "{1}{B}",
    "Sorcery",
    "Target opponent reveals their hand. You choose a nonland card from it. That player discards that card."
  ]

def piratesCutlass : CardDef :=
  fromOracle [
    "Pirate's Cutlass",
    "{3}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target Pirate you control.",
    "Equipped creature gets +2/+1.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def prayerOfBinding : CardDef :=
  fromOracle [
    "Prayer of Binding",
    "{3}{W}",
    "Enchantment",
    "Flash",
    "When this enchantment enters, exile up to one target nonland permanent an opponent controls until this enchantment leaves the battlefield. You gain 2 life."
  ]

def predatorOoze : CardDef :=
  fromOracle [
    "Predator Ooze",
    "{G}{G}{G}",
    "Creature — Ooze",
    "1/1",
    "Indestructible (Damage and effects that say \"destroy\" don't destroy this creature.)",
    "Whenever this creature attacks, put a +1/+1 counter on it.",
    "Whenever a creature dealt damage by this creature this turn dies, put a +1/+1 counter on this creature."
  ]

def preposterousProportions : CardDef :=
  fromOracle [
    "Preposterous Proportions",
    "{5}{G}{G}",
    "Sorcery",
    "Creatures you control get +10/+10 and gain vigilance until end of turn."
  ]

def pridefulParent : CardDef :=
  fromOracle [
    "Prideful Parent",
    "{2}{W}",
    "Creature — Cat",
    "2/2",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "When this creature enters, create a 1/1 white Cat creature token."
  ]

def primeSpeakerZegana : CardDef :=
  fromOracle [
    "Prime Speaker Zegana",
    "{2}{G}{G}{U}{U}",
    "Legendary Creature — Merfolk Wizard",
    "1/1",
    "Prime Speaker Zegana enters with X +1/+1 counters on it, where X is the greatest power among other creatures you control.",
    "When Prime Speaker Zegana enters, draw cards equal to its power."
  ]

def progenitus : CardDef :=
  fromOracle [
    "Progenitus",
    "{W}{W}{U}{U}{B}{B}{R}{R}{G}{G}",
    "Legendary Creature — Hydra Avatar",
    "10/10",
    "Protection from everything",
    "If Progenitus would be put into a graveyard from anywhere, reveal Progenitus and shuffle it into its owner's library instead."
  ]

def pulseTracker : CardDef :=
  fromOracle [
    "Pulse Tracker",
    "{B}",
    "Creature — Vampire Rogue",
    "1/1",
    "Whenever this creature attacks, each opponent loses 1 life."
  ]

def pyromancersGoggles : CardDef :=
  fromOracle [
    "Pyromancer's Goggles",
    "{5}",
    "Legendary Artifact",
    "{T}: Add {R}. When that mana is spent to cast a red instant or sorcery spell, copy that spell and you may choose new targets for the copy."
  ]

def quakestriderCeratops : CardDef :=
  fromOracle [
    "Quakestrider Ceratops",
    "{3}{G}{G}{G}",
    "Creature — Dinosaur",
    "12/8"
  ]

def quickDrawKatana : CardDef :=
  fromOracle [
    "Quick-Draw Katana",
    "{2}",
    "Artifact — Equipment",
    "During your turn, equipped creature gets +2/+0 and has first strike. (It deals combat damage before creatures without first strike.)",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def quilledGreatwurm : CardDef :=
  fromOracle [
    "Quilled Greatwurm",
    "{4}{G}{G}",
    "Creature — Wurm",
    "7/7",
    "Trample",
    "Whenever a creature you control deals combat damage during your turn, put that many +1/+1 counters on it. (It must survive to get the counters.)",
    "You may cast this card from your graveyard by removing six counters from among creatures you control in addition to paying its other costs."
  ]

def ragingRedcap : CardDef :=
  fromOracle [
    "Raging Redcap",
    "{2}{R}",
    "Creature — Goblin Knight",
    "1/2",
    "Double strike (This creature deals both first-strike and regular combat damage.)"
  ]

def raiseThePast : CardDef :=
  fromOracle [
    "Raise the Past",
    "{2}{W}{W}",
    "Sorcery",
    "Return all creature cards with mana value 2 or less from your graveyard to the battlefield."
  ]

def rakdosGuildgate : CardDef :=
  fromOracle [
    "Rakdos Guildgate",
    "Land — Gate",
    "This land enters tapped.",
    "{T}: Add {B} or {R}."
  ]

def ramosDragonEngine : CardDef :=
  fromOracle [
    "Ramos, Dragon Engine",
    "{6}",
    "Legendary Artifact Creature — Dragon",
    "4/4",
    "Flying",
    "Whenever you cast a spell, put a +1/+1 counter on Ramos for each of that spell's colors.",
    "Remove five +1/+1 counters from Ramos: Add {W}{W}{U}{U}{B}{B}{R}{R}{G}{G}. Activate only once each turn."
  ]

def ravenousAmulet : CardDef :=
  fromOracle [
    "Ravenous Amulet",
    "{2}",
    "Artifact",
    "{1}, {T}, Sacrifice a creature: Draw a card and put a soul counter on this artifact. Activate only as a sorcery.",
    "{4}, {T}, Sacrifice this artifact: Each opponent loses life equal to the number of soul counters on this artifact."
  ]

def ravenousGiant : CardDef :=
  fromOracle [
    "Ravenous Giant",
    "{2}{R}{R}",
    "Creature — Giant",
    "5/5",
    "At the beginning of your upkeep, this creature deals 1 damage to you."
  ]

def reclamationSage : CardDef :=
  fromOracle [
    "Reclamation Sage",
    "{2}{G}",
    "Creature — Elf Shaman",
    "2/1",
    "When this creature enters, you may destroy target artifact or enchantment."
  ]

def redcapGutterDweller : CardDef :=
  fromOracle [
    "Redcap Gutter-Dweller",
    "{2}{R}{R}",
    "Creature — Goblin Warrior",
    "3/3",
    "Menace",
    "When this creature enters, create two 1/1 black Rat creature tokens with \"This token can't block.\"",
    "At the beginning of your upkeep, you may sacrifice another creature. If you do, put a +1/+1 counter on this creature and exile the top card of your library. You may play that card this turn."
  ]

def regalCaracal : CardDef :=
  fromOracle [
    "Regal Caracal",
    "{3}{W}{W}",
    "Creature — Cat",
    "3/3",
    "Other Cats you control get +1/+1 and have lifelink. (Damage dealt by those creatures also causes you to gain that much life.)",
    "When this creature enters, create two 1/1 white Cat creature tokens with lifelink."
  ]

def resoluteReinforcements : CardDef :=
  fromOracle [
    "Resolute Reinforcements",
    "{1}{W}",
    "Creature — Human Soldier",
    "1/1",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "When this creature enters, create a 1/1 white Soldier creature token."
  ]

def revengeOfTheRats : CardDef :=
  fromOracle [
    "Revenge of the Rats",
    "{2}{B}{B}",
    "Sorcery",
    "Create a tapped 1/1 black Rat creature token for each creature card in your graveyard.",
    "Flashback {2}{B}{B} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def riteOfTheDragoncaller : CardDef :=
  fromOracle [
    "Rite of the Dragoncaller",
    "{4}{R}{R}",
    "Enchantment",
    "Whenever you cast an instant or sorcery spell, create a 5/5 red Dragon creature token with flying."
  ]

def riversRebuke : CardDef :=
  fromOracle [
    "River's Rebuke",
    "{4}{U}{U}",
    "Sorcery",
    "Return all nonland permanents target player controls to their owner's hand."
  ]

def rubyDaringTracker : CardDef :=
  fromOracle [
    "Ruby, Daring Tracker",
    "{R}{G}",
    "Legendary Creature — Human Scout",
    "1/2",
    "Haste (This creature can attack and {T} as soon as it comes under your control.)",
    "Whenever Ruby attacks while you control a creature with power 4 or greater, Ruby gets +2/+2 until end of turn.",
    "{T}: Add {R} or {G}."
  ]

def runeScarredDemon : CardDef :=
  fromOracle [
    "Rune-Scarred Demon",
    "{5}{B}{B}",
    "Creature — Demon",
    "6/6",
    "Flying",
    "When this creature enters, search your library for a card, put it into your hand, then shuffle."
  ]

def runeSealedWall : CardDef :=
  fromOracle [
    "Rune-Sealed Wall",
    "{2}{U}",
    "Artifact Creature — Wall",
    "0/6",
    "Defender",
    "{T}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def sanguineIndulgence : CardDef :=
  fromOracle [
    "Sanguine Indulgence",
    "{3}{B}",
    "Sorcery",
    "This spell costs {3} less to cast if you've gained 3 or more life this turn.",
    "Return up to two target creature cards from your graveyard to your hand."
  ]

def sanguineSyphoner : CardDef :=
  fromOracle [
    "Sanguine Syphoner",
    "{1}{B}",
    "Creature — Vampire Warlock",
    "1/3",
    "Whenever this creature attacks, each opponent loses 1 life and you gain 1 life."
  ]

def savageVentmaw : CardDef :=
  fromOracle [
    "Savage Ventmaw",
    "{4}{R}{G}",
    "Creature — Dragon",
    "4/4",
    "Flying",
    "Whenever this creature attacks, add {R}{R}{R}{G}{G}{G}. Until end of turn, you don't lose this mana as steps and phases end."
  ]

def scavengingOoze : CardDef :=
  fromOracle [
    "Scavenging Ooze",
    "{1}{G}",
    "Creature — Ooze",
    "2/2",
    "{G}: Exile target card from a graveyard. If it was a creature card, put a +1/+1 counter on this creature and you gain 1 life."
  ]

def scorchingDragonfire : CardDef :=
  fromOracle [
    "Scorching Dragonfire",
    "{1}{R}",
    "Instant",
    "Scorching Dragonfire deals 3 damage to target creature or planeswalker. If that creature or planeswalker would die this turn, exile it instead."
  ]

def scrawlingCrawler : CardDef :=
  fromOracle [
    "Scrawling Crawler",
    "{3}",
    "Artifact Creature — Phyrexian Construct",
    "3/2",
    "At the beginning of your upkeep, each player draws a card.",
    "Whenever an opponent draws a card, that player loses 1 life."
  ]

def searslicerGoblin : CardDef :=
  fromOracle [
    "Searslicer Goblin",
    "{1}{R}",
    "Creature — Goblin Warrior",
    "2/1",
    "Raid — At the beginning of your end step, if you attacked this turn, create a 1/1 red Goblin creature token."
  ]

def seekersFolly : CardDef :=
  fromOracle [
    "Seeker's Folly",
    "{2}{B}",
    "Sorcery",
    "Choose one —",
    "• Target opponent discards two cards.",
    "• Creatures your opponents control get -1/-1 until end of turn."
  ]

def seismicRupture : CardDef :=
  fromOracle [
    "Seismic Rupture",
    "{2}{R}",
    "Sorcery",
    "Seismic Rupture deals 2 damage to each creature without flying."
  ]

def selesnyaGuildgate : CardDef :=
  fromOracle [
    "Selesnya Guildgate",
    "Land — Gate",
    "This land enters tapped.",
    "{T}: Add {G} or {W}."
  ]

def selfReflection : CardDef :=
  fromOracle [
    "Self-Reflection",
    "{4}{U}{U}",
    "Sorcery",
    "Create a token that's a copy of target creature you control.",
    "Flashback {3}{U} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def shivanDragon : CardDef :=
  fromOracle [
    "Shivan Dragon",
    "{4}{R}{R}",
    "Creature — Dragon",
    "5/5",
    "Flying",
    "{R}: This creature gets +1/+0 until end of turn."
  ]

def simicGuildgate : CardDef :=
  fromOracle [
    "Simic Guildgate",
    "Land — Gate",
    "This land enters tapped.",
    "{T}: Add {G} or {U}."
  ]

def sireOfSevenDeaths : CardDef :=
  fromOracle [
    "Sire of Seven Deaths",
    "{7}",
    "Creature — Eldrazi",
    "7/7",
    "Reach, first strike",
    "Vigilance, menace",
    "Trample, lifelink",
    "Ward—Pay 7 life."
  ]

def skeletonArcher : CardDef :=
  fromOracle [
    "Skeleton Archer",
    "{3}{B}",
    "Creature — Skeleton Archer",
    "3/3",
    "When this creature enters, it deals 1 damage to any target."
  ]

def skyknightSquire : CardDef :=
  fromOracle [
    "Skyknight Squire",
    "{1}{W}",
    "Creature — Cat Scout",
    "1/1",
    "Whenever another creature you control enters, put a +1/+1 counter on this creature.",
    "As long as this creature has three or more +1/+1 counters on it, it has flying and is a Knight in addition to its other types."
  ]

def skyrakerGiant : CardDef :=
  fromOracle [
    "Skyraker Giant",
    "{2}{R}{R}",
    "Creature — Giant",
    "4/3",
    "Reach (This creature can block creatures with flying.)"
  ]

def skyshipBuccaneer : CardDef :=
  fromOracle [
    "Skyship Buccaneer",
    "{3}{U}{U}",
    "Creature — Human Pirate",
    "4/3",
    "Flying",
    "Raid — When this creature enters, if you attacked this turn, draw a card."
  ]

def slagstorm : CardDef :=
  fromOracle [
    "Slagstorm",
    "{1}{R}{R}",
    "Sorcery",
    "Choose one —",
    "• Slagstorm deals 3 damage to each creature.",
    "• Slagstorm deals 3 damage to each player."
  ]

def slumberingCerberus : CardDef :=
  fromOracle [
    "Slumbering Cerberus",
    "{1}{R}",
    "Creature — Dog",
    "4/2",
    "This creature doesn't untap during your untap step.",
    "Morbid — At the beginning of each end step, if a creature died this turn, untap this creature."
  ]

def sorcerousSpyglass : CardDef :=
  fromOracle [
    "Sorcerous Spyglass",
    "{2}",
    "Artifact",
    "As this artifact enters, look at an opponent's hand, then choose any card name.",
    "Activated abilities of sources with the chosen name can't be activated unless they're mana abilities."
  ]

def soulShackledZombie : CardDef :=
  fromOracle [
    "Soul-Shackled Zombie",
    "{3}{B}",
    "Creature — Zombie",
    "4/2",
    "When this creature enters, exile up to two target cards from a single graveyard. If at least one creature card was exiled this way, each opponent loses 2 life and you gain 2 life."
  ]

def soulstoneSanctuary : CardDef :=
  fromOracle [
    "Soulstone Sanctuary",
    "Land",
    "{T}: Add {C}.",
    "{4}: This land becomes a 3/3 creature with vigilance and all creature types. It's still a land."
  ]

def sowerOfChaos : CardDef :=
  fromOracle [
    "Sower of Chaos",
    "{3}{R}",
    "Creature — Devil",
    "4/3",
    "{2}{R}: Target creature can't block this turn."
  ]

def sphinxOfForgottenLore : CardDef :=
  fromOracle [
    "Sphinx of Forgotten Lore",
    "{2}{U}{U}",
    "Creature — Sphinx",
    "3/3",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Flying",
    "Whenever this creature attacks, target instant or sorcery card in your graveyard gains flashback until end of turn. The flashback cost is equal to that card's mana cost. (You may cast that card from your graveyard for its flashback cost. Then exile it.)"
  ]

def sphinxOfTheFinalWord : CardDef :=
  fromOracle [
    "Sphinx of the Final Word",
    "{5}{U}{U}",
    "Creature — Sphinx",
    "5/5",
    "This spell can't be countered.",
    "Flying",
    "Hexproof (This creature can't be the target of spells or abilities your opponents control.)",
    "Instant and sorcery spells you control can't be countered."
  ]

def spinnerOfSouls : CardDef :=
  fromOracle [
    "Spinner of Souls",
    "{2}{G}",
    "Creature — Spider Spirit",
    "4/3",
    "Reach",
    "Whenever another nontoken creature you control dies, you may reveal cards from the top of your library until you reveal a creature card. Put that card into your hand and the rest on the bottom of your library in a random order."
  ]

def spitfireLagac : CardDef :=
  fromOracle [
    "Spitfire Lagac",
    "{3}{R}",
    "Creature — Lizard",
    "3/4",
    "Landfall — Whenever a land you control enters, this creature deals 1 damage to each opponent."
  ]

def squadRallier : CardDef :=
  fromOracle [
    "Squad Rallier",
    "{3}{W}",
    "Creature — Human Scout",
    "3/4",
    "{2}{W}: Look at the top four cards of your library. You may reveal a creature card with power 2 or less from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def stab : CardDef :=
  fromOracle [
    "Stab",
    "{B}",
    "Instant",
    "Target creature gets -2/-2 until end of turn."
  ]

def stasisSnare : CardDef :=
  fromOracle [
    "Stasis Snare",
    "{1}{W}{W}",
    "Enchantment",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "When this enchantment enters, exile target creature an opponent controls until this enchantment leaves the battlefield."
  ]

def stormFleetSpy : CardDef :=
  fromOracle [
    "Storm Fleet Spy",
    "{2}{U}",
    "Creature — Human Pirate",
    "2/2",
    "Raid — When this creature enters, if you attacked this turn, draw a card."
  ]

def strixLookout : CardDef :=
  fromOracle [
    "Strix Lookout",
    "{1}{U}",
    "Creature — Bird",
    "1/2",
    "Flying, vigilance (Attacking doesn't cause this creature to tap.)",
    "{1}{U}, {T}: Draw a card, then discard a card."
  ]

def stromkirkBloodthief : CardDef :=
  fromOracle [
    "Stromkirk Bloodthief",
    "{2}{B}",
    "Creature — Vampire Rogue",
    "2/2",
    "At the beginning of your end step, if an opponent lost life this turn, put a +1/+1 counter on target Vampire you control."
  ]

def stromkirkNoble : CardDef :=
  fromOracle [
    "Stromkirk Noble",
    "{R}",
    "Creature — Vampire Noble",
    "1/1",
    "This creature can't be blocked by Humans.",
    "Whenever this creature deals combat damage to a player, put a +1/+1 counter on it."
  ]

def strongboxRaider : CardDef :=
  fromOracle [
    "Strongbox Raider",
    "{2}{R}{R}",
    "Creature — Orc Pirate",
    "5/2",
    "Raid — When this creature enters, if you attacked this turn, exile the top two cards of your library. Choose one of them. Until the end of your next turn, you may play that card."
  ]

def sunBlessedHealer : CardDef :=
  fromOracle [
    "Sun-Blessed Healer",
    "{1}{W}",
    "Creature — Human Cleric",
    "3/1",
    "Kicker {1}{W} (You may pay an additional {1}{W} as you cast this spell.)",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "When this creature enters, if it was kicked, return target nonland permanent card with mana value 2 or less from your graveyard to the battlefield."
  ]

def sureStrike : CardDef :=
  fromOracle [
    "Sure Strike",
    "{1}{R}",
    "Instant",
    "Target creature gets +3/+0 and gains first strike until end of turn. (It deals combat damage before creatures without first strike.)"
  ]

def surrakTheHuntCaller : CardDef :=
  fromOracle [
    "Surrak, the Hunt Caller",
    "{2}{G}{G}",
    "Legendary Creature — Human Warrior",
    "5/4",
    "Formidable — At the beginning of combat on your turn, if creatures you control have total power 8 or greater, target creature you control gains haste until end of turn. (It can attack and {T} no matter when it came under your control.)"
  ]

def suspiciousShambler : CardDef :=
  fromOracle [
    "Suspicious Shambler",
    "{3}{B}",
    "Creature — Zombie",
    "4/2",
    "{4}{B}{B}, Exile this card from your graveyard: Create two 2/2 black Zombie creature tokens. Activate only as a sorcery."
  ]

def swabGoblin : CardDef :=
  fromOracle [
    "Swab Goblin",
    "{1}{R}",
    "Creature — Goblin Pirate",
    "2/2"
  ]

def swiftbladeVindicator : CardDef :=
  fromOracle [
    "Swiftblade Vindicator",
    "{R}{W}",
    "Creature — Human Soldier",
    "1/1",
    "Double strike (This creature deals both first-strike and regular combat damage.)",
    "Vigilance (Attacking doesn't cause this creature to tap.)",
    "Trample (This creature can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def sylvanScavenging : CardDef :=
  fromOracle [
    "Sylvan Scavenging",
    "{1}{G}{G}",
    "Enchantment",
    "At the beginning of your end step, choose one —",
    "• Put a +1/+1 counter on target creature you control.",
    "• Create a 3/3 green Raccoon creature token if you control a creature with power 4 or greater."
  ]

def syrAlinTheLionsClaw : CardDef :=
  fromOracle [
    "Syr Alin, the Lion's Claw",
    "{3}{W}{W}",
    "Legendary Creature — Human Knight",
    "4/4",
    "First strike (This creature deals combat damage before creatures without first strike.)",
    "Whenever Syr Alin attacks, other creatures you control get +1/+1 until end of turn."
  ]

def teachByExample : CardDef :=
  fromOracle [
    "Teach by Example",
    "{U/R}{U/R}",
    "Instant",
    "({U/R} can be paid with either {U} or {R}.)",
    "When you next cast an instant or sorcery spell this turn, copy that spell. You may choose new targets for the copy."
  ]

def tempestDjinn : CardDef :=
  fromOracle [
    "Tempest Djinn",
    "{U}{U}{U}",
    "Creature — Djinn",
    "0/4",
    "Flying",
    "This creature gets +1/+0 for each basic Island you control."
  ]

def terrorOfMountVelus : CardDef :=
  fromOracle [
    "Terror of Mount Velus",
    "{5}{R}{R}",
    "Creature — Dragon",
    "5/5",
    "Flying",
    "Double strike (This creature deals both first-strike and regular combat damage.)",
    "When this creature enters, creatures you control gain double strike until end of turn."
  ]

def thousandYearStorm : CardDef :=
  fromOracle [
    "Thousand-Year Storm",
    "{4}{U}{R}",
    "Enchantment",
    "Whenever you cast an instant or sorcery spell, copy it for each other instant and sorcery spell you've cast before it this turn. You may choose new targets for the copies."
  ]

def threeTreeMascot : CardDef :=
  fromOracle [
    "Three Tree Mascot",
    "{2}",
    "Artifact Creature — Shapeshifter",
    "2/1",
    "Changeling (This card is every creature type.)",
    "{1}: Add one mana of any color. Activate only once each turn."
  ]

def timeStop : CardDef :=
  fromOracle [
    "Time Stop",
    "{4}{U}{U}",
    "Instant",
    "End the turn. (Exile all spells and abilities, including this spell. The player whose turn it is discards down to their maximum hand size. Damage heals and \"this turn\" and \"until end of turn\" effects end.)"
  ]

def tinybonesBaubleBurglar : CardDef :=
  fromOracle [
    "Tinybones, Bauble Burglar",
    "{1}{B}",
    "Legendary Creature — Skeleton Rogue",
    "1/3",
    "Whenever an opponent discards a card, exile it from their graveyard with a stash counter on it.",
    "During your turn, you may play cards you don't own with stash counters on them from exile, and mana of any type can be spent to cast those spells.",
    "{3}{B}, {T}: Each opponent discards a card. Activate only as a sorcery."
  ]

def tolarianTerror : CardDef :=
  fromOracle [
    "Tolarian Terror",
    "{6}{U}",
    "Creature — Serpent",
    "5/5",
    "This spell costs {1} less to cast for each instant and sorcery card in your graveyard.",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)"
  ]

def tragicBanshee : CardDef :=
  fromOracle [
    "Tragic Banshee",
    "{4}{B}",
    "Creature — Spirit",
    "5/3",
    "Morbid — When this creature enters, target creature an opponent controls gets -1/-1 until end of turn. If a creature died this turn, that creature gets -13/-13 until end of turn instead."
  ]

def treetopSnarespinner : CardDef :=
  fromOracle [
    "Treetop Snarespinner",
    "{3}{G}",
    "Creature — Spider",
    "1/4",
    "Reach (This creature can block creatures with flying.)",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "{2}{G}: Put a +1/+1 counter on target creature you control. Activate only as a sorcery."
  ]

def tributeToHunger : CardDef :=
  fromOracle [
    "Tribute to Hunger",
    "{2}{B}",
    "Instant",
    "Target opponent sacrifices a creature of their choice. You gain life equal to that creature's toughness."
  ]

def trygonPredator : CardDef :=
  fromOracle [
    "Trygon Predator",
    "{1}{G}{U}",
    "Creature — Beast",
    "2/3",
    "Flying",
    "Whenever this creature deals combat damage to a player, you may destroy target artifact or enchantment that player controls."
  ]

def twinbladeBlessing : CardDef :=
  fromOracle [
    "Twinblade Blessing",
    "{1}{W}{W}",
    "Enchantment — Aura",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Enchant creature",
    "Enchanted creature has double strike. (It deals both first-strike and regular combat damage.)"
  ]

def twinbladePaladin : CardDef :=
  fromOracle [
    "Twinblade Paladin",
    "{3}{W}",
    "Creature — Human Knight",
    "3/3",
    "Whenever you gain life, put a +1/+1 counter on this creature.",
    "As long as you have 25 or more life, this creature has double strike. (It deals both first-strike and regular combat damage.)"
  ]

def twinflameTyrant : CardDef :=
  fromOracle [
    "Twinflame Tyrant",
    "{3}{R}{R}",
    "Creature — Dragon",
    "3/5",
    "Flying",
    "If a source you control would deal damage to an opponent or a permanent an opponent controls, it deals double that damage instead."
  ]

def unchartedHaven : CardDef :=
  fromOracle [
    "Uncharted Haven",
    "Land",
    "This land enters tapped. As it enters, choose a color.",
    "{T}: Add one mana of the chosen color."
  ]

def unchartedVoyage : CardDef :=
  fromOracle [
    "Uncharted Voyage",
    "{3}{U}",
    "Instant",
    "Target creature's owner puts it on their choice of the top or bottom of their library.",
    "Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def undyingMalice : CardDef :=
  fromOracle [
    "Undying Malice",
    "{B}",
    "Instant",
    "Until end of turn, target creature gains \"When this creature dies, return it to the battlefield tapped under its owner's control with a +1/+1 counter on it.\""
  ]

def unflinchingCourage : CardDef :=
  fromOracle [
    "Unflinching Courage",
    "{1}{G}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and has trample and lifelink. (Damage dealt by the creature also causes its controller to gain that much life.)"
  ]

def untamedHunger : CardDef :=
  fromOracle [
    "Untamed Hunger",
    "{2}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+1 and has menace. (It can't be blocked except by two or more creatures.)"
  ]

def valkyriesCall : CardDef :=
  fromOracle [
    "Valkyrie's Call",
    "{3}{W}{W}",
    "Enchantment",
    "Whenever a nontoken, non-Angel creature you control dies, return that card to the battlefield under its owner's control with a +1/+1 counter on it. It has flying and is an Angel in addition to its other types."
  ]

def vampireGourmand : CardDef :=
  fromOracle [
    "Vampire Gourmand",
    "{1}{B}",
    "Creature — Vampire",
    "2/2",
    "Whenever this creature attacks, you may sacrifice another creature. If you do, draw a card and this creature can't be blocked this turn."
  ]

def vampireInterloper : CardDef :=
  fromOracle [
    "Vampire Interloper",
    "{1}{B}",
    "Creature — Vampire Scout",
    "2/1",
    "Flying",
    "This creature can't block."
  ]

def vampireNeonate : CardDef :=
  fromOracle [
    "Vampire Neonate",
    "{B}",
    "Creature — Vampire",
    "0/3",
    "{2}, {T}: Each opponent loses 1 life and you gain 1 life."
  ]

def vampireSoulcaller : CardDef :=
  fromOracle [
    "Vampire Soulcaller",
    "{4}{B}",
    "Creature — Vampire Warlock",
    "3/2",
    "Flying",
    "This creature can't block.",
    "When this creature enters, return target creature card from your graveyard to your hand."
  ]

def vampireSpawn : CardDef :=
  fromOracle [
    "Vampire Spawn",
    "{2}{B}",
    "Creature — Vampire",
    "2/3",
    "When this creature enters, each opponent loses 2 life and you gain 2 life."
  ]

def vampiricRites : CardDef :=
  fromOracle [
    "Vampiric Rites",
    "{B}",
    "Enchantment",
    "{1}{B}, Sacrifice a creature: You gain 1 life and draw a card."
  ]

def vanguardSeraph : CardDef :=
  fromOracle [
    "Vanguard Seraph",
    "{3}{W}",
    "Creature — Angel Warrior",
    "3/3",
    "Flying",
    "Whenever you gain life for the first time each turn, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def vengefulBloodwitch : CardDef :=
  fromOracle [
    "Vengeful Bloodwitch",
    "{1}{B}",
    "Creature — Vampire Warlock",
    "1/1",
    "Whenever this creature or another creature you control dies, target opponent loses 1 life and you gain 1 life."
  ]

def venomConnoisseur : CardDef :=
  fromOracle [
    "Venom Connoisseur",
    "{1}{G}",
    "Creature — Human Druid",
    "2/2",
    "Alliance — Whenever another creature you control enters, this creature gains deathtouch until end of turn. If this is the second time this ability has resolved this turn, all creatures you control gain deathtouch until end of turn."
  ]

def viashinoPyromancer : CardDef :=
  fromOracle [
    "Viashino Pyromancer",
    "{1}{R}",
    "Creature — Lizard Wizard",
    "2/1",
    "When this creature enters, it deals 2 damage to target player or planeswalker."
  ]

def vileEntomber : CardDef :=
  fromOracle [
    "Vile Entomber",
    "{2}{B}{B}",
    "Creature — Zombie Warlock",
    "2/2",
    "Deathtouch (Any amount of damage this deals to a creature is enough to destroy it.)",
    "When this creature enters, search your library for a card, put that card into your graveyard, then shuffle."
  ]

def vivienReid : CardDef :=
  fromOracle [
    "Vivien Reid",
    "{3}{G}{G}",
    "Legendary Planeswalker — Vivien",
    "Loyalty: 5",
    "+1: Look at the top four cards of your library. You may reveal a creature or land card from among them and put it into your hand. Put the rest on the bottom of your library in a random order.",
    "−3: Destroy target artifact, enchantment, or creature with flying.",
    "−8: You get an emblem with \"Creatures you control get +2/+2 and have vigilance, trample, and indestructible.\""
  ]

def vizierOfTheMenagerie : CardDef :=
  fromOracle [
    "Vizier of the Menagerie",
    "{3}{G}",
    "Creature — Snake Cleric",
    "3/4",
    "You may look at the top card of your library any time.",
    "You may cast creature spells from the top of your library.",
    "You can spend mana of any type to cast creature spells."
  ]

def wardensOfTheCycle : CardDef :=
  fromOracle [
    "Wardens of the Cycle",
    "{1}{B}{G}{G}",
    "Creature — Elf Warlock",
    "3/4",
    "Morbid — At the beginning of your end step, if a creature died this turn, choose one —",
    "• You gain 2 life.",
    "• You draw a card and you lose 1 life."
  ]

def waryThespian : CardDef :=
  fromOracle [
    "Wary Thespian",
    "{1}{G}",
    "Creature — Cat Druid",
    "3/1",
    "When this creature enters or dies, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def wildbornPreserver : CardDef :=
  fromOracle [
    "Wildborn Preserver",
    "{1}{G}",
    "Creature — Elf Archer",
    "2/2",
    "Flash (You may cast this spell any time you could cast an instant.)",
    "Reach (This creature can block creatures with flying.)",
    "Whenever another non-Human creature you control enters, you may pay {X}. When you do, put X +1/+1 counters on this creature."
  ]

def wildheartInvoker : CardDef :=
  fromOracle [
    "Wildheart Invoker",
    "{2}{G}{G}",
    "Creature — Elf Shaman",
    "4/3",
    "{8}: Target creature gets +5/+5 and gains trample until end of turn. (It can deal excess combat damage to the player or planeswalker it's attacking.)"
  ]

def wildwoodScourge : CardDef :=
  fromOracle [
    "Wildwood Scourge",
    "{X}{G}",
    "Creature — Hydra",
    "0/0",
    "This creature enters with X +1/+1 counters on it.",
    "Whenever one or more +1/+1 counters are put on another non-Hydra creature you control, put a +1/+1 counter on this creature."
  ]

def wiltLeafLiege : CardDef :=
  fromOracle [
    "Wilt-Leaf Liege",
    "{1}{G/W}{G/W}{G/W}",
    "Creature — Elf Knight",
    "4/4",
    "({G/W} can be paid with either {G} or {W}.)",
    "Other green creatures you control get +1/+1.",
    "Other white creatures you control get +1/+1.",
    "If a spell or ability an opponent controls causes you to discard this card, put it onto the battlefield instead of putting it into your graveyard."
  ]

def wishclawTalisman : CardDef :=
  fromOracle [
    "Wishclaw Talisman",
    "{1}{B}",
    "Artifact",
    "This artifact enters with three wish counters on it.",
    "{1}, {T}, Remove a wish counter from this artifact: Search your library for a card, put it into your hand, then shuffle. An opponent gains control of this artifact. Activate only during your turn."
  ]

def witnessProtection : CardDef :=
  fromOracle [
    "Witness Protection",
    "{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature loses all abilities and is a green and white Citizen creature with base power and toughness 1/1 named Legitimate Businessperson. (It loses all other colors, card types, creature types, and names.)"
  ]

def zimoneParadoxSculptor : CardDef :=
  fromOracle [
    "Zimone, Paradox Sculptor",
    "{2}{G}{U}",
    "Legendary Creature — Human Wizard",
    "1/4",
    "At the beginning of combat on your turn, put a +1/+1 counter on each of up to two target creatures you control.",
    "{G}{U}, {T}: Double the number of each kind of counter on up to two target creatures and/or artifacts you control."
  ]

def zulAshurLichLord : CardDef :=
  fromOracle [
    "Zul Ashur, Lich Lord",
    "{1}{B}",
    "Legendary Creature — Zombie Warlock",
    "2/2",
    "Ward—Pay 2 life. (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays 2 life.)",
    "{T}: You may cast target Zombie creature card from your graveyard this turn."
  ]

/-- Every unique playable card in *Magic: The Gathering Foundations* (FDN). -/
@[irreducible, noinline] def foundationsCards : Array CardDef := #[
  abrade,
  abyssalHarvester,
  adamantWill,
  adaptiveAutomaton,
  adventuringGear,
  aegisTurtle,
  aetherize,
  affectionateIndrik,
  aggressiveMammoth,
  ajanisPridemate,
  ajaniCallerOfThePride,
  aleshaWhoLaughsAtFate,
  ambushWolf,
  anOfferYouCantRefuse,
  ancestorDragon,
  angelOfFinality,
  angelOfVitality,
  angelicDestiny,
  angelicEdict,
  anthemOfChampions,
  apothecaryStomper,
  arahboTheFirstFang,
  arbiterOfWoe,
  arcaneEpiphany,
  arcanisTheOmnipotent,
  archmageOfRunes,
  archwayAngel,
  armasaurGuide,
  ashrootAnimist,
  aureliaTheWarleader,
  authorityOfTheConsuls,
  axgardCavalry,
  ayliEternalPilgrim,
  azoriusGuildgate,
  bakeIntoAPie,
  ballLightning,
  ballyrushBanneret,
  balmorBattlemageCaptain,
  banishingLight,
  bannerOfKinship,
  basiliskCollar,
  battleRattleShaman,
  battlesongBerserker,
  bearCub,
  beastKinRanger,
  bigfinBouncer,
  billowingShriekmass,
  biogenicUpgrade,
  bishopsSoldier,
  biteDown,
  blanchwoodArmor,
  blasphemousEdict,
  bloodfellCaves,
  bloodthirstyConqueror,
  bloodtitheCollector,
  blossomingSands,
  boltBend,
  boltwave,
  borosCharm,
  borosGuildgate,
  brasssBounty,
  brazenScourge,
  brinebornCutthroat,
  brokenWings,
  bulkUp,
  burglarRat,
  burnishedHart,
  burrogBefuddler,
  burstLightning,
  bushwhack,
  cacklingProwler,
  campusGuide,
  cancel,
  carnelianOrbOfDragonkind,
  catCollector,
  catharCommando,
  celestialArmor,
  cemeteryRecruitment,
  cephalidInkmage,
  chandraFlameshaper,
  charmingPrince,
  chartACourse,
  circuitousRoute,
  clawsOut,
  clinquantSkymage,
  cloudblazer,
  confiscate,
  consumingAberration,
  corsairCaptain,
  courageousGoblin,
  cracklingCyclops,
  crashThrough,
  crawlingBarrens,
  crosswayTroublemakers,
  crowOfDarkTidings,
  crusaderOfOdric,
  cryptFeaster,
  crypticCaves,
  crystalBarricade,
  cultivatorsCaravan,
  curatorOfDestinies,
  darksteelColossus,
  dauntlessVeteran,
  dawnwingMarshal,
  dayOfJudgment,
  dazzlingAngel,
  deadlyBrew,
  deadlyPlot,
  deadlyRiposte,
  deathBaron,
  deathmark,
  demolitionField,
  demonicPact,
  desecrationDemon,
  devoutDecree,
  diamondMare,
  dictateOfKruphix,
  dimirGuildgate,
  diregrafGhoul,
  disenchant,
  dismalBackwater,
  diveDown,
  divineResilience,
  doublingSeason,
  dragonFodder,
  dragonMage,
  dragonTrainer,
  dragonlordsServant,
  dragonmasterOutcast,
  drakeHatcher,
  drakusethMawOfFlames,
  dreadSummons,
  dreadwingScavenger,
  driverOfTheDead,
  drogskolReaver,
  dropkickBomber,
  druidOfTheCowl,
  dryadMilitant,
  duress,
  dwynensElite,
  dwynenGiltLeafDaen,
  eagerTrufflesnout,
  eatenAlive,
  eatenByPiranhas,
  electroduplicate,
  elementalistAdept,
  elendaSaintOfDusk,
  elfswornGiant,
  elspethsSmite,
  elvishArchdruid,
  elvishRegrower,
  empyreanEagle,
  enigmaDrake,
  eruditeWizard,
  essenceScatter,
  etaliPrimalStorm,
  evolvingWilds,
  exclusionMage,
  exemplarOfLight,
  expeditionMap,
  exsanguinate,
  extravagantReplication,
  faebloomTrick,
  fakeYourOwnDeath,
  fanaticalFirebrand,
  feedTheSwarm,
  feldonsCane,
  felidarCub,
  felidarRetreat,
  felidarSavior,
  fellingBlow,
  fiendishPanda,
  fierceEmpath,
  fieryAnnihilation,
  finaleOfRevelation,
  fireElemental,
  firebrandArcher,
  fireshrieker,
  firespitterWhelp,
  fishingPole,
  flamewakePhoenix,
  flashfreeze,
  fleetingDistraction,
  fleetingFlight,
  fogBank,
  forest,
  frenziedGoblin,
  fumigate,
  fynnTheFangbearer,
  garnaBloodfistOfKeld,
  garruksUprising,
  gateColossus,
  gatekeeperOfMalakir,
  gatewaySneak,
  genesisWave,
  ghaltaPrimalHunger,
  ghituLavarunner,
  giadaFontOfHope,
  giantCindermaw,
  giantGrowth,
  gigantosaurus,
  gildedLotus,
  gleamingBarrier,
  gnarlbackRhino,
  gnarlidColony,
  goblinBoarders,
  goblinFirebomb,
  goblinNegotiation,
  goblinOriflamme,
  goblinSmuggler,
  goblinSurprise,
  goldveinPick,
  golgariGuildgate,
  goodFortuneUnicorn,
  gorehornRaider,
  grapplingKraken,
  gratuitousViolence,
  growFromTheAshes,
  gruulGuildgate,
  guardedHeir,
  gutlessPlunderer,
  guttersnipe,
  halanaAndAlenaPartners,
  harbingerOfTheTides,
  hareApparent,
  harmlessOffering,
  healersHawk,
  heartfireImmolator,
  hedronArchive,
  helpfulHunter,
  heraldOfEternalDawn,
  heraldOfFaith,
  heraldicBanner,
  herosDownfall,
  heroesBane,
  heroicReinforcements,
  hidetsugusSecondRite,
  highFaeTrickster,
  highSocietyHunter,
  highbornVampire,
  hinterlandSanctifier,
  hoardingDragon,
  homunculusHorde,
  hungryGhoul,
  icewindElemental,
  immersturmPredator,
  impactTremors,
  imperiousPerfect,
  imprisonedInTheMoon,
  incineratingBlast,
  infernalVessel,
  infestationSage,
  ingeniousLeonin,
  inspirationFromBeyond,
  inspiringCall,
  inspiringOverseer,
  inspiringPaladin,
  intoTheRoil,
  involuntaryEmployment,
  island,
  izzetGuildgate,
  jazalGoldmane,
  joragaInvocation,
  joustThrough,
  juggernaut,
  jungleHollow,
  kaitoCunningInfiltrator,
  kalastriaHighborn,
  karganDragonrider,
  kellanPlanarTrailblazer,
  kindledFury,
  kioraTheRisingTide,
  kitesailCorsair,
  knightOfGrace,
  knightOfMalice,
  komaWorldEater,
  krenkoMobBoss,
  kykarZephyrAwakener,
  lathlissDragonQueen,
  lathrilBladeOfTheElves,
  leoninSkyhunter,
  leoninVanguard,
  leylineAxe,
  lightshellDuo,
  lilianaDreadhordeGeneral,
  lindenTheSteadfastQueen,
  llanowarElves,
  lootExuberantExplorer,
  luminousRebuke,
  lunarInsight,
  lyraDawnbringer,
  maalfeldTwins,
  macabreWaltz,
  maelstromPulse,
  magnigothSentry,
  makeYourMove,
  makeAStand,
  maraudingBlightPriest,
  massacreWurm,
  mazesEnd,
  mazemindTome,
  mentorOfTheMeek,
  meteorGolem,
  micromancer,
  midnightReaper,
  midnightSnack,
  mildManneredLibrarian,
  mindsparker,
  mischievousMystic,
  mischievousPup,
  mockingSprite,
  moldAdder,
  momentOfCraving,
  momentOfTriumph,
  mortify,
  mossbornHydra,
  mountain,
  muldrothaTheGravetide,
  myojinOfNightsReach,
  mysticArchaeologist,
  mysticalTeachings,
  needletoothPack,
  negate,
  nessianHornbeetle,
  newHorizons,
  nineLivesFamiliar,
  nivMizzetVisionary,
  nullpriestOfOblivion,
  obliteratingBolt,
  offerImmortality,
  omniscience,
  opt,
  ordealOfNylea,
  orzhovGuildgate,
  overrun,
  ovikaEnigmaGoliath,
  pacifism,
  painfulQuandary,
  pelakkaWurm,
  perforatingArtist,
  phyrexianArena,
  pilfer,
  piratesCutlass,
  plains,
  prayerOfBinding,
  predatorOoze,
  preposterousProportions,
  pridefulParent,
  primalMight,
  primeSpeakerZegana,
  primevalBounty,
  progenitus,
  pulseTracker,
  pyromancersGoggles,
  quakestriderCeratops,
  quickStudy,
  quickDrawKatana,
  quilledGreatwurm,
  ragingRedcap,
  raiseThePast,
  rakdosGuildgate,
  ramosDragonEngine,
  rampagingBaloths,
  rapaciousDragon,
  ravenousAmulet,
  ravenousGiant,
  reassemblingSkeleton,
  reclamationSage,
  redcapGutterDweller,
  refute,
  regalCaracal,
  releaseTheDogs,
  resoluteReinforcements,
  revengeOfTheRats,
  riseOfTheDarkRealms,
  riteOfReplication,
  riteOfTheDragoncaller,
  riversRebuke,
  roguesPassage,
  rubyDaringTracker,
  ruggedHighlands,
  runAwayTogether,
  runeScarredDemon,
  runeSealedWall,
  sanguineIndulgence,
  sanguineSyphoner,
  savageVentmaw,
  savannahLions,
  scavengingOoze,
  scorchingDragonfire,
  scouredBarrens,
  scrawlingCrawler,
  searslicerGoblin,
  secludedCourtyard,
  seekersFolly,
  seismicRupture,
  seizeTheSpoils,
  selesnyaGuildgate,
  selfReflection,
  serraAngel,
  shipwreckDowser,
  shivanDragon,
  simicGuildgate,
  sireOfSevenDeaths,
  skeletonArcher,
  skyknightSquire,
  skyrakerGiant,
  skyshipBuccaneer,
  slagstorm,
  slumberingCerberus,
  snakeskinVeil,
  solemnSimulacrum,
  sorcerousSpyglass,
  soulGuideLantern,
  soulShackledZombie,
  soulstoneSanctuary,
  sowerOfChaos,
  spectralSailor,
  sphinxOfForgottenLore,
  sphinxOfTheFinalWord,
  spinnerOfSouls,
  spitfireLagac,
  springbloomDruid,
  squadRallier,
  stab,
  starlightSnare,
  stasisSnare,
  steelHellkite,
  stormFleetSpy,
  strixLookout,
  strokeOfMidnight,
  stromkirkBloodthief,
  stromkirkNoble,
  strongboxRaider,
  sunBlessedHealer,
  sureStrike,
  surrakTheHuntCaller,
  suspiciousShambler,
  swabGoblin,
  swamp,
  swiftbladeVindicator,
  swiftfootBoots,
  swiftwaterCliffs,
  sylvanScavenging,
  syrAlinTheLionsClaw,
  tajuruPathwarden,
  tatyovaBenthicDruid,
  taureanMauler,
  teachByExample,
  tempestDjinn,
  templeOfAbandon,
  templeOfDeceit,
  templeOfEnlightenment,
  templeOfEpiphany,
  templeOfMalady,
  templeOfMalice,
  templeOfMystery,
  templeOfPlenty,
  templeOfSilence,
  templeOfTriumph,
  terrorOfMountVelus,
  thinkTwice,
  thornwealdArcher,
  thornwoodFalls,
  thousandYearStorm,
  thrashingBrontodon,
  threeTreeMascot,
  thrillOfPossibility,
  timeStop,
  tinybonesBaubleBurglar,
  tolarianTerror,
  tragicBanshee,
  tranquilCove,
  treetopSnarespinner,
  tributeToHunger,
  trygonPredator,
  twinbladeBlessing,
  twinbladePaladin,
  twinflameTyrant,
  unchartedHaven,
  unchartedVoyage,
  undyingMalice,
  unflinchingCourage,
  unsummon,
  untamedHunger,
  valkyriesCall,
  valorousStance,
  vampireGourmand,
  vampireInterloper,
  vampireNeonate,
  vampireNighthawk,
  vampireSoulcaller,
  vampireSpawn,
  vampiricRites,
  vanguardSeraph,
  vengefulBloodwitch,
  venomConnoisseur,
  viashinoPyromancer,
  vileEntomber,
  vivienReid,
  vizierOfTheMenagerie,
  volleyVeteran,
  voraciousGreatshark,
  wardensOfTheCycle,
  waryThespian,
  wildbornPreserver,
  wildheartInvoker,
  wildwoodScourge,
  wiltLeafLiege,
  windScarredCrag,
  wishclawTalisman,
  witnessProtection,
  youthfulValkyrie,
  zetalpaPrimalDawn,
  zimoneParadoxSculptor,
  zombify,
  zulAshurLichLord
]

end Mtg.Engine.Catalog
