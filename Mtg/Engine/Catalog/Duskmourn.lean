import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Duskmourn: House of Horror catalog

Oracle characteristics for every unique playable card in
*Duskmourn: House of Horror* (DSK). Each new card is defined by its official
Gatherer Oracle text, and every rules line is modeled: no card keeps a line as
printed text. Reprints already defined in earlier catalog modules (the five
basic lands, `Exorcise`, `Leyline of the Void`, `Murder`, `Overlord of the Mistmoors`, `Scorching Dragonfire`, `Sheltered by Ghosts`, `Split Up`, `Terramorphic Expanse`, `The Jolly Balloon Man`, `Withering Torment`, and `Zimone, All-Questioning`) are reused directly.

Source: Gatherer set `DSK` (https://gatherer.wizards.com/sets/DSK; 451 English
printings deduplicating to 276 unique playable Oracle cards: 260 new cards
including 23 Room split cards, plus 16 reprints). When Scryfall does not match
Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def abandonedCampground : CardDef :=
  fromOracle [
    "Abandoned Campground",
    "Land",
    "This land enters tapped unless a player has 13 or less life.",
    "{T}: Add {W} or {U}."
  ]

def abhorrentOculus : CardDef :=
  fromOracle [
    "Abhorrent Oculus",
    "{2}{U}",
    "Creature — Eye",
    "5/5",
    "As an additional cost to cast this spell, exile six cards from your graveyard.",
    "Flying",
    "At the beginning of each opponent's upkeep, manifest dread. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def acrobaticCheerleader : CardDef :=
  fromOracle [
    "Acrobatic Cheerleader",
    "{1}{W}",
    "Creature — Human Survivor",
    "2/2",
    "Survival — At the beginning of your second main phase, if this creature is tapped, put a flying counter on it. This ability triggers only once."
  ]

def altanakTheThriceCalled : CardDef :=
  fromOracle [
    "Altanak, the Thrice-Called",
    "{5}{G}{G}",
    "Legendary Creature — Insect Beast",
    "9/9",
    "Trample",
    "Whenever Altanak becomes the target of a spell or ability an opponent controls, draw a card.",
    "{1}{G}, Discard this card: Return target land card from your graveyard to the battlefield tapped."
  ]

def anthropede : CardDef :=
  fromOracle [
    "Anthropede",
    "{3}{G}",
    "Creature — Insect",
    "3/4",
    "Reach",
    "When this creature enters, you may discard a card or pay {2}. When you do, destroy target Room."
  ]

def appendageAmalgam : CardDef :=
  fromOracle [
    "Appendage Amalgam",
    "{2}{B}",
    "Enchantment Creature — Horror",
    "3/2",
    "Flash",
    "Whenever this creature attacks, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def arabellaAbandonedDoll : CardDef :=
  fromOracle [
    "Arabella, Abandoned Doll",
    "{R}{W}",
    "Legendary Artifact Creature — Toy",
    "1/3",
    "Whenever Arabella attacks, it deals X damage to each opponent and you gain X life, where X is the number of creatures you control with power 2 or less."
  ]

def attackInTheBox : CardDef :=
  fromOracle [
    "Attack-in-the-Box",
    "{3}",
    "Artifact Creature — Toy",
    "2/4",
    "Whenever this creature attacks, you may have it get +4/+0 until end of turn. If you do, sacrifice it at the beginning of the next end step."
  ]

def balemurkLeech : CardDef :=
  fromOracle [
    "Balemurk Leech",
    "{1}{B}",
    "Creature — Leech",
    "2/2",
    "Eerie — Whenever an enchantment you control enters and whenever you fully unlock a Room, each opponent loses 1 life."
  ]

def balustradeWurm : CardDef :=
  fromOracle [
    "Balustrade Wurm",
    "{3}{G}{G}",
    "Creature — Wurm",
    "5/5",
    "This spell can't be countered.",
    "Trample, haste",
    "Delirium — {2}{G}{G}: Return this card from your graveyard to the battlefield with a finality counter on it. Activate only if there are four or more card types among cards in your graveyard and only as a sorcery."
  ]

def baseballBat : CardDef :=
  fromOracle [
    "Baseball Bat",
    "{G}{W}",
    "Artifact — Equipment",
    "When this Equipment enters, attach it to target creature you control.",
    "Equipped creature gets +1/+1.",
    "Whenever equipped creature attacks, tap up to one target creature.",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def bashfulBeastie : CardDef :=
  fromOracle [
    "Bashful Beastie",
    "{4}{G}",
    "Creature — Beast",
    "5/4",
    "When this creature dies, manifest dread. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def bearTrap : CardDef :=
  fromOracle [
    "Bear Trap",
    "{1}",
    "Artifact",
    "Flash",
    "{3}, {T}, Sacrifice this artifact: It deals 3 damage to target creature."
  ]

def beastieBeatdown : CardDef :=
  fromOracle [
    "Beastie Beatdown",
    "{R}{G}",
    "Sorcery",
    "Choose target creature you control and target creature an opponent controls.",
    "Delirium — If there are four or more card types among cards in your graveyard, put two +1/+1 counters on the creature you control.",
    "The creature you control deals damage equal to its power to the creature an opponent controls."
  ]

def bedheadBeastie : CardDef :=
  fromOracle [
    "Bedhead Beastie",
    "{4}{R}{R}",
    "Creature — Beast",
    "5/6",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Mountaincycling {2} ({2}, Discard this card: Search your library for a Mountain card, reveal it, put it into your hand, then shuffle.)"
  ]

def betrayersBargain : CardDef :=
  fromOracle [
    "Betrayer's Bargain",
    "{1}{R}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice a creature or enchantment or pay {2}.",
    "Betrayer's Bargain deals 5 damage to target creature. If that creature would die this turn, exile it instead."
  ]

def blazemireVerge : CardDef :=
  fromOracle [
    "Blazemire Verge",
    "Land",
    "{T}: Add {B}.",
    "{T}: Add {R}. Activate only if you control a Swamp or a Mountain."
  ]

def bleedingWoods : CardDef :=
  fromOracle [
    "Bleeding Woods",
    "Land",
    "This land enters tapped unless a player has 13 or less life.",
    "{T}: Add {R} or {G}."
  ]

def boilerbilgesRipper : CardDef :=
  fromOracle [
    "Boilerbilges Ripper",
    "{4}{R}",
    "Creature — Human Assassin",
    "4/4",
    "When this creature enters, you may sacrifice another creature or enchantment. When you do, this creature deals 2 damage to any target."
  ]

def bottomlessPoolLockerRoom : CardDef :=
  fromOracle [
    "Bottomless Pool",
    "{U}",
    "Enchantment — Room",
    "When you unlock this door, return up to one target creature to its owner's hand.",
    "//SPLIT//",
    "Locker Room",
    "{4}{U}",
    "Enchantment — Room",
    "Whenever one or more creatures you control deal combat damage to a player, draw a card."
  ]

def breakDownTheDoor : CardDef :=
  fromOracle [
    "Break Down the Door",
    "{2}{G}",
    "Instant",
    "Choose one —",
    "• Exile target artifact.",
    "• Exile target enchantment.",
    "• Manifest dread. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def broodspinner : CardDef :=
  fromOracle [
    "Broodspinner",
    "{B}{G}",
    "Creature — Spider",
    "2/3",
    "Reach",
    "When this creature enters, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "{4}{B}{G}, {T}, Sacrifice this creature: Create a number of 1/1 black and green Insect creature tokens with flying equal to the number of card types among cards in your graveyard."
  ]

def cacklingSlasher : CardDef :=
  fromOracle [
    "Cackling Slasher",
    "{3}{B}",
    "Creature — Human Assassin",
    "3/3",
    "Deathtouch",
    "This creature enters with a +1/+1 counter on it if a creature died this turn."
  ]

def catharticParting : CardDef :=
  fromOracle [
    "Cathartic Parting",
    "{1}{G}",
    "Sorcery",
    "The owner of target artifact or enchantment an opponent controls shuffles it into their library. You may shuffle up to four target cards from your graveyard into your library."
  ]

def cautiousSurvivor : CardDef :=
  fromOracle [
    "Cautious Survivor",
    "{3}{G}",
    "Creature — Elf Survivor",
    "4/4",
    "Survival — At the beginning of your second main phase, if this creature is tapped, you gain 2 life."
  ]

def centralElevatorPromisingStairs : CardDef :=
  fromOracle [
    "Central Elevator",
    "{3}{U}",
    "Enchantment — Room",
    "When you unlock this door, search your library for a Room card that doesn't have the same name as a Room you control, reveal it, put it into your hand, then shuffle.",
    "//SPLIT//",
    "Promising Stairs",
    "{2}{U}",
    "Enchantment — Room",
    "At the beginning of your upkeep, surveil 1. You win the game if there are eight or more different names among unlocked doors of Rooms you control."
  ]

def chainsaw : CardDef :=
  fromOracle [
    "Chainsaw",
    "{1}{R}",
    "Artifact — Equipment",
    "When this Equipment enters, it deals 3 damage to up to one target creature.",
    "Whenever one or more creatures die, put a rev counter on this Equipment.",
    "Equipped creature gets +X/+0, where X is the number of rev counters on this Equipment.",
    "Equip {3}"
  ]

def charredFoyerWarpedSpace : CardDef :=
  fromOracle [
    "Charred Foyer",
    "{3}{R}",
    "Enchantment — Room",
    "At the beginning of your upkeep, exile the top card of your library. You may play it this turn.",
    "//SPLIT//",
    "Warped Space",
    "{4}{R}{R}",
    "Enchantment — Room",
    "Once each turn, you may pay {0} rather than pay the mana cost for a spell you cast from exile."
  ]

def clammyProwler : CardDef :=
  fromOracle [
    "Clammy Prowler",
    "{3}{U}",
    "Enchantment Creature — Horror",
    "2/5",
    "Whenever this creature attacks, another target attacking creature can't be blocked this turn."
  ]

def clockworkPercussionist : CardDef :=
  fromOracle [
    "Clockwork Percussionist",
    "{R}",
    "Artifact Creature — Monkey Toy",
    "1/1",
    "Haste",
    "When this creature dies, exile the top card of your library. You may play it until the end of your next turn."
  ]

def comeBackWrong : CardDef :=
  fromOracle [
    "Come Back Wrong",
    "{2}{B}",
    "Sorcery",
    "Destroy target creature. If a creature card is put into a graveyard this way, return it to the battlefield under your control. Sacrifice it at the beginning of your next end step."
  ]

def communeWithEvil : CardDef :=
  fromOracle [
    "Commune with Evil",
    "{2}{B}",
    "Sorcery",
    "Look at the top four cards of your library. Put one of them into your hand and the rest into your graveyard. You gain 3 life."
  ]

def conductiveMachete : CardDef :=
  fromOracle [
    "Conductive Machete",
    "{4}",
    "Artifact — Equipment",
    "When this Equipment enters, manifest dread, then attach this Equipment to that creature. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)",
    "Equipped creature gets +2/+1.",
    "Equip {4}"
  ]

def coordinatedClobbering : CardDef :=
  fromOracle [
    "Coordinated Clobbering",
    "{G}",
    "Sorcery",
    "Tap one or two target untapped creatures you control. They each deal damage equal to their power to target creature an opponent controls."
  ]

def crackedSkull : CardDef :=
  fromOracle [
    "Cracked Skull",
    "{2}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, look at target player's hand. You may choose a nonland card from it. That player discards that card.",
    "When enchanted creature is dealt damage, destroy it."
  ]

def creepingPeeper : CardDef :=
  fromOracle [
    "Creeping Peeper",
    "{1}{U}",
    "Creature — Eye",
    "2/1",
    "{T}: Add {U}. Spend this mana only to cast an enchantment spell, unlock a door, or turn a permanent face up."
  ]

def cryptidInspector : CardDef :=
  fromOracle [
    "Cryptid Inspector",
    "{2}{G}",
    "Creature — Elf Warrior",
    "2/3",
    "Vigilance",
    "Whenever a face-down permanent you control enters and whenever this creature or another permanent you control is turned face up, put a +1/+1 counter on this creature."
  ]

def cultHealer : CardDef :=
  fromOracle [
    "Cult Healer",
    "{2}{W}",
    "Creature — Human Doctor",
    "3/3",
    "Eerie — Whenever an enchantment you control enters and whenever you fully unlock a Room, this creature gains lifelink until end of turn."
  ]

def cursedRecording : CardDef :=
  fromOracle [
    "Cursed Recording",
    "{2}{R}{R}",
    "Artifact",
    "Whenever you cast an instant or sorcery spell, put a time counter on this artifact. Then if there are seven or more time counters on it, remove those counters and it deals 20 damage to you.",
    "{T}: When you next cast an instant or sorcery spell this turn, copy that spell. You may choose new targets for the copy."
  ]

def cursedWindbreaker : CardDef :=
  fromOracle [
    "Cursed Windbreaker",
    "{2}{U}",
    "Artifact — Equipment",
    "When this Equipment enters, manifest dread, then attach this Equipment to that creature. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)",
    "Equipped creature has flying.",
    "Equip {3}"
  ]

def cynicalLoner : CardDef :=
  fromOracle [
    "Cynical Loner",
    "{1}{B}",
    "Creature — Human Survivor",
    "3/1",
    "This creature can't be blocked by Glimmers.",
    "Survival — At the beginning of your second main phase, if this creature is tapped, you may search your library for a card, put it into your graveyard, then shuffle."
  ]

def daggermawMegalodon : CardDef :=
  fromOracle [
    "Daggermaw Megalodon",
    "{4}{U}{U}",
    "Creature — Shark",
    "5/7",
    "Vigilance",
    "Islandcycling {2} ({2}, Discard this card: Search your library for an Island card, reveal it, put it into your hand, then shuffle.)"
  ]

def dashingBloodsucker : CardDef :=
  fromOracle [
    "Dashing Bloodsucker",
    "{3}{B}",
    "Creature — Vampire Warrior",
    "2/5",
    "Eerie — Whenever an enchantment you control enters and whenever you fully unlock a Room, this creature gets +2/+0 and gains lifelink until end of turn."
  ]

def dazzlingTheaterPropRoom : CardDef :=
  fromOracle [
    "Dazzling Theater",
    "{3}{W}",
    "Enchantment — Room",
    "Creature spells you cast have convoke. (Your creatures can help cast those spells. Each creature you tap while casting a creature spell pays for {1} or one mana of that creature's color.)",
    "//SPLIT//",
    "Prop Room",
    "{2}{W}",
    "Enchantment — Room",
    "Untap each creature you control during each other player's untap step."
  ]

def defiantSurvivor : CardDef :=
  fromOracle [
    "Defiant Survivor",
    "{2}{G}",
    "Creature — Human Survivor",
    "3/2",
    "Survival — At the beginning of your second main phase, if this creature is tapped, manifest dread. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def defiledCryptCadaverLab : CardDef :=
  fromOracle [
    "Defiled Crypt",
    "{3}{B}",
    "Enchantment — Room",
    "Whenever one or more cards leave your graveyard, create a 2/2 black Horror enchantment creature token. This ability triggers only once each turn.",
    "//SPLIT//",
    "Cadaver Lab",
    "{B}",
    "Enchantment — Room",
    "When you unlock this door, return target creature card from your graveyard to your hand."
  ]

def demonicCounsel : CardDef :=
  fromOracle [
    "Demonic Counsel",
    "{1}{B}",
    "Sorcery",
    "Search your library for a Demon card, reveal it, put it into your hand, then shuffle.",
    "Delirium — If there are four or more card types among cards in your graveyard, instead search your library for any card, put it into your hand, then shuffle."
  ]

def derelictAtticWidowsWalk : CardDef :=
  fromOracle [
    "Derelict Attic",
    "{2}{B}",
    "Enchantment — Room",
    "When you unlock this door, you draw two cards and you lose 2 life.",
    "//SPLIT//",
    "Widow's Walk",
    "{3}{B}",
    "Enchantment — Room",
    "Whenever a creature you control attacks alone, it gets +1/+0 and gains deathtouch until end of turn."
  ]

def dissectionTools : CardDef :=
  fromOracle [
    "Dissection Tools",
    "{5}",
    "Artifact — Equipment",
    "When this Equipment enters, manifest dread, then attach this Equipment to that creature.",
    "Equipped creature gets +2/+2 and has deathtouch and lifelink.",
    "Equip—Sacrifice a creature."
  ]

def disturbingMirth : CardDef :=
  fromOracle [
    "Disturbing Mirth",
    "{B}{R}",
    "Enchantment",
    "When this enchantment enters, you may sacrifice another enchantment or creature. If you do, draw two cards.",
    "When you sacrifice this enchantment, manifest dread. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def diversionSpecialist : CardDef :=
  fromOracle [
    "Diversion Specialist",
    "{3}{R}",
    "Creature — Human Warrior",
    "4/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "{1}, Sacrifice another creature or enchantment: Exile the top card of your library. You may play it this turn."
  ]

def dollmakersShopPorcelainGallery : CardDef :=
  fromOracle [
    "Dollmaker's Shop",
    "{1}{W}",
    "Enchantment — Room",
    "Whenever one or more non-Toy creatures you control attack a player, create a 1/1 white Toy artifact creature token.",
    "//SPLIT//",
    "Porcelain Gallery",
    "{4}{W}{W}",
    "Enchantment — Room",
    "Creatures you control have base power and toughness each equal to the number of creatures you control."
  ]

def dontMakeASound : CardDef :=
  fromOracle [
    "Don't Make a Sound",
    "{1}{U}",
    "Instant",
    "Counter target spell unless its controller pays {2}. If they do, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def doomsdayExcruciator : CardDef :=
  fromOracle [
    "Doomsday Excruciator",
    "{B}{B}{B}{B}{B}{B}",
    "Creature — Demon",
    "6/6",
    "Flying",
    "When this creature enters, if it was cast, each player exiles all but the bottom six cards of their library face down.",
    "At the beginning of your upkeep, draw a card."
  ]

def dragToTheRoots : CardDef :=
  fromOracle [
    "Drag to the Roots",
    "{2}{B}{G}",
    "Instant",
    "Delirium — This spell costs {2} less to cast as long as there are four or more card types among cards in your graveyard.",
    "Destroy target nonland permanent."
  ]

def duskmournsDomination : CardDef :=
  fromOracle [
    "Duskmourn's Domination",
    "{4}{U}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "You control enchanted creature.",
    "Enchanted creature gets -3/-0 and loses all abilities."
  ]

def emergeFromTheCocoon : CardDef :=
  fromOracle [
    "Emerge from the Cocoon",
    "{4}{W}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield. You gain 3 life."
  ]

def enduringCourage : CardDef :=
  fromOracle [
    "Enduring Courage",
    "{2}{R}{R}",
    "Enchantment Creature — Dog Glimmer",
    "3/3",
    "Whenever another creature you control enters, it gets +2/+0 and gains haste until end of turn.",
    "When Enduring Courage dies, if it was a creature, return it to the battlefield under its owner's control. It's an enchantment. (It's not a creature.)"
  ]

def enduringCuriosity : CardDef :=
  fromOracle [
    "Enduring Curiosity",
    "{2}{U}{U}",
    "Enchantment Creature — Cat Glimmer",
    "4/3",
    "Flash",
    "Whenever a creature you control deals combat damage to a player, draw a card.",
    "When Enduring Curiosity dies, if it was a creature, return it to the battlefield under its owner's control. It's an enchantment. (It's not a creature.)"
  ]

def enduringInnocence : CardDef :=
  fromOracle [
    "Enduring Innocence",
    "{1}{W}{W}",
    "Enchantment Creature — Sheep Glimmer",
    "2/1",
    "Lifelink",
    "Whenever one or more other creatures you control with power 2 or less enter, draw a card. This ability triggers only once each turn.",
    "When Enduring Innocence dies, if it was a creature, return it to the battlefield under its owner's control. It's an enchantment. (It's not a creature.)"
  ]

def enduringTenacity : CardDef :=
  fromOracle [
    "Enduring Tenacity",
    "{2}{B}{B}",
    "Enchantment Creature — Snake Glimmer",
    "4/3",
    "Whenever you gain life, target opponent loses that much life.",
    "When Enduring Tenacity dies, if it was a creature, return it to the battlefield under its owner's control. It's an enchantment. (It's not a creature.)"
  ]

def enduringVitality : CardDef :=
  fromOracle [
    "Enduring Vitality",
    "{1}{G}{G}",
    "Enchantment Creature — Elk Glimmer",
    "3/3",
    "Vigilance",
    "Creatures you control have \"{T}: Add one mana of any color.\"",
    "When Enduring Vitality dies, if it was a creature, return it to the battlefield under its owner's control. It's an enchantment. (It's not a creature.)"
  ]

def enterTheEnigma : CardDef :=
  fromOracle [
    "Enter the Enigma",
    "{U}",
    "Sorcery",
    "Target creature can't be blocked this turn.",
    "Draw a card."
  ]

def entityTracker : CardDef :=
  fromOracle [
    "Entity Tracker",
    "{2}{U}",
    "Creature — Human Scout",
    "2/3",
    "Flash",
    "Eerie — Whenever an enchantment you control enters and whenever you fully unlock a Room, draw a card."
  ]

def erraticApparition : CardDef :=
  fromOracle [
    "Erratic Apparition",
    "{2}{U}",
    "Creature — Spirit",
    "1/3",
    "Flying, vigilance",
    "Eerie — Whenever an enchantment you control enters and whenever you fully unlock a Room, this creature gets +1/+1 until end of turn."
  ]

def etchedCornfield : CardDef :=
  fromOracle [
    "Etched Cornfield",
    "Land",
    "This land enters tapped unless a player has 13 or less life.",
    "{T}: Add {G} or {W}."
  ]

def etherealArmor : CardDef :=
  fromOracle [
    "Ethereal Armor",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 for each enchantment you control and has first strike."
  ]

def fanaticOfTheHarrowing : CardDef :=
  fromOracle [
    "Fanatic of the Harrowing",
    "{3}{B}",
    "Creature — Human Cleric",
    "2/2",
    "When this creature enters, each player discards a card. If you discarded a card this way, draw a card."
  ]

def fearOfAbduction : CardDef :=
  fromOracle [
    "Fear of Abduction",
    "{4}{W}{W}",
    "Enchantment Creature — Nightmare",
    "5/5",
    "As an additional cost to cast this spell, exile a creature you control.",
    "Flying",
    "When this creature enters, exile target creature an opponent controls.",
    "When this creature leaves the battlefield, put each card exiled with it into its owner's hand."
  ]

def fearOfBeingHunted : CardDef :=
  fromOracle [
    "Fear of Being Hunted",
    "{1}{R}{R}",
    "Enchantment Creature — Nightmare",
    "4/2",
    "Haste",
    "This creature must be blocked if able."
  ]

def fearOfBurningAlive : CardDef :=
  fromOracle [
    "Fear of Burning Alive",
    "{4}{R}{R}",
    "Enchantment Creature — Nightmare",
    "4/4",
    "When this creature enters, it deals 4 damage to each opponent.",
    "Delirium — Whenever a source you control deals noncombat damage to an opponent, if there are four or more card types among cards in your graveyard, this creature deals that amount of damage to target creature that player controls."
  ]

def fearOfExposure : CardDef :=
  fromOracle [
    "Fear of Exposure",
    "{2}{G}",
    "Enchantment Creature — Nightmare",
    "5/4",
    "As an additional cost to cast this spell, tap two untapped creatures and/or lands you control.",
    "Trample"
  ]

def fearOfFailedTests : CardDef :=
  fromOracle [
    "Fear of Failed Tests",
    "{4}{U}",
    "Enchantment Creature — Nightmare",
    "2/7",
    "Whenever this creature deals combat damage to a player, draw that many cards."
  ]

def fearOfFalling : CardDef :=
  fromOracle [
    "Fear of Falling",
    "{3}{U}{U}",
    "Enchantment Creature — Nightmare",
    "4/4",
    "Flying",
    "Whenever this creature attacks, target creature defending player controls gets -2/-0 and loses flying until your next turn."
  ]

def fearOfImmobility : CardDef :=
  fromOracle [
    "Fear of Immobility",
    "{4}{W}",
    "Enchantment Creature — Nightmare",
    "4/4",
    "When this creature enters, tap up to one target creature. If an opponent controls that creature, put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def fearOfImpostors : CardDef :=
  fromOracle [
    "Fear of Impostors",
    "{1}{U}{U}",
    "Enchantment Creature — Nightmare",
    "3/2",
    "Flash",
    "When this creature enters, counter target spell. Its controller manifests dread. (That player looks at the top two cards of their library, then puts one onto the battlefield face down as a 2/2 creature and the other into their graveyard. If it's a creature card, it can be turned face up any time for its mana cost.)"
  ]

def fearOfInfinity : CardDef :=
  fromOracle [
    "Fear of Infinity",
    "{1}{U}{B}",
    "Enchantment Creature — Nightmare",
    "2/2",
    "Flying, lifelink",
    "This creature can't block.",
    "Eerie — Whenever an enchantment you control enters and whenever you fully unlock a Room, you may return this card from your graveyard to your hand."
  ]

def fearOfIsolation : CardDef :=
  fromOracle [
    "Fear of Isolation",
    "{1}{U}",
    "Enchantment Creature — Nightmare",
    "2/3",
    "As an additional cost to cast this spell, return a permanent you control to its owner's hand.",
    "Flying"
  ]

def fearOfLostTeeth : CardDef :=
  fromOracle [
    "Fear of Lost Teeth",
    "{B}",
    "Enchantment Creature — Nightmare",
    "1/1",
    "When this creature dies, it deals 1 damage to any target and you gain 1 life."
  ]

def fearOfMissingOut : CardDef :=
  fromOracle [
    "Fear of Missing Out",
    "{1}{R}",
    "Enchantment Creature — Nightmare",
    "2/3",
    "When this creature enters, discard a card, then draw a card.",
    "Delirium — Whenever this creature attacks for the first time each turn, if there are four or more card types among cards in your graveyard, untap target creature. After this phase, there is an additional combat phase."
  ]

def fearOfSurveillance : CardDef :=
  fromOracle [
    "Fear of Surveillance",
    "{1}{W}",
    "Enchantment Creature — Nightmare",
    "2/2",
    "Vigilance",
    "Whenever this creature attacks, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def fearOfTheDark : CardDef :=
  fromOracle [
    "Fear of the Dark",
    "{4}{B}",
    "Enchantment Creature — Nightmare",
    "5/5",
    "Whenever this creature attacks, if defending player controls no Glimmer creatures, it gains menace and deathtouch until end of turn. (A creature with menace can't be blocked except by two or more creatures.)"
  ]

def finalVengeance : CardDef :=
  fromOracle [
    "Final Vengeance",
    "{B}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice a creature or enchantment.",
    "Exile target creature."
  ]

def fleshBurrower : CardDef :=
  fromOracle [
    "Flesh Burrower",
    "{1}{G}",
    "Creature — Insect",
    "2/2",
    "Deathtouch",
    "Whenever this creature attacks, another target creature you control gains deathtouch until end of turn."
  ]

def floodfarmVerge : CardDef :=
  fromOracle [
    "Floodfarm Verge",
    "Land",
    "{T}: Add {W}.",
    "{T}: Add {U}. Activate only if you control a Plains or an Island."
  ]

def floodpitsDrowner : CardDef :=
  fromOracle [
    "Floodpits Drowner",
    "{1}{U}",
    "Creature — Merfolk",
    "2/1",
    "Flash",
    "Vigilance",
    "When this creature enters, tap target creature an opponent controls and put a stun counter on it.",
    "{1}{U}, {T}: Shuffle this creature and target creature with a stun counter on it into their owners' libraries."
  ]

def foundFootage : CardDef :=
  fromOracle [
    "Found Footage",
    "{1}",
    "Artifact — Clue",
    "You may look at face-down creatures your opponents control any time.",
    "{2}, Sacrifice this artifact: Surveil 2, then draw a card. (To surveil 2, look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def franticStrength : CardDef :=
  fromOracle [
    "Frantic Strength",
    "{2}{G}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and has trample."
  ]

def friendlyGhost : CardDef :=
  fromOracle [
    "Friendly Ghost",
    "{3}{W}",
    "Creature — Spirit",
    "2/4",
    "Flying",
    "When this creature enters, target creature gets +2/+4 until end of turn."
  ]

def friendlyTeddy : CardDef :=
  fromOracle [
    "Friendly Teddy",
    "{2}",
    "Artifact Creature — Bear Toy",
    "2/2",
    "When this creature dies, each player draws a card."
  ]

def funeralRoomAwakeningHall : CardDef :=
  fromOracle [
    "Funeral Room",
    "{2}{B}",
    "Enchantment — Room",
    "Whenever a creature you control dies, each opponent loses 1 life and you gain 1 life.",
    "//SPLIT//",
    "Awakening Hall",
    "{6}{B}{B}",
    "Enchantment — Room",
    "When you unlock this door, return all creature cards from your graveyard to the battlefield."
  ]

def getOut : CardDef :=
  fromOracle [
    "Get Out",
    "{U}{U}",
    "Instant",
    "Choose one —",
    "• Counter target creature or enchantment spell.",
    "• Return one or two target creatures and/or enchantments you own to your hand."
  ]

def ghostVacuum : CardDef :=
  fromOracle [
    "Ghost Vacuum",
    "{1}",
    "Artifact",
    "{T}: Exile target card from a graveyard.",
    "{6}, {T}, Sacrifice this artifact: Put each creature card exiled with this artifact onto the battlefield under your control with a flying counter on it. Each of them is a 1/1 Spirit in addition to its other types. Activate only as a sorcery."
  ]

def ghostlyDancers : CardDef :=
  fromOracle [
    "Ghostly Dancers",
    "{3}{W}{W}",
    "Creature — Spirit",
    "2/5",
    "Flying",
    "When this creature enters, return an enchantment card from your graveyard to your hand or unlock a locked door of a Room you control.",
    "Eerie — Whenever an enchantment you control enters and whenever you fully unlock a Room, create a 3/1 white Spirit creature token with flying."
  ]

def ghostlyKeybearer : CardDef :=
  fromOracle [
    "Ghostly Keybearer",
    "{3}{U}",
    "Creature — Spirit",
    "3/3",
    "Flying",
    "Whenever this creature deals combat damage to a player, unlock a locked door of up to one target Room you control."
  ]

def giveInToViolence : CardDef :=
  fromOracle [
    "Give In to Violence",
    "{1}{B}",
    "Instant",
    "Target creature gets +2/+2 and gains lifelink until end of turn."
  ]

def glassworksShatteredYard : CardDef :=
  fromOracle [
    "Glassworks",
    "{2}{R}",
    "Enchantment — Room",
    "When you unlock this door, this Room deals 4 damage to target creature an opponent controls.",
    "//SPLIT//",
    "Shattered Yard",
    "{4}{R}",
    "Enchantment — Room",
    "At the beginning of your end step, this Room deals 1 damage to each opponent."
  ]

def glimmerSeeker : CardDef :=
  fromOracle [
    "Glimmer Seeker",
    "{2}{W}",
    "Creature — Human Survivor",
    "3/3",
    "Survival — At the beginning of your second main phase, if this creature is tapped, draw a card if you control a Glimmer creature. If you don't control a Glimmer creature, create a 1/1 white Glimmer enchantment creature token."
  ]

def glimmerburst : CardDef :=
  fromOracle [
    "Glimmerburst",
    "{3}{U}",
    "Instant",
    "Draw two cards. Create a 1/1 white Glimmer enchantment creature token."
  ]

def glimmerlight : CardDef :=
  fromOracle [
    "Glimmerlight",
    "{2}",
    "Artifact — Equipment",
    "When this Equipment enters, create a 1/1 white Glimmer enchantment creature token.",
    "Equipped creature gets +1/+1.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def gloomlakeVerge : CardDef :=
  fromOracle [
    "Gloomlake Verge",
    "Land",
    "{T}: Add {U}.",
    "{T}: Add {B}. Activate only if you control an Island or a Swamp."
  ]

def grabThePrize : CardDef :=
  fromOracle [
    "Grab the Prize",
    "{1}{R}",
    "Sorcery",
    "As an additional cost to cast this spell, discard a card.",
    "Draw two cards. If the discarded card wasn't a land card, Grab the Prize deals 2 damage to each opponent."
  ]

def grandEntrywayElegantRotunda : CardDef :=
  fromOracle [
    "Grand Entryway",
    "{1}{W}",
    "Enchantment — Room",
    "When you unlock this door, create a 1/1 white Glimmer enchantment creature token.",
    "//SPLIT//",
    "Elegant Rotunda",
    "{2}{W}",
    "Enchantment — Room",
    "When you unlock this door, put a +1/+1 counter on each of up to two target creatures."
  ]

def graspingLongneck : CardDef :=
  fromOracle [
    "Grasping Longneck",
    "{2}{G}",
    "Enchantment Creature — Horror",
    "4/2",
    "Reach",
    "When this creature dies, you gain 2 life."
  ]

def greenhouseRicketyGazebo : CardDef :=
  fromOracle [
    "Greenhouse",
    "{2}{G}",
    "Enchantment — Room",
    "Lands you control have \"{T}: Add one mana of any color.\"",
    "//SPLIT//",
    "Rickety Gazebo",
    "{3}{G}",
    "Enchantment — Room",
    "When you unlock this door, mill four cards, then return up to two permanent cards from among them to your hand."
  ]

def gremlinTamer : CardDef :=
  fromOracle [
    "Gremlin Tamer",
    "{W}{U}",
    "Creature — Human Scout",
    "2/2",
    "Eerie — Whenever an enchantment you control enters and whenever you fully unlock a Room, create a 1/1 red Gremlin creature token."
  ]

def grievousWound : CardDef :=
  fromOracle [
    "Grievous Wound",
    "{3}{B}{B}",
    "Enchantment — Aura",
    "Enchant player",
    "Enchanted player can't gain life.",
    "Whenever enchanted player is dealt damage, they lose half their life, rounded up."
  ]

def growingDread : CardDef :=
  fromOracle [
    "Growing Dread",
    "{G}{U}",
    "Enchantment",
    "Flash",
    "When this enchantment enters, manifest dread. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)",
    "Whenever you turn a permanent face up, put a +1/+1 counter on it."
  ]

def handThatFeeds : CardDef :=
  fromOracle [
    "Hand That Feeds",
    "{1}{R}",
    "Creature — Mutant",
    "2/2",
    "Delirium — Whenever this creature attacks while there are four or more card types among cards in your graveyard, it gets +2/+0 and gains menace until end of turn. (It can't be blocked except by two or more creatures.)"
  ]

def hardenedEscort : CardDef :=
  fromOracle [
    "Hardened Escort",
    "{2}{W}",
    "Creature — Human Soldier",
    "2/4",
    "Whenever this creature attacks, another target creature you control gets +1/+0 and gains indestructible until end of turn. (Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def hauntedScreen : CardDef :=
  fromOracle [
    "Haunted Screen",
    "{3}",
    "Artifact",
    "{T}: Add {W} or {B}.",
    "{T}, Pay 1 life: Add {G}, {U}, or {R}.",
    "{7}: Put seven +1/+1 counters on this artifact. It becomes a 0/0 Spirit creature in addition to its other types. Activate only once."
  ]

def hauntwoodsShrieker : CardDef :=
  fromOracle [
    "Hauntwoods Shrieker",
    "{1}{G}{G}",
    "Creature — Beast Mutant",
    "3/3",
    "Whenever this creature attacks, manifest dread. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)",
    "{1}{G}: Reveal target face-down permanent. If it's a creature card, you may turn it face up."
  ]

def hedgeShredder : CardDef :=
  fromOracle [
    "Hedge Shredder",
    "{2}{G}{G}",
    "Artifact — Vehicle",
    "5/5",
    "Whenever this Vehicle attacks, you may mill two cards.",
    "Whenever one or more land cards are put into your graveyard from your library, put them onto the battlefield tapped.",
    "Crew 1 (Tap any number of creatures you control with total power 1 or more: This Vehicle becomes an artifact creature until end of turn.)"
  ]

def horridVigor : CardDef :=
  fromOracle [
    "Horrid Vigor",
    "{1}{G}",
    "Instant",
    "Target creature gains deathtouch and indestructible until end of turn."
  ]

def houseCartographer : CardDef :=
  fromOracle [
    "House Cartographer",
    "{1}{G}",
    "Creature — Human Scout Survivor",
    "2/2",
    "Survival — At the beginning of your second main phase, if this creature is tapped, reveal cards from the top of your library until you reveal a land card. Put that card into your hand and the rest on the bottom of your library in a random order."
  ]

def hushwoodVerge : CardDef :=
  fromOracle [
    "Hushwood Verge",
    "Land",
    "{T}: Add {G}.",
    "{T}: Add {W}. Activate only if you control a Forest or a Plains."
  ]

def impossibleInferno : CardDef :=
  fromOracle [
    "Impossible Inferno",
    "{4}{R}",
    "Instant",
    "Impossible Inferno deals 6 damage to target creature.",
    "Delirium — If there are four or more card types among cards in your graveyard, exile the top card of your library. You may play it until the end of your next turn."
  ]

def infernalPhantom : CardDef :=
  fromOracle [
    "Infernal Phantom",
    "{3}{R}",
    "Creature — Spirit",
    "2/3",
    "Eerie — Whenever an enchantment you control enters and whenever you fully unlock a Room, this creature gets +2/+0 until end of turn.",
    "When this creature dies, it deals damage equal to its power to any target."
  ]

def innocuousRat : CardDef :=
  fromOracle [
    "Innocuous Rat",
    "{1}{B}",
    "Creature — Rat",
    "1/1",
    "When this creature dies, manifest dread. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def inquisitiveGlimmer : CardDef :=
  fromOracle [
    "Inquisitive Glimmer",
    "{W}{U}",
    "Enchantment Creature — Fox Glimmer",
    "2/3",
    "Enchantment spells you cast cost {1} less to cast.",
    "Unlock costs you pay cost {1} less."
  ]

def insidiousFungus : CardDef :=
  fromOracle [
    "Insidious Fungus",
    "{G}",
    "Creature — Fungus",
    "1/2",
    "{2}, Sacrifice this creature: Choose one —",
    "• Destroy target artifact.",
    "• Destroy target enchantment.",
    "• Draw a card. Then you may put a land card from your hand onto the battlefield tapped."
  ]

def intrudingSoulrager : CardDef :=
  fromOracle [
    "Intruding Soulrager",
    "{U}{R}",
    "Creature — Spirit",
    "2/2",
    "Vigilance",
    "{T}, Sacrifice a Room: This creature deals 2 damage to each opponent. Draw a card."
  ]

def irreverentGremlin : CardDef :=
  fromOracle [
    "Irreverent Gremlin",
    "{1}{R}",
    "Creature — Gremlin",
    "2/2",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever another creature you control with power 2 or less enters, you may discard a card. If you do, draw a card. Do this only once each turn."
  ]

def jumpScare : CardDef :=
  fromOracle [
    "Jump Scare",
    "{W}",
    "Instant",
    "Until end of turn, target creature gets +2/+2, gains flying, and becomes a Horror enchantment creature in addition to its other types."
  ]

def kaitoBaneOfNightmares : CardDef :=
  fromOracle [
    "Kaito, Bane of Nightmares",
    "{2}{U}{B}",
    "Legendary Planeswalker — Kaito",
    "Ninjutsu {1}{U}{B} ({1}{U}{B}, Return an unblocked attacker you control to hand: Put this card onto the battlefield from your hand tapped and attacking.)",
    "During your turn, as long as Kaito has one or more loyalty counters on him, he's a 3/4 Ninja creature and has hexproof.",
    "+1: You get an emblem with \"Ninjas you control get +1/+1.\"",
    "0: Surveil 2. Then draw a card for each opponent who lost life this turn.",
    "−2: Tap target creature. Put two stun counters on it.",
    "Loyalty: 4"
  ]

def keysToTheHouse : CardDef :=
  fromOracle [
    "Keys to the House",
    "{1}",
    "Artifact",
    "{1}, {T}, Sacrifice this artifact: Search your library for a basic land card, reveal it, put it into your hand, then shuffle.",
    "{3}, {T}, Sacrifice this artifact: Lock or unlock a door of target Room you control. Activate only as a sorcery."
  ]

def killersMask : CardDef :=
  fromOracle [
    "Killer's Mask",
    "{2}{B}",
    "Artifact — Equipment",
    "When this Equipment enters, manifest dread, then attach this Equipment to that creature. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)",
    "Equipped creature has menace.",
    "Equip {2}"
  ]

def konaRescueBeastie : CardDef :=
  fromOracle [
    "Kona, Rescue Beastie",
    "{3}{G}",
    "Legendary Creature — Beast Survivor",
    "4/3",
    "Survival — At the beginning of your second main phase, if Kona is tapped, you may put a permanent card from your hand onto the battlefield."
  ]

def lakesideShack : CardDef :=
  fromOracle [
    "Lakeside Shack",
    "Land",
    "This land enters tapped unless a player has 13 or less life.",
    "{T}: Add {G} or {U}."
  ]

def letsPlayAGame : CardDef :=
  fromOracle [
    "Let's Play a Game",
    "{3}{B}",
    "Sorcery",
    "Delirium — Choose one. If there are four or more card types among cards in your graveyard, choose one or more instead.",
    "• Creatures your opponents control get -1/-1 until end of turn.",
    "• Each opponent discards two cards.",
    "• Each opponent loses 3 life and you gain 3 life."
  ]

def leylineOfHope : CardDef :=
  fromOracle [
    "Leyline of Hope",
    "{2}{W}{W}",
    "Enchantment",
    "If this card is in your opening hand, you may begin the game with it on the battlefield.",
    "If you would gain life, you gain that much life plus 1 instead.",
    "As long as you have at least 7 life more than your starting life total, creatures you control get +2/+2."
  ]

def leylineOfMutation : CardDef :=
  fromOracle [
    "Leyline of Mutation",
    "{2}{G}{G}",
    "Enchantment",
    "If this card is in your opening hand, you may begin the game with it on the battlefield.",
    "You may pay {W}{U}{B}{R}{G} rather than pay the mana cost for spells you cast."
  ]

def leylineOfResonance : CardDef :=
  fromOracle [
    "Leyline of Resonance",
    "{2}{R}{R}",
    "Enchantment",
    "If this card is in your opening hand, you may begin the game with it on the battlefield.",
    "Whenever you cast an instant or sorcery spell that targets only a single creature you control, copy that spell. You may choose new targets for the copy."
  ]

def leylineOfTransformation : CardDef :=
  fromOracle [
    "Leyline of Transformation",
    "{2}{U}{U}",
    "Enchantment",
    "If this card is in your opening hand, you may begin the game with it on the battlefield.",
    "As this enchantment enters, choose a creature type.",
    "Creatures you control are the chosen type in addition to their other types. The same is true for creature spells you control and creature cards you own that aren't on the battlefield."
  ]

def lionheartGlimmer : CardDef :=
  fromOracle [
    "Lionheart Glimmer",
    "{3}{W}{W}",
    "Enchantment Creature — Cat Glimmer",
    "2/5",
    "Ward {2} (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "Whenever you attack, creatures you control get +1/+1 until end of turn."
  ]

def liveOrDie : CardDef :=
  fromOracle [
    "Live or Die",
    "{3}{B}{B}",
    "Instant",
    "Choose one —",
    "• Return target creature card from your graveyard to the battlefield.",
    "• Destroy target creature."
  ]

def livingPhone : CardDef :=
  fromOracle [
    "Living Phone",
    "{2}{W}",
    "Artifact Creature — Toy",
    "2/1",
    "When this creature dies, look at the top five cards of your library. You may reveal a creature card with power 2 or less from among them and put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def malevolentChandelier : CardDef :=
  fromOracle [
    "Malevolent Chandelier",
    "{6}",
    "Artifact Creature — Construct",
    "4/4",
    "Flying",
    "{2}: Put target card from a graveyard on the bottom of its owner's library. Activate only as a sorcery."
  ]

def manifestDread : CardDef :=
  fromOracle [
    "Manifest Dread",
    "{1}{G}",
    "Sorcery",
    "Manifest dread. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def marinaVendrell : CardDef :=
  fromOracle [
    "Marina Vendrell",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Human Warlock",
    "3/5",
    "When Marina Vendrell enters, reveal the top seven cards of your library. Put all enchantment cards from among them into your hand and the rest on the bottom of your library in a random order.",
    "{T}: Lock or unlock a door of target Room you control. Activate only as a sorcery."
  ]

def marinaVendrellsGrimoire : CardDef :=
  fromOracle [
    "Marina Vendrell's Grimoire",
    "{5}{U}",
    "Legendary Artifact — Book",
    "When Marina Vendrell's Grimoire enters, if you cast it, draw five cards.",
    "You have no maximum hand size and don't lose the game for having 0 or less life.",
    "Whenever you gain life, draw that many cards.",
    "Whenever you lose life, discard that many cards. Then if you have no cards in hand, you lose the game."
  ]

def marvinMurderousMimic : CardDef :=
  fromOracle [
    "Marvin, Murderous Mimic",
    "{2}",
    "Legendary Artifact Creature — Toy",
    "2/2",
    "Marvin has all activated abilities of creatures you control that don't have the same name as this creature."
  ]

def meatLockerDrownedDiner : CardDef :=
  fromOracle [
    "Meat Locker",
    "{2}{U}",
    "Enchantment — Room",
    "When you unlock this door, tap up to one target creature and put two stun counters on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "//SPLIT//",
    "Drowned Diner",
    "{3}{U}{U}",
    "Enchantment — Room",
    "When you unlock this door, draw three cards, then discard a card."
  ]

def meathookMassacreIi : CardDef :=
  fromOracle [
    "Meathook Massacre II",
    "{X}{X}{B}{B}{B}{B}",
    "Legendary Enchantment",
    "When Meathook Massacre II enters, each player sacrifices X creatures of their choice.",
    "Whenever a creature you control dies, you may pay 3 life. If you do, return that card under your control with a finality counter on it.",
    "Whenever a creature an opponent controls dies, they may pay 3 life. If they don't, return that card under your control with a finality counter on it."
  ]

def miasmaDemon : CardDef :=
  fromOracle [
    "Miasma Demon",
    "{4}{B}{B}",
    "Creature — Demon",
    "5/4",
    "Flying",
    "When this creature enters, you may discard any number of cards. When you do, up to that many target creatures each get -2/-2 until end of turn."
  ]

def midnightMayhem : CardDef :=
  fromOracle [
    "Midnight Mayhem",
    "{2}{R}{W}",
    "Sorcery",
    "Create three 1/1 red Gremlin creature tokens. Gremlins you control gain menace, lifelink, and haste until end of turn. (A creature with menace can't be blocked except by two or more creatures.)"
  ]

def mirrorRoomFracturedRealm : CardDef :=
  fromOracle [
    "Mirror Room",
    "{2}{U}",
    "Enchantment — Room",
    "When you unlock this door, create a token that's a copy of target creature you control, except it's a Reflection in addition to its other creature types.",
    "//SPLIT//",
    "Fractured Realm",
    "{5}{U}{U}",
    "Enchantment — Room",
    "If a triggered ability of a permanent you control triggers, that ability triggers an additional time."
  ]

def molderingGymWeightRoom : CardDef :=
  fromOracle [
    "Moldering Gym",
    "{2}{G}",
    "Enchantment — Room",
    "When you unlock this door, search your library for a basic land card, put it onto the battlefield tapped, then shuffle.",
    "//SPLIT//",
    "Weight Room",
    "{5}{G}",
    "Enchantment — Room",
    "When you unlock this door, manifest dread, then put three +1/+1 counters on that creature."
  ]

def monstrousEmergence : CardDef :=
  fromOracle [
    "Monstrous Emergence",
    "{1}{G}",
    "Sorcery",
    "As an additional cost to cast this spell, choose a creature you control or reveal a creature card from your hand.",
    "Monstrous Emergence deals damage equal to the power of the creature you chose or the card you revealed to target creature."
  ]

def mostValuableSlayer : CardDef :=
  fromOracle [
    "Most Valuable Slayer",
    "{3}{R}",
    "Creature — Human Warrior",
    "2/4",
    "Whenever you attack, target attacking creature gets +1/+0 and gains first strike until end of turn."
  ]

def murkySewer : CardDef :=
  fromOracle [
    "Murky Sewer",
    "Land",
    "This land enters tapped unless a player has 13 or less life.",
    "{T}: Add {U} or {B}."
  ]

def nashiSearcherInTheDark : CardDef :=
  fromOracle [
    "Nashi, Searcher in the Dark",
    "{U}{B}",
    "Legendary Creature — Rat Ninja Wizard",
    "2/2",
    "Menace",
    "Whenever Nashi deals combat damage to a player, you mill that many cards. You may put any number of legendary and/or enchantment cards from among them into your hand. If you put no cards into your hand this way, put a +1/+1 counter on Nashi."
  ]

def neglectedManor : CardDef :=
  fromOracle [
    "Neglected Manor",
    "Land",
    "This land enters tapped unless a player has 13 or less life.",
    "{T}: Add {W} or {B}."
  ]

def nikoLightOfHope : CardDef :=
  fromOracle [
    "Niko, Light of Hope",
    "{2}{W}{U}",
    "Legendary Creature — Human Wizard",
    "3/4",
    "When Niko enters, create two Shard tokens. (They're enchantments with \"{2}, Sacrifice this token: Scry 1, then draw a card.\")",
    "{2}, {T}: Exile target nonlegendary creature you control. Shards you control become copies of it until the next end step. Return it to the battlefield under its owner's control at the beginning of the next end step."
  ]

def norinSwiftSurvivalist : CardDef :=
  fromOracle [
    "Norin, Swift Survivalist",
    "{R}",
    "Legendary Creature — Human Coward",
    "2/1",
    "Norin can't block.",
    "Whenever a creature you control becomes blocked, you may exile it. You may play that card from exile this turn."
  ]

def nowhereToRun : CardDef :=
  fromOracle [
    "Nowhere to Run",
    "{1}{B}",
    "Enchantment",
    "Flash",
    "When this enchantment enters, target creature an opponent controls gets -3/-3 until end of turn.",
    "Creatures your opponents control can be the targets of spells and abilities as though they didn't have hexproof. Ward abilities of those creatures don't trigger."
  ]

def obliviousBookworm : CardDef :=
  fromOracle [
    "Oblivious Bookworm",
    "{G}{U}",
    "Creature — Human Wizard",
    "2/3",
    "At the beginning of your end step, you may draw a card. If you do, discard a card unless a permanent entered the battlefield face down under your control this turn or you turned a permanent face up this turn."
  ]

def omnivorousFlytrap : CardDef :=
  fromOracle [
    "Omnivorous Flytrap",
    "{2}{G}",
    "Creature — Plant",
    "2/4",
    "Delirium — Whenever this creature enters or attacks, if there are four or more card types among cards in your graveyard, distribute two +1/+1 counters among one or two target creatures. Then if there are six or more card types among cards in your graveyard, double the number of +1/+1 counters on those creatures."
  ]

def optimisticScavenger : CardDef :=
  fromOracle [
    "Optimistic Scavenger",
    "{W}",
    "Creature — Human Scout",
    "1/1",
    "Eerie — Whenever an enchantment you control enters and whenever you fully unlock a Room, put a +1/+1 counter on target creature."
  ]

def orphansOfTheWheat : CardDef :=
  fromOracle [
    "Orphans of the Wheat",
    "{1}{W}",
    "Creature — Human",
    "2/1",
    "Whenever this creature attacks, tap any number of untapped creatures you control. This creature gets +1/+1 until end of turn for each creature tapped this way."
  ]

def osseousSticktwister : CardDef :=
  fromOracle [
    "Osseous Sticktwister",
    "{1}{B}",
    "Artifact Creature — Scarecrow",
    "2/2",
    "Lifelink",
    "Delirium — At the beginning of your end step, if there are four or more card types among cards in your graveyard, each opponent may sacrifice a nonland permanent of their choice or discard a card. Then this creature deals damage equal to its power to each opponent who didn't sacrifice a permanent or discard a card this way."
  ]

def overgrownZealot : CardDef :=
  fromOracle [
    "Overgrown Zealot",
    "{1}{G}",
    "Creature — Elf Druid",
    "0/4",
    "{T}: Add one mana of any color.",
    "{T}: Add two mana of any one color. Spend this mana only to turn permanents face up."
  ]

def overlordOfTheBalemurk : CardDef :=
  fromOracle [
    "Overlord of the Balemurk",
    "{3}{B}{B}",
    "Enchantment Creature — Avatar Horror",
    "5/5",
    "Impending 5—{1}{B} (If you cast this spell for its impending cost, it enters with five time counters and isn't a creature until the last is removed. At the beginning of your end step, remove a time counter from it.)",
    "Whenever this permanent enters or attacks, mill four cards, then you may return a non-Avatar creature card or a planeswalker card from your graveyard to your hand."
  ]

def overlordOfTheBoilerbilges : CardDef :=
  fromOracle [
    "Overlord of the Boilerbilges",
    "{4}{R}{R}",
    "Enchantment Creature — Avatar Horror",
    "5/5",
    "Impending 4—{2}{R}{R} (If you cast this spell for its impending cost, it enters with four time counters and isn't a creature until the last is removed. At the beginning of your end step, remove a time counter from it.)",
    "Whenever this permanent enters or attacks, it deals 4 damage to any target."
  ]

def overlordOfTheFloodpits : CardDef :=
  fromOracle [
    "Overlord of the Floodpits",
    "{3}{U}{U}",
    "Enchantment Creature — Avatar Horror",
    "5/3",
    "Impending 4—{1}{U}{U} (If you cast this spell for its impending cost, it enters with four time counters and isn't a creature until the last is removed. At the beginning of your end step, remove a time counter from it.)",
    "Flying",
    "Whenever this permanent enters or attacks, draw two cards, then discard a card."
  ]

def overlordOfTheHauntwoods : CardDef :=
  fromOracle [
    "Overlord of the Hauntwoods",
    "{3}{G}{G}",
    "Enchantment Creature — Avatar Horror",
    "6/5",
    "Impending 4—{1}{G}{G} (If you cast this spell for its impending cost, it enters with four time counters and isn't a creature until the last is removed. At the beginning of your end step, remove a time counter from it.)",
    "Whenever this permanent enters or attacks, create a tapped colorless land token named Everywhere that is every basic land type."
  ]

def paintersStudioDefacedGallery : CardDef :=
  fromOracle [
    "Painter's Studio",
    "{2}{R}",
    "Enchantment — Room",
    "When you unlock this door, exile the top two cards of your library. You may play them until the end of your next turn.",
    "//SPLIT//",
    "Defaced Gallery",
    "{1}{R}",
    "Enchantment — Room",
    "Whenever you attack, attacking creatures you control get +1/+0 until end of turn."
  ]

def paranormalAnalyst : CardDef :=
  fromOracle [
    "Paranormal Analyst",
    "{1}{U}",
    "Creature — Human Detective",
    "1/3",
    "Whenever you manifest dread, put a card you put into your graveyard this way into your hand."
  ]

def patchedPlaything : CardDef :=
  fromOracle [
    "Patched Plaything",
    "{2}{W}",
    "Artifact Creature — Toy",
    "4/3",
    "Double strike",
    "This creature enters with two -1/-1 counters on it if you cast it from your hand."
  ]

def patchworkBeastie : CardDef :=
  fromOracle [
    "Patchwork Beastie",
    "{G}",
    "Artifact Creature — Beast",
    "3/3",
    "Delirium — This creature can't attack or block unless there are four or more card types among cards in your graveyard.",
    "At the beginning of your upkeep, you may mill a card. (You may put the top card of your library into your graveyard.)"
  ]

def peculiarLighthouse : CardDef :=
  fromOracle [
    "Peculiar Lighthouse",
    "Land",
    "This land enters tapped unless a player has 13 or less life.",
    "{T}: Add {U} or {R}."
  ]

def peerPastTheVeil : CardDef :=
  fromOracle [
    "Peer Past the Veil",
    "{2}{R}{G}",
    "Instant",
    "Discard your hand. Then draw X cards, where X is the number of card types among cards in your graveyard."
  ]

def piggyBank : CardDef :=
  fromOracle [
    "Piggy Bank",
    "{1}{R}",
    "Artifact Creature — Boar Toy",
    "3/2",
    "When this creature dies, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def piranhaFly : CardDef :=
  fromOracle [
    "Piranha Fly",
    "{1}{U}",
    "Creature — Fish Insect",
    "2/1",
    "Flying",
    "This creature enters tapped."
  ]

def popularEgotist : CardDef :=
  fromOracle [
    "Popular Egotist",
    "{2}{B}",
    "Creature — Human Rogue",
    "3/2",
    "{1}{B}, Sacrifice another creature or enchantment: This creature gains indestructible until end of turn. Tap it. (Damage and effects that say \"destroy\" don't destroy it.)",
    "Whenever you sacrifice a permanent, target opponent loses 1 life and you gain 1 life."
  ]

def possessedGoat : CardDef :=
  fromOracle [
    "Possessed Goat",
    "{W}",
    "Creature — Goat",
    "1/1",
    "{3}, Discard a card: Put three +1/+1 counters on this creature and it becomes a black Demon in addition to its other colors and types. Activate only once."
  ]

def pyroclasm : CardDef :=
  fromOracle [
    "Pyroclasm",
    "{1}{R}",
    "Sorcery",
    "Pyroclasm deals 2 damage to each creature."
  ]

def raggedPlaymate : CardDef :=
  fromOracle [
    "Ragged Playmate",
    "{1}{R}",
    "Artifact Creature — Toy",
    "2/2",
    "{1}, {T}: Target creature with power 2 or less can't be blocked this turn."
  ]

def rampagingSoulrager : CardDef :=
  fromOracle [
    "Rampaging Soulrager",
    "{2}{R}",
    "Creature — Spirit",
    "1/4",
    "This creature gets +3/+0 as long as there are two or more unlocked doors among Rooms you control."
  ]

def raucousCarnival : CardDef :=
  fromOracle [
    "Raucous Carnival",
    "Land",
    "This land enters tapped unless a player has 13 or less life.",
    "{T}: Add {R} or {W}."
  ]

def razorkinHordecaller : CardDef :=
  fromOracle [
    "Razorkin Hordecaller",
    "{4}{R}",
    "Creature — Human Clown Berserker",
    "4/4",
    "Haste",
    "Whenever you attack, create a 1/1 red Gremlin creature token."
  ]

def razorkinNeedlehead : CardDef :=
  fromOracle [
    "Razorkin Needlehead",
    "{R}{R}",
    "Creature — Human Assassin",
    "2/2",
    "This creature has first strike during your turn.",
    "Whenever an opponent draws a card, this creature deals 1 damage to them."
  ]

def razortrapGorge : CardDef :=
  fromOracle [
    "Razortrap Gorge",
    "Land",
    "This land enters tapped unless a player has 13 or less life.",
    "{T}: Add {B} or {R}."
  ]

def reluctantRoleModel : CardDef :=
  fromOracle [
    "Reluctant Role Model",
    "{1}{W}",
    "Creature — Human Survivor",
    "2/2",
    "Survival — At the beginning of your second main phase, if this creature is tapped, put a flying, lifelink, or +1/+1 counter on it.",
    "Whenever this creature or another creature you control dies, if it had counters on it, put those counters on up to one target creature."
  ]

def restrictedOfficeLectureHall : CardDef :=
  fromOracle [
    "Restricted Office",
    "{2}{W}{W}",
    "Enchantment — Room",
    "When you unlock this door, destroy all creatures with power 3 or greater.",
    "//SPLIT//",
    "Lecture Hall",
    "{5}{U}{U}",
    "Enchantment — Room",
    "Other permanents you control have hexproof."
  ]

def resurrectedCultist : CardDef :=
  fromOracle [
    "Resurrected Cultist",
    "{2}{B}",
    "Creature — Human Cleric",
    "4/1",
    "Delirium — {2}{B}{B}: Return this card from your graveyard to the battlefield with a finality counter on it. Activate only if there are four or more card types among cards in your graveyard and only as a sorcery. (If a creature with a finality counter on it would die, exile it instead.)"
  ]

def ripSpawnHunter : CardDef :=
  fromOracle [
    "Rip, Spawn Hunter",
    "{2}{G}{W}",
    "Legendary Creature — Human Survivor",
    "4/4",
    "Survival — At the beginning of your second main phase, if Rip is tapped, reveal the top X cards of your library, where X is its power. Put any number of creature and/or Vehicle cards with different powers from among them into your hand. Put the rest on the bottom of your library in a random order."
  ]

def ripchainRazorkin : CardDef :=
  fromOracle [
    "Ripchain Razorkin",
    "{3}{R}",
    "Creature — Human Berserker",
    "5/3",
    "Reach",
    "{2}{R}, Sacrifice a land: Draw a card."
  ]

def riteOfTheMoth : CardDef :=
  fromOracle [
    "Rite of the Moth",
    "{1}{W}{B}{B}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield with a finality counter on it. (If a creature with a finality counter on it would die, exile it instead.)",
    "Flashback {3}{W}{W}{B} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def roaringFurnaceSteamingSauna : CardDef :=
  fromOracle [
    "Roaring Furnace",
    "{1}{R}",
    "Enchantment — Room",
    "When you unlock this door, this Room deals damage equal to the number of cards in your hand to target creature an opponent controls.",
    "//SPLIT//",
    "Steaming Sauna",
    "{3}{U}{U}",
    "Enchantment — Room",
    "You have no maximum hand size.",
    "At the beginning of your end step, draw a card."
  ]

def rootwiseSurvivor : CardDef :=
  fromOracle [
    "Rootwise Survivor",
    "{3}{G}{G}",
    "Creature — Human Survivor",
    "3/4",
    "Haste",
    "Survival — At the beginning of your second main phase, if this creature is tapped, put three +1/+1 counters on up to one target land you control. That land becomes a 0/0 Elemental creature in addition to its other types. It gains haste until your next turn."
  ]

def saviorOfTheSmall : CardDef :=
  fromOracle [
    "Savior of the Small",
    "{3}{W}",
    "Creature — Kor Survivor",
    "3/4",
    "Survival — At the beginning of your second main phase, if this creature is tapped, return target creature card with mana value 3 or less from your graveyard to your hand."
  ]

def saw : CardDef :=
  fromOracle [
    "Saw",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+0.",
    "Whenever equipped creature attacks, you may sacrifice a permanent other than that creature or this Equipment. If you do, draw a card.",
    "Equip {2} ({2}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def sawbladeSkinripper : CardDef :=
  fromOracle [
    "Sawblade Skinripper",
    "{1}{B}{R}",
    "Creature — Human Assassin",
    "3/2",
    "Menace",
    "{2}, Sacrifice another creature or enchantment: Put a +1/+1 counter on this creature.",
    "At the beginning of your end step, if you sacrificed one or more permanents this turn, this creature deals that much damage to any target."
  ]

def sayItsName : CardDef :=
  fromOracle [
    "Say Its Name",
    "{1}{G}",
    "Sorcery",
    "Mill three cards. Then you may return a creature or land card from your graveyard to your hand.",
    "Exile this card and two other cards named Say Its Name from your graveyard: Search your graveyard, hand, and/or library for a card named Altanak, the Thrice-Called and put it onto the battlefield. If you search your library this way, shuffle. Activate only as a sorcery."
  ]

def scrabblingSkullcrab : CardDef :=
  fromOracle [
    "Scrabbling Skullcrab",
    "{U}",
    "Creature — Crab Skeleton",
    "0/3",
    "Eerie — Whenever an enchantment you control enters and whenever you fully unlock a Room, target player mills two cards. (They put the top two cards of their library into their graveyard.)"
  ]

def screamingNemesis : CardDef :=
  fromOracle [
    "Screaming Nemesis",
    "{2}{R}",
    "Creature — Spirit",
    "3/3",
    "Haste",
    "Whenever this creature is dealt damage, it deals that much damage to any other target. If a player is dealt damage this way, they can't gain life for the rest of the game."
  ]

def seizedFromSlumber : CardDef :=
  fromOracle [
    "Seized from Slumber",
    "{4}{W}",
    "Instant",
    "This spell costs {3} less to cast if it targets a tapped creature.",
    "Destroy target creature."
  ]

def shardmagesRescue : CardDef :=
  fromOracle [
    "Shardmage's Rescue",
    "{W}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature you control",
    "As long as this Aura entered this turn, enchanted creature has hexproof.",
    "Enchanted creature gets +1/+1."
  ]

def shepherdingSpirits : CardDef :=
  fromOracle [
    "Shepherding Spirits",
    "{4}{W}{W}",
    "Creature — Spirit",
    "4/5",
    "Flying",
    "Plainscycling {2} ({2}, Discard this card: Search your library for a Plains card, reveal it, put it into your hand, then shuffle.)"
  ]

def shrewdStoryteller : CardDef :=
  fromOracle [
    "Shrewd Storyteller",
    "{1}{G}{W}",
    "Creature — Human Survivor",
    "3/3",
    "Survival — At the beginning of your second main phase, if this creature is tapped, put a +1/+1 counter on target creature."
  ]

def shroudstomper : CardDef :=
  fromOracle [
    "Shroudstomper",
    "{3}{W}{W}{B}{B}",
    "Creature — Elemental",
    "5/5",
    "Deathtouch",
    "Whenever this creature enters or attacks, each opponent loses 2 life. You gain 2 life and draw a card."
  ]

def silentHallcreeper : CardDef :=
  fromOracle [
    "Silent Hallcreeper",
    "{1}{U}",
    "Enchantment Creature — Horror",
    "1/1",
    "This creature can't be blocked.",
    "Whenever this creature deals combat damage to a player, choose one that hasn't been chosen —",
    "• Put two +1/+1 counters on this creature.",
    "• Draw a card.",
    "• This creature becomes a copy of another target creature you control."
  ]

def skullsnapNuisance : CardDef :=
  fromOracle [
    "Skullsnap Nuisance",
    "{U}{B}",
    "Creature — Insect Skeleton",
    "1/4",
    "Flying",
    "Eerie — Whenever an enchantment you control enters and whenever you fully unlock a Room, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def slaveringBranchsnapper : CardDef :=
  fromOracle [
    "Slavering Branchsnapper",
    "{4}{G}{G}",
    "Creature — Lizard",
    "7/6",
    "Trample",
    "Forestcycling {2} ({2}, Discard this card: Search your library for a Forest card, reveal it, put it into your hand, then shuffle.)"
  ]

def smokyLoungeMistySalon : CardDef :=
  fromOracle [
    "Smoky Lounge",
    "{2}{R}",
    "Enchantment — Room",
    "At the beginning of your first main phase, add {R}{R}. Spend this mana only to cast Room spells and unlock doors.",
    "//SPLIT//",
    "Misty Salon",
    "{3}{U}",
    "Enchantment — Room",
    "When you unlock this door, create an X/X blue Spirit creature token with flying, where X is the number of unlocked doors among Rooms you control."
  ]

def spectralSnatcher : CardDef :=
  fromOracle [
    "Spectral Snatcher",
    "{4}{B}{B}",
    "Creature — Spirit",
    "6/5",
    "Ward—Discard a card. (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player discards a card.)",
    "Swampcycling {2} ({2}, Discard this card: Search your library for a Swamp card, reveal it, put it into your hand, then shuffle.)"
  ]

def spineseekerCentipede : CardDef :=
  fromOracle [
    "Spineseeker Centipede",
    "{2}{G}",
    "Creature — Insect",
    "2/1",
    "When this creature enters, search your library for a basic land card, reveal it, put it into your hand, then shuffle.",
    "Delirium — This creature gets +1/+2 and has vigilance as long as there are four or more card types among cards in your graveyard."
  ]

def splitskinDoll : CardDef :=
  fromOracle [
    "Splitskin Doll",
    "{1}{W}",
    "Artifact Creature — Toy",
    "2/1",
    "When this creature enters, draw a card. Then discard a card unless you control another creature with power 2 or less."
  ]

def sporogenicInfection : CardDef :=
  fromOracle [
    "Sporogenic Infection",
    "{1}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, target player sacrifices a creature of their choice other than enchanted creature.",
    "When enchanted creature is dealt damage, destroy it."
  ]

def stalkedResearcher : CardDef :=
  fromOracle [
    "Stalked Researcher",
    "{1}{U}",
    "Creature — Human Wizard",
    "3/3",
    "Defender",
    "Eerie — Whenever an enchantment you control enters and whenever you fully unlock a Room, this creature can attack this turn as though it didn't have defender."
  ]

def stayHiddenStaySilent : CardDef :=
  fromOracle [
    "Stay Hidden, Stay Silent",
    "{1}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, tap enchanted creature.",
    "Enchanted creature doesn't untap during its controller's untap step.",
    "{4}{U}{U}: Shuffle enchanted creature into its owner's library, then manifest dread. Activate only as a sorcery."
  ]

def strangledCemetery : CardDef :=
  fromOracle [
    "Strangled Cemetery",
    "Land",
    "This land enters tapped unless a player has 13 or less life.",
    "{T}: Add {B} or {G}."
  ]

def surgicalSuiteHospitalRoom : CardDef :=
  fromOracle [
    "Surgical Suite",
    "{1}{W}",
    "Enchantment — Room",
    "When you unlock this door, return target creature card with mana value 3 or less from your graveyard to the battlefield.",
    "//SPLIT//",
    "Hospital Room",
    "{3}{W}",
    "Enchantment — Room",
    "Whenever you attack, put a +1/+1 counter on target attacking creature."
  ]

def theMindskinner : CardDef :=
  fromOracle [
    "The Mindskinner",
    "{U}{U}{U}",
    "Legendary Enchantment Creature — Nightmare",
    "10/1",
    "The Mindskinner can't be blocked.",
    "If a source you control would deal damage to an opponent, prevent that damage and each opponent mills that many cards."
  ]

def theRollercrusherRide : CardDef :=
  fromOracle [
    "The Rollercrusher Ride",
    "{X}{2}{R}",
    "Legendary Enchantment",
    "Delirium — If a source you control would deal noncombat damage to a permanent or player while there are four or more card types among cards in your graveyard, it deals double that damage instead.",
    "When The Rollercrusher Ride enters, it deals X damage to each of up to X target creatures."
  ]

def theSwarmweaver : CardDef :=
  fromOracle [
    "The Swarmweaver",
    "{2}{B}{G}",
    "Legendary Artifact Creature — Scarecrow",
    "2/3",
    "When The Swarmweaver enters, create two 1/1 black and green Insect creature tokens with flying.",
    "Delirium — As long as there are four or more card types among cards in your graveyard, Insects and Spiders you control get +1/+1 and have deathtouch."
  ]

def theTaleOfTamiyo : CardDef :=
  fromOracle [
    "The Tale of Tamiyo",
    "{2}{U}",
    "Legendary Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after IV.)",
    "I, II, III - Mill two cards. If two cards that share a card type were milled this way, draw a card and repeat this process.",
    "IV - Exile any number of target instant, sorcery, and/or Tamiyo planeswalker cards from your graveyard. Copy them. You may cast any number of the copies."
  ]

def theWanderingRescuer : CardDef :=
  fromOracle [
    "The Wandering Rescuer",
    "{3}{W}{W}",
    "Legendary Creature — Human Samurai Noble",
    "3/4",
    "Flash",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Double strike",
    "Other tapped creatures you control have hexproof."
  ]

def thornspireVerge : CardDef :=
  fromOracle [
    "Thornspire Verge",
    "Land",
    "{T}: Add {R}.",
    "{T}: Add {G}. Activate only if you control a Mountain or a Forest."
  ]

def threatsAroundEveryCorner : CardDef :=
  fromOracle [
    "Threats Around Every Corner",
    "{3}{G}",
    "Enchantment",
    "When this enchantment enters, manifest dread.",
    "Whenever a face-down permanent you control enters, search your library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def ticketBoothTunnelOfHate : CardDef :=
  fromOracle [
    "Ticket Booth",
    "{2}{R}",
    "Enchantment — Room",
    "When you unlock this door, manifest dread.",
    "//SPLIT//",
    "Tunnel of Hate",
    "{4}{R}{R}",
    "Enchantment — Room",
    "Whenever you attack, target attacking creature gains double strike until end of turn."
  ]

def tobyBeastieBefriender : CardDef :=
  fromOracle [
    "Toby, Beastie Befriender",
    "{2}{W}",
    "Legendary Creature — Human Wizard",
    "1/1",
    "When Toby enters, create a 4/4 white Beast creature token with \"This token can't attack or block alone.\"",
    "As long as you control four or more creature tokens, creature tokens you control have flying."
  ]

def trappedInTheScreen : CardDef :=
  fromOracle [
    "Trapped in the Screen",
    "{2}{W}",
    "Enchantment",
    "Ward {2} (Whenever this enchantment becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)",
    "When this enchantment enters, exile target artifact, creature, or enchantment an opponent controls until this enchantment leaves the battlefield."
  ]

def trialOfAgony : CardDef :=
  fromOracle [
    "Trial of Agony",
    "{R}",
    "Sorcery",
    "Choose two target creatures controlled by the same opponent. That player chooses one of those creatures. Trial of Agony deals 5 damage to that creature, and the other can't block this turn."
  ]

def tunnelSurveyor : CardDef :=
  fromOracle [
    "Tunnel Surveyor",
    "{2}{U}",
    "Creature — Human Detective",
    "2/2",
    "When this creature enters, create a 1/1 white Glimmer enchantment creature token."
  ]

def turnInsideOut : CardDef :=
  fromOracle [
    "Turn Inside Out",
    "{R}",
    "Instant",
    "Target creature gets +3/+0 until end of turn. When it dies this turn, manifest dread. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def twistReality : CardDef :=
  fromOracle [
    "Twist Reality",
    "{1}{U}{U}",
    "Instant",
    "Choose one —",
    "• Counter target spell.",
    "• Manifest dread. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def twitchingDoll : CardDef :=
  fromOracle [
    "Twitching Doll",
    "{1}{G}",
    "Artifact Creature — Spider Toy",
    "2/2",
    "{T}: Add one mana of any color. Put a nest counter on this creature.",
    "{T}, Sacrifice this creature: Create a 2/2 green Spider creature token with reach for each counter on this creature. Activate only as a sorcery."
  ]

def tyvarThePummeler : CardDef :=
  fromOracle [
    "Tyvar, the Pummeler",
    "{1}{G}{G}",
    "Legendary Creature — Elf Warrior",
    "3/3",
    "Tap another untapped creature you control: Tyvar gains indestructible until end of turn. Tap it.",
    "{3}{G}{G}: Creatures you control get +X/+X until end of turn, where X is the greatest power among creatures you control."
  ]

def unableToScream : CardDef :=
  fromOracle [
    "Unable to Scream",
    "{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature loses all abilities and is a Toy artifact creature with base power and toughness 0/2 in addition to its other types.",
    "As long as enchanted creature is face down, it can't be turned face up."
  ]

def undeadSprinter : CardDef :=
  fromOracle [
    "Undead Sprinter",
    "{B}{R}",
    "Creature — Zombie",
    "2/2",
    "Trample, haste",
    "You may cast this card from your graveyard if a non-Zombie creature died this turn. If you do, this creature enters with a +1/+1 counter on it."
  ]

def underTheSkin : CardDef :=
  fromOracle [
    "Under the Skin",
    "{2}{G}",
    "Sorcery",
    "Manifest dread. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)",
    "You may return a permanent card from your graveyard to your hand."
  ]

def underwaterTunnelSlimyAquarium : CardDef :=
  fromOracle [
    "Underwater Tunnel",
    "{U}",
    "Enchantment — Room",
    "When you unlock this door, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "//SPLIT//",
    "Slimy Aquarium",
    "{3}{U}",
    "Enchantment — Room",
    "When you unlock this door, manifest dread, then put a +1/+1 counter on that creature."
  ]

def unholyAnnexRitualChamber : CardDef :=
  fromOracle [
    "Unholy Annex",
    "{2}{B}",
    "Enchantment — Room",
    "At the beginning of your end step, draw a card. If you control a Demon, each opponent loses 2 life and you gain 2 life. Otherwise, you lose 2 life.",
    "//SPLIT//",
    "Ritual Chamber",
    "{3}{B}{B}",
    "Enchantment — Room",
    "When you unlock this door, create a 6/6 black Demon creature token with flying."
  ]

def unidentifiedHovership : CardDef :=
  fromOracle [
    "Unidentified Hovership",
    "{1}{W}{W}",
    "Artifact — Vehicle",
    "2/2",
    "Flying",
    "When this Vehicle enters, exile up to one target creature with toughness 5 or less.",
    "When this Vehicle leaves the battlefield, the exiled card's owner manifests dread.",
    "Crew 1"
  ]

def unnervingGrasp : CardDef :=
  fromOracle [
    "Unnerving Grasp",
    "{2}{U}",
    "Sorcery",
    "Return up to one target nonland permanent to its owner's hand. Manifest dread. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def unsettlingTwins : CardDef :=
  fromOracle [
    "Unsettling Twins",
    "{3}{W}",
    "Creature — Human",
    "2/2",
    "When this creature enters, manifest dread. (Look at the top two cards of your library. Put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def unstoppableSlasher : CardDef :=
  fromOracle [
    "Unstoppable Slasher",
    "{2}{B}",
    "Creature — Zombie Assassin",
    "2/3",
    "Deathtouch",
    "Whenever this creature deals combat damage to a player, they lose half their life, rounded up.",
    "When this creature dies, if it had no counters on it, return it to the battlefield tapped under its owner's control with two stun counters on it."
  ]

def untimelyMalfunction : CardDef :=
  fromOracle [
    "Untimely Malfunction",
    "{1}{R}",
    "Instant",
    "Choose one —",
    "• Destroy target artifact.",
    "• Change the target of target spell or ability with a single target.",
    "• One or two target creatures can't block this turn."
  ]

def unwantedRemake : CardDef :=
  fromOracle [
    "Unwanted Remake",
    "{W}",
    "Instant",
    "Destroy target creature. Its controller manifests dread. (That player looks at the top two cards of their library, then puts one onto the battlefield face down as a 2/2 creature and the other into their graveyard. If it's a creature card, it can be turned face up any time for its mana cost.)"
  ]

def unwillingVessel : CardDef :=
  fromOracle [
    "Unwilling Vessel",
    "{2}{U}",
    "Creature — Human Wizard",
    "3/2",
    "Vigilance",
    "Eerie — Whenever an enchantment you control enters and whenever you fully unlock a Room, put a possession counter on this creature.",
    "When this creature dies, create an X/X blue Spirit creature token with flying, where X is the number of counters on this creature."
  ]

def valgavothsFaithful : CardDef :=
  fromOracle [
    "Valgavoth's Faithful",
    "{B}",
    "Creature — Human Cleric",
    "1/1",
    "{3}{B}, Sacrifice this creature: Return target creature card from your graveyard to the battlefield. Activate only as a sorcery."
  ]

def valgavothsLair : CardDef :=
  fromOracle [
    "Valgavoth's Lair",
    "Enchantment Land",
    "Hexproof",
    "This land enters tapped. As it enters, choose a color.",
    "{T}: Add one mana of the chosen color."
  ]

def valgavothsOnslaught : CardDef :=
  fromOracle [
    "Valgavoth's Onslaught",
    "{X}{X}{G}",
    "Sorcery",
    "Manifest dread X times, then put X +1/+1 counters on each of those creatures. (To manifest dread, look at the top two cards of your library, then put one onto the battlefield face down as a 2/2 creature and the other into your graveyard. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def valgavothTerrorEater : CardDef :=
  fromOracle [
    "Valgavoth, Terror Eater",
    "{6}{B}{B}{B}",
    "Legendary Creature — Elder Demon",
    "9/9",
    "Flying, lifelink",
    "Ward—Sacrifice three nonland permanents.",
    "If a card you didn't control would be put into an opponent's graveyard from anywhere, exile it instead.",
    "During your turn, you may play cards exiled with Valgavoth. If you cast a spell this way, pay life equal to its mana value rather than pay its mana cost."
  ]

def vanishFromSight : CardDef :=
  fromOracle [
    "Vanish from Sight",
    "{3}{U}",
    "Instant",
    "Target nonland permanent's owner puts it on their choice of the top or bottom of their library. Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def vengefulPossession : CardDef :=
  fromOracle [
    "Vengeful Possession",
    "{2}{R}",
    "Sorcery",
    "Gain control of target creature until end of turn. Untap it. It gains haste until end of turn. You may discard a card. If you do, draw a card."
  ]

def veteranSurvivor : CardDef :=
  fromOracle [
    "Veteran Survivor",
    "{W}",
    "Creature — Human Survivor",
    "2/1",
    "Survival — At the beginning of your second main phase, if this creature is tapped, exile up to one target card from a graveyard.",
    "As long as there are three or more cards exiled with this creature, it gets +3/+3 and has hexproof. (It can't be the target of spells or abilities your opponents control.)"
  ]

def viciousClown : CardDef :=
  fromOracle [
    "Vicious Clown",
    "{2}{R}",
    "Creature — Human Clown",
    "2/3",
    "Whenever another creature you control with power 2 or less enters, this creature gets +2/+0 until end of turn."
  ]

def victorValgavothsSeneschal : CardDef :=
  fromOracle [
    "Victor, Valgavoth's Seneschal",
    "{1}{W}{B}",
    "Legendary Creature — Human Warlock",
    "3/3",
    "Eerie — Whenever an enchantment you control enters and whenever you fully unlock a Room, surveil 2 if this is the first time this ability has resolved this turn. If it's the second time, each opponent discards a card. If it's the third time, put a creature card from a graveyard onto the battlefield under your control."
  ]

def vileMutilator : CardDef :=
  fromOracle [
    "Vile Mutilator",
    "{5}{B}{B}",
    "Creature — Demon",
    "6/5",
    "As an additional cost to cast this spell, sacrifice a creature or enchantment.",
    "Flying, trample",
    "When this creature enters, each opponent sacrifices a nontoken enchantment of their choice, then sacrifices a nontoken creature of their choice."
  ]

def violentUrge : CardDef :=
  fromOracle [
    "Violent Urge",
    "{R}",
    "Instant",
    "Target creature gets +1/+0 and gains first strike until end of turn.",
    "Delirium — If there are four or more card types among cards in your graveyard, that creature gains double strike until end of turn."
  ]

def walkInClosetForgottenCellar : CardDef :=
  fromOracle [
    "Walk-In Closet",
    "{2}{G}",
    "Enchantment — Room",
    "You may play lands from your graveyard.",
    "//SPLIT//",
    "Forgotten Cellar",
    "{3}{G}{G}",
    "Enchantment — Room",
    "When you unlock this door, you may cast spells from your graveyard this turn, and if a card would be put into your graveyard from anywhere this turn, exile it instead."
  ]

def waltzOfRage : CardDef :=
  fromOracle [
    "Waltz of Rage",
    "{3}{R}{R}",
    "Sorcery",
    "Target creature you control deals damage equal to its power to each other creature. Until end of turn, whenever a creature you control dies, exile the top card of your library. You may play it until the end of your next turn."
  ]

def waryWatchdog : CardDef :=
  fromOracle [
    "Wary Watchdog",
    "{1}{G}",
    "Creature — Dog",
    "3/1",
    "When this creature enters or dies, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def wickerfolkThresher : CardDef :=
  fromOracle [
    "Wickerfolk Thresher",
    "{3}{G}",
    "Artifact Creature — Scarecrow",
    "5/4",
    "Delirium — Whenever this creature attacks, if there are four or more card types among cards in your graveyard, look at the top card of your library. If it's a land card, you may put it onto the battlefield. If you don't put the card onto the battlefield, put it into your hand."
  ]

def wildfireWickerfolk : CardDef :=
  fromOracle [
    "Wildfire Wickerfolk",
    "{R}{G}",
    "Artifact Creature — Scarecrow",
    "3/2",
    "Haste",
    "Delirium — This creature gets +1/+1 and has trample as long as there are four or more card types among cards in your graveyard."
  ]

def wintersIntervention : CardDef :=
  fromOracle [
    "Winter's Intervention",
    "{1}{B}",
    "Instant",
    "Winter's Intervention deals 2 damage to target creature. You gain 2 life."
  ]

def winterMisanthropicGuide : CardDef :=
  fromOracle [
    "Winter, Misanthropic Guide",
    "{1}{B}{R}{G}",
    "Legendary Creature — Human Warlock",
    "3/4",
    "Ward {2}",
    "At the beginning of your upkeep, each player draws two cards.",
    "Delirium — As long as there are four or more card types among cards in your graveyard, each opponent's maximum hand size is equal to seven minus the number of those card types."
  ]

/-- Every unique playable card in *Duskmourn: House of Horror* (DSK). -/
@[irreducible, noinline] def duskmournCards : Array CardDef := #[
  abandonedCampground,
  abhorrentOculus,
  acrobaticCheerleader,
  altanakTheThriceCalled,
  anthropede,
  appendageAmalgam,
  arabellaAbandonedDoll,
  attackInTheBox,
  balemurkLeech,
  balustradeWurm,
  baseballBat,
  bashfulBeastie,
  bearTrap,
  beastieBeatdown,
  bedheadBeastie,
  betrayersBargain,
  blazemireVerge,
  bleedingWoods,
  boilerbilgesRipper,
  bottomlessPoolLockerRoom,
  breakDownTheDoor,
  broodspinner,
  cacklingSlasher,
  catharticParting,
  cautiousSurvivor,
  centralElevatorPromisingStairs,
  chainsaw,
  charredFoyerWarpedSpace,
  clammyProwler,
  clockworkPercussionist,
  comeBackWrong,
  communeWithEvil,
  conductiveMachete,
  coordinatedClobbering,
  crackedSkull,
  creepingPeeper,
  cryptidInspector,
  cultHealer,
  cursedRecording,
  cursedWindbreaker,
  cynicalLoner,
  daggermawMegalodon,
  dashingBloodsucker,
  dazzlingTheaterPropRoom,
  defiantSurvivor,
  defiledCryptCadaverLab,
  demonicCounsel,
  derelictAtticWidowsWalk,
  dissectionTools,
  disturbingMirth,
  diversionSpecialist,
  dollmakersShopPorcelainGallery,
  dontMakeASound,
  doomsdayExcruciator,
  dragToTheRoots,
  duskmournsDomination,
  emergeFromTheCocoon,
  enduringCourage,
  enduringCuriosity,
  enduringInnocence,
  enduringTenacity,
  enduringVitality,
  enterTheEnigma,
  entityTracker,
  erraticApparition,
  etchedCornfield,
  etherealArmor,
  exorcise,
  fanaticOfTheHarrowing,
  fearOfAbduction,
  fearOfBeingHunted,
  fearOfBurningAlive,
  fearOfExposure,
  fearOfFailedTests,
  fearOfFalling,
  fearOfImmobility,
  fearOfImpostors,
  fearOfInfinity,
  fearOfIsolation,
  fearOfLostTeeth,
  fearOfMissingOut,
  fearOfSurveillance,
  fearOfTheDark,
  finalVengeance,
  fleshBurrower,
  floodfarmVerge,
  floodpitsDrowner,
  forest,
  foundFootage,
  franticStrength,
  friendlyGhost,
  friendlyTeddy,
  funeralRoomAwakeningHall,
  getOut,
  ghostVacuum,
  ghostlyDancers,
  ghostlyKeybearer,
  giveInToViolence,
  glassworksShatteredYard,
  glimmerSeeker,
  glimmerburst,
  glimmerlight,
  gloomlakeVerge,
  grabThePrize,
  grandEntrywayElegantRotunda,
  graspingLongneck,
  greenhouseRicketyGazebo,
  gremlinTamer,
  grievousWound,
  growingDread,
  handThatFeeds,
  hardenedEscort,
  hauntedScreen,
  hauntwoodsShrieker,
  hedgeShredder,
  horridVigor,
  houseCartographer,
  hushwoodVerge,
  impossibleInferno,
  infernalPhantom,
  innocuousRat,
  inquisitiveGlimmer,
  insidiousFungus,
  intrudingSoulrager,
  irreverentGremlin,
  island,
  jumpScare,
  kaitoBaneOfNightmares,
  keysToTheHouse,
  killersMask,
  konaRescueBeastie,
  lakesideShack,
  letsPlayAGame,
  leylineOfHope,
  leylineOfMutation,
  leylineOfResonance,
  leylineOfTheVoid,
  leylineOfTransformation,
  lionheartGlimmer,
  liveOrDie,
  livingPhone,
  malevolentChandelier,
  manifestDread,
  marinaVendrell,
  marinaVendrellsGrimoire,
  marvinMurderousMimic,
  meatLockerDrownedDiner,
  meathookMassacreIi,
  miasmaDemon,
  midnightMayhem,
  mirrorRoomFracturedRealm,
  molderingGymWeightRoom,
  monstrousEmergence,
  mostValuableSlayer,
  mountain,
  murder,
  murkySewer,
  nashiSearcherInTheDark,
  neglectedManor,
  nikoLightOfHope,
  norinSwiftSurvivalist,
  nowhereToRun,
  obliviousBookworm,
  omnivorousFlytrap,
  optimisticScavenger,
  orphansOfTheWheat,
  osseousSticktwister,
  overgrownZealot,
  overlordOfTheBalemurk,
  overlordOfTheBoilerbilges,
  overlordOfTheFloodpits,
  overlordOfTheHauntwoods,
  overlordOfTheMistmoors,
  paintersStudioDefacedGallery,
  paranormalAnalyst,
  patchedPlaything,
  patchworkBeastie,
  peculiarLighthouse,
  peerPastTheVeil,
  piggyBank,
  piranhaFly,
  plains,
  popularEgotist,
  possessedGoat,
  pyroclasm,
  raggedPlaymate,
  rampagingSoulrager,
  raucousCarnival,
  razorkinHordecaller,
  razorkinNeedlehead,
  razortrapGorge,
  reluctantRoleModel,
  restrictedOfficeLectureHall,
  resurrectedCultist,
  ripSpawnHunter,
  ripchainRazorkin,
  riteOfTheMoth,
  roaringFurnaceSteamingSauna,
  rootwiseSurvivor,
  saviorOfTheSmall,
  saw,
  sawbladeSkinripper,
  sayItsName,
  scorchingDragonfire,
  scrabblingSkullcrab,
  screamingNemesis,
  seizedFromSlumber,
  shardmagesRescue,
  shelteredByGhosts,
  shepherdingSpirits,
  shrewdStoryteller,
  shroudstomper,
  silentHallcreeper,
  skullsnapNuisance,
  slaveringBranchsnapper,
  smokyLoungeMistySalon,
  spectralSnatcher,
  spineseekerCentipede,
  splitUp,
  splitskinDoll,
  sporogenicInfection,
  stalkedResearcher,
  stayHiddenStaySilent,
  strangledCemetery,
  surgicalSuiteHospitalRoom,
  swamp,
  terramorphicExpanse,
  theJollyBalloonMan,
  theMindskinner,
  theRollercrusherRide,
  theSwarmweaver,
  theTaleOfTamiyo,
  theWanderingRescuer,
  thornspireVerge,
  threatsAroundEveryCorner,
  ticketBoothTunnelOfHate,
  tobyBeastieBefriender,
  trappedInTheScreen,
  trialOfAgony,
  tunnelSurveyor,
  turnInsideOut,
  twistReality,
  twitchingDoll,
  tyvarThePummeler,
  unableToScream,
  undeadSprinter,
  underTheSkin,
  underwaterTunnelSlimyAquarium,
  unholyAnnexRitualChamber,
  unidentifiedHovership,
  unnervingGrasp,
  unsettlingTwins,
  unstoppableSlasher,
  untimelyMalfunction,
  unwantedRemake,
  unwillingVessel,
  valgavothsFaithful,
  valgavothsLair,
  valgavothsOnslaught,
  valgavothTerrorEater,
  vanishFromSight,
  vengefulPossession,
  veteranSurvivor,
  viciousClown,
  victorValgavothsSeneschal,
  vileMutilator,
  violentUrge,
  walkInClosetForgottenCellar,
  waltzOfRage,
  waryWatchdog,
  wickerfolkThresher,
  wildfireWickerfolk,
  wintersIntervention,
  winterMisanthropicGuide,
  witheringTorment,
  zimoneAllQuestioning
]

end Mtg.Engine.Catalog
