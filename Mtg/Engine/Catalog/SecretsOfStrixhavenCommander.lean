import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Secrets of Strixhaven Commander catalog

Oracle characteristics for every unique card in Secrets of Strixhaven Commander (SOC).
Each new card is defined by its official Gatherer Oracle text, and every rules
line is modeled: no card keeps a line as printed text. Reprints already defined
in earlier catalog modules are reused directly.

Source: Gatherer set `SOC` (https://gatherer.wizards.com/sets/SOC; 426 English
printings deduplicating to 375 unique Oracle cards). When Scryfall does not
match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def abstractPerformance : CardDef :=
  fromOracle [
    "Abstract Performance",
    "{5}{U}",
    "Sorcery",
    "Exile the top four cards of your library in a face-down pile, then exile the top four cards of your library in a face-up pile. An opponent chooses one of those piles. Put that pile into your graveyard. Look at the cards in the other pile. You may cast a spell from among them without paying its mana cost. Put the rest into your hand."
  ]

def advancedReconstruction : CardDef :=
  fromOracle [
    "Advanced Reconstruction",
    "{3}{R}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "At the beginning of your first main phase, mill a card, then exile a card from your graveyard at random. You may play the exiled card this turn.",
    "{1}{R}: Level 2",
    "Whenever one or more cards leave your graveyard, this Class deals 2 damage to each opponent.",
    "{1}{R}: Level 3",
    "Spells you cast from anywhere other than your hand cost {2} less to cast."
  ]

def aetherGale : CardDef :=
  fromOracle [
    "Aether Gale",
    "{3}{U}{U}",
    "Sorcery",
    "Return six target nonland permanents to their owners' hands."
  ]

def ajanisChosen : CardDef :=
  fromOracle [
    "Ajani's Chosen",
    "{2}{W}{W}",
    "Creature — Cat Soldier",
    "3/3",
    "Whenever an enchantment you control enters, create a 2/2 white Cat creature token. If that enchantment is an Aura, you may attach it to the token."
  ]

def alchemistsRefuge : CardDef :=
  fromOracle [
    "Alchemist's Refuge",
    "Land",
    "{T}: Add {C}.",
    "{G}{U}, {T}: You may cast spells this turn as though they had flash."
  ]

def alteredEgo : CardDef :=
  fromOracle [
    "Altered Ego",
    "{X}{2}{G}{U}",
    "Creature — Shapeshifter",
    "0/0",
    "This spell can't be countered.",
    "You may have this creature enter as a copy of any creature on the battlefield, except it enters with X additional +1/+1 counters on it."
  ]

def angelOfIndemnity : CardDef :=
  fromOracle [
    "Angel of Indemnity",
    "{5}{W}",
    "Creature — Angel Warrior",
    "5/5",
    "Flying, lifelink",
    "When this creature enters, return target permanent card with mana value 4 or less from your graveyard to the battlefield.",
    "Encore {6}{W}{W} ({6}{W}{W}, Exile this card from your graveyard: For each opponent, create a token copy that attacks that opponent this turn if able. They gain haste. Sacrifice them at the beginning of the next end step. Activate only as a sorcery.)"
  ]

def angelicDestiny : CardDef :=
  fromOracle [
    "Angelic Destiny",
    "{2}{W}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +4/+4, has flying and first strike, and is an Angel in addition to its other types.",
    "When enchanted creature dies, return this card to its owner's hand."
  ]

def animistsAwakening : CardDef :=
  fromOracle [
    "Animist's Awakening",
    "{X}{G}",
    "Sorcery",
    "Reveal the top X cards of your library. Put all land cards from among them onto the battlefield tapped and the rest on the bottom of your library in a random order.",
    "Spell mastery — If there are two or more instant and/or sorcery cards in your graveyard, untap those lands."
  ]

def aoTheDawnSky : CardDef :=
  fromOracle [
    "Ao, the Dawn Sky",
    "{3}{W}{W}",
    "Legendary Creature — Dragon Spirit",
    "5/4",
    "Flying, vigilance",
    "When Ao dies, choose one —",
    "• Look at the top seven cards of your library. Put any number of nonland permanent cards with total mana value 4 or less from among them onto the battlefield. Put the rest on the bottom of your library in a random order.",
    "• Put two +1/+1 counters on each permanent you control that's a creature or Vehicle."
  ]

def arcaneLighthouse : CardDef :=
  fromOracle [
    "Arcane Lighthouse",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Until end of turn, creatures your opponents control lose hexproof and shroud and can't have hexproof or shroud."
  ]

def archaeomancersMap : CardDef :=
  fromOracle [
    "Archaeomancer's Map",
    "{2}{W}",
    "Artifact",
    "When this artifact enters, search your library for up to two basic Plains cards, reveal them, put them into your hand, then shuffle.",
    "Whenever a land an opponent controls enters, if that player controls more lands than you, you may put a land card from your hand onto the battlefield."
  ]

def archonOfSunsGrace : CardDef :=
  fromOracle [
    "Archon of Sun's Grace",
    "{2}{W}{W}",
    "Creature — Archon",
    "3/4",
    "Flying",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "Pegasus creatures you control have lifelink.",
    "Constellation — Whenever an enchantment you control enters, create a 2/2 white Pegasus creature token with flying."
  ]

def armoredSkyhunter : CardDef :=
  fromOracle [
    "Armored Skyhunter",
    "{3}{W}",
    "Creature — Cat Knight",
    "3/3",
    "Flying",
    "Whenever this creature attacks, look at the top six cards of your library. You may put an Aura or Equipment card from among them onto the battlefield. If an Equipment is put onto the battlefield this way, you may attach it to a creature you control. Put the rest of those cards on the bottom of your library in a random order."
  ]

def assassinsTrophy : CardDef :=
  fromOracle [
    "Assassin's Trophy",
    "{B}{G}",
    "Instant",
    "Destroy target permanent an opponent controls. Its controller may search their library for a basic land card, put it onto the battlefield, then shuffle."
  ]

def atsushiTheBlazingSky : CardDef :=
  fromOracle [
    "Atsushi, the Blazing Sky",
    "{2}{R}{R}",
    "Legendary Creature — Dragon Spirit",
    "4/4",
    "Flying, trample",
    "When Atsushi dies, choose one —",
    "• Exile the top two cards of your library. Until the end of your next turn, you may play those cards.",
    "• Create three Treasure tokens."
  ]

def augustaOrderReturned : CardDef :=
  fromOracle [
    "Augusta, Order Returned",
    "{2}{W}",
    "Legendary Creature — Spirit Advisor",
    "1/3",
    "Flying, vigilance",
    "Whenever Augusta attacks, each player exiles a card from their graveyard. When one or more nonland cards are exiled this way, put that many +1/+1 counters on target attacking creature."
  ]

def awakeningZone : CardDef :=
  fromOracle [
    "Awakening Zone",
    "{2}{G}",
    "Enchantment",
    "At the beginning of your upkeep, you may create a 0/1 colorless Eldrazi Spawn creature token. It has \"Sacrifice this token: Add {C}.\""
  ]

def balefireLiege : CardDef :=
  fromOracle [
    "Balefire Liege",
    "{2}{R/W}{R/W}{R/W}",
    "Creature — Spirit Horror",
    "2/4",
    "Other red creatures you control get +1/+1.",
    "Other white creatures you control get +1/+1.",
    "Whenever you cast a red spell, this creature deals 3 damage to target player or planeswalker.",
    "Whenever you cast a white spell, you gain 3 life."
  ]

def beledrosWitherbloom : CardDef :=
  fromOracle [
    "Beledros Witherbloom",
    "{5}{B}{G}",
    "Legendary Creature — Elder Dragon",
    "4/4",
    "Flying",
    "At the beginning of each upkeep, create a 1/1 black and green Pest creature token with \"When this token dies, you gain 1 life.\"",
    "Pay 10 life: Untap all lands you control. Activate only once each turn."
  ]

def benevolentHydra : CardDef :=
  fromOracle [
    "Benevolent Hydra",
    "{X}{G}{G}",
    "Creature — Hydra",
    "1/1",
    "This creature enters with X +1/+1 counters on it.",
    "If one or more +1/+1 counters would be put on another creature you control, that many plus one +1/+1 counters are put on it instead.",
    "{T}, Remove a +1/+1 counter from this creature: Put a +1/+1 counter on another target creature you control."
  ]

def biomassMutation : CardDef :=
  fromOracle [
    "Biomass Mutation",
    "{X}{G/U}{G/U}",
    "Instant",
    "Creatures you control have base power and toughness X/X until end of turn."
  ]

def bitterthornNissasAnimus : CardDef :=
  fromOracle [
    "Bitterthorn, Nissa's Animus",
    "{3}",
    "Legendary Artifact — Equipment",
    "Living weapon (When this Equipment enters, create a 0/0 black Phyrexian Germ creature token, then attach this to it.)",
    "Equipped creature gets +1/+1.",
    "Whenever equipped creature attacks, you may search your library for a basic land card, put it onto the battlefield tapped, then shuffle.",
    "Equip {3}"
  ]

def blightMound : CardDef :=
  fromOracle [
    "Blight Mound",
    "{2}{B}",
    "Enchantment",
    "Attacking Pests you control get +1/+0 and have menace.",
    "Whenever a nontoken creature you control dies, create a 1/1 black and green Pest creature token with \"When this token dies, you gain 1 life.\""
  ]

def bloodArtist : CardDef :=
  fromOracle [
    "Blood Artist",
    "{1}{B}",
    "Creature — Vampire",
    "0/1",
    "Whenever this creature or another creature dies, target player loses 1 life and you gain 1 life."
  ]

def bloodghast : CardDef :=
  fromOracle [
    "Bloodghast",
    "{B}{B}",
    "Creature — Vampire Spirit",
    "2/1",
    "This creature can't block.",
    "This creature has haste as long as an opponent has 10 or less life.",
    "Landfall — Whenever a land you control enters, you may return this card from your graveyard to the battlefield."
  ]

def blossomingBogbeast : CardDef :=
  fromOracle [
    "Blossoming Bogbeast",
    "{4}{G}",
    "Creature — Beast",
    "3/3",
    "Whenever this creature attacks, you gain 2 life. Then creatures you control gain trample and get +X/+X until end of turn, where X is the amount of life you gained this turn."
  ]

def bojukaBog : CardDef :=
  fromOracle [
    "Bojuka Bog",
    "Land",
    "This land enters tapped.",
    "When this land enters, exile target player's graveyard.",
    "{T}: Add {B}."
  ]

def brassInfiniscope : CardDef :=
  fromOracle [
    "Brass Infiniscope",
    "{4}",
    "Artifact",
    "{T}: Add {C}{C}. When you next cast a spell with {X} in its mana cost this turn, you draw a card and gain half X life, rounded down."
  ]

def breenaTheDemagogue : CardDef :=
  fromOracle [
    "Breena, the Demagogue",
    "{1}{W}{B}",
    "Legendary Creature — Bird Warlock",
    "1/3",
    "Flying",
    "Whenever a player attacks one of your opponents, if that opponent has more life than another of your opponents, that attacking player draws a card and you put two +1/+1 counters on a creature you control."
  ]

def brudicladTelchorEngineer : CardDef :=
  fromOracle [
    "Brudiclad, Telchor Engineer",
    "{4}{U}{R}",
    "Legendary Artifact Creature — Phyrexian Artificer",
    "4/4",
    "Creature tokens you control have haste.",
    "At the beginning of combat on your turn, create a 2/1 blue Phyrexian Myr artifact creature token. Then you may choose a token you control. If you do, each other token you control becomes a copy of that token."
  ]

def cascadeBluffs : CardDef :=
  fromOracle [
    "Cascade Bluffs",
    "Land",
    "{T}: Add {C}.",
    "{U/R}, {T}: Add {U}{U}, {U}{R}, or {R}{R}."
  ]

def casualtiesOfWar : CardDef :=
  fromOracle [
    "Casualties of War",
    "{2}{B}{B}{G}{G}",
    "Sorcery",
    "Choose one or more —",
    "• Destroy target artifact.",
    "• Destroy target creature.",
    "• Destroy target enchantment.",
    "• Destroy target land.",
    "• Destroy target planeswalker."
  ]

def ceaselessConflict : CardDef :=
  fromOracle [
    "Ceaseless Conflict",
    "{3}{W}{W}",
    "Sorcery",
    "Destroy all creatures. Then create a 3/2 red and white Spirit creature token for each nontoken creature you controlled that was destroyed this way."
  ]

def chainsOfCustody : CardDef :=
  fromOracle [
    "Chains of Custody",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "When this Aura enters, exile target nonland permanent an opponent controls until this Aura leaves the battlefield.",
    "Enchanted creature has ward {2}. (Whenever it becomes the target of a spell or ability an opponent controls, counter it unless that player pays {2}.)"
  ]

def changingLoyalty : CardDef :=
  fromOracle [
    "Changing Loyalty",
    "{1}{B}",
    "Enchantment — Aura",
    "Flash",
    "Replicate {2} (When you cast this spell, copy it for each time you paid its replicate cost. You may choose new targets for the copies. Copies become tokens.)",
    "Enchant creature",
    "When enchanted creature dies, return it to the battlefield under your control."
  ]

def claimJumper : CardDef :=
  fromOracle [
    "Claim Jumper",
    "{2}{W}",
    "Creature — Rabbit Mercenary",
    "3/3",
    "Vigilance",
    "When this creature enters, if an opponent controls more lands than you, you may search your library for a Plains card and put it onto the battlefield tapped. Then if an opponent controls more lands than you, repeat this process once. If you search your library this way, shuffle."
  ]

def coerciveImpetus : CardDef :=
  fromOracle [
    "Coercive Impetus",
    "{2}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and is goaded. (It attacks each combat if able and attacks a player other than you if able.)",
    "Whenever enchanted creature attacks, you draw a card and lose 1 life."
  ]

def combatCalligrapher : CardDef :=
  fromOracle [
    "Combat Calligrapher",
    "{3}{W}",
    "Creature — Bird Cleric",
    "3/3",
    "Flying",
    "Inklings can't attack you or planeswalkers you control.",
    "Whenever a player attacks one of your opponents, that attacking player creates a tapped 2/1 white and black Inkling creature token with flying that's attacking that opponent."
  ]

def commandersInsight : CardDef :=
  fromOracle [
    "Commander's Insight",
    "{X}{U}{U}{U}",
    "Instant",
    "Target player draws X cards plus an additional card for each time they've cast a commander from the command zone this game."
  ]

def conspiracyTheorist : CardDef :=
  fromOracle [
    "Conspiracy Theorist",
    "{1}{R}",
    "Creature — Human Shaman",
    "2/2",
    "Whenever this creature attacks, you may pay {1} and discard a card. If you do, draw a card.",
    "Whenever you discard one or more nonland cards, you may exile one of them from your graveyard. If you do, you may cast it this turn."
  ]

def creakwoodLiege : CardDef :=
  fromOracle [
    "Creakwood Liege",
    "{1}{B/G}{B/G}{B/G}",
    "Creature — Horror",
    "2/2",
    "Other black creatures you control get +1/+1.",
    "Other green creatures you control get +1/+1.",
    "At the beginning of your upkeep, you may create a 1/1 black and green Worm creature token."
  ]

def creativeTechnique : CardDef :=
  fromOracle [
    "Creative Technique",
    "{4}{R}",
    "Sorcery",
    "Demonstrate (When you cast this spell, you may copy it. If you do, choose an opponent to also copy it.)",
    "Shuffle your library, then reveal cards from the top of it until you reveal a nonland card. Exile that card and put the rest on the bottom of your library in a random order. You may cast the exiled card without paying its mana cost."
  ]

def cullingRitual : CardDef :=
  fromOracle [
    "Culling Ritual",
    "{2}{B}{G}",
    "Sorcery",
    "Destroy each nonland permanent with mana value 2 or less. Add {B} or {G} for each permanent destroyed this way."
  ]

def curiosityCrafter : CardDef :=
  fromOracle [
    "Curiosity Crafter",
    "{3}{U}",
    "Creature — Bird Wizard",
    "3/3",
    "Flying",
    "You have no maximum hand size.",
    "Whenever a creature token you control deals combat damage to a player, draw a card."
  ]

def curseOfTheSwine : CardDef :=
  fromOracle [
    "Curse of the Swine",
    "{X}{U}{U}",
    "Sorcery",
    "Exile X target creatures. For each creature exiled this way, its controller creates a 2/2 green Boar creature token."
  ]

def danceWithCalamity : CardDef :=
  fromOracle [
    "Dance with Calamity",
    "{7}{R}",
    "Sorcery",
    "Shuffle your library. As many times as you choose, you may exile the top card of your library. If the total mana value of the cards exiled this way is 13 or less, you may cast any number of spells from among those cards without paying their mana costs."
  ]

def darksteelMutation : CardDef :=
  fromOracle [
    "Darksteel Mutation",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature is an Insect artifact creature with base power and toughness 0/1 and has indestructible, and it loses all other abilities, card types, and creature types."
  ]

def deadlyBrew : CardDef :=
  fromOracle [
    "Deadly Brew",
    "{B}{G}",
    "Sorcery",
    "Each player sacrifices a creature or planeswalker of their choice. If you sacrificed a permanent this way, you may return another permanent card from your graveyard to your hand."
  ]

def decisiveDenial : CardDef :=
  fromOracle [
    "Decisive Denial",
    "{G}{U}",
    "Instant",
    "Choose one —",
    "• Target creature you control fights target creature you don't control. (Each deals damage equal to its power to the other.)",
    "• Counter target noncreature spell unless its controller pays {3}."
  ]

def deekahFractalTheorist : CardDef :=
  fromOracle [
    "Deekah, Fractal Theorist",
    "{4}{U}",
    "Legendary Creature — Human Wizard",
    "3/3",
    "Magecraft — Whenever you cast or copy an instant or sorcery spell, create a 0/0 green and blue Fractal creature token. Put X +1/+1 counters on it, where X is that spell's mana value.",
    "{3}{U}: Target creature token can't be blocked this turn."
  ]

def defacingDuskmage : CardDef :=
  fromOracle [
    "Defacing Duskmage",
    "{W}{B}",
    "Creature — Dog Warlock",
    "2/2",
    "Deathtouch",
    "Whenever an opponent draws their second card each turn, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Vandal's Edit",
    "{1}{W}{B}",
    "Instant",
    "Draw two cards. Each player loses 2 life."
  ]

def defilingDaemogoth : CardDef :=
  fromOracle [
    "Defiling Daemogoth",
    "{3}{B}{B}",
    "Creature — Demon",
    "5/4",
    "Menace",
    "Whenever a creature you control deals combat damage to a player, you gain 1 life.",
    "At the beginning of your end step, each opponent loses X life, where X is the amount of life you gained this turn."
  ]

def desolateMire : CardDef :=
  fromOracle [
    "Desolate Mire",
    "Land",
    "{1}, {T}: Add {W}{B}."
  ]

def determinedIteration : CardDef :=
  fromOracle [
    "Determined Iteration",
    "{1}{R}",
    "Enchantment",
    "At the beginning of combat on your turn, populate. The token created this way gains haste. Sacrifice it at the beginning of the next end step. (To populate, create a token that's a copy of a creature token you control.)"
  ]

def dinaEssenceBrewer : CardDef :=
  fromOracle [
    "Dina, Essence Brewer",
    "{1}{B}{G}",
    "Legendary Creature — Dryad Druid",
    "2/3",
    "Whenever you sacrifice a creature, draw a card. This ability triggers only once each turn.",
    "{2}, {T}, Sacrifice another creature: You gain X life and put X +1/+1 counters on target creature you control, where X is the sacrificed creature's power."
  ]

def dinaSoulSteeper : CardDef :=
  fromOracle [
    "Dina, Soul Steeper",
    "{B}{G}",
    "Legendary Creature — Dryad Druid",
    "1/3",
    "Whenever you gain life, each opponent loses 1 life.",
    "{1}, Sacrifice another creature: Dina gets +X/+0 until end of turn, where X is the sacrificed creature's power."
  ]

def dirgurFocusmage : CardDef :=
  fromOracle [
    "Dirgur Focusmage",
    "{2}{U}",
    "Creature — Djinn Monk",
    "1/4",
    "Instant and sorcery spells you cast cost {1} less to cast.",
    "Whenever you cast an instant or sorcery spell with mana value 5 or greater from your hand, this creature becomes prepared.",
    "//PREP//",
    "Braingeyser",
    "{X}{U}{U}",
    "Sorcery",
    "Target player draws X cards."
  ]

def doomwakeGiant : CardDef :=
  fromOracle [
    "Doomwake Giant",
    "{4}{B}",
    "Enchantment Creature — Giant",
    "4/6",
    "Constellation — Whenever this creature or another enchantment you control enters, creatures your opponents control get -1/-1 until end of turn."
  ]

def drumbellower : CardDef :=
  fromOracle [
    "Drumbellower",
    "{2}{W}",
    "Creature — Spirit",
    "2/1",
    "Flying",
    "Untap all creatures you control during each other player's untap step."
  ]

def eccentricPestfinder : CardDef :=
  fromOracle [
    "Eccentric Pestfinder",
    "{2}{B}{G}",
    "Creature — Troll Druid",
    "5/5",
    "Trample",
    "At the beginning of each end step, if you gained life this turn, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Turn Stones",
    "{B}{G}",
    "Sorcery",
    "For each opponent, you create a 1/1 black and green Pest creature token with \"When this token dies, you gain 1 life.\""
  ]

def eidolonOfCountlessBattles : CardDef :=
  fromOracle [
    "Eidolon of Countless Battles",
    "{1}{W}{W}",
    "Enchantment Creature — Spirit",
    "0/0",
    "Bestow {2}{W}{W} (If you cast this card for its bestow cost, it's an Aura spell with enchant creature. It becomes a creature again if it's not attached.)",
    "This creature and enchanted creature each get +1/+1 for each creature you control and +1/+1 for each Aura you control."
  ]

def eiganjoDynastorian : CardDef :=
  fromOracle [
    "Eiganjo Dynastorian",
    "{2}{W}",
    "Creature — Fox Advisor",
    "2/3",
    "Vigilance",
    "Whenever you attack with two or more creatures, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Replenish",
    "{3}{W}",
    "Sorcery",
    "Return all enchantment cards from your graveyard to the battlefield."
  ]

def eldraziConscription : CardDef :=
  fromOracle [
    "Eldrazi Conscription",
    "{8}",
    "Kindred Enchantment — Eldrazi Aura",
    "Enchant creature",
    "Enchanted creature gets +10/+10 and has trample and annihilator 2. (Whenever it attacks, defending player sacrifices two permanents of their choice.)"
  ]

def elementalistsPalette : CardDef :=
  fromOracle [
    "Elementalist's Palette",
    "{3}",
    "Artifact",
    "Whenever you cast a spell with {X} in its mana cost, put two charge counters on this artifact.",
    "{T}: Add one mana of any color.",
    "{T}: Add {C} for each charge counter on this artifact. Spend this mana only on costs that contain {X}."
  ]

def elusiveOtter : CardDef :=
  fromOracle [
    "Elusive Otter",
    "{U}",
    "Creature — Otter",
    "1/1",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "Creatures with power less than this creature's power can't block it.",
    "//ADV//",
    "Grove's Bounty",
    "{X}{G}",
    "Sorcery — Adventure",
    "Distribute X +1/+1 counters among any number of target creatures you control. (Then exile this card. You may cast the creature later from exile.)"
  ]

def emeriaTheSkyRuin : CardDef :=
  fromOracle [
    "Emeria, the Sky Ruin",
    "Land",
    "This land enters tapped.",
    "At the beginning of your upkeep, if you control seven or more Plains, you may return target creature card from your graveyard to the battlefield.",
    "{T}: Add {W}."
  ]

def entrancingMelody : CardDef :=
  fromOracle [
    "Entrancing Melody",
    "{X}{U}{U}",
    "Sorcery",
    "Gain control of target creature with mana value X."
  ]

def erietteOfTheCharmedApple : CardDef :=
  fromOracle [
    "Eriette of the Charmed Apple",
    "{1}{W}{B}",
    "Legendary Creature — Human Warlock",
    "2/4",
    "Each creature that's enchanted by an Aura you control can't attack you or planeswalkers you control.",
    "At the beginning of your end step, each opponent loses X life and you gain X life, where X is the number of Auras you control."
  ]

def eurekaMoment : CardDef :=
  fromOracle [
    "Eureka Moment",
    "{2}{G}{U}",
    "Instant",
    "Draw two cards. You may put a land card from your hand onto the battlefield."
  ]

def excavaTheRisenPast : CardDef :=
  fromOracle [
    "Excava, the Risen Past",
    "{2}{R}{W}",
    "Legendary Creature — Spirit Horse",
    "3/3",
    "Flying, haste",
    "Whenever Excava attacks, return up to one target artifact, creature, or non-Aura enchantment card with mana value 3 or less from your graveyard to the battlefield with a finality counter on it. It's a 1/1 Spirit creature with flying in addition to its other types. (If a creature with a finality counter on it would die, exile it instead.)"
  ]

def expansionAlgorithm : CardDef :=
  fromOracle [
    "Expansion Algorithm",
    "{X}{U}{U}",
    "Sorcery",
    "Proliferate X times. (To proliferate, choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def faerieMastermind : CardDef :=
  fromOracle [
    "Faerie Mastermind",
    "{1}{U}",
    "Creature — Faerie Rogue",
    "2/1",
    "Flash",
    "Flying",
    "Whenever an opponent draws their second card each turn, you draw a card.",
    "{3}{U}: Each player draws a card."
  ]

def faithlessLooting : CardDef :=
  fromOracle [
    "Faithless Looting",
    "{R}",
    "Sorcery",
    "Draw two cards, then discard two cards.",
    "Flashback {2}{R} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def fallenIdeal : CardDef :=
  fromOracle [
    "Fallen Ideal",
    "{2}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has flying and \"Sacrifice a creature: This creature gets +2/+1 until end of turn.\"",
    "When this Aura is put into a graveyard from the battlefield, return it to its owner's hand."
  ]

def fatefulTempest : CardDef :=
  fromOracle [
    "Fateful Tempest",
    "{2}{R}",
    "Sorcery",
    "Council's dilemma — Starting with you, each player votes for past or present. You mill a card for each past vote, then Fateful Tempest deals damage to each opponent equal to the total mana value of cards milled this way. Exile the top card of your library for each present vote. Until the end of your next turn, you may play the exiled cards."
  ]

def feralAppetite : CardDef :=
  fromOracle [
    "Feral Appetite",
    "{2}{G}",
    "Enchantment",
    "Attacking Pests you control get +1/+0 and have deathtouch.",
    "{1}{G}: Exile target card from a graveyard. If a creature card is exiled this way, create a 1/1 black and green Pest creature token with \"When this token dies, you gain 1 life.\""
  ]

def ferrousLake : CardDef :=
  fromOracle [
    "Ferrous Lake",
    "Land",
    "{1}, {T}: Add {U}{R}."
  ]

def festeringThicket : CardDef :=
  fromOracle [
    "Festering Thicket",
    "Land — Swamp Forest",
    "({T}: Add {B} or {G}.)",
    "This land enters tapped.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def firemaneCommando : CardDef :=
  fromOracle [
    "Firemane Commando",
    "{3}{W}",
    "Creature — Angel Soldier",
    "4/3",
    "Flying",
    "Whenever you attack with two or more creatures, draw a card.",
    "Whenever another player attacks with two or more creatures, they draw a card if none of those creatures attacked you."
  ]

def flickeringWard : CardDef :=
  fromOracle [
    "Flickering Ward",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "As this Aura enters, choose a color.",
    "Enchanted creature has protection from the chosen color. This effect doesn't remove this Aura.",
    "{W}: Return this Aura to its owner's hand."
  ]

def floodedGrove : CardDef :=
  fromOracle [
    "Flooded Grove",
    "Land",
    "{T}: Add {C}.",
    "{G/U}, {T}: Add {G}{G}, {G}{U}, or {U}{U}."
  ]

def forgottenAncient : CardDef :=
  fromOracle [
    "Forgotten Ancient",
    "{3}{G}",
    "Creature — Elemental",
    "0/3",
    "Whenever a player casts a spell, you may put a +1/+1 counter on this creature.",
    "At the beginning of your upkeep, you may move any number of +1/+1 counters from this creature onto other creatures."
  ]

def forumFilibuster : CardDef :=
  fromOracle [
    "Forum Filibuster",
    "{3}{W}{W}",
    "Enchantment",
    "At the beginning of your upkeep, create a 2/1 white and black Inkling creature token with flying. When you do, return up to one target Aura or Equipment card from your graveyard to the battlefield attached to that token."
  ]

def fractalHarness : CardDef :=
  fromOracle [
    "Fractal Harness",
    "{X}{2}{G}",
    "Artifact — Equipment",
    "When this Equipment enters, create a 0/0 green and blue Fractal creature token. Put X +1/+1 counters on it and attach this Equipment to it.",
    "Whenever equipped creature attacks, double the number of +1/+1 counters on it.",
    "Equip {2}"
  ]

def fracture : CardDef :=
  fromOracle [
    "Fracture",
    "{W}{B}",
    "Instant",
    "Destroy target artifact, enchantment, or planeswalker."
  ]

def furygaleFlocking : CardDef :=
  fromOracle [
    "Furygale Flocking",
    "{8}{R}{R}",
    "Sorcery",
    "This spell costs {1} less to cast for each instant and sorcery card in your graveyard.",
    "For each opponent, create two 3/3 blue and red Elemental creature tokens with flying that attack that opponent this turn if able. They gain haste until end of turn."
  ]

def galazethPrismari : CardDef :=
  fromOracle [
    "Galazeth Prismari",
    "{2}{U}{R}",
    "Legendary Creature — Elder Dragon",
    "3/4",
    "Flying",
    "When Galazeth Prismari enters, create a Treasure token.",
    "Artifacts you control have \"{T}: Add one mana of any color. Spend this mana only to cast an instant or sorcery spell.\""
  ]

def ghoulishImpetus : CardDef :=
  fromOracle [
    "Ghoulish Impetus",
    "{2}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1, has deathtouch, and is goaded. (It attacks each combat if able and attacks a player other than you if able.)",
    "When enchanted creature dies, return this card to the battlefield at the beginning of the next end step."
  ]

def gildedGoose : CardDef :=
  fromOracle [
    "Gilded Goose",
    "{G}",
    "Creature — Bird",
    "0/2",
    "Flying",
    "When this creature enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "{1}{G}, {T}: Create a Food token.",
    "{T}, Sacrifice a Food: Add one mana of any color."
  ]

def goldspanDragon : CardDef :=
  fromOracle [
    "Goldspan Dragon",
    "{3}{R}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying, haste",
    "Whenever this creature attacks or becomes the target of a spell, create a Treasure token.",
    "Treasures you control have \"{T}, Sacrifice this artifact: Add two mana of any one color.\""
  ]

def goldveinHydra : CardDef :=
  fromOracle [
    "Goldvein Hydra",
    "{X}{G}",
    "Creature — Hydra",
    "0/0",
    "Vigilance, trample, haste",
    "This creature enters with X +1/+1 counters on it.",
    "When this creature dies, create a number of tapped Treasure tokens equal to its power."
  ]

def gormaTheGullet : CardDef :=
  fromOracle [
    "Gorma, the Gullet",
    "{1}{B}{G}",
    "Legendary Creature — Pest Frog",
    "1/1",
    "Lifelink",
    "Whenever another creature you control dies, put a +1/+1 counter on Gorma.",
    "Nontoken creatures you control enter with an additional +1/+1 counter on them for each creature that died under your control this turn."
  ]

def grimBackwoods : CardDef :=
  fromOracle [
    "Grim Backwoods",
    "Land",
    "{T}: Add {C}.",
    "{2}{B}{G}, {T}, Sacrifice a creature: Draw a card."
  ]

def guardianAugmenter : CardDef :=
  fromOracle [
    "Guardian Augmenter",
    "{2}{G}",
    "Creature — Troll Wizard",
    "2/2",
    "Flash",
    "Commander creatures you control get +2/+2.",
    "Commanders you control have hexproof."
  ]

def guardianScalelord : CardDef :=
  fromOracle [
    "Guardian Scalelord",
    "{4}{W}",
    "Creature — Dragon",
    "3/4",
    "Backup 1 (When this creature enters, put a +1/+1 counter on target creature. If that's another creature, it gains the following abilities until end of turn.)",
    "Flying",
    "Whenever this creature attacks, return target nonland permanent card with mana value X or less from your graveyard to the battlefield, where X is this creature's power."
  ]

def guardianOfFaith : CardDef :=
  fromOracle [
    "Guardian of Faith",
    "{1}{W}{W}",
    "Creature — Spirit Knight",
    "3/2",
    "Flash",
    "Vigilance",
    "When this creature enters, any number of other target creatures you control phase out. (Treat them and anything attached to them as though they don't exist until their controller's next turn.)"
  ]

def gyomeMasterChef : CardDef :=
  fromOracle [
    "Gyome, Master Chef",
    "{2}{B}{G}",
    "Legendary Creature — Troll Warlock",
    "5/3",
    "Trample",
    "At the beginning of your end step, create a number of Food tokens equal to the number of nontoken creatures you had enter the battlefield under your control this turn.",
    "{1}, Sacrifice a Food: Target creature gains indestructible until end of turn. Tap it."
  ]

def hallOfOracles : CardDef :=
  fromOracle [
    "Hall of Oracles",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color.",
    "{T}: Put a +1/+1 counter on target creature. Activate only as a sorcery and only if you've cast an instant or sorcery spell this turn."
  ]

def hangarbackWalker : CardDef :=
  fromOracle [
    "Hangarback Walker",
    "{X}{X}",
    "Artifact Creature — Construct",
    "0/0",
    "This creature enters with X +1/+1 counters on it.",
    "When this creature dies, create a 1/1 colorless Thopter artifact creature token with flying for each +1/+1 counter on this creature.",
    "{1}, {T}: Put a +1/+1 counter on this creature."
  ]

def hardenedScales : CardDef :=
  fromOracle [
    "Hardened Scales",
    "{G}",
    "Enchantment",
    "If one or more +1/+1 counters would be put on a creature you control, that many plus one +1/+1 counters are put on it instead."
  ]

def harmonicProdigy : CardDef :=
  fromOracle [
    "Harmonic Prodigy",
    "{1}{R}",
    "Creature — Human Wizard",
    "1/3",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "If a triggered ability of a Shaman or another Wizard you control triggers, that ability triggers an additional time."
  ]

def hatefulEidolon : CardDef :=
  fromOracle [
    "Hateful Eidolon",
    "{B}",
    "Enchantment Creature — Spirit",
    "1/2",
    "Lifelink",
    "Whenever an enchanted creature dies, draw a card for each Aura you controlled that was attached to it."
  ]

def hauntedMire : CardDef :=
  fromOracle [
    "Haunted Mire",
    "Land — Swamp Forest",
    "({T}: Add {B} or {G}.)",
    "This land enters tapped."
  ]

def haywireMite : CardDef :=
  fromOracle [
    "Haywire Mite",
    "{1}",
    "Artifact Creature — Insect",
    "1/1",
    "When this creature dies, you gain 2 life.",
    "{G}, Sacrifice this creature: Exile target noncreature artifact or noncreature enchantment."
  ]

def heraldOfAmity : CardDef :=
  fromOracle [
    "Herald of Amity",
    "{3}{W}",
    "Creature — Griffin",
    "2/2",
    "Flying",
    "When this creature enters, exile the top eight cards of your library. You may cast an Aura spell from among them without paying its mana cost. Then put the rest on the bottom of your library in a random order.",
    "Whenever this creature attacks, it gets +X/+X until end of turn, where X is the number of Auras you control."
  ]

def highMarket : CardDef :=
  fromOracle [
    "High Market",
    "Land",
    "{T}: Add {C}.",
    "{T}, Sacrifice a creature: You gain 1 life."
  ]

def hofriGhostforge : CardDef :=
  fromOracle [
    "Hofri Ghostforge",
    "{3}{R}{W}",
    "Legendary Creature — Dwarf Cleric",
    "4/5",
    "Spirits you control get +1/+1 and have trample and haste.",
    "Whenever another nontoken creature you control dies, exile it. If you do, create a token that's a copy of that creature, except it's a Spirit in addition to its other types and it has \"When this token leaves the battlefield, return the exiled card to its owner's graveyard.\""
  ]

def hydroidKrasis : CardDef :=
  fromOracle [
    "Hydroid Krasis",
    "{X}{G}{U}",
    "Creature — Jellyfish Hydra Beast",
    "0/0",
    "When you cast this spell, you gain half X life and draw half X cards. Round down each time.",
    "Flying, trample",
    "This creature enters with X +1/+1 counters on it."
  ]

def immoralBargain : CardDef :=
  fromOracle [
    "Immoral Bargain",
    "{1}{B}{G}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice X creatures.",
    "Destroy X target nonland permanents."
  ]

def ingeniousProdigy : CardDef :=
  fromOracle [
    "Ingenious Prodigy",
    "{X}{U}",
    "Creature — Human Wizard",
    "0/1",
    "Skulk (This creature can't be blocked by creatures with greater power.)",
    "This creature enters with X +1/+1 counters on it.",
    "At the beginning of your upkeep, if this creature has one or more +1/+1 counters on it, you may remove a +1/+1 counter from it. If you do, draw a card."
  ]

def inkshield : CardDef :=
  fromOracle [
    "Inkshield",
    "{3}{W}{B}",
    "Instant",
    "Prevent all combat damage that would be dealt to you this turn. For each 1 damage prevented this way, create a 2/1 white and black Inkling creature token with flying."
  ]

def inspiredSkypainter : CardDef :=
  fromOracle [
    "Inspired Skypainter",
    "{U}{R}",
    "Creature — Lizard Wizard",
    "2/2",
    "Flying",
    "When this creature enters and whenever one or more creature tokens you control deal combat damage to a player, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Maestro's Gift",
    "{3}{U}{R}",
    "Sorcery",
    "Create a token that's a copy of target creature you control. That token gains haste until end of turn."
  ]

def intermediateChirography : CardDef :=
  fromOracle [
    "Intermediate Chirography",
    "{1}{B}",
    "Enchantment — Class",
    "(Gain the next level as a sorcery to add its ability.)",
    "When this Class enters, create a 2/1 white and black Inkling creature token with flying.",
    "{1}{B}: Level 2",
    "Whenever you lose life for the first time each turn, put a +1/+1 counter on target creature you control.",
    "{2}{B}: Level 3",
    "At the beginning of each end step, if a modified creature died under your control this turn, create a 2/1 white and black Inkling creature token with flying. (Equipment, Auras you control, and counters are modifications.)"
  ]

def jadarGhoulcallerOfNephalia : CardDef :=
  fromOracle [
    "Jadar, Ghoulcaller of Nephalia",
    "{1}{B}",
    "Legendary Creature — Human Wizard",
    "1/1",
    "At the beginning of your end step, if you control no creatures with decayed, create a 2/2 black Zombie creature token with decayed. (It can't block. When it attacks, sacrifice it at end of combat.)"
  ]

def kamiOfAncientLaw : CardDef :=
  fromOracle [
    "Kami of Ancient Law",
    "{1}{W}",
    "Creature — Spirit",
    "2/2",
    "Sacrifice this creature: Destroy target enchantment."
  ]

def kamiOfWhisperedHopes : CardDef :=
  fromOracle [
    "Kami of Whispered Hopes",
    "{2}{G}",
    "Creature — Spirit",
    "1/1",
    "If one or more +1/+1 counters would be put on a permanent you control, that many plus one +1/+1 counters are put on that permanent instead.",
    "{T}: Add X mana of any one color, where X is this creature's power."
  ]

def karmicGuide : CardDef :=
  fromOracle [
    "Karmic Guide",
    "{3}{W}{W}",
    "Creature — Angel Spirit",
    "2/2",
    "Flying, protection from black",
    "Echo {3}{W}{W} (At the beginning of your upkeep, if this came under your control since the beginning of your last upkeep, sacrifice it unless you pay its echo cost.)",
    "When this creature enters, return target creature card from your graveyard to the battlefield."
  ]

def keenDuelist : CardDef :=
  fromOracle [
    "Keen Duelist",
    "{1}{B}",
    "Creature — Human Wizard",
    "2/2",
    "At the beginning of your upkeep, you and target opponent each reveal the top card of your library. You each lose life equal to the mana value of the card revealed by the other player. You each put the card you revealed into your hand."
  ]

def killianDecisiveMentor : CardDef :=
  fromOracle [
    "Killian, Decisive Mentor",
    "{1}{W}{B}",
    "Legendary Creature — Human Warlock",
    "2/3",
    "Whenever an enchantment you control enters, tap up to one target creature and goad it. (Until your next turn, that creature attacks each combat if able and attacks a player other than you if able.)",
    "Whenever one or more creatures that are enchanted by an Aura you control attack, draw a card."
  ]

def killianInkDuelist : CardDef :=
  fromOracle [
    "Killian, Ink Duelist",
    "{W}{B}",
    "Legendary Creature — Human Warlock",
    "2/2",
    "Lifelink",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Spells you cast that target a creature cost {2} less to cast."
  ]

def kineticOoze : CardDef :=
  fromOracle [
    "Kinetic Ooze",
    "{X}{G}",
    "Creature — Ooze",
    "0/0",
    "This creature enters with X +1/+1 counters on it.",
    "When this creature enters, destroy up to one target artifact or enchantment with mana value X or less. If X is 5 or more, you draw a card. If X is 10 or more, double the number of +1/+1 counters on any number of other target creatures."
  ]

def korSpiritdancer : CardDef :=
  fromOracle [
    "Kor Spiritdancer",
    "{1}{W}",
    "Creature — Kor Wizard",
    "0/2",
    "This creature gets +2/+2 for each Aura attached to it.",
    "Whenever you cast an Aura spell, you may draw a card."
  ]

def laeliaTheBladeReforged : CardDef :=
  fromOracle [
    "Laelia, the Blade Reforged",
    "{2}{R}",
    "Legendary Creature — Spirit Warrior",
    "2/2",
    "Haste",
    "Whenever Laelia attacks, exile the top card of your library. You may play that card this turn.",
    "Whenever one or more cards are put into exile from your library and/or your graveyard, put a +1/+1 counter on Laelia."
  ]

def latticeLibrary : CardDef :=
  fromOracle [
    "Lattice Library",
    "{X}{G}{G}",
    "Enchantment",
    "This enchantment enters with X study counters on it.",
    "When this enchantment enters and whenever you cast your first spell with {X} in its mana cost each turn, create a 0/0 green and blue Fractal creature token. Put a number of +1/+1 counters on it equal to the number of study counters on this enchantment."
  ]

def leitmotifComposer : CardDef :=
  fromOracle [
    "Leitmotif Composer",
    "{2}{U}",
    "Creature — Human Bard",
    "2/2",
    "Whenever this creature deals combat damage to a player, draw a card.",
    "Whenever you cast an instant or sorcery spell with mana value 5 or greater, create a token that's a copy of this creature.",
    "{2}{U}: Creatures named Leitmotif Composer can't be blocked this turn."
  ]

def lifebloodHydra : CardDef :=
  fromOracle [
    "Lifeblood Hydra",
    "{X}{G}{G}{G}",
    "Creature — Hydra",
    "0/0",
    "Trample",
    "This creature enters with X +1/+1 counters on it.",
    "When this creature dies, you gain life and draw cards equal to its power."
  ]

def llanowarWastes : CardDef :=
  fromOracle [
    "Llanowar Wastes",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {B} or {G}. This land deals 1 damage to you."
  ]

def loreholdArchivist : CardDef :=
  fromOracle [
    "Lorehold Archivist",
    "{1}{R}{W}",
    "Creature — Dwarf Artificer",
    "3/2",
    "First strike",
    "At the beginning of your upkeep, if there are three or more artifact and/or creature cards in your graveyard, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Restore Relic",
    "{2}{R}{W}",
    "Sorcery",
    "Exile target artifact or creature card from your graveyard. Create a token that's a copy of it."
  ]

def loreholdCampus : CardDef :=
  fromOracle [
    "Lorehold Campus",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R} or {W}.",
    "{4}, {T}: Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def lotusField : CardDef :=
  fromOracle [
    "Lotus Field",
    "Land",
    "Hexproof",
    "This land enters tapped.",
    "When this land enters, sacrifice two lands.",
    "{T}: Add three mana of any one color."
  ]

def magmaOpus : CardDef :=
  fromOracle [
    "Magma Opus",
    "{6}{U}{R}",
    "Instant",
    "Magma Opus deals 4 damage divided as you choose among any number of targets. Tap two target permanents. Create a 4/4 blue and red Elemental creature token. Draw two cards.",
    "{U/R}{U/R}, Discard this card: Create a Treasure token."
  ]

def manaBloom : CardDef :=
  fromOracle [
    "Mana Bloom",
    "{X}{G}",
    "Enchantment",
    "This enchantment enters with X charge counters on it.",
    "Remove a charge counter from this enchantment: Add one mana of any color. Activate only once each turn.",
    "At the beginning of your upkeep, if this enchantment has no charge counters on it, return it to its owner's hand."
  ]

def manaGeyser : CardDef :=
  fromOracle [
    "Mana Geyser",
    "{3}{R}{R}",
    "Sorcery",
    "Add {R} for each tapped land your opponents control."
  ]

def manaformHellkite : CardDef :=
  fromOracle [
    "Manaform Hellkite",
    "{2}{R}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying",
    "Whenever you cast a noncreature spell, create an X/X red Dragon Illusion creature token with flying and haste, where X is the amount of mana spent to cast that spell. Exile that token at the beginning of the next end step."
  ]

def mangaraTheDiplomat : CardDef :=
  fromOracle [
    "Mangara, the Diplomat",
    "{3}{W}",
    "Legendary Creature — Human Cleric",
    "2/4",
    "Lifelink",
    "Whenever an opponent attacks with creatures, if two or more of those creatures are attacking you and/or planeswalkers you control, draw a card.",
    "Whenever an opponent casts their second spell each turn, draw a card."
  ]

def martialImpetus : CardDef :=
  fromOracle [
    "Martial Impetus",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and is goaded. (It attacks each combat if able and attacks a player other than you if able.)",
    "Whenever enchanted creature attacks, each other creature that's attacking one of your opponents gets +1/+1 until end of turn."
  ]

def mazirekKraulDeathPriest : CardDef :=
  fromOracle [
    "Mazirek, Kraul Death Priest",
    "{3}{B}{G}",
    "Legendary Creature — Insect Shaman",
    "2/2",
    "Flying",
    "Whenever a player sacrifices another permanent, put a +1/+1 counter on each creature you control."
  ]

def merchantOfVenom : CardDef :=
  fromOracle [
    "Merchant of Venom",
    "{3}{B}",
    "Creature — Cat Warlock",
    "1/1",
    "Menace",
    "When this creature enters, each player sacrifices a creature of their choice.",
    "Whenever a player sacrifices a permanent, put a +1/+1 counter on this creature."
  ]

def millikin : CardDef :=
  fromOracle [
    "Millikin",
    "{2}",
    "Artifact Creature — Construct",
    "0/1",
    "{T}, Mill a card: Add {C}. (Activate only as an instant. To mill a card, put the top card of your library into your graveyard.)"
  ]

def mirrorwingDragon : CardDef :=
  fromOracle [
    "Mirrorwing Dragon",
    "{3}{R}{R}",
    "Creature — Dragon",
    "4/5",
    "Flying",
    "Whenever a player casts an instant or sorcery spell that targets only this creature, that player copies that spell for each other creature they control that the spell could target. Each copy targets a different one of those creatures."
  ]

def mistveilPlains : CardDef :=
  fromOracle [
    "Mistveil Plains",
    "Land — Plains",
    "({T}: Add {W}.)",
    "This land enters tapped.",
    "{W}, {T}: Put target card from your graveyard on the bottom of your library. Activate only if you control two or more white permanents."
  ]

def moldervineReclamation : CardDef :=
  fromOracle [
    "Moldervine Reclamation",
    "{3}{B}{G}",
    "Enchantment",
    "Whenever a creature you control dies, you gain 1 life and draw a card."
  ]

def moltenTributary : CardDef :=
  fromOracle [
    "Molten Tributary",
    "Land — Island Mountain",
    "({T}: Add {U} or {R}.)",
    "This land enters tapped."
  ]

def moonshakerCavalry : CardDef :=
  fromOracle [
    "Moonshaker Cavalry",
    "{5}{W}{W}{W}",
    "Creature — Spirit Knight",
    "6/6",
    "Flying",
    "When this creature enters, creatures you control gain flying and get +X/+X until end of turn, where X is the number of creatures you control."
  ]

def mortalitySpear : CardDef :=
  fromOracle [
    "Mortality Spear",
    "{2}{B}{G}",
    "Instant",
    "This spell costs {2} less to cast if you gained life this turn.",
    "Destroy target nonland permanent."
  ]

def muddleTheEverChanging : CardDef :=
  fromOracle [
    "Muddle, the Ever-Changing",
    "{2}{U}{R}",
    "Legendary Creature — Elemental Otter Shapeshifter",
    "3/3",
    "Whenever you cast an instant or sorcery spell, Muddle becomes a copy of up to one target nonlegendary creature you control until end of turn, except it has myriad. (Whenever it attacks, for each opponent other than defending player, you may create a token copy that's tapped and attacking that player or a planeswalker they control. Exile the tokens at end of combat.)"
  ]

def mycoloth : CardDef :=
  fromOracle [
    "Mycoloth",
    "{3}{G}{G}",
    "Creature — Fungus",
    "4/4",
    "Devour 2 (As this creature enters, you may sacrifice any number of creatures. It enters with twice that many +1/+1 counters on it.)",
    "At the beginning of your upkeep, create a 1/1 green Saproling creature token for each +1/+1 counter on this creature."
  ]

def mysticSanctuary : CardDef :=
  fromOracle [
    "Mystic Sanctuary",
    "Land — Island",
    "({T}: Add {U}.)",
    "This land enters tapped unless you control three or more other Islands.",
    "When this land enters untapped, you may put target instant or sorcery card from your graveyard on top of your library."
  ]

def naktamunLorespinner : CardDef :=
  fromOracle [
    "Naktamun Lorespinner",
    "{2}{R}",
    "Creature — Jackal Wizard",
    "3/3",
    "At the beginning of your upkeep, if a player has one or fewer cards in hand, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Wheel of Fortune",
    "{2}{R}",
    "Sorcery",
    "Each player discards their hand, then draws seven cards."
  ]

def necroblossomSnarl : CardDef :=
  fromOracle [
    "Necroblossom Snarl",
    "Land",
    "As this land enters, you may reveal a Swamp or Forest card from your hand. If you don't, this land enters tapped.",
    "{T}: Add {B} or {G}."
  ]

def netherTraitor : CardDef :=
  fromOracle [
    "Nether Traitor",
    "{B}{B}",
    "Creature — Spirit",
    "1/1",
    "Haste",
    "Shadow (This creature can block or be blocked by only creatures with shadow.)",
    "Whenever another creature is put into your graveyard from the battlefield, you may pay {B}. If you do, return this card from your graveyard to the battlefield."
  ]

def nevThePracticalDean : CardDef :=
  fromOracle [
    "Nev, the Practical Dean",
    "{2}{G}",
    "Legendary Creature — Merfolk Wizard",
    "2/2",
    "Creatures you control with counters on them have trample.",
    "Whenever you cast your first spell with {X} in its mana cost each turn, put X +1/+1 counters on Nev."
  ]

def nexusMentality : CardDef :=
  fromOracle [
    "Nexus Mentality",
    "{3}{U}",
    "Instant",
    "Choose one. If you control a commander as you cast this spell, you may choose both instead.",
    "• Move all counters from target nonland permanent you control onto another target nonland permanent you control.",
    "• Remove all counters from target nonland permanent you control. Draw a card for each counter removed this way."
  ]

def nilsDisciplineEnforcer : CardDef :=
  fromOracle [
    "Nils, Discipline Enforcer",
    "{2}{W}",
    "Legendary Creature — Human Cleric",
    "2/2",
    "At the beginning of your end step, for each player, put a +1/+1 counter on up to one target creature that player controls.",
    "Each creature with one or more counters on it can't attack you or planeswalkers you control unless its controller pays {X}, where X is the number of counters on that creature."
  ]

def ohranFrostfang : CardDef :=
  fromOracle [
    "Ohran Frostfang",
    "{3}{G}{G}",
    "Snow Creature — Snake",
    "2/6",
    "Attacking creatures you control have deathtouch.",
    "Whenever a creature you control deals combat damage to a player, draw a card."
  ]

def ominousHarvest : CardDef :=
  fromOracle [
    "Ominous Harvest",
    "{2}{B}",
    "Sorcery",
    "Gravestorm (When you cast this spell, copy it for each permanent put into a graveyard from the battlefield this turn.)",
    "Target player draws a card and loses 1 life."
  ]

def opalPalace : CardDef :=
  fromOracle [
    "Opal Palace",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color in your commander's color identity. If you spend this mana to cast your commander, it enters with a number of additional +1/+1 counters on it equal to the number of times it's been cast from the command zone this game."
  ]

def openTheWay : CardDef :=
  fromOracle [
    "Open the Way",
    "{X}{G}{G}",
    "Sorcery",
    "X can't be greater than the number of players in the game.",
    "Reveal cards from the top of your library until you reveal X land cards. Put those land cards onto the battlefield tapped and the rest on the bottom of your library in a random order."
  ]

def ophiomancer : CardDef :=
  fromOracle [
    "Ophiomancer",
    "{2}{B}",
    "Creature — Human Shaman",
    "2/2",
    "At the beginning of each upkeep, if you control no Snakes, create a 1/1 black Snake creature token with deathtouch."
  ]

def oranRiefTheVastwood : CardDef :=
  fromOracle [
    "Oran-Rief, the Vastwood",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G}.",
    "{T}: Put a +1/+1 counter on each green creature that entered this turn."
  ]

def overflowingBasin : CardDef :=
  fromOracle [
    "Overflowing Basin",
    "Land",
    "{1}, {T}: Add {G}{U}."
  ]

def oversimplify : CardDef :=
  fromOracle [
    "Oversimplify",
    "{3}{G}{U}",
    "Sorcery",
    "Exile all creatures. Each player creates a 0/0 green and blue Fractal creature token and puts a number of +1/+1 counters on it equal to the total power of creatures they controlled that were exiled this way."
  ]

def owlinSpiralmancer : CardDef :=
  fromOracle [
    "Owlin Spiralmancer",
    "{3}{U}",
    "Creature — Bird Wizard",
    "3/4",
    "Flying, vigilance",
    "Whenever you cast your first spell with {X} in its mana cost each turn, you may copy it. You may choose new targets for the copy. (A copy of a permanent spell becomes a token.)"
  ]

def ozolithTheShatteredSpire : CardDef :=
  fromOracle [
    "Ozolith, the Shattered Spire",
    "{1}{G}",
    "Legendary Artifact",
    "If one or more +1/+1 counters would be put on an artifact or creature you control, that many plus one +1/+1 counters are put on it instead.",
    "{1}{G}, {T}: Put a +1/+1 counter on target artifact or creature you control. Activate only as a sorcery.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def parasiticImpetus : CardDef :=
  fromOracle [
    "Parasitic Impetus",
    "{2}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and is goaded. (It attacks each combat if able and attacks a player other than you if able.)",
    "Whenever enchanted creature attacks, its controller loses 2 life and you gain 2 life."
  ]

def pawnOfUlamog : CardDef :=
  fromOracle [
    "Pawn of Ulamog",
    "{1}{B}{B}",
    "Creature — Vampire Shaman",
    "2/2",
    "Whenever this creature or another nontoken creature you control dies, you may create a 0/1 colorless Eldrazi Spawn creature token. It has \"Sacrifice this token: Add {C}.\""
  ]

def pearlEarImperialAdvisor : CardDef :=
  fromOracle [
    "Pearl-Ear, Imperial Advisor",
    "{1}{W}{W}",
    "Legendary Creature — Fox Advisor",
    "3/4",
    "Lifelink",
    "Enchantment spells you cast have affinity for Auras. (They cost {1} less to cast for each Aura you control.)",
    "Whenever you cast an Aura spell that targets a modified permanent you control, draw a card. (Equipment, Auras you control, and counters are modifications.)"
  ]

def perpetualTimepiece : CardDef :=
  fromOracle [
    "Perpetual Timepiece",
    "{2}",
    "Artifact",
    "{T}: Mill two cards. (Put the top two cards of your library into your graveyard.)",
    "{2}, Exile this artifact: Shuffle any number of target cards from your graveyard into your library."
  ]

def perplexingTest : CardDef :=
  fromOracle [
    "Perplexing Test",
    "{3}{U}{U}",
    "Instant",
    "Choose one —",
    "• Return all creature tokens to their owners' hands.",
    "• Return all nontoken creatures to their owners' hands."
  ]

def pestInfestation : CardDef :=
  fromOracle [
    "Pest Infestation",
    "{X}{X}{G}",
    "Sorcery",
    "Destroy up to X target artifacts and/or enchantments. Create twice X 1/1 black and green Pest creature tokens with \"When this token dies, you gain 1 life.\""
  ]

def pestRescuer : CardDef :=
  fromOracle [
    "Pest Rescuer",
    "{2}{G}",
    "Creature — Dryad Druid",
    "2/2",
    "At the beginning of each upkeep, if you don't control a Pest creature token, create a 1/1 black and green Pest creature token with \"When this token dies, you gain 1 life.\"",
    "If you would gain life, you gain that much life plus 1 instead."
  ]

def plarggAndNassari : CardDef :=
  fromOracle [
    "Plargg and Nassari",
    "{3}{R}{R}",
    "Legendary Creature — Orc Efreet",
    "5/4",
    "At the beginning of your upkeep, each player exiles cards from the top of their library until they exile a nonland card. An opponent chooses a nonland card exiled this way. You may cast up to two spells from among the other cards exiled this way without paying their mana costs."
  ]

def plumbTheForbidden : CardDef :=
  fromOracle [
    "Plumb the Forbidden",
    "{1}{B}",
    "Instant",
    "As an additional cost to cast this spell, you may sacrifice one or more creatures. When you do, copy this spell for each creature sacrificed this way.",
    "You draw a card and lose 1 life."
  ]

def priestOfForgottenGods : CardDef :=
  fromOracle [
    "Priest of Forgotten Gods",
    "{1}{B}",
    "Creature — Human Cleric",
    "1/2",
    "{T}, Sacrifice two other creatures: Any number of target players each lose 2 life and sacrifice a creature of their choice. You add {B}{B} and draw a card. (Activate only as an instant.)"
  ]

def primalMight : CardDef :=
  fromOracle [
    "Primal Might",
    "{X}{G}",
    "Sorcery",
    "Target creature you control gets +X/+X until end of turn. Then it fights up to one target creature you don't control. (Each deals damage equal to its power to the other.)"
  ]

def primoTheUnbounded : CardDef :=
  fromOracle [
    "Primo, the Unbounded",
    "{X}{G}{G}{U}",
    "Legendary Creature — Fractal Wolf",
    "0/0",
    "Trample",
    "Primo enters with twice X +1/+1 counters on it.",
    "Whenever one or more creatures you control with base power 0 deal combat damage to a player, create a 0/0 green and blue Fractal creature token. Put a number of +1/+1 counters on it equal to the damage dealt."
  ]

def primordialHydra : CardDef :=
  fromOracle [
    "Primordial Hydra",
    "{X}{G}{G}",
    "Creature — Hydra",
    "0/0",
    "This creature enters with X +1/+1 counters on it.",
    "At the beginning of your upkeep, double the number of +1/+1 counters on this creature.",
    "This creature has trample as long as it has ten or more +1/+1 counters on it."
  ]

def prismariCampus : CardDef :=
  fromOracle [
    "Prismari Campus",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U} or {R}.",
    "{4}, {T}: Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def prismariCommand : CardDef :=
  fromOracle [
    "Prismari Command",
    "{1}{U}{R}",
    "Instant",
    "Choose two —",
    "• Prismari Command deals 2 damage to any target.",
    "• Target player draws two cards, then discards two cards.",
    "• Target player creates a Treasure token.",
    "• Destroy target artifact."
  ]

def prismariPianist : CardDef :=
  fromOracle [
    "Prismari Pianist",
    "{1}{R}{R}",
    "Creature — Djinn Bard",
    "2/1",
    "Whenever you cast an instant or sorcery spell, create a 1/1 blue and red Elemental creature token. If that spell's mana value is 5 or greater, create three of those tokens instead."
  ]

def pullFromTomorrow : CardDef :=
  fromOracle [
    "Pull from Tomorrow",
    "{X}{U}{U}",
    "Instant",
    "Draw X cards, then discard a card."
  ]

def quandrixApprentice : CardDef :=
  fromOracle [
    "Quandrix Apprentice",
    "{G}{U}",
    "Creature — Human Wizard",
    "2/2",
    "Magecraft — Whenever you cast or copy an instant or sorcery spell, look at the top three cards of your library. You may reveal a land card from among them and put that card into your hand. Put the rest on the bottom of your library in any order."
  ]

def quandrixCampus : CardDef :=
  fromOracle [
    "Quandrix Campus",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G} or {U}.",
    "{4}, {T}: Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def quandrixCommand : CardDef :=
  fromOracle [
    "Quandrix Command",
    "{1}{G}{U}",
    "Instant",
    "Choose two —",
    "• Return target creature or planeswalker to its owner's hand.",
    "• Counter target artifact or enchantment spell.",
    "• Put two +1/+1 counters on target creature.",
    "• Target player shuffles up to three target cards from their graveyard into their library."
  ]

def quintoriusFieldHistorian : CardDef :=
  fromOracle [
    "Quintorius, Field Historian",
    "{3}{R}{W}",
    "Legendary Creature — Elephant Cleric",
    "2/4",
    "Spirits you control get +1/+0.",
    "Whenever one or more cards leave your graveyard, create a 3/2 red and white Spirit creature token."
  ]

def quintoriusHistoryChaser : CardDef :=
  fromOracle [
    "Quintorius, History Chaser",
    "{2}{R}{W}",
    "Legendary Planeswalker — Quintorius",
    "Whenever one or more cards leave your graveyard, create a 3/2 red and white Spirit creature token.",
    "+1: You may discard a card. If you do, draw two cards, then mill a card.",
    "−4: Spirits you control gain double strike and vigilance until end of turn.",
    "Quintorius, History Chaser can be your commander.",
    "Loyalty: 5"
  ]

def quintoriusLoremaster : CardDef :=
  fromOracle [
    "Quintorius, Loremaster",
    "{3}{R}{W}",
    "Legendary Creature — Elephant Cleric",
    "3/5",
    "Vigilance",
    "At the beginning of your end step, exile target noncreature, nonland card from your graveyard. Create a 3/2 red and white Spirit creature token.",
    "{1}{R}{W}, {T}, Sacrifice a Spirit: Choose target card exiled with Quintorius. You may cast that card this turn without paying its mana cost. If that spell would be put into a graveyard, put it on the bottom of its owner's library instead."
  ]

def raffinesGuidance : CardDef :=
  fromOracle [
    "Raffine's Guidance",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1.",
    "You may cast this card from your graveyard by paying {2}{W} rather than paying its mana cost."
  ]

def rapidHybridization : CardDef :=
  fromOracle [
    "Rapid Hybridization",
    "{U}",
    "Instant",
    "Destroy target creature. It can't be regenerated. That creature's controller creates a 3/3 green Frog Lizard creature token."
  ]

def redemptionArc : CardDef :=
  fromOracle [
    "Redemption Arc",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has indestructible and is goaded. (It attacks each combat if able and attacks a player other than you if able.)",
    "{1}{W}: Exile enchanted creature."
  ]

def redoubledStormsinger : CardDef :=
  fromOracle [
    "Redoubled Stormsinger",
    "{2}{R}",
    "Creature — Orc Wizard",
    "3/3",
    "First strike",
    "Whenever this creature attacks, for each creature token you control that entered this turn, create a tapped and attacking token that's a copy of that token. At the beginning of the next end step, sacrifice those tokens."
  ]

def relicRetriever : CardDef :=
  fromOracle [
    "Relic Retriever",
    "{1}{R}",
    "Creature — Spirit Monkey",
    "2/1",
    "First strike",
    "At the beginning of each end step, if a card left your graveyard this turn, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def remorsefulCleric : CardDef :=
  fromOracle [
    "Remorseful Cleric",
    "{1}{W}",
    "Creature — Spirit Cleric",
    "2/1",
    "Flying",
    "Sacrifice this creature: Exile target player's graveyard."
  ]

def renegadeBull : CardDef :=
  fromOracle [
    "Renegade Bull",
    "{4}{R}",
    "Creature — Ox",
    "0/5",
    "Trample",
    "Whenever you cast an instant or sorcery spell, this creature gets +X/+0 until end of turn, where X is that spell's mana value.",
    "Whenever this creature attacks, exile up to one target instant or sorcery card from your graveyard and copy it. You may cast the copy without paying its mana cost."
  ]

def replicationTechnique : CardDef :=
  fromOracle [
    "Replication Technique",
    "{4}{U}",
    "Sorcery",
    "Demonstrate (When you cast this spell, you may copy it. If you do, choose an opponent to also copy it. Players may choose new targets for their copies.)",
    "Create a token that's a copy of target permanent you control."
  ]

def resculpt : CardDef :=
  fromOracle [
    "Resculpt",
    "{1}{U}",
    "Instant",
    "Exile target artifact or creature. Its controller creates a 4/4 blue and red Elemental creature token."
  ]

def ribtrussRoaster : CardDef :=
  fromOracle [
    "Ribtruss Roaster",
    "{4}{G}",
    "Creature — Troll Druid",
    "3/3",
    "Devour 1 (As this creature enters, you may sacrifice any number of creatures. This creature enters with that many +1/+1 counters on it.)",
    "At the beginning of your end step, create a number of 1/1 black and green Pest creature tokens equal to the number of +1/+1 counters on this creature. They have \"When this token dies, you gain 1 life.\""
  ]

def rionyaFireDancer : CardDef :=
  fromOracle [
    "Rionya, Fire Dancer",
    "{3}{R}{R}",
    "Legendary Creature — Human Wizard",
    "3/4",
    "At the beginning of combat on your turn, create X tokens that are copies of another target creature you control, where X is one plus the number of instant and sorcery spells you've cast this turn. They gain haste. Exile them at the beginning of the next end step."
  ]

def roothaMasteringTheMoment : CardDef :=
  fromOracle [
    "Rootha, Mastering the Moment",
    "{2}{U}{R}",
    "Legendary Creature — Orc Sorcerer",
    "3/4",
    "At the beginning of combat on your turn, if you've cast an instant or sorcery spell this turn, create an X/X blue and red Elemental creature token with flying and haste, where X is the greatest mana value among instant and sorcery spells you've cast this turn."
  ]

def roothaMercurialArtist : CardDef :=
  fromOracle [
    "Rootha, Mercurial Artist",
    "{1}{U}{R}",
    "Legendary Creature — Orc Shaman",
    "1/4",
    "{2}, Return Rootha to its owner's hand: Copy target instant or sorcery spell you control. You may choose new targets for the copy."
  ]

def rousingRefrain : CardDef :=
  fromOracle [
    "Rousing Refrain",
    "{3}{R}{R}",
    "Sorcery",
    "Add {R} for each card in target opponent's hand. Until end of turn, you don't lose this mana as steps and phases end. Exile Rousing Refrain with three time counters on it.",
    "Suspend 3-{1}{R} (Rather than cast this card from your hand, you may pay {1}{R} and exile it with three time counters on it. At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost.)"
  ]

def ruggedPrairie : CardDef :=
  fromOracle [
    "Rugged Prairie",
    "Land",
    "{T}: Add {C}.",
    "{R/W}, {T}: Add {R}{R}, {R}{W}, or {W}{W}."
  ]

def sacredPeaks : CardDef :=
  fromOracle [
    "Sacred Peaks",
    "Land — Mountain Plains",
    "({T}: Add {R} or {W}.)",
    "This land enters tapped."
  ]

def sagesReverie : CardDef :=
  fromOracle [
    "Sage's Reverie",
    "{3}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, draw a card for each Aura you control that's attached to a creature.",
    "Enchanted creature gets +1/+1 for each Aura you control that's attached to a creature."
  ]

def sakuraTribeElder : CardDef :=
  fromOracle [
    "Sakura-Tribe Elder",
    "{1}{G}",
    "Creature — Snake Shaman",
    "1/1",
    "Sacrifice this creature: Search your library for a basic land card, put that card onto the battlefield tapped, then shuffle."
  ]

def screamsFromWithin : CardDef :=
  fromOracle [
    "Screams from Within",
    "{1}{B}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets -1/-1.",
    "When enchanted creature dies, return this card from your graveyard to the battlefield."
  ]

def scrivTheObligator : CardDef :=
  fromOracle [
    "Scriv, the Obligator",
    "{2}{W}{B}",
    "Legendary Creature — Inkling Bird",
    "2/3",
    "Flying, deathtouch",
    "Whenever Scriv enters or attacks, create a white Aura enchantment token named Contract attached to target creature an opponent controls. The token has enchant creature and \"Whenever enchanted creature attacks, it gets +2/+0 until end of turn if it's attacking one of your opponents. Otherwise, its controller loses 2 life.\""
  ]

def secretRendezvous : CardDef :=
  fromOracle [
    "Secret Rendezvous",
    "{1}{W}{W}",
    "Sorcery",
    "You and target opponent each draw three cards."
  ]

def selflessSpirit : CardDef :=
  fromOracle [
    "Selfless Spirit",
    "{1}{W}",
    "Creature — Spirit Cleric",
    "2/1",
    "Flying",
    "Sacrifice this creature: Creatures you control gain indestructible until end of turn."
  ]

def sentinelsEyes : CardDef :=
  fromOracle [
    "Sentinel's Eyes",
    "{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has vigilance.",
    "Escape—{W}, Exile two other cards from your graveyard. (You may cast this card from your graveyard for its escape cost.)"
  ]

def serraParagon : CardDef :=
  fromOracle [
    "Serra Paragon",
    "{2}{W}{W}",
    "Creature — Angel",
    "3/4",
    "Flying",
    "Once during each of your turns, you may play a land from your graveyard or cast a permanent spell with mana value 3 or less from your graveyard. If you do, it gains \"When this permanent is put into a graveyard from the battlefield, exile it and you gain 2 life.\""
  ]

def sevinnesReclamation : CardDef :=
  fromOracle [
    "Sevinne's Reclamation",
    "{2}{W}",
    "Sorcery",
    "Return target permanent card with mana value 3 or less from your graveyard to the battlefield. If this spell was cast from a graveyard, you may copy this spell and may choose a new target for the copy.",
    "Flashback {4}{W} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def shadrixSilverquill : CardDef :=
  fromOracle [
    "Shadrix Silverquill",
    "{3}{W}{B}",
    "Legendary Creature — Elder Dragon",
    "2/5",
    "Flying, double strike",
    "At the beginning of combat on your turn, you may choose two. Each mode must target a different player.",
    "• Target player creates a 2/1 white and black Inkling creature token with flying.",
    "• Target player draws a card and loses 1 life.",
    "• Target player puts a +1/+1 counter on each creature they control."
  ]

def shelteredByGhosts : CardDef :=
  fromOracle [
    "Sheltered by Ghosts",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature you control",
    "When this Aura enters, exile target nonland permanent an opponent controls until this Aura leaves the battlefield.",
    "Enchanted creature gets +1/+0 and has lifelink and ward {2}."
  ]

def shieldedByFaith : CardDef :=
  fromOracle [
    "Shielded by Faith",
    "{1}{W}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature has indestructible.",
    "Whenever a creature enters, you may attach this Aura to that creature."
  ]

def silverquillCampus : CardDef :=
  fromOracle [
    "Silverquill Campus",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W} or {B}.",
    "{4}, {T}: Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def skyclaveApparition : CardDef :=
  fromOracle [
    "Skyclave Apparition",
    "{1}{W}{W}",
    "Creature — Kor Spirit",
    "2/2",
    "When this creature enters, exile up to one target nonland, nontoken permanent you don't control with mana value 4 or less.",
    "When this creature leaves the battlefield, the exiled card's owner creates an X/X blue Illusion creature token, where X is the mana value of the exiled card."
  ]

def smotheringAbomination : CardDef :=
  fromOracle [
    "Smothering Abomination",
    "{2}{B}{B}",
    "Creature — Eldrazi",
    "4/3",
    "Devoid (This card has no color.)",
    "Flying",
    "At the beginning of your upkeep, sacrifice a creature.",
    "Whenever you sacrifice a creature, draw a card."
  ]

def songbirdsBlessing : CardDef :=
  fromOracle [
    "Songbirds' Blessing",
    "{3}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Whenever enchanted creature attacks, reveal cards from the top of your library until you reveal an Aura card. You may put that card onto the battlefield. If you don't, put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def spiritMantle : CardDef :=
  fromOracle [
    "Spirit Mantle",
    "{1}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has protection from creatures."
  ]

def spiritOfResilience : CardDef :=
  fromOracle [
    "Spirit of Resilience",
    "{2}{R}",
    "Creature — Spirit Warrior",
    "2/2",
    "Whenever one or more cards leave your graveyard, put a +1/+1 counter on this creature, then you may have this creature become a copy of an artifact or creature card from among those cards until end of turn."
  ]

def springbloomDruid : CardDef :=
  fromOracle [
    "Springbloom Druid",
    "{2}{G}",
    "Creature — Elf Druid",
    "1/1",
    "When this creature enters, you may sacrifice a land. If you do, search your library for up to two basic land cards, put them onto the battlefield tapped, then shuffle."
  ]

def squeeGoblinNabob : CardDef :=
  fromOracle [
    "Squee, Goblin Nabob",
    "{2}{R}",
    "Legendary Creature — Goblin",
    "1/1",
    "At the beginning of your upkeep, you may return this card from your graveyard to your hand."
  ]

def sramSeniorEdificer : CardDef :=
  fromOracle [
    "Sram, Senior Edificer",
    "{1}{W}",
    "Legendary Creature — Dwarf Advisor",
    "2/2",
    "Whenever you cast an Aura, Equipment, or Vehicle spell, draw a card."
  ]

def starfieldMystic : CardDef :=
  fromOracle [
    "Starfield Mystic",
    "{1}{W}",
    "Creature — Human Cleric",
    "2/2",
    "Enchantment spells you cast cost {1} less to cast.",
    "Whenever an enchantment you control is put into a graveyard from the battlefield, put a +1/+1 counter on this creature."
  ]

def steelbaneHydra : CardDef :=
  fromOracle [
    "Steelbane Hydra",
    "{X}{G}{G}",
    "Creature — Turtle Hydra",
    "0/0",
    "This creature enters with X +1/+1 counters on it.",
    "{2}{G}, Remove a +1/+1 counter from this creature: Destroy target artifact or enchantment."
  ]

def stensianSanguinist : CardDef :=
  fromOracle [
    "Stensian Sanguinist",
    "{1}{B}",
    "Creature — Vampire Cleric",
    "2/2",
    "Whenever you attack, target creature gains deathtouch until end of turn. Whenever that creature deals combat damage to a player this combat, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Exsanguinate",
    "{X}{B}{B}",
    "Sorcery",
    "Each opponent loses X life. You gain life equal to the life lost this way."
  ]

def stonecoilSerpent : CardDef :=
  fromOracle [
    "Stonecoil Serpent",
    "{X}",
    "Artifact Creature — Snake",
    "0/0",
    "Reach, trample, protection from multicolored",
    "This creature enters with X +1/+1 counters on it."
  ]

def stormKilnArtist : CardDef :=
  fromOracle [
    "Storm-Kiln Artist",
    "{3}{R}",
    "Creature — Dwarf Shaman",
    "2/2",
    "This creature gets +1/+0 for each artifact you control.",
    "Magecraft — Whenever you cast or copy an instant or sorcery spell, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def stormcatchMentor : CardDef :=
  fromOracle [
    "Stormcatch Mentor",
    "{U}{R}",
    "Creature — Otter Wizard",
    "1/1",
    "Haste",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "Instant and sorcery spells you cast cost {1} less to cast."
  ]

def stridingShotcaller : CardDef :=
  fromOracle [
    "Striding Shotcaller",
    "{G}{U}",
    "Creature — Troll Druid",
    "0/4",
    "Reach",
    "Whenever one or more creatures you control deal combat damage to a player, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Run the Play",
    "{X}{G}{U}",
    "Sorcery",
    "Put a +1/+1 counter on each of up to X target creatures. Those creatures gain flying until end of turn. Draw a card."
  ]

def strokeOfGenius : CardDef :=
  fromOracle [
    "Stroke of Genius",
    "{X}{2}{U}",
    "Instant",
    "Target player draws X cards."
  ]

def studyHall : CardDef :=
  fromOracle [
    "Study Hall",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color. When you spend this mana to cast your commander, scry X, where X is the number of times it's been cast from the command zone this game."
  ]

def sunlitMarsh : CardDef :=
  fromOracle [
    "Sunlit Marsh",
    "Land — Plains Swamp",
    "({T}: Add {W} or {B}.)",
    "This land enters tapped."
  ]

def sunscorchedDivide : CardDef :=
  fromOracle [
    "Sunscorched Divide",
    "Land",
    "{1}, {T}: Add {R}{W}."
  ]

def surgeToVictory : CardDef :=
  fromOracle [
    "Surge to Victory",
    "{4}{R}{R}",
    "Sorcery",
    "Exile target instant or sorcery card from your graveyard. Creatures you control get +X/+0 until end of turn, where X is that card's mana value. Whenever a creature you control deals combat damage to a player this turn, copy the exiled card. You may cast the copy without paying its mana cost."
  ]

def talismanOfCuriosity : CardDef :=
  fromOracle [
    "Talisman of Curiosity",
    "{2}",
    "Artifact",
    "{T}: Add {C}.",
    "{T}: Add {G} or {U}. This artifact deals 1 damage to you."
  ]

def talismanOfResilience : CardDef :=
  fromOracle [
    "Talisman of Resilience",
    "{2}",
    "Artifact",
    "{T}: Add {C}.",
    "{T}: Add {B} or {G}. This artifact deals 1 damage to you."
  ]

def tanazirQuandrix : CardDef :=
  fromOracle [
    "Tanazir Quandrix",
    "{3}{G}{U}",
    "Legendary Creature — Elder Dragon",
    "4/4",
    "Flying, trample",
    "When Tanazir Quandrix enters, double the number of +1/+1 counters on target creature you control.",
    "Whenever Tanazir Quandrix attacks, you may have the base power and toughness of other creatures you control become equal to Tanazir Quandrix's power and toughness until end of turn."
  ]

def tangledIslet : CardDef :=
  fromOracle [
    "Tangled Islet",
    "Land — Forest Island",
    "({T}: Add {G} or {U}.)",
    "This land enters tapped."
  ]

def templeOfEpiphany : CardDef :=
  fromOracle [
    "Temple of Epiphany",
    "Land",
    "This land enters tapped.",
    "When this land enters, scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "{T}: Add {U} or {R}."
  ]

def templeOfMalady : CardDef :=
  fromOracle [
    "Temple of Malady",
    "Land",
    "This land enters tapped.",
    "When this land enters, scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "{T}: Add {B} or {G}."
  ]

def templeOfSilence : CardDef :=
  fromOracle [
    "Temple of Silence",
    "Land",
    "This land enters tapped.",
    "When this land enters, scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "{T}: Add {W} or {B}."
  ]

def templeOfTriumph : CardDef :=
  fromOracle [
    "Temple of Triumph",
    "Land",
    "This land enters tapped.",
    "When this land enters, scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "{T}: Add {R} or {W}."
  ]

def tendershootDryad : CardDef :=
  fromOracle [
    "Tendershoot Dryad",
    "{4}{G}",
    "Creature — Dryad",
    "2/2",
    "Ascend (If you control ten or more permanents, you get the city's blessing for the rest of the game.)",
    "At the beginning of each upkeep, create a 1/1 green Saproling creature token.",
    "Saprolings you control get +2/+2 as long as you have the city's blessing."
  ]

def tesharAncestorsApostle : CardDef :=
  fromOracle [
    "Teshar, Ancestor's Apostle",
    "{3}{W}",
    "Legendary Creature — Bird Cleric",
    "2/2",
    "Flying",
    "Whenever you cast a historic spell, return target creature card with mana value 3 or less from your graveyard to the battlefield. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def theGooseMother : CardDef :=
  fromOracle [
    "The Goose Mother",
    "{X}{G}{U}",
    "Legendary Creature — Bird Hydra",
    "2/2",
    "Flying",
    "The Goose Mother enters with X +1/+1 counters on it.",
    "When The Goose Mother enters, create half X Food tokens, rounded up.",
    "Whenever The Goose Mother attacks, you may sacrifice a Food. If you do, draw a card."
  ]

def throesOfChaos : CardDef :=
  fromOracle [
    "Throes of Chaos",
    "{3}{R}",
    "Sorcery",
    "Cascade (When you cast this spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order.)",
    "Retrace (You may cast this card from your graveyard by discarding a land card in addition to paying its other costs.)"
  ]

def thunderclapDrake : CardDef :=
  fromOracle [
    "Thunderclap Drake",
    "{1}{U}",
    "Creature — Drake",
    "2/1",
    "Flying",
    "Instant and sorcery spells you cast cost {1} less to cast.",
    "{2}{U}, Sacrifice this creature: When you next cast an instant or sorcery spell this turn, copy it for each time you've cast your commander from the command zone this game. You may choose new targets for the copies."
  ]

def tocasiasWelcome : CardDef :=
  fromOracle [
    "Tocasia's Welcome",
    "{2}{W}",
    "Enchantment",
    "Whenever one or more creatures you control with mana value 3 or less enter, draw a card. This ability triggers only once each turn."
  ]

def tomikWielderOfLaw : CardDef :=
  fromOracle [
    "Tomik, Wielder of Law",
    "{1}{W}{B}",
    "Legendary Creature — Human Advisor",
    "2/4",
    "Affinity for planeswalkers (This spell costs {1} less to cast for each planeswalker you control.)",
    "Flying, vigilance",
    "Whenever an opponent attacks with creatures, if two or more of those creatures are attacking you and/or planeswalkers you control, that opponent loses 3 life and you draw a card."
  ]

def transcendentEnvoy : CardDef :=
  fromOracle [
    "Transcendent Envoy",
    "{1}{W}",
    "Enchantment Creature — Griffin",
    "1/2",
    "Flying",
    "Aura spells you cast cost {1} less to cast."
  ]

def treasureCruise : CardDef :=
  fromOracle [
    "Treasure Cruise",
    "{7}{U}",
    "Sorcery",
    "Delve (Each card you exile from your graveyard while casting this spell pays for {1}.)",
    "Draw three cards."
  ]

def troyanGutsyExplorer : CardDef :=
  fromOracle [
    "Troyan, Gutsy Explorer",
    "{1}{G}{U}",
    "Legendary Creature — Vedalken Scout",
    "1/3",
    "{T}: Add {G}{U}. Spend this mana only to cast spells with mana value 5 or greater or spells with {X} in their mana costs.",
    "{U}, {T}: Draw a card, then discard a card."
  ]

def trudgeGarden : CardDef :=
  fromOracle [
    "Trudge Garden",
    "{2}{G}",
    "Enchantment",
    "Whenever you gain life, you may pay {2}. If you do, create a 4/4 green Fungus Beast creature token with trample."
  ]

def turbulentFen : CardDef :=
  fromOracle [
    "Turbulent Fen",
    "Land — Swamp Forest",
    "({T}: Add {B} or {G}.)",
    "This land enters tapped unless your opponents control eight or more lands."
  ]

def turbulentMoor : CardDef :=
  fromOracle [
    "Turbulent Moor",
    "Land — Plains Swamp",
    "({T}: Add {W} or {B}.)",
    "This land enters tapped unless your opponents control eight or more lands."
  ]

def turbulentSprings : CardDef :=
  fromOracle [
    "Turbulent Springs",
    "Land — Island Mountain",
    "({T}: Add {U} or {R}.)",
    "This land enters tapped unless your opponents control eight or more lands."
  ]

def turbulentSteppe : CardDef :=
  fromOracle [
    "Turbulent Steppe",
    "Land — Mountain Plains",
    "({T}: Add {R} or {W}.)",
    "This land enters tapped unless your opponents control eight or more lands."
  ]

def turbulentWilderness : CardDef :=
  fromOracle [
    "Turbulent Wilderness",
    "Land — Forest Island",
    "({T}: Add {G} or {U}.)",
    "This land enters tapped unless your opponents control eight or more lands."
  ]

def twilightMire : CardDef :=
  fromOracle [
    "Twilight Mire",
    "Land",
    "{T}: Add {C}.",
    "{B/G}, {T}: Add {B}{B}, {B}{G}, or {G}{G}."
  ]

def twinflame : CardDef :=
  fromOracle [
    "Twinflame",
    "{1}{R}",
    "Sorcery",
    "Strive — This spell costs {2}{R} more to cast for each target beyond the first.",
    "Choose any number of target creatures you control. For each of them, create a token that's a copy of that creature, except it has haste. Exile those tokens at the beginning of the next end step."
  ]

def tyvarsStand : CardDef :=
  fromOracle [
    "Tyvar's Stand",
    "{X}{G}",
    "Instant",
    "Target creature you control gets +X/+X and gains hexproof and indestructible until end of turn. (It can't be the target of spells or abilities your opponents control. Damage and effects that say \"destroy\" don't destroy it.)"
  ]

def umbralCollarZealot : CardDef :=
  fromOracle [
    "Umbral Collar Zealot",
    "{1}{B}",
    "Creature — Human Cleric",
    "3/2",
    "Sacrifice another creature or artifact: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def unboundFlourishing : CardDef :=
  fromOracle [
    "Unbound Flourishing",
    "{2}{G}",
    "Enchantment",
    "Whenever you cast a permanent spell with a mana cost that contains {X}, double the value of X.",
    "Whenever you cast an instant or sorcery spell or activate an ability, if that spell's mana cost or that ability's activation cost contains {X}, copy that spell or ability. You may choose new targets for the copy."
  ]

def vanguardOfTheRestless : CardDef :=
  fromOracle [
    "Vanguard of the Restless",
    "{2}{W}",
    "Creature — Spirit Knight",
    "2/2",
    "Flying",
    "Spirits you control get +1/+1 for each time you've cast your commander from the command zone this game.",
    "Whenever a Spirit you control enters, you may pay {2}{W}. If you do, return this card from your graveyard to the battlefield."
  ]

def vanishingVerse : CardDef :=
  fromOracle [
    "Vanishing Verse",
    "{W}{B}",
    "Instant",
    "Exile target monocolored permanent."
  ]

def veinwitchCoven : CardDef :=
  fromOracle [
    "Veinwitch Coven",
    "{2}{B}",
    "Creature — Vampire Warlock",
    "3/3",
    "Menace",
    "Whenever you gain life, you may pay {B}. If you do, return target creature card from your graveyard to your hand."
  ]

def venerableWarsinger : CardDef :=
  fromOracle [
    "Venerable Warsinger",
    "{1}{R}{W}",
    "Creature — Spirit Cleric",
    "3/3",
    "Vigilance, trample",
    "Whenever this creature deals combat damage to a player, you may return target creature card with mana value X or less from your graveyard to the battlefield, where X is the amount of damage this creature dealt to that player."
  ]

def vernalFen : CardDef :=
  fromOracle [
    "Vernal Fen",
    "Land — Swamp Forest",
    "({T}: Add {B} or {G}.)",
    "This land enters tapped unless you control two or more basic lands."
  ]

def veyranVoiceOfDuality : CardDef :=
  fromOracle [
    "Veyran, Voice of Duality",
    "{1}{U}{R}",
    "Legendary Creature — Efreet Wizard",
    "2/2",
    "Magecraft — Whenever you cast or copy an instant or sorcery spell, Veyran gets +1/+1 until end of turn.",
    "If you casting or copying an instant or sorcery spell causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

def viridescentBog : CardDef :=
  fromOracle [
    "Viridescent Bog",
    "Land",
    "{1}, {T}: Add {B}{G}."
  ]

def visceraSeer : CardDef :=
  fromOracle [
    "Viscera Seer",
    "{B}",
    "Creature — Vampire Wizard",
    "1/1",
    "Sacrifice a creature: Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def volcanicSalvo : CardDef :=
  fromOracle [
    "Volcanic Salvo",
    "{10}{R}{R}",
    "Sorcery",
    "This spell costs {X} less to cast, where X is the total power of creatures you control.",
    "Volcanic Salvo deals 6 damage to each of up to two target creatures and/or planeswalkers."
  ]

def volcanicTorrent : CardDef :=
  fromOracle [
    "Volcanic Torrent",
    "{4}{R}",
    "Sorcery",
    "Cascade (When you cast this spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order.)",
    "Volcanic Torrent deals X damage to each creature and planeswalker your opponents control, where X is the number of spells you've cast this turn."
  ]

def warRoom : CardDef :=
  fromOracle [
    "War Room",
    "Land",
    "{T}: Add {C}.",
    "{3}, {T}, Pay life equal to the number of colors in your commanders' color identity: Draw a card."
  ]

def waveOfReckoning : CardDef :=
  fromOracle [
    "Wave of Reckoning",
    "{4}{W}",
    "Sorcery",
    "Each creature deals damage to itself equal to its power."
  ]

def whiteOrchidPhantom : CardDef :=
  fromOracle [
    "White Orchid Phantom",
    "{W}{W}",
    "Creature — Spirit Knight",
    "2/2",
    "Flying, first strike",
    "When this creature enters, destroy up to one target nonbasic land. Its controller may search their library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def wightOfTheReliquary : CardDef :=
  fromOracle [
    "Wight of the Reliquary",
    "{B}{G}",
    "Creature — Zombie Knight",
    "2/2",
    "Vigilance",
    "This creature gets +1/+1 for each creature card in your graveyard.",
    "{T}, Sacrifice another creature: Search your library for a land card, put it onto the battlefield tapped, then shuffle."
  ]

def windsOfRath : CardDef :=
  fromOracle [
    "Winds of Rath",
    "{3}{W}{W}",
    "Sorcery",
    "Destroy all creatures that aren't enchanted. They can't be regenerated."
  ]

def witchOfTheMoors : CardDef :=
  fromOracle [
    "Witch of the Moors",
    "{3}{B}{B}",
    "Creature — Human Warlock",
    "4/4",
    "Deathtouch",
    "At the beginning of your end step, if you gained life this turn, each opponent sacrifices a creature of their choice and you return up to one target creature card from your graveyard to your hand."
  ]

def witherbloomCampus : CardDef :=
  fromOracle [
    "Witherbloom Campus",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B} or {G}.",
    "{4}, {T}: Scry 1. (Look at the top card of your library. You may put that card on the bottom.)"
  ]

def witherbloomCommand : CardDef :=
  fromOracle [
    "Witherbloom Command",
    "{B}{G}",
    "Sorcery",
    "Choose two —",
    "• Target player mills three cards, then you return a land card from your graveyard to your hand.",
    "• Destroy target noncreature, nonland permanent with mana value 2 or less.",
    "• Target creature gets -3/-1 until end of turn.",
    "• Target opponent loses 2 life and you gain 2 life."
  ]

def woeStrider : CardDef :=
  fromOracle [
    "Woe Strider",
    "{2}{B}",
    "Creature — Horror",
    "3/2",
    "When this creature enters, create a 0/1 white Goat creature token.",
    "Sacrifice another creature: Scry 1.",
    "Escape—{3}{B}{B}, Exile four other cards from your graveyard. (You may cast this card from your graveyard for its escape cost.)",
    "This creature escapes with two +1/+1 counters on it."
  ]

def woodlandCemetery : CardDef :=
  fromOracle [
    "Woodland Cemetery",
    "Land",
    "This land enters tapped unless you control a Swamp or a Forest.",
    "{T}: Add {B} or {G}."
  ]

def yahenniUndyingPartisan : CardDef :=
  fromOracle [
    "Yahenni, Undying Partisan",
    "{2}{B}",
    "Legendary Creature — Aetherborn Vampire",
    "2/2",
    "Haste",
    "Whenever a creature an opponent controls dies, put a +1/+1 counter on Yahenni.",
    "Sacrifice another creature: Yahenni gains indestructible until end of turn."
  ]

def yavimayaBloomsage : CardDef :=
  fromOracle [
    "Yavimaya Bloomsage",
    "{2}{G}",
    "Creature — Dryad Druid",
    "2/2",
    "At the beginning of your end step, put a +1/+1 counter on target creature you control. Then if that creature has power 7 or greater, this creature becomes prepared. (While it's prepared, you may cast a copy of its spell. Doing so unprepares it.)",
    "//PREP//",
    "Channel",
    "{G}{G}",
    "Sorcery",
    "Until end of turn, any time you could activate a mana ability, you may pay 1 life. If you do, add {C}."
  ]

def yavimayaCoast : CardDef :=
  fromOracle [
    "Yavimaya Coast",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {G} or {U}. This land deals 1 damage to you."
  ]

def zimonesHypothesis : CardDef :=
  fromOracle [
    "Zimone's Hypothesis",
    "{3}{U}{U}",
    "Instant",
    "You may put a +1/+1 counter on a creature. Then choose odd or even. Return each creature with power of the chosen quality to its owner's hand. (Zero is even.)"
  ]

def zimoneAllQuestioning : CardDef :=
  fromOracle [
    "Zimone, All-Questioning",
    "{1}{G}{U}",
    "Legendary Creature — Human Wizard",
    "1/1",
    "At the beginning of your end step, if a land entered the battlefield under your control this turn and you control a prime number of lands, create Primo, the Indivisible, a legendary 0/0 green and blue Fractal creature token, then put that many +1/+1 counters on it. (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, and 31 are prime numbers.)"
  ]

def zimoneInfiniteAnalyst : CardDef :=
  fromOracle [
    "Zimone, Infinite Analyst",
    "{1}{G}{U}",
    "Legendary Creature — Human Wizard",
    "0/4",
    "The first spell you cast with {X} in its mana cost each turn costs {1} less to cast for each +1/+1 counter on Zimone.",
    "Whenever you cast your first spell with {X} in its mana cost each turn, put two +1/+1 counters on Zimone."
  ]

def zimoneQuandrixProdigy : CardDef :=
  fromOracle [
    "Zimone, Quandrix Prodigy",
    "{G}{U}",
    "Legendary Creature — Human Wizard",
    "1/2",
    "{1}, {T}: You may put a land card from your hand onto the battlefield tapped.",
    "{4}, {T}: Draw a card. If you control eight or more lands, draw two cards instead."
  ]

def zulaportCutthroat : CardDef :=
  fromOracle [
    "Zulaport Cutthroat",
    "{1}{B}",
    "Creature — Human Rogue Ally",
    "1/1",
    "Whenever this creature or another creature you control dies, each opponent loses 1 life and you gain 1 life."
  ]

/-- Every unique card in Secrets of Strixhaven Commander (SOC). -/
@[irreducible, noinline] def secretsOfStrixhavenCommanderCards : Array CardDef := #[
  abrade,
  abstractPerformance,
  advancedReconstruction,
  aetherGale,
  ajanisChosen,
  alchemistsRefuge,
  alteredEgo,
  angelOfIndemnity,
  angelicDestiny,
  anger,
  anguishedUnmaking,
  animateDead,
  animistsAwakening,
  aoTheDawnSky,
  arcaneDenial,
  arcaneLighthouse,
  arcaneSignet,
  archaeomancersMap,
  archmageEmeritus,
  archonOfSunsGrace,
  armoredSkyhunter,
  assassinsTrophy,
  astralCornucopia,
  atsushiTheBlazingSky,
  augustaOrderReturned,
  awakeningZone,
  balefireLiege,
  battlefieldForge,
  beastWithin,
  beledrosWitherbloom,
  benevolentHydra,
  bigScore,
  biomassMutation,
  bitterthornNissasAnimus,
  blasphemousAct,
  blightMound,
  bloodArtist,
  bloodghast,
  blossomingBogbeast,
  bojukaBog,
  brassInfiniscope,
  brazenBorrower,
  breenaTheDemagogue,
  brudicladTelchorEngineer,
  cascadeBluffs,
  casualtiesOfWar,
  cavesOfKoilos,
  ceaselessConflict,
  chainReaction,
  chainsOfCustody,
  changingLoyalty,
  chaosWarp,
  claimJumper,
  clifftopRetreat,
  coastalPeak,
  coerciveImpetus,
  combatCalligrapher,
  commandTower,
  commandersInsight,
  conspiracyTheorist,
  containmentConstruct,
  creakwoodLiege,
  creativeTechnique,
  cullingRitual,
  cultivate,
  curiosityCrafter,
  currencyConverter,
  curseOfTheSwine,
  cursedMirror,
  danceWithCalamity,
  darksteelMutation,
  deadlyBrew,
  decisiveDenial,
  deekahFractalTheorist,
  deepAnalysis,
  defacingDuskmage,
  defilingDaemogoth,
  desolateMire,
  determinedIteration,
  digThroughTime,
  dinaEssenceBrewer,
  dinaSoulSteeper,
  dirgurFocusmage,
  doomwakeGiant,
  drumbellower,
  eccentricPestfinder,
  eclipsedSteppe,
  eidolonOfCountlessBattles,
  eiganjoDynastorian,
  eldraziConscription,
  elementalistsPalette,
  elusiveOtter,
  elvishMystic,
  emeriaTheSkyRuin,
  entrancingMelody,
  erietteOfTheCharmedApple,
  eurekaMoment,
  excavaTheRisenPast,
  exoticOrchard,
  expansionAlgorithm,
  expressiveIteration,
  fabledPassage,
  faerieMastermind,
  faithlessLooting,
  fallenIdeal,
  fatefulTempest,
  fellwarStone,
  feralAppetite,
  ferrousLake,
  festeringThicket,
  fetidHeath,
  finalAct,
  firemaneCommando,
  flickeringWard,
  floodedGrove,
  forgottenAncient,
  forumFilibuster,
  fractalHarness,
  fracture,
  frostboilSnarl,
  furycalmSnarl,
  furygaleFlocking,
  galazethPrismari,
  ghostlyPrison,
  ghoulishImpetus,
  giftOfImmortality,
  gildedGoose,
  glitteringMassif,
  goldspanDragon,
  goldveinHydra,
  gormaTheGullet,
  grimBackwoods,
  guardianAugmenter,
  guardianScalelord,
  guardianOfFaith,
  gyomeMasterChef,
  hallOfOracles,
  hangarbackWalker,
  hardenedScales,
  harmonicProdigy,
  hatefulEidolon,
  hauntedMire,
  haywireMite,
  heraldOfAmity,
  highMarket,
  hinterlandHarbor,
  hofriGhostforge,
  hydroidKrasis,
  immoralBargain,
  infernalGrasp,
  ingeniousProdigy,
  inkshield,
  inspiredSkypainter,
  intermediateChirography,
  isolatedChapel,
  jadarGhoulcallerOfNephalia,
  kamiOfAncientLaw,
  kamiOfWhisperedHopes,
  karmicGuide,
  keenDuelist,
  killianDecisiveMentor,
  killianInkDuelist,
  kineticOoze,
  korSpiritdancer,
  laeliaTheBladeReforged,
  landTax,
  latticeLibrary,
  leitmotifComposer,
  lifebloodHydra,
  lightningGreaves,
  llanowarWastes,
  loreholdArchivist,
  loreholdCampus,
  lotusField,
  magmaOpus,
  manaBloom,
  manaGeyser,
  manaformHellkite,
  mangaraTheDiplomat,
  martialImpetus,
  mazirekKraulDeathPriest,
  merchantOfVenom,
  millikin,
  mindStone,
  mirrorwingDragon,
  mistveilPlains,
  moldervineReclamation,
  moltenTributary,
  monologueTax,
  moonshakerCavalry,
  morbidOpportunist,
  mortalitySpear,
  muddleTheEverChanging,
  mycoloth,
  mysticSanctuary,
  naktamunLorespinner,
  naturesLore,
  necroblossomSnarl,
  netherTraitor,
  nevThePracticalDean,
  nexusMentality,
  nightsWhisper,
  nilsDisciplineEnforcer,
  ohranFrostfang,
  ominousHarvest,
  opalPalace,
  openTheWay,
  ophiomancer,
  oranRiefTheVastwood,
  overflowingBasin,
  oversimplify,
  owlinSpiralmancer,
  ozolithTheShatteredSpire,
  parasiticImpetus,
  patchworkBanner,
  pathOfAncestry,
  pathToExile,
  pawnOfUlamog,
  pearlEarImperialAdvisor,
  perpetualTimepiece,
  perplexingTest,
  pestInfestation,
  pestRescuer,
  plarggAndNassari,
  plumbTheForbidden,
  priestOfForgottenGods,
  primalMight,
  primoTheUnbounded,
  primordialHydra,
  prismariCampus,
  prismariCommand,
  prismariPianist,
  promiseOfLoyalty,
  pullFromTomorrow,
  quandrixApprentice,
  quandrixCampus,
  quandrixCommand,
  quintoriusFieldHistorian,
  quintoriusHistoryChaser,
  quintoriusLoremaster,
  radiantSummit,
  raffinesGuidance,
  rainSlickedCopse,
  rapidHybridization,
  realityShift,
  redemptionArc,
  redoubledStormsinger,
  relicRetriever,
  reliquaryTower,
  remorsefulCleric,
  renegadeBull,
  replicationTechnique,
  resculpt,
  restlessSpire,
  ribtrussRoaster,
  rionyaFireDancer,
  ripApart,
  riteOfReplication,
  roguesPassage,
  roothaMasteringTheMoment,
  roothaMercurialArtist,
  rousingRefrain,
  ruggedPrairie,
  sacredPeaks,
  sagesReverie,
  sakuraTribeElder,
  scorchedGeyser,
  screamsFromWithin,
  scrivTheObligator,
  secretRendezvous,
  selflessSpirit,
  sentinelsEyes,
  serraParagon,
  sevinnesReclamation,
  shadrixSilverquill,
  shelteredByGhosts,
  shieldedByFaith,
  shineshadowSnarl,
  shivanReef,
  silkguard,
  silverquillCampus,
  skyclaveApparition,
  smotheringAbomination,
  soddenVerdure,
  solRing,
  solemnSimulacrum,
  songbirdsBlessing,
  spiritMantle,
  spiritOfResilience,
  springbloomDruid,
  squeeGoblinNabob,
  sramSeniorEdificer,
  staffOfTheStoryteller,
  starfieldMystic,
  steelbaneHydra,
  stensianSanguinist,
  stonecoilSerpent,
  stormKilnArtist,
  stormcatchMentor,
  stridingShotcaller,
  strokeOfGenius,
  studyHall,
  sulfurFalls,
  sunTitan,
  sunlitMarsh,
  sunscorchedDivide,
  surgeToVictory,
  swordsToPlowshares,
  talismanOfConviction,
  talismanOfCreativity,
  talismanOfCuriosity,
  talismanOfHierarchy,
  talismanOfResilience,
  tanazirQuandrix,
  tangledIslet,
  templeOfEpiphany,
  templeOfMalady,
  templeOfMystery,
  templeOfSilence,
  templeOfTriumph,
  templeOfTheFalseGod,
  tendershootDryad,
  tesharAncestorsApostle,
  theGooseMother,
  threeVisits,
  throesOfChaos,
  thunderclapDrake,
  tocasiasWelcome,
  tomikWielderOfLaw,
  toxicDeluge,
  tragicArrogance,
  transcendentEnvoy,
  treasureCruise,
  troyanGutsyExplorer,
  trudgeGarden,
  turbulentFen,
  turbulentMoor,
  turbulentSprings,
  turbulentSteppe,
  turbulentWilderness,
  twilightMire,
  twinflame,
  tyvarsStand,
  umbralCollarZealot,
  umbralExpanse,
  unboundFlourishing,
  vanguardOfTheRestless,
  vanishingVerse,
  veinwitchCoven,
  venerableWarsinger,
  vernalFen,
  veyranVoiceOfDuality,
  vineglimmerSnarl,
  viridescentBog,
  visceraSeer,
  volcanicSalvo,
  volcanicTorrent,
  warRoom,
  waveOfReckoning,
  whiteOrchidPhantom,
  wightOfTheReliquary,
  windsOfRath,
  witchOfTheMoors,
  witherbloomCampus,
  witherbloomCommand,
  woeStrider,
  woodlandCemetery,
  yahenniUndyingPartisan,
  yavimayaBloomsage,
  yavimayaCoast,
  zimonesHypothesis,
  zimoneAllQuestioning,
  zimoneInfiniteAnalyst,
  zimoneQuandrixProdigy,
  zulaportCutthroat
]

end Mtg.Engine.Catalog
