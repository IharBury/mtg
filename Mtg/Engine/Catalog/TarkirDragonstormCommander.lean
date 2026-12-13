import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Tarkir: Dragonstorm Commander catalog

Oracle characteristics for every unique playable card in
*Tarkir: Dragonstorm Commander* (TDC). Each new card is defined by its official
Gatherer Oracle text, and every rules line is modeled: no card keeps a line as
printed text. Reprints already defined in earlier catalog modules are reused
directly.

Source: Gatherer set `TDC` (https://gatherer.wizards.com/sets/TDC; 411 English
entries across 410 printings deduplicating to 370 unique playable Oracle cards:
158 reprints and 212 new cards). When Scryfall does not match Gatherer,
Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def accessTunnel : CardDef :=
  fromOracle [
    "Access Tunnel",
    "Land",
    "{T}: Add {C}.",
    "{3}, {T}: Target creature with power 3 or less can't be blocked this turn."
  ]

def adaptiveTrainingPost : CardDef :=
  fromOracle [
    "Adaptive Training Post",
    "{2}{U}",
    "Artifact",
    "Whenever you cast an instant or sorcery spell, if this artifact has fewer than three charge counters on it, put a charge counter on it.",
    "Remove three charge counters from this artifact: When you next cast an instant or sorcery spell this turn, copy it and you may choose new targets for the copy."
  ]

def afterlifeFromTheLoam : CardDef :=
  fromOracle [
    "Afterlife from the Loam",
    "{5}{B}{B}{B}",
    "Sorcery",
    "Delve (Each card you exile from your graveyard while casting this spell pays for {1}.)",
    "For each player, choose up to one target creature card in that player's graveyard. Put those cards onto the battlefield under your control. They're Zombies in addition to their other types."
  ]

def ainokStrikeLeader : CardDef :=
  fromOracle [
    "Ainok Strike Leader",
    "{1}{W}",
    "Creature — Dog Warrior",
    "2/2",
    "Whenever you attack with this creature and/or your commander, for each opponent, create a 1/1 red Goblin creature token that's tapped and attacking that player.",
    "Sacrifice this creature: Creature tokens you control gain indestructible until end of turn."
  ]

def alignedHeart : CardDef :=
  fromOracle [
    "Aligned Heart",
    "{2}{W}",
    "Enchantment",
    "Flurry — Whenever you cast your second spell each turn, put a rally counter on this enchantment. Then create a 1/1 white Monk creature token with prowess for each rally counter on it. (Whenever you cast a noncreature spell, the token gets +1/+1 until end of turn.)"
  ]

def amphinMutineer : CardDef :=
  fromOracle [
    "Amphin Mutineer",
    "{3}{U}",
    "Creature — Salamander Pirate",
    "3/3",
    "When this creature enters, exile up to one target non-Salamander creature. That creature's controller creates a 4/3 blue Salamander Warrior creature token.",
    "Encore {4}{U}{U} ({4}{U}{U}, Exile this card from your graveyard: For each opponent, create a token copy that attacks that opponent this turn if able. They gain haste. Sacrifice them at the beginning of the next end step. Activate only as a sorcery.)"
  ]

def ancestralVision : CardDef :=
  fromOracle [
    "Ancestral Vision",
    "Sorcery",
    "Color indicator: Blue",
    "Suspend 4—{U} (Rather than cast this card from your hand, pay {U} and exile it with four time counters on it. At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost.)",
    "Target player draws three cards."
  ]

def angelOfInvention : CardDef :=
  fromOracle [
    "Angel of Invention",
    "{3}{W}{W}",
    "Creature — Angel",
    "2/1",
    "Flying, vigilance, lifelink",
    "Fabricate 2 (When this creature enters, put two +1/+1 counters on it or create two 1/1 colorless Servo artifact creature tokens.)",
    "Other creatures you control get +1/+1."
  ]

def arborAdherent : CardDef :=
  fromOracle [
    "Arbor Adherent",
    "{3}{G}",
    "Creature — Dog Druid",
    "2/4",
    "{T}: Add one mana of any color.",
    "{T}: Add X mana of any one color, where X is the greatest toughness among other creatures you control."
  ]

def arborealGrazer : CardDef :=
  fromOracle [
    "Arboreal Grazer",
    "{G}",
    "Creature — Sloth Beast",
    "0/3",
    "Reach",
    "When this creature enters, you may put a land card from your hand onto the battlefield tapped."
  ]

def aronBenaliasRuin : CardDef :=
  fromOracle [
    "Aron, Benalia's Ruin",
    "{W}{W}{B}",
    "Legendary Creature — Phyrexian Human",
    "3/3",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "{W}{B}, {T}, Sacrifice another creature: Put a +1/+1 counter on each creature you control."
  ]

def assaultFormation : CardDef :=
  fromOracle [
    "Assault Formation",
    "{1}{G}",
    "Enchantment",
    "Each creature you control assigns combat damage equal to its toughness rather than its power.",
    "{G}: Target creature with defender can attack this turn as though it didn't have defender.",
    "{2}{G}: Creatures you control get +0/+1 until end of turn."
  ]

def atarkaWorldRender : CardDef :=
  fromOracle [
    "Atarka, World Render",
    "{5}{R}{G}",
    "Legendary Creature — Dragon",
    "6/4",
    "Flying, trample",
    "Whenever a Dragon you control attacks, it gains double strike until end of turn."
  ]

def axebaneGuardian : CardDef :=
  fromOracle [
    "Axebane Guardian",
    "{2}{G}",
    "Creature — Human Druid",
    "0/3",
    "Defender",
    "{T}: Add X mana in any combination of colors, where X is the number of creatures you control with defender."
  ]

def baldinCenturyHerdmaster : CardDef :=
  fromOracle [
    "Baldin, Century Herdmaster",
    "{4}{W}{W}",
    "Legendary Creature — Human Warrior",
    "0/7",
    "During your turn, each creature assigns combat damage equal to its toughness rather than its power.",
    "Whenever Baldin attacks, up to one hundred target creatures each get +0/+X until end of turn, where X is the number of cards in your hand."
  ]

def baralAndKariZev : CardDef :=
  fromOracle [
    "Baral and Kari Zev",
    "{1}{U}{R}",
    "Legendary Creature — Human",
    "2/4",
    "First strike, menace",
    "Whenever you cast your first instant or sorcery spell each turn, you may cast a spell with lesser mana value that shares a card type with it from your hand without paying its mana cost. If you don't, create First Mate Ragavan, a legendary 2/1 red Monkey Pirate creature token. It gains haste until end of turn."
  ]

def baralsExpertise : CardDef :=
  fromOracle [
    "Baral's Expertise",
    "{3}{U}{U}",
    "Sorcery",
    "Return up to three target artifacts and/or creatures to their owners' hands.",
    "You may cast a spell with mana value 4 or less from your hand without paying its mana cost."
  ]

def becomeTheAvalanche : CardDef :=
  fromOracle [
    "Become the Avalanche",
    "{4}{G}{G}",
    "Sorcery",
    "Draw a card for each creature you control with power 4 or greater. Then creatures you control get +X/+X until end of turn, where X is the number of cards in your hand."
  ]

def beetlebackChief : CardDef :=
  fromOracle [
    "Beetleback Chief",
    "{2}{R}{R}",
    "Creature — Goblin Warrior",
    "2/2",
    "When this creature enters, create two 1/1 red Goblin creature tokens."
  ]

def behindTheScenes : CardDef :=
  fromOracle [
    "Behind the Scenes",
    "{2}{B}",
    "Enchantment",
    "Creatures you control have skulk. (They can't be blocked by creatures with greater power.)",
    "{4}{W}: Creatures you control get +1/+1 until end of turn."
  ]

def betorAncestorsVoice : CardDef :=
  fromOracle [
    "Betor, Ancestor's Voice",
    "{2}{W}{B}{G}",
    "Legendary Creature — Spirit Dragon",
    "3/5",
    "Flying, lifelink",
    "At the beginning of your end step, put a number of +1/+1 counters on up to one other target creature you control equal to the amount of life you gained this turn. Return up to one target creature card with mana value less than or equal to the amount of life you lost this turn from your graveyard to the battlefield."
  ]

def bladeOfSelves : CardDef :=
  fromOracle [
    "Blade of Selves",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature has myriad. (Whenever it attacks, for each opponent other than defending player, you may create a token copy that's tapped and attacking that player or a planeswalker they control. Exile the tokens at end of combat.)",
    "Equip {4}"
  ]

def blightPile : CardDef :=
  fromOracle [
    "Blight Pile",
    "{1}{B}",
    "Creature — Phyrexian",
    "3/3",
    "Defender",
    "{2}{B}, {T}: Each opponent loses X life, where X is the number of creatures with defender you control."
  ]

def boneDevourer : CardDef :=
  fromOracle [
    "Bone Devourer",
    "{3}{B}",
    "Creature — Dragon",
    "2/2",
    "Flash",
    "Flying",
    "This creature enters with a number of +1/+1 counters on it equal to the number of creatures that died this turn.",
    "When this creature dies, you draw X cards and you lose X life, where X is the number of +1/+1 counters on it."
  ]

def borosSignet : CardDef :=
  fromOracle [
    "Boros Signet",
    "{2}",
    "Artifact",
    "{1}, {T}: Add {R}{W}."
  ]

def bountifulLandscape : CardDef :=
  fromOracle [
    "Bountiful Landscape",
    "Land",
    "{T}: Add {C}.",
    "{T}, Sacrifice this land: Search your library for a basic Forest, Island, or Mountain card, put it onto the battlefield tapped, then shuffle.",
    "Cycling {G}{U}{R} ({G}{U}{R}, Discard this card: Draw a card.)"
  ]

def broodcallerScourge : CardDef :=
  fromOracle [
    "Broodcaller Scourge",
    "{5}{G}{G}",
    "Creature — Dragon",
    "5/7",
    "Flying",
    "Whenever one or more Dragons you control deal combat damage to a player, you may put a permanent card with mana value less than or equal to that damage from your hand onto the battlefield."
  ]

def calderaPyremaw : CardDef :=
  fromOracle [
    "Caldera Pyremaw",
    "{3}{R}{R}",
    "Creature — Dragon",
    "3/3",
    "Flying",
    "Whenever you cast an instant or sorcery spell, put a +1/+1 counter on this creature. Then this creature deals damage equal to its power to target opponent."
  ]

def canopyGargantuan : CardDef :=
  fromOracle [
    "Canopy Gargantuan",
    "{5}{G}{G}",
    "Creature — Dragon",
    "7/7",
    "Flying, ward {2}",
    "At the beginning of your upkeep, put a number of +1/+1 counters on each other creature you control equal to that creature's toughness."
  ]

def carvenCaryatid : CardDef :=
  fromOracle [
    "Carven Caryatid",
    "{1}{G}{G}",
    "Creature — Spirit",
    "2/5",
    "Defender (This creature can't attack.)",
    "When this creature enters, draw a card."
  ]

def castleArdenvale : CardDef :=
  fromOracle [
    "Castle Ardenvale",
    "Land",
    "This land enters tapped unless you control a Plains.",
    "{T}: Add {W}.",
    "{2}{W}{W}, {T}: Create a 1/1 white Human creature token."
  ]

def castleEmbereth : CardDef :=
  fromOracle [
    "Castle Embereth",
    "Land",
    "This land enters tapped unless you control a Mountain.",
    "{T}: Add {R}.",
    "{1}{R}{R}, {T}: Creatures you control get +1/+0 until end of turn."
  ]

def cephalidColiseum : CardDef :=
  fromOracle [
    "Cephalid Coliseum",
    "Land",
    "{T}: Add {U}. This land deals 1 damage to you.",
    "Threshold — {U}, {T}, Sacrifice this land: Target player draws three cards, then discards three cards. Activate only if there are seven or more cards in your graveyard."
  ]

def chitteringWitch : CardDef :=
  fromOracle [
    "Chittering Witch",
    "{3}{B}",
    "Creature — Human Warlock",
    "2/2",
    "When this creature enters, create a number of 1/1 black Rat creature tokens equal to the number of opponents you have.",
    "{1}{B}, Sacrifice a creature: Target creature gets -2/-2 until end of turn."
  ]

def colfenorsUrn : CardDef :=
  fromOracle [
    "Colfenor's Urn",
    "{3}",
    "Artifact",
    "Whenever a creature with toughness 4 or greater is put into your graveyard from the battlefield, you may exile it.",
    "At the beginning of the end step, if three or more cards have been exiled with this artifact, sacrifice it. If you do, return those cards to the battlefield under their owner's control."
  ]

def colossalGraveReaver : CardDef :=
  fromOracle [
    "Colossal Grave-Reaver",
    "{6}{B}{G}",
    "Creature — Dragon",
    "7/6",
    "Flying",
    "Whenever this creature enters or attacks, mill three cards.",
    "Whenever one or more creature cards are put into your graveyard from your library, put one of them onto the battlefield."
  ]

def commandersInsignia : CardDef :=
  fromOracle [
    "Commander's Insignia",
    "{2}{W}{W}",
    "Enchantment",
    "Creatures you control get +1/+1 for each time you've cast your commander from the command zone this game."
  ]

def compulsiveResearch : CardDef :=
  fromOracle [
    "Compulsive Research",
    "{2}{U}",
    "Sorcery",
    "Target player draws three cards. Then that player discards two cards unless they discard a land card."
  ]

def consumingAberration : CardDef :=
  fromOracle [
    "Consuming Aberration",
    "{3}{U}{B}",
    "Creature — Horror",
    "*/*",
    "Consuming Aberration's power and toughness are each equal to the number of cards in your opponents' graveyards.",
    "Whenever you cast a spell, each opponent reveals cards from the top of their library until they reveal a land card, then puts those cards into their graveyard."
  ]

def crashingDrawbridge : CardDef :=
  fromOracle [
    "Crashing Drawbridge",
    "{2}",
    "Artifact Creature — Wall",
    "0/4",
    "Defender",
    "{T}: Creatures you control gain haste until end of turn."
  ]

def crawlingSensation : CardDef :=
  fromOracle [
    "Crawling Sensation",
    "{2}{G}",
    "Enchantment",
    "At the beginning of your upkeep, you may mill two cards. (You may put the top two cards of your library into your graveyard.)",
    "Whenever one or more land cards are put into your graveyard from anywhere for the first time each turn, create a 1/1 green Insect creature token."
  ]

def cryptOfAgadeem : CardDef :=
  fromOracle [
    "Crypt of Agadeem",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B}.",
    "{2}, {T}: Add {B} for each black creature card in your graveyard."
  ]

def curseOfOpulence : CardDef :=
  fromOracle [
    "Curse of Opulence",
    "{R}",
    "Enchantment — Aura Curse",
    "Enchant player",
    "Whenever enchanted player is attacked, create a Gold token. Each opponent attacking that player does the same. (A Gold token is an artifact with \"Sacrifice this token: Add one mana of any color.\")"
  ]

def deceptiveFrostkite : CardDef :=
  fromOracle [
    "Deceptive Frostkite",
    "{U}{U}",
    "Creature — Dragon",
    "1/1",
    "Flying",
    "You may have this creature enter as a copy of a creature you control with power 4 or greater, except it's a Dragon in addition to its other types and it has flying."
  ]

def deceptiveLandscape : CardDef :=
  fromOracle [
    "Deceptive Landscape",
    "Land",
    "{T}: Add {C}.",
    "{T}, Sacrifice this land: Search your library for a basic Plains, Swamp, or Forest card, put it onto the battlefield tapped, then shuffle.",
    "Cycling {W}{B}{G} ({W}{B}{G}, Discard this card: Draw a card.)"
  ]

def discipleOfBolas : CardDef :=
  fromOracle [
    "Disciple of Bolas",
    "{3}{B}",
    "Creature — Human Wizard",
    "2/1",
    "When this creature enters, sacrifice another creature. You gain X life and draw X cards, where X is that creature's power."
  ]

def divinerOfMist : CardDef :=
  fromOracle [
    "Diviner of Mist",
    "{4}{U}",
    "Creature — Dragon",
    "4/5",
    "Flying",
    "Whenever this creature attacks, mill four cards. You may cast an instant or sorcery spell from your graveyard with mana value 4 or less without paying its mana cost. If that spell would be put into your graveyard, exile it instead."
  ]

def draconicLore : CardDef :=
  fromOracle [
    "Draconic Lore",
    "{5}{U}",
    "Instant",
    "This spell costs {2} less to cast if you control a Dragon.",
    "Draw three cards."
  ]

def dragonTempest : CardDef :=
  fromOracle [
    "Dragon Tempest",
    "{1}{R}",
    "Enchantment",
    "Whenever a creature you control with flying enters, it gains haste until end of turn.",
    "Whenever a Dragon you control enters, it deals X damage to any target, where X is the number of Dragons you control."
  ]

def dragonsHoard : CardDef :=
  fromOracle [
    "Dragon's Hoard",
    "{3}",
    "Artifact",
    "Whenever a Dragon you control enters, put a gold counter on this artifact.",
    "{T}, Remove a gold counter from this artifact: Draw a card.",
    "{T}: Add one mana of any color."
  ]

def dragonlordAtarka : CardDef :=
  fromOracle [
    "Dragonlord Atarka",
    "{5}{R}{G}",
    "Legendary Creature — Elder Dragon",
    "8/8",
    "Flying, trample",
    "When Dragonlord Atarka enters, it deals 5 damage divided as you choose among any number of target creatures and/or planeswalkers your opponents control."
  ]

def dragonlordDromoka : CardDef :=
  fromOracle [
    "Dragonlord Dromoka",
    "{4}{G}{W}",
    "Legendary Creature — Elder Dragon",
    "5/7",
    "This spell can't be countered.",
    "Flying, lifelink",
    "Your opponents can't cast spells during your turn."
  ]

def dragonlordsServant : CardDef :=
  fromOracle [
    "Dragonlord's Servant",
    "{1}{R}",
    "Creature — Goblin Shaman",
    "1/3",
    "Dragon spells you cast cost {1} less to cast."
  ]

def dragonmasterOutcast : CardDef :=
  fromOracle [
    "Dragonmaster Outcast",
    "{R}",
    "Creature — Human Shaman",
    "1/1",
    "At the beginning of your upkeep, if you control six or more lands, create a 5/5 red Dragon creature token with flying."
  ]

def drownyardTemple : CardDef :=
  fromOracle [
    "Drownyard Temple",
    "Land",
    "{T}: Add {C}.",
    "{3}: Return this card from your graveyard to the battlefield tapped."
  ]

def electrodominance : CardDef :=
  fromOracle [
    "Electrodominance",
    "{X}{R}{R}",
    "Instant",
    "Electrodominance deals X damage to any target. You may cast a spell with mana value X or less from your hand without paying its mana cost."
  ]

def eliminateTheCompetition : CardDef :=
  fromOracle [
    "Eliminate the Competition",
    "{4}{B}",
    "Sorcery",
    "As an additional cost to cast this spell, sacrifice X creatures.",
    "Destroy X target creatures."
  ]

def elshaThreefoldMaster : CardDef :=
  fromOracle [
    "Elsha, Threefold Master",
    "{U}{R}{W}",
    "Legendary Creature — Djinn Monk",
    "1/1",
    "Trample",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "Whenever Elsha deals combat damage to a player, create that many 1/1 white Monk creature tokens with prowess."
  ]

def emeriaAngel : CardDef :=
  fromOracle [
    "Emeria Angel",
    "{2}{W}{W}",
    "Creature — Angel",
    "3/3",
    "Flying",
    "Landfall — Whenever a land you control enters, you may create a 1/1 white Bird creature token with flying."
  ]

def eshkiTemursRoar : CardDef :=
  fromOracle [
    "Eshki, Temur's Roar",
    "{G}{U}{R}",
    "Legendary Creature — Human Warrior",
    "2/2",
    "Whenever you cast a creature spell, put a +1/+1 counter on Eshki. If that spell's power is 4 or greater, draw a card. If that spell's power is 6 or greater, Eshki deals damage equal to Eshki's power to each opponent."
  ]

def expansionExplosion : CardDef :=
  fromOracle [
    "Expansion",
    "{U/R}{U/R}",
    "Instant",
    "Copy target instant or sorcery spell with mana value 4 or less. You may choose new targets for the copy.",
    "//SPLIT//",
    "Explosion",
    "{X}{U}{U}{R}{R}",
    "Instant",
    "Explosion deals X damage to any target. Target player draws X cards."
  ]

def expelTheInterlopers : CardDef :=
  fromOracle [
    "Expel the Interlopers",
    "{3}{W}{W}",
    "Sorcery",
    "Choose a number between 0 and 10. Destroy all creatures with power greater than or equal to the chosen number."
  ]

def felotharTheSteadfast : CardDef :=
  fromOracle [
    "Felothar the Steadfast",
    "{1}{W}{B}{G}",
    "Legendary Creature — Human Warrior",
    "0/5",
    "Each creature you control assigns combat damage equal to its toughness rather than its power.",
    "Creatures you control can attack as though they didn't have defender.",
    "{3}, {T}, Sacrifice another creature: Draw cards equal to the sacrificed creature's toughness, then discard cards equal to its power."
  ]

def floralEvoker : CardDef :=
  fromOracle [
    "Floral Evoker",
    "{2}{G}",
    "Creature — Snake Druid",
    "2/3",
    "Landfall — Whenever a land you control enters, put a +1/+1 counter on this creature.",
    "{G}, Discard a creature card: Return target land card from your graveyard to the battlefield tapped."
  ]

def forbiddenAlchemy : CardDef :=
  fromOracle [
    "Forbidden Alchemy",
    "{2}{U}",
    "Instant",
    "Look at the top four cards of your library. Put one of them into your hand and the rest into your graveyard.",
    "Flashback {6}{B} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def forebodingLandscape : CardDef :=
  fromOracle [
    "Foreboding Landscape",
    "Land",
    "{T}: Add {C}.",
    "{T}, Sacrifice this land: Search your library for a basic Swamp, Forest, or Island card, put it onto the battlefield tapped, then shuffle.",
    "Cycling {B}{G}{U} ({B}{G}{U}, Discard this card: Draw a card.)"
  ]

def frontierSiege : CardDef :=
  fromOracle [
    "Frontier Siege",
    "{3}{G}",
    "Enchantment",
    "As this enchantment enters, choose Khans or Dragons.",
    "• Khans — At the beginning of each of your main phases, add {G}{G}.",
    "• Dragons — Whenever a creature you control with flying enters, you may have it fight target creature you don't control."
  ]

def gadrakTheCrownScourge : CardDef :=
  fromOracle [
    "Gadrak, the Crown-Scourge",
    "{2}{R}",
    "Legendary Creature — Dragon",
    "5/4",
    "Flying",
    "Gadrak can't attack unless you control four or more artifacts.",
    "At the beginning of your end step, create a Treasure token for each nontoken creature that died this turn. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def glorybringer : CardDef :=
  fromOracle [
    "Glorybringer",
    "{3}{R}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying, haste",
    "You may exert this creature as it attacks. When you do, it deals 4 damage to target non-Dragon creature an opponent controls. (An exerted creature won't untap during your next untap step.)"
  ]

def goblinElectromancer : CardDef :=
  fromOracle [
    "Goblin Electromancer",
    "{U}{R}",
    "Creature — Goblin Wizard",
    "2/2",
    "Instant and sorcery spells you cast cost {1} less to cast."
  ]

def goldlustTriad : CardDef :=
  fromOracle [
    "Goldlust Triad",
    "{4}{R}",
    "Creature — Dragon",
    "4/3",
    "Flying",
    "Myriad (Whenever this creature attacks, for each opponent other than defending player, you may create a token copy that's tapped and attacking that player or a planeswalker they control. Exile the tokens at end of combat.)",
    "Whenever this creature deals combat damage to a player, create a Treasure token."
  ]

def goldnightCommander : CardDef :=
  fromOracle [
    "Goldnight Commander",
    "{3}{W}",
    "Creature — Human Cleric Soldier",
    "2/2",
    "Whenever another creature you control enters, creatures you control get +1/+1 until end of turn."
  ]

def grappleWithThePast : CardDef :=
  fromOracle [
    "Grapple with the Past",
    "{1}{G}",
    "Instant",
    "Mill three cards, then you may return a creature or land card from your graveyard to your hand. (To mill three cards, put the top three cards of your library into your graveyard.)"
  ]

def gravecrawler : CardDef :=
  fromOracle [
    "Gravecrawler",
    "{B}",
    "Creature — Zombie",
    "2/1",
    "This creature can't block.",
    "You may cast this card from your graveyard as long as you control a Zombie."
  ]

def grenzoHavocRaiser : CardDef :=
  fromOracle [
    "Grenzo, Havoc Raiser",
    "{R}{R}",
    "Legendary Creature — Goblin Rogue",
    "2/2",
    "Whenever a creature you control deals combat damage to a player, choose one —",
    "• Goad target creature that player controls.",
    "• Exile the top card of that player's library. Until end of turn, you may cast that card and you may spend mana as though it were mana of any color to cast that spell."
  ]

def grislySalvage : CardDef :=
  fromOracle [
    "Grisly Salvage",
    "{B}{G}",
    "Instant",
    "Reveal the top five cards of your library. You may put a creature or land card from among them into your hand. Put the rest into your graveyard."
  ]

def hammerheadTyrant : CardDef :=
  fromOracle [
    "Hammerhead Tyrant",
    "{4}{U}{U}",
    "Creature — Dragon",
    "6/6",
    "Flying",
    "Whenever you cast a spell, return up to one target nonland permanent an opponent controls with mana value less than or equal to that spell's mana value to its owner's hand."
  ]

def harbingerOfTheHunt : CardDef :=
  fromOracle [
    "Harbinger of the Hunt",
    "{3}{R}{G}",
    "Creature — Dragon",
    "5/3",
    "Flying",
    "{2}{R}: This creature deals 1 damage to each creature without flying.",
    "{2}{G}: This creature deals 1 damage to each other creature with flying."
  ]

def haughtyDjinn : CardDef :=
  fromOracle [
    "Haughty Djinn",
    "{1}{U}{U}",
    "Creature — Djinn",
    "*/4",
    "Flying",
    "Haughty Djinn's power is equal to the number of instant and sorcery cards in your graveyard.",
    "Instant and sorcery spells you cast cost {1} less to cast."
  ]

def havenOfTheSpiritDragon : CardDef :=
  fromOracle [
    "Haven of the Spirit Dragon",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color. Spend this mana only to cast a Dragon creature spell.",
    "{2}, {T}, Sacrifice this land: Return target Dragon creature card or Ugin planeswalker card from your graveyard to your hand."
  ]

def hedronCrab : CardDef :=
  fromOracle [
    "Hedron Crab",
    "{U}",
    "Creature — Crab",
    "0/2",
    "Landfall — Whenever a land you control enters, target player mills three cards. (They put the top three cards of their library into their graveyard.)"
  ]

def hellkiteCourser : CardDef :=
  fromOracle [
    "Hellkite Courser",
    "{4}{R}{R}",
    "Creature — Dragon",
    "6/5",
    "Flying",
    "When this creature enters, you may put a commander you own from the command zone onto the battlefield. It gains haste. Return it to the command zone at the beginning of the next end step."
  ]

def heroOfBladehold : CardDef :=
  fromOracle [
    "Hero of Bladehold",
    "{2}{W}{W}",
    "Creature — Human Knight",
    "3/4",
    "Battle cry (Whenever this creature attacks, each other attacking creature gets +1/+0 until end of turn.)",
    "Whenever this creature attacks, create two 1/1 white Soldier creature tokens that are tapped and attacking."
  ]

def hornetNest : CardDef :=
  fromOracle [
    "Hornet Nest",
    "{2}{G}",
    "Creature — Insect",
    "0/2",
    "Defender (This creature can't attack.)",
    "Whenever this creature is dealt damage, create that many 1/1 green Insect creature tokens with flying and deathtouch. (Any amount of damage a creature with deathtouch deals to a creature is enough to destroy it.)"
  ]

def hourOfReckoning : CardDef :=
  fromOracle [
    "Hour of Reckoning",
    "{4}{W}{W}{W}",
    "Sorcery",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Destroy all nontoken creatures."
  ]

def idolOfOblivion : CardDef :=
  fromOracle [
    "Idol of Oblivion",
    "{2}",
    "Artifact",
    "{T}: Draw a card. Activate only if you created a token this turn.",
    "{8}, {T}, Sacrifice this artifact: Create a 10/10 colorless Eldrazi creature token."
  ]

def ikraShidiqiTheUsurper : CardDef :=
  fromOracle [
    "Ikra Shidiqi, the Usurper",
    "{3}{B}{G}",
    "Legendary Creature — Snake Wizard",
    "3/7",
    "Menace",
    "Whenever a creature you control deals combat damage to a player, you gain life equal to that creature's toughness.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def indomitableAncients : CardDef :=
  fromOracle [
    "Indomitable Ancients",
    "{2}{W}{W}",
    "Creature — Treefolk Warrior",
    "2/10"
  ]

def indulgingPatrician : CardDef :=
  fromOracle [
    "Indulging Patrician",
    "{1}{W}{B}",
    "Creature — Vampire Noble",
    "1/4",
    "Flying",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "At the beginning of your end step, if you gained 3 or more life this turn, each opponent loses 3 life."
  ]

def infantryShield : CardDef :=
  fromOracle [
    "Infantry Shield",
    "{2}{R}",
    "Artifact — Equipment",
    "Equipped creature has menace and mobilize X, where X is its power. (Whenever it attacks, create X tapped and attacking 1/1 red Warrior creature tokens. Sacrifice them at the beginning of the next end step.)",
    "Equip {2}"
  ]

def ironwillForger : CardDef :=
  fromOracle [
    "Ironwill Forger",
    "{3}{W}",
    "Creature — Orc Artificer",
    "3/3",
    "Lieutenant — At the beginning of combat on your turn, if you control your commander, target nonlegendary creature you control gains myriad until end of turn. (Whenever it attacks, for each opponent other than defending player, you may create a token copy that's tapped and attacking that player or a planeswalker they control. Exile the tokens at end of combat.)"
  ]

def jaddiOffshoot : CardDef :=
  fromOracle [
    "Jaddi Offshoot",
    "{G}",
    "Creature — Plant",
    "0/3",
    "Defender",
    "Landfall — Whenever a land you control enters, you gain 1 life."
  ]

def jaradGolgariLichLord : CardDef :=
  fromOracle [
    "Jarad, Golgari Lich Lord",
    "{B}{B}{G}{G}",
    "Legendary Creature — Zombie Elf",
    "2/2",
    "Jarad gets +1/+1 for each creature card in your graveyard.",
    "{1}{B}{G}, Sacrifice another creature: Each opponent loses life equal to the sacrificed creature's power.",
    "Sacrifice a Swamp and a Forest: Return this card from your graveyard to your hand."
  ]

def jawsOfDefeat : CardDef :=
  fromOracle [
    "Jaws of Defeat",
    "{3}{B}",
    "Enchantment",
    "Whenever a creature you control enters, target opponent loses life equal to the difference between that creature's power and its toughness."
  ]

def junjiTheMidnightSky : CardDef :=
  fromOracle [
    "Junji, the Midnight Sky",
    "{3}{B}{B}",
    "Legendary Creature — Dragon Spirit",
    "5/5",
    "Flying, menace",
    "When Junji dies, choose one —",
    "• Each opponent discards two cards and loses 2 life.",
    "• Put target non-Dragon creature card from a graveyard onto the battlefield under your control. You lose 2 life."
  ]

def kayaGeistHunter : CardDef :=
  fromOracle [
    "Kaya, Geist Hunter",
    "{1}{W}{B}",
    "Legendary Planeswalker — Kaya",
    "Loyalty: 3",
    "+1: Creatures you control gain deathtouch until end of turn. Put a +1/+1 counter on up to one target creature token you control.",
    "−2: Until end of turn, if one or more tokens would be created under your control, twice that many of those tokens are created instead.",
    "−6: Exile all cards from all graveyards, then create a 1/1 white Spirit creature token with flying for each card exiled this way."
  ]

def keigaTheTideStar : CardDef :=
  fromOracle [
    "Keiga, the Tide Star",
    "{5}{U}",
    "Legendary Creature — Dragon Spirit",
    "5/5",
    "Flying",
    "When Keiga dies, gain control of target creature."
  ]

def kessigWolfRun : CardDef :=
  fromOracle [
    "Kessig Wolf Run",
    "Land",
    "{T}: Add {C}.",
    "{X}{R}{G}, {T}: Target creature gets +X/+0 and gains trample until end of turn."
  ]

def kotisSibsigChampion : CardDef :=
  fromOracle [
    "Kotis, Sibsig Champion",
    "{B}{G}{U}",
    "Legendary Creature — Zombie Warrior",
    "3/3",
    "Once during each of your turns, you may cast a creature spell from your graveyard by exiling three other cards from your graveyard in addition to paying its other costs.",
    "Whenever one or more creatures you control enter, if one or more of them entered from a graveyard or was cast from a graveyard, put two +1/+1 counters on Kotis."
  ]

def lathlissDragonQueen : CardDef :=
  fromOracle [
    "Lathliss, Dragon Queen",
    "{4}{R}{R}",
    "Legendary Creature — Dragon",
    "6/6",
    "Flying",
    "Whenever another nontoken Dragon you control enters, create a 5/5 red Dragon creature token with flying.",
    "{1}{R}: Dragons you control get +1/+0 until end of turn."
  ]

def legionLoyalty : CardDef :=
  fromOracle [
    "Legion Loyalty",
    "{6}{W}{W}",
    "Enchantment",
    "Creatures you control have myriad. (Whenever a creature with myriad attacks, for each opponent other than defending player, you may create a token copy that's tapped and attacking that player or a planeswalker they control. Exile the tokens at end of combat.)"
  ]

def legionWarboss : CardDef :=
  fromOracle [
    "Legion Warboss",
    "{2}{R}",
    "Creature — Goblin Soldier",
    "2/2",
    "Mentor (Whenever this creature attacks, put a +1/+1 counter on target attacking creature with lesser power.)",
    "At the beginning of combat on your turn, create a 1/1 red Goblin creature token. That token gains haste until end of turn and attacks this combat if able."
  ]

def leylineTyrant : CardDef :=
  fromOracle [
    "Leyline Tyrant",
    "{2}{R}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying",
    "You don't lose unspent red mana as steps and phases end.",
    "When this creature dies, you may pay any amount of {R}. When you do, it deals that much damage to any target."
  ]

def lierDiscipleOfTheDrowned : CardDef :=
  fromOracle [
    "Lier, Disciple of the Drowned",
    "{3}{U}{U}",
    "Legendary Creature — Human Wizard",
    "3/4",
    "Spells can't be countered.",
    "Each instant and sorcery card in your graveyard has flashback. The flashback cost is equal to that card's mana cost."
  ]

def livingDeath : CardDef :=
  fromOracle [
    "Living Death",
    "{3}{B}{B}",
    "Sorcery",
    "Each player exiles all creature cards from their graveyard, then sacrifices all creatures they control, then puts all cards they exiled this way onto the battlefield."
  ]

def lordOfExtinction : CardDef :=
  fromOracle [
    "Lord of Extinction",
    "{3}{B}{G}",
    "Creature — Elemental",
    "*/*",
    "Lord of Extinction's power and toughness are each equal to the number of cards in all graveyards."
  ]

def lordOfTheForsaken : CardDef :=
  fromOracle [
    "Lord of the Forsaken",
    "{4}{B}{B}",
    "Creature — Demon",
    "6/6",
    "Flying, trample",
    "{B}, Sacrifice another creature: Target player mills three cards.",
    "Pay 1 life: Add {C}. Spend this mana only to cast a spell from your graveyard."
  ]

def loyalApprentice : CardDef :=
  fromOracle [
    "Loyal Apprentice",
    "{1}{R}",
    "Creature — Human Artificer",
    "2/1",
    "Haste",
    "Lieutenant — At the beginning of combat on your turn, if you control your commander, create a 1/1 colorless Thopter artifact creature token with flying. That token gains haste until end of turn."
  ]

def memorialToFolly : CardDef :=
  fromOracle [
    "Memorial to Folly",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B}.",
    "{2}{B}, {T}, Sacrifice this land: Return target creature card from your graveyard to your hand."
  ]

def merenOfClanNelToth : CardDef :=
  fromOracle [
    "Meren of Clan Nel Toth",
    "{2}{B}{G}",
    "Legendary Creature — Human Shaman",
    "3/4",
    "Whenever another creature you control dies, you get an experience counter.",
    "At the beginning of your end step, choose target creature card in your graveyard. If that card's mana value is less than or equal to the number of experience counters you have, return it to the battlefield. Otherwise, put it into your hand."
  ]

def migrationPath : CardDef :=
  fromOracle [
    "Migration Path",
    "{3}{G}",
    "Sorcery",
    "Search your library for up to two basic land cards, put them onto the battlefield tapped, then shuffle.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def mindbladeRender : CardDef :=
  fromOracle [
    "Mindblade Render",
    "{1}{B}",
    "Creature — Azra Warrior",
    "1/3",
    "Whenever your opponents are dealt combat damage, if any of that damage was dealt by a Warrior, you draw a card and you lose 1 life."
  ]

def monasteryMentor : CardDef :=
  fromOracle [
    "Monastery Mentor",
    "{2}{W}",
    "Creature — Human Monk",
    "2/2",
    "Prowess (Whenever you cast a noncreature spell, this creature gets +1/+1 until end of turn.)",
    "Whenever you cast a noncreature spell, create a 1/1 white Monk creature token with prowess."
  ]

def myrBattlesphere : CardDef :=
  fromOracle [
    "Myr Battlesphere",
    "{7}",
    "Artifact Creature — Myr Construct",
    "4/7",
    "When this creature enters, create four 1/1 colorless Myr artifact creature tokens.",
    "Whenever this creature attacks, you may tap X untapped Myr you control. If you do, this creature gets +X/+0 until end of turn and deals X damage to the player or planeswalker it's attacking."
  ]

def necromanticSelection : CardDef :=
  fromOracle [
    "Necromantic Selection",
    "{4}{B}{B}{B}",
    "Sorcery",
    "Destroy all creatures, then return a creature card put into a graveyard this way to the battlefield under your control. It's a black Zombie in addition to its other colors and types. Exile Necromantic Selection."
  ]

def necropolisFiend : CardDef :=
  fromOracle [
    "Necropolis Fiend",
    "{7}{B}{B}",
    "Creature — Demon",
    "4/5",
    "Delve (Each card you exile from your graveyard while casting this spell pays for {1}.)",
    "Flying",
    "{X}, {T}, Exile X cards from your graveyard: Target creature gets -X/-X until end of turn."
  ]

def nerivCracklingVanguard : CardDef :=
  fromOracle [
    "Neriv, Crackling Vanguard",
    "{2}{R}{W}{B}",
    "Legendary Creature — Spirit Dragon",
    "4/4",
    "Flying, deathtouch",
    "When Neriv enters, create two 1/1 red Goblin creature tokens.",
    "Whenever Neriv attacks, exile a number of cards from the top of your library equal to the number of differently named tokens you control. During any turn you attacked with a commander, you may play those cards."
  ]

def nestingDragon : CardDef :=
  fromOracle [
    "Nesting Dragon",
    "{3}{R}{R}",
    "Creature — Dragon",
    "5/4",
    "Flying",
    "Landfall — Whenever a land you control enters, create a 0/2 red Dragon Egg creature token with defender and \"When this token dies, create a 2/2 red Dragon creature token with flying and '{R}: This token gets +1/+0 until end of turn.'\""
  ]

def nogiDracoZealot : CardDef :=
  fromOracle [
    "Nogi, Draco-Zealot",
    "{1}{R}{R}",
    "Legendary Creature — Kobold Shaman",
    "3/3",
    "Dragon spells you cast cost {1} less to cast.",
    "Whenever Nogi attacks, if you control three or more Dragons, until end of turn, Nogi becomes a Dragon with base power and toughness 5/5 and gains flying."
  ]

def nyxWeaver : CardDef :=
  fromOracle [
    "Nyx Weaver",
    "{1}{B}{G}",
    "Enchantment Creature — Spider",
    "2/3",
    "Reach",
    "At the beginning of your upkeep, mill two cards. (Put the top two cards of your library into your graveyard.)",
    "{1}{B}{G}, Exile this creature: Return target card from your graveyard to your hand."
  ]

def nyxFleeceRam : CardDef :=
  fromOracle [
    "Nyx-Fleece Ram",
    "{1}{W}",
    "Enchantment Creature — Sheep",
    "0/5",
    "At the beginning of your upkeep, you gain 1 life."
  ]

def obNixilisTheFallen : CardDef :=
  fromOracle [
    "Ob Nixilis, the Fallen",
    "{3}{B}{B}",
    "Legendary Creature — Demon",
    "3/3",
    "Landfall — Whenever a land you control enters, you may have target player lose 3 life. If you do, put three +1/+1 counters on Ob Nixilis."
  ]

def ogreBattledriver : CardDef :=
  fromOracle [
    "Ogre Battledriver",
    "{2}{R}{R}",
    "Creature — Ogre Warrior",
    "3/3",
    "Whenever another creature you control enters, that creature gets +2/+0 and gains haste until end of turn. (It can attack and {T} this turn.)"
  ]

def opportunisticDragon : CardDef :=
  fromOracle [
    "Opportunistic Dragon",
    "{2}{R}{R}",
    "Creature — Dragon",
    "4/3",
    "Flying",
    "When this creature enters, choose target Human or artifact an opponent controls. For as long as this creature remains on the battlefield, gain control of that permanent, it loses all abilities, and it can't attack or block."
  ]

def opt : CardDef :=
  fromOracle [
    "Opt",
    "{U}",
    "Instant",
    "Scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "Draw a card."
  ]

def orzhovSignet : CardDef :=
  fromOracle [
    "Orzhov Signet",
    "{2}",
    "Artifact",
    "{1}, {T}: Add {W}{B}."
  ]

def overgrownBattlement : CardDef :=
  fromOracle [
    "Overgrown Battlement",
    "{1}{G}",
    "Creature — Wall",
    "0/4",
    "Defender",
    "{T}: Add {G} for each creature you control with defender."
  ]

def parapetThrasher : CardDef :=
  fromOracle [
    "Parapet Thrasher",
    "{2}{R}{R}",
    "Creature — Dragon",
    "4/3",
    "Flying",
    "Whenever one or more Dragons you control deal combat damage to an opponent, choose one that hasn't been chosen this turn —",
    "• Destroy target artifact that opponent controls.",
    "• This creature deals 4 damage to each other opponent.",
    "• Exile the top card of your library. You may play it this turn."
  ]

def phyrexianReclamation : CardDef :=
  fromOracle [
    "Phyrexian Reclamation",
    "{B}",
    "Enchantment",
    "{1}{B}, Pay 2 life: Return target creature card from your graveyard to your hand."
  ]

def protectorOfTheWastes : CardDef :=
  fromOracle [
    "Protector of the Wastes",
    "{4}{W}{W}",
    "Creature — Dragon",
    "5/5",
    "Flying",
    "When this creature enters or becomes monstrous, exile up to two target artifacts and/or enchantments controlled by different players.",
    "{4}{W}: Monstrosity 3. (If this creature isn't monstrous, put three +1/+1 counters on it and it becomes monstrous.)"
  ]

def rampartArchitect : CardDef :=
  fromOracle [
    "Rampart Architect",
    "{3}{G}",
    "Creature — Elephant Advisor",
    "3/4",
    "Whenever this creature enters or attacks, create a 1/3 white Wall creature token with defender.",
    "Whenever a creature you control with defender dies, you may search your library for a basic land card, put that card onto the battlefield tapped, then shuffle."
  ]

def rapaciousDragon : CardDef :=
  fromOracle [
    "Rapacious Dragon",
    "{4}{R}",
    "Creature — Dragon",
    "3/3",
    "Flying",
    "When this creature enters, create two Treasure tokens. (They're artifacts with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def reassemblingSkeleton : CardDef :=
  fromOracle [
    "Reassembling Skeleton",
    "{1}{B}",
    "Creature — Skeleton Warrior",
    "1/1",
    "{1}{B}: Return this card from your graveyard to the battlefield tapped."
  ]

def reflectionsOfLittjara : CardDef :=
  fromOracle [
    "Reflections of Littjara",
    "{4}{U}",
    "Enchantment",
    "As this enchantment enters, choose a creature type.",
    "Whenever you cast a spell of the chosen type, copy that spell. (A copy of a permanent spell becomes a token.)"
  ]

def releaseTheDogs : CardDef :=
  fromOracle [
    "Release the Dogs",
    "{3}{W}",
    "Sorcery",
    "Create four 1/1 white Dog creature tokens."
  ]

def reunionOfTheHouse : CardDef :=
  fromOracle [
    "Reunion of the House",
    "{5}{W}{W}",
    "Sorcery",
    "Return any number of target creature cards with total power 10 or less from your graveyard to the battlefield. Exile Reunion of the House."
  ]

def rhoxFaithmender : CardDef :=
  fromOracle [
    "Rhox Faithmender",
    "{3}{W}",
    "Creature — Rhino Monk",
    "1/5",
    "Lifelink (Damage dealt by this creature also causes you to gain that much life.)",
    "If you would gain life, you gain twice that much life instead."
  ]

def riverKelpie : CardDef :=
  fromOracle [
    "River Kelpie",
    "{3}{U}{U}",
    "Creature — Beast",
    "3/3",
    "Whenever this creature or another permanent enters from a graveyard, draw a card.",
    "Whenever a player casts a spell from a graveyard, draw a card.",
    "Persist (When this creature dies, if it had no -1/-1 counters on it, return it to the battlefield under its owner's control with a -1/-1 counter on it.)"
  ]

def sarkhanSoulAflame : CardDef :=
  fromOracle [
    "Sarkhan, Soul Aflame",
    "{1}{U}{R}",
    "Legendary Creature — Human Shaman",
    "2/4",
    "Dragon spells you cast cost {1} less to cast.",
    "Whenever a Dragon you control enters, you may have Sarkhan become a copy of it until end of turn, except its name is Sarkhan, Soul Aflame and it's legendary in addition to its other types."
  ]

def scourgeOfTheThrone : CardDef :=
  fromOracle [
    "Scourge of the Throne",
    "{4}{R}{R}",
    "Creature — Dragon",
    "5/5",
    "Flying",
    "Dethrone (Whenever this creature attacks the player with the most life or tied for most life, put a +1/+1 counter on it.)",
    "Whenever this creature attacks for the first time each turn, if it's attacking the player with the most life or tied for most life, untap all attacking creatures. After this phase, there is an additional combat phase."
  ]

def seedbornMuse : CardDef :=
  fromOracle [
    "Seedborn Muse",
    "{3}{G}{G}",
    "Creature — Spirit",
    "2/4",
    "Untap all permanents you control during each other player's untap step."
  ]

def selesnyaSignet : CardDef :=
  fromOracle [
    "Selesnya Signet",
    "{2}",
    "Artifact",
    "{1}, {T}: Add {G}{W}."
  ]

def selvalasStampede : CardDef :=
  fromOracle [
    "Selvala's Stampede",
    "{4}{G}{G}",
    "Sorcery",
    "Council's dilemma — Starting with you, each player votes for wild or free. Reveal cards from the top of your library until you reveal a creature card for each wild vote. Put those creature cards onto the battlefield, then shuffle the rest into your library. You may put a permanent card from your hand onto the battlefield for each free vote."
  ]

def shadowSummoning : CardDef :=
  fromOracle [
    "Shadow Summoning",
    "{W}{B}",
    "Sorcery",
    "Create two tapped 1/1 white Spirit creature tokens with flying."
  ]

def shalaiVoiceOfPlenty : CardDef :=
  fromOracle [
    "Shalai, Voice of Plenty",
    "{3}{W}",
    "Legendary Creature — Angel",
    "3/4",
    "Flying",
    "You, planeswalkers you control, and other creatures you control have hexproof.",
    "{4}{G}{G}: Put a +1/+1 counter on each creature you control."
  ]

def shigekiJukaiVisionary : CardDef :=
  fromOracle [
    "Shigeki, Jukai Visionary",
    "{1}{G}",
    "Legendary Enchantment Creature — Snake Druid",
    "1/3",
    "{1}{G}, {T}, Return Shigeki to its owner's hand: Reveal the top four cards of your library. You may put a land card from among them onto the battlefield tapped. Put the rest into your graveyard.",
    "Channel — {X}{X}{G}{G}, Discard this card: Return X target nonlegendary cards from your graveyard to your hand."
  ]

def shikoAndNarsetUnified : CardDef :=
  fromOracle [
    "Shiko and Narset, Unified",
    "{1}{U}{R}{W}",
    "Legendary Creature — Human Spirit Dragon",
    "4/4",
    "Flying, vigilance",
    "Flurry — Whenever you cast your second spell each turn, copy that spell if it targets a permanent or player, and you may choose new targets for the copy. If you don't copy a spell this way, draw a card."
  ]

def shinyImpetus : CardDef :=
  fromOracle [
    "Shiny Impetus",
    "{2}{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2 and is goaded. (It attacks each combat if able and attacks a player other than you if able.)",
    "Whenever enchanted creature attacks, you create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")"
  ]

def sidarKondoOfJamuraa : CardDef :=
  fromOracle [
    "Sidar Kondo of Jamuraa",
    "{2}{G}{W}",
    "Legendary Creature — Human Knight",
    "2/5",
    "Flanking (Whenever a creature without flanking blocks this creature, the blocking creature gets -1/-1 until end of turn.)",
    "Creatures your opponents control without flying or reach can't block creatures with power 2 or less.",
    "Partner (You can have two commanders if both have partner.)"
  ]

def siegeGangCommander : CardDef :=
  fromOracle [
    "Siege-Gang Commander",
    "{3}{R}{R}",
    "Creature — Goblin",
    "2/2",
    "When this creature enters, create three 1/1 red Goblin creature tokens.",
    "{1}{R}, Sacrifice a Goblin: This creature deals 2 damage to any target."
  ]

def skarrganHellkite : CardDef :=
  fromOracle [
    "Skarrgan Hellkite",
    "{3}{R}{R}",
    "Creature — Dragon",
    "4/4",
    "Riot (This creature enters with your choice of a +1/+1 counter or haste.)",
    "Flying",
    "{3}{R}: This creature deals 2 damage divided as you choose among one or two targets. Activate only if this creature has a +1/+1 counter on it."
  ]

def skullProphet : CardDef :=
  fromOracle [
    "Skull Prophet",
    "{B}{G}",
    "Creature — Human Druid",
    "3/1",
    "{T}: Add {B} or {G}.",
    "{T}: Mill two cards. (Put the top two cards of your library into your graveyard.)"
  ]

def slaughterTheStrong : CardDef :=
  fromOracle [
    "Slaughter the Strong",
    "{1}{W}{W}",
    "Sorcery",
    "Each player chooses any number of creatures they control with total power 4 or less, then sacrifices all other creatures they control."
  ]

def spitFlame : CardDef :=
  fromOracle [
    "Spit Flame",
    "{2}{R}",
    "Instant",
    "Spit Flame deals 4 damage to target creature.",
    "Whenever a Dragon you control enters, you may pay {R}. If you do, return this card from your graveyard to your hand."
  ]

def staffOfCompleation : CardDef :=
  fromOracle [
    "Staff of Compleation",
    "{3}",
    "Artifact",
    "{T}, Pay 1 life: Destroy target permanent you own.",
    "{T}, Pay 2 life: Add one mana of any color.",
    "{T}, Pay 3 life: Proliferate.",
    "{T}, Pay 4 life: Draw a card.",
    "{5}: Untap this artifact."
  ]

def steelHellkite : CardDef :=
  fromOracle [
    "Steel Hellkite",
    "{6}",
    "Artifact Creature — Dragon",
    "5/5",
    "Flying",
    "{2}: This creature gets +1/+0 until end of turn.",
    "{X}: Destroy each nonland permanent with mana value X whose controller was dealt combat damage by this creature this turn. Activate only once each turn."
  ]

def stewardOfTheHarvest : CardDef :=
  fromOracle [
    "Steward of the Harvest",
    "{3}{G}",
    "Creature — Human Druid",
    "3/3",
    "When this creature enters, exile up to three target land cards from your graveyard.",
    "Creatures you control have all activated abilities of all land cards exiled with this creature."
  ]

def stormsWrath : CardDef :=
  fromOracle [
    "Storm's Wrath",
    "{2}{R}{R}",
    "Sorcery",
    "Storm's Wrath deals 4 damage to each creature and each planeswalker."
  ]

def stormbreathDragon : CardDef :=
  fromOracle [
    "Stormbreath Dragon",
    "{3}{R}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying, haste, protection from white",
    "{5}{R}{R}: Monstrosity 3. (If this creature isn't monstrous, put three +1/+1 counters on it and it becomes monstrous.)",
    "When this creature becomes monstrous, it deals damage to each opponent equal to the number of cards in that player's hand."
  ]

def sylvanCaryatid : CardDef :=
  fromOracle [
    "Sylvan Caryatid",
    "{1}{G}",
    "Creature — Plant",
    "0/3",
    "Defender, hexproof",
    "{T}: Add one mana of any color."
  ]

def talismanOfImpulse : CardDef :=
  fromOracle [
    "Talisman of Impulse",
    "{2}",
    "Artifact",
    "{T}: Add {C}.",
    "{T}: Add {R} or {G}. This artifact deals 1 damage to you."
  ]

def tasigurTheGoldenFang : CardDef :=
  fromOracle [
    "Tasigur, the Golden Fang",
    "{5}{B}",
    "Legendary Creature — Human Shaman",
    "4/5",
    "Delve (Each card you exile from your graveyard while casting this spell pays for {1}.)",
    "{2}{G/U}{G/U}: Mill two cards, then return a nonland card of an opponent's choice from your graveyard to your hand."
  ]

def taureanMauler : CardDef :=
  fromOracle [
    "Taurean Mauler",
    "{2}{R}",
    "Creature — Shapeshifter",
    "2/2",
    "Changeling (This card is every creature type.)",
    "Whenever an opponent casts a spell, you may put a +1/+1 counter on this creature."
  ]

def tempestTechnique : CardDef :=
  fromOracle [
    "Tempest Technique",
    "{3}{W}",
    "Enchantment — Aura",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn. You may choose new targets for the copies. Copies become tokens.)",
    "Enchant creature you control",
    "Enchanted creature gets +1/+1 for each enchantment you control."
  ]

def templeOfAbandon : CardDef :=
  fromOracle [
    "Temple of Abandon",
    "Land",
    "This land enters tapped.",
    "When this land enters, scry 1. (Look at the top card of your library. You may put that card on the bottom.)",
    "{T}: Add {R} or {G}."
  ]

def templeOfTheDragonQueen : CardDef :=
  fromOracle [
    "Temple of the Dragon Queen",
    "Land",
    "As this land enters, you may reveal a Dragon card from your hand. This land enters tapped unless you revealed a Dragon card this way or you control a Dragon.",
    "As this land enters, choose a color.",
    "{T}: Add one mana of the chosen color."
  ]

def temptWithVengeance : CardDef :=
  fromOracle [
    "Tempt with Vengeance",
    "{X}{R}",
    "Sorcery",
    "Tempting offer — Create X 1/1 red Elemental creature tokens with haste. Each opponent may create X 1/1 red Elemental creature tokens with haste. For each opponent who does, create X 1/1 red Elemental creature tokens with haste."
  ]

def temurAscendancy : CardDef :=
  fromOracle [
    "Temur Ascendancy",
    "{G}{U}{R}",
    "Enchantment",
    "Creatures you control have haste.",
    "Whenever a creature you control with power 4 or greater enters, you may draw a card."
  ]

def territorialHellkite : CardDef :=
  fromOracle [
    "Territorial Hellkite",
    "{2}{R}{R}",
    "Creature — Dragon",
    "6/5",
    "Flying, haste",
    "At the beginning of combat on your turn, choose an opponent at random that this creature didn't attack during your last combat. This creature attacks that player this combat if able. If you can't choose an opponent this way, tap this creature."
  ]

def tevalsJudgment : CardDef :=
  fromOracle [
    "Teval's Judgment",
    "{2}{B}",
    "Enchantment",
    "Whenever one or more cards leave your graveyard, choose one that hasn't been chosen this turn —",
    "• Draw a card.",
    "• Create a Treasure token.",
    "• Create a 2/2 black Zombie Druid creature token."
  ]

def tevalTheBalancedScale : CardDef :=
  fromOracle [
    "Teval, the Balanced Scale",
    "{1}{B}{G}{U}",
    "Legendary Creature — Spirit Dragon",
    "4/4",
    "Flying",
    "Whenever Teval attacks, mill three cards. Then you may return a land card from your graveyard to the battlefield tapped.",
    "Whenever one or more cards leave your graveyard, create a 2/2 black Zombie Druid creature token."
  ]

def thalisseReverentMedium : CardDef :=
  fromOracle [
    "Thalisse, Reverent Medium",
    "{3}{W}{B}",
    "Legendary Creature — Human Cleric",
    "3/4",
    "At the beginning of each end step, create X 1/1 white Spirit creature tokens with flying, where X is the number of tokens you created this turn."
  ]

def thirdPathIconoclast : CardDef :=
  fromOracle [
    "Third Path Iconoclast",
    "{U}{R}",
    "Creature — Human Monk",
    "2/1",
    "Whenever you cast a noncreature spell, create a 1/1 colorless Soldier artifact creature token."
  ]

def thunderbreakRegent : CardDef :=
  fromOracle [
    "Thunderbreak Regent",
    "{2}{R}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying",
    "Whenever a Dragon you control becomes the target of a spell or ability an opponent controls, this creature deals 3 damage to that player."
  ]

def thundermaneDragon : CardDef :=
  fromOracle [
    "Thundermane Dragon",
    "{3}{R}",
    "Creature — Dragon",
    "4/4",
    "Flying",
    "You may look at the top card of your library any time.",
    "You may cast creature spells with power 4 or greater from the top of your library. If you cast a creature spell this way, it gains haste until end of turn."
  ]

def timeWipe : CardDef :=
  fromOracle [
    "Time Wipe",
    "{2}{W}{W}{U}",
    "Sorcery",
    "Return a creature you control to its owner's hand, then destroy all creatures."
  ]

def timelessWitness : CardDef :=
  fromOracle [
    "Timeless Witness",
    "{2}{G}{G}",
    "Creature — Human Shaman",
    "2/1",
    "When this creature enters, return target card from your graveyard to your hand.",
    "Eternalize {5}{G}{G} ({5}{G}{G}, Exile this card from your graveyard: Create a token that's a copy of it, except it's a 4/4 black Zombie Human Shaman with no mana cost. Eternalize only as a sorcery.)"
  ]

def tipTheScales : CardDef :=
  fromOracle [
    "Tip the Scales",
    "{2}{B}",
    "Sorcery",
    "Sacrifice a creature. When you do, all creatures get -X/-X until end of turn, where X is the sacrificed creature's toughness."
  ]

def towerDefense : CardDef :=
  fromOracle [
    "Tower Defense",
    "{1}{G}",
    "Instant",
    "Creatures you control get +0/+5 and gain reach until end of turn."
  ]

def toweringTitan : CardDef :=
  fromOracle [
    "Towering Titan",
    "{4}{G}{G}",
    "Creature — Giant",
    "0/0",
    "This creature enters with X +1/+1 counters on it, where X is the total toughness of other creatures you control.",
    "Sacrifice a creature with defender: All creatures gain trample until end of turn."
  ]

def transcendentDragon : CardDef :=
  fromOracle [
    "Transcendent Dragon",
    "{4}{U}{U}",
    "Creature — Dragon",
    "4/3",
    "Flash",
    "Flying",
    "When this creature enters, if you cast it, counter target spell. If that spell is countered this way, exile it instead of putting it into its owner's graveyard, then you may cast it without paying its mana cost."
  ]

def transformingFlourish : CardDef :=
  fromOracle [
    "Transforming Flourish",
    "{2}{R}",
    "Instant",
    "Demonstrate (When you cast this spell, you may copy it. If you do, choose an opponent to also copy it. Players may choose new targets for their copies.)",
    "Destroy target artifact or creature you don't control. If that permanent is destroyed this way, its controller exiles cards from the top of their library until they exile a nonland card, then they may cast that card without paying its mana cost."
  ]

def treeOfRedemption : CardDef :=
  fromOracle [
    "Tree of Redemption",
    "{3}{G}",
    "Creature — Plant",
    "0/13",
    "Defender",
    "{T}: Exchange your life total with this creature's toughness."
  ]

def twilightDrover : CardDef :=
  fromOracle [
    "Twilight Drover",
    "{2}{W}",
    "Creature — Spirit",
    "1/1",
    "Whenever a creature token leaves the battlefield, put a +1/+1 counter on this creature.",
    "{2}{W}, Remove a +1/+1 counter from this creature: Create two 1/1 white Spirit creature tokens with flying."
  ]

def ureniOfTheUnwritten : CardDef :=
  fromOracle [
    "Ureni of the Unwritten",
    "{4}{G}{U}{R}",
    "Legendary Creature — Spirit Dragon",
    "7/7",
    "Flying, trample",
    "Whenever Ureni enters or attacks, look at the top eight cards of your library. You may put a Dragon creature card from among them onto the battlefield. Put the rest on the bottom of your library in a random order."
  ]

def vaultOfTheArchangel : CardDef :=
  fromOracle [
    "Vault of the Archangel",
    "Land",
    "{T}: Add {C}.",
    "{2}{W}{B}, {T}: Creatures you control gain deathtouch and lifelink until end of turn."
  ]

def velomachusLorehold : CardDef :=
  fromOracle [
    "Velomachus Lorehold",
    "{5}{R}{W}",
    "Legendary Creature — Elder Dragon",
    "5/5",
    "Flying, vigilance, haste",
    "Whenever Velomachus Lorehold attacks, look at the top seven cards of your library. You may cast an instant or sorcery spell with mana value less than or equal to Velomachus Lorehold's power from among them without paying its mana cost. Put the rest on the bottom of your library in a random order."
  ]

def vengefulAncestor : CardDef :=
  fromOracle [
    "Vengeful Ancestor",
    "{2}{R}{R}",
    "Creature — Spirit Dragon",
    "3/4",
    "Flying",
    "Whenever this creature enters or attacks, goad target creature. (Until your next turn, that creature attacks each combat if able and attacks a player other than you if able.)",
    "Whenever a goaded creature attacks, it deals 1 damage to its controller."
  ]

def verixBladewing : CardDef :=
  fromOracle [
    "Verix Bladewing",
    "{2}{R}{R}",
    "Legendary Creature — Dragon",
    "4/4",
    "Kicker {3} (You may pay an additional {3} as you cast this spell.)",
    "Flying",
    "When Verix Bladewing enters, if it was kicked, create Karox Bladewing, a legendary 4/4 red Dragon creature token with flying."
  ]

def voraciousBibliophile : CardDef :=
  fromOracle [
    "Voracious Bibliophile",
    "{3}{U}",
    "Creature — Dragon",
    "3/3",
    "Flying, vigilance",
    "Whenever you cast a spell with one or more targets, draw that many cards."
  ]

def wakestoneGargoyle : CardDef :=
  fromOracle [
    "Wakestone Gargoyle",
    "{3}{W}",
    "Creature — Gargoyle",
    "3/4",
    "Defender, flying",
    "{1}{W}: Creatures you control with defender can attack this turn as though they didn't have defender."
  ]

def walkingBulwark : CardDef :=
  fromOracle [
    "Walking Bulwark",
    "{1}",
    "Artifact Creature — Golem",
    "0/3",
    "Defender",
    "{2}: Until end of turn, target creature with defender gains haste, can attack as though it didn't have defender, and assigns combat damage equal to its toughness rather than its power. Activate only as a sorcery."
  ]

def wallOfBlossoms : CardDef :=
  fromOracle [
    "Wall of Blossoms",
    "{1}{G}",
    "Creature — Plant Wall",
    "0/4",
    "Defender",
    "When this creature enters, draw a card."
  ]

def wallOfLimbs : CardDef :=
  fromOracle [
    "Wall of Limbs",
    "{2}{B}",
    "Creature — Zombie Wall",
    "0/3",
    "Defender (This creature can't attack.)",
    "Whenever you gain life, put a +1/+1 counter on this creature.",
    "{5}{B}{B}, Sacrifice this creature: Target player loses X life, where X is this creature's power."
  ]

def wallOfReverence : CardDef :=
  fromOracle [
    "Wall of Reverence",
    "{3}{W}",
    "Creature — Spirit Wall",
    "1/6",
    "Defender, flying",
    "At the beginning of your end step, you may gain life equal to the power of target creature you control."
  ]

def wallOfRoots : CardDef :=
  fromOracle [
    "Wall of Roots",
    "{1}{G}",
    "Creature — Plant Wall",
    "0/5",
    "Defender",
    "Put a -0/-1 counter on this creature: Add {G}. Activate only once each turn."
  ]

def weatheredSentinels : CardDef :=
  fromOracle [
    "Weathered Sentinels",
    "{3}",
    "Artifact Creature — Wall",
    "2/5",
    "Defender, reach, vigilance, trample",
    "This creature can attack players who attacked you during their last turn as though it didn't have defender.",
    "Whenever this creature attacks, it gets +3/+3 and gains indestructible until end of turn."
  ]

def welcomeTheDead : CardDef :=
  fromOracle [
    "Welcome the Dead",
    "{3}{B}",
    "Sorcery",
    "Draw two cards, then discard a card and you lose 2 life. Create X tapped 2/2 black Zombie Druid creature tokens, where X is the number of cards that were put into your graveyard from your hand or library this turn.",
    "Flashback {5}{B} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def welcomingVampire : CardDef :=
  fromOracle [
    "Welcoming Vampire",
    "{2}{W}",
    "Creature — Vampire",
    "2/3",
    "Flying",
    "Whenever one or more other creatures you control with power 2 or less enter, draw a card. This ability triggers only once each turn."
  ]

def willOfTheAbzan : CardDef :=
  fromOracle [
    "Will of the Abzan",
    "{3}{B}",
    "Sorcery",
    "Choose one. If you control a commander as you cast this spell, you may choose both instead.",
    "• Any number of target opponents each sacrifice a creature with the greatest power among creatures that player controls and lose 3 life.",
    "• Return target creature card from your graveyard to the battlefield."
  ]

def willOfTheJeskai : CardDef :=
  fromOracle [
    "Will of the Jeskai",
    "{3}{R}",
    "Sorcery",
    "Choose one. If you control a commander as you cast this spell, you may choose both instead.",
    "• Each player may discard their hand and draw five cards.",
    "• Each instant and sorcery card in your graveyard gains flashback until end of turn. The flashback cost is equal to its mana cost."
  ]

def willOfTheMardu : CardDef :=
  fromOracle [
    "Will of the Mardu",
    "{2}{W}",
    "Instant",
    "Choose one. If you control a commander as you cast this spell, you may choose both instead.",
    "• Create a number of 1/1 red Warrior creature tokens equal to the number of creatures target player controls.",
    "• Will of the Mardu deals damage to target creature equal to the number of creatures you control."
  ]

def willOfTheSultai : CardDef :=
  fromOracle [
    "Will of the Sultai",
    "{4}{G}",
    "Sorcery",
    "Choose one. If you control a commander as you cast this spell, you may choose both instead.",
    "• Target player mills three cards. Return all land cards from your graveyard to the battlefield tapped.",
    "• Put X +1/+1 counters on target creature, where X is the number of lands you control. It gains trample until end of turn."
  ]

def willOfTheTemur : CardDef :=
  fromOracle [
    "Will of the Temur",
    "{5}{U}",
    "Sorcery",
    "Choose one. If you control a commander as you cast this spell, you may choose both instead.",
    "• Create a token that's a copy of target permanent, except it's a 4/4 Dragon creature with flying in addition to its other types.",
    "• Target player draws cards equal to the greatest mana value among permanents you control."
  ]

def windbriskHeights : CardDef :=
  fromOracle [
    "Windbrisk Heights",
    "Land",
    "Hideaway 4 (When this land enters, look at the top four cards of your library, exile one face down, then put the rest on the bottom in a random order.)",
    "This land enters tapped.",
    "{T}: Add {W}.",
    "{W}, {T}: You may play the exiled card without paying its mana cost if you attacked with three or more creatures this turn."
  ]

def wingmantleChaplain : CardDef :=
  fromOracle [
    "Wingmantle Chaplain",
    "{3}{W}",
    "Creature — Human Cleric",
    "0/3",
    "Defender",
    "When this creature enters, create a 1/1 white Bird creature token with flying for each creature with defender you control.",
    "Whenever another creature you control with defender enters, create a 1/1 white Bird creature token with flying."
  ]

def withinRange : CardDef :=
  fromOracle [
    "Within Range",
    "{3}{B}",
    "Enchantment",
    "When this enchantment enters, create two 1/1 red Warrior creature tokens.",
    "Whenever you attack, each opponent loses life equal to the number of creatures attacking them."
  ]

def wonder : CardDef :=
  fromOracle [
    "Wonder",
    "{3}{U}",
    "Creature — Incarnation",
    "2/2",
    "Flying",
    "As long as this card is in your graveyard and you control an Island, creatures you control have flying."
  ]

def youngPyromancer : CardDef :=
  fromOracle [
    "Young Pyromancer",
    "{1}{R}",
    "Creature — Human Shaman",
    "2/1",
    "Whenever you cast an instant or sorcery spell, create a 1/1 red Elemental creature token."
  ]

def zenithFestival : CardDef :=
  fromOracle [
    "Zenith Festival",
    "{X}{R}{R}",
    "Sorcery",
    "Exile the top X cards of your library. You may play them until the end of your next turn.",
    "Harmonize {X}{R}{R} (You may cast this card from your graveyard for its harmonize cost. You may tap a creature you control to reduce that cost by an amount of generic mana equal to its power. Then exile this spell.)"
  ]

def zetalpaPrimalDawn : CardDef :=
  fromOracle [
    "Zetalpa, Primal Dawn",
    "{6}{W}{W}",
    "Legendary Creature — Elder Dinosaur",
    "4/8",
    "Flying, double strike, vigilance, trample, indestructible"
  ]

def zurgoStormrender : CardDef :=
  fromOracle [
    "Zurgo Stormrender",
    "{R}{W}{B}",
    "Legendary Creature — Orc Warrior",
    "3/3",
    "Mobilize 1 (Whenever this creature attacks, create a tapped and attacking 1/1 red Warrior creature token. Sacrifice it at the beginning of the next end step.)",
    "Whenever a creature token you control leaves the battlefield, draw a card if it was attacking. Otherwise, each opponent loses 1 life."
  ]

/-- Every unique playable Oracle card in Tarkir: Dragonstorm Commander (TDC). -/
def tarkirDragonstormCommanderCards : Array CardDef := #[
  abrade,
  accessTunnel,
  adaptiveTrainingPost,
  adarkarWastes,
  adelineResplendentCathar,
  afterlifeFromTheLoam,
  ainokStrikeLeader,
  alignedHeart,
  amphinMutineer,
  ancestralVision,
  angelOfInvention,
  anguishedUnmaking,
  arastaOfTheEndlessWeb,
  arborAdherent,
  arborealGrazer,
  archmageEmeritus,
  aronBenaliasRuin,
  ashBarrens,
  assaultFormation,
  atarkaWorldRender,
  atsushiTheBlazingSky,
  avengerOfZendikar,
  axebaneGuardian,
  azoriusSignet,
  baldinCenturyHerdmaster,
  baralAndKariZev,
  baralsExpertise,
  bastionOfRemembrance,
  battlefieldForge,
  beastWithin,
  becomeTheAvalanche,
  beetlebackChief,
  behindTheScenes,
  betorAncestorsVoice,
  bigScore,
  bitterTriumph,
  bladeOfSelves,
  blasphemousAct,
  blightPile,
  bojukaBog,
  boneDevourer,
  borosSignet,
  bountifulLandscape,
  broodcallerScourge,
  calderaPyremaw,
  canopyGargantuan,
  canopyVista,
  canyonSlough,
  carvenCaryatid,
  cascadeBluffs,
  castleArdenvale,
  castleEmbereth,
  casualtiesOfWar,
  cavesOfKoilos,
  cephalidColiseum,
  chaosWarp,
  chitteringWitch,
  cinderGlade,
  clifftopRetreat,
  colfenorsUrn,
  colossalGraveReaver,
  commandBeacon,
  commandersInsignia,
  compulsiveResearch,
  conduitOfWorlds,
  consider,
  consumingAberration,
  contaminatedAquifer,
  crashingDrawbridge,
  crawlingSensation,
  cryptOfAgadeem,
  cultivate,
  curseOfOpulence,
  curseOfTheSwine,
  darkwaterCatacombs,
  dauthiVoidwalker,
  deadlyDispute,
  deceptiveFrostkite,
  deceptiveLandscape,
  deepAnalysis,
  despark,
  discipleOfBolas,
  dismantlingWave,
  divineVisitation,
  divinerOfMist,
  draconicLore,
  dragonTempest,
  dragonsHoard,
  dragonlordAtarka,
  dragonlordDromoka,
  dragonlordsServant,
  dragonmasterOutcast,
  dragonskullSummit,
  dreamrootCascade,
  drownyardTemple,
  electrodominance,
  elementalBond,
  eliminateTheCompetition,
  elshaThreefoldMaster,
  emeriaAngel,
  eshkiTemursRoar,
  exoticOrchard,
  expansionExplosion,
  expelTheInterlopers,
  expressiveIteration,
  faeburrowElder,
  faithlessLooting,
  farseek,
  feedTheSwarm,
  fellwarStone,
  felotharTheSteadfast,
  ferrousLake,
  fetidHeath,
  fetidPools,
  floodedGrove,
  floralEvoker,
  forbiddenAlchemy,
  forebodingLandscape,
  fortifiedVillage,
  franticSearch,
  frontierSiege,
  gadrakTheCrownScourge,
  ghostlyPrison,
  gixYawgmothPraetor,
  glacialFortress,
  glorybringer,
  goblinElectromancer,
  goldlustTriad,
  goldnightCommander,
  golgariRotFarm,
  grandCrescendo,
  grappleWithThePast,
  gravecrawler,
  grenzoHavocRaiser,
  grislySalvage,
  guttersnipe,
  hammerheadTyrant,
  harbingerOfTheHunt,
  harrow,
  haughtyDjinn,
  hauntedMire,
  havenOfTheSpiritDragon,
  hedronCrab,
  hellkiteCourser,
  heroOfBladehold,
  hinterlandHarbor,
  hornetNest,
  hourOfReckoning,
  idolOfOblivion,
  ikraShidiqiTheUsurper,
  indomitableAncients,
  indulgingPatrician,
  infantryShield,
  infernalGrasp,
  ironwillForger,
  irrigatedFarmland,
  isolatedChapel,
  izzetSignet,
  jaddiOffshoot,
  jaradGolgariLichLord,
  jawsOfDefeat,
  junjiTheMidnightSky,
  karplusanForest,
  kayaGeistHunter,
  keigaTheTideStar,
  kessigWolfRun,
  kodamasReach,
  kotisSibsigChampion,
  lathlissDragonQueen,
  legionLoyalty,
  legionWarboss,
  lethalScheme,
  leylineTyrant,
  lierDiscipleOfTheDrowned,
  lifeFromTheLoam,
  lightningGreaves,
  lingeringSouls,
  livingDeath,
  llanowarWastes,
  lordOfExtinction,
  lordOfTheForsaken,
  loyalApprentice,
  magmaOpus,
  manaGeyser,
  manaformHellkite,
  mangaraTheDiplomat,
  memorialToFolly,
  merenOfClanNelToth,
  migrationPath,
  millikin,
  mindbladeRender,
  monasteryMentor,
  morbidOpportunist,
  mossfireValley,
  mosswortBridge,
  multaniYavimayasAvatar,
  myrBattlesphere,
  myriadLandscape,
  narsetsReversal,
  necromanticSelection,
  necropolisFiend,
  nerivCracklingVanguard,
  nestingDragon,
  nogiDracoZealot,
  noxiousGearhulk,
  nyxWeaver,
  nyxFleeceRam,
  obNixilisTheFallen,
  ogreBattledriver,
  ophiomancer,
  opportunisticDragon,
  opt,
  orzhovSignet,
  overgrownBattlement,
  overgrownFarmland,
  parapetThrasher,
  pathOfAncestry,
  perilousLandscape,
  phyrexianReclamation,
  ponder,
  pongify,
  prairieStream,
  preordain,
  prismariCommand,
  protectorOfTheWastes,
  putrefy,
  radiantGrove,
  rampantGrowth,
  rampartArchitect,
  rapaciousDragon,
  rapidHybridization,
  realityShift,
  reassemblingSkeleton,
  redoubledStormsinger,
  reflectionsOfLittjara,
  releaseTheDogs,
  reliquaryTower,
  reunionOfTheHouse,
  rhoxFaithmender,
  riteOfReplication,
  riverKelpie,
  rockfallVale,
  rootboundCrag,
  ruggedPrairie,
  sakuraTribeElder,
  sarkhanSoulAflame,
  satyrWayfinder,
  scourgeOfTheThrone,
  seedbornMuse,
  selesnyaSignet,
  selflessSpirit,
  selvalasStampede,
  shadowSummoning,
  shadrixSilverquill,
  shalaiVoiceOfPlenty,
  shatteredLandscape,
  shatteredSanctum,
  shelteredThicket,
  shigekiJukaiVisionary,
  shikoAndNarsetUnified,
  shinyImpetus,
  shivanReef,
  sidarKondoOfJamuraa,
  siegeGangCommander,
  skarrganHellkite,
  skullProphet,
  skullclamp,
  skycloudExpanse,
  slaughterTheStrong,
  smolderingMarsh,
  solemnSimulacrum,
  spitFlame,
  springbloomDruid,
  staffOfCompleation,
  steelHellkite,
  stewardOfTheHarvest,
  stitchersSupplier,
  stormsWrath,
  stormKilnArtist,
  stormbreathDragon,
  strokeOfMidnight,
  sublimeEpiphany,
  sulfurFalls,
  sunTitan,
  sungrassPrairie,
  sunkenHollow,
  sunpetalGrove,
  swiftfootBoots,
  swordsToPlowshares,
  sylvanCaryatid,
  talismanOfConviction,
  talismanOfCreativity,
  talismanOfHierarchy,
  talismanOfImpulse,
  talismanOfProgress,
  tasigurTheGoldenFang,
  taureanMauler,
  tearAsunder,
  tempestTechnique,
  templeOfAbandon,
  templeOfEnlightenment,
  templeOfEpiphany,
  templeOfMalady,
  templeOfMystery,
  templeOfPlenty,
  templeOfSilence,
  templeOfTriumph,
  templeOfTheDragonQueen,
  temptWithVengeance,
  temurAscendancy,
  terramorphicExpanse,
  territorialHellkite,
  tevalsJudgment,
  tevalTheBalancedScale,
  thalisseReverentMedium,
  thinkTwice,
  thirdPathIconoclast,
  thunderbreakRegent,
  thundermaneDragon,
  timeWipe,
  timelessWitness,
  tipTheScales,
  tocasiasWelcome,
  towerDefense,
  toweringTitan,
  transcendentDragon,
  transformingFlourish,
  treasureCruise,
  treeOfRedemption,
  twilightDrover,
  twilightMire,
  ureniOfTheUnwritten,
  vanquishTheHorde,
  vaultOfTheArchangel,
  velomachusLorehold,
  vengefulAncestor,
  verixBladewing,
  veyranVoiceOfDuality,
  victimize,
  visceraSeer,
  voraciousBibliophile,
  wakestoneGargoyle,
  walkingBulwark,
  wallOfBlossoms,
  wallOfLimbs,
  wallOfOmens,
  wallOfReverence,
  wallOfRoots,
  wayfarersBauble,
  weatheredSentinels,
  welcomeTheDead,
  welcomingVampire,
  whirlwindOfThought,
  willOfTheAbzan,
  willOfTheJeskai,
  willOfTheMardu,
  willOfTheSultai,
  willOfTheTemur,
  windbriskHeights,
  wingmantleChaplain,
  withinRange,
  woeStrider,
  wonder,
  woodlandCemetery,
  yahenniUndyingPartisan,
  yavimayaCoast,
  youngPyromancer,
  zenithFestival,
  zetalpaPrimalDawn,
  zurgoStormrender
]

end Mtg.Engine.Catalog
