import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionBreakingNews
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Outlaws of Thunder Junction Commander catalog

Oracle characteristics for every unique playable card in *Outlaws of Thunder
Junction Commander* (OTC). Each new card is defined by its official Gatherer
Oracle text, and every rules line is modeled: no card keeps a line as printed
text. Reprints already defined in earlier catalog modules are reused directly.

Source: Gatherer set `OTC` (https://gatherer.wizards.com/sets/OTC; 343 English
entries deduplicating to 306 unique Oracle cards: 130 new cards plus 176
reprints). When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aetherbornMarauder : CardDef :=
  fromOracle [
    "Aetherborn Marauder",
    "{3}{B}",
    "Creature — Aetherborn Rogue",
    "2/2",
    "Flying, lifelink",
    "When this creature enters, move any number of +1/+1 counters from other permanents you control onto this creature."
  ]

def angelicSellSword : CardDef :=
  fromOracle [
    "Angelic Sell-Sword",
    "{4}{W}",
    "Creature — Angel Mercenary",
    "4/4",
    "Flying, vigilance",
    "Whenever this creature or another nontoken creature you control enters, create a 1/1 red Mercenary creature token with \"{T}: Target creature you control gets +1/+0 until end of turn. Activate only as a sorcery.\"",
    "Whenever this creature attacks, if its power is 6 or greater, draw a card."
  ]

def angrathsMarauders : CardDef :=
  fromOracle [
    "Angrath's Marauders",
    "{5}{R}{R}",
    "Creature — Human Pirate",
    "4/4",
    "If a source you control would deal damage to a permanent or player, it deals double that damage to that permanent or player instead."
  ]

def arcaneBombardment : CardDef :=
  fromOracle [
    "Arcane Bombardment",
    "{4}{R}{R}",
    "Enchantment",
    "Whenever you cast your first instant or sorcery spell each turn, exile an instant or sorcery card at random from your graveyard. Then copy each card exiled with this enchantment. You may cast any number of the copies without paying their mana costs."
  ]

def arcaneHeist : CardDef :=
  fromOracle [
    "Arcane Heist",
    "{2}{U}{U}",
    "Sorcery",
    "You may cast target instant or sorcery card from an opponent's graveyard without paying its mana cost. If that spell would be put into their graveyard, exile it instead.",
    "Cipher (Then you may exile this spell card encoded on a creature you control. Whenever that creature deals combat damage to a player, its controller may cast a copy of the encoded card without paying its mana cost.)"
  ]

def backInTown : CardDef :=
  fromOracle [
    "Back in Town",
    "{X}{2}{B}",
    "Sorcery",
    "Return X target outlaw creature cards from your graveyard to the battlefield. (Assassins, Mercenaries, Pirates, Rogues, and Warlocks are outlaws.)"
  ]

def balefulMastery : CardDef :=
  fromOracle [
    "Baleful Mastery",
    "{3}{B}",
    "Instant",
    "You may pay {1}{B} rather than pay this spell's mana cost.",
    "If the {1}{B} cost was paid, an opponent draws a card.",
    "Exile target creature or planeswalker."
  ]

def bladegriffPrototype : CardDef :=
  fromOracle [
    "Bladegriff Prototype",
    "{5}",
    "Artifact Creature — Griffin",
    "3/2",
    "Flying",
    "Whenever this creature deals combat damage to a player, destroy target nonland permanent of that player's choice that one of your opponents controls."
  ]

def bloodthirstyAdversary : CardDef :=
  fromOracle [
    "Bloodthirsty Adversary",
    "{1}{R}",
    "Creature — Vampire",
    "2/2",
    "Haste",
    "When this creature enters, you may pay {2}{R} any number of times. When you pay this cost one or more times, put that many +1/+1 counters on this creature, then exile up to that many target instant and/or sorcery cards with mana value 3 or less from your graveyard and copy them. You may cast any number of the copies without paying their mana costs."
  ]

def bountyBoard : CardDef :=
  fromOracle [
    "Bounty Board",
    "{3}",
    "Artifact",
    "{T}: Add one mana of any color.",
    "{1}, {T}: Put a bounty counter on target creature. Activate only as a sorcery.",
    "Whenever a creature with a bounty counter on it dies, each of its controller's opponents draws a card and gains 2 life."
  ]

def brainstealerDragon : CardDef :=
  fromOracle [
    "Brainstealer Dragon",
    "{5}{B}{B}",
    "Creature — Dragon Horror",
    "6/6",
    "Flying",
    "At the beginning of your end step, exile the top card of each opponent's library. You may play those cards for as long as they remain exiled. If you cast a spell this way, you may spend mana as though it were mana of any color to cast it.",
    "Whenever a nonland permanent an opponent owns enters the battlefield under your control, they lose life equal to its mana value."
  ]

def cactusPreserve : CardDef :=
  fromOracle [
    "Cactus Preserve",
    "Land — Desert",
    "This land enters tapped.",
    "{T}: Add one mana of any type that a land you control could produce.",
    "{3}: Until end of turn, this land becomes an X/X green Plant creature with reach, where X is the greatest mana value among your commanders. It's still a land."
  ]

def captivatingCrew : CardDef :=
  fromOracle [
    "Captivating Crew",
    "{3}{R}",
    "Creature — Human Pirate",
    "4/3",
    "{3}{R}: Gain control of target creature an opponent controls until end of turn. Untap that creature. It gains haste until end of turn. Activate only as a sorcery."
  ]

def cataclysmicProspecting : CardDef :=
  fromOracle [
    "Cataclysmic Prospecting",
    "{X}{R}{R}",
    "Sorcery",
    "Cataclysmic Prospecting deals X damage to each creature. For each mana from a Desert spent to cast this spell, create a tapped Treasure token."
  ]

def cazurRuthlessStalker : CardDef :=
  fromOracle [
    "Cazur, Ruthless Stalker",
    "{3}{G}",
    "Legendary Creature — Human Warrior",
    "3/3",
    "Partner with Ukkima, Stalking Shadow (When this creature enters, target player may put Ukkima into their hand from their library, then shuffle.)",
    "Whenever a creature you control deals combat damage to a player, put a +1/+1 counter on that creature."
  ]

def changelingOutcast : CardDef :=
  fromOracle [
    "Changeling Outcast",
    "{B}",
    "Creature — Shapeshifter",
    "1/1",
    "Changeling (This card is every creature type.)",
    "This creature can't block and can't be blocked."
  ]

def chaosWand : CardDef :=
  fromOracle [
    "Chaos Wand",
    "{3}",
    "Artifact",
    "{4}, {T}: Target opponent exiles cards from the top of their library until they exile an instant or sorcery card. You may cast that card without paying its mana cost. Then put the exiled cards that weren't cast this way on the bottom of that library in a random order."
  ]

def charredGraverobber : CardDef :=
  fromOracle [
    "Charred Graverobber",
    "{2}{B}",
    "Creature — Skeleton Mercenary",
    "3/1",
    "When this creature enters, return target outlaw card from your graveyard to your hand.",
    "Escape—{3}{B}{B}, Exile four other cards from your graveyard. (You may cast this card from your graveyard for its escape cost.)",
    "This creature escapes with a +1/+1 counter on it."
  ]

def coldEyedSelkie : CardDef :=
  fromOracle [
    "Cold-Eyed Selkie",
    "{1}{G/U}{G/U}",
    "Creature — Merfolk Rogue",
    "1/1",
    "Islandwalk (This creature can't be blocked as long as defending player controls an Island.)",
    "Whenever this creature deals combat damage to a player, you may draw that many cards."
  ]

def councilsJudgment : CardDef :=
  fromOracle [
    "Council's Judgment",
    "{1}{W}{W}",
    "Sorcery",
    "Will of the council — Starting with you, each player votes for a nonland permanent you don't control. Exile each permanent with the most votes or tied for most votes."
  ]

def cracklingSpellslinger : CardDef :=
  fromOracle [
    "Crackling Spellslinger",
    "{3}{R}{R}",
    "Creature — Human Wizard",
    "2/2",
    "Flash",
    "When this creature enters, if you cast it, the next instant or sorcery spell you cast this turn has storm. (When you cast that spell, copy it for each spell cast before it this turn. You may choose new targets for the copies.)"
  ]

def cunningRhetoric : CardDef :=
  fromOracle [
    "Cunning Rhetoric",
    "{2}{B}",
    "Enchantment",
    "Whenever an opponent attacks you and/or one or more planeswalkers you control, exile the top card of that player's library. You may play that card for as long as it remains exiled, and you may spend mana as though it were mana of any color to cast it."
  ]

def curtainsCall : CardDef :=
  fromOracle [
    "Curtains' Call",
    "{5}{B}",
    "Instant",
    "Undaunted (This spell costs {1} less to cast for each opponent.)",
    "Destroy two target creatures."
  ]

def darkslickShores : CardDef :=
  fromOracle [
    "Darkslick Shores",
    "Land",
    "This land enters tapped unless you control two or fewer other lands.",
    "{T}: Add {U} or {B}."
  ]

def darksteelIngot : CardDef :=
  fromOracle [
    "Darksteel Ingot",
    "{3}",
    "Artifact",
    "Indestructible (Effects that say \"destroy\" don't destroy this artifact.)",
    "{T}: Add one mana of any color."
  ]

def dazzlingSphinx : CardDef :=
  fromOracle [
    "Dazzling Sphinx",
    "{3}{U}{U}",
    "Creature — Sphinx",
    "4/5",
    "Flying",
    "Whenever this creature deals combat damage to a player, that player exiles cards from the top of their library until they exile an instant or sorcery card. You may cast that card without paying its mana cost. Then that player puts the exiled cards that weren't cast this way on the bottom of their library in a random order."
  ]

def deadBeforeSunrise : CardDef :=
  fromOracle [
    "Dead Before Sunrise",
    "{3}{R}",
    "Instant",
    "Until end of turn, outlaw creatures you control get +1/+0 and gain \"{T}: This creature deals damage equal to its power to target creature.\" (Assassins, Mercenaries, Pirates, Rogues, and Warlocks are outlaws.)"
  ]

def descendUponTheSinful : CardDef :=
  fromOracle [
    "Descend upon the Sinful",
    "{4}{W}{W}",
    "Sorcery",
    "Exile all creatures.",
    "Delirium — Create a 4/4 white Angel creature token with flying if there are four or more card types among cards in your graveyard."
  ]

def diluvianPrimordial : CardDef :=
  fromOracle [
    "Diluvian Primordial",
    "{5}{U}{U}",
    "Creature — Avatar",
    "5/5",
    "Flying",
    "When this creature enters, for each opponent, you may cast up to one target instant or sorcery card from that player's graveyard without paying its mana cost. If a spell cast this way would be put into a graveyard, exile it instead."
  ]

def direFleetDaredevil : CardDef :=
  fromOracle [
    "Dire Fleet Daredevil",
    "{1}{R}",
    "Creature — Human Pirate",
    "2/1",
    "First strike",
    "When this creature enters, exile target instant or sorcery card from an opponent's graveyard. You may cast it this turn, and mana of any type can be spent to cast that spell. If that spell would be put into a graveyard, exile it instead."
  ]

def direFleetRavager : CardDef :=
  fromOracle [
    "Dire Fleet Ravager",
    "{3}{B}{B}",
    "Creature — Orc Pirate Wizard",
    "4/4",
    "Menace, deathtouch",
    "When this creature enters, each player loses a third of their life, rounded up."
  ]

def discreetRetreat : CardDef :=
  fromOracle [
    "Discreet Retreat",
    "{3}{B}",
    "Enchantment — Aura",
    "Enchant land",
    "Enchanted land has \"{T}: Add two mana of any one color. Spend this mana only to cast outlaw spells or activate abilities of outlaw sources.\" (Assassins, Mercenaries, Pirates, Rogues, and Warlocks are outlaws.)",
    "Whenever you cast your first outlaw spell each turn, you draw a card and you lose 1 life."
  ]

def dreamThiefsBandana : CardDef :=
  fromOracle [
    "Dream-Thief's Bandana",
    "{2}",
    "Artifact — Equipment",
    "Whenever equipped creature deals combat damage to a player, look at the top card of their library, then exile it face down. For as long as it remains exiled, you may play it, and mana of any type can be spent to cast that spell.",
    "Equip {1}"
  ]

def duneChanter : CardDef :=
  fromOracle [
    "Dune Chanter",
    "{2}{G}",
    "Creature — Plant Druid",
    "2/3",
    "Reach",
    "Lands you control and land cards you own that aren't on the battlefield are Deserts in addition to their other types.",
    "Lands you control have \"{T}: Add one mana of any color.\"",
    "{T}: Mill two cards. You gain 1 life for each land card milled this way."
  ]

def dunesOfTheDead : CardDef :=
  fromOracle [
    "Dunes of the Dead",
    "Land — Desert",
    "{T}: Add {C}.",
    "When this land is put into a graveyard from the battlefield, create a 2/2 black Zombie creature token."
  ]

def edricSpymasterOfTrest : CardDef :=
  fromOracle [
    "Edric, Spymaster of Trest",
    "{1}{G}{U}",
    "Legendary Creature — Elf Rogue",
    "2/2",
    "Whenever a creature deals combat damage to one of your opponents, its controller may draw a card."
  ]

def electricRevelation : CardDef :=
  fromOracle [
    "Electric Revelation",
    "{2}{R}",
    "Instant",
    "As an additional cost to cast this spell, discard a card.",
    "Draw two cards.",
    "Flashback {3}{R} (You may cast this card from your graveyard for its flashback cost and any additional costs. Then exile it.)"
  ]

def electrostaticField : CardDef :=
  fromOracle [
    "Electrostatic Field",
    "{1}{R}",
    "Creature — Wall",
    "0/4",
    "Defender",
    "Whenever you cast an instant or sorcery spell, this creature deals 1 damage to each opponent."
  ]

def elementalEruption : CardDef :=
  fromOracle [
    "Elemental Eruption",
    "{4}{R}{R}",
    "Sorcery",
    "Create a 4/4 red Dragon Elemental creature token with flying and prowess.",
    "Storm (When you cast this spell, copy it for each spell cast before it this turn.)"
  ]

def embraceTheUnknown : CardDef :=
  fromOracle [
    "Embrace the Unknown",
    "{2}{R}",
    "Sorcery",
    "Exile the top two cards of your library. Until the end of your next turn, you may play those cards.",
    "Retrace (You may cast this card from your graveyard by discarding a land card in addition to paying its other costs.)"
  ]

def epicExperiment : CardDef :=
  fromOracle [
    "Epic Experiment",
    "{X}{U}{R}",
    "Sorcery",
    "Exile the top X cards of your library. You may cast instant and sorcery spells with mana value X or less from among them without paying their mana costs. Then put all cards exiled this way that weren't cast into your graveyard."
  ]

def erisRoarOfTheStorm : CardDef :=
  fromOracle [
    "Eris, Roar of the Storm",
    "{8}{U}{R}",
    "Legendary Creature — Elemental Warlock",
    "4/4",
    "This spell costs {2} less to cast for each different mana value among instant and sorcery cards in your graveyard.",
    "Flying, prowess",
    "Whenever you cast your second spell each turn, create a 4/4 red Dragon Elemental creature token with flying and prowess."
  ]

def extractBrain : CardDef :=
  fromOracle [
    "Extract Brain",
    "{X}{U}{B}",
    "Sorcery",
    "Target opponent chooses X cards from their hand. Look at those cards. You may cast a spell from among them without paying its mana cost."
  ]

def fainTheBroker : CardDef :=
  fromOracle [
    "Fain, the Broker",
    "{2}{B}",
    "Legendary Creature — Human Warlock",
    "3/3",
    "{T}, Sacrifice a creature: Put two +1/+1 counters on target creature.",
    "{T}, Remove a counter from a creature you control: Create a Treasure token.",
    "{T}, Sacrifice an artifact: Create a 2/1 white and black Inkling creature token with flying.",
    "{3}{B}: Untap Fain."
  ]

def fallenShinobi : CardDef :=
  fromOracle [
    "Fallen Shinobi",
    "{3}{U}{B}",
    "Creature — Zombie Ninja",
    "5/4",
    "Ninjutsu {2}{U}{B} ({2}{U}{B}, Return an unblocked attacker you control to hand: Put this card onto the battlefield from your hand tapped and attacking.)",
    "Whenever this creature deals combat damage to a player, that player exiles the top two cards of their library. Until end of turn, you may play those cards without paying their mana costs."
  ]

def felixFiveBoots : CardDef :=
  fromOracle [
    "Felix Five-Boots",
    "{2}{B}{G}{U}",
    "Legendary Creature — Ooze Rogue",
    "5/4",
    "Menace, ward {2}",
    "If a creature you control dealing combat damage to a player causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

def finaleOfPromise : CardDef :=
  fromOracle [
    "Finale of Promise",
    "{X}{R}{R}",
    "Sorcery",
    "You may cast up to one target instant card and/or up to one target sorcery card from your graveyard each with mana value X or less without paying their mana costs. If a spell cast this way would be put into your graveyard, exile it instead. If X is 10 or more, copy each of those spells twice. You may choose new targets for the copies."
  ]

def forgersFoundry : CardDef :=
  fromOracle [
    "Forger's Foundry",
    "{2}{U}",
    "Artifact",
    "{T}: Add {U}. When you spend this mana to cast an instant or sorcery spell with mana value 3 or less, you may exile that spell instead of putting it into its owner's graveyard as it resolves.",
    "{3}{U}{U}, {T}: You may cast any number of spells from among cards exiled with this artifact without paying their mana costs. Activate only as a sorcery."
  ]

def genesisHydra : CardDef :=
  fromOracle [
    "Genesis Hydra",
    "{X}{G}{G}",
    "Creature — Plant Hydra",
    "0/0",
    "When you cast this spell, reveal the top X cards of your library. You may put a nonland permanent card with mana value X or less from among them onto the battlefield. Then shuffle the rest into your library.",
    "This creature enters with X +1/+1 counters on it."
  ]

def ghostlyPilferer : CardDef :=
  fromOracle [
    "Ghostly Pilferer",
    "{1}{U}",
    "Creature — Spirit Rogue",
    "2/1",
    "Whenever this creature becomes untapped, you may pay {2}. If you do, draw a card.",
    "Whenever an opponent casts a spell from anywhere other than their hand, draw a card.",
    "Discard a card: This creature can't be blocked this turn."
  ]

def glitteringStockpile : CardDef :=
  fromOracle [
    "Glittering Stockpile",
    "{2}{R}",
    "Artifact — Treasure",
    "{T}: Add {R}. Put a stash counter on this artifact.",
    "{T}, Sacrifice this artifact: Add X mana of any one color, where X is the number of stash counters on this artifact."
  ]

def gontiCannyAcquisitor : CardDef :=
  fromOracle [
    "Gonti, Canny Acquisitor",
    "{2}{B}{G}{U}",
    "Legendary Creature — Aetherborn Rogue",
    "5/5",
    "Spells you cast but don't own cost {1} less to cast.",
    "Whenever one or more creatures you control deal combat damage to a player, look at the top card of that player's library, then exile it face down. You may play that card for as long as it remains exiled, and mana of any type can be spent to cast that spell."
  ]

def gontiLordOfLuxury : CardDef :=
  fromOracle [
    "Gonti, Lord of Luxury",
    "{2}{B}{B}",
    "Legendary Creature — Aetherborn Rogue",
    "2/3",
    "Deathtouch",
    "When Gonti enters, look at the top four cards of target opponent's library, exile one of them face down, then put the rest on the bottom of that library in a random order. You may cast that card for as long as it remains exiled, and mana of any type can be spent to cast that spell."
  ]

def graywatersFixer : CardDef :=
  fromOracle [
    "Graywater's Fixer",
    "{2}{B}{R}",
    "Creature — Lizard Mercenary",
    "4/4",
    "Each outlaw creature card in your graveyard has encore {X}, where X is its mana value. (Exile it and pay its encore cost: For each opponent, create a token copy that attacks that opponent this turn if able. They gain haste. Sacrifice them at the beginning of the next end step. Activate only as a sorcery.)"
  ]

def hazezonShaperOfSand : CardDef :=
  fromOracle [
    "Hazezon, Shaper of Sand",
    "{R}{G}{W}",
    "Legendary Creature — Human Warrior",
    "3/3",
    "Desertwalk (This creature can't be blocked as long as defending player controls a Desert.)",
    "You may play Desert lands from your graveyard.",
    "Whenever a Desert you control enters, create two 1/1 red, green, and white Sand Warrior creature tokens."
  ]

def heartlessConscription : CardDef :=
  fromOracle [
    "Heartless Conscription",
    "{6}{B}{B}",
    "Sorcery",
    "Exile all creatures. For each card exiled this way, you may play that card for as long as it remains exiled, and mana of any type can be spent to cast that spell. Exile Heartless Conscription."
  ]

def heavenEarth : CardDef :=
  fromOracle [
    "Heaven",
    "{X}{G}",
    "Instant",
    "Heaven deals X damage to each creature with flying.",
    "//SPLIT//",
    "Earth",
    "{X}{R}{R}",
    "Sorcery",
    "Aftermath (Cast this spell only from your graveyard. Then exile it.)",
    "Earth deals X damage to each creature without flying."
  ]

def heliodsIntervention : CardDef :=
  fromOracle [
    "Heliod's Intervention",
    "{X}{W}{W}",
    "Instant",
    "Choose one —",
    "• Destroy X target artifacts and/or enchantments.",
    "• Target player gains twice X life."
  ]

def impulsivePilferer : CardDef :=
  fromOracle [
    "Impulsive Pilferer",
    "{R}",
    "Creature — Goblin Pirate",
    "1/1",
    "When this creature dies, create a Treasure token. (It's an artifact with \"{T}, Sacrifice this token: Add one mana of any color.\")",
    "Encore {3}{R} ({3}{R}, Exile this card from your graveyard: For each opponent, create a token copy that attacks that opponent this turn if able. They gain haste. Sacrifice them at the beginning of the next end step. Activate only as a sorcery.)"
  ]

def kamberThePlunderer : CardDef :=
  fromOracle [
    "Kamber, the Plunderer",
    "{3}{B}",
    "Legendary Creature — Vampire Rogue",
    "3/4",
    "Partner with Laurine, the Diversion (When this creature enters, target player may put Laurine into their hand from their library, then shuffle.)",
    "Lifelink",
    "Whenever a creature an opponent controls dies, you gain 1 life and create a Blood token. (It's an artifact with \"{1}, {T}, Discard a card, Sacrifice this token: Draw a card.\")"
  ]

def kazaRoilChaser : CardDef :=
  fromOracle [
    "Kaza, Roil Chaser",
    "{U}{R}",
    "Legendary Creature — Human Wizard",
    "1/2",
    "Flying, haste",
    "{T}: The next instant or sorcery spell you cast this turn costs {X} less to cast, where X is the number of Wizards you control as this ability resolves."
  ]

def kirriTalentedSprout : CardDef :=
  fromOracle [
    "Kirri, Talented Sprout",
    "{1}{R}{G}{W}",
    "Legendary Creature — Plant Druid",
    "0/3",
    "Other Plants and Treefolk you control get +2/+0.",
    "At the beginning of each of your postcombat main phases, return target Plant, Treefolk, or land card from your graveyard to your hand."
  ]

def krosanVerge : CardDef :=
  fromOracle [
    "Krosan Verge",
    "Land",
    "This land enters tapped.",
    "{T}: Add {C}.",
    "{2}, {T}, Sacrifice this land: Search your library for a Forest card and a Plains card, put them onto the battlefield tapped, then shuffle."
  ]

def laurineTheDiversion : CardDef :=
  fromOracle [
    "Laurine, the Diversion",
    "{2}{R}",
    "Legendary Creature — Human Rogue",
    "3/3",
    "Partner with Kamber, the Plunderer (When this creature enters, target player may put Kamber into their hand from their library, then shuffle.)",
    "First strike",
    "{2}, Sacrifice an artifact or creature: Goad target creature. (Until your next turn, that creature attacks each combat if able and attacks a player other than you if able.)"
  ]

def leylineDowser : CardDef :=
  fromOracle [
    "Leyline Dowser",
    "{2}",
    "Artifact",
    "{1}, {T}: Mill a card. You may put an instant or sorcery card milled this way into your hand.",
    "Tap an untapped legendary creature you control: Untap this artifact."
  ]

def lockAndLoad : CardDef :=
  fromOracle [
    "Lock and Load",
    "{2}{U}",
    "Sorcery",
    "Draw a card, then draw a card for each other instant and sorcery spell you've cast this turn.",
    "Plot {3}{U} (You may pay {3}{U} and exile this card from your hand. Cast it as a sorcery on a later turn without paying its mana cost. Plot only as a sorcery.)"
  ]

def magmaticInsight : CardDef :=
  fromOracle [
    "Magmatic Insight",
    "{R}",
    "Sorcery",
    "As an additional cost to cast this spell, discard a land card.",
    "Draw two cards."
  ]

def mariTheKillingQuill : CardDef :=
  fromOracle [
    "Mari, the Killing Quill",
    "{1}{B}{B}",
    "Legendary Creature — Vampire Assassin",
    "3/2",
    "Whenever a creature an opponent controls dies, exile it with a hit counter on it.",
    "Assassins, Mercenaries, and Rogues you control have deathtouch and \"Whenever this creature deals combat damage to a player, you may remove a hit counter from a card that player owns in exile. If you do, draw a card and create two Treasure tokens.\""
  ]

def marshalsAnthem : CardDef :=
  fromOracle [
    "Marshal's Anthem",
    "{2}{W}{W}",
    "Enchantment",
    "Multikicker {1}{W} (You may pay an additional {1}{W} any number of times as you cast this spell.)",
    "Creatures you control get +1/+1.",
    "When this enchantment enters, return up to X target creature cards from your graveyard to the battlefield, where X is the number of times this enchantment was kicked."
  ]

def marshlandBloodcaster : CardDef :=
  fromOracle [
    "Marshland Bloodcaster",
    "{4}{B}",
    "Creature — Vampire Warlock",
    "3/5",
    "Flying",
    "{1}{B}, {T}: Rather than pay the mana cost of the next spell you cast this turn, you may pay life equal to that spell's mana value."
  ]

def massMutiny : CardDef :=
  fromOracle [
    "Mass Mutiny",
    "{3}{R}{R}",
    "Sorcery",
    "For each opponent, gain control of up to one target creature that player controls until end of turn. Untap those creatures. They gain haste until end of turn."
  ]

def mirrorEntity : CardDef :=
  fromOracle [
    "Mirror Entity",
    "{2}{W}",
    "Creature — Shapeshifter",
    "1/1",
    "Changeling (This card is every creature type.)",
    "{X}: Until end of turn, creatures you control have base power and toughness X/X and gain all creature types."
  ]

def misfortuneTeller : CardDef :=
  fromOracle [
    "Misfortune Teller",
    "{3}{B}",
    "Creature — Human Warlock",
    "3/1",
    "Deathtouch",
    "Whenever this creature enters or deals combat damage to a player, exile target card from a graveyard. If it was a creature card, create a 2/2 black Rogue creature token. If it was a land card, create a Treasure token. Otherwise, you gain 3 life."
  ]

def mistmeadowSkulk : CardDef :=
  fromOracle [
    "Mistmeadow Skulk",
    "{1}{W}",
    "Creature — Kithkin Rogue",
    "1/1",
    "Lifelink, protection from mana value 3 or greater"
  ]

def nantukoCultivator : CardDef :=
  fromOracle [
    "Nantuko Cultivator",
    "{3}{G}",
    "Creature — Insect Druid",
    "2/2",
    "When this creature enters, you may discard any number of land cards. Put that many +1/+1 counters on this creature and draw that many cards."
  ]

def nashiMoonSagesScion : CardDef :=
  fromOracle [
    "Nashi, Moon Sage's Scion",
    "{1}{B}{B}",
    "Legendary Creature — Rat Ninja",
    "3/2",
    "Ninjutsu {3}{B} ({3}{B}, Return an unblocked attacker you control to hand: Put this card onto the battlefield from your hand tapped and attacking.)",
    "Whenever Nashi deals combat damage to a player, exile the top card of each player's library. Until end of turn, you may play one of those cards. If you cast a spell this way, pay life equal to its mana value rather than paying its mana cost."
  ]

def nighthawkScavenger : CardDef :=
  fromOracle [
    "Nighthawk Scavenger",
    "{1}{B}{B}",
    "Creature — Vampire Rogue",
    "1+*/3",
    "Flying, deathtouch, lifelink",
    "Nighthawk Scavenger's power is equal to 1 plus the number of card types among cards in your opponents' graveyards."
  ]

def nivMizzetParun : CardDef :=
  fromOracle [
    "Niv-Mizzet, Parun",
    "{U}{U}{U}{R}{R}{R}",
    "Legendary Creature — Dragon Wizard",
    "5/5",
    "This spell can't be countered.",
    "Flying",
    "Whenever you draw a card, Niv-Mizzet deals 1 damage to any target.",
    "Whenever a player casts an instant or sorcery spell, you draw a card."
  ]

def octaviaLivingThesis : CardDef :=
  fromOracle [
    "Octavia, Living Thesis",
    "{8}{U}{U}",
    "Legendary Creature — Elemental Octopus",
    "8/8",
    "This spell costs {8} less to cast if you have eight or more instant and/or sorcery cards in your graveyard.",
    "Ward {8}",
    "Magecraft — Whenever you cast or copy an instant or sorcery spell, target creature has base power and toughness 8/8 until end of turn."
  ]

def oliviaOpulentOutlaw : CardDef :=
  fromOracle [
    "Olivia, Opulent Outlaw",
    "{1}{R}{W}{B}",
    "Legendary Creature — Vampire Assassin",
    "3/3",
    "Flying, lifelink",
    "Whenever one or more outlaws you control deal combat damage to a player, create a Treasure token. (Assassins, Mercenaries, Pirates, Rogues, and Warlocks are outlaws.)",
    "{3}, Sacrifice two Treasures: Put two +1/+1 counters on each creature you control. Activate only as a sorcery."
  ]

def orochiSoulReaver : CardDef :=
  fromOracle [
    "Orochi Soul-Reaver",
    "{5}{B}",
    "Creature — Snake Ninja Rogue",
    "5/4",
    "Ninjutsu {3}{B} ({3}{B}, Return an unblocked attacker you control to hand: Put this card onto the battlefield from your hand tapped and attacking.)",
    "Whenever one or more creatures you control deal combat damage to a player, create a Treasure token and manifest the top card of that player's library. (Put it onto the battlefield face down as a 2/2 creature. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def paintedBluffs : CardDef :=
  fromOracle [
    "Painted Bluffs",
    "Land — Desert",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color."
  ]

def perennialBehemoth : CardDef :=
  fromOracle [
    "Perennial Behemoth",
    "{5}",
    "Artifact Creature — Beast",
    "2/7",
    "You may play lands from your graveyard.",
    "Unearth {G}{G} ({G}{G}: Return this card from your graveyard to the battlefield. It gains haste. Exile it at the beginning of the next end step or if it would leave the battlefield. Unearth only as a sorcery.)"
  ]

def plasmCapture : CardDef :=
  fromOracle [
    "Plasm Capture",
    "{G}{G}{U}{U}",
    "Instant",
    "Counter target spell. At the beginning of your next first main phase, add X mana in any combination of colors, where X is that spell's mana value."
  ]

def predatorsHour : CardDef :=
  fromOracle [
    "Predators' Hour",
    "{1}{B}",
    "Sorcery",
    "Until end of turn, creatures you control gain menace and \"Whenever this creature deals combat damage to a player, exile the top card of that player's library face down. You may look at and play that card for as long as it remains exiled, and you may spend mana as though it were mana of any color to cast that spell.\""
  ]

def prismaticLens : CardDef :=
  fromOracle [
    "Prismatic Lens",
    "{2}",
    "Artifact",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color."
  ]

def pteramander : CardDef :=
  fromOracle [
    "Pteramander",
    "{U}",
    "Creature — Salamander Drake",
    "1/1",
    "Flying",
    "{7}{U}: Adapt 4. This ability costs {1} less to activate for each instant and sorcery card in your graveyard. (If this creature has no +1/+1 counters on it, put four +1/+1 counters on it.)"
  ]

def pyreticCharge : CardDef :=
  fromOracle [
    "Pyretic Charge",
    "{4}{R}",
    "Sorcery",
    "Discard your hand, then draw four cards. For each card discarded this way, creatures you control get +1/+0 until end of turn.",
    "Plot {3}{R} (You may pay {3}{R} and exile this card from your hand. Cast it as a sorcery on a later turn without paying its mana cost. Plot only as a sorcery.)"
  ]

def queenMarchesa : CardDef :=
  fromOracle [
    "Queen Marchesa",
    "{1}{R}{W}{B}",
    "Legendary Creature — Human Assassin",
    "3/3",
    "Deathtouch, haste",
    "When Queen Marchesa enters, you become the monarch.",
    "At the beginning of your upkeep, if an opponent is the monarch, create a 1/1 black Assassin creature token with deathtouch and haste."
  ]

def radicalIdea : CardDef :=
  fromOracle [
    "Radical Idea",
    "{1}{U}",
    "Instant",
    "Draw a card.",
    "Jump-start (You may cast this card from your graveyard by discarding a card in addition to paying its other costs. Then exile this card.)"
  ]

def ramunapRuins : CardDef :=
  fromOracle [
    "Ramunap Ruins",
    "Land — Desert",
    "{T}: Add {C}.",
    "{T}, Pay 1 life: Add {R}.",
    "{2}{R}{R}, {T}, Sacrifice a Desert: This land deals 2 damage to each opponent."
  ]

def rankleMasterOfPranks : CardDef :=
  fromOracle [
    "Rankle, Master of Pranks",
    "{2}{B}{B}",
    "Legendary Creature — Faerie Rogue",
    "3/3",
    "Flying, haste",
    "Whenever Rankle deals combat damage to a player, choose any number —",
    "• Each player discards a card.",
    "• Each player loses 1 life and draws a card.",
    "• Each player sacrifices a creature of their choice."
  ]

def rumbleweed : CardDef :=
  fromOracle [
    "Rumbleweed",
    "{10}{G}",
    "Creature — Plant Elemental",
    "8/8",
    "This spell costs {1} less to cast for each land card in your graveyard.",
    "Reach, vigilance, trample",
    "When this creature enters, other creatures you control get +3/+3 and gain trample until end of turn."
  ]

def sageOfTheBeyond : CardDef :=
  fromOracle [
    "Sage of the Beyond",
    "{5}{U}{U}",
    "Creature — Spirit Giant",
    "5/5",
    "Flying",
    "Spells you cast from anywhere other than your hand cost {2} less to cast.",
    "Foretell {4}{U} (During your turn, you may pay {2} and exile this card from your hand face down. Cast it on a later turn for its foretell cost.)"
  ]

def sandScout : CardDef :=
  fromOracle [
    "Sand Scout",
    "{1}{W}",
    "Creature — Human Scout",
    "2/2",
    "When this creature enters, if an opponent controls more lands than you, search your library for a Desert card, put it onto the battlefield tapped, then shuffle.",
    "Whenever one or more land cards are put into your graveyard from anywhere, create a 1/1 red, green, and white Sand Warrior creature token. This ability triggers only once each turn."
  ]

def savvyTrader : CardDef :=
  fromOracle [
    "Savvy Trader",
    "{3}{G}",
    "Creature — Human Citizen",
    "3/3",
    "When this creature enters, exile target permanent card from your graveyard. You may play that card for as long as it remains exiled.",
    "Spells you cast from anywhere other than your hand cost {1} less to cast."
  ]

def scaretiller : CardDef :=
  fromOracle [
    "Scaretiller",
    "{4}",
    "Artifact Creature — Scarecrow",
    "1/4",
    "Whenever this creature becomes tapped, choose one —",
    "• You may put a land card from your hand onto the battlefield tapped.",
    "• Return target land card from your graveyard to the battlefield tapped."
  ]

def seizeTheSpotlight : CardDef :=
  fromOracle [
    "Seize the Spotlight",
    "{2}{R}",
    "Sorcery",
    "Each opponent chooses fame or fortune. For each player who chose fame, gain control of a creature that player controls until end of turn. Untap those creatures and they gain haste until end of turn. For each player who chose fortune, you draw a card and create a Treasure token."
  ]

def serumVisions : CardDef :=
  fromOracle [
    "Serum Visions",
    "{U}",
    "Sorcery",
    "Draw a card. Scry 2."
  ]

def shadowmageInfiltrator : CardDef :=
  fromOracle [
    "Shadowmage Infiltrator",
    "{1}{U}{B}",
    "Creature — Human Wizard",
    "1/3",
    "Fear (This creature can't be blocked except by artifact creatures and/or black creatures.)",
    "Whenever this creature deals combat damage to a player, you may draw a card."
  ]

def shefetDunes : CardDef :=
  fromOracle [
    "Shefet Dunes",
    "Land — Desert",
    "{T}: Add {C}.",
    "{T}, Pay 1 life: Add {W}.",
    "{2}{W}{W}, {T}, Sacrifice a Desert: Creatures you control get +1/+1 until end of turn. Activate only as a sorcery."
  ]

def silentBladeOni : CardDef :=
  fromOracle [
    "Silent-Blade Oni",
    "{3}{U}{U}{B}{B}",
    "Creature — Demon Ninja",
    "6/5",
    "Ninjutsu {4}{U}{B} ({4}{U}{B}, Return an unblocked attacker you control to hand: Put this card onto the battlefield from your hand tapped and attacking.)",
    "Whenever this creature deals combat damage to a player, look at that player's hand. You may cast a spell from among those cards without paying its mana cost."
  ]

def silhanaLedgewalker : CardDef :=
  fromOracle [
    "Silhana Ledgewalker",
    "{1}{G}",
    "Creature — Elf Rogue",
    "1/1",
    "Hexproof (This creature can't be the target of spells or abilities your opponents control.)",
    "This creature can't be blocked except by creatures with flying."
  ]

def slitherBlade : CardDef :=
  fromOracle [
    "Slither Blade",
    "{U}",
    "Creature — Snake Rogue",
    "1/2",
    "This creature can't be blocked."
  ]

def smirkingSpelljacker : CardDef :=
  fromOracle [
    "Smirking Spelljacker",
    "{4}{U}",
    "Creature — Djinn Wizard Rogue",
    "3/3",
    "Flash",
    "Flying",
    "When this creature enters, exile target spell an opponent controls.",
    "Whenever this creature attacks, if a card is exiled with it, you may cast the exiled card without paying its mana cost."
  ]

def smolderingStagecoach : CardDef :=
  fromOracle [
    "Smoldering Stagecoach",
    "{3}{R}",
    "Artifact — Vehicle",
    "*/5",
    "Smoldering Stagecoach's power is equal to the number of instant and sorcery cards in your graveyard.",
    "Whenever this Vehicle attacks, the next instant spell and the next sorcery spell you cast this turn each have cascade.",
    "Crew 2"
  ]

def stolenGoods : CardDef :=
  fromOracle [
    "Stolen Goods",
    "{3}{U}",
    "Sorcery",
    "Target opponent exiles cards from the top of their library until they exile a nonland card. Until end of turn, you may cast that card without paying its mana cost."
  ]

def sunhomeFortressOfTheLegion : CardDef :=
  fromOracle [
    "Sunhome, Fortress of the Legion",
    "Land",
    "{T}: Add {C}.",
    "{2}{R}{W}, {T}: Target creature gains double strike until end of turn."
  ]

def talrandSkySummoner : CardDef :=
  fromOracle [
    "Talrand, Sky Summoner",
    "{2}{U}{U}",
    "Legendary Creature — Merfolk Wizard",
    "2/2",
    "Whenever you cast an instant or sorcery spell, create a 2/2 blue Drake creature token with flying."
  ]

def tenuredInkcaster : CardDef :=
  fromOracle [
    "Tenured Inkcaster",
    "{4}{B}",
    "Creature — Vampire Warlock",
    "2/2",
    "When this creature enters, put a +1/+1 counter on target creature.",
    "Whenever a creature you control with a +1/+1 counter on it attacks, each opponent loses 1 life and you gain 1 life."
  ]

def theMendingOfDominaria : CardDef :=
  fromOracle [
    "The Mending of Dominaria",
    "{3}{G}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I, II — Mill two cards, then you may return a creature card from your graveyard to your hand.",
    "III — Return all land cards from your graveyard to the battlefield, then shuffle your graveyard into your library."
  ]

def theMimeoplasm : CardDef :=
  fromOracle [
    "The Mimeoplasm",
    "{2}{B}{G}{U}",
    "Legendary Creature — Ooze",
    "0/0",
    "As The Mimeoplasm enters, you may exile two creature cards from graveyards. If you do, it enters as a copy of one of those cards with a number of additional +1/+1 counters on it equal to the power of the other card."
  ]

def thiefOfSanity : CardDef :=
  fromOracle [
    "Thief of Sanity",
    "{1}{U}{B}",
    "Creature — Specter",
    "2/2",
    "Flying",
    "Whenever this creature deals combat damage to a player, look at the top three cards of that player's library, exile one of them face down, then put the rest into their graveyard. You may cast that card for as long as it remains exiled, and mana of any type can be spent to cast that spell."
  ]

def thievingAmalgam : CardDef :=
  fromOracle [
    "Thieving Amalgam",
    "{5}{B}{B}",
    "Creature — Ape Snake",
    "6/7",
    "At the beginning of each opponent's upkeep, you manifest the top card of that player's library. (Put it onto the battlefield face down as a 2/2 creature. Turn it face up any time for its mana cost if it's a creature card.)",
    "Whenever a creature you control but don't own dies, its owner loses 2 life and you gain 2 life."
  ]

def thievingSkydiver : CardDef :=
  fromOracle [
    "Thieving Skydiver",
    "{1}{U}",
    "Creature — Merfolk Rogue",
    "2/1",
    "Kicker {X}. X can't be 0. (You may pay an additional {X} as you cast this spell.)",
    "Flying",
    "When this creature enters, if it was kicked, gain control of target artifact with mana value X or less. If that artifact is an Equipment, attach it to this creature."
  ]

def thievingVarmint : CardDef :=
  fromOracle [
    "Thieving Varmint",
    "{1}{B}",
    "Creature — Varmint",
    "2/1",
    "Deathtouch, lifelink",
    "{T}, Pay 1 life: Add two mana of any one color. Spend this mana only to cast spells you don't own."
  ]

def thrillingDiscovery : CardDef :=
  fromOracle [
    "Thrilling Discovery",
    "{R}{W}",
    "Sorcery",
    "You gain 2 life. Then you may discard two cards. If you do, draw three cards."
  ]

def towerWinder : CardDef :=
  fromOracle [
    "Tower Winder",
    "{1}{G}",
    "Creature — Snake",
    "1/1",
    "Reach, deathtouch",
    "When this creature enters, search your library and/or graveyard for a card named Command Tower, reveal it, and put it into your hand. If you search your library this way, shuffle."
  ]

def tritonShorestalker : CardDef :=
  fromOracle [
    "Triton Shorestalker",
    "{U}",
    "Creature — Merfolk Rogue",
    "1/1",
    "This creature can't be blocked."
  ]

def turntimberSower : CardDef :=
  fromOracle [
    "Turntimber Sower",
    "{2}{G}",
    "Creature — Elf Druid",
    "3/3",
    "Whenever one or more land cards are put into your graveyard from anywhere, create a 0/1 green Plant creature token.",
    "{G}, Sacrifice three creatures: Return target land card from your graveyard to your hand."
  ]

def ukkimaStalkingShadow : CardDef :=
  fromOracle [
    "Ukkima, Stalking Shadow",
    "{1}{U}{B}",
    "Legendary Creature — Whale Wolf",
    "2/2",
    "Partner with Cazur, Ruthless Stalker (When this creature enters, target player may put Cazur into their hand from their library, then shuffle.)",
    "Ukkima can't be blocked.",
    "When Ukkima leaves the battlefield, it deals X damage to target player and you gain X life, where X is its power."
  ]

def vengefulRegrowth : CardDef :=
  fromOracle [
    "Vengeful Regrowth",
    "{4}{G}{G}",
    "Sorcery",
    "Return up to three target land cards from your graveyard to the battlefield tapped. Create that many 4/2 green Plant Warrior creature tokens with reach.",
    "Flashback {6}{G}{G} (You may cast this card from your graveyard for its flashback cost. Then exile it.)"
  ]

def vihaanGoldwaker : CardDef :=
  fromOracle [
    "Vihaan, Goldwaker",
    "{R}{W}{B}",
    "Legendary Creature — Dwarf Warlock",
    "3/3",
    "Other outlaws you control have vigilance and haste. (Assassins, Mercenaries, Pirates, Rogues, and Warlocks are outlaws.)",
    "At the beginning of combat on your turn, you may have Treasures you control become 3/3 Construct Assassin artifact creatures in addition to their other types until end of turn."
  ]

def voidAttendant : CardDef :=
  fromOracle [
    "Void Attendant",
    "{2}{G}",
    "Creature — Eldrazi Processor",
    "2/3",
    "Devoid (This card has no color.)",
    "{1}{G}, Put a card an opponent owns from exile into that player's graveyard: Create a 1/1 colorless Eldrazi Scion creature token. It has \"Sacrifice this token: Add {C}.\""
  ]

def weRideAtDawn : CardDef :=
  fromOracle [
    "We Ride at Dawn",
    "{2}{W}",
    "Enchantment",
    "Legendary creature spells you cast have convoke. (Your creatures can help cast those spells. Each creature you tap while casting a legendary creature spell pays for {1} or one mana of that creature's color.)",
    "Whenever your commander attacks, create a 1/1 red Mercenary creature token with \"{T}: Target creature you control gets +1/+0 until end of turn. Activate only as a sorcery.\""
  ]

def windingWay : CardDef :=
  fromOracle [
    "Winding Way",
    "{1}{G}",
    "Sorcery",
    "Choose creature or land. Reveal the top four cards of your library. Put all cards of the chosen type revealed this way into your hand and the rest into your graveyard."
  ]

def wingedBoots : CardDef :=
  fromOracle [
    "Winged Boots",
    "{1}{U}",
    "Artifact — Equipment",
    "Equipped creature has flying and ward {4}. (Whenever equipped creature becomes the target of a spell or ability an opponent controls, counter it unless that player pays {4}.)",
    "Equip {1}"
  ]

def worldShaper : CardDef :=
  fromOracle [
    "World Shaper",
    "{3}{G}",
    "Creature — Merfolk Shaman",
    "3/3",
    "Whenever this creature attacks, you may mill three cards.",
    "When this creature dies, return all land cards from your graveyard to the battlefield tapped."
  ]

def wreckAndRebuild : CardDef :=
  fromOracle [
    "Wreck and Rebuild",
    "{1}{R}{G}",
    "Sorcery",
    "Choose one —",
    "• Destroy target artifact or enchantment.",
    "• Mill five cards, then you may put a land card from your graveyard onto the battlefield tapped.",
    "Flashback {3}{R}{G}"
  ]

def yumaProudProtector : CardDef :=
  fromOracle [
    "Yuma, Proud Protector",
    "{5}{R}{G}{W}",
    "Legendary Creature — Human Ranger",
    "6/6",
    "This spell costs {1} less to cast for each land card in your graveyard.",
    "Whenever Yuma enters or attacks, you may sacrifice a land. If you do, draw a card.",
    "Whenever a Desert card is put into your graveyard from anywhere, create a 4/2 green Plant Warrior creature token with reach."
  ]

/-- Every unique playable card in *Outlaws of Thunder Junction Commander* (OTC). -/
def outlawsOfThunderJunctionCommanderCards : Array CardDef := #[
  academyManufactor, accessTunnel, aetherbornMarauder, ancientGreenwarden,
  angelOfIndemnity, angelOfTheRuins, angelicSellSword, angrathsMarauders,
  arcaneBombardment, arcaneDenial, arcaneHeist, arcaneSignet,
  archmageEmeritus, avengerOfZendikar, backInTown, balefulMastery,
  balefulStrix, baralsExpertise, battlefieldForge, bigScore,
  bitterReunion, blackcleaveCliffs, bladegriffPrototype, bloodthirstyAdversary,
  bojukaBog, bondersEnclave, borosCharm, bountyBoard,
  brainstealerDragon, breenaTheDemagogue, cactusPreserve, canyonSlough,
  captainLanneryStorm, captivatingCrew, cascadeBluffs, cataclysmicProspecting,
  cavesOfKoilos, cazurRuthlessStalker, changelingOutcast, chaosWand,
  chaosWarp, charredGraverobber, chromaticLantern, clifftopRetreat,
  coldEyedSelkie, commandBeacon, commandTower, councilsJudgment,
  cracklingSpellslinger, crawlingSensation, cullingRitual, cunningRhetoric,
  curseOfTheSwine, cursedMirror, curtainsCall, darkslickShores,
  darksteelIngot, darkwaterCatacombs, dazzlingSphinx, deadBeforeSunrise,
  deadlyDispute, decimate, deepAnalysis, demolitionField,
  descendUponTheSinful, desertOfTheFervent, desertOfTheIndomitable, desertOfTheTrue,
  desolateMire, digThroughTime, diluvianPrimordial, dimirAqueduct,
  direFleetDaredevil, direFleetRavager, discreetRetreat, dragonskullSummit,
  dreamThiefsBandana, drownedCatacomb, duneChanter, dunesOfTheDead,
  eccentricFarmer, edricSpymasterOfTrest, electricRevelation, electrostaticField,
  elementalEruption, elvishRejuvenator, embraceTheUnknown, epicExperiment,
  erisRoarOfTheStorm, escapeToTheWilds, evolvingWilds, exoticOrchard,
  explore, expressiveIteration, extractBrain, fainTheBroker,
  faithlessLooting, fallenShinobi, feedTheSwarm, felixFiveBoots,
  fellwarStone, ferrousLake, fetidHeath, fetidPools,
  finaleOfPromise, finaleOfRevelation, floodedGrove, forgersFoundry,
  frostboilSnarl, galvanicIteration, genesisHydra, ghostlyPilferer,
  glitteringStockpile, goblinElectromancer, gontiCannyAcquisitor, gontiLordOfLuxury,
  graywatersFixer, grenzoHavocRaiser, guttersnipe, harrow,
  hashepOasis, haughtyDjinn, hazezonShaperOfSand, heartlessConscription,
  heavenEarth, heliodsIntervention, hex, hinterlandHarbor,
  hostageTaker, hourOfPromise, humbleDefector, idolOfOblivion,
  impulsivePilferer, isolatedChapel, izzetBoilerworks, izzetSignet,
  jungleShrine, kamberThePlunderer, kazaRoilChaser, kirriTalentedSprout,
  kodamasReach, krosanVerge, laurineTheDiversion, leylineDowser,
  lifeInsurance, lightningGreaves, llanowarWastes, lockAndLoad,
  magmaticInsight, mariTheKillingQuill, marshalsAnthem, marshlandBloodcaster,
  massMutiny, massacreGirl, midnightClock, mindsDilation,
  mirrorEntity, misfortuneTeller, mistmeadowSkulk, mizzixsMastery,
  morbidOpportunist, murmuringMystic, nantukoCultivator, nashiMoonSagesScion,
  nestingDragon, nighthawkScavenger, nivMizzetParun, nomadOutpost,
  oblivionSower, octaviaLivingThesis, ogreSlumlord, ohranFrostfang,
  oliviaOpulentOutlaw, omnathLocusOfRage, opt, opulentPalace,
  oracleOfMulDaya, orochiSoulReaver, orzhovSignet, overflowingBasin,
  painfulTruths, paintedBluffs, pathOfAncestry, pathToExile,
  perennialBehemoth, perpetualTimepiece, plasmCapture, ponder,
  pongify, predatorsHour, preordain, prismaticLens,
  propaganda, pteramander, putrefy, pyreticCharge,
  queenMarchesa, radicalIdea, rainOfRiches, rakdosSignet,
  rampantGrowth, ramunapExcavator, ramunapRuins, rankleMasterOfPranks,
  reliquaryTower, returnOfTheWildspeaker, roguesPassage, rousingRefrain,
  ruggedPrairie, rumbleweed, sageOfTheBeyond, sandScout,
  satyrWayfinder, savvyTrader, scaretiller, scatteredGroves,
  scavengerGrounds, scuteSwarm, seizeTheSpotlight, serumVisions,
  sevinnesReclamation, shadowbloodRidge, shadowmageInfiltrator, sharkTyphoon,
  shefetDunes, shelteredThicket, shinyImpetus, shivanReef,
  silentBladeOni, silhanaLedgewalker, siphonInsight, skullwinder,
  slitherBlade, smirkingSpelljacker, smolderingMarsh, smolderingStagecoach,
  solRing, springbloomDruid, stellaLeeWildCard, stolenGoods,
  stormKilnArtist, sulfurFalls, sulfurousSprings, sunTitan,
  sunhomeFortressOfTheLegion, sunkenHollow, sunscorchedDivide, swiftfootBoots,
  taintedPeak, talrandSkySummoner, templeOfDeceit, templeOfEpiphany,
  templeOfMalady, templeOfMalice, templeOfMystery, templeOfSilence,
  templeOfTheFalseGod, templeOfTriumph, tenuredInkcaster, terramorphicExpanse,
  tezzeretsGambit, theMendingOfDominaria, theMimeoplasm, thiefOfSanity,
  thievingAmalgam, thievingSkydiver, thievingVarmint, thinkTwice,
  thirdPathIconoclast, threeVisits, thrillingDiscovery, thunderclapDrake,
  titaniaProtectorOfArgoth, towerWinder, trailblazersBoots, treasureCruise,
  tritonShorestalker, trygonPredator, turntimberSower, twilightMire,
  ukkimaStalkingShadow, undergroundRiver, unholyHeat, valorousStance,
  vandalblast, vaultOfTheArchangel, veinwitchCoven, vengefulRegrowth,
  veyranVoiceOfDuality, vihaanGoldwaker, villainousWealth, viridescentBog,
  voidAttendant, volcanicTorrent, weRideAtDawn, whirlerRogue,
  windfall, windingWay, wingedBoots, witchOfTheMoors,
  woodlandCemetery, worldShaper, wreckAndRebuild, yavimayaCoast,
  youngPyromancer, yumaProudProtector
]

end Mtg.Engine.Catalog
