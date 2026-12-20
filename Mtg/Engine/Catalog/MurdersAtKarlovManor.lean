import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionBreakingNews
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtles
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial

/-!
# Murders at Karlov Manor catalog

Oracle characteristics for every unique playable card in *Murders at Karlov Manor*
(MKM). Each new card is defined by its official Gatherer Oracle text, and every rules
line is modeled: no card keeps a line as printed text. Reprints already defined in
earlier catalog modules are reused directly.

Source: Gatherer set `MKM` (https://gatherer.wizards.com/sets/MKM; 450 English entries
deduplicating to 279 unique playable Oracle cards: 259 new cards including 12 Cases,
5 Split cards, and 1 Adventure card, plus 20 reprints; excluding the malformed
pre-release placeholder duplicate entry for *Massacre Girl, Prime Killer*). When
Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aKillerAmongUs : CardDef :=
  fromOracle [
    "A Killer Among Us",
    "{4}{G}",
    "Enchantment",
    "When this enchantment enters, create a 1/1 white Human creature token, a 1/1 blue Merfolk creature token, and a 1/1 red Goblin creature token. Then secretly choose Human, Merfolk, or Goblin.",
    "Sacrifice this enchantment, Reveal the creature type you chose: If target attacking creature token is the chosen type, put three +1/+1 counters on it and it gains deathtouch until end of turn."
  ]

def absolvingLammasu : CardDef :=
  fromOracle [
    "Absolving Lammasu",
    "{4}{W}",
    "Creature — Lammasu",
    "4/3",
    "Flying",
    "When this creature enters, all suspected creatures are no longer suspected.",
    "When this creature dies, you gain 3 life and suspect up to one target creature an opponent controls. (A suspected creature has menace and can't block.)"
  ]

def agencyCoroner : CardDef :=
  fromOracle [
    "Agency Coroner",
    "{4}{B}",
    "Creature — Ogre Cleric",
    "3/6",
    "{2}{B}, Sacrifice another creature: Draw a card. If the sacrificed creature was suspected, draw two cards instead."
  ]

def agencyOutfitter : CardDef :=
  fromOracle [
    "Agency Outfitter",
    "{4}{U}{U}",
    "Creature — Sphinx Detective",
    "4/3",
    "Flying",
    "When this creature enters, you may search your graveyard, hand and/or library for a card named Magnifying Glass and/or a card named Thinking Cap and put them onto the battlefield. If you search your library this way, shuffle."
  ]

def agrusKosSpiritOfJustice : CardDef :=
  fromOracle [
    "Agrus Kos, Spirit of Justice",
    "{2}{R}{W}",
    "Legendary Creature — Spirit Detective",
    "2/4",
    "Double strike, vigilance",
    "Whenever Agrus Kos enters or attacks, choose up to one target creature. If it's suspected, exile it. Otherwise, suspect it. (A suspected creature has menace and can't block.)"
  ]

def airtightAlibi : CardDef :=
  fromOracle [
    "Airtight Alibi",
    "{2}{G}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "When this Aura enters, untap enchanted creature. It gains hexproof until end of turn. If it's suspected, it's no longer suspected.",
    "Enchanted creature gets +2/+2 and can't become suspected."
  ]

def alleyAssailant : CardDef :=
  fromOracle [
    "Alley Assailant",
    "{2}{B}",
    "Creature — Vampire Rogue",
    "3/3",
    "This creature enters tapped.",
    "Disguise {4}{B}{B} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature is turned face up, target opponent loses 3 life and you gain 3 life."
  ]

def alquistProftMasterSleuth : CardDef :=
  fromOracle [
    "Alquist Proft, Master Sleuth",
    "{1}{W}{U}",
    "Legendary Creature — Human Detective",
    "3/3",
    "Vigilance",
    "When Alquist Proft enters, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "{X}{W}{U}{U}, {T}, Sacrifice a Clue: You draw X cards and gain X life."
  ]

def analyzeThePollen : CardDef :=
  fromOracle [
    "Analyze the Pollen",
    "{G}",
    "Sorcery",
    "As an additional cost to cast this spell, you may collect evidence 8. (Exile cards with total mana value 8 or greater from your graveyard.)",
    "Search your library for a basic land card. If evidence was collected, instead search your library for a creature or land card. Reveal that card, put it into your hand, then shuffle."
  ]

def anzragTheQuakeMole : CardDef :=
  fromOracle [
    "Anzrag, the Quake-Mole",
    "{2}{R}{G}",
    "Legendary Creature — Mole God",
    "8/4",
    "Whenever Anzrag becomes blocked, untap each creature you control. After this phase, there is an additional combat phase.",
    "{3}{R}{R}{G}{G}: Anzrag must be blocked each combat this turn if able."
  ]

def anzragsRampage : CardDef :=
  fromOracle [
    "Anzrag's Rampage",
    "{3}{R}{R}",
    "Sorcery",
    "Destroy all artifacts you don't control, then exile the top X cards of your library, where X is the number of artifacts that were put into graveyards from the battlefield this turn. You may put a creature card exiled this way onto the battlefield. It gains haste. Return it to your hand at the beginning of the next end step."
  ]

def archdruidsCharm : CardDef :=
  fromOracle [
    "Archdruid's Charm",
    "{G}{G}{G}",
    "Instant",
    "Choose one —",
    "• Search your library for a creature or land card and reveal it. Put it onto the battlefield tapped if it's a land card. Otherwise, put it into your hand. Then shuffle.",
    "• Put a +1/+1 counter on target creature you control. It deals damage equal to its power to target creature you don't control.",
    "• Exile target artifact or enchantment."
  ]

def assembleThePlayers : CardDef :=
  fromOracle [
    "Assemble the Players",
    "{1}{W}",
    "Enchantment",
    "You may look at the top card of your library any time.",
    "Once each turn, you may cast a creature spell with power 2 or less from the top of your library."
  ]

def audienceWithTrostani : CardDef :=
  fromOracle [
    "Audience with Trostani",
    "{2}{G}",
    "Sorcery",
    "Create a 0/1 green Plant creature token, then draw cards equal to the number of differently named creature tokens you control."
  ]

def aureliaTheLawAbove : CardDef :=
  fromOracle [
    "Aurelia, the Law Above",
    "{3}{R}{W}",
    "Legendary Creature — Angel",
    "4/4",
    "Flying, vigilance, haste",
    "Whenever a player attacks with three or more creatures, you draw a card.",
    "Whenever a player attacks with five or more creatures, Aurelia deals 3 damage to each of your opponents and you gain 3 life."
  ]

def aureliasVindicator : CardDef :=
  fromOracle [
    "Aurelia's Vindicator",
    "{2}{W}{W}",
    "Creature — Angel",
    "4/2",
    "Flying, lifelink, ward {2}",
    "Disguise {X}{3}{W}",
    "When this creature is turned face up, exile up to X other target creatures from the battlefield and/or creature cards from graveyards.",
    "When this creature leaves the battlefield, return the exiled cards to their owners' hands."
  ]

def auspiciousArrival : CardDef :=
  fromOracle [
    "Auspicious Arrival",
    "{1}{W}",
    "Instant",
    "Target creature gets +2/+2 until end of turn. Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def axebaneFerox : CardDef :=
  fromOracle [
    "Axebane Ferox",
    "{2}{G}{G}",
    "Creature — Beast",
    "4/4",
    "Deathtouch, haste",
    "Ward—Collect evidence 4. (Whenever this creature becomes the target of a spell or ability an opponent controls, counter it unless that player exiles cards with total mana value 4 or greater from their graveyard.)"
  ]

def barbedServitor : CardDef :=
  fromOracle [
    "Barbed Servitor",
    "{3}{B}",
    "Artifact Creature — Construct",
    "1/1",
    "Indestructible",
    "When this creature enters, suspect it. (It has menace and can't block.)",
    "Whenever this creature deals combat damage to a player, you draw a card and you lose 1 life.",
    "Whenever this creature is dealt damage, target opponent loses that much life."
  ]

def basilicaStalker : CardDef :=
  fromOracle [
    "Basilica Stalker",
    "{5}{B}",
    "Creature — Vampire Detective",
    "3/4",
    "Flying",
    "Whenever this creature deals combat damage to a player, you gain 1 life and surveil 1. (Look at the top card of your library. You may put it into your graveyard.)",
    "Disguise {4}{B} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def behindTheMask : CardDef :=
  fromOracle [
    "Behind the Mask",
    "{U}",
    "Instant",
    "As an additional cost to cast this spell, you may collect evidence 6. (Exile cards with total mana value 6 or greater from your graveyard.)",
    "Until end of turn, target artifact or creature becomes an artifact creature with base power and toughness 4/3. If evidence was collected, it has base power and toughness 1/1 until end of turn instead."
  ]

def benthicCriminologists : CardDef :=
  fromOracle [
    "Benthic Criminologists",
    "{4}{U}",
    "Creature — Merfolk Wizard",
    "4/5",
    "Whenever this creature enters or attacks, you may sacrifice an artifact. If you do, draw a card."
  ]

def biteDownOnCrime : CardDef :=
  fromOracle [
    "Bite Down on Crime",
    "{3}{G}",
    "Sorcery",
    "As an additional cost to cast this spell, you may collect evidence 6. This spell costs {2} less to cast if evidence was collected. (To collect evidence 6, exile cards with total mana value 6 or greater from your graveyard.)",
    "Target creature you control gets +2/+0 until end of turn. It deals damage equal to its power to target creature you don't control."
  ]

def bloodSpatterAnalysis : CardDef :=
  fromOracle [
    "Blood Spatter Analysis",
    "{B}{R}",
    "Enchantment",
    "When this enchantment enters, it deals 3 damage to target creature an opponent controls.",
    "Whenever one or more creatures die, mill a card and put a bloodstain counter on this enchantment. Then sacrifice it if it has five or more bloodstain counters on it. When you do, return target creature card from your graveyard to your hand."
  ]

def bolracClanBasher : CardDef :=
  fromOracle [
    "Bolrac-Clan Basher",
    "{4}{R}{R}",
    "Creature — Cyclops Warrior",
    "3/2",
    "Double strike, trample",
    "Disguise {3}{R}{R} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def branchOfVituGhazi : CardDef :=
  fromOracle [
    "Branch of Vitu-Ghazi",
    "Land",
    "{T}: Add {C}.",
    "Disguise {3} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this land is turned face up, add two mana of any one color. Until end of turn, you don't lose this mana as steps and phases end."
  ]

def breakOut : CardDef :=
  fromOracle [
    "Break Out",
    "{R}{G}",
    "Sorcery",
    "Look at the top six cards of your library. You may reveal a creature card from among them. If that card has mana value 2 or less, you may put it onto the battlefield and it gains haste until end of turn. If you didn't put the revealed card onto the battlefield this way, put it into your hand. Put the rest on the bottom of your library in a random order."
  ]

def bubbleSmuggler : CardDef :=
  fromOracle [
    "Bubble Smuggler",
    "{1}{U}",
    "Creature — Octopus Fish",
    "2/1",
    "Disguise {5}{U} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "As this creature is turned face up, put four +1/+1 counters on it."
  ]

def burdenOfProof : CardDef :=
  fromOracle [
    "Burden of Proof",
    "{1}{U}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "Enchanted creature gets +2/+2 as long as it's a Detective you control. Otherwise, it has base power and toughness 1/1 and can't block Detectives."
  ]

def callASurpriseWitness : CardDef :=
  fromOracle [
    "Call a Surprise Witness",
    "{1}{W}",
    "Sorcery",
    "Return target creature card with mana value 3 or less from your graveyard to the battlefield. Put a flying counter on it. It's a Spirit in addition to its other types."
  ]

def candlestick : CardDef :=
  fromOracle [
    "Candlestick",
    "{U}",
    "Artifact — Clue Equipment",
    "Equipped creature gets +1/+1 and has \"Whenever this creature attacks, surveil 2.\" (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "{2}, Sacrifice this Equipment: Draw a card.",
    "Equip {2}"
  ]

def caseFileAuditor : CardDef :=
  fromOracle [
    "Case File Auditor",
    "{2}{W}",
    "Creature — Human Detective",
    "1/4",
    "When this creature enters and whenever you solve a Case, look at the top six cards of your library. You may reveal an enchantment card from among them and put it into your hand. Put the rest on the bottom of your library in a random order.",
    "You may spend mana as though it were mana of any color to cast Case spells."
  ]

def caseOfTheBurningMasks : CardDef :=
  fromOracle [
    "Case of the Burning Masks",
    "{1}{R}{R}",
    "Enchantment — Case",
    "When this Case enters, it deals 3 damage to target creature an opponent controls.",
    "To solve — Three or more sources you controlled dealt damage this turn. (If unsolved, solve at the beginning of your end step.)",
    "Solved — Sacrifice this Case: Exile the top three cards of your library. Choose one of them. You may play that card this turn."
  ]

def caseOfTheCrimsonPulse : CardDef :=
  fromOracle [
    "Case of the Crimson Pulse",
    "{2}{R}",
    "Enchantment — Case",
    "When this Case enters, discard a card, then draw two cards.",
    "To solve — You have no cards in hand. (If unsolved, solve at the beginning of your end step.)",
    "Solved — At the beginning of your upkeep, discard your hand, then draw two cards."
  ]

def caseOfTheFilchedFalcon : CardDef :=
  fromOracle [
    "Case of the Filched Falcon",
    "{U}",
    "Enchantment — Case",
    "When this Case enters, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "To solve — You control three or more artifacts. (If unsolved, solve at the beginning of your end step.)",
    "Solved — {2}{U}, Sacrifice this Case: Put four +1/+1 counters on target noncreature artifact. It becomes a 0/0 Bird creature with flying in addition to its other types."
  ]

def caseOfTheGatewayExpress : CardDef :=
  fromOracle [
    "Case of the Gateway Express",
    "{1}{W}",
    "Enchantment — Case",
    "When this Case enters, choose target creature you don't control. Each creature you control deals 1 damage to that creature.",
    "To solve — Three or more creatures attacked this turn. (If unsolved, solve at the beginning of your end step.)",
    "Solved — Creatures you control get +1/+0."
  ]

def caseOfTheGorgonsKiss : CardDef :=
  fromOracle [
    "Case of the Gorgon's Kiss",
    "{B}",
    "Enchantment — Case",
    "When this Case enters, destroy up to one target creature that was dealt damage this turn.",
    "To solve — Three or more creature cards were put into graveyards from anywhere this turn. (If unsolved, solve at the beginning of your end step.)",
    "Solved — This Case is a 4/4 Gorgon creature with deathtouch and lifelink in addition to its other types."
  ]

def caseOfTheLockedHothouse : CardDef :=
  fromOracle [
    "Case of the Locked Hothouse",
    "{3}{G}",
    "Enchantment — Case",
    "You may play an additional land on each of your turns.",
    "To solve — You control seven or more lands. (If unsolved, solve at the beginning of your end step.)",
    "Solved — You may look at the top card of your library any time, and you may play lands and cast creature and enchantment spells from the top of your library."
  ]

def caseOfThePilferedProof : CardDef :=
  fromOracle [
    "Case of the Pilfered Proof",
    "{1}{W}",
    "Enchantment — Case",
    "Whenever a Detective you control enters or is turned face up, put a +1/+1 counter on it.",
    "To solve — You control three or more Detectives. (If unsolved, solve at the beginning of your end step.)",
    "Solved — If one or more tokens would be created under your control, those tokens plus a Clue token are created instead. (It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def caseOfTheRansackedLab : CardDef :=
  fromOracle [
    "Case of the Ransacked Lab",
    "{2}{U}",
    "Enchantment — Case",
    "Instant and sorcery spells you cast cost {1} less to cast.",
    "To solve — You've cast four or more instant and sorcery spells this turn. (If unsolved, solve at the beginning of your end step.)",
    "Solved — Whenever you cast an instant or sorcery spell, draw a card."
  ]

def caseOfTheShatteredPact : CardDef :=
  fromOracle [
    "Case of the Shattered Pact",
    "{2}",
    "Enchantment — Case",
    "When this Case enters, search your library for a basic land card, reveal it, put it into your hand, then shuffle.",
    "To solve — There are five colors among permanents you control. (If unsolved, solve at the beginning of your end step.)",
    "Solved — At the beginning of combat on your turn, target creature you control gains flying, double strike, and vigilance until end of turn."
  ]

def caseOfTheStashedSkeleton : CardDef :=
  fromOracle [
    "Case of the Stashed Skeleton",
    "{1}{B}",
    "Enchantment — Case",
    "When this Case enters, create a 2/1 black Skeleton creature token and suspect it. (It has menace and can't block.)",
    "To solve — You control no suspected Skeletons. (If unsolved, solve at the beginning of your end step.)",
    "Solved — {1}{B}, Sacrifice this Case: Search your library for a card, put it into your hand, then shuffle. Activate only as a sorcery."
  ]

def caseOfTheTrampledGarden : CardDef :=
  fromOracle [
    "Case of the Trampled Garden",
    "{2}{G}",
    "Enchantment — Case",
    "When this Case enters, distribute two +1/+1 counters among one or two target creatures you control.",
    "To solve — Creatures you control have total power 8 or greater. (If unsolved, solve at the beginning of your end step.)",
    "Solved — Whenever you attack, put a +1/+1 counter on target attacking creature. It gains trample until end of turn."
  ]

def caseOfTheUneatenFeast : CardDef :=
  fromOracle [
    "Case of the Uneaten Feast",
    "{W}",
    "Enchantment — Case",
    "Whenever a creature you control enters, you gain 1 life.",
    "To solve — You've gained 5 or more life this turn. (If unsolved, solve at the beginning of your end step.)",
    "Solved — Sacrifice this Case: Creature cards in your graveyard gain \"You may cast this card from your graveyard\" until end of turn."
  ]

def caughtRedHanded : CardDef :=
  fromOracle [
    "Caught Red-Handed",
    "{4}{R}",
    "Instant",
    "This spell can't be countered. (This includes by the ward ability.)",
    "Gain control of target creature until end of turn. Untap that creature. It gains haste until end of turn. Suspect it. (It has menace and can't block.)"
  ]

def ceaseDesist : CardDef :=
  fromOracle [
    "Cease",
    "{1}{B/G}",
    "Instant",
    "Exile up to two target cards from a single graveyard. Target player gains 2 life and draws a card.",
    "//SPLIT//",
    "Desist",
    "{4}{G/W}{G/W}",
    "Sorcery",
    "Destroy all artifacts and enchantments."
  ]

def cerebralConfiscation : CardDef :=
  fromOracle [
    "Cerebral Confiscation",
    "{2}{B}",
    "Sorcery",
    "Choose one —",
    "• Target opponent discards two cards.",
    "• Target opponent reveals their hand. You choose a nonland card from it. That player discards that card."
  ]

def chalkOutline : CardDef :=
  fromOracle [
    "Chalk Outline",
    "{3}{G}",
    "Enchantment",
    "Whenever one or more creature cards leave your graveyard, create a 2/2 white and blue Detective creature token, then investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def clandestineMeddler : CardDef :=
  fromOracle [
    "Clandestine Meddler",
    "{2}{B}",
    "Creature — Vampire Rogue",
    "3/2",
    "When this creature enters, suspect up to one other target creature you control. (A suspected creature has menace and can't block.)",
    "Whenever one or more suspected creatures you control attack, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def coercedToKill : CardDef :=
  fromOracle [
    "Coerced to Kill",
    "{3}{U}{B}",
    "Enchantment — Aura",
    "Enchant creature",
    "You control enchanted creature.",
    "Enchanted creature has base power and toughness 1/1, has deathtouch, and is an Assassin in addition to its other types."
  ]

def coldCaseCracker : CardDef :=
  fromOracle [
    "Cold Case Cracker",
    "{3}{U}",
    "Creature — Spirit Detective",
    "3/3",
    "Flying",
    "When this creature dies, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def commercialDistrict : CardDef :=
  fromOracle [
    "Commercial District",
    "Land — Mountain Forest",
    "({T}: Add {R} or {G}.)",
    "This land enters tapped.",
    "When this land enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def concealedWeapon : CardDef :=
  fromOracle [
    "Concealed Weapon",
    "{1}{R}",
    "Artifact — Equipment",
    "Equipped creature gets +3/+0.",
    "Disguise {2}{R} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this Equipment is turned face up, attach it to target creature you control.",
    "Equip {1}{R}"
  ]

def connectingTheDots : CardDef :=
  fromOracle [
    "Connecting the Dots",
    "{1}{R}",
    "Enchantment",
    "Whenever a creature you control attacks, exile the top card of your library face down. (You can't look at it.)",
    "{1}{R}, Discard your hand, Sacrifice this enchantment: Put all cards exiled with this enchantment into their owners' hands."
  ]

def conspiracyUnraveler : CardDef :=
  fromOracle [
    "Conspiracy Unraveler",
    "{5}{U}{U}",
    "Creature — Sphinx Detective",
    "6/6",
    "Flying",
    "You may collect evidence 10 rather than pay the mana cost for spells you cast. (To collect evidence 10, exile cards with total mana value 10 or greater from your graveyard.)"
  ]

def convenientTarget : CardDef :=
  fromOracle [
    "Convenient Target",
    "{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, suspect enchanted creature. (It has menace and can't block.)",
    "Enchanted creature gets +1/+1.",
    "{2}{R}: Return this card from your graveyard to your hand."
  ]

def corneredCrook : CardDef :=
  fromOracle [
    "Cornered Crook",
    "{4}{R}",
    "Creature — Lizard Warrior",
    "5/4",
    "When this creature enters, you may sacrifice an artifact. When you do, this creature deals 3 damage to any target."
  ]

def covetedFalcon : CardDef :=
  fromOracle [
    "Coveted Falcon",
    "{1}{U}{U}",
    "Artifact Creature — Bird",
    "1/4",
    "Flying",
    "Whenever this creature attacks, gain control of target permanent you own but don't control.",
    "Disguise {1}{U}",
    "When this creature is turned face up, target opponent gains control of any number of target permanents you control. Draw a card for each one they gained control of this way."
  ]

def crimeNovelist : CardDef :=
  fromOracle [
    "Crime Novelist",
    "{2}{R}",
    "Creature — Goblin Bard",
    "1/3",
    "Whenever you sacrifice an artifact, put a +1/+1 counter on this creature and add {R}."
  ]

def crimestopperSprite : CardDef :=
  fromOracle [
    "Crimestopper Sprite",
    "{2}{U}",
    "Creature — Faerie Detective",
    "2/2",
    "As an additional cost to cast this spell, you may collect evidence 6. (Exile cards with total mana value 6 or greater from your graveyard.)",
    "Flying",
    "When this creature enters, tap target creature. If evidence was collected, put a stun counter on it. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def crowdControlWarden : CardDef :=
  fromOracle [
    "Crowd-Control Warden",
    "{3}{G}{W}",
    "Creature — Centaur Soldier",
    "4/4",
    "As this creature enters or is turned face up, put X +1/+1 counters on it, where X is the number of other creatures you control.",
    "Disguise {3}{G/W}{G/W} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def cryptex : CardDef :=
  fromOracle [
    "Cryptex",
    "{2}",
    "Artifact",
    "{T}, Collect evidence 3: Add one mana of any color. Put an unlock counter on this artifact. (To collect evidence 3, exile cards with total mana value 3 or greater from your graveyard.)",
    "Sacrifice this artifact: Surveil 3, then draw three cards. Activate only if this artifact has five or more unlock counters on it."
  ]

def crypticCoat : CardDef :=
  fromOracle [
    "Cryptic Coat",
    "{2}{U}",
    "Artifact — Equipment",
    "When this Equipment enters, cloak the top card of your library, then attach this Equipment to it. (To cloak a card, put it onto the battlefield face down as a 2/2 creature with ward {2}. Turn it face up any time for its mana cost if it's a creature card.)",
    "Equipped creature gets +1/+0 and can't be blocked.",
    "{1}{U}: Return this Equipment to its owner's hand."
  ]

def culvertAmbusher : CardDef :=
  fromOracle [
    "Culvert Ambusher",
    "{3}{G}{G}",
    "Creature — Wurm Horror",
    "4/5",
    "When this creature enters or is turned face up, target creature blocks this turn if able.",
    "Disguise {4}{G} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def curiousCadaver : CardDef :=
  fromOracle [
    "Curious Cadaver",
    "{2}{U}{B}",
    "Creature — Zombie Detective",
    "3/1",
    "Flying",
    "When you sacrifice a Clue, return this card from your graveyard to your hand."
  ]

def curiousInquiry : CardDef :=
  fromOracle [
    "Curious Inquiry",
    "{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1 and has \"Whenever this creature deals combat damage to a player, investigate.\" (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def deadlyComplication : CardDef :=
  fromOracle [
    "Deadly Complication",
    "{1}{B}{R}",
    "Sorcery",
    "Choose one or both —",
    "• Destroy target creature.",
    "• Put a +1/+1 counter on target suspected creature you control. You may have it become no longer suspected."
  ]

def deadlyCoverUp : CardDef :=
  fromOracle [
    "Deadly Cover-Up",
    "{3}{B}{B}",
    "Sorcery",
    "As an additional cost to cast this spell, you may collect evidence 6.",
    "Destroy all creatures. If evidence was collected, exile a card from an opponent's graveyard. Then search its owner's graveyard, hand, and library for any number of cards with that name and exile them. That player shuffles, then draws a card for each card exiled from their hand this way."
  ]

def defenestratedPhantom : CardDef :=
  fromOracle [
    "Defenestrated Phantom",
    "{4}{W}{W}",
    "Creature — Spirit",
    "4/3",
    "Flying",
    "Disguise {4}{W} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def delneyStreetwiseLookout : CardDef :=
  fromOracle [
    "Delney, Streetwise Lookout",
    "{2}{W}",
    "Legendary Creature — Human Scout",
    "2/2",
    "Creatures you control with power 2 or less can't be blocked by creatures with power 3 or greater.",
    "If a triggered ability of a creature you control with power 2 or less triggers, that ability triggers an additional time."
  ]

def demandAnswers : CardDef :=
  fromOracle [
    "Demand Answers",
    "{1}{R}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice an artifact or discard a card.",
    "Draw two cards."
  ]

def detectivesSatchel : CardDef :=
  fromOracle [
    "Detective's Satchel",
    "{2}{U}{R}",
    "Artifact",
    "When this artifact enters, investigate twice. (To investigate, create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "{T}: Create a 1/1 colorless Thopter artifact creature token with flying. Activate only if you've sacrificed an artifact this turn."
  ]

def dogWalker : CardDef :=
  fromOracle [
    "Dog Walker",
    "{R}{W}",
    "Creature — Human Citizen",
    "3/1",
    "Vigilance",
    "Disguise {R/W}{R/W} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature is turned face up, create two tapped 1/1 white Dog creature tokens."
  ]

def doorkeeperThrull : CardDef :=
  fromOracle [
    "Doorkeeper Thrull",
    "{1}{W}",
    "Creature — Thrull",
    "1/2",
    "Flash",
    "Flying",
    "Artifacts and creatures entering don't cause abilities to trigger."
  ]

def doppelgang : CardDef :=
  fromOracle [
    "Doppelgang",
    "{X}{X}{X}{G}{U}",
    "Sorcery",
    "For each of X target permanents, create X tokens that are copies of that permanent."
  ]

def dragTheCanal : CardDef :=
  fromOracle [
    "Drag the Canal",
    "{U}{B}",
    "Instant",
    "Create a 2/2 white and blue Detective creature token. If a creature died this turn, you gain 2 life, surveil 2, then investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def dramaticAccusation : CardDef :=
  fromOracle [
    "Dramatic Accusation",
    "{2}{U}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, tap enchanted creature.",
    "Enchanted creature doesn't untap during its controller's untap step.",
    "{U}{U}: Shuffle enchanted creature into its owner's library."
  ]

def dueDiligence : CardDef :=
  fromOracle [
    "Due Diligence",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "When this Aura enters, target creature you control other than enchanted creature gets +2/+2 and gains vigilance until end of turn.",
    "Enchanted creature gets +2/+2 and has vigilance."
  ]

def elegantParlor : CardDef :=
  fromOracle [
    "Elegant Parlor",
    "Land — Mountain Plains",
    "({T}: Add {R} or {W}.)",
    "This land enters tapped.",
    "When this land enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def eliminateTheImpossible : CardDef :=
  fromOracle [
    "Eliminate the Impossible",
    "{1}{U}",
    "Instant",
    "Investigate. Creatures your opponents control get -2/-0 until end of turn. If any of them are suspected, they're no longer suspected. (To investigate, create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def essenceOfAntiquity : CardDef :=
  fromOracle [
    "Essence of Antiquity",
    "{3}{W}{W}",
    "Artifact Creature — Golem",
    "1/10",
    "Disguise {2}{W} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature is turned face up, creatures you control gain hexproof until end of turn. Untap them."
  ]

def etrataDeadlyFugitive : CardDef :=
  fromOracle [
    "Etrata, Deadly Fugitive",
    "{1}{U}{B}",
    "Legendary Creature — Vampire Assassin",
    "1/4",
    "Deathtouch",
    "Face-down creatures you control have \"{2}{U}{B}: Turn this creature face up. If you can't, exile it, then you may cast the exiled card without paying its mana cost.\"",
    "Whenever an Assassin you control deals combat damage to an opponent, cloak the top card of that player's library."
  ]

def evidenceExaminer : CardDef :=
  fromOracle [
    "Evidence Examiner",
    "{G}{U}",
    "Creature — Merfolk Detective",
    "2/2",
    "At the beginning of combat on your turn, you may collect evidence 4. (Exile cards with total mana value 4 or greater from your graveyard.)",
    "Whenever you collect evidence, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def exitSpecialist : CardDef :=
  fromOracle [
    "Exit Specialist",
    "{1}{U}",
    "Creature — Human Detective",
    "2/1",
    "This creature can't be blocked by creatures with power 3 or greater.",
    "Disguise {1}{U} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature is turned face up, return another target creature to its owner's hand."
  ]

def expeditedInheritance : CardDef :=
  fromOracle [
    "Expedited Inheritance",
    "{R}{R}",
    "Enchantment",
    "Whenever a creature is dealt damage, its controller may exile that many cards from the top of their library. They may play those cards until the end of their next turn."
  ]

def exposeTheCulprit : CardDef :=
  fromOracle [
    "Expose the Culprit",
    "{1}{R}",
    "Instant",
    "Choose one or both —",
    "• Turn target face-down creature face up.",
    "• Exile any number of face-up creatures you control with disguise in a face-down pile, shuffle that pile, then cloak them. (To cloak a card, put it onto the battlefield face down as a 2/2 creature with ward {2}. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def extractAConfession : CardDef :=
  fromOracle [
    "Extract a Confession",
    "{1}{B}",
    "Sorcery",
    "As an additional cost to cast this spell, you may collect evidence 6. (Exile cards with total mana value 6 or greater from your graveyard.)",
    "Each opponent sacrifices a creature of their choice. If evidence was collected, instead each opponent sacrifices a creature with the greatest power among creatures they control."
  ]

def ezrimAgencyChief : CardDef :=
  fromOracle [
    "Ezrim, Agency Chief",
    "{1}{W}{W}{U}{U}",
    "Legendary Creature — Archon Detective",
    "5/5",
    "Flying",
    "When Ezrim enters, investigate twice. (To investigate, create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "{1}, Sacrifice an artifact: Ezrim gains your choice of vigilance, lifelink, or hexproof until end of turn."
  ]

def faeFlight : CardDef :=
  fromOracle [
    "Fae Flight",
    "{1}{U}",
    "Enchantment — Aura",
    "Flash",
    "Enchant creature",
    "When this Aura enters, enchanted creature gains hexproof until end of turn.",
    "Enchanted creature gets +1/+0 and has flying."
  ]

def faerieSnoop : CardDef :=
  fromOracle [
    "Faerie Snoop",
    "{1}{U}{B}",
    "Creature — Faerie Detective",
    "1/4",
    "Flying",
    "Disguise {1}{U/B}{U/B} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature is turned face up, look at the top two cards of your library. Put one into your hand and the other into your graveyard."
  ]

def fanaticalStrength : CardDef :=
  fromOracle [
    "Fanatical Strength",
    "{1}{G}",
    "Instant",
    "Target creature gets +3/+3 and gains trample until end of turn."
  ]

def feloniousRage : CardDef :=
  fromOracle [
    "Felonious Rage",
    "{R}",
    "Instant",
    "Target creature you control gets +2/+0 and gains haste until end of turn. When that creature dies this turn, create a 2/2 white and blue Detective creature token."
  ]

def festerleech : CardDef :=
  fromOracle [
    "Festerleech",
    "{B}",
    "Creature — Zombie Leech",
    "1/1",
    "Whenever this creature deals combat damage to a player, you mill two cards.",
    "{1}{B}: This creature gets +2/+2 until end of turn. Activate only once each turn."
  ]

def flotsamJetsam : CardDef :=
  fromOracle [
    "Flotsam",
    "{1}{G/U}",
    "Instant",
    "Mill three cards. Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "//SPLIT//",
    "Jetsam",
    "{4}{U/B}{U/B}",
    "Sorcery",
    "Each opponent mills three cards, then you may cast a spell from each opponent's graveyard without paying its mana cost. If a spell cast this way would be put into a graveyard, exile it instead."
  ]

def flourishingBloomKin : CardDef :=
  fromOracle [
    "Flourishing Bloom-Kin",
    "{1}{G}",
    "Creature — Plant Elemental",
    "0/0",
    "This creature gets +1/+1 for each Forest you control.",
    "Disguise {4}{G}",
    "When this creature is turned face up, search your library for up to two Forest cards and reveal them. Put one of them onto the battlefield tapped and the other into your hand, then shuffle."
  ]

def forensicGadgeteer : CardDef :=
  fromOracle [
    "Forensic Gadgeteer",
    "{2}{U}",
    "Creature — Vedalken Artificer Detective",
    "2/3",
    "Whenever you cast an artifact spell, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Activated abilities of artifacts you control cost {1} less to activate. This effect can't reduce the mana in that cost to less than one mana."
  ]

def forensicResearcher : CardDef :=
  fromOracle [
    "Forensic Researcher",
    "{2}{U}",
    "Creature — Merfolk Detective",
    "1/3",
    "{T}: Untap another target permanent you control.",
    "{T}, Collect evidence 3: Tap target creature you don't control. (To collect evidence 3, exile cards with total mana value 3 or greater from your graveyard.)"
  ]

def forumFamiliar : CardDef :=
  fromOracle [
    "Forum Familiar",
    "{W}",
    "Creature — Cat",
    "1/1",
    "Disguise {1}{W} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature is turned face up, return another target permanent you control to its owner's hand and put a +1/+1 counter on this creature."
  ]

def franticScapegoat : CardDef :=
  fromOracle [
    "Frantic Scapegoat",
    "{R}",
    "Creature — Goat",
    "1/1",
    "Haste",
    "When this creature enters, suspect it. (It has menace and can't block.)",
    "Whenever one or more other creatures you control enter, if this creature is suspected, you may suspect one of the other creatures. If you do, this creature is no longer suspected."
  ]

def fugitiveCodebreaker : CardDef :=
  fromOracle [
    "Fugitive Codebreaker",
    "{1}{R}",
    "Creature — Goblin Rogue",
    "2/1",
    "Prowess, haste",
    "Disguise {5}{R}. This cost is reduced by {1} for each instant and sorcery card in your graveyard. (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature is turned face up, discard your hand, then draw three cards."
  ]

def furtiveCourier : CardDef :=
  fromOracle [
    "Furtive Courier",
    "{2}{U}",
    "Creature — Merfolk Advisor",
    "3/2",
    "This creature can't be blocked as long as you've sacrificed an artifact this turn.",
    "Whenever this creature attacks, draw a card, then discard a card."
  ]

def fussBother : CardDef :=
  fromOracle [
    "Fuss",
    "{2}{R/W}",
    "Instant",
    "Put a +1/+1 counter on each attacking creature you control.",
    "//SPLIT//",
    "Bother",
    "{4}{W/U}{W/U}",
    "Sorcery",
    "Create three 1/1 colorless Thopter artifact creature tokens with flying. Surveil 2."
  ]

def gadgetTechnician : CardDef :=
  fromOracle [
    "Gadget Technician",
    "{2}{U}{R}",
    "Creature — Goblin Artificer",
    "3/2",
    "When this creature enters or is turned face up, create a 1/1 colorless Thopter artifact creature token with flying.",
    "Disguise {U/R}{U/R} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def galvanize : CardDef :=
  fromOracle [
    "Galvanize",
    "{1}{R}",
    "Instant",
    "Galvanize deals 3 damage to target creature. If you've drawn two or more cards this turn, Galvanize deals 5 damage to that creature instead."
  ]

def gearbaneOrangutan : CardDef :=
  fromOracle [
    "Gearbane Orangutan",
    "{2}{R}",
    "Creature — Ape",
    "2/2",
    "Reach",
    "When this creature enters, choose one —",
    "• Destroy up to one target artifact.",
    "• Sacrifice an artifact. If you do, put two +1/+1 counters on this creature."
  ]

def getALegUp : CardDef :=
  fromOracle [
    "Get a Leg Up",
    "{G}",
    "Instant",
    "Until end of turn, target creature gets +1/+1 for each creature you control and gains reach."
  ]

def gleamingGeardrake : CardDef :=
  fromOracle [
    "Gleaming Geardrake",
    "{U}{R}",
    "Artifact Creature — Drake",
    "1/1",
    "Flying",
    "When this creature enters, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Whenever you sacrifice an artifact, put a +1/+1 counter on this creature."
  ]

def glintWeaver : CardDef :=
  fromOracle [
    "Glint Weaver",
    "{5}{G}{G}",
    "Creature — Spider",
    "3/3",
    "Reach",
    "When this creature enters, distribute three +1/+1 counters among one, two, or three target creatures, then you gain life equal to the greatest toughness among creatures you control."
  ]

def goblinMaskmaker : CardDef :=
  fromOracle [
    "Goblin Maskmaker",
    "{R}",
    "Creature — Goblin Citizen",
    "1/2",
    "Whenever this creature attacks, face-down spells you cast this turn cost {1} less to cast."
  ]

def graniteWitness : CardDef :=
  fromOracle [
    "Granite Witness",
    "{2}{W}{U}",
    "Artifact Creature — Gargoyle Detective",
    "3/2",
    "Flying, vigilance",
    "Disguise {W/U}{W/U} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature is turned face up, you may tap or untap target creature."
  ]

def gravestoneStrider : CardDef :=
  fromOracle [
    "Gravestone Strider",
    "{2}",
    "Artifact Creature — Golem",
    "1/3",
    "{1}: Add one mana of any color. Activate only once each turn.",
    "{2}, Exile this card from your graveyard: Exile target card from a graveyard."
  ]

def greenbeltRadical : CardDef :=
  fromOracle [
    "Greenbelt Radical",
    "{3}{G}",
    "Creature — Centaur Citizen",
    "4/4",
    "Disguise {5}{G}{G} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature is turned face up, put a +1/+1 counter on each creature you control. Creatures you control gain trample until end of turn."
  ]

def griffnautTracker : CardDef :=
  fromOracle [
    "Griffnaut Tracker",
    "{3}{W}",
    "Creature — Human Detective",
    "3/2",
    "Flying",
    "When this creature enters, exile up to two target cards from a single graveyard."
  ]

def haazdaVigilante : CardDef :=
  fromOracle [
    "Haazda Vigilante",
    "{4}{W}",
    "Creature — Giant Soldier",
    "4/4",
    "Whenever this creature enters or attacks, put a +1/+1 counter on target creature you control with power 2 or less."
  ]

def hardHittingQuestion : CardDef :=
  fromOracle [
    "Hard-Hitting Question",
    "{G}",
    "Sorcery",
    "Target creature you control deals damage equal to its power to target creature or planeswalker you don't control."
  ]

def harriedDronesmith : CardDef :=
  fromOracle [
    "Harried Dronesmith",
    "{3}{R}",
    "Creature — Human Artificer",
    "2/3",
    "At the beginning of combat on your turn, create a 1/1 colorless Thopter artifact creature token with flying. It gains haste until end of turn. Sacrifice it at the beginning of your next end step."
  ]

def hedgeMaze : CardDef :=
  fromOracle [
    "Hedge Maze",
    "Land — Forest Island",
    "({T}: Add {G} or {U}.)",
    "This land enters tapped.",
    "When this land enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def hedgeWhisperer : CardDef :=
  fromOracle [
    "Hedge Whisperer",
    "{G}",
    "Creature — Elf Druid Detective",
    "0/3",
    "You may choose not to untap this creature during your untap step.",
    "{3}{G}, {T}, Collect evidence 4: Target land you control becomes a 5/5 green Plant Boar creature with haste for as long as this creature remains tapped. It's still a land. Activate only as a sorcery. (To collect evidence 4, exile cards with total mana value 4 or greater from your graveyard.)"
  ]

def hideInPlainSight : CardDef :=
  fromOracle [
    "Hide in Plain Sight",
    "{3}{G}",
    "Sorcery",
    "Look at the top five cards of your library, cloak two of them, and put the rest on the bottom of your library in a random order. (To cloak a card, put it onto the battlefield face down as a 2/2 creature with ward {2}. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def homicideInvestigator : CardDef :=
  fromOracle [
    "Homicide Investigator",
    "{1}{B}",
    "Creature — Human Detective",
    "2/2",
    "Whenever one or more nontoken creatures you control die, investigate. This ability triggers only once each turn. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def hotshotInvestigators : CardDef :=
  fromOracle [
    "Hotshot Investigators",
    "{5}{U}",
    "Creature — Vedalken Detective",
    "4/4",
    "When this creature enters, return up to one other target creature to its owner's hand. If you controlled it, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def huntedBonebrute : CardDef :=
  fromOracle [
    "Hunted Bonebrute",
    "{2}{B}",
    "Creature — Skeleton Beast",
    "6/2",
    "Menace",
    "When this creature enters, target opponent creates two 1/1 white Dog creature tokens.",
    "When this creature dies, each opponent loses 3 life.",
    "Disguise {1}{B}"
  ]

def hustleBustle : CardDef :=
  fromOracle [
    "Hustle",
    "{U/R}",
    "Instant",
    "Target creature attacks or blocks this turn if able.",
    "//SPLIT//",
    "Bustle",
    "{4}{R/G}{R/G}",
    "Sorcery",
    "Creatures you control get +2/+2 and gain trample until end of turn. You may turn a creature you control face up."
  ]

def illTimedExplosion : CardDef :=
  fromOracle [
    "Ill-Timed Explosion",
    "{2}{U}{R}",
    "Sorcery",
    "Draw two cards. Then you may discard two cards. When you do, Ill-Timed Explosion deals X damage to each creature, where X is the greatest mana value among cards discarded this way."
  ]

def illicitMasquerade : CardDef :=
  fromOracle [
    "Illicit Masquerade",
    "{3}{B}",
    "Enchantment",
    "Flash",
    "When this enchantment enters, put an impostor counter on each creature you control.",
    "Whenever a creature you control with an impostor counter on it dies, exile it. Return up to one other target creature card from your graveyard to the battlefield."
  ]

def incineratorOfTheGuilty : CardDef :=
  fromOracle [
    "Incinerator of the Guilty",
    "{4}{R}{R}",
    "Creature — Dragon",
    "6/6",
    "Flying, trample",
    "Whenever this creature deals combat damage to a player, you may collect evidence X. When you do, this creature deals X damage to each creature and planeswalker that player controls. (To collect evidence X, exile cards with total mana value X or greater from your graveyard.)"
  ]

def innocentBystander : CardDef :=
  fromOracle [
    "Innocent Bystander",
    "{1}{R}",
    "Creature — Goblin Citizen",
    "2/1",
    "Whenever this creature is dealt 3 or more damage, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def insideSource : CardDef :=
  fromOracle [
    "Inside Source",
    "{2}{W}",
    "Creature — Human Citizen",
    "1/1",
    "When this creature enters, create a 2/2 white and blue Detective creature token.",
    "{3}, {T}: Target Detective you control gets +2/+0 and gains vigilance until end of turn. Activate only as a sorcery."
  ]

def insidiousRoots : CardDef :=
  fromOracle [
    "Insidious Roots",
    "{B}{G}",
    "Enchantment",
    "Creature tokens you control have \"{T}: Add one mana of any color.\"",
    "Whenever one or more creature cards leave your graveyard, create a 0/1 green Plant creature token, then put a +1/+1 counter on each Plant you control."
  ]

def intrudeOnTheMind : CardDef :=
  fromOracle [
    "Intrude on the Mind",
    "{3}{U}{U}",
    "Instant",
    "Reveal the top five cards of your library and separate them into two piles. An opponent chooses one of those piles. Put that pile into your hand and the other into your graveyard. Create a 0/0 colorless Thopter artifact creature token with flying, then put a +1/+1 counter on it for each card put into your graveyard this way."
  ]

def itDoesntAddUp : CardDef :=
  fromOracle [
    "It Doesn't Add Up",
    "{3}{B}{B}",
    "Instant",
    "Return target creature card from your graveyard to the battlefield. Suspect it. (It has menace and can't block.)"
  ]

def izoniCenterOfTheWeb : CardDef :=
  fromOracle [
    "Izoni, Center of the Web",
    "{4}{B}{G}",
    "Legendary Creature — Elf Detective",
    "5/4",
    "Menace",
    "Whenever Izoni enters or attacks, you may collect evidence 4. If you do, create two 2/1 black and green Spider creature tokens with reach and menace.",
    "Sacrifice four tokens: Surveil 2, then draw two cards. You gain 2 life."
  ]

def jadedAnalyst : CardDef :=
  fromOracle [
    "Jaded Analyst",
    "{1}{U}",
    "Creature — Human Detective",
    "3/2",
    "Defender",
    "Whenever you draw your second card each turn, this creature loses defender and gains vigilance until end of turn."
  ]

def judithCarnageConnoisseur : CardDef :=
  fromOracle [
    "Judith, Carnage Connoisseur",
    "{3}{B}{R}",
    "Legendary Creature — Human Shaman",
    "3/4",
    "Whenever you cast an instant or sorcery spell, choose one —",
    "• That spell gains deathtouch and lifelink.",
    "• Create a 2/2 red Imp creature token with \"When this token dies, it deals 2 damage to each opponent.\""
  ]

def karlovWatchdog : CardDef :=
  fromOracle [
    "Karlov Watchdog",
    "{3}{W}",
    "Creature — Dog",
    "3/2",
    "Vigilance",
    "Permanents your opponents control can't be turned face up during your turn.",
    "Whenever you attack with three or more creatures, creatures you control get +1/+1 until end of turn."
  ]

def kayaSpiritsJustice : CardDef :=
  fromOracle [
    "Kaya, Spirits' Justice",
    "{2}{W}{B}",
    "Legendary Planeswalker — Kaya",
    "Loyalty: 3",
    "Whenever one or more creatures you control and/or creature cards in your graveyard are put into exile, you may choose a creature card from among them. Until end of turn, target token you control becomes a copy of it, except it has flying.",
    "+2: Surveil 2, then exile a card from a graveyard.",
    "+1: Create a 1/1 white and black Spirit creature token with flying.",
    "−2: Exile target creature you control. For each other player, exile up to one target creature that player controls."
  ]

def kellanInquisitiveProdigy : CardDef :=
  fromOracle [
    "Kellan, Inquisitive Prodigy",
    "{2}{G}{U}",
    "Legendary Creature — Human Faerie Detective",
    "3/4",
    "Flying, vigilance",
    "Whenever Kellan attacks, destroy up to one target artifact. If you controlled that permanent, draw a card.",
    "//ADV//",
    "Tail the Suspect",
    "{G}{U}",
    "Sorcery — Adventure",
    "Investigate. You may play an additional land this turn. (Then exile this card. You may cast the creature later from exile.)"
  ]

def knife : CardDef :=
  fromOracle [
    "Knife",
    "{R}",
    "Artifact — Clue Equipment",
    "During your turn, equipped creature gets +1/+0 and has first strike.",
    "{2}, Sacrifice this Equipment: Draw a card.",
    "Equip {2}"
  ]

def kraulWhipcracker : CardDef :=
  fromOracle [
    "Kraul Whipcracker",
    "{B}{G}",
    "Creature — Insect Assassin",
    "3/2",
    "Reach",
    "When this creature enters, destroy target token an opponent controls."
  ]

def krenkoBaronOfTinStreet : CardDef :=
  fromOracle [
    "Krenko, Baron of Tin Street",
    "{2}{R}",
    "Legendary Creature — Goblin",
    "3/3",
    "Haste",
    "{T}, Sacrifice an artifact: Put a +1/+1 counter on each Goblin you control.",
    "Whenever an artifact is put into a graveyard from the battlefield, you may pay {R}. If you do, create a 1/1 red Goblin creature token. It gains haste until end of turn."
  ]

def krenkosBuzzcrusher : CardDef :=
  fromOracle [
    "Krenko's Buzzcrusher",
    "{2}{R}{R}",
    "Artifact Creature — Insect Thopter",
    "4/4",
    "Flying, trample",
    "When this creature enters, for each player, destroy up to one nonbasic land that player controls. For each land destroyed this way, its controller may search their library for a basic land card, put it onto the battlefield tapped, then shuffle."
  ]

def krovodHaunch : CardDef :=
  fromOracle [
    "Krovod Haunch",
    "{W}",
    "Artifact — Food Equipment",
    "Equipped creature gets +2/+0.",
    "{2}, {T}, Sacrifice this Equipment: You gain 3 life.",
    "When this Equipment is put into a graveyard from the battlefield, you may pay {1}{W}. If you do, create two 1/1 white Dog creature tokens.",
    "Equip {2}"
  ]

def kyloxVisionaryInventor : CardDef :=
  fromOracle [
    "Kylox, Visionary Inventor",
    "{5}{U}{R}",
    "Legendary Creature — Lizard Artificer",
    "4/4",
    "Menace, ward {2}, haste",
    "Whenever Kylox attacks, sacrifice any number of other creatures, then exile the top X cards of your library, where X is their total power. You may cast any number of instant and/or sorcery spells from among the exiled cards without paying their mana costs."
  ]

def kyloxsVoltstrider : CardDef :=
  fromOracle [
    "Kylox's Voltstrider",
    "{1}{U}{R}",
    "Artifact — Vehicle",
    "4/4",
    "Collect evidence 6: This Vehicle becomes an artifact creature until end of turn.",
    "Whenever this Vehicle attacks, you may cast an instant or sorcery spell from among cards exiled with it. If that spell would be put into a graveyard, put it on the bottom of its owner's library instead.",
    "Crew 2"
  ]

def lamplightPhoenix : CardDef :=
  fromOracle [
    "Lamplight Phoenix",
    "{1}{R}{R}",
    "Creature — Phoenix",
    "3/3",
    "Flying",
    "When this creature dies, you may exile it and collect evidence 4. If you do, return this card to the battlefield tapped. (To collect evidence 4, exile cards with total mana value 4 or greater from your graveyard.)"
  ]

def lazavWearerOfFaces : CardDef :=
  fromOracle [
    "Lazav, Wearer of Faces",
    "{U}{B}",
    "Legendary Creature — Shapeshifter Detective",
    "2/3",
    "Whenever Lazav attacks, exile target card from a graveyard, then investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Whenever you sacrifice a Clue, you may have Lazav become a copy of a creature card exiled with it until end of turn."
  ]

def leadPipe : CardDef :=
  fromOracle [
    "Lead Pipe",
    "{B}",
    "Artifact — Clue Equipment",
    "Equipped creature gets +2/+0.",
    "Whenever equipped creature dies, each opponent loses 1 life.",
    "{2}, Sacrifice this Equipment: Draw a card.",
    "Equip {2}"
  ]

def leeringOnlooker : CardDef :=
  fromOracle [
    "Leering Onlooker",
    "{1}{B}",
    "Creature — Vampire",
    "1/3",
    "Flying",
    "{2}{B}{B}, Exile this card from your graveyard: Create two tapped 1/1 black Bat creature tokens with flying."
  ]

def leylineOfTheGuildpact : CardDef :=
  fromOracle [
    "Leyline of the Guildpact",
    "{G/W}{G/U}{B/G}{R/G}",
    "Enchantment",
    "If this card is in your opening hand, you may begin the game with it on the battlefield.",
    "Each nonland permanent you control is all colors.",
    "Lands you control are every basic land type in addition to their other types."
  ]

def lightningHelix : CardDef :=
  fromOracle [
    "Lightning Helix",
    "{R}{W}",
    "Instant",
    "Lightning Helix deals 3 damage to any target and you gain 3 life."
  ]

def livingConundrum : CardDef :=
  fromOracle [
    "Living Conundrum",
    "{4}{U}",
    "Creature — Elemental",
    "2/5",
    "Hexproof",
    "If you would draw a card while your library has no cards in it, skip that draw instead.",
    "As long as there are no cards in your library, this creature has base power and toughness 10/10 and has flying and vigilance."
  ]

def longGoodbye : CardDef :=
  fromOracle [
    "Long Goodbye",
    "{1}{B}",
    "Instant",
    "This spell can't be countered. (This includes by the ward ability.)",
    "Destroy target creature or planeswalker with mana value 3 or less."
  ]

def lostInTheMaze : CardDef :=
  fromOracle [
    "Lost in the Maze",
    "{X}{U}{U}",
    "Enchantment",
    "Flash",
    "When this enchantment enters, tap X target creatures. Put a stun counter on each of those creatures you don't control. (If a permanent with a stun counter would become untapped, remove one from it instead.)",
    "Tapped creatures you control have hexproof."
  ]

def loxodonEavesdropper : CardDef :=
  fromOracle [
    "Loxodon Eavesdropper",
    "{3}{G}",
    "Creature — Elephant Detective",
    "3/3",
    "When this creature enters, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Whenever you draw your second card each turn, this creature gets +1/+1 and gains vigilance until end of turn."
  ]

def lumberingLaundry : CardDef :=
  fromOracle [
    "Lumbering Laundry",
    "{5}",
    "Artifact Creature — Golem",
    "4/5",
    "{2}: Until end of turn, you may look at face-down creatures you don't control any time.",
    "Disguise {5} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def lushPortico : CardDef :=
  fromOracle [
    "Lush Portico",
    "Land — Forest Plains",
    "({T}: Add {G} or {W}.)",
    "This land enters tapped.",
    "When this land enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def macabreReconstruction : CardDef :=
  fromOracle [
    "Macabre Reconstruction",
    "{3}{B}",
    "Sorcery",
    "This spell costs {2} less to cast if a creature card was put into your graveyard from anywhere this turn.",
    "Return up to two target creature cards from your graveyard to your hand."
  ]

def magneticSnuffler : CardDef :=
  fromOracle [
    "Magnetic Snuffler",
    "{5}",
    "Artifact Creature — Construct",
    "4/4",
    "When this creature enters, return target Equipment card from your graveyard to the battlefield attached to this creature.",
    "Whenever you sacrifice an artifact, put a +1/+1 counter on this creature."
  ]

def magnifyingGlass : CardDef :=
  fromOracle [
    "Magnifying Glass",
    "{3}",
    "Artifact",
    "{T}: Add {C}.",
    "{4}, {T}: Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def makeshiftBinding : CardDef :=
  fromOracle [
    "Makeshift Binding",
    "{2}{W}",
    "Enchantment",
    "When this enchantment enters, exile target creature an opponent controls until this enchantment leaves the battlefield. You gain 2 life."
  ]

def marketwatchPhantom : CardDef :=
  fromOracle [
    "Marketwatch Phantom",
    "{1}{W}",
    "Creature — Spirit Detective",
    "2/2",
    "Whenever another creature you control with power 2 or less enters, this creature gains flying until end of turn."
  ]

def meddlingYouths : CardDef :=
  fromOracle [
    "Meddling Youths",
    "{3}{R}{W}",
    "Creature — Human Detective",
    "4/5",
    "Haste",
    "Whenever you attack with three or more creatures, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def melekReforgedResearcher : CardDef :=
  fromOracle [
    "Melek, Reforged Researcher",
    "{3}{U}{R}",
    "Legendary Creature — Weird Detective",
    "*/*",
    "Melek's power and toughness are each equal to twice the number of instant and sorcery cards in your graveyard.",
    "The first instant or sorcery spell you cast each turn costs {3} less to cast."
  ]

def meticulousArchive : CardDef :=
  fromOracle [
    "Meticulous Archive",
    "Land — Plains Island",
    "({T}: Add {W} or {U}.)",
    "This land enters tapped.",
    "When this land enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def mistwaySpy : CardDef :=
  fromOracle [
    "Mistway Spy",
    "{U}",
    "Creature — Merfolk Detective",
    "1/1",
    "Flying",
    "Disguise {1}{U} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature is turned face up, until end of turn, whenever a creature you control deals combat damage to a player, investigate."
  ]

def museumNightwatch : CardDef :=
  fromOracle [
    "Museum Nightwatch",
    "{3}{W}",
    "Creature — Centaur Soldier",
    "3/2",
    "When this creature dies, create a 2/2 white and blue Detective creature token.",
    "Disguise {1}{W} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def neighborhoodGuardian : CardDef :=
  fromOracle [
    "Neighborhood Guardian",
    "{1}{W}",
    "Creature — Unicorn",
    "2/2",
    "Whenever another creature you control with power 2 or less enters, target creature you control gets +1/+1 until end of turn."
  ]

def nervousGardener : CardDef :=
  fromOracle [
    "Nervous Gardener",
    "{1}{G}",
    "Creature — Dryad",
    "2/2",
    "Disguise {G} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature is turned face up, search your library for a land card with a basic land type, reveal it, put it into your hand, then shuffle."
  ]

def nightdrinkerMoroii : CardDef :=
  fromOracle [
    "Nightdrinker Moroii",
    "{3}{B}",
    "Creature — Vampire",
    "4/2",
    "Flying",
    "When this creature enters, you lose 3 life.",
    "Disguise {B}{B} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def nivMizzetGuildpact : CardDef :=
  fromOracle [
    "Niv-Mizzet, Guildpact",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Dragon Avatar",
    "6/6",
    "Flying, hexproof from multicolored",
    "Whenever Niv-Mizzet deals combat damage to a player, it deals X damage to any target, target player draws X cards, and you gain X life, where X is the number of different color pairs among permanents you control that are exactly two colors."
  ]

def noMoreLies : CardDef :=
  fromOracle [
    "No More Lies",
    "{W}{U}",
    "Instant",
    "Counter target spell unless its controller pays {3}. If that spell is countered this way, exile it instead of putting it into its owner's graveyard."
  ]

def noWitnesses : CardDef :=
  fromOracle [
    "No Witnesses",
    "{2}{W}{W}",
    "Sorcery",
    "Each player who controls the most creatures investigates. Then destroy all creatures. (To investigate, create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def notOnMyWatch : CardDef :=
  fromOracle [
    "Not on My Watch",
    "{1}{W}",
    "Instant",
    "Exile target attacking creature."
  ]

def noviceInspector : CardDef :=
  fromOracle [
    "Novice Inspector",
    "{W}",
    "Creature — Human Detective",
    "1/2",
    "When this creature enters, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def offenderAtLarge : CardDef :=
  fromOracle [
    "Offender at Large",
    "{4}{R}",
    "Creature — Giant Rogue",
    "5/4",
    "Disguise {4}{R} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature enters or is turned face up, up to one target creature gets +2/+0 until end of turn."
  ]

def officiousInterrogation : CardDef :=
  fromOracle [
    "Officious Interrogation",
    "{W}{U}",
    "Instant",
    "This spell costs {W}{U} more to cast for each target beyond the first.",
    "Choose any number of target players. Investigate X times, where X is the total number of creatures those players control."
  ]

def onTheJob : CardDef :=
  fromOracle [
    "On the Job",
    "{2}{W}{W}",
    "Instant",
    "Creatures you control get +2/+1 until end of turn. Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def outCold : CardDef :=
  fromOracle [
    "Out Cold",
    "{3}{U}",
    "Instant",
    "This spell can't be countered. (This includes by the ward ability.)",
    "Tap up to two target creatures and put a stun counter on each of them. Investigate. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def outrageousRobbery : CardDef :=
  fromOracle [
    "Outrageous Robbery",
    "{X}{B}{B}",
    "Instant",
    "Target opponent exiles the top X cards of their library face down. You may look at and play those cards for as long as they remain exiled. If you cast a spell this way, you may spend mana as though it were mana of any type to cast it."
  ]

def perimeterEnforcer : CardDef :=
  fromOracle [
    "Perimeter Enforcer",
    "{1}{W}",
    "Creature — Human Detective",
    "1/1",
    "Flying, lifelink",
    "Whenever another Detective you control enters and whenever a Detective you control is turned face up, this creature gets +1/+1 until end of turn."
  ]

def personOfInterest : CardDef :=
  fromOracle [
    "Person of Interest",
    "{3}{R}",
    "Creature — Human Rogue",
    "2/2",
    "When this creature enters, suspect it. Create a 2/2 white and blue Detective creature token. (A suspected creature has menace and can't block.)"
  ]

def persuasiveInterrogators : CardDef :=
  fromOracle [
    "Persuasive Interrogators",
    "{4}{B}{B}",
    "Creature — Gorgon Detective",
    "5/6",
    "When this creature enters, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Whenever you sacrifice a Clue, target opponent gets two poison counters. (A player with ten or more poison counters loses the game.)"
  ]

def polygraphOrb : CardDef :=
  fromOracle [
    "Polygraph Orb",
    "{4}{B}",
    "Artifact",
    "When this artifact enters, look at the top four cards of your library. Put two of them into your hand and the rest into your graveyard. You lose 2 life.",
    "{2}, {T}, Collect evidence 3: Each opponent loses 3 life unless they discard a card or sacrifice a creature. (To collect evidence 3, exile cards with total mana value 3 or greater from your graveyard.)"
  ]

def pompousGadabout : CardDef :=
  fromOracle [
    "Pompous Gadabout",
    "{2}{G}",
    "Creature — Human Citizen",
    "4/2",
    "During your turn, this creature has hexproof.",
    "This creature can't be blocked by creatures that don't have a name."
  ]

def presumedDead : CardDef :=
  fromOracle [
    "Presumed Dead",
    "{1}{B}",
    "Instant",
    "Until end of turn, target creature gets +2/+0 and gains \"When this creature dies, return it to the battlefield under its owner's control and suspect it.\" (A suspected creature has menace and can't block.)"
  ]

def privateEye : CardDef :=
  fromOracle [
    "Private Eye",
    "{1}{W}{U}",
    "Creature — Homunculus Detective",
    "3/3",
    "Other Detectives you control get +1/+1.",
    "Whenever you draw your second card each turn, target Detective can't be blocked this turn."
  ]

def proftsEideticMemory : CardDef :=
  fromOracle [
    "Proft's Eidetic Memory",
    "{1}{U}",
    "Legendary Enchantment",
    "When Proft's Eidetic Memory enters, draw a card.",
    "You have no maximum hand size.",
    "At the beginning of combat on your turn, if you've drawn more than one card this turn, put X +1/+1 counters on target creature you control, where X is the number of cards you've drawn this turn minus one."
  ]

def projektorInspector : CardDef :=
  fromOracle [
    "Projektor Inspector",
    "{2}{U}",
    "Creature — Human Detective",
    "3/2",
    "Whenever this creature or another Detective you control enters and whenever a Detective you control is turned face up, you may draw a card. If you do, discard a card."
  ]

def publicThoroughfare : CardDef :=
  fromOracle [
    "Public Thoroughfare",
    "Land",
    "This land enters tapped.",
    "When this land enters, sacrifice it unless you tap an untapped artifact or land you control.",
    "{T}: Add one mana of any color."
  ]

def pushPull : CardDef :=
  fromOracle [
    "Push",
    "{1}{W/B}",
    "Sorcery",
    "Destroy target tapped creature.",
    "//SPLIT//",
    "Pull",
    "{4}{B/R}{B/R}",
    "Sorcery",
    "Put up to two target creature cards from a single graveyard onto the battlefield under your control. They gain haste until end of turn. Sacrifice them at the beginning of the next end step."
  ]

def pyrotechnicPerformer : CardDef :=
  fromOracle [
    "Pyrotechnic Performer",
    "{1}{R}",
    "Creature — Lizard Assassin",
    "3/2",
    "Disguise {R} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "Whenever this creature or another creature you control is turned face up, that creature deals damage equal to its power to each opponent."
  ]

def rakdosPatronOfChaos : CardDef :=
  fromOracle [
    "Rakdos, Patron of Chaos",
    "{4}{B}{R}",
    "Legendary Creature — Demon",
    "6/6",
    "Flying, trample",
    "At the beginning of your end step, target opponent may sacrifice two nonland, nontoken permanents of their choice. If they don't, you draw two cards."
  ]

def rakishScoundrel : CardDef :=
  fromOracle [
    "Rakish Scoundrel",
    "{2}{B}{G}",
    "Creature — Elf Rogue",
    "3/3",
    "Deathtouch",
    "When this creature enters or is turned face up, target creature gains indestructible until end of turn.",
    "Disguise {4}{B/G}{B/G} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def raucousTheater : CardDef :=
  fromOracle [
    "Raucous Theater",
    "Land — Swamp Mountain",
    "({T}: Add {B} or {R}.)",
    "This land enters tapped.",
    "When this land enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def reasonableDoubt : CardDef :=
  fromOracle [
    "Reasonable Doubt",
    "{1}{U}",
    "Instant",
    "Counter target spell unless its controller pays {2}.",
    "Suspect up to one target creature. (A suspected creature has menace and can't block.)"
  ]

def recklessDetective : CardDef :=
  fromOracle [
    "Reckless Detective",
    "{1}{R}",
    "Creature — Devil Detective",
    "0/3",
    "Whenever this creature attacks, you may sacrifice an artifact or discard a card. If you do, draw a card and this creature gets +2/+0 until end of turn."
  ]

def redHerring : CardDef :=
  fromOracle [
    "Red Herring",
    "{1}{R}",
    "Artifact Creature — Clue Fish",
    "2/2",
    "Haste",
    "This creature attacks each combat if able.",
    "{2}, Sacrifice this creature: Draw a card."
  ]

def reenactTheCrime : CardDef :=
  fromOracle [
    "Reenact the Crime",
    "{1}{U}{U}{U}",
    "Instant",
    "Exile target nonland card in a graveyard that was put there from anywhere this turn. Copy it. You may cast the copy without paying its mana cost."
  ]

def reliveThePast : CardDef :=
  fromOracle [
    "Relive the Past",
    "{5}{G}{W}",
    "Sorcery",
    "Return up to one target artifact card, up to one target land card, and up to one target non-Aura enchantment card from your graveyard to the battlefield. They are 5/5 Elemental creatures in addition to their other types."
  ]

def repeatOffender : CardDef :=
  fromOracle [
    "Repeat Offender",
    "{1}{B}",
    "Creature — Human Assassin",
    "2/1",
    "{2}{B}: If this creature is suspected, put a +1/+1 counter on it. Otherwise, suspect it. (A suspected creature has menace and can't block.)"
  ]

def repulsiveMutation : CardDef :=
  fromOracle [
    "Repulsive Mutation",
    "{X}{G}{U}",
    "Instant",
    "Put X +1/+1 counters on target creature you control. Then counter up to one target spell unless its controller pays mana equal to the greatest power among creatures you control."
  ]

def riftburstHellion : CardDef :=
  fromOracle [
    "Riftburst Hellion",
    "{5}{R}{G}",
    "Creature — Hellion",
    "6/7",
    "Reach",
    "Disguise {4}{R/G}{R/G} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def rope : CardDef :=
  fromOracle [
    "Rope",
    "{G}",
    "Artifact — Clue Equipment",
    "Equipped creature gets +1/+2, has reach, and can't be blocked by more than one creature.",
    "{2}, Sacrifice this Equipment: Draw a card.",
    "Equip {3}"
  ]

def rotFarmMortipede : CardDef :=
  fromOracle [
    "Rot Farm Mortipede",
    "{3}{B}",
    "Creature — Insect",
    "3/4",
    "Whenever one or more creature cards leave your graveyard, this creature gets +1/+0 and gains menace and lifelink until end of turn."
  ]

def rubblebeltBraggart : CardDef :=
  fromOracle [
    "Rubblebelt Braggart",
    "{4}{R}",
    "Creature — Lizard Warrior",
    "5/5",
    "Whenever this creature attacks, if it's not suspected, you may suspect it. (A suspected creature has menace and can't block.)"
  ]

def rubblebeltMaverick : CardDef :=
  fromOracle [
    "Rubblebelt Maverick",
    "{G}",
    "Creature — Human Detective",
    "1/1",
    "When this creature enters, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "{G}, Exile this card from your graveyard: Put a +1/+1 counter on target creature. Activate only as a sorcery."
  ]

def runeBrandJuggler : CardDef :=
  fromOracle [
    "Rune-Brand Juggler",
    "{B}{R}",
    "Creature — Human Shaman",
    "2/2",
    "When this creature enters, suspect up to one target creature you control. (A suspected creature has menace and can't block.)",
    "{3}{B}{R}, Sacrifice a suspected creature: Target creature gets -5/-5 until end of turn."
  ]

def sampleCollector : CardDef :=
  fromOracle [
    "Sample Collector",
    "{2}{G}",
    "Creature — Troll Detective",
    "2/3",
    "Whenever this creature attacks, you may collect evidence 3. When you do, put a +1/+1 counter on target creature you control. (To collect evidence 3, exile cards with total mana value 3 or greater from your graveyard.)"
  ]

def sanctuaryWall : CardDef :=
  fromOracle [
    "Sanctuary Wall",
    "{1}{W}",
    "Artifact Creature — Wall",
    "0/4",
    "Defender",
    "{2}{W}, {T}: Tap target creature. You may put a stun counter on it. If you do, put a stun counter on this creature. (If a permanent with a stun counter would become untapped, remove one from it instead.)"
  ]

def sanguineSavior : CardDef :=
  fromOracle [
    "Sanguine Savior",
    "{1}{W}{B}",
    "Creature — Vampire Cleric",
    "2/1",
    "Flying, lifelink",
    "Disguise {W/B}{W/B} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature is turned face up, another target creature you control gains lifelink until end of turn."
  ]

def sanitationAutomaton : CardDef :=
  fromOracle [
    "Sanitation Automaton",
    "{2}",
    "Artifact Creature — Construct",
    "2/1",
    "When this creature enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def sceneOfTheCrime : CardDef :=
  fromOracle [
    "Scene of the Crime",
    "Artifact Land — Clue",
    "This land enters tapped.",
    "{T}: Add {C}.",
    "{T}, Tap an untapped creature you control: Add one mana of any color.",
    "{2}, Sacrifice this land: Draw a card."
  ]

def seasonedConsultant : CardDef :=
  fromOracle [
    "Seasoned Consultant",
    "{1}{W}",
    "Creature — Human Detective",
    "1/3",
    "Whenever you attack with three or more creatures, this creature gets +2/+0 until end of turn."
  ]

def shadowyBackstreet : CardDef :=
  fromOracle [
    "Shadowy Backstreet",
    "Land — Plains Swamp",
    "({T}: Add {W} or {B}.)",
    "This land enters tapped.",
    "When this land enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def shadyInformant : CardDef :=
  fromOracle [
    "Shady Informant",
    "{3}{B}{R}",
    "Creature — Ogre Rogue",
    "4/2",
    "When this creature dies, it deals 2 damage to any target.",
    "Disguise {2}{B/R}{B/R} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def sharpEyedRookie : CardDef :=
  fromOracle [
    "Sharp-Eyed Rookie",
    "{1}{G}",
    "Creature — Human Detective",
    "2/2",
    "Vigilance",
    "Whenever a creature you control enters, if its power is greater than this creature's power or its toughness is greater than this creature's toughness, put a +1/+1 counter on this creature and investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def sliceFromTheShadows : CardDef :=
  fromOracle [
    "Slice from the Shadows",
    "{X}{B}",
    "Instant",
    "This spell can't be countered. (This includes by the ward ability.)",
    "Target creature gets -X/-X until end of turn."
  ]

def slimeAgainstHumanity : CardDef :=
  fromOracle [
    "Slime Against Humanity",
    "{2}{G}",
    "Sorcery",
    "Create a 0/0 green Ooze creature token with trample. Put X +1/+1 counters on it, where X is two plus the total number of cards you own in exile and in your graveyard that are Oozes or are named Slime Against Humanity.",
    "A deck can have any number of cards named Slime Against Humanity."
  ]

def slimyDualleech : CardDef :=
  fromOracle [
    "Slimy Dualleech",
    "{3}{B}",
    "Creature — Leech",
    "2/4",
    "At the beginning of combat on your turn, target creature you control with power 2 or less gets +1/+0 and gains deathtouch until end of turn."
  ]

def snarlingGorehound : CardDef :=
  fromOracle [
    "Snarling Gorehound",
    "{B}",
    "Creature — Dog",
    "1/1",
    "Menace",
    "Whenever another creature you control with power 2 or less enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def soulEnervation : CardDef :=
  fromOracle [
    "Soul Enervation",
    "{3}{B}",
    "Enchantment",
    "Flash",
    "When this enchantment enters, target creature gets -4/-4 until end of turn.",
    "Whenever one or more creature cards leave your graveyard, each opponent loses 1 life and you gain 1 life."
  ]

def soulSearch : CardDef :=
  fromOracle [
    "Soul Search",
    "{W}{B}",
    "Sorcery",
    "Target opponent reveals their hand. You choose a nonland card from it. Exile that card. If the card's mana value is 1 or less, create a 1/1 white and black Spirit creature token with flying."
  ]

def steamcoreScholar : CardDef :=
  fromOracle [
    "Steamcore Scholar",
    "{2}{U}",
    "Creature — Weird Detective",
    "2/2",
    "Flying, vigilance",
    "When this creature enters, draw two cards. Then discard two cards unless you discard an instant or sorcery card or a creature card with flying."
  ]

def suddenSetback : CardDef :=
  fromOracle [
    "Sudden Setback",
    "{2}{U}{U}",
    "Instant",
    "The owner of target spell or nonland permanent puts it on their choice of the top or bottom of their library."
  ]

def sumalaSentry : CardDef :=
  fromOracle [
    "Sumala Sentry",
    "{G}{W}",
    "Creature — Elf Archer",
    "1/3",
    "Reach",
    "Whenever a face-down permanent you control is turned face up, put a +1/+1 counter on it and a +1/+1 counter on this creature."
  ]

def surveillanceMonitor : CardDef :=
  fromOracle [
    "Surveillance Monitor",
    "{3}{U}",
    "Creature — Vedalken Detective",
    "3/3",
    "When this creature enters, you may collect evidence 4. (Exile cards with total mana value 4 or greater from your graveyard.)",
    "Whenever you collect evidence, create a 1/1 colorless Thopter artifact creature token with flying."
  ]

def suspiciousDetonation : CardDef :=
  fromOracle [
    "Suspicious Detonation",
    "{4}{R}",
    "Sorcery",
    "This spell costs {3} less to cast if you've sacrificed an artifact this turn.",
    "This spell can't be countered. (This includes by the ward ability.)",
    "Suspicious Detonation deals 4 damage to target creature."
  ]

def tenthDistrictHero : CardDef :=
  fromOracle [
    "Tenth District Hero",
    "{1}{W}",
    "Creature — Human",
    "2/3",
    "{1}{W}, Collect evidence 2: This creature becomes a Human Detective with base power and toughness 4/4 and gains vigilance.",
    "{2}{W}, Collect evidence 4: If this creature is a Detective, it becomes a legendary creature named Mileva, the Stalwart, it has base power and toughness 5/5, and it gains \"Other creatures you control have indestructible.\""
  ]

def teysaOpulentOligarch : CardDef :=
  fromOracle [
    "Teysa, Opulent Oligarch",
    "{1}{W}{B}",
    "Legendary Creature — Human Advisor",
    "2/3",
    "Deathtouch",
    "At the beginning of your end step, investigate for each opponent who lost life this turn.",
    "Whenever a Clue you control is put into a graveyard from the battlefield, create a 1/1 white and black Spirit creature token with flying. This ability triggers only once each turn."
  ]

def theChaseIsOn : CardDef :=
  fromOracle [
    "The Chase Is On",
    "{2}{R}",
    "Instant",
    "Target creature gets +3/+0 and gains first strike until end of turn. Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def thePrideOfHullClade : CardDef :=
  fromOracle [
    "The Pride of Hull Clade",
    "{10}{G}",
    "Legendary Creature — Crocodile Elk Turtle",
    "2/15",
    "This spell costs {X} less to cast, where X is the total toughness of creatures you control.",
    "Defender",
    "{2}{U}{U}: Until end of turn, target creature you control gets +1/+0, gains \"Whenever this creature deals combat damage to a player, draw cards equal to its toughness,\" and can attack as though it didn't have defender."
  ]

def theyWentThisWay : CardDef :=
  fromOracle [
    "They Went This Way",
    "{2}{G}",
    "Sorcery",
    "Search your library for a basic land card, put it onto the battlefield tapped, then shuffle. Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def thinkingCap : CardDef :=
  fromOracle [
    "Thinking Cap",
    "{1}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+2.",
    "Equip Detective {1}",
    "Equip {3} ({3}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def thunderingFalls : CardDef :=
  fromOracle [
    "Thundering Falls",
    "Land — Island Mountain",
    "({T}: Add {U} or {R}.)",
    "This land enters tapped.",
    "When this land enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def tinStreetGossip : CardDef :=
  fromOracle [
    "Tin Street Gossip",
    "{2}{R}{G}",
    "Creature — Lizard Advisor",
    "4/4",
    "Vigilance",
    "{T}: Add {R}{G}. Spend this mana only to cast face-down spells or to turn creatures face up."
  ]

def tolsimirMidnightsLight : CardDef :=
  fromOracle [
    "Tolsimir, Midnight's Light",
    "{2}{G}{W}{W}",
    "Legendary Creature — Elf Scout",
    "3/2",
    "Lifelink",
    "When Tolsimir enters, create Voja Fenstalker, a legendary 5/5 green and white Wolf creature token with trample.",
    "Whenever a Wolf you control attacks, if Tolsimir attacked this combat, target creature an opponent controls blocks that Wolf this combat if able."
  ]

def topiaryPanther : CardDef :=
  fromOracle [
    "Topiary Panther",
    "{4}{G}{G}",
    "Creature — Plant Cat",
    "6/5",
    "Trample",
    "Basic landcycling {1}{G} ({1}{G}, Discard this card: Search your library for a basic land card, reveal it, put it into your hand, then shuffle.)"
  ]

def torchTheWitness : CardDef :=
  fromOracle [
    "Torch the Witness",
    "{X}{R}",
    "Sorcery",
    "Torch the Witness deals twice X damage to target creature. If excess damage was dealt to that creature this way, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def toxinAnalysis : CardDef :=
  fromOracle [
    "Toxin Analysis",
    "{B}",
    "Instant",
    "Target creature gains deathtouch and lifelink until end of turn. Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def treacherousGreed : CardDef :=
  fromOracle [
    "Treacherous Greed",
    "{1}{W}{B}",
    "Instant",
    "As an additional cost to cast this spell, sacrifice a creature that dealt damage this turn.",
    "Draw three cards. Each opponent loses 3 life and you gain 3 life."
  ]

def trostaniThreeWhispers : CardDef :=
  fromOracle [
    "Trostani, Three Whispers",
    "{G}{G/W}{W}",
    "Legendary Creature — Dryad",
    "4/4",
    "{1}{G}: Target creature gains deathtouch until end of turn.",
    "{G/W}: Target creature gains vigilance until end of turn.",
    "{2}{W}: Target creature gains double strike until end of turn."
  ]

def tunnelTipster : CardDef :=
  fromOracle [
    "Tunnel Tipster",
    "{1}{G}",
    "Creature — Mole Scout",
    "1/1",
    "At the beginning of your end step, if a face-down creature entered the battlefield under your control this turn, put a +1/+1 counter on this creature.",
    "{T}: Add {G}."
  ]

def unauthorizedExit : CardDef :=
  fromOracle [
    "Unauthorized Exit",
    "{1}{U}",
    "Instant",
    "Return target nonland permanent to its owner's hand. Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def undercityEliminator : CardDef :=
  fromOracle [
    "Undercity Eliminator",
    "{3}{B}{B}",
    "Creature — Gorgon Assassin",
    "3/3",
    "When this creature enters, you may sacrifice an artifact or creature. When you do, exile target creature an opponent controls."
  ]

def undercoverCrocodelf : CardDef :=
  fromOracle [
    "Undercover Crocodelf",
    "{4}{G}{U}",
    "Creature — Elf Crocodile Detective",
    "5/5",
    "Whenever this creature deals combat damage to a player, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Disguise {3}{G/U}{G/U} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def undergroundMortuary : CardDef :=
  fromOracle [
    "Underground Mortuary",
    "Land — Swamp Forest",
    "({T}: Add {B} or {G}.)",
    "This land enters tapped.",
    "When this land enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def undergrowthRecon : CardDef :=
  fromOracle [
    "Undergrowth Recon",
    "{1}{G}{G}",
    "Enchantment",
    "At the beginning of your upkeep, return target land card from your graveyard to the battlefield tapped."
  ]

def unscrupulousAgent : CardDef :=
  fromOracle [
    "Unscrupulous Agent",
    "{1}{B}",
    "Creature — Elf Detective",
    "1/1",
    "When this creature enters, target opponent exiles a card from their hand."
  ]

def unyieldingGatekeeper : CardDef :=
  fromOracle [
    "Unyielding Gatekeeper",
    "{1}{W}",
    "Creature — Elephant Cleric",
    "3/2",
    "Disguise {1}{W} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature is turned face up, exile another target nonland permanent. If you controlled it, return it to the battlefield tapped. Otherwise, its controller creates a 2/2 white and blue Detective creature token."
  ]

def urgentNecropsy : CardDef :=
  fromOracle [
    "Urgent Necropsy",
    "{2}{B}{G}",
    "Instant",
    "As an additional cost to cast this spell, collect evidence X, where X is the total mana value of the permanents this spell targets.",
    "Destroy up to one target artifact, up to one target creature, up to one target enchantment, and up to one target planeswalker."
  ]

def vannifarEvolvedEnigma : CardDef :=
  fromOracle [
    "Vannifar, Evolved Enigma",
    "{2}{G}{U}",
    "Legendary Creature — Elf Ooze Wizard",
    "3/4",
    "At the beginning of combat on your turn, choose one —",
    "• Cloak a card from your hand. (Put it onto the battlefield face down as a 2/2 creature with ward {2}. Turn it face up any time for its mana cost if it's a creature card.)",
    "• Put a +1/+1 counter on each colorless creature you control."
  ]

def veinRipper : CardDef :=
  fromOracle [
    "Vein Ripper",
    "{3}{B}{B}{B}",
    "Creature — Vampire Assassin",
    "6/5",
    "Flying",
    "Ward—Sacrifice a creature.",
    "Whenever a creature dies, target opponent loses 2 life and you gain 2 life."
  ]

def vengefulCreeper : CardDef :=
  fromOracle [
    "Vengeful Creeper",
    "{4}{G}",
    "Creature — Plant Elemental",
    "5/5",
    "Disguise {5}{G} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature is turned face up, destroy target artifact or enchantment an opponent controls."
  ]

def vengefulTracker : CardDef :=
  fromOracle [
    "Vengeful Tracker",
    "{1}{R}",
    "Creature — Human Detective",
    "2/2",
    "Whenever an opponent sacrifices an artifact, this creature deals 2 damage to them."
  ]

def vituGhaziInspector : CardDef :=
  fromOracle [
    "Vitu-Ghazi Inspector",
    "{1}{G}",
    "Creature — Elf Detective",
    "1/3",
    "As an additional cost to cast this spell, you may collect evidence 6. (Exile cards with total mana value 6 or greater from your graveyard.)",
    "Reach",
    "When this creature enters, if evidence was collected, put a +1/+1 counter on target creature and you gain 2 life."
  ]

def vojaJawsOfTheConclave : CardDef :=
  fromOracle [
    "Voja, Jaws of the Conclave",
    "{2}{R}{G}{W}",
    "Legendary Creature — Wolf",
    "5/5",
    "Vigilance, trample, ward {3}",
    "Whenever Voja attacks, put X +1/+1 counters on each creature you control, where X is the number of Elves you control. Draw a card for each Wolf you control."
  ]

def wispdrinkerVampire : CardDef :=
  fromOracle [
    "Wispdrinker Vampire",
    "{2}{W}{B}",
    "Creature — Vampire Rogue",
    "2/4",
    "Flying",
    "Whenever another creature you control with power 2 or less enters, each opponent loses 1 life and you gain 1 life.",
    "{5}{W}{B}: Creatures you control with power 2 or less gain deathtouch and lifelink until end of turn."
  ]

def wrench : CardDef :=
  fromOracle [
    "Wrench",
    "{W}",
    "Artifact — Clue Equipment",
    "Equipped creature gets +1/+1 and has vigilance and \"{3}, {T}: Tap target creature.\"",
    "{2}, Sacrifice this Equipment: Draw a card.",
    "Equip {2}"
  ]

def yarusRoarOfTheOldGods : CardDef :=
  fromOracle [
    "Yarus, Roar of the Old Gods",
    "{2}{R}{G}",
    "Legendary Creature — Centaur Druid",
    "4/4",
    "Other creatures you control have haste.",
    "Whenever one or more face-down creatures you control deal combat damage to a player, draw a card.",
    "Whenever a face-down creature you control dies, return it to the battlefield face down under its owner's control if it's a permanent card, then turn it face up."
  ]

def murdersAtKarlovManorCards : Array CardDef := #[
  aKillerAmongUs, absolvingLammasu, aftermathAnalyst, agencyCoroner,
  agencyOutfitter, agrusKosSpiritOfJustice, airtightAlibi, alleyAssailant,
  alquistProftMasterSleuth, analyzeThePollen, anzragTheQuakeMole, anzragsRampage,
  archdruidsCharm, assassinsTrophy, assembleThePlayers, audienceWithTrostani,
  aureliaTheLawAbove, aureliasVindicator, auspiciousArrival, axebaneFerox,
  barbedServitor, basilicaStalker, behindTheMask, benthicCriminologists,
  biteDownOnCrime, bloodSpatterAnalysis, bolracClanBasher, branchOfVituGhazi,
  breakOut, bubbleSmuggler, burdenOfProof, buriedInTheGarden,
  callASurpriseWitness, candlestick, caseFileAuditor, caseOfTheBurningMasks,
  caseOfTheCrimsonPulse, caseOfTheFilchedFalcon, caseOfTheGatewayExpress, caseOfTheGorgonsKiss,
  caseOfTheLockedHothouse, caseOfThePilferedProof, caseOfTheRansackedLab, caseOfTheShatteredPact,
  caseOfTheStashedSkeleton, caseOfTheTrampledGarden, caseOfTheUneatenFeast, caughtRedHanded,
  ceaseDesist, cerebralConfiscation, chalkOutline, clandestineMeddler,
  coercedToKill, coldCaseCracker, commercialDistrict, concealedWeapon,
  connectingTheDots, conspiracyUnraveler, convenientTarget, corneredCrook,
  covetedFalcon, crimeNovelist, crimestopperSprite, crowdControlWarden,
  cryptex, crypticCoat, culvertAmbusher, curiousCadaver,
  curiousInquiry, deadlyComplication, deadlyCoverUp, deduce,
  defenestratedPhantom, delneyStreetwiseLookout, demandAnswers, detectivesSatchel,
  dogWalker, doorkeeperThrull, doppelgang, dragTheCanal,
  dramaticAccusation, dueDiligence, elegantParlor, eliminateTheImpossible,
  escapeTunnel, essenceOfAntiquity, etrataDeadlyFugitive, evidenceExaminer,
  exitSpecialist, expeditedInheritance, exposeTheCulprit, extractAConfession,
  ezrimAgencyChief, faeFlight, faerieSnoop, fanaticalStrength,
  feloniousRage, festerleech, flotsamJetsam, flourishingBloomKin,
  forensicGadgeteer, forensicResearcher, forest, forumFamiliar,
  franticScapegoat, fugitiveCodebreaker, furtiveCourier, fussBother,
  gadgetTechnician, galvanize, gearbaneOrangutan, getALegUp,
  gleamingGeardrake, glintWeaver, goblinMaskmaker, graniteWitness,
  gravestoneStrider, greenbeltRadical, griffnautTracker, haazdaVigilante,
  hardHittingQuestion, harriedDronesmith, hedgeMaze, hedgeWhisperer,
  hideInPlainSight, homicideInvestigator, hotshotInvestigators, huntedBonebrute,
  hustleBustle, illTimedExplosion, illicitMasquerade, incineratorOfTheGuilty,
  innocentBystander, insideSource, insidiousRoots, intrudeOnTheMind,
  island, itDoesntAddUp, izoniCenterOfTheWeb, jadedAnalyst,
  judithCarnageConnoisseur, karlovWatchdog, kayaSpiritsJustice, kellanInquisitiveProdigy,
  knife, kraulWhipcracker, krenkoBaronOfTinStreet, krenkosBuzzcrusher,
  krovodHaunch, kyloxVisionaryInventor, kyloxsVoltstrider, lamplightPhoenix,
  lazavWearerOfFaces, leadPipe, leeringOnlooker, leylineOfTheGuildpact,
  lightningHelix, livingConundrum, longGoodbye, lostInTheMaze,
  loxodonEavesdropper, lumberingLaundry, lushPortico, macabreReconstruction,
  magneticSnuffler, magnifyingGlass, makeYourMove, makeshiftBinding,
  marketwatchPhantom, massacreGirlKnownKiller, meddlingYouths, melekReforgedResearcher,
  meticulousArchive, mistwaySpy, mountain, murder,
  museumNightwatch, neighborhoodGuardian, nervousGardener, nightdrinkerMoroii,
  nivMizzetGuildpact, noMoreLies, noWitnesses, notOnMyWatch,
  noviceInspector, offenderAtLarge, officiousInterrogation, onTheJob,
  outCold, outrageousRobbery, perimeterEnforcer, personOfInterest,
  persuasiveInterrogators, pickYourPoison, plains, polygraphOrb,
  pompousGadabout, presumedDead, privateEye, proftsEideticMemory,
  projektorInspector, publicThoroughfare, pushPull, pyrotechnicPerformer,
  rakdosPatronOfChaos, rakishScoundrel, raucousTheater, reasonableDoubt,
  recklessDetective, redHerring, reenactTheCrime, reliveThePast,
  repeatOffender, repulsiveMutation, riftburstHellion, rope,
  rotFarmMortipede, rubblebeltBraggart, rubblebeltMaverick, runeBrandJuggler,
  sampleCollector, sanctuaryWall, sanguineSavior, sanitationAutomaton,
  sceneOfTheCrime, seasonedConsultant, shadowyBackstreet, shadyInformant,
  sharpEyedRookie, shock, sliceFromTheShadows, slimeAgainstHumanity,
  slimyDualleech, snarlingGorehound, soulEnervation, soulSearch,
  steamcoreScholar, suddenSetback, sumalaSentry, surveillanceMonitor,
  suspiciousDetonation, swamp, tenthDistrictHero, teysaOpulentOligarch,
  theChaseIsOn, thePrideOfHullClade, theyWentThisWay, thinkingCap,
  thunderingFalls, tinStreetGossip, tolsimirMidnightsLight, tomikWielderOfLaw,
  topiaryPanther, torchTheWitness, toxinAnalysis, treacherousGreed,
  trostaniThreeWhispers, tunnelTipster, unauthorizedExit, undercityEliminator,
  undercitySewers, undercoverCrocodelf, undergroundMortuary, undergrowthRecon,
  unscrupulousAgent, unyieldingGatekeeper, urgentNecropsy, vannifarEvolvedEnigma,
  veinRipper, vengefulCreeper, vengefulTracker, vituGhaziInspector,
  vojaJawsOfTheConclave, warleadersCall, wispdrinkerVampire, wojekInvestigator,
  worldsoulsRage, wrench, yarusRoarOfTheOldGods
]

end Mtg.Engine.Catalog
