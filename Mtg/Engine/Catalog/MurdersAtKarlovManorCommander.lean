import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AetherdriftCommander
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
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionBreakingNews
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.RavnicaClueEdition
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Murders at Karlov Manor Commander catalog

Oracle characteristics for every unique playable card in *Murders at Karlov Manor
Commander* (MKC). Each new card is defined by its official Gatherer Oracle text,
and every rules line is modeled: no card keeps a line as printed text. Reprints
already defined in earlier catalog modules are reused directly.

Source: Gatherer set `MKC` (https://gatherer.wizards.com/sets/MKC; 357 English entries
deduplicating to 304 unique playable Oracle cards: 127 new cards including 1 Split card
and 1 Case, plus 177 reprints including 2 Split cards). When Scryfall does not match
Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aerialExtortionist : CardDef :=
  fromOracle [
    "Aerial Extortionist",
    "{3}{W}{W}",
    "Creature — Bird Soldier",
    "4/3",
    "Flying",
    "Whenever this creature enters or deals combat damage to a player, exile up to one target nonland permanent. For as long as that card remains exiled, its owner may cast it.",
    "Whenever another player casts a spell from anywhere other than their hand, draw a card."
  ]

def agitatorAnt : CardDef :=
  fromOracle [
    "Agitator Ant",
    "{2}{R}",
    "Creature — Insect",
    "2/2",
    "At the beginning of your end step, each player may put two +1/+1 counters on a creature they control. Goad each creature that had counters put on it this way. (Until your next turn, those creatures attack each combat if able and attack a player other than you if able.)"
  ]

def ainokSurvivalist : CardDef :=
  fromOracle [
    "Ainok Survivalist",
    "{1}{G}",
    "Creature — Dog Shaman",
    "2/1",
    "Megamorph {1}{G} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its megamorph cost and put a +1/+1 counter on it.)",
    "When this creature is turned face up, destroy target artifact or enchantment an opponent controls."
  ]

def alandraSkyDreamer : CardDef :=
  fromOracle [
    "Alandra, Sky Dreamer",
    "{2}{U}{U}",
    "Legendary Creature — Merfolk Wizard",
    "2/4",
    "Whenever you draw your second card each turn, create a 2/2 blue Drake creature token with flying.",
    "Whenever you draw your fifth card each turn, Alandra and Drakes you control each get +X/+X until end of turn, where X is the number of cards in your hand."
  ]

def ancientStoneIdol : CardDef :=
  fromOracle [
    "Ancient Stone Idol",
    "{10}",
    "Artifact Creature — Golem",
    "12/12",
    "Flash",
    "This spell costs {1} less to cast for each attacking creature.",
    "Trample",
    "When this creature dies, create a 6/12 colorless Construct artifact creature token with trample."
  ]

def anyaMercilessAngel : CardDef :=
  fromOracle [
    "Anya, Merciless Angel",
    "{3}{R}{W}",
    "Legendary Creature — Angel",
    "4/4",
    "Flying",
    "Anya gets +3/+3 for each opponent whose life total is less than half their starting life total.",
    "As long as an opponent's life total is less than half their starting life total, Anya has indestructible."
  ]

def armedWithProof : CardDef :=
  fromOracle [
    "Armed with Proof",
    "{2}{W}",
    "Enchantment",
    "When this enchantment enters, investigate twice. (To investigate, create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Clues you control are Equipment in addition to their other types and have \"Equipped creature gets +2/+0\" and equip {2}."
  ]

def ashcloudPhoenix : CardDef :=
  fromOracle [
    "Ashcloud Phoenix",
    "{2}{R}{R}",
    "Creature — Phoenix",
    "4/1",
    "Flying",
    "When this creature dies, return it to the battlefield face down under your control.",
    "Morph {4}{R}{R} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its morph cost.)",
    "When this creature is turned face up, it deals 2 damage to each player."
  ]

def bennieBracksZoologist : CardDef :=
  fromOracle [
    "Bennie Bracks, Zoologist",
    "{3}{W}",
    "Legendary Creature — Elf Druid",
    "3/2",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "At the beginning of each end step, if you created a token this turn, draw a card."
  ]

def bloodthirstyBlade : CardDef :=
  fromOracle [
    "Bloodthirsty Blade",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+0 and is goaded. (It attacks each combat if able and attacks a player other than you if able.)",
    "{1}: Attach this Equipment to target creature an opponent controls. Activate only as a sorcery."
  ]

def boltbender : CardDef :=
  fromOracle [
    "Boltbender",
    "{3}{R}",
    "Creature — Goblin Wizard",
    "4/2",
    "Disguise {1}{R} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)",
    "When this creature is turned face up, you may choose new targets for any number of other spells and/or abilities."
  ]

def borosReckoner : CardDef :=
  fromOracle [
    "Boros Reckoner",
    "{R/W}{R/W}{R/W}",
    "Creature — Minotaur Wizard",
    "3/3",
    "Whenever this creature is dealt damage, it deals that much damage to any target.",
    "{R/W}: This creature gains first strike until end of turn."
  ]

def broodhatchNantuko : CardDef :=
  fromOracle [
    "Broodhatch Nantuko",
    "{1}{G}",
    "Creature — Insect Druid",
    "1/1",
    "Whenever this creature is dealt damage, you may create that many 1/1 green Insect creature tokens.",
    "Morph {2}{G} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its morph cost.)"
  ]

def caseOfTheShiftingVisage : CardDef :=
  fromOracle [
    "Case of the Shifting Visage",
    "{1}{U}{U}",
    "Enchantment — Case",
    "At the beginning of your upkeep, surveil 1.",
    "To solve — There are fifteen or more cards in your graveyard. (If unsolved, solve at the beginning of your end step.)",
    "Solved — Whenever you cast a nonlegendary creature spell, copy that spell. (The copy becomes a token.)"
  ]

def charnelSerenade : CardDef :=
  fromOracle [
    "Charnel Serenade",
    "{4}{B}{B}",
    "Sorcery",
    "Surveil 3, then return a creature card from your graveyard to the battlefield with a finality counter on it. Exile Charnel Serenade with three time counters on it.",
    "Suspend 3—{2}{B} (Rather than cast this card from your hand, you may pay {2}{B} and exile it with three time counters on it. At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost.)"
  ]

def chulaneTellerOfTales : CardDef :=
  fromOracle [
    "Chulane, Teller of Tales",
    "{2}{G}{W}{U}",
    "Legendary Creature — Human Druid",
    "2/4",
    "Vigilance",
    "Whenever you cast a creature spell, draw a card, then you may put a land card from your hand onto the battlefield.",
    "{3}, {T}: Return target creature you control to its owner's hand."
  ]

def confirmSuspicions : CardDef :=
  fromOracle [
    "Confirm Suspicions",
    "{3}{U}{U}",
    "Instant",
    "Counter target spell.",
    "Investigate three times. (To investigate, create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def conniveConcoct : CardDef :=
  fromOracle [
    "Connive",
    "{2}{U/B}{U/B}",
    "Sorcery",
    "Gain control of target creature with power 2 or less.",
    "//SPLIT//",
    "Concoct",
    "{3}{U}{B}",
    "Sorcery",
    "Surveil 3, then return a creature card from your graveyard to the battlefield."
  ]

def copyCatchers : CardDef :=
  fromOracle [
    "Copy Catchers",
    "{1}{U}",
    "Creature — Faerie",
    "2/1",
    "Flying",
    "Whenever you surveil, you may pay {1}{U}. If you do, create a token that's a copy of this creature."
  ]

def counterpoint : CardDef :=
  fromOracle [
    "Counterpoint",
    "{3}{U}{B}",
    "Instant",
    "Counter target spell. You may cast a creature, instant, sorcery, or planeswalker spell from your graveyard with mana value less than or equal to that spell's mana value without paying its mana cost."
  ]

def curate : CardDef :=
  fromOracle [
    "Curate",
    "{1}{U}",
    "Instant",
    "Surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "Draw a card."
  ]

def darienKingOfKjeldor : CardDef :=
  fromOracle [
    "Darien, King of Kjeldor",
    "{4}{W}{W}",
    "Legendary Creature — Human Soldier",
    "3/3",
    "Whenever you're dealt damage, you may create that many 1/1 white Soldier creature tokens."
  ]

def denProtector : CardDef :=
  fromOracle [
    "Den Protector",
    "{1}{G}",
    "Creature — Human Warrior",
    "2/1",
    "Creatures with power less than this creature's power can't block it.",
    "Megamorph {1}{G} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its megamorph cost and put a +1/+1 counter on it.)",
    "When this creature is turned face up, return target card from your graveyard to your hand."
  ]

def detectiveOfTheMonth : CardDef :=
  fromOracle [
    "Detective of the Month",
    "{2}{U}",
    "Creature — Human Detective",
    "2/3",
    "Ascend (If you control ten or more permanents, you get the city's blessing for the rest of the game.)",
    "As long as you have the city's blessing, Detectives you control can't be blocked.",
    "Whenever you draw your second card each turn, create a 2/2 white and blue Detective creature token."
  ]

def dimirSpybug : CardDef :=
  fromOracle [
    "Dimir Spybug",
    "{U}{B}",
    "Creature — Insect",
    "1/1",
    "Flying",
    "Menace (This creature can't be blocked except by two or more creatures.)",
    "Whenever you surveil, put a +1/+1 counter on this creature."
  ]

def disinformationCampaign : CardDef :=
  fromOracle [
    "Disinformation Campaign",
    "{1}{U}{B}",
    "Enchantment",
    "When this enchantment enters, you draw a card and each opponent discards a card.",
    "Whenever you surveil, return this enchantment to its owner's hand."
  ]

def disorderInTheCourt : CardDef :=
  fromOracle [
    "Disorder in the Court",
    "{X}{W}{U}",
    "Instant",
    "Exile X target creatures, then investigate X times. Return the exiled cards to the battlefield tapped under their owners' control at the beginning of the next end step. (To investigate, create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def doggedDetective : CardDef :=
  fromOracle [
    "Dogged Detective",
    "{1}{B}",
    "Creature — Human Rogue",
    "2/1",
    "When this creature enters, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "Whenever an opponent draws their second card each turn, you may return this card from your graveyard to your hand."
  ]

def doomWhisperer : CardDef :=
  fromOracle [
    "Doom Whisperer",
    "{3}{B}{B}",
    "Creature — Nightmare Demon",
    "6/6",
    "Flying, trample",
    "Pay 2 life: Surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def duskanaTheRageMother : CardDef :=
  fromOracle [
    "Duskana, the Rage Mother",
    "{2}{R}{G}{W}",
    "Legendary Creature — Bear",
    "5/5",
    "When Duskana enters, draw a card for each creature you control with base power and toughness 2/2.",
    "Whenever a creature you control with base power and toughness 2/2 attacks, it gets +3/+3 until end of turn."
  ]

def enhancedSurveillance : CardDef :=
  fromOracle [
    "Enhanced Surveillance",
    "{1}{U}",
    "Enchantment",
    "You may look at an additional two cards each time you surveil.",
    "Exile this enchantment: Shuffle your graveyard into your library."
  ]

def epharasDispersal : CardDef :=
  fromOracle [
    "Ephara's Dispersal",
    "{2}{U}",
    "Instant",
    "This spell costs {2} less to cast if it targets an attacking creature.",
    "Return target creature to its owner's hand. Surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def erdwalIlluminator : CardDef :=
  fromOracle [
    "Erdwal Illuminator",
    "{1}{U}",
    "Creature — Spirit",
    "1/3",
    "Flying",
    "Whenever you investigate for the first time each turn, investigate an additional time."
  ]

def esixFractalBloom : CardDef :=
  fromOracle [
    "Esix, Fractal Bloom",
    "{4}{G}{U}",
    "Legendary Creature — Fractal",
    "4/4",
    "Flying",
    "The first time you would create one or more tokens during each of your turns, you may instead choose a creature other than Esix and create that many tokens that are copies of that creature."
  ]

def etherealInvestigator : CardDef :=
  fromOracle [
    "Ethereal Investigator",
    "{3}{U}",
    "Creature — Spirit",
    "2/3",
    "Flying",
    "When this creature enters, investigate X times, where X is the number of opponents you have. (To investigate, create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Whenever you draw your second card each turn, create a 1/1 white Spirit creature token with flying."
  ]

def exaltedAngel : CardDef :=
  fromOracle [
    "Exalted Angel",
    "{4}{W}{W}",
    "Creature — Angel",
    "4/5",
    "Flying",
    "Whenever this creature deals damage, you gain that much life.",
    "Morph {2}{W}{W} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its morph cost.)"
  ]

def experimentTwelve : CardDef :=
  fromOracle [
    "Experiment Twelve",
    "{3}{G}",
    "Creature — Elf Lizard Warrior",
    "4/4",
    "Trample",
    "Whenever this creature or another creature you control is turned face up, put +1/+1 counters on that creature equal to its power.",
    "Disguise {4}{G} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def eyeOfDuskmantle : CardDef :=
  fromOracle [
    "Eye of Duskmantle",
    "{5}{B}{B}",
    "Creature — Eye",
    "3/8",
    "Flying, lifelink",
    "You may play lands and cast spells from among cards in your graveyard you've surveilled this turn. If you cast a spell this way, you pay life equal to its mana value rather than paying its mana cost."
  ]

def featherRadiantArbiter : CardDef :=
  fromOracle [
    "Feather, Radiant Arbiter",
    "{R}{W}{W}",
    "Legendary Creature — Angel",
    "4/3",
    "Flying, lifelink",
    "Whenever you cast a noncreature spell that targets only Feather, you may choose any number of other creatures that spell could target and pay {2} for each of those creatures. If you do, for each of those creatures, copy that spell. The copy targets that creature. (Copies of permanent spells become tokens.)"
  ]

def finalWordPhantom : CardDef :=
  fromOracle [
    "Final-Word Phantom",
    "{2}{U}",
    "Creature — Spirit Detective",
    "1/4",
    "Flash",
    "Flying",
    "During each opponent's end step, you may cast spells as though they had flash."
  ]

def followTheBodies : CardDef :=
  fromOracle [
    "Follow the Bodies",
    "{2}{U}",
    "Sorcery",
    "Gravestorm (When you cast this spell, copy it for each permanent put into a graveyard from the battlefield this turn.)",
    "Investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")"
  ]

def forebodingSteamboat : CardDef :=
  fromOracle [
    "Foreboding Steamboat",
    "{3}{B}{B}",
    "Artifact — Vehicle",
    "5/7",
    "When this Vehicle enters, each player chooses two nontoken, non-Vehicle creatures they control. Exile them until this Vehicle leaves the battlefield.",
    "Whenever this Vehicle attacks, put a card exiled with it into its owner's graveyard. If you do, investigate.",
    "Crew 2"
  ]

def frontierWarmonger : CardDef :=
  fromOracle [
    "Frontier Warmonger",
    "{3}{R}",
    "Creature — Human Warrior",
    "4/4",
    "Whenever one or more creatures attack one of your opponents or a planeswalker they control, those creatures gain menace until end of turn."
  ]

def gideonsSacrifice : CardDef :=
  fromOracle [
    "Gideon's Sacrifice",
    "{W}",
    "Instant",
    "Choose a creature or planeswalker you control. All damage that would be dealt this turn to you and permanents you control is dealt to the chosen permanent instead (if it's still on the battlefield)."
  ]

def giselaBladeOfGoldnight : CardDef :=
  fromOracle [
    "Gisela, Blade of Goldnight",
    "{4}{R}{W}{W}",
    "Legendary Creature — Angel",
    "5/5",
    "Flying, first strike",
    "If a source would deal damage to an opponent or a permanent an opponent controls, that source deals double that damage to that player or permanent instead.",
    "If a source would deal damage to you or a permanent you control, prevent half that damage, rounded up."
  ]

def grafMole : CardDef :=
  fromOracle [
    "Graf Mole",
    "{2}{G}",
    "Creature — Mole Beast",
    "2/4",
    "Whenever you sacrifice a Clue, you gain 3 life."
  ]

def havocEater : CardDef :=
  fromOracle [
    "Havoc Eater",
    "{5}{R}{R}",
    "Creature — Elemental",
    "3/3",
    "Flying",
    "When this creature enters, for each opponent, goad up to one target creature that opponent controls. Put X +1/+1 counters on this creature, where X is the total power of creatures goaded this way."
  ]

def hiddenDragonslayer : CardDef :=
  fromOracle [
    "Hidden Dragonslayer",
    "{1}{W}",
    "Creature — Human Warrior",
    "2/1",
    "Lifelink",
    "Megamorph {2}{W} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its megamorph cost and put a +1/+1 counter on it.)",
    "When this creature is turned face up, destroy target creature with power 4 or greater an opponent controls."
  ]

def hoodedHydra : CardDef :=
  fromOracle [
    "Hooded Hydra",
    "{X}{G}{G}",
    "Creature — Snake Hydra",
    "0/0",
    "This creature enters with X +1/+1 counters on it.",
    "When this creature dies, create a 1/1 green Snake creature token for each +1/+1 counter on it.",
    "Morph {3}{G}{G}",
    "As this creature is turned face up, put five +1/+1 counters on it."
  ]

def hostileDesert : CardDef :=
  fromOracle [
    "Hostile Desert",
    "Land — Desert",
    "{T}: Add {C}.",
    "{2}, Exile a land card from your graveyard: This land becomes a 3/4 Elemental creature until end of turn. It's still a land."
  ]

def hotPursuit : CardDef :=
  fromOracle [
    "Hot Pursuit",
    "{1}{R}",
    "Enchantment",
    "When this enchantment enters, suspect target creature an opponent controls. As long as this enchantment remains on the battlefield, that creature is also goaded.",
    "At the beginning of combat on your turn, if two or more players have lost the game, gain control of all goaded and/or suspected creatures until end of turn. Untap them. They gain haste until end of turn."
  ]

def immortalObligation : CardDef :=
  fromOracle [
    "Immortal Obligation",
    "{1}{W}",
    "Instant",
    "Return target creature card from an opponent's graveyard to the battlefield under their control with a duty counter on it. For as long as that creature has a duty counter on it, it is goaded, can't attack you or a permanent you control, and can't block creatures you control."
  ]

def imperialHellkite : CardDef :=
  fromOracle [
    "Imperial Hellkite",
    "{5}{R}{R}",
    "Creature — Dragon",
    "6/6",
    "Flying",
    "Morph {6}{R}{R} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its morph cost.)",
    "When this creature is turned face up, you may search your library for a Dragon card, reveal it, put it into your hand, then shuffle."
  ]

def innocuousResearcher : CardDef :=
  fromOracle [
    "Innocuous Researcher",
    "{3}{G}",
    "Creature — Centaur Detective",
    "3/4",
    "Parley — Whenever this creature attacks, each player reveals the top card of their library. For each nonland card revealed this way, you investigate. Then each player draws a card.",
    "At the beginning of your end step, you may untap all lands you control. If you do, you can't cast spells until your next turn."
  ]

def kaustEyesOfTheGlade : CardDef :=
  fromOracle [
    "Kaust, Eyes of the Glade",
    "{R/W}{G}",
    "Legendary Creature — Dryad Detective",
    "2/2",
    "Whenever a creature you control that was turned face up this turn deals combat damage to a player, draw a card.",
    "{T}: Turn target face-down attacking creature you control face up."
  ]

def killerService : CardDef :=
  fromOracle [
    "Killer Service",
    "{2}{G}",
    "Enchantment",
    "When this enchantment enters, create a number of Food tokens equal to the number of opponents you have. (They're artifacts with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "At the beginning of your end step, you may pay {2} and sacrifice a token. If you do, create a 4/4 green Rhino Warrior creature token."
  ]

def knowledgeIsPower : CardDef :=
  fromOracle [
    "Knowledge Is Power",
    "{3}{W}{U}",
    "Enchantment",
    "Creatures you control get +X/+X, where X is the number of cards you've drawn this turn."
  ]

def krosanCloudscraper : CardDef :=
  fromOracle [
    "Krosan Cloudscraper",
    "{7}{G}{G}{G}",
    "Creature — Beast Mutant",
    "13/13",
    "At the beginning of your upkeep, sacrifice this creature unless you pay {G}{G}.",
    "Morph {7}{G}{G} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its morph cost.)"
  ]

def krosanColossus : CardDef :=
  fromOracle [
    "Krosan Colossus",
    "{6}{G}{G}{G}",
    "Creature — Beast",
    "9/9",
    "Morph {6}{G}{G} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its morph cost.)"
  ]

def labyrinthOfSkophos : CardDef :=
  fromOracle [
    "Labyrinth of Skophos",
    "Land",
    "{T}: Add {C}.",
    "{4}, {T}: Remove target attacking or blocking creature from combat."
  ]

def lazavTheMultifarious : CardDef :=
  fromOracle [
    "Lazav, the Multifarious",
    "{U}{B}",
    "Legendary Creature — Shapeshifter",
    "1/3",
    "When Lazav enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)",
    "{X}: Lazav becomes a copy of target creature card in your graveyard with mana value X, except its name is Lazav, the Multifarious, it's legendary in addition to its other types, and it has this ability."
  ]

def lifecraftersBestiary : CardDef :=
  fromOracle [
    "Lifecrafter's Bestiary",
    "{3}",
    "Artifact",
    "At the beginning of your upkeep, scry 1.",
    "Whenever you cast a creature spell, you may pay {G}. If you do, draw a card."
  ]

def lonisCryptozoologist : CardDef :=
  fromOracle [
    "Lonis, Cryptozoologist",
    "{G}{U}",
    "Legendary Creature — Snake Elf Scout",
    "1/2",
    "Whenever another nontoken creature you control enters, investigate.",
    "{T}, Sacrifice X Clues: Target opponent reveals the top X cards of their library. You may put a nonland permanent card with mana value X or less from among them onto the battlefield under your control. That player puts the rest on the bottom of their library in a random order."
  ]

def marvoDeepOperative : CardDef :=
  fromOracle [
    "Marvo, Deep Operative",
    "{3}{U}{B}",
    "Legendary Creature — Octopus Rogue",
    "1/8",
    "Whenever Marvo attacks, clash with defending player. (Each clashing player reveals the top card of their library, then puts that card on their choice of the top or bottom. A player wins if their card had a greater mana value.)",
    "Whenever you win a clash, draw a card. Then you may cast a spell from your hand with mana value 8 or less without paying its mana cost."
  ]

def masterOfDeath : CardDef :=
  fromOracle [
    "Master of Death",
    "{1}{U}{B}",
    "Creature — Zombie Wizard",
    "3/1",
    "When this creature enters, surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)",
    "At the beginning of your upkeep, if this card is in your graveyard, you may pay 1 life. If you do, return it to your hand."
  ]

def masterOfPearls : CardDef :=
  fromOracle [
    "Master of Pearls",
    "{1}{W}",
    "Creature — Human Monk",
    "2/2",
    "Morph {3}{W}{W} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its morph cost.)",
    "When this creature is turned face up, creatures you control get +2/+2 until end of turn."
  ]

def masteryOfTheUnseen : CardDef :=
  fromOracle [
    "Mastery of the Unseen",
    "{1}{W}",
    "Enchantment",
    "Whenever a permanent you control is turned face up, you gain 1 life for each creature you control.",
    "{3}{W}: Manifest the top card of your library. (Put it onto the battlefield face down as a 2/2 creature. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def mirkoObsessiveTheorist : CardDef :=
  fromOracle [
    "Mirko, Obsessive Theorist",
    "{1}{U}{B}",
    "Legendary Creature — Vampire Detective",
    "1/3",
    "Flying, vigilance",
    "Whenever you surveil, put a +1/+1 counter on Mirko.",
    "At the beginning of your end step, you may return target creature card with power less than Mirko's from your graveyard to the battlefield with a finality counter on it. (If it would die, exile it instead.)"
  ]

def missionBriefing : CardDef :=
  fromOracle [
    "Mission Briefing",
    "{U}{U}",
    "Instant",
    "Surveil 2, then choose an instant or sorcery card in your graveyard. You may cast it this turn. If that spell would be put into your graveyard, exile it instead. (To surveil 2, look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def mobVerdict : CardDef :=
  fromOracle [
    "Mob Verdict",
    "{2}{R}{R}",
    "Sorcery",
    "Secret council — Each player secretly votes for another player, then those votes are revealed. For each vote an opponent received, Mob Verdict deals 2 damage to that player and each creature that player controls. For each vote you received, draw a card."
  ]

def morskaUnderseaSleuth : CardDef :=
  fromOracle [
    "Morska, Undersea Sleuth",
    "{G}{W}{U}",
    "Legendary Creature — Vedalken Fish Detective",
    "2/3",
    "You have no maximum hand size.",
    "At the beginning of your upkeep, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Whenever you draw your second card each turn, put two +1/+1 counters on Morska."
  ]

def nantukoVigilante : CardDef :=
  fromOracle [
    "Nantuko Vigilante",
    "{3}{G}",
    "Creature — Insect Druid Mutant",
    "3/2",
    "Morph {1}{G} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its morph cost.)",
    "When this creature is turned face up, destroy target artifact or enchantment."
  ]

def necromancy : CardDef :=
  fromOracle [
    "Necromancy",
    "{2}{B}",
    "Enchantment",
    "You may cast this spell as though it had flash. If you cast it any time a sorcery couldn't have been cast, the controller of the permanent it becomes sacrifices it at the beginning of the next cleanup step.",
    "When this enchantment enters, if it's on the battlefield, it becomes an Aura with \"enchant creature put onto the battlefield with Necromancy.\" Put target creature card from a graveyard onto the battlefield under your control and attach this enchantment to it. When this enchantment leaves the battlefield, that creature's controller sacrifices it."
  ]

def nehebTheEternal : CardDef :=
  fromOracle [
    "Neheb, the Eternal",
    "{3}{R}{R}",
    "Legendary Creature — Zombie Minotaur Warrior",
    "4/6",
    "Afflict 3 (Whenever this creature becomes blocked, defending player loses 3 life.)",
    "At the beginning of each of your postcombat main phases, add {R} for each 1 life your opponents have lost this turn."
  ]

def nellyBorcaImpulsiveAccuser : CardDef :=
  fromOracle [
    "Nelly Borca, Impulsive Accuser",
    "{2}{R}{W}",
    "Legendary Creature — Human Detective",
    "2/4",
    "Vigilance",
    "Whenever Nelly Borca attacks, suspect target creature. Then goad all suspected creatures. (A suspected creature has menace and can't block.)",
    "Whenever one or more creatures an opponent controls deal combat damage to one or more of your opponents, you and the controller of those creatures each draw a card."
  ]

def notionRain : CardDef :=
  fromOracle [
    "Notion Rain",
    "{1}{U}{B}",
    "Sorcery",
    "Surveil 2, then draw two cards. Notion Rain deals 2 damage to you. (To surveil 2, look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def obscuringAether : CardDef :=
  fromOracle [
    "Obscuring Aether",
    "{G}",
    "Enchantment",
    "Face-down creature spells you cast cost {1} less to cast.",
    "{1}{G}: Turn this enchantment face down. (It becomes a 2/2 creature.)"
  ]

def onTheTrail : CardDef :=
  fromOracle [
    "On the Trail",
    "{1}{G}",
    "Enchantment",
    "Whenever you draw your second card each turn, you may put a land card from your hand onto the battlefield tapped."
  ]

def ongoingInvestigation : CardDef :=
  fromOracle [
    "Ongoing Investigation",
    "{1}{U}",
    "Enchantment",
    "Whenever one or more creatures you control deal combat damage to a player, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "{1}{G}, Exile a creature card from your graveyard: Investigate. You gain 2 life."
  ]

def orzhovAdvokist : CardDef :=
  fromOracle [
    "Orzhov Advokist",
    "{2}{W}",
    "Creature — Human Advisor",
    "1/4",
    "At the beginning of your upkeep, each player may put two +1/+1 counters on a creature they control. If a player does, creatures that player controls can't attack you or planeswalkers you control until your next turn."
  ]

def otherworldlyEscort : CardDef :=
  fromOracle [
    "Otherworldly Escort",
    "{3}{W}",
    "Creature — Human Detective",
    "4/3",
    "Flash",
    "When this creature dies, if it's not a Spirit, return it to the battlefield under its owner's control with four charge counters on it. It's a Spirit Detective. (It's no longer a Human.)",
    "{1}{W}, {T}, Remove a charge counter from this creature: Destroy target creature that dealt damage to you this turn."
  ]

def overseerOfTheDamned : CardDef :=
  fromOracle [
    "Overseer of the Damned",
    "{5}{B}{B}",
    "Creature — Demon",
    "5/5",
    "Flying",
    "When this creature enters, you may destroy target creature.",
    "Whenever a nontoken creature an opponent controls dies, create a tapped 2/2 black Zombie creature token."
  ]

def panopticProjektor : CardDef :=
  fromOracle [
    "Panoptic Projektor",
    "{4}",
    "Artifact",
    "{T}: The next face-down creature spell you cast this turn costs {3} less to cast.",
    "If turning a face-down permanent face up causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

def pileOn : CardDef :=
  fromOracle [
    "Pile On",
    "{3}{B}",
    "Instant",
    "Convoke (Your creatures can help cast this spell. Each creature you tap while casting this spell pays for {1} or one mana of that creature's color.)",
    "Destroy target creature or planeswalker. Surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def portOfKarfell : CardDef :=
  fromOracle [
    "Port of Karfell",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U}.",
    "{3}{U}{B}{B}, {T}, Sacrifice this land: Mill four cards, then return a creature card from your graveyard to the battlefield tapped. (To mill a card, put the top card of your library into your graveyard.)"
  ]

def priceOfFame : CardDef :=
  fromOracle [
    "Price of Fame",
    "{3}{B}",
    "Instant",
    "This spell costs {2} less to cast if it targets a legendary creature.",
    "Destroy target creature.",
    "Surveil 2. (Look at the top two cards of your library, then put any number of them into your graveyard and the rest on top of your library in any order.)"
  ]

def printlifterOoze : CardDef :=
  fromOracle [
    "Printlifter Ooze",
    "{1}{G}",
    "Creature — Ooze",
    "2/2",
    "Deathtouch",
    "Whenever this creature or another creature you control is turned face up, create a 0/0 green Ooze creature token with trample. The token enters with X +1/+1 counters on it, where X is the number of other creatures you control.",
    "Disguise {3}{G}"
  ]

def prisonersDilemma : CardDef :=
  fromOracle [
    "Prisoner's Dilemma",
    "{3}{R}{R}",
    "Sorcery",
    "Each opponent secretly chooses silence or snitch, then the choices are revealed. If each opponent chose silence, Prisoner's Dilemma deals 4 damage to each of them. If each opponent chose snitch, Prisoner's Dilemma deals 8 damage to each of them. Otherwise, Prisoner's Dilemma deals 12 damage to each opponent who chose silence.",
    "Flashback {5}{R}{R}"
  ]

def ransomNote : CardDef :=
  fromOracle [
    "Ransom Note",
    "{1}",
    "Artifact — Clue",
    "When this artifact enters, surveil 1.",
    "{2}, Sacrifice this artifact: Choose one —",
    "• Cloak the top card of your library.",
    "• Goad target creature.",
    "• Draw a card."
  ]

def ravenousChupacabra : CardDef :=
  fromOracle [
    "Ravenous Chupacabra",
    "{2}{B}{B}",
    "Creature — Beast Horror",
    "2/2",
    "When this creature enters, destroy target creature an opponent controls."
  ]

def riteOfTheRagingStorm : CardDef :=
  fromOracle [
    "Rite of the Raging Storm",
    "{3}{R}{R}",
    "Enchantment",
    "Creatures named Lightning Rager can't attack you or planeswalkers you control.",
    "At the beginning of each player's upkeep, that player creates a 5/1 red Elemental creature token named Lightning Rager. It has trample, haste, and \"At the beginning of the end step, sacrifice this token.\""
  ]

def riverOfTears : CardDef :=
  fromOracle [
    "River of Tears",
    "Land",
    "{T}: Add {U}. If you played a land this turn, add {B} instead."
  ]

def rootElemental : CardDef :=
  fromOracle [
    "Root Elemental",
    "{4}{G}{G}",
    "Creature — Elemental",
    "6/5",
    "Morph {5}{G}{G} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its morph cost.)",
    "When this creature is turned face up, you may put a creature card from your hand onto the battlefield."
  ]

def saltRoadAmbushers : CardDef :=
  fromOracle [
    "Salt Road Ambushers",
    "{3}{G}",
    "Creature — Dog Warrior",
    "3/3",
    "Whenever another permanent you control is turned face up, if it's a creature, put two +1/+1 counters on it.",
    "Megamorph {3}{G}{G} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its megamorph cost and put a +1/+1 counter on it.)"
  ]

def sarythTheVipersFang : CardDef :=
  fromOracle [
    "Saryth, the Viper's Fang",
    "{2}{G}{G}",
    "Legendary Creature — Human Warlock",
    "3/4",
    "Other tapped creatures you control have deathtouch.",
    "Other untapped creatures you control have hexproof.",
    "{1}, {T}: Untap another target creature or land you control."
  ]

def sealOfCleansing : CardDef :=
  fromOracle [
    "Seal of Cleansing",
    "{1}{W}",
    "Enchantment",
    "Sacrifice this enchantment: Destroy target artifact or enchantment."
  ]

def selflessSquire : CardDef :=
  fromOracle [
    "Selfless Squire",
    "{3}{W}",
    "Creature — Human Soldier",
    "1/1",
    "Flash",
    "When this creature enters, prevent all damage that would be dealt to you this turn.",
    "Whenever damage that would be dealt to you is prevented, put that many +1/+1 counters on this creature."
  ]

def sereneSleuth : CardDef :=
  fromOracle [
    "Serene Sleuth",
    "{1}{W}",
    "Creature — Human Detective",
    "2/2",
    "When this creature enters, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "At the beginning of combat on your turn, investigate for each goaded creature you control. Then each creature you control is no longer goaded."
  ]

def showstoppingSurprise : CardDef :=
  fromOracle [
    "Showstopping Surprise",
    "{3}{R}{R}",
    "Instant",
    "Choose target creature you control. Turn it face up if it's face down. Then it deals damage equal to its power to each other creature."
  ]

def sinisterStarfish : CardDef :=
  fromOracle [
    "Sinister Starfish",
    "{1}{B}",
    "Creature — Starfish",
    "0/3",
    "{T}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def smugglersShare : CardDef :=
  fromOracle [
    "Smuggler's Share",
    "{2}{W}",
    "Enchantment",
    "At the beginning of each end step, draw a card for each opponent who drew two or more cards this turn, then create a Treasure token for each opponent who had two or more lands enter the battlefield under their control this turn."
  ]

def sophiaDoggedDetective : CardDef :=
  fromOracle [
    "Sophia, Dogged Detective",
    "{1}{G}{W}{U}",
    "Legendary Creature — Human Detective",
    "3/4",
    "When Sophia enters, create Tiny, a legendary 2/2 green Dog Detective creature token with trample.",
    "{1}, Sacrifice an artifact token: Put a +1/+1 counter on each Dog you control.",
    "Whenever a Dog you control deals combat damage to a player, create a Food token, then investigate."
  ]

def soulSnare : CardDef :=
  fromOracle [
    "Soul Snare",
    "{W}",
    "Enchantment",
    "{W}, Sacrifice this enchantment: Exile target creature that's attacking you or a planeswalker you control."
  ]

def spectacularShowdown : CardDef :=
  fromOracle [
    "Spectacular Showdown",
    "{1}{R}",
    "Sorcery",
    "Put a double strike counter on target creature, then goad each creature that had a double strike counter put on it this way. (Until your next turn, those creatures attack each combat if able and attack a player other than you if able.)",
    "Overload {4}{R}{R}{R} (You may cast this spell for its overload cost. If you do, change \"target\" in its text to \"each.\")"
  ]

def sphinxOfTheSecondSun : CardDef :=
  fromOracle [
    "Sphinx of the Second Sun",
    "{6}{U}{U}",
    "Creature — Sphinx",
    "6/6",
    "Flying",
    "At the beginning of each of your postcombat main phases, there is an additional beginning phase after this phase. (The beginning phase includes the untap, upkeep, and draw steps.)"
  ]

def stalkingLeonin : CardDef :=
  fromOracle [
    "Stalking Leonin",
    "{2}{W}",
    "Creature — Cat Archer",
    "3/3",
    "When this creature enters, secretly choose an opponent.",
    "Reveal the player you chose: Exile target creature that's attacking you if it's controlled by the chosen player. Activate only once."
  ]

def takeTheBait : CardDef :=
  fromOracle [
    "Take the Bait",
    "{2}{R}{W}",
    "Instant",
    "Cast this spell only during combat on an opponent's turn.",
    "Prevent all combat damage that would be dealt to you and planeswalkers you control this turn. Untap all attacking creatures and goad them. After this phase, there is an additional combat phase."
  ]

def talismanOfUnity : CardDef :=
  fromOracle [
    "Talisman of Unity",
    "{2}",
    "Artifact",
    "{T}: Add {C}.",
    "{T}: Add {G} or {W}. This artifact deals 1 damage to you."
  ]

def tangletroveKelp : CardDef :=
  fromOracle [
    "Tangletrove Kelp",
    "{5}{U}{U}",
    "Artifact Creature — Clue Plant",
    "6/6",
    "Ward {2}",
    "At the beginning of each combat, other Clues you control become 6/6 Plant creatures in addition to their other types until end of turn.",
    "{2}, Sacrifice this creature: Draw a card."
  ]

def tesakJudithsHellhound : CardDef :=
  fromOracle [
    "Tesak, Judith's Hellhound",
    "{3}{R}",
    "Legendary Creature — Elemental Dog",
    "3/3",
    "Unleash (You may have this creature enter with a +1/+1 counter on it. It can't block as long as it has a +1/+1 counter on it.)",
    "Other Dogs you control have unleash.",
    "Creatures you control with counters on them have haste.",
    "Whenever Tesak attacks, add {R} for each attacking creature."
  ]

def tezzeretBetrayerOfFlesh : CardDef :=
  fromOracle [
    "Tezzeret, Betrayer of Flesh",
    "{2}{U}{U}",
    "Legendary Planeswalker — Tezzeret",
    "Loyalty: 4",
    "The first activated ability of an artifact you activate each turn costs {2} less to activate.",
    "+1: Draw two cards. Then discard two cards unless you discard an artifact card.",
    "−2: Target artifact becomes an artifact creature. If it isn't a Vehicle, it has base power and toughness 4/4.",
    "−6: You get an emblem with \"Whenever an artifact you control becomes tapped, draw a card.\""
  ]

def theloniteHermit : CardDef :=
  fromOracle [
    "Thelonite Hermit",
    "{3}{G}",
    "Creature — Elf Shaman",
    "1/1",
    "All Saprolings get +1/+1.",
    "Morph {3}{G}{G} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its morph cost.)",
    "When this creature is turned face up, create four 1/1 green Saproling creature tokens."
  ]

def thoughtboundPhantasm : CardDef :=
  fromOracle [
    "Thoughtbound Phantasm",
    "{U}",
    "Creature — Spirit",
    "2/2",
    "Defender",
    "Whenever you surveil, put a +1/+1 counter on this creature.",
    "As long as this creature has three or more +1/+1 counters on it, it can attack as though it didn't have defender."
  ]

def tocasiasDigSite : CardDef :=
  fromOracle [
    "Tocasia's Dig Site",
    "Land",
    "{T}: Add {C}.",
    "{3}, {T}: Surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def trueIdentity : CardDef :=
  fromOracle [
    "True Identity",
    "{1}{W}",
    "Enchantment",
    "Whenever this enchantment or another permanent you control is turned face up, scry 1, then draw a card. This ability triggers only once each turn.",
    "Disguise {W} (You may cast this card face down for {3} as a 2/2 creature with ward {2}. Turn it face up any time for its disguise cost.)"
  ]

def twilightProphet : CardDef :=
  fromOracle [
    "Twilight Prophet",
    "{2}{B}{B}",
    "Creature — Vampire Cleric",
    "2/4",
    "Flying",
    "Ascend (If you control ten or more permanents, you get the city's blessing for the rest of the game.)",
    "At the beginning of your upkeep, if you have the city's blessing, reveal the top card of your library and put it into your hand. Each opponent loses X life and you gain X life, where X is that card's mana value."
  ]

def uginsMastery : CardDef :=
  fromOracle [
    "Ugin's Mastery",
    "{4}",
    "Enchantment",
    "Whenever you cast a colorless creature spell, manifest the top card of your library. (Put it onto the battlefield face down as a 2/2 creature. Turn it face up any time for its mana cost if it's a creature card.)",
    "Whenever you attack with creatures with total power 6 or greater, you may turn a face-down creature you control face up."
  ]

def unexplainedAbsence : CardDef :=
  fromOracle [
    "Unexplained Absence",
    "{3}{W}",
    "Instant",
    "For each player, exile up to one target nonland permanent that player controls. For each permanent exiled this way, its controller cloaks the top card of their library. (To cloak a card, put it onto the battlefield face down as a 2/2 creature with ward {2}. Turn it face up any time for its mana cost if it's a creature card.)"
  ]

def unshakableTail : CardDef :=
  fromOracle [
    "Unshakable Tail",
    "{2}{B}",
    "Creature — Zombie Detective",
    "3/2",
    "When this creature enters and at the beginning of your upkeep, surveil 1.",
    "Whenever one or more creature cards are put into your graveyard from your library, investigate. (Create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "{2}, Sacrifice a Clue: Return this card from your graveyard to your hand."
  ]

def veiledAscension : CardDef :=
  fromOracle [
    "Veiled Ascension",
    "{3}{W}",
    "Enchantment",
    "When this enchantment enters, put a flying counter on each face-down creature you control.",
    "Face-down creatures you control enter with a flying counter on them.",
    "At the beginning of your upkeep, you may cloak the top card of your library."
  ]

def vowOfDuty : CardDef :=
  fromOracle [
    "Vow of Duty",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2, has vigilance, and can't attack you or planeswalkers you control."
  ]

def vowOfLightning : CardDef :=
  fromOracle [
    "Vow of Lightning",
    "{2}{R}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +2/+2, has first strike, and can't attack you or planeswalkers you control."
  ]

def watcherOfHours : CardDef :=
  fromOracle [
    "Watcher of Hours",
    "{5}{U}",
    "Creature — Sphinx",
    "6/6",
    "Flying, ward {3}",
    "Whenever you remove a time counter from this card while it's exiled, surveil 1.",
    "Suspend 6—{1}{U} (Rather than cast this card from your hand, you may pay {1}{U} and exile it with six time counters on it. At the beginning of your upkeep, remove a time counter. When the last is removed, you may cast it without paying its mana cost. It has haste.)"
  ]

def wavesifter : CardDef :=
  fromOracle [
    "Wavesifter",
    "{3}{G}{U}",
    "Creature — Elemental",
    "3/2",
    "Flying",
    "When this creature enters, investigate twice. (To investigate, create a Clue token. It's an artifact with \"{2}, Sacrifice this token: Draw a card.\")",
    "Evoke {G}{U} (You may cast this spell for its evoke cost. If you do, it's sacrificed when it enters.)"
  ]

def whisperingSnitch : CardDef :=
  fromOracle [
    "Whispering Snitch",
    "{1}{B}",
    "Creature — Vampire Rogue",
    "1/3",
    "Whenever you surveil for the first time each turn, this creature deals 1 damage to each opponent and you gain 1 life."
  ]

def windbornMuse : CardDef :=
  fromOracle [
    "Windborn Muse",
    "{3}{W}",
    "Creature — Spirit",
    "2/3",
    "Flying",
    "Creatures can't attack you unless their controller pays {2} for each creature they control that's attacking you."
  ]

def zoeticCavern : CardDef :=
  fromOracle [
    "Zoetic Cavern",
    "Land",
    "{T}: Add {C}.",
    "Morph {2} (You may cast this card face down as a 2/2 creature for {3}. Turn it face up any time for its morph cost.)"
  ]

def murdersAtKarlovManorCommanderCards : Array CardDef := #[
  academyManufactor, accessTunnel, adrixAndNevTwincasters, aerialExtortionist,
  agitatorAnt, ainokSurvivalist, akromaAngelOfFury, alandraSkyDreamer,
  amphinMutineer, ancientStoneIdol, angelOfTheRuins, animateDead,
  anyaMercilessAngel, arcaneSignet, armedWithProof, ashBarrens,
  ashcloudPhoenix, austereCommand, azoriusChancery, azoriusSignet,
  balefulStrix, beastWhisperer, bennieBracksZoologist, blackSunsZenith,
  bloodthirstyBlade, bojukaBog, boltbender, borosGarrison,
  borosReckoner, brainstorm, brashTaunter, broodhatchNantuko,
  canopyVista, caseOfTheShiftingVisage, castleArdenvale, chaosWarp,
  charnelSerenade, chokedEstuary, chulaneTellerOfTales, cinderGlade,
  comeuppance, commandTower, confirmSuspicions, conniveConcoct,
  consider, copyCatchers, counterpoint, curate,
  curseOfOpulence, darienKingOfKjeldor, darkwaterCatacombs, deathmistRaptor,
  decimate, deepAnalysis, deflectingPalm, denProtector,
  detectiveOfTheMonth, dimirAqueduct, dimirSignet, dimirSpybug,
  discoveryDispersal, disinformationCampaign, disorderInTheCourt, disruptDecorum,
  doggedDetective, doomWhisperer, dreamEater, drownyardTemple,
  duelistsHeritage, duskDawn, duskanaTheRageMother, elspethSunsChampion,
  enhancedSurveillance, epharasDispersal, erdwalIlluminator, esixFractalBloom,
  etaliPrimalStorm, etherealInvestigator, everflowingChalice, exaltedAngel,
  exoticOrchard, experimentTwelve, eyeOfDuskmantle, farewell,
  featherRadiantArbiter, fellTheMighty, fellwarStone, fetidPools,
  fiendishDuo, finalWordPhantom, finaleOfRevelation, followTheBodies,
  forebodingSteamboat, fortifiedVillage, frontierWarmonger, fumigate,
  furycalmSnarl, gameTrail, ghostlyPrison, gideonsSacrifice,
  giselaBladeOfGoldnight, grafMole, graveTitan, gruulTurf,
  havocEater, hiddenDragonslayer, hoodedHydra, hornetQueen,
  hostileDesert, hotPursuit, hydroidKrasis, idolOfOblivion,
  immortalObligation, imperialHellkite, innocuousResearcher, inspiringStatuary,
  irrigatedFarmland, jeskasWill, jolraelMwonvuliRecluse, jungleShrine,
  junkWinder, kappaCannoneer, kaustEyesOfTheGlade, kazuulTyrantOfTheCliffs,
  keeperOfTheAccord, kessigWolfRun, kherKeep, killerService,
  knowledgeIsPower, komaCosmosSerpent, krosanCloudscraper, krosanColossus,
  krosanVerge, labyrinthOfSkophos, lazavTheMultifarious, lifecraftersBestiary,
  lonelySandbar, lonisCryptozoologist, loranOfTheThirdPath, martialImpetus,
  marvoDeepOperative, massacreWurm, masterOfDeath, masterOfPearls,
  masteryOfTheUnseen, mechanizedProduction, merchantOfTruth, mindStone,
  mirkoObsessiveTheorist, mirrorEntity, missionBriefing, mobVerdict,
  morskaUnderseaSleuth, mossfireValley, mosswortBridge, mulldrifter,
  myriadLandscape, mysticSanctuary, nadirKraken, nantukoVigilante,
  naturesLore, necromancy, needleSpires, nehebTheEternal,
  nellyBorcaImpulsiveAccuser, nettlecyst, nightveilSprite, notionRain,
  obscuringAether, ohranFrostfang, onTheTrail, ongoingInvestigation,
  organicExtinction, orzhovAdvokist, otherworldlyEscort, otherworldlyGaze,
  overseerOfTheDamned, panopticProjektor, pathOfAncestry, pathToExile,
  phyrexianArena, phyrexianMetamorph, pileOn, portOfKarfell,
  prairieStream, priceOfFame, printlifterOoze, prisonersDilemma,
  promiseOfLoyalty, psychosisCrawler, ransomNote, ravenousChupacabra,
  reanimate, redemptionArc, reliquaryTower, returnOfTheWildspeaker,
  riseOfTheDarkRealms, riteOfTheRagingStorm, riverOfTears, roguesPassage,
  rootElemental, sacredPeaks, sakuraTribeElder, saltRoadAmbushers,
  sarythTheVipersFang, scatteredGroves, scavengerGrounds, scourgeOfTheThrone,
  scrollOfFate, sealOfCleansing, searchThePremises, seasideCitadel,
  secludedSteppe, seedbornMuse, selesnyaSanctuary, selflessSquire,
  selvalaExplorerReturned, sereneSleuth, sevinnesReclamation, shelteredThicket,
  shimmerDragon, shinyImpetus, showstoppingSurprise, shriekmaw,
  shrineOfTheForsakenGods, sidarKondoOfJamuraa, simicGrowthChamber, simicSignet,
  sinisterStarfish, skycloudExpanse, slayersStronghold, smugglersShare,
  solRing, solemnSimulacrum, sophiaDoggedDetective, soulSnare,
  spectacularShowdown, sphinxOfTheSecondSun, spireOfIndustry, stalkingLeonin,
  steelHellkite, sunTitan, sungrassPrairie, sunhomeFortressOfTheLegion,
  sunkenHollow, swordsToPlowshares, syrKonradTheGrim, taintedIsle,
  takeTheBait, talismanOfConviction, talismanOfCuriosity, talismanOfDominance,
  talismanOfProgress, talismanOfUnity, tangletroveKelp, teferisAgelessInsight,
  templeOfAbandon, templeOfEnlightenment, templeOfMystery, templeOfPlenty,
  templeOfTheFalseGod, templeOfTriumph, temurWarShaman, tesakJudithsHellhound,
  tezzeretBetrayerOfFlesh, theloniteHermit, thoughtMonitor, thoughtVessel,
  thoughtboundPhantasm, threeVisits, throneOfTheHighCity, tirelessTracker,
  tocasiasDigSite, tomeOfLegends, toskiBearerOfSecrets, toxicDeluge,
  trailOfMystery, tranquilThicket, troubleInPairs, trueIdentity,
  twilightProphet, uginsMastery, ulvenwaldMysteries, unexplainedAbsence,
  unshakableTail, veiledAscension, vengefulAncestor, vizierOfManyFaces,
  vowOfDuty, vowOfLightning, wallOfOmens, warRoom,
  watcherOfHours, wavesifter, welcomingVampire, whirlerRogue,
  whisperingSnitch, whisperwoodElemental, wildGrowth, wildernessReclamation,
  windbornMuse, windsOfRath, yedoraGraveGardener, zoeticCavern
]

end Mtg.Engine.Catalog
