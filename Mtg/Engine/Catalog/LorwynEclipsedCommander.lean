import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Lorwyn Eclipsed Commander catalog

Oracle characteristics for every unique card in *Lorwyn Eclipsed Commander* (ECC).
Each new card is defined by its official Gatherer Oracle text, and every rules
line is modeled: no card keeps a line as printed text. Reprints already defined
in earlier catalog modules are reused directly.

Source: Gatherer set `ECC` (https://gatherer.wizards.com/sets/ECC; 170 English
printings deduplicating to 150 unique Oracle cards). When Scryfall does not
match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aberrantReturn : CardDef :=
  fromOracle [
    "Aberrant Return",
    "{4}{B}{B}",
    "Sorcery",
    "Put one, two, or three target creature cards from graveyards onto the battlefield under your control. Each of them enters with an additional -1/-1 counter on it."
  ]

def abundantCountryside : CardDef :=
  fromOracle [
    "Abundant Countryside",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color. Spend this mana only to cast a creature spell.",
    "{6}, {T}: Create a 1/1 colorless Shapeshifter creature token with changeling. (It's every creature type.)"
  ]

def abundantGrowth : CardDef :=
  fromOracle [
    "Abundant Growth",
    "{G}",
    "Enchantment — Aura",
    "Enchant land",
    "When this Aura enters, draw a card.",
    "Enchanted land has \"{T}: Add one mana of any color.\""
  ]

def ancientZiggurat : CardDef :=
  fromOracle [
    "Ancient Ziggurat",
    "Land",
    "{T}: Add one mana of any color. Spend this mana only to cast a creature spell."
  ]

def archfiendOfIfnir : CardDef :=
  fromOracle [
    "Archfiend of Ifnir",
    "{3}{B}{B}",
    "Creature — Demon",
    "5/4",
    "Flying",
    "Whenever you cycle or discard another card, put a -1/-1 counter on each creature your opponents control.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def ashlingTheLimitless : CardDef :=
  fromOracle [
    "Ashling, the Limitless",
    "{2}{R}",
    "Legendary Creature — Elemental Sorcerer",
    "2/3",
    "Elemental permanent spells you cast from your hand gain evoke {4} as you cast them. (If you cast a spell for its evoke cost, it's sacrificed when it enters.)",
    "Whenever you sacrifice a nontoken Elemental, create a token that's a copy of it. The token gains haste until end of turn. At the beginning of your next end step, sacrifice it unless you pay {W}{U}{B}{R}{G}."
  ]

def auntieOolCursewretch : CardDef :=
  fromOracle [
    "Auntie Ool, Cursewretch",
    "{1}{B}{R}{G}",
    "Legendary Creature — Goblin Warlock",
    "4/4",
    "Ward—Blight 2. (To blight 2, a player puts two -1/-1 counters on a creature they control.)",
    "Whenever one or more -1/-1 counters are put on a creature, draw a card if you control that creature. If you don't control it, its controller loses 1 life."
  ]

def avengerOfZendikar : CardDef :=
  fromOracle [
    "Avenger of Zendikar",
    "{5}{G}{G}",
    "Creature — Elemental",
    "5/5",
    "When this creature enters, create a 0/1 green Plant creature token for each land you control.",
    "Landfall — Whenever a land you control enters, you may put a +1/+1 counter on each Plant creature you control."
  ]

def baneOfProgress : CardDef :=
  fromOracle [
    "Bane of Progress",
    "{4}{G}{G}",
    "Creature — Elemental",
    "2/2",
    "When this creature enters, destroy all artifacts and enchantments. Put a +1/+1 counter on this creature for each permanent destroyed this way."
  ]

def belonging : CardDef :=
  fromOracle [
    "Belonging",
    "{5}{W}",
    "Creature — Elemental Incarnation",
    "6/6",
    "When this creature enters, create three 1/1 colorless Shapeshifter creature tokens with changeling. (They're every creature type.)",
    "Encore {6}{W}{W} ({6}{W}{W}, Exile this card from your graveyard: For each opponent, create a token copy that attacks that opponent this turn if able. They gain haste. Sacrifice them at the beginning of the next end step. Activate only as a sorcery.)"
  ]

def bindingTheOldGods : CardDef :=
  fromOracle [
    "Binding the Old Gods",
    "{2}{B}{G}",
    "Enchantment — Saga",
    "(As this Saga enters and after your draw step, add a lore counter. Sacrifice after III.)",
    "I — Destroy target nonland permanent an opponent controls.",
    "II — Search your library for a Forest card, put it onto the battlefield tapped, then shuffle.",
    "III — Creatures you control gain deathtouch until end of turn."
  ]

def blackSunsZenith : CardDef :=
  fromOracle [
    "Black Sun's Zenith",
    "{X}{B}{B}",
    "Sorcery",
    "Put X -1/-1 counters on each creature. Shuffle Black Sun's Zenith into its owner's library."
  ]

def blowflyInfestation : CardDef :=
  fromOracle [
    "Blowfly Infestation",
    "{2}{B}",
    "Enchantment",
    "Whenever a creature dies, if it had a -1/-1 counter on it, put a -1/-1 counter on target creature."
  ]

def carnifexDemon : CardDef :=
  fromOracle [
    "Carnifex Demon",
    "{4}{B}{B}",
    "Creature — Phyrexian Demon",
    "6/6",
    "Flying",
    "This creature enters with two -1/-1 counters on it.",
    "{B}, Remove a -1/-1 counter from this creature: Put a -1/-1 counter on each other creature."
  ]

def catharticPyre : CardDef :=
  fromOracle [
    "Cathartic Pyre",
    "{1}{R}",
    "Instant",
    "Choose one —",
    "• Cathartic Pyre deals 3 damage to target creature or planeswalker.",
    "• Discard up to two cards, then draw that many cards."
  ]

def cavalierOfThorns : CardDef :=
  fromOracle [
    "Cavalier of Thorns",
    "{2}{G}{G}{G}",
    "Creature — Elemental Knight",
    "5/6",
    "Reach",
    "When this creature enters, reveal the top five cards of your library. Put a land card from among them onto the battlefield and the rest into your graveyard.",
    "When this creature dies, you may exile it. If you do, put another target card from your graveyard on top of your library."
  ]

def channelerInitiate : CardDef :=
  fromOracle [
    "Channeler Initiate",
    "{1}{G}",
    "Creature — Human Druid",
    "3/4",
    "When this creature enters, put three -1/-1 counters on target creature you control.",
    "{T}, Remove a -1/-1 counter from this creature: Add one mana of any color."
  ]

def chimilTheInnerSun : CardDef :=
  fromOracle [
    "Chimil, the Inner Sun",
    "{6}",
    "Legendary Artifact",
    "Spells you control can't be countered.",
    "At the beginning of your end step, discover 5. (Exile cards from the top of your library until you exile a nonland card with mana value 5 or less. Cast it without paying its mana cost or put it into your hand. Put the rest on the bottom in a random order.)"
  ]

def contagionClasp : CardDef :=
  fromOracle [
    "Contagion Clasp",
    "{2}",
    "Artifact",
    "When this artifact enters, put a -1/-1 counter on target creature.",
    "{4}, {T}: Proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def creamOfTheCrop : CardDef :=
  fromOracle [
    "Cream of the Crop",
    "{1}{G}",
    "Enchantment",
    "Whenever a creature you control enters, you may look at the top X cards of your library, where X is that creature's power. If you do, put one of those cards on top of your library and the rest on the bottom of your library in any order."
  ]

def descendantsFury : CardDef :=
  fromOracle [
    "Descendants' Fury",
    "{3}{R}",
    "Enchantment",
    "Whenever one or more creatures you control deal combat damage to a player, you may sacrifice one of them. If you do, reveal cards from the top of your library until you reveal a creature card that shares a creature type with the sacrificed creature. Put that card onto the battlefield and the rest on the bottom of your library in a random order."
  ]

def distantMelody : CardDef :=
  fromOracle [
    "Distant Melody",
    "{3}{U}",
    "Sorcery",
    "Choose a creature type. Draw a card for each permanent you control of that type."
  ]

def dreadTiller : CardDef :=
  fromOracle [
    "Dread Tiller",
    "{1}{B}{G}",
    "Artifact Creature — Scarecrow",
    "2/4",
    "When this creature enters, put a -1/-1 counter on target creature.",
    "Whenever a creature with a -1/-1 counter on it dies, you may put a land card from your hand or graveyard onto the battlefield tapped."
  ]

def duskUrchins : CardDef :=
  fromOracle [
    "Dusk Urchins",
    "{2}{B}",
    "Creature — Ouphe",
    "4/3",
    "Whenever this creature attacks or blocks, put a -1/-1 counter on it.",
    "When this creature dies, draw a card for each -1/-1 counter on it."
  ]

def elementalSpectacle : CardDef :=
  fromOracle [
    "Elemental Spectacle",
    "{5}{G}",
    "Sorcery",
    "Vivid — Create a number of 5/5 red and green Elemental creature tokens equal to the number of colors among permanents you control. Then you gain life equal to the number of creatures you control."
  ]

def eventidesShadow : CardDef :=
  fromOracle [
    "Eventide's Shadow",
    "{4}{B}",
    "Sorcery",
    "Remove any number of counters from among permanents on the battlefield. You draw cards and lose life equal to the number of counters removed this way."
  ]

def everlastingTorment : CardDef :=
  fromOracle [
    "Everlasting Torment",
    "{2}{B/R}",
    "Enchantment",
    "Players can't gain life.",
    "Damage can't be prevented.",
    "All damage is dealt as though its source had wither. (A source with wither deals damage to creatures in the form of -1/-1 counters.)"
  ]

def evolutionSage : CardDef :=
  fromOracle [
    "Evolution Sage",
    "{2}{G}",
    "Creature — Elf Druid",
    "3/2",
    "Landfall — Whenever a land you control enters, proliferate. (Choose any number of permanents and/or players, then give each another counter of each kind already there.)"
  ]

def faeburrowElder : CardDef :=
  fromOracle [
    "Faeburrow Elder",
    "{1}{G}{W}",
    "Creature — Treefolk Druid",
    "0/0",
    "Vigilance",
    "This creature gets +1/+1 for each color among permanents you control.",
    "{T}: For each color among permanents you control, add one mana of that color."
  ]

def ferraforYoungYew : CardDef :=
  fromOracle [
    "Ferrafor, Young Yew",
    "{6}{G}",
    "Legendary Creature — Treefolk Druid",
    "4/7",
    "When Ferrafor enters, create a number of 1/1 green Saproling creature tokens equal to the number of counters among creatures target player controls.",
    "{T}: Double the number of each kind of counter on target creature."
  ]

def fertileGround : CardDef :=
  fromOracle [
    "Fertile Ground",
    "{1}{G}",
    "Enchantment — Aura",
    "Enchant land",
    "Whenever enchanted land is tapped for mana, its controller adds an additional one mana of any color."
  ]

def fireCovenant : CardDef :=
  fromOracle [
    "Fire Covenant",
    "{1}{B}{R}",
    "Instant",
    "As an additional cost to cast this spell, pay X life.",
    "Fire Covenant deals X damage divided as you choose among any number of target creatures."
  ]

def flamekinVillage : CardDef :=
  fromOracle [
    "Flamekin Village",
    "Land",
    "As this land enters, you may reveal an Elemental card from your hand. If you don't, this land enters tapped.",
    "{T}: Add {R}.",
    "{R}, {T}: Target creature gains haste until end of turn."
  ]

def flourishingDefenses : CardDef :=
  fromOracle [
    "Flourishing Defenses",
    "{4}{G}",
    "Enchantment",
    "Whenever a -1/-1 counter is put on a creature, you may create a 1/1 green Elf Warrior creature token."
  ]

def foundationBreaker : CardDef :=
  fromOracle [
    "Foundation Breaker",
    "{3}{G}",
    "Creature — Elemental",
    "2/2",
    "When this creature enters, you may destroy target artifact or enchantment.",
    "Evoke {1}{G} (You may cast this spell for its evoke cost. If you do, it's sacrificed when it enters.)"
  ]

def frontierBivouac : CardDef :=
  fromOracle [
    "Frontier Bivouac",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G}, {U}, or {R}."
  ]

def garruksUprising : CardDef :=
  fromOracle [
    "Garruk's Uprising",
    "{2}{G}",
    "Enchantment",
    "When this enchantment enters, if you control a creature with power 4 or greater, draw a card.",
    "Creatures you control have trample. (Each of those creatures can deal excess combat damage to the player or planeswalker it's attacking.)",
    "Whenever a creature you control with power 4 or greater enters, draw a card."
  ]

def glissaSunslayer : CardDef :=
  fromOracle [
    "Glissa Sunslayer",
    "{1}{B}{G}",
    "Legendary Creature — Phyrexian Zombie Elf",
    "3/3",
    "First strike, deathtouch",
    "Whenever Glissa Sunslayer deals combat damage to a player, choose one —",
    "• You draw a card and lose 1 life.",
    "• Destroy target enchantment.",
    "• Remove up to three counters from target permanent."
  ]

def golgariRotFarm : CardDef :=
  fromOracle [
    "Golgari Rot Farm",
    "Land",
    "This land enters tapped.",
    "When this land enters, return a land you control to its owner's hand.",
    "{T}: Add {B}{G}."
  ]

def graveTitan : CardDef :=
  fromOracle [
    "Grave Titan",
    "{4}{B}{B}",
    "Creature — Giant",
    "6/6",
    "Deathtouch",
    "Whenever this creature enters or attacks, create two 2/2 black Zombie creature tokens."
  ]

def graveVenerations : CardDef :=
  fromOracle [
    "Grave Venerations",
    "{3}{B}",
    "Enchantment",
    "When this enchantment enters, you become the monarch.",
    "At the beginning of your end step, if you're the monarch, return up to one target creature card from your graveyard to your hand.",
    "Whenever a creature you control dies, each opponent loses 1 life and you gain 1 life."
  ]

def greenwardenOfMurasa : CardDef :=
  fromOracle [
    "Greenwarden of Murasa",
    "{4}{G}{G}",
    "Creature — Elemental",
    "5/4",
    "When this creature enters, you may return target card from your graveyard to your hand.",
    "When this creature dies, you may exile it. If you do, return target card from your graveyard to your hand."
  ]

def grimPoppet : CardDef :=
  fromOracle [
    "Grim Poppet",
    "{7}",
    "Artifact Creature — Scarecrow",
    "4/4",
    "This creature enters with three -1/-1 counters on it.",
    "Remove a -1/-1 counter from this creature: Put a -1/-1 counter on another target creature."
  ]

def gruulTurf : CardDef :=
  fromOracle [
    "Gruul Turf",
    "Land",
    "This land enters tapped.",
    "When this land enters, return a land you control to its owner's hand.",
    "{T}: Add {R}{G}."
  ]

def hapatraVizierOfPoisons : CardDef :=
  fromOracle [
    "Hapatra, Vizier of Poisons",
    "{B}{G}",
    "Legendary Creature — Human Cleric",
    "2/2",
    "Whenever Hapatra deals combat damage to a player, you may put a -1/-1 counter on target creature.",
    "Whenever you put one or more -1/-1 counters on a creature, create a 1/1 green Snake creature token with deathtouch."
  ]

def hauntingVoyage : CardDef :=
  fromOracle [
    "Haunting Voyage",
    "{4}{B}{B}",
    "Sorcery",
    "Choose a creature type. Return up to two creature cards of that type from your graveyard to the battlefield. If this spell was foretold, return all creature cards of that type from your graveyard to the battlefield instead.",
    "Foretell {5}{B}{B} (During your turn, you may pay {2} and exile this card from your hand face down. Cast it on a later turn for its foretell cost.)"
  ]

def hoardersGreed : CardDef :=
  fromOracle [
    "Hoarder's Greed",
    "{3}{B}",
    "Sorcery",
    "You lose 2 life and draw two cards, then clash with an opponent. If you win, repeat this process. (Each clashing player reveals the top card of their library, then puts that card on their choice of the top or bottom. A player wins if their card had a greater mana value.)"
  ]

def hoofprintsOfTheStag : CardDef :=
  fromOracle [
    "Hoofprints of the Stag",
    "{1}{W}",
    "Kindred Enchantment — Elemental",
    "Whenever you draw a card, you may put a hoofprint counter on this enchantment.",
    "{2}{W}, Remove four hoofprint counters from this enchantment: Create a 4/4 white Elemental creature token with flying. Activate only during your turn."
  ]

def hordeOfNotions : CardDef :=
  fromOracle [
    "Horde of Notions",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Elemental",
    "5/5",
    "Vigilance, trample, haste",
    "{W}{U}{B}{R}{G}: You may play target Elemental card from your graveyard without paying its mana cost."
  ]

def ifnirDeadlands : CardDef :=
  fromOracle [
    "Ifnir Deadlands",
    "Land — Desert",
    "{T}: Add {C}.",
    "{T}, Pay 1 life: Add {B}.",
    "{2}{B}{B}, {T}, Sacrifice a Desert: Put two -1/-1 counters on target creature an opponent controls. Activate only as a sorcery."
  ]

def ignobleHierarch : CardDef :=
  fromOracle [
    "Ignoble Hierarch",
    "{G}",
    "Creature — Goblin Shaman",
    "0/1",
    "Exalted (Whenever a creature you control attacks alone, that creature gets +1/+1 until end of turn.)",
    "{T}: Add {B}, {R}, or {G}."
  ]

def impulsivity : CardDef :=
  fromOracle [
    "Impulsivity",
    "{6}{R}",
    "Creature — Elemental Incarnation",
    "7/5",
    "When this creature enters, you may cast target instant or sorcery card from a graveyard without paying its mana cost. If that spell would be put into a graveyard, exile it instead.",
    "Encore {7}{R}{R} ({7}{R}{R}, Exile this card from your graveyard: For each opponent, create a token copy that attacks that opponent this turn if able. They gain haste. Sacrifice them at the beginning of the next end step. Activate only as a sorcery.)"
  ]

def incandescentSoulstoke : CardDef :=
  fromOracle [
    "Incandescent Soulstoke",
    "{2}{R}",
    "Creature — Elemental Shaman",
    "2/2",
    "Other Elemental creatures you control get +1/+1.",
    "{1}{R}, {T}: You may put an Elemental creature card from your hand onto the battlefield. That creature gains haste until end of turn. Sacrifice it at the beginning of the next end step."
  ]

def incrementalBlight : CardDef :=
  fromOracle [
    "Incremental Blight",
    "{3}{B}{B}",
    "Sorcery",
    "Put a -1/-1 counter on target creature, two -1/-1 counters on another target creature, and three -1/-1 counters on a third target creature."
  ]

def ingotChewer : CardDef :=
  fromOracle [
    "Ingot Chewer",
    "{4}{R}",
    "Creature — Elemental",
    "3/3",
    "When this creature enters, destroy target artifact.",
    "Evoke {R} (You may cast this spell for its evoke cost. If you do, it's sacrificed when it enters.)"
  ]

def jeganthaTheWellspring : CardDef :=
  fromOracle [
    "Jegantha, the Wellspring",
    "{4}{R/G}",
    "Legendary Creature — Elemental Elk",
    "5/5",
    "Companion — No card in your starting deck has more than one of the same mana symbol in its mana cost. (If this card is your chosen companion, you may put it into your hand from outside the game for {3} as a sorcery.)",
    "{T}: Add {W}{U}{B}{R}{G}. This mana can't be spent to pay generic mana costs."
  ]

def jubilation : CardDef :=
  fromOracle [
    "Jubilation",
    "{5}{G}",
    "Creature — Elemental Incarnation",
    "5/5",
    "When this creature enters, creatures you control get +2/+2 and gain trample until end of turn.",
    "Encore {7}{G}{G} ({7}{G}{G}, Exile this card from your graveyard: For each opponent, create a token copy that attacks that opponent this turn if able. They gain haste. Sacrifice them at the beginning of the next end step. Activate only as a sorcery.)"
  ]

def jungleShrine : CardDef :=
  fromOracle [
    "Jungle Shrine",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R}, {G}, or {W}."
  ]

def kindredSummons : CardDef :=
  fromOracle [
    "Kindred Summons",
    "{5}{G}{G}",
    "Instant",
    "Choose a creature type. Reveal cards from the top of your library until you reveal X creature cards of the chosen type, where X is the number of creatures you control of that type. Put those cards onto the battlefield, then shuffle the rest of the revealed cards into your library."
  ]

def kodamasReach : CardDef :=
  fromOracle [
    "Kodama's Reach",
    "{2}{G}",
    "Sorcery — Arcane",
    "Search your library for up to two basic land cards, reveal those cards, put one onto the battlefield tapped and the other into your hand, then shuffle."
  ]

def kulrathKnight : CardDef :=
  fromOracle [
    "Kulrath Knight",
    "{3}{B/R}{B/R}",
    "Creature — Elemental Knight",
    "3/3",
    "Flying",
    "Wither (This deals damage to creatures in the form of -1/-1 counters.)",
    "Creatures your opponents control with counters on them can't attack or block."
  ]

def lamentation : CardDef :=
  fromOracle [
    "Lamentation",
    "{5}{B}",
    "Creature — Elemental Incarnation",
    "5/4",
    "When this creature enters, destroy target creature an opponent controls. You gain 3 life.",
    "Encore {6}{B}{B} ({6}{B}{B}, Exile this card from your graveyard: For each opponent, create a token copy that attacks that opponent this turn if able. They gain haste. Sacrifice them at the beginning of the next end step. Activate only as a sorcery.)"
  ]

def lilianaDeathWielder : CardDef :=
  fromOracle [
    "Liliana, Death Wielder",
    "{5}{B}{B}",
    "Legendary Planeswalker — Liliana",
    "Loyalty: 5",
    "+2: Put a -1/-1 counter on up to one target creature.",
    "−3: Destroy target creature with a -1/-1 counter on it.",
    "−10: Return all creature cards from your graveyard to the battlefield."
  ]

def maelstromWanderer : CardDef :=
  fromOracle [
    "Maelstrom Wanderer",
    "{5}{G}{U}{R}",
    "Legendary Creature — Elemental",
    "7/5",
    "Creatures you control have haste.",
    "Cascade, cascade (When you cast this spell, exile cards from the top of your library until you exile a nonland card that costs less. You may cast it without paying its mana cost. Put the exiled cards on the bottom in a random order. Then do it again.)"
  ]

def massOfMysteries : CardDef :=
  fromOracle [
    "Mass of Mysteries",
    "{W}{U}{B}{R}{G}",
    "Legendary Creature — Elemental",
    "5/5",
    "First strike, vigilance, trample",
    "At the beginning of combat on your turn, another target Elemental you control gains myriad until end of turn. (Whenever it attacks, for each opponent other than defending player, you may create a token copy that's tapped and attacking that player or a planeswalker they control. Exile the tokens at end of combat.)"
  ]

def massacreGirlKnownKiller : CardDef :=
  fromOracle [
    "Massacre Girl, Known Killer",
    "{2}{B}{B}",
    "Legendary Creature — Human Assassin",
    "4/4",
    "Menace",
    "Creatures you control have wither. (They deal damage to creatures in the form of -1/-1 counters.)",
    "Whenever a creature an opponent controls dies, if its toughness was less than 1, draw a card."
  ]

def midnightBanshee : CardDef :=
  fromOracle [
    "Midnight Banshee",
    "{3}{B}{B}{B}",
    "Creature — Spirit",
    "5/5",
    "Wither (This deals damage to creatures in the form of -1/-1 counters.)",
    "At the beginning of your upkeep, put a -1/-1 counter on each nonblack creature."
  ]

def muldrothaTheGravetide : CardDef :=
  fromOracle [
    "Muldrotha, the Gravetide",
    "{3}{B}{G}{U}",
    "Legendary Creature — Elemental Avatar",
    "6/6",
    "During each of your turns, you may play a land and cast a permanent spell of each permanent type from your graveyard. (If a card has multiple permanent types, choose one as you play it.)"
  ]

def necroskitter : CardDef :=
  fromOracle [
    "Necroskitter",
    "{1}{B}{B}",
    "Creature — Elemental",
    "1/4",
    "Wither (This deals damage to creatures in the form of -1/-1 counters.)",
    "Whenever a creature an opponent controls with a -1/-1 counter on it dies, you may return that card to the battlefield under your control."
  ]

def nestingGrounds : CardDef :=
  fromOracle [
    "Nesting Grounds",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Move a counter from target permanent you control onto a second target permanent. Activate only as a sorcery."
  ]

def oftNabbedGoat : CardDef :=
  fromOracle [
    "Oft-Nabbed Goat",
    "{1}{B}",
    "Creature — Goat",
    "0/5",
    "{1}: Draw a card. Gain control of this creature and put a -1/-1 counter on it. Only your opponents may activate this ability and only as a sorcery.",
    "When this creature dies, if it had one or more -1/-1 counters on it, its owner draws that many cards and each other player loses that much life."
  ]

def omnathLocusOfRage : CardDef :=
  fromOracle [
    "Omnath, Locus of Rage",
    "{3}{R}{R}{G}{G}",
    "Legendary Creature — Elemental",
    "5/5",
    "Landfall — Whenever a land you control enters, create a 5/5 red and green Elemental creature token.",
    "Whenever Omnath or another Elemental you control dies, Omnath deals 3 damage to any target."
  ]

def omnathLocusOfTheRoil : CardDef :=
  fromOracle [
    "Omnath, Locus of the Roil",
    "{1}{G}{U}{R}",
    "Legendary Creature — Elemental",
    "3/3",
    "When Omnath enters, it deals damage to any target equal to the number of Elementals you control.",
    "Landfall — Whenever a land you control enters, put a +1/+1 counter on target Elemental you control. If you control eight or more lands, draw a card."
  ]

def opulentPalace : CardDef :=
  fromOracle [
    "Opulent Palace",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B}, {G}, or {U}."
  ]

def primalBeyond : CardDef :=
  fromOracle [
    "Primal Beyond",
    "Land",
    "As this land enters, you may reveal an Elemental card from your hand. If you don't, this land enters tapped.",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color. Spend this mana only to cast an Elemental spell or activate an ability of an Elemental."
  ]

def pucasCovenant : CardDef :=
  fromOracle [
    "Puca's Covenant",
    "{2}{G}",
    "Enchantment",
    "Whenever a creature you control with a counter on it dies, you may return another target permanent card with mana value less than or equal to the number of counters on that creature from your graveyard to your hand. Do this only once each turn."
  ]

def puppeteerClique : CardDef :=
  fromOracle [
    "Puppeteer Clique",
    "{3}{B}{B}",
    "Creature — Faerie Wizard",
    "3/2",
    "Flying",
    "When this creature enters, put target creature card from an opponent's graveyard onto the battlefield under your control. It gains haste. At the beginning of your next end step, exile it.",
    "Persist (When this creature dies, if it had no -1/-1 counters on it, return it to the battlefield under its owner's control with a -1/-1 counter on it.)"
  ]

def putrefy : CardDef :=
  fromOracle [
    "Putrefy",
    "{1}{B}{G}",
    "Instant",
    "Destroy target artifact or creature. It can't be regenerated."
  ]

def ragingRavine : CardDef :=
  fromOracle [
    "Raging Ravine",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R} or {G}.",
    "{2}{R}{G}: Until end of turn, this land becomes a 3/3 red and green Elemental creature with \"Whenever this creature attacks, put a +1/+1 counter on it.\" It's still a land."
  ]

def rakdosCarnarium : CardDef :=
  fromOracle [
    "Rakdos Carnarium",
    "Land",
    "This land enters tapped.",
    "When this land enters, return a land you control to its owner's hand.",
    "{T}: Add {B}{R}."
  ]

def realmwalker : CardDef :=
  fromOracle [
    "Realmwalker",
    "{2}{G}",
    "Creature — Shapeshifter",
    "2/3",
    "Changeling (This card is every creature type.)",
    "As this creature enters, choose a creature type.",
    "You may look at the top card of your library any time.",
    "You may cast creature spells of the chosen type from the top of your library."
  ]

def returnOfTheWildspeaker : CardDef :=
  fromOracle [
    "Return of the Wildspeaker",
    "{4}{G}",
    "Instant",
    "Choose one —",
    "• Draw cards equal to the greatest power among non-Human creatures you control.",
    "• Non-Human creatures you control get +3/+3 until end of turn."
  ]

def riveteersOverlook : CardDef :=
  fromOracle [
    "Riveteers Overlook",
    "Land",
    "When this land enters, sacrifice it. When you do, search your library for a basic Swamp, Mountain, or Forest card, put it onto the battlefield tapped, then shuffle and you gain 1 life."
  ]

def sandsteppeCitadel : CardDef :=
  fromOracle [
    "Sandsteppe Citadel",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W}, {B}, or {G}."
  ]

def selvalaHeartOfTheWilds : CardDef :=
  fromOracle [
    "Selvala, Heart of the Wilds",
    "{1}{G}{G}",
    "Legendary Creature — Elf Scout",
    "2/3",
    "Whenever another creature enters, its controller may draw a card if its power is greater than each other creature's power.",
    "{G}, {T}: Add X mana in any combination of colors, where X is the greatest power among creatures you control."
  ]

def shatterTheSky : CardDef :=
  fromOracle [
    "Shatter the Sky",
    "{2}{W}{W}",
    "Sorcery",
    "Each player who controls a creature with power 4 or greater draws a card. Then destroy all creatures."
  ]

def shelteredThicket : CardDef :=
  fromOracle [
    "Sheltered Thicket",
    "Land — Mountain Forest",
    "({T}: Add {R} or {G}.)",
    "This land enters tapped.",
    "Cycling {2} ({2}, Discard this card: Draw a card.)"
  ]

def shriekmaw : CardDef :=
  fromOracle [
    "Shriekmaw",
    "{4}{B}",
    "Creature — Elemental",
    "3/2",
    "Fear (This creature can't be blocked except by artifact creatures and/or black creatures.)",
    "When this creature enters, destroy target nonartifact, nonblack creature.",
    "Evoke {1}{B} (You may cast this spell for its evoke cost. If you do, it's sacrificed when it enters.)"
  ]

def sinisterGnarlbark : CardDef :=
  fromOracle [
    "Sinister Gnarlbark",
    "{2}{B}",
    "Creature — Treefolk Warlock",
    "0/4",
    "At the beginning of your end step, draw a card and blight 1. (Put a -1/-1 counter on a creature you control.)"
  ]

def skinrender : CardDef :=
  fromOracle [
    "Skinrender",
    "{2}{B}{B}",
    "Creature — Phyrexian Zombie",
    "3/3",
    "When this creature enters, put three -1/-1 counters on target creature."
  ]

def slithermuse : CardDef :=
  fromOracle [
    "Slithermuse",
    "{2}{U}{U}",
    "Creature — Elemental",
    "3/3",
    "When this creature leaves the battlefield, choose an opponent. If that player has more cards in hand than you, draw cards equal to the difference.",
    "Evoke {3}{U} (You may cast this spell for its evoke cost. If you do, it's sacrificed when it enters.)"
  ]

def smokebraider : CardDef :=
  fromOracle [
    "Smokebraider",
    "{1}{R}",
    "Creature — Elemental Shaman",
    "1/1",
    "{T}: Add two mana in any combination of colors. Spend this mana only to cast Elemental spells or activate abilities of Elementals."
  ]

def soulSnuffers : CardDef :=
  fromOracle [
    "Soul Snuffers",
    "{2}{B}{B}",
    "Creature — Elemental Shaman",
    "3/3",
    "When this creature enters, put a -1/-1 counter on each creature."
  ]

def springleafParade : CardDef :=
  fromOracle [
    "Springleaf Parade",
    "{X}{G}{G}",
    "Enchantment",
    "When this enchantment enters, create X 1/1 colorless Shapeshifter creature tokens with changeling. (They're every creature type.)",
    "Creature tokens you control have \"{T}: Add one mana of any color.\""
  ]

def subterfuge : CardDef :=
  fromOracle [
    "Subterfuge",
    "{4}{U}",
    "Creature — Elemental Incarnation",
    "3/5",
    "When this creature enters, target creature gains flying and \"Whenever this creature deals combat damage to a player, draw that many cards\" until end of turn.",
    "Encore {7}{U}{U} ({7}{U}{U}, Exile this card from your graveyard: For each opponent, create a token copy that attacks that opponent this turn if able. They gain haste. Sacrifice them at the beginning of the next end step. Activate only as a sorcery.)"
  ]

def theReaperKingNoMore : CardDef :=
  fromOracle [
    "The Reaper, King No More",
    "{2/B}{2/R}{2/G}",
    "Legendary Artifact Creature — Scarecrow",
    "3/3",
    "When The Reaper enters, put a -1/-1 counter on each of up to two target creatures.",
    "Whenever a creature an opponent controls with a -1/-1 counter on it dies, you may put that card onto the battlefield under your control. Do this only once each turn."
  ]

def theScorpionGod : CardDef :=
  fromOracle [
    "The Scorpion God",
    "{3}{B}{R}",
    "Legendary Creature — God",
    "6/5",
    "Whenever a creature with a -1/-1 counter on it dies, draw a card.",
    "{1}{B}{R}: Put a -1/-1 counter on another target creature.",
    "When The Scorpion God dies, return it to its owner's hand at the beginning of the next end step."
  ]

def timelessLotus : CardDef :=
  fromOracle [
    "Timeless Lotus",
    "{5}",
    "Legendary Artifact",
    "Timeless Lotus enters tapped.",
    "{T}: Add {W}{U}{B}{R}{G}."
  ]

def titanOfIndustry : CardDef :=
  fromOracle [
    "Titan of Industry",
    "{4}{G}{G}{G}",
    "Creature — Elemental",
    "7/7",
    "Reach, trample",
    "When this creature enters, choose two —",
    "• Destroy target artifact or enchantment.",
    "• Target player gains 5 life.",
    "• Create a 4/4 green Rhino Warrior creature token.",
    "• Put a shield counter on a creature you control."
  ]

def treeOfPerdition : CardDef :=
  fromOracle [
    "Tree of Perdition",
    "{3}{B}",
    "Creature — Plant",
    "0/13",
    "Defender",
    "{T}: Exchange target opponent's life total with this creature's toughness."
  ]

def vernalSovereign : CardDef :=
  fromOracle [
    "Vernal Sovereign",
    "{4}{G}{W}",
    "Creature — Elemental Elk",
    "4/4",
    "Whenever this creature enters or attacks, create a green and white Elemental creature token with \"This token's power and toughness are each equal to the number of creatures you control.\""
  ]

def villagePillagers : CardDef :=
  fromOracle [
    "Village Pillagers",
    "{3}{R}{R}",
    "Creature — Goblin Warrior",
    "5/5",
    "Wither (This deals damage to creatures in the form of -1/-1 counters.)",
    "When this creature enters, it deals 1 damage to each creature your opponents control.",
    "Whenever a creature an opponent controls with a counter on it dies, you create a tapped Treasure token."
  ]

def vraskaBetrayalsSting : CardDef :=
  fromOracle [
    "Vraska, Betrayal's Sting",
    "{4}{B}{B/P}",
    "Legendary Planeswalker — Vraska",
    "Loyalty: 6",
    "Compleated ({B/P} can be paid with {B} or 2 life. If life was paid, this planeswalker enters with two fewer loyalty counters.)",
    "0: You draw a card and lose 1 life. Proliferate.",
    "−2: Target creature becomes a Treasure artifact with \"{T}, Sacrifice this artifact: Add one mana of any color\" and loses all other card types and abilities.",
    "−9: If target player has fewer than nine poison counters, they get a number of poison counters equal to the difference."
  ]

def wickerboughElder : CardDef :=
  fromOracle [
    "Wickerbough Elder",
    "{3}{G}",
    "Creature — Treefolk Shaman",
    "4/4",
    "This creature enters with a -1/-1 counter on it.",
    "{G}, Remove a -1/-1 counter from this creature: Destroy target artifact or enchantment."
  ]

def wickersmithsTools : CardDef :=
  fromOracle [
    "Wickersmith's Tools",
    "{3}",
    "Artifact",
    "Whenever one or more -1/-1 counters are put on a creature, put a charge counter on this artifact.",
    "{T}: Add one mana of any color.",
    "{5}, {T}, Sacrifice this artifact: Create X tapped 2/2 colorless Scarecrow artifact creature tokens, where X is the number of charge counters on this artifact."
  ]

def yarokTheDesecrated : CardDef :=
  fromOracle [
    "Yarok, the Desecrated",
    "{2}{B}{G}{U}",
    "Legendary Creature — Elemental Horror",
    "3/5",
    "Deathtouch, lifelink",
    "If a permanent entering causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

/-- Every unique card in *Lorwyn Eclipsed Commander* (ECC). -/
@[irreducible, noinline] def lorwynEclipsedCommanderCards : Array CardDef := #[
  aberrantReturn, abundantCountryside, abundantGrowth, ancientZiggurat,
  archfiendOfIfnir, ashlingTheLimitless, assassinsTrophy, auntieOolCursewretch,
  avengerOfZendikar, baneOfProgress, belonging, bindingTheOldGods,
  blackSunsZenith, blasphemousAct, blowflyInfestation, canyonSlough,
  carnifexDemon, catharticPyre, catharticReunion, cavalierOfThorns,
  chainReaction, channelerInitiate, chimilTheInnerSun, chromaticLantern,
  cinderGlade, commandersSphere, contagionClasp, creamOfTheCrop,
  cultivate, descendantsFury, devotedDruid, distantMelody,
  dragonskullSummit, dreadTiller, duskUrchins, elementalSpectacle,
  endurance, eventidesShadow, everlastingTorment, evolutionSage,
  exoticOrchard, faeburrowElder, fellwarStone, ferraforYoungYew,
  fertileGround, festeringThicket, fireCovenant, flamekinVillage,
  flourishingDefenses, foundationBreaker, frontierBivouac, fury,
  garruksUprising, glissaSunslayer, golgariRotFarm, graveTitan,
  graveVenerations, greenwardenOfMurasa, grimPoppet, gruulTurf,
  hapatraVizierOfPoisons, harmonize, hauntingVoyage, hoardersGreed,
  hoofprintsOfTheStag, hordeOfNotions, ifnirDeadlands, ignobleHierarch,
  impulsivity, incandescentSoulstoke, incrementalBlight, infernalGrasp,
  ingotChewer, jeganthaTheWellspring, jubilation, jungleShrine,
  kindredSummons, kodamasReach, kulrathKnight, lamentation,
  lilianaDeathWielder, maelstromWanderer, massOfMysteries, massacreGirlKnownKiller,
  midnightBanshee, muldrothaTheGravetide, mulldrifter, necroskitter,
  nestingGrounds, nightsWhisper, oftNabbedGoat, omnathLocusOfRage,
  omnathLocusOfTheRoil, opalPalace, opulentPalace, painfulTruths,
  pathOfAncestry, pathToExile, persist, primalBeyond,
  pucasCovenant, puppeteerClique, putrefy, ragingRavine,
  rainSlickedCopse, rakdosCarnarium, realityShift, realmwalker,
  returnOfTheWildspeaker, risenReef, riveteersOverlook, rootboundCrag,
  sandsteppeCitadel, savageLands, seasideCitadel, secludedCourtyard,
  selvalaHeartOfTheWilds, shatterTheSky, shelteredThicket, shriekmaw,
  sinisterGnarlbark, skinrender, slithermuse, smokebraider,
  smolderingMarsh, soddenVerdure, soulSnuffers, springleafParade,
  subterfuge, terminate, terramorphicExpanse, theReaperKingNoMore,
  theScorpionGod, thrivingBluff, thrivingGrove, thrivingHeath,
  thrivingIsle, thrivingMoor, timelessLotus, titanOfIndustry,
  treeOfPerdition, unclaimedTerritory, vernalFen, vernalSovereign,
  villagePillagers, vraskaBetrayalsSting, wickerboughElder, wickersmithsTools,
  woodlandCemetery, yarokTheDesecrated
]

end Mtg.Engine.Catalog
