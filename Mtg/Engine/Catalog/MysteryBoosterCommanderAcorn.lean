import Mtg.Engine.Card
import Mtg.Engine.Catalog

/-!
# Mystery Booster Commander Edition (Acorn) catalog

Oracle characteristics for every card in Mystery Booster Commander Edition
(Acorn) (MBA). Each card is defined by its official Gatherer printed text.

Source: Gatherer set `MBA` (https://gatherer.wizards.com/sets/MBA).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def rubyCollector : CardDef :=
  fromOracle [
    "Ruby Collector",
    "{W}",
    "Creature — Human Detective",
    "1/1",
    "When you attack with three or more creatures, conjure a card named Mox Ruby into your hand. This ability triggers only once.",
    "{1}{R}: Creatures you control get +1/+0 until end of turn."
  ]

def caseOfTheLostWitness : CardDef :=
  fromOracle [
    "Case of the Lost Witness",
    "{1}{U}",
    "Enchantment — Case",
    "When this Case enters, conjure four cards named Fblthp, the Lost into your library, then shuffle. Draw a card.",
    "To solve — You control a legendary Homunculus.",
    "Solved — You may look at the top card of your library any time and you may play lands and cast spells from the top of your library."
  ]

def emeraldCollector : CardDef :=
  fromOracle [
    "Emerald Collector",
    "{1}{U}",
    "Creature — Human Pirate",
    "1/2",
    "Whenever this creature deals combat damage to a player, draw a card.",
    "When you draw your third card in a turn, conjure a card named Mox Emerald into your hand. This ability triggers only once.",
    "{2}{G}: This creature has base power and toughness 4/4 until end of turn."
  ]

def oracleOfTheAlpha : CardDef :=
  fromOracle [
    "Oracle of the Alpha",
    "{2}{U}",
    "Creature — Bird Wizard",
    "2/3",
    "Flying",
    "When this creature enters, conjure the Power Nine into your library, then shuffle.",
    "Whenever this creature attacks, scry 1."
  ]

def pearlCollector : CardDef :=
  fromOracle [
    "Pearl Collector",
    "{2}{B}",
    "Creature — Human Warlock",
    "3/3",
    "Deathtouch, lifelink",
    "At the beginning of your second main phase, if you gained 4 or more life this turn, conjure a card named Mox Pearl into your hand. This ability triggers only once.",
    "{2}{W}: Another target creature perpetually gains lifelink."
  ]

def perforatorCrocodile : CardDef :=
  fromOracle [
    "Perforator Crocodile",
    "{3}{B}{B}{B}",
    "Creature — Crocodile",
    "6/5",
    "When this creature enters, for each creature your opponents control, conjure a card named Stab Wound onto the battlefield attached to that creature.",
    "Cycling {1}{B}"
  ]

def overcooked : CardDef :=
  fromOracle [
    "Overcooked",
    "{2}{R}",
    "Enchantment",
    "Players can't gain life.",
    "Celebration — At the beginning of your end step, create a Food token. If two or more nonland permanents entered the battlefield under your control this turn, instead conjure a card named Food Fight onto the battlefield."
  ]

def sapphireCollector : CardDef :=
  fromOracle [
    "Sapphire Collector",
    "{2}{R}",
    "Creature — Human Mercenary",
    "3/3",
    "Prowess",
    "When you cast your second noncreature spell in a turn, conjure a card named Mox Sapphire into your hand. This ability triggers only once.",
    "{2}{U}: Target instant or sorcery card in your graveyard gains flashback until end of turn. The flashback cost is equal to its mana cost."
  ]

def jetCollector : CardDef :=
  fromOracle [
    "Jet Collector",
    "{1}{G}",
    "Creature — Merfolk Scout",
    "2/2",
    "At the beginning of your second main phase, if there are four or more cards in your graveyard, conjure a card named Mox Jet into your hand. This ability triggers only once.",
    "{X}{B}: Return target creature card with mana value X from your graveyard to the battlefield with a finality counter on it. Activate only as a sorcery."
  ]

def euruAcornScrounger : CardDef :=
  fromOracle [
    "Euru, Acorn Scrounger",
    "{2}{B}{G}",
    "Legendary Creature — Squirrel Soldier",
    "3/3",
    "When Euru enters, you may forage. When you do, conjure a card named Chitterspitter onto the battlefield. (To forage, exile three cards from your graveyard or sacrifice a Food.)",
    "Whenever one or more Squirrels you control deal combat damage to a player, you may sacrifice a token. If you do, put an acorn counter on each permanent you control named Chitterspitter."
  ]

/-- Every card in Mystery Booster Commander Edition (Acorn) (MBA), in collector-number order. -/
@[irreducible, noinline] def mysteryBoosterCommanderAcornCards : Array CardDef := #[
  rubyCollector,
  caseOfTheLostWitness,
  emeraldCollector,
  oracleOfTheAlpha,
  pearlCollector,
  perforatorCrocodile,
  overcooked,
  sapphireCollector,
  jetCollector,
  euruAcornScrounger
]

end Mtg.Engine.Catalog
