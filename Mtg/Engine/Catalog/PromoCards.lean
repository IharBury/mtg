import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.MarvelSuperHeroes

/-!
# Promo Cards catalog (PRM, 2026)

Oracle characteristics for every unique card in *Promo Cards* (PRM). Each new
card is defined by its official Gatherer printed text (including both faces of
the transforming modal double-faced card *Peter Parker* // *Amazing
Spider-Man*); reprints already present in `Catalog`, `Hobbit`, or
`MarvelSuperHeroes` are reused directly.

Source: Gatherer set `PRM` (https://gatherer.wizards.com/sets/PRM).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def amazingSpiderMan : CardDef :=
  fromOracle [
    "Amazing Spider-Man",
    "{1}{G}{W}{U}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Reach, vigilance",
    "Each legendary spell you cast that's one or more colors has web-slinging {G}{W}{U}. (You may cast a spell for its cost if you also return a tapped creature you control to its owner's hand.)"
  ]

def peterParker : CardDef :=
  fromOracle [
    "Peter Parker",
    "{1}{W}",
    "Legendary Creature — Human Scientist Hero",
    "0/1",
    "When Peter Parker enters, create a 2/1 green Spider creature token with reach.",
    "{1}{G}{W}{U}: Transform Peter Parker. Activate only as a sorcery.",
    "//",
    "Amazing Spider-Man",
    "{1}{G}{W}{U}",
    "Legendary Creature — Spider Human Hero",
    "4/4",
    "Reach, vigilance",
    "Each legendary spell you cast that's one or more colors has web-slinging {G}{W}{U}. (You may cast a spell for its cost if you also return a tapped creature you control to its owner's hand.)"
  ]

def granGran : CardDef :=
  fromOracle [
    "Gran-Gran",
    "{U}",
    "Legendary Creature — Human Peasant Ally",
    "1/2",
    "Whenever Gran-Gran becomes tapped, draw a card, then discard a card.",
    "Noncreature spells you cast cost {1} less to cast as long as there are three or more Lesson cards in your graveyard."
  ]

def superShredder : CardDef :=
  fromOracle [
    "Super Shredder",
    "{1}{B}",
    "Legendary Creature — Mutant Ninja Human",
    "1/1",
    "Menace",
    "Whenever another permanent leaves the battlefield, put a +1/+1 counter on Super Shredder."
  ]

def beholdTheSinisterSix : CardDef :=
  fromOracle [
    "Behold the Sinister Six!",
    "{6}{B}",
    "Sorcery",
    "Return up to six target creature cards with different names from your graveyard to the battlefield."
  ]

def dayOfBlackSun : CardDef :=
  fromOracle [
    "Day of Black Sun",
    "{X}{B}{B}",
    "Sorcery",
    "Each creature with mana value X or less loses all abilities until end of turn. Destroy those creatures."
  ]

def irohGrandLotus : CardDef :=
  fromOracle [
    "Iroh, Grand Lotus",
    "{3}{G}{U}{R}",
    "Legendary Creature — Human Noble Ally",
    "5/5",
    "Firebending 2",
    "During your turn, each non-Lesson instant and sorcery card in your graveyard has flashback. The flashback cost is equal to that card's mana cost. (You may cast a card from your graveyard for its flashback cost. Then exile it.)",
    "During your turn, each Lesson card in your graveyard has flashback {1}."
  ]

def jJonahJameson : CardDef :=
  fromOracle [
    "J. Jonah Jameson",
    "{2}{R}",
    "Legendary Creature — Human Citizen",
    "2/2",
    "When J. Jonah Jameson enters, suspect up to one target creature. (A suspected creature has menace and can't block.)",
    "Whenever a creature you control with menace attacks, create a Treasure token."
  ]

def kataraTheFearless : CardDef :=
  fromOracle [
    "Katara, the Fearless",
    "{G}{W}{U}",
    "Legendary Creature — Human Warrior Ally",
    "3/3",
    "If a triggered ability of an Ally you control triggers, that ability triggers an additional time."
  ]

def spicyOatmealPizza : CardDef :=
  fromOracle [
    "Spicy Oatmeal Pizza",
    "{2}{R}",
    "Artifact — Food",
    "When this artifact enters, it deals 4 damage to any target and 3 damage to you.",
    "{2}, {T}, Sacrifice this artifact: You gain 3 life."
  ]

def unluckyCabbageMerchant : CardDef :=
  fromOracle [
    "Unlucky Cabbage Merchant",
    "{1}{G}",
    "Creature — Human Citizen",
    "2/2",
    "When this creature enters, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")",
    "Whenever you sacrifice a Food, you may search your library for a basic land card and put it onto the battlefield tapped. If you search your library this way, put this creature on the bottom of its owner's library, then shuffle."
  ]

def courierOfComestibles : CardDef :=
  fromOracle [
    "Courier of Comestibles",
    "{1}{G}",
    "Creature — Human Citizen",
    "1/2",
    "When this creature enters, you may search your library for a Food card, reveal it, put it into your hand, then shuffle. If you don't put a card into your hand this way, create a Food token. (It's an artifact with \"{2}, {T}, Sacrifice this token: You gain 3 life.\")"
  ]

def sokkaBoldBoomeranger : CardDef :=
  fromOracle [
    "Sokka, Bold Boomeranger",
    "{U}{R}",
    "Legendary Creature — Human Warrior Ally",
    "1/1",
    "When Sokka enters, discard up to two cards, then draw that many cards.",
    "Whenever you cast an artifact or Lesson spell, put a +1/+1 counter on Sokka."
  ]

/-- Every unique Gatherer card face in *Promo Cards* (PRM). -/
@[irreducible, noinline] def prmCards : Array CardDef := #[
  anUnexpectedParty,
  echoPerceptiveProdigy,
  granGran,
  lokiGodOfMischief,
  superShredder,
  peterParker,
  amazingSpiderMan,
  beholdTheSinisterSix,
  bilboLuckwearer,
  dayOfBlackSun,
  irohGrandLotus,
  lightningBolt,
  misterFantasticReedRichards,
  shuriWakandanInventor,
  captainAmericaLivingLegend,
  darkDeed,
  jJonahJameson,
  kataraTheFearless,
  riddlesInTheDark,
  spicyOatmealPizza,
  unluckyCabbageMerchant,
  courierOfComestibles,
  elektraDaughterOfTheHand,
  sokkaBoldBoomeranger,
  woodElves,
  quicksilverBrashBlur,
  tomBertAndWilliam,
  hellcatUndyingVigilante,
  tigraFelineFury
]

end Mtg.Engine.Catalog
