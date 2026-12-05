import Mtg.Engine.Card
import Mtg.Engine.Catalog

/-!
# Star Trek Stardates catalog

Oracle characteristics for every unique card in Magic: The Gathering | Star Trek
Stardates (SDS). Each card is defined by its official Gatherer Oracle text, and
every rules line is modeled: no card keeps a line as printed text.

Source: Gatherer set `SDS` (https://gatherer.wizards.com/sets/SDS; 30 unique
Oracle cards). When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def arcumDagsson : CardDef :=
  fromOracle [
    "Arcum Dagsson",
    "{3}{U}",
    "Legendary Creature — Human Artificer",
    "2/2",
    "{T}: Target artifact creature's controller sacrifices it. That player may search their library for a noncreature artifact card, put it onto the battlefield, then shuffle."
  ]

def bristlyBillSpineSower : CardDef :=
  fromOracle [
    "Bristly Bill, Spine Sower",
    "{1}{G}",
    "Legendary Creature — Plant Druid",
    "2/2",
    "Landfall — Whenever a land you control enters, put a +1/+1 counter on target creature.",
    "{3}{G}{G}: Double the number of +1/+1 counters on each creature you control."
  ]

def bruvacTheGrandiloquent : CardDef :=
  fromOracle [
    "Bruvac the Grandiloquent",
    "{2}{U}",
    "Legendary Creature — Human Advisor",
    "1/4",
    "If an opponent would mill one or more cards, they mill twice that many cards instead. (To mill a card, a player puts the top card of their library into their graveyard.)"
  ]

def captainSisay : CardDef :=
  fromOracle [
    "Captain Sisay",
    "{2}{G}{W}",
    "Legendary Creature — Human Soldier",
    "2/2",
    "{T}: Search your library for a legendary card, reveal that card, put it into your hand, then shuffle."
  ]

def decreeOfPain : CardDef :=
  fromOracle [
    "Decree of Pain",
    "{6}{B}{B}",
    "Sorcery",
    "Destroy all creatures. They can't be regenerated. Draw a card for each creature destroyed this way.",
    "Cycling {3}{B}{B} ({3}{B}{B}, Discard this card: Draw a card.)",
    "When you cycle this card, all creatures get -2/-2 until end of turn."
  ]

def drivnodCarnageDominus : CardDef :=
  fromOracle [
    "Drivnod, Carnage Dominus",
    "{3}{B}{B}",
    "Legendary Creature — Phyrexian Horror",
    "8/3",
    "If a creature dying causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time.",
    "{B/P}{B/P}, Exile three creature cards from your graveyard: Put an indestructible counter on Drivnod. ({B/P} can be paid with either {B} or 2 life.)"
  ]

def empressGalina : CardDef :=
  fromOracle [
    "Empress Galina",
    "{3}{U}{U}",
    "Legendary Creature — Merfolk Noble",
    "1/3",
    "{U}{U}, {T}: Gain control of target legendary permanent. (This effect lasts indefinitely.)"
  ]

def ertaiResurrected : CardDef :=
  fromOracle [
    "Ertai Resurrected",
    "{2}{U}{B}",
    "Legendary Creature — Phyrexian Human Wizard",
    "3/2",
    "Flash",
    "When Ertai Resurrected enters, choose up to one —",
    "• Counter target spell, activated ability, or triggered ability. Its controller draws a card.",
    "• Destroy another target creature or planeswalker. Its controller draws a card."
  ]

def flareOfFortitude : CardDef :=
  fromOracle [
    "Flare of Fortitude",
    "{2}{W}{W}",
    "Instant",
    "You may sacrifice a nontoken white creature rather than pay this spell's mana cost.",
    "Until end of turn, your life total can't change, and permanents you control gain hexproof and indestructible."
  ]

def hullBreach : CardDef :=
  fromOracle [
    "Hull Breach",
    "{R}{G}",
    "Sorcery",
    "Choose one —",
    "• Destroy target artifact.",
    "• Destroy target enchantment.",
    "• Destroy target artifact and target enchantment."
  ]

def isshinTwoHeavensAsOne : CardDef :=
  fromOracle [
    "Isshin, Two Heavens as One",
    "{R}{W}{B}",
    "Legendary Creature — Human Samurai",
    "3/4",
    "If a creature attacking causes a triggered ability of a permanent you control to trigger, that ability triggers an additional time."
  ]

def jhoiraWeatherlightCaptain : CardDef :=
  fromOracle [
    "Jhoira, Weatherlight Captain",
    "{2}{U}{R}",
    "Legendary Creature — Human Artificer",
    "3/3",
    "Whenever you cast a historic spell, draw a card. (Artifacts, legendaries, and Sagas are historic.)"
  ]

def kenrithTheReturnedKing : CardDef :=
  fromOracle [
    "Kenrith, the Returned King",
    "{4}{W}",
    "Legendary Creature — Human Noble",
    "5/5",
    "{R}: All creatures gain trample and haste until end of turn.",
    "{1}{G}: Put a +1/+1 counter on target creature.",
    "{2}{W}: Target player gains 5 life.",
    "{3}{U}: Target player draws a card.",
    "{4}{B}: Put target creature card from a graveyard onto the battlefield under its owner's control."
  ]

def lootExuberantExplorer : CardDef :=
  fromOracle [
    "Loot, Exuberant Explorer",
    "{2}{G}",
    "Legendary Creature — Beast Noble",
    "1/4",
    "You may play an additional land on each of your turns.",
    "{4}{G}{G}, {T}: Look at the top six cards of your library. You may reveal a creature card with mana value less than or equal to the number of lands you control from among them and put it onto the battlefield. Put the rest on the bottom in a random order."
  ]

def mikaeusTheLunarch : CardDef :=
  fromOracle [
    "Mikaeus, the Lunarch",
    "{X}{W}",
    "Legendary Creature — Human Cleric",
    "0/0",
    "Mikaeus enters with X +1/+1 counters on it.",
    "{T}: Put a +1/+1 counter on Mikaeus.",
    "{T}, Remove a +1/+1 counter from Mikaeus: Put a +1/+1 counter on each other creature you control."
  ]

def minamoSchoolAtWatersEdge : CardDef :=
  fromOracle [
    "Minamo, School at Water's Edge",
    "Legendary Land",
    "{T}: Add {U}.",
    "{U}, {T}: Untap target legendary permanent."
  ]

def mogisGodOfSlaughter : CardDef :=
  fromOracle [
    "Mogis, God of Slaughter",
    "{2}{B}{R}",
    "Legendary Enchantment Creature — God",
    "7/5",
    "Indestructible",
    "As long as your devotion to black and red is less than seven, Mogis isn't a creature.",
    "At the beginning of each opponent's upkeep, Mogis deals 2 damage to that player unless they sacrifice a creature of their choice."
  ]

def phyrexianTower : CardDef :=
  fromOracle [
    "Phyrexian Tower",
    "Legendary Land",
    "{T}: Add {C}.",
    "{T}, Sacrifice a creature: Add {B}{B}."
  ]

def prosperTomeBound : CardDef :=
  fromOracle [
    "Prosper, Tome-Bound",
    "{2}{B}{R}",
    "Legendary Creature — Tiefling Warlock",
    "1/4",
    "Deathtouch",
    "Mystic Arcanum — At the beginning of your end step, exile the top card of your library. Until the end of your next turn, you may play that card.",
    "Pact Boon — Whenever you play a card from exile, create a Treasure token."
  ]

def rikuOfManyPaths : CardDef :=
  fromOracle [
    "Riku of Many Paths",
    "{G}{U}{R}",
    "Legendary Creature — Human Wizard",
    "3/3",
    "Whenever you cast a modal spell, choose up to X, where X is the number of times you chose a mode for that spell —",
    "• Exile the top card of your library. Until the end of your next turn, you may play it.",
    "• Put a +1/+1 counter on Riku. It gains trample until end of turn.",
    "• Create a 1/1 blue Bird creature token with flying."
  ]

def rishkarPeemaRenegade : CardDef :=
  fromOracle [
    "Rishkar, Peema Renegade",
    "{2}{G}",
    "Legendary Creature — Elf Druid",
    "2/2",
    "When Rishkar enters, put a +1/+1 counter on each of up to two target creatures.",
    "Each creature you control with a counter on it has \"{T}: Add {G}.\""
  ]

def senTriplets : CardDef :=
  fromOracle [
    "Sen Triplets",
    "{2}{W}{U}{B}",
    "Legendary Artifact Creature — Human Wizard",
    "3/3",
    "At the beginning of your upkeep, choose target opponent. This turn, that player can't cast spells or activate abilities and plays with their hand revealed. You may play lands and cast spells from that player's hand this turn."
  ]

def sheoldredTheApocalypse : CardDef :=
  fromOracle [
    "Sheoldred, the Apocalypse",
    "{2}{B}{B}",
    "Legendary Creature — Phyrexian Praetor",
    "4/5",
    "Deathtouch",
    "Whenever you draw a card, you gain 2 life.",
    "Whenever an opponent draws a card, they lose 2 life."
  ]

def shizoDeathsStorehouse : CardDef :=
  fromOracle [
    "Shizo, Death's Storehouse",
    "Legendary Land",
    "{T}: Add {B}.",
    "{B}, {T}: Target legendary creature gains fear until end of turn. (It can't be blocked except by artifact creatures and/or black creatures.)"
  ]

def sisayWeatherlightCaptain : CardDef :=
  fromOracle [
    "Sisay, Weatherlight Captain",
    "{2}{W}",
    "Legendary Creature — Human Soldier",
    "2/2",
    "Sisay gets +1/+1 for each color among other legendary permanents you control.",
    "{W}{U}{B}{R}{G}: Search your library for a legendary permanent card with mana value less than Sisay's power, put that card onto the battlefield, then shuffle."
  ]

def stellaLeeWildCard : CardDef :=
  fromOracle [
    "Stella Lee, Wild Card",
    "{1}{U}{R}",
    "Legendary Creature — Human Rogue",
    "2/4",
    "Whenever you cast your second spell each turn, exile the top card of your library. Until the end of your next turn, you may play that card.",
    "{T}: Copy target instant or sorcery spell you control. You may choose new targets for the copy. Activate only if you've cast three or more spells this turn."
  ]

def talonGatesOfMadara : CardDef :=
  fromOracle [
    "Talon Gates of Madara",
    "Land — Gate",
    "When this land enters, up to one target creature phases out.",
    "{T}: Add {C}.",
    "{1}, {T}: Add one mana of any color.",
    "{4}: Put this card from your hand onto the battlefield."
  ]

def tatyovaBenthicDruid : CardDef :=
  fromOracle [
    "Tatyova, Benthic Druid",
    "{3}{G}{U}",
    "Legendary Creature — Merfolk Druid",
    "3/3",
    "Landfall — Whenever a land you control enters, you gain 1 life and draw a card."
  ]

def thadaAdelAcquisitor : CardDef :=
  fromOracle [
    "Thada Adel, Acquisitor",
    "{1}{U}{U}",
    "Legendary Creature — Merfolk Rogue",
    "2/2",
    "Islandwalk (This creature can't be blocked as long as defending player controls an Island.)",
    "Whenever Thada Adel deals combat damage to a player, search that player's library for an artifact card and exile it. Then that player shuffles. Until end of turn, you may play that card."
  ]

def torbranThaneOfRedFell : CardDef :=
  fromOracle [
    "Torbran, Thane of Red Fell",
    "{1}{R}{R}{R}",
    "Legendary Creature — Dwarf Noble",
    "2/4",
    "If a red source you control would deal damage to an opponent or a permanent an opponent controls, it deals that much damage plus 2 instead."
  ]

/-- Every unique card in Magic: The Gathering | Star Trek Stardates (SDS). -/
@[irreducible, noinline] def starTrekStardatesCards : Array CardDef := #[
  arcumDagsson,
  bristlyBillSpineSower,
  bruvacTheGrandiloquent,
  captainSisay,
  decreeOfPain,
  drivnodCarnageDominus,
  empressGalina,
  ertaiResurrected,
  flareOfFortitude,
  hullBreach,
  isshinTwoHeavensAsOne,
  jhoiraWeatherlightCaptain,
  kenrithTheReturnedKing,
  lootExuberantExplorer,
  mikaeusTheLunarch,
  minamoSchoolAtWatersEdge,
  mogisGodOfSlaughter,
  phyrexianTower,
  prosperTomeBound,
  rikuOfManyPaths,
  rishkarPeemaRenegade,
  senTriplets,
  sheoldredTheApocalypse,
  shizoDeathsStorehouse,
  sisayWeatherlightCaptain,
  stellaLeeWildCard,
  talonGatesOfMadara,
  tatyovaBenthicDruid,
  thadaAdelAcquisitor,
  torbranThaneOfRedFell
]

end Mtg.Engine.Catalog
