import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SpecialGuests

/-!
# Teenage Mutant Ninja Turtles Source Material catalog

Oracle characteristics for every unique card in *Magic: The Gathering | Teenage
Mutant Ninja Turtles Source Material* / *Borderless Source Material Cards* (PZA).
Each new card is defined by its official Gatherer Oracle text, and every rules
line is modeled: no card keeps a line as printed text. Reprints already defined
in earlier catalog modules are reused directly.

Source: Gatherer set `PZA` (https://gatherer.wizards.com/sets/PZA; 20 unique
English Oracle cards). When Scryfall does not match Gatherer, Gatherer is
authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def allWillBeOne : CardDef :=
  fromOracle [
    "All Will Be One",
    "{3}{R}{R}",
    "Enchantment",
    "Whenever you put one or more counters on a permanent or player, this enchantment deals that much damage to target opponent, creature an opponent controls, or planeswalker an opponent controls."
  ]

def arcboundRavager : CardDef :=
  fromOracle [
    "Arcbound Ravager",
    "{2}",
    "Artifact Creature — Beast",
    "0/0",
    "Sacrifice an artifact: Put a +1/+1 counter on this creature.",
    "Modular 1 (This creature enters with a +1/+1 counter on it. When it dies, you may put its +1/+1 counters on target artifact creature.)"
  ]

def ashcoatOfTheShadowSwarm : CardDef :=
  fromOracle [
    "Ashcoat of the Shadow Swarm",
    "{3}{B}",
    "Legendary Creature — Rat Warlock",
    "3/4",
    "Whenever Ashcoat attacks or blocks, other Rats you control get +X/+X until end of turn, where X is the number of Rats you control.",
    "At the beginning of your end step, you may mill four cards. If you do, return up to two Rat creature cards from your graveyard to your hand. (To mill a card, put the top card of your library into your graveyard.)"
  ]

def conquerorsFlail : CardDef :=
  fromOracle [
    "Conqueror's Flail",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+1 for each color among permanents you control.",
    "As long as this Equipment is attached to a creature, your opponents can't cast spells during your turn.",
    "Equip {2}"
  ]

def cytoplastManipulator : CardDef :=
  fromOracle [
    "Cytoplast Manipulator",
    "{2}{U}{U}",
    "Creature — Human Wizard Mutant",
    "0/0",
    "Graft 2 (This creature enters with two +1/+1 counters on it. Whenever another creature enters, you may move a +1/+1 counter from this creature onto it.)",
    "{U}, {T}: Gain control of target creature with a +1/+1 counter on it for as long as this creature remains on the battlefield."
  ]

def doublingSeason : CardDef :=
  fromOracle [
    "Doubling Season",
    "{4}{G}",
    "Enchantment",
    "If an effect would create one or more tokens under your control, it creates twice that many of those tokens instead.",
    "If an effect would put one or more counters on a permanent you control, it puts twice that many of those counters on that permanent instead."
  ]

def plagueOfVermin : CardDef :=
  fromOracle [
    "Plague of Vermin",
    "{6}{B}",
    "Sorcery",
    "Starting with you, each player may pay any amount of life. Repeat this process until no one pays life. Each player creates a 1/1 black Rat creature token for each 1 life they paid this way."
  ]

def rhythmOfTheWild : CardDef :=
  fromOracle [
    "Rhythm of the Wild",
    "{1}{R}{G}",
    "Enchantment",
    "Creature spells you control can't be countered.",
    "Nontoken creatures you control have riot. (They enter with your choice of a +1/+1 counter or haste.)"
  ]

def shadowspear : CardDef :=
  fromOracle [
    "Shadowspear",
    "{1}",
    "Legendary Artifact — Equipment",
    "Equipped creature gets +1/+1 and has trample and lifelink.",
    "{1}: Permanents your opponents control lose hexproof and indestructible until end of turn.",
    "Equip {2}"
  ]

def silvercladFerocidons : CardDef :=
  fromOracle [
    "Silverclad Ferocidons",
    "{5}{R}{R}",
    "Creature — Dinosaur",
    "8/5",
    "Enrage — Whenever this creature is dealt damage, each opponent sacrifices a permanent of their choice."
  ]

def swordOfSinewAndSteel : CardDef :=
  fromOracle [
    "Sword of Sinew and Steel",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature gets +2/+2 and has protection from black and from red.",
    "Whenever equipped creature deals combat damage to a player, destroy up to one target planeswalker and up to one target artifact.",
    "Equip {2}"
  ]

def teleportationCircle : CardDef :=
  fromOracle [
    "Teleportation Circle",
    "{3}{W}",
    "Enchantment",
    "At the beginning of your end step, exile up to one target artifact or creature you control, then return that card to the battlefield under its owner's control."
  ]

def troubleInPairs : CardDef :=
  fromOracle [
    "Trouble in Pairs",
    "{2}{W}{W}",
    "Enchantment",
    "If an opponent would begin an extra turn, that player skips that turn instead.",
    "Whenever an opponent attacks you with two or more creatures, draws their second card each turn, or casts their second spell each turn, you draw a card."
  ]

def umezawasJitte : CardDef :=
  fromOracle [
    "Umezawa's Jitte",
    "{2}",
    "Legendary Artifact — Equipment",
    "Whenever equipped creature deals combat damage, put two charge counters on Umezawa's Jitte.",
    "Remove a charge counter from Umezawa's Jitte: Choose one —",
    "• Equipped creature gets +2/+2 until end of turn.",
    "• Target creature gets -1/-1 until end of turn.",
    "• You gain 2 life.",
    "Equip {2}"
  ]

def undercitySewers : CardDef :=
  fromOracle [
    "Undercity Sewers",
    "Land — Island Swamp",
    "({T}: Add {U} or {B}.)",
    "This land enters tapped.",
    "When this land enters, surveil 1. (Look at the top card of your library. You may put it into your graveyard.)"
  ]

def wavesOfAggression : CardDef :=
  fromOracle [
    "Waves of Aggression",
    "{3}{R/W}{R/W}",
    "Sorcery",
    "Untap all creatures that attacked this turn. After this main phase, there is an additional combat phase followed by an additional main phase.",
    "Retrace (You may cast this card from your graveyard by discarding a land card in addition to paying its other costs.)"
  ]

/-- Every unique card in *Magic: The Gathering | Teenage Mutant Ninja Turtles Source Material* (PZA),
sorted alphabetically by Oracle name. Reprints reuse existing definitions from earlier catalog modules. -/
def teenageMutantNinjaTurtlesSourceMaterialCards : Array CardDef := #[
  allWillBeOne,
  arcboundRavager,
  ashcoatOfTheShadowSwarm,
  brainstorm,
  conquerorsFlail,
  cytoplastManipulator,
  doublingSeason,
  metallicMimic,
  pathToExile,
  plagueOfVermin,
  rhythmOfTheWild,
  shadowspear,
  silvercladFerocidons,
  swordOfSinewAndSteel,
  teleportationCircle,
  troubleInPairs,
  umezawasJitte,
  undercitySewers,
  underworldBreach,
  wavesOfAggression
]

end Mtg.Engine.Catalog
