import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.StarTrekCommander

/-!
# Edge of Eternities Bonus Sheet catalog

Oracle characteristics for every unique card in *Edge of Eternities Bonus Sheet* (EOS).
Each new card is defined by its official Gatherer Oracle text, and every rules
line is modeled: no card keeps a line as printed text. Reprints already defined
in earlier catalog modules are reused directly.

Source: Gatherer set `EOS` (https://gatherer.wizards.com/sets/EOS; 90 English
printings deduplicating to 45 unique Oracle cards; titled *Edge of Eternities
Bonus Sheet* on Gatherer). When Scryfall does not match Gatherer, Gatherer is
authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def ancientTomb : CardDef :=
  fromOracle [
    "Ancient Tomb",
    "Land",
    "{T}: Add {C}{C}. This land deals 2 damage to you."
  ]

def blastZone : CardDef :=
  fromOracle [
    "Blast Zone",
    "Land",
    "This land enters with a charge counter on it.",
    "{T}: Add {C}.",
    "{X}{X}, {T}: Put X charge counters on this land.",
    "{3}, {T}, Sacrifice this land: Destroy each nonland permanent with mana value equal to the number of charge counters on this land."
  ]

def blinkmothNexus : CardDef :=
  fromOracle [
    "Blinkmoth Nexus",
    "Land",
    "{T}: Add {C}.",
    "{1}: This land becomes a 1/1 Blinkmoth artifact creature with flying until end of turn. It's still a land.",
    "{1}, {T}: Target Blinkmoth creature gets +1/+1 until end of turn."
  ]

def bondersEnclave : CardDef :=
  fromOracle [
    "Bonders' Enclave",
    "Land",
    "{T}: Add {C}.",
    "{3}, {T}: Draw a card. Activate only if you control a creature with power 4 or greater."
  ]

def cascadingCataracts : CardDef :=
  fromOracle [
    "Cascading Cataracts",
    "Land",
    "Indestructible",
    "{T}: Add {C}.",
    "{5}, {T}: Add five mana in any combination of colors."
  ]

def cathedralOfWar : CardDef :=
  fromOracle [
    "Cathedral of War",
    "Land",
    "This land enters tapped.",
    "Exalted (Whenever a creature you control attacks alone, that creature gets +1/+1 until end of turn.)",
    "{T}: Add {C}."
  ]

def celestialColonnade : CardDef :=
  fromOracle [
    "Celestial Colonnade",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W} or {U}.",
    "{3}{W}{U}: Until end of turn, this land becomes a 4/4 white and blue Elemental creature with flying and vigilance. It's still a land."
  ]

def contestedWarZone : CardDef :=
  fromOracle [
    "Contested War Zone",
    "Land",
    "Whenever a creature deals combat damage to you, that creature's controller gains control of this land.",
    "{T}: Add {C}.",
    "{1}, {T}: Attacking creatures get +1/+0 until end of turn."
  ]

def creepingTarPit : CardDef :=
  fromOracle [
    "Creeping Tar Pit",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U} or {B}.",
    "{1}{U}{B}: Until end of turn, this land becomes a 3/2 blue and black Elemental creature. It's still a land. It can't be blocked this turn."
  ]

def crystalQuarry : CardDef :=
  fromOracle [
    "Crystal Quarry",
    "Land",
    "{T}: Add {C}.",
    "{5}, {T}: Add {W}{U}{B}{R}{G}."
  ]

def desertedTemple : CardDef :=
  fromOracle [
    "Deserted Temple",
    "Land",
    "{T}: Add {C}.",
    "{1}, {T}: Untap target land."
  ]

def dustBowl : CardDef :=
  fromOracle [
    "Dust Bowl",
    "Land",
    "{T}: Add {C}.",
    "{3}, {T}, Sacrifice a land: Destroy target nonbasic land."
  ]

def echoingDeeps : CardDef :=
  fromOracle [
    "Echoing Deeps",
    "Land \u2014 Cave",
    "You may have this land enter tapped as a copy of any land card in a graveyard, except it's a Cave in addition to its other types.",
    "{T}: Add {C}."
  ]

def eldraziTemple : CardDef :=
  fromOracle [
    "Eldrazi Temple",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {C}{C}. Spend this mana only to cast colorless Eldrazi spells or activate abilities of colorless Eldrazi."
  ]

def endlessSands : CardDef :=
  fromOracle [
    "Endless Sands",
    "Land \u2014 Desert",
    "{T}: Add {C}.",
    "{2}, {T}: Exile target creature you control.",
    "{4}, {T}, Sacrifice this land: Return each creature card exiled with this land to the battlefield under its owner's control."
  ]

def gemstoneCaverns : CardDef :=
  fromOracle [
    "Gemstone Caverns",
    "Legendary Land",
    "If this card is in your opening hand and you're not the starting player, you may begin the game with Gemstone Caverns on the battlefield with a luck counter on it. If you do, exile a card from your hand.",
    "{T}: Add {C}. If Gemstone Caverns has a luck counter on it, instead add one mana of any color."
  ]

def groveOfTheBurnwillows : CardDef :=
  fromOracle [
    "Grove of the Burnwillows",
    "Land",
    "{T}: Add {C}.",
    "{T}: Add {R} or {G}. Each opponent gains 1 life."
  ]

def hissingQuagmire : CardDef :=
  fromOracle [
    "Hissing Quagmire",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B} or {G}.",
    "{1}{B}{G}: Until end of turn, this land becomes a 2/2 black and green Elemental creature with deathtouch. It's still a land."
  ]

def inkmothNexus : CardDef :=
  fromOracle [
    "Inkmoth Nexus",
    "Land",
    "{T}: Add {C}.",
    "{1}: This land becomes a 1/1 Phyrexian Blinkmoth artifact creature with flying and infect until end of turn. It's still a land. (It deals damage to creatures in the form of -1/-1 counters and to players in the form of poison counters.)"
  ]

def inventorsFair : CardDef :=
  fromOracle [
    "Inventors' Fair",
    "Legendary Land",
    "At the beginning of your upkeep, if you control three or more artifacts, you gain 1 life.",
    "{T}: Add {C}.",
    "{4}, {T}, Sacrifice Inventors' Fair: Search your library for an artifact card, reveal it, put it into your hand, then shuffle. Activate only if you control three or more artifacts."
  ]

def lavaclawReaches : CardDef :=
  fromOracle [
    "Lavaclaw Reaches",
    "Land",
    "This land enters tapped.",
    "{T}: Add {B} or {R}.",
    "{1}{B}{R}: Until end of turn, this land becomes a 2/2 black and red Elemental creature with \"{X}: This creature gets +X/+0 until end of turn.\" It's still a land."
  ]

def lumberingFalls : CardDef :=
  fromOracle [
    "Lumbering Falls",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G} or {U}.",
    "{2}{G}{U}: Until end of turn, this land becomes a 3/3 green and blue Elemental creature with hexproof. It's still a land."
  ]

def manaConfluence : CardDef :=
  fromOracle [
    "Mana Confluence",
    "Land",
    "{T}, Pay 1 life: Add one mana of any color."
  ]

def meteorCrater : CardDef :=
  fromOracle [
    "Meteor Crater",
    "Land",
    "{T}: Choose a color of a permanent you control. Add one mana of that color."
  ]

def mirrorpool : CardDef :=
  fromOracle [
    "Mirrorpool",
    "Land",
    "This land enters tapped.",
    "{T}: Add {C}.",
    "{2}{C}, {T}, Sacrifice this land: Copy target instant or sorcery spell you control. You may choose new targets for the copy.",
    "{4}{C}, {T}, Sacrifice this land: Create a token that's a copy of target creature you control."
  ]

def mystifyingMaze : CardDef :=
  fromOracle [
    "Mystifying Maze",
    "Land",
    "{T}: Add {C}.",
    "{4}, {T}: Exile target attacking creature an opponent controls. At the beginning of the next end step, return it to the battlefield tapped under its owner's control."
  ]

def needleSpires : CardDef :=
  fromOracle [
    "Needle Spires",
    "Land",
    "This land enters tapped.",
    "{T}: Add {R} or {W}.",
    "{2}{R}{W}: Until end of turn, this land becomes a 2/1 red and white Elemental creature with double strike. It's still a land."
  ]

def petrifiedField : CardDef :=
  fromOracle [
    "Petrified Field",
    "Land",
    "{T}: Add {C}.",
    "{T}, Sacrifice this land: Return target land card from your graveyard to your hand."
  ]

def powerDepot : CardDef :=
  fromOracle [
    "Power Depot",
    "Artifact Land",
    "This land enters tapped.",
    "{T}: Add {C}.",
    "{T}: Add one mana of any color. Spend this mana only to cast artifact spells or activate abilities of artifacts.",
    "Modular 1"
  ]

def shamblingVent : CardDef :=
  fromOracle [
    "Shambling Vent",
    "Land",
    "This land enters tapped.",
    "{T}: Add {W} or {B}.",
    "{1}{W}{B}: Until end of turn, this land becomes a 2/3 white and black Elemental creature with lifelink. It's still a land."
  ]

def stirringWildwood : CardDef :=
  fromOracle [
    "Stirring Wildwood",
    "Land",
    "This land enters tapped.",
    "{T}: Add {G} or {W}.",
    "{1}{G}{W}: Until end of turn, this land becomes a 3/4 green and white Elemental creature with reach. It's still a land."
  ]

def stripMine : CardDef :=
  fromOracle [
    "Strip Mine",
    "Land",
    "{T}: Add {C}.",
    "{T}, Sacrifice this land: Destroy target land."
  ]

def sunkenCitadel : CardDef :=
  fromOracle [
    "Sunken Citadel",
    "Land \u2014 Cave",
    "This land enters tapped. As it enters, choose a color.",
    "{T}: Add one mana of the chosen color.",
    "{T}: Add two mana of the chosen color. Spend this mana only to activate abilities of land sources."
  ]

def swarmyard : CardDef :=
  fromOracle [
    "Swarmyard",
    "Land",
    "{T}: Add {C}.",
    "{T}: Regenerate target Insect, Rat, Spider, or Squirrel. (The next time it would be destroyed this turn, instead tap it, remove it from combat, and heal all damage on it.)"
  ]

def terrainGenerator : CardDef :=
  fromOracle [
    "Terrain Generator",
    "Land",
    "{T}: Add {C}.",
    "{2}, {T}: You may put a basic land card from your hand onto the battlefield tapped."
  ]

def thespiansStage : CardDef :=
  fromOracle [
    "Thespian's Stage",
    "Land",
    "{T}: Add {C}.",
    "{2}, {T}: This land becomes a copy of target land, except it has this ability."
  ]

def wanderingFumarole : CardDef :=
  fromOracle [
    "Wandering Fumarole",
    "Land",
    "This land enters tapped.",
    "{T}: Add {U} or {R}.",
    "{2}{U}{R}: Until end of turn, this land becomes a 1/4 blue and red Elemental creature with \"{0}: Switch this creature's power and toughness until end of turn.\" It's still a land."
  ]

/-- Every unique Gatherer card in *Edge of Eternities Bonus Sheet* (EOS). -/
@[irreducible, noinline] def edgeOfEternitiesBonusSheetCards : Array CardDef := #[
  ancientTomb,
  blastZone,
  blinkmothNexus,
  bondersEnclave,
  cascadingCataracts,
  cathedralOfWar,
  celestialColonnade,
  contestedWarZone,
  creepingTarPit,
  crystalQuarry,
  desertedTemple,
  dustBowl,
  echoingDeeps,
  eldraziTemple,
  endlessSands,
  gemstoneCaverns,
  groveOfTheBurnwillows,
  highMarket,
  hissingQuagmire,
  inkmothNexus,
  inventorsFair,
  lavaclawReaches,
  lotusField,
  lumberingFalls,
  manaConfluence,
  meteorCrater,
  mirrorpool,
  mutavault,
  mystifyingMaze,
  needleSpires,
  nestingGrounds,
  petrifiedField,
  plazaOfHeroes,
  powerDepot,
  ragingRavine,
  reflectingPool,
  scavengerGrounds,
  shamblingVent,
  stirringWildwood,
  stripMine,
  sunkenCitadel,
  swarmyard,
  terrainGenerator,
  thespiansStage,
  wanderingFumarole
]

end Mtg.Engine.Catalog
