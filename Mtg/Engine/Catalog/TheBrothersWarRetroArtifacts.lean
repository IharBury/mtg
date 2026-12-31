import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.CommanderMasters
import Mtg.Engine.Catalog.DominariaRemastered
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.Jumpstart2022
import Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarthCommander
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Catalog.MarchOfTheMachineCommander
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TheZetaSet

/-!
# The Brothers' War Retro Artifacts catalog

Oracle characteristics for every unique playable card in *The Brothers' War
Retro Artifacts* (BRR). Each new card is defined by its official Gatherer Oracle
text, and every rules line is modeled: no card keeps a line as printed text.
Reprints already defined in earlier catalog modules are reused directly.

Source: Gatherer set `BRR` (https://gatherer.wizards.com/sets/BRR; 126 English
entries — 63 retro-frame artifacts and 63 schematic printings — deduplicating
to 63 unique playable Oracle cards: 28 new cards plus 35 reprints). When
Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

def aetherfluxReservoir : CardDef :=
  fromOracle [
    "Aetherflux Reservoir",
    "{4}",
    "Artifact",
    "Whenever you cast a spell, you gain 1 life for each spell you've cast this turn.",
    "Pay 50 life: This artifact deals 50 damage to any target."
  ]

def altarOfDementia : CardDef :=
  fromOracle [
    "Altar of Dementia",
    "{2}",
    "Artifact",
    "Sacrifice a creature: Target player mills cards equal to the sacrificed creature's power."
  ]

def blackbladeReforged : CardDef :=
  fromOracle [
    "Blackblade Reforged",
    "{2}",
    "Legendary Artifact — Equipment",
    "Equipped creature gets +1/+1 for each land you control.",
    "Equip legendary creature {3}",
    "Equip {7}"
  ]

def boneSaw : CardDef :=
  fromOracle [
    "Bone Saw",
    "{0}",
    "Artifact — Equipment",
    "Equipped creature gets +1/+0.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def cagedSun : CardDef :=
  fromOracle [
    "Caged Sun",
    "{6}",
    "Artifact",
    "As this artifact enters, choose a color.",
    "Creatures you control of the chosen color get +1/+1.",
    "Whenever a land's ability causes you to add one or more mana of the chosen color, add an additional one mana of that color."
  ]

def chromaticStar : CardDef :=
  fromOracle [
    "Chromatic Star",
    "{1}",
    "Artifact",
    "{1}, {T}, Sacrifice this artifact: Add one mana of any color.",
    "When this artifact is put into a graveyard from the battlefield, draw a card."
  ]

def defenseGrid : CardDef :=
  fromOracle [
    "Defense Grid",
    "{2}",
    "Artifact",
    "Each spell costs {3} more to cast except during its controller's turn."
  ]

def doorToNothingness : CardDef :=
  fromOracle [
    "Door to Nothingness",
    "{5}",
    "Artifact",
    "This artifact enters tapped.",
    "{W}{W}{U}{U}{B}{B}{R}{R}{G}{G}, {T}, Sacrifice this artifact: Target player loses the game."
  ]

def elsewhereFlask : CardDef :=
  fromOracle [
    "Elsewhere Flask",
    "{2}",
    "Artifact",
    "When this artifact enters, draw a card.",
    "Sacrifice this artifact: Choose a basic land type. Each land you control becomes that type until end of turn."
  ]

def ivoryTower : CardDef :=
  fromOracle [
    "Ivory Tower",
    "{1}",
    "Artifact",
    "At the beginning of your upkeep, you gain X life, where X is the number of cards in your hand minus 4."
  ]

def journeyersKite : CardDef :=
  fromOracle [
    "Journeyer's Kite",
    "{2}",
    "Artifact",
    "{3}, {T}: Search your library for a basic land card, reveal it, put it into your hand, then shuffle."
  ]

def keeningStone : CardDef :=
  fromOracle [
    "Keening Stone",
    "{6}",
    "Artifact",
    "{5}, {T}: Target player mills X cards, where X is the number of cards in that player's graveyard."
  ]

def liquimetalCoating : CardDef :=
  fromOracle [
    "Liquimetal Coating",
    "{2}",
    "Artifact",
    "{T}: Target permanent becomes an artifact in addition to its other types until end of turn."
  ]

def lodestoneGolem : CardDef :=
  fromOracle [
    "Lodestone Golem",
    "{4}",
    "Artifact Creature — Golem",
    "5/3",
    "Nonartifact spells cost {1} more to cast."
  ]

def mesmericOrb : CardDef :=
  fromOracle [
    "Mesmeric Orb",
    "{2}",
    "Artifact",
    "Whenever a permanent becomes untapped, that permanent's controller mills a card."
  ]

def millstone : CardDef :=
  fromOracle [
    "Millstone",
    "{2}",
    "Artifact",
    "{2}, {T}: Target player mills two cards."
  ]

def phyrexianProcessor : CardDef :=
  fromOracle [
    "Phyrexian Processor",
    "{4}",
    "Artifact",
    "As this artifact enters, pay any amount of life.",
    "{4}, {T}: Create an X/X black Phyrexian Minion creature token, where X is the life paid as this artifact entered."
  ]

def phyrexianRevoker : CardDef :=
  fromOracle [
    "Phyrexian Revoker",
    "{2}",
    "Artifact Creature — Phyrexian Horror",
    "2/1",
    "As this creature enters, choose a nonland card name.",
    "Activated abilities of sources with the chosen name can't be activated."
  ]

def platinumAngel : CardDef :=
  fromOracle [
    "Platinum Angel",
    "{7}",
    "Artifact Creature — Angel",
    "4/4",
    "Flying",
    "You can't lose the game and your opponents can't win the game."
  ]

def precursorGolem : CardDef :=
  fromOracle [
    "Precursor Golem",
    "{5}",
    "Artifact Creature — Golem",
    "3/3",
    "When this creature enters, create two 3/3 colorless Golem artifact creature tokens.",
    "Whenever a player casts an instant or sorcery spell that targets only a single Golem, that player copies that spell for each other Golem that spell could target. Each copy targets a different one of those Golems."
  ]

def quicksilverAmulet : CardDef :=
  fromOracle [
    "Quicksilver Amulet",
    "{4}",
    "Artifact",
    "{4}, {T}: You may put a creature card from your hand onto the battlefield."
  ]

def quietusSpike : CardDef :=
  fromOracle [
    "Quietus Spike",
    "{3}",
    "Artifact — Equipment",
    "Equipped creature has deathtouch.",
    "Whenever equipped creature deals combat damage to a player, that player loses half their life, rounded up.",
    "Equip {3}"
  ]

def runechantersPike : CardDef :=
  fromOracle [
    "Runechanter's Pike",
    "{2}",
    "Artifact — Equipment",
    "Equipped creature has first strike and gets +X/+0, where X is the number of instant and sorcery cards in your graveyard.",
    "Equip {2}"
  ]

def semblanceAnvil : CardDef :=
  fromOracle [
    "Semblance Anvil",
    "{3}",
    "Artifact",
    "Imprint — When this artifact enters, you may exile a nonland card from your hand.",
    "Spells you cast that share a card type with the exiled card cost {2} less to cast."
  ]

def sigilOfValor : CardDef :=
  fromOracle [
    "Sigil of Valor",
    "{2}",
    "Artifact — Equipment",
    "Whenever equipped creature attacks alone, it gets +1/+1 until end of turn for each other creature you control.",
    "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
  ]

def staffOfDomination : CardDef :=
  fromOracle [
    "Staff of Domination",
    "{3}",
    "Artifact",
    "{1}: Untap this artifact.",
    "{2}, {T}: You gain 1 life.",
    "{3}, {T}: Untap target creature.",
    "{4}, {T}: Tap target creature.",
    "{5}, {T}: Draw a card."
  ]

def sunderingTitan : CardDef :=
  fromOracle [
    "Sundering Titan",
    "{8}",
    "Artifact Creature — Golem",
    "7/10",
    "When this creature enters or leaves the battlefield, choose a land of each basic land type, then destroy those lands."
  ]

def wurmcoilEngine : CardDef :=
  fromOracle [
    "Wurmcoil Engine",
    "{6}",
    "Artifact Creature — Phyrexian Wurm",
    "6/6",
    "Deathtouch, lifelink",
    "When this creature dies, create a 3/3 colorless Phyrexian Wurm artifact creature token with deathtouch and a 3/3 colorless Phyrexian Wurm artifact creature token with lifelink."
  ]

/-- All 63 unique playable cards in *The Brothers' War Retro Artifacts* (BRR). -/
@[irreducible, noinline] def theBrothersWarRetroArtifactsCards : Array CardDef := #[
  adaptiveAutomaton, aetherfluxReservoir, altarOfDementia, ashnodsAltar,
  astralCornucopia, blackbladeReforged, boneSaw, burnishedHart,
  cagedSun, chromaticLantern, chromaticStar, cloudKey,
  defenseGrid, doorToNothingness, elsewhereFlask, foundryInspector,
  gildedLotus, goblinCharbelcher, helmOfTheHost, howlingMine,
  ichorWellspring, inspiringStatuary, ivoryTower, jalumTome,
  journeyersKite, keeningStone, keyToTheCity, liquimetalCoating,
  lodestoneGolem, mazemindTome, mesmericOrb, millstone,
  mindsEye, mishrasBauble, moxAmber, mysticForge,
  ornithopter, perilousVault, phyrexianProcessor, phyrexianRevoker,
  platinumAngel, precursorGolem, pristineTalisman, psychosisCrawler,
  quicksilverAmulet, quietusSpike, ramosDragonEngine, runechantersPike,
  scrapTrawler, sculptingSteel, selfAssembler, semblanceAnvil,
  sigilOfValor, soulGuideLantern, springleafDrum, staffOfDomination,
  sunderingTitan, swiftfootBoots, swordOfTheMeek, thornOfAmethyst,
  unwindingClock, wellOfLostDreams, wurmcoilEngine
]

end Mtg.Engine.Catalog
