import Mtg.Engine.Card
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Catalog.MarvelUniverse

/-!
# Omenpaths Bonus Sheet catalog

Oracle characteristics for every unique card in *Omenpaths Bonus Sheet* (OMB).
Every card in OMB is a reprint of a card already defined from official Gatherer
Oracle text in earlier catalog modules (`Catalog`, `HobbitEternal`,
`RealityFractureCommander`, `StarTrekCommander`, `TheZetaSet`, and
`MarvelUniverse`), so every entry is reused directly with every rules line
modeled and no printed-text fallbacks.

Source: Gatherer set `OMB` (https://gatherer.wizards.com/sets/OMB; 40 English
printings, all unique Oracle cards; titled *Omenpaths Bonus Sheet* on Gatherer).
When Scryfall does not match Gatherer, Gatherer is authoritative.
-/

namespace Mtg.Engine.Catalog

open Mtg.Engine

/-- Every unique Gatherer card in *Omenpaths Bonus Sheet* (OMB). -/
@[irreducible, noinline] def omenpathsBonusSheetCards : Array CardDef := #[
  alibouAncientWitness,
  arachnogenesis,
  arastaOfTheEndlessWeb,
  beastWithin,
  cleverImpersonator,
  comeuppance,
  counterspell,
  feedTheSwarm,
  goblinBombardment,
  heroicIntervention,
  hex,
  huntersInsight,
  infernalGrasp,
  leylineBinding,
  lorthosTheTidemaker,
  mindbreakTrap,
  mysticConfluence,
  najeelaTheBladeBlossom,
  nineLives,
  oppositionAgent,
  parallelLives,
  pathToExile,
  ponder,
  reanimate,
  relentlessAssault,
  reprieve,
  restInPeace,
  riteOfReplication,
  savageBeating,
  sawInHalf,
  shock,
  silkguard,
  skithiryxTheBlightDragon,
  tangle,
  terminate,
  thrillOfPossibility,
  traumatize,
  unexpectedWindfall,
  weddingRing,
  windsOfChange
]

end Mtg.Engine.Catalog
