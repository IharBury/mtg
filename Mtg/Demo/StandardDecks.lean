import Mtg.Engine.Deck
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Aetherdrift
import Mtg.Engine.Catalog.AvatarTheLastAirbender
import Mtg.Engine.Catalog.Duskmourn
import Mtg.Engine.Catalog.EdgeOfEternities
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.MarvelsSpiderMan
import Mtg.Engine.Catalog.MurdersAtKarlovManor
import Mtg.Engine.Catalog.OutlawsOfThunderJunction
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Catalog.TheZetaSet

/-!
# Built-in Standard Constructed Decks

60-card Standard constructed decks (CR 100.2a) with 15-card sideboards (CR 100.4a),
selectable on the `mtg-demo` command line via dedicated `--deck` IDs:

- `azorius-momo`: Azorius Momo (Game 1 mainboard + 15-card sideboard)
- `4c-control`: 4c Control (Game 1 mainboard + 15-card sideboard)
- `azorius-momo-vs-4c-control`: Azorius Momo post-sideboard configuration optimized
  against 4c Control (`+2 The Theorist, Jace Beleren`, `+2 Spell Pierce`,
  `+2 Spider-Sense`, `+1 Disdainful Stroke`; `-2 Seam Rip`, `-1 Guiding Hydra`,
  `-1 Nurturing Pixie`, `-1 Erode`, `-1 Springleaf Drum`, `-1 Practiced Offense`)
- `4c-control-vs-azorius-momo`: 4c Control post-sideboard configuration optimized
  against Azorius Momo (`+2 Day of Judgment`, `+2 Strategic Betrayal`,
  `+2 Emeritus of Ideation`, `+1 Thor, God of Thunder`, `+2 Negate`;
  `-1 Spell Snare`, `-2 Together as One`, `-2 Twinned Vision`, `-2 Flashback`,
  `-1 Jeskai Revelation`, `-1 Tablet of Discovery`)
-/

namespace Mtg.Demo

open Mtg.Engine
open Mtg.Engine.Catalog

/-- Azorius Momo Standard mainboard (60 cards). -/
def azoriusMomoDeck : Array CardDef :=
  copies 4 daydream ++
  copies 2 erode ++
  copies 4 floodfarmVerge ++
  copies 3 gleamingBastion ++
  #[guidingHydra] ++
  copies 4 hallowedFountain ++
  #[island] ++
  copies 4 momoFriendlyFlier ++
  copies 2 multiversalPassage ++
  #[nurturingPixie] ++
  copies 7 plains ++
  copies 4 practicedOffense ++
  copies 4 quantumRiddler ++
  copies 4 sageOfTheSkies ++
  copies 2 seamRip ++
  copies 4 springleafDrum ++
  copies 4 starfieldShepherd ++
  copies 4 steamcoreScholar ++
  #[theWondrousWasp]

/-- Azorius Momo Standard sideboard (15 cards). -/
def azoriusMomoSideboard : Array CardDef :=
  #[avatarsWrath] ++
  copies 3 clarionConqueror ++
  #[disdainfulStroke, ghostVacuum] ++
  copies 2 seamRip ++
  #[settleTheWreckage] ++
  copies 2 spellPierce ++
  copies 2 spiderSense ++
  copies 2 theTheoristJaceBeleren

/-- Azorius Momo post-sideboard configuration vs. 4c Control (60 cards).
In (+7): `2 The Theorist, Jace Beleren`, `2 Spell Pierce`, `2 Spider-Sense`,
`1 Disdainful Stroke`.
Out (-7): `2 Seam Rip`, `1 Guiding Hydra`, `1 Nurturing Pixie`, `1 Erode`,
`1 Springleaf Drum`, `1 Practiced Offense`. -/
def azoriusMomoVs4cControlDeck : Array CardDef :=
  copies 4 daydream ++
  #[disdainfulStroke, erode] ++
  copies 4 floodfarmVerge ++
  copies 3 gleamingBastion ++
  copies 4 hallowedFountain ++
  #[island] ++
  copies 4 momoFriendlyFlier ++
  copies 2 multiversalPassage ++
  copies 7 plains ++
  copies 3 practicedOffense ++
  copies 4 quantumRiddler ++
  copies 4 sageOfTheSkies ++
  copies 2 spellPierce ++
  copies 2 spiderSense ++
  copies 3 springleafDrum ++
  copies 4 starfieldShepherd ++
  copies 4 steamcoreScholar ++
  copies 2 theTheoristJaceBeleren ++
  #[theWondrousWasp]

/-- Remaining 15-card sideboard for `azoriusMomoVs4cControlDeck`. -/
def azoriusMomoVs4cControlSideboard : Array CardDef :=
  #[avatarsWrath] ++
  copies 3 clarionConqueror ++
  #[erode, ghostVacuum, guidingHydra, nurturingPixie, practicedOffense] ++
  copies 4 seamRip ++
  #[settleTheWreckage, springleafDrum]

/-- 4c Control Standard mainboard (60 cards). -/
def fourColorControlDeck : Array CardDef :=
  copies 2 consultTheStarCharts ++
  #[coriMountainMonastery] ++
  copies 2 dayOfJudgment ++
  copies 2 fireMagic ++
  copies 2 flashback ++
  copies 2 gloomlakeVerge ++
  #[godlessShrine] ++
  copies 4 greatHallOfTheBiblioplex ++
  copies 2 hallowedFountain ++
  copies 4 inevitableDefeat ++
  #[island] ++
  copies 4 jeskaiRevelation ++
  #[mistriseVillage, multiversalPassage] ++
  copies 3 noMoreLies ++
  #[plains] ++
  copies 3 sacredFoundry ++
  copies 2 sear ++
  copies 2 shatteredSanctum ++
  #[spellSnare] ++
  copies 4 steamVents ++
  copies 4 stockUp ++
  #[stormcarvedCoast, sunbillowVerge, sundownPass] ++
  copies 4 tabletOfDiscovery ++
  copies 2 togetherAsOne ++
  copies 2 twinnedVision

/-- 4c Control Standard sideboard (15 cards). -/
def fourColorControlSideboard : Array CardDef :=
  #[ancientVendetta] ++
  copies 2 dayOfJudgment ++
  copies 2 emeritusOfIdeation ++
  copies 2 flashfreeze ++
  copies 2 negate ++
  #[outrageousRobbery] ++
  copies 2 spellSnare ++
  copies 2 strategicBetrayal ++
  #[thorGodOfThunder]

/-- 4c Control post-sideboard configuration vs. Azorius Momo (60 cards).
In (+9): `2 Day of Judgment`, `2 Strategic Betrayal`, `2 Emeritus of Ideation`,
`1 Thor, God of Thunder`, `2 Negate`.
Out (-9): `1 Spell Snare`, `2 Together as One`, `2 Twinned Vision`,
`2 Flashback`, `1 Jeskai Revelation`, `1 Tablet of Discovery`. -/
def fourColorControlVsAzoriusMomoDeck : Array CardDef :=
  copies 2 consultTheStarCharts ++
  #[coriMountainMonastery] ++
  copies 4 dayOfJudgment ++
  copies 2 emeritusOfIdeation ++
  copies 2 fireMagic ++
  copies 2 gloomlakeVerge ++
  #[godlessShrine] ++
  copies 4 greatHallOfTheBiblioplex ++
  copies 2 hallowedFountain ++
  copies 4 inevitableDefeat ++
  #[island] ++
  copies 3 jeskaiRevelation ++
  #[mistriseVillage, multiversalPassage] ++
  copies 2 negate ++
  copies 3 noMoreLies ++
  #[plains] ++
  copies 3 sacredFoundry ++
  copies 2 sear ++
  copies 2 shatteredSanctum ++
  copies 4 steamVents ++
  copies 4 stockUp ++
  #[stormcarvedCoast] ++
  copies 2 strategicBetrayal ++
  #[sunbillowVerge, sundownPass] ++
  copies 3 tabletOfDiscovery ++
  #[thorGodOfThunder]

/-- Remaining 15-card sideboard for `fourColorControlVsAzoriusMomoDeck`. -/
def fourColorControlVsAzoriusMomoSideboard : Array CardDef :=
  #[ancientVendetta] ++
  copies 2 flashback ++
  copies 2 flashfreeze ++
  #[jeskaiRevelation, outrageousRobbery] ++
  copies 3 spellSnare ++
  #[tabletOfDiscovery] ++
  copies 2 togetherAsOne ++
  copies 2 twinnedVision

/-- Built-in Standard constructed decks selectable via `--deck ID`. -/
inductive StandardDeck where
  | azoriusMomo
  | fourColorControl
  | azoriusMomoVs4cControl
  | fourColorControlVsAzoriusMomo
deriving Repr, Inhabited, DecidableEq

namespace StandardDeck

/-- Every built-in Standard deck. -/
def all : Array StandardDeck := #[
  .azoriusMomo,
  .fourColorControl,
  .azoriusMomoVs4cControl,
  .fourColorControlVsAzoriusMomo
]

/-- Canonical CLI `--deck` identifier. -/
def id : StandardDeck → String
  | .azoriusMomo => "azorius-momo"
  | .fourColorControl => "4c-control"
  | .azoriusMomoVs4cControl => "azorius-momo-vs-4c-control"
  | .fourColorControlVsAzoriusMomo => "4c-control-vs-azorius-momo"

/-- Human-readable deck name for console output. -/
def displayName : StandardDeck → String
  | .azoriusMomo => "Azorius Momo"
  | .fourColorControl => "4c Control"
  | .azoriusMomoVs4cControl => "Azorius Momo (vs. 4c Control)"
  | .fourColorControlVsAzoriusMomo => "4c Control (vs. Azorius Momo)"

/-- 60-card mainboard for a built-in Standard deck. -/
def deck : StandardDeck → Array CardDef
  | .azoriusMomo => azoriusMomoDeck
  | .fourColorControl => fourColorControlDeck
  | .azoriusMomoVs4cControl => azoriusMomoVs4cControlDeck
  | .fourColorControlVsAzoriusMomo => fourColorControlVsAzoriusMomoDeck

/-- 15-card sideboard for a built-in Standard deck (CR 100.4a). -/
def sideboard : StandardDeck → Array CardDef
  | .azoriusMomo => azoriusMomoSideboard
  | .fourColorControl => fourColorControlSideboard
  | .azoriusMomoVs4cControl => azoriusMomoVs4cControlSideboard
  | .fourColorControlVsAzoriusMomo => fourColorControlVsAzoriusMomoSideboard

end StandardDeck

/-- Parse a built-in Standard deck CLI identifier (case-insensitive). -/
def parseStandardDeck (token : String) : Except String StandardDeck :=
  match token.map Char.toLower with
  | "azorius-momo" => .ok .azoriusMomo
  | "4c-control" => .ok .fourColorControl
  | "azorius-momo-vs-4c-control" => .ok .azoriusMomoVs4cControl
  | "4c-control-vs-azorius-momo" => .ok .fourColorControlVsAzoriusMomo
  | _ =>
    .error s!"Unknown Standard deck: {token} (azorius-momo, 4c-control, azorius-momo-vs-4c-control, or 4c-control-vs-azorius-momo)"

end Mtg.Demo
