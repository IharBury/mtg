import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.StarTrekStardates
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.MysteryBoosterCommanderAcorn
import Mtg.Engine.Catalog.SpecialGuests
import Mtg.Engine.Catalog.TheZetaSet
import Mtg.Engine.Catalog.PromoCards
import Mtg.Engine.Catalog.MarvelSuperHeroesCommander
import Mtg.Engine.Catalog.MarvelUniverse
import Mtg.Engine.Catalog.SecretsOfStrixhaven
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenMysticalArchive
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtles
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesCommander
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Catalog.LorwynEclipsed
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Catalog.AvatarTheLastAirbender
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.MarvelsSpiderMan
import Mtg.Engine.Catalog.MarvelsSpiderManSpe
import Mtg.Engine.Catalog.ThroughTheOmenpaths
import Mtg.Engine.Catalog.OmenpathsBonusSheet
import Mtg.Engine.Catalog.EdgeOfEternities
import Mtg.Engine.Catalog.EdgeOfEternitiesCommander
import Mtg.Engine.Catalog.EdgeOfEternitiesBonusSheet
import Mtg.Engine.Catalog.FinalFantasy
import Mtg.Engine.Catalog.FinalFantasyCommander
import Mtg.Engine.Catalog.FinalFantasyThroughTheAges
import Mtg.Engine.Catalog.TarkirDragonstorm
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Catalog.Aetherdrift
import Mtg.Engine.Catalog.AetherdriftCommander
import Mtg.Engine.Catalog.InnistradRemastered
import Mtg.Engine.Catalog.FoundationsJumpstart
import Mtg.Engine.Catalog.Foundations
import Mtg.Engine.Catalog.FoundationsCommander
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.MysteryBooster2Eternal
import Mtg.Engine.Catalog.Duskmourn
import Mtg.Engine.Catalog.DuskmournCommander
import Mtg.Engine.Catalog.Bloomburrow
import Mtg.Engine.Catalog.BloomburrowCommander
import Mtg.Engine.Catalog.AssassinsCreed
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Catalog.OutlawsOfThunderJunction
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionBreakingNews
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionTheBigScore
import Mtg.Engine.Catalog.Fallout
import Mtg.Engine.Catalog.MurdersAtKarlovManor
import Mtg.Engine.Catalog.RavnicaClueEdition
import Mtg.Engine.Catalog.MurdersAtKarlovManorCommander
import Mtg.Engine.Catalog.RavnicaRemastered
import Mtg.Engine.Catalog.LostCavernsOfIxalanCommander
import Mtg.Engine.Catalog.LostCavernsOfIxalan
import Mtg.Engine.Catalog.JurassicWorldCollection
import Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarth
import Mtg.Engine.Catalog.LordOfTheRingsTalesOfMiddleEarthCommander
import Mtg.Engine.Catalog.DoctorWho
import Mtg.Engine.Catalog.WildsOfEldraine
import Mtg.Engine.Catalog.WildsOfEldraineCommander

/-!
# Supported catalog

Every card the engine can resolve by English name. Deck lists look names up
in `supportedCatalogCards`.
-/

namespace Mtg.Engine

open Catalog

/-- Every card in the engine catalog. -/
@[irreducible, noinline] def supportedCatalogCards : Array CardDef :=
  #[grizzlyBears, grayOgre, hillGiant, canyonMinotaur, ragingGoblin,
    llanowarElves, crawWurm, centaurCourser, rumblingBaloth, giantSpider,
    lightningBolt, shock, giantGrowth]
    ++ Catalog.hobbitCards
    ++ Catalog.hobbitEternalCards
    ++ Catalog.mshCards
    ++ Catalog.realityFractureCards
    ++ Catalog.realityFractureCommanderCards
    ++ Catalog.starTrekCards
    ++ Catalog.starTrekCommanderCards
    ++ Catalog.starTrekStardatesCards
    ++ Catalog.mysteryBoosterCommanderCards
    ++ Catalog.mysteryBoosterCommanderAcornCards
    ++ Catalog.specialGuestsCards
    ++ Catalog.theZetaSetCards
    ++ Catalog.prmCards
    ++ Catalog.marvelSuperHeroesCommanderCards
    ++ Catalog.marCards
    ++ Catalog.secretsOfStrixhavenCards
    ++ Catalog.secretsOfStrixhavenCommanderCards
    ++ Catalog.secretsOfStrixhavenMysticalArchiveCards
    ++ Catalog.teenageMutantNinjaTurtlesCards
    ++ Catalog.teenageMutantNinjaTurtlesCommanderCards
    ++ Catalog.teenageMutantNinjaTurtlesSourceMaterialCards
    ++ Catalog.lorwynEclipsedCards
    ++ Catalog.lorwynEclipsedCommanderCards
    ++ Catalog.avatarTheLastAirbenderCards
    ++ Catalog.avatarTheLastAirbenderExtraCards
    ++ Catalog.marvelsSpiderManCards
    ++ Catalog.marvelsSpiderManSpeCards
    ++ Catalog.throughTheOmenpathsCards
    ++ Catalog.omenpathsBonusSheetCards
    ++ Catalog.edgeOfEternitiesCards
    ++ Catalog.edgeOfEternitiesCommanderCards
    ++ Catalog.edgeOfEternitiesBonusSheetCards
    ++ Catalog.finalFantasyCards
    ++ Catalog.finalFantasyCommanderCards
    ++ Catalog.finalFantasyThroughTheAgesCards
    ++ Catalog.tarkirDragonstormCards
    ++ Catalog.tarkirDragonstormCommanderCards
    ++ Catalog.aetherdriftCards
    ++ Catalog.aetherdriftCommanderCards
    ++ Catalog.innistradRemasteredCards
    ++ Catalog.foundationsJumpstartCards
    ++ Catalog.foundationsCards
    ++ Catalog.foundationsCommanderCards
    ++ Catalog.mysteryBooster2Cards
    ++ Catalog.mysteryBooster2EternalCards
    ++ Catalog.duskmournCards
    ++ Catalog.duskmournCommanderCards
    ++ Catalog.bloomburrowCards
    ++ Catalog.bloomburrowCommanderCards
    ++ Catalog.assassinsCreedCards
    ++ Catalog.modernHorizons3CommanderCards
    ++ Catalog.modernHorizons3Cards
    ++ Catalog.outlawsOfThunderJunctionCards
    ++ Catalog.outlawsOfThunderJunctionBreakingNewsCards
    ++ Catalog.outlawsOfThunderJunctionCommanderCards
    ++ Catalog.outlawsOfThunderJunctionTheBigScoreCards
    ++ Catalog.falloutCards
    ++ Catalog.murdersAtKarlovManorCards
    ++ Catalog.ravnicaClueEditionCards
    ++ Catalog.murdersAtKarlovManorCommanderCards
    ++ Catalog.ravnicaRemasteredCards
    ++ Catalog.lostCavernsOfIxalanCommanderCards
    ++ Catalog.lostCavernsOfIxalanCards
    ++ Catalog.jurassicWorldCollectionCards
    ++ Catalog.lordOfTheRingsTalesOfMiddleEarthCards
    ++ Catalog.lordOfTheRingsTalesOfMiddleEarthCommanderCards
    ++ Catalog.doctorWhoCards
    ++ Catalog.wildsOfEldraineCards
    ++ Catalog.wildsOfEldraineCommanderCards

end Mtg.Engine
