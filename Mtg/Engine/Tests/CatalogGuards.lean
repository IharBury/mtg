import Mtg.Engine.Tests.AstBuilders
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFracture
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

/-!
# Catalog helper and single-card parse guards

Relocated out of `Catalog.lean` and the set catalog modules so production
catalog files carry zero elaboration-time `#guard` work, and spot checks inspect
individual card definitions directly instead of scanning whole set arrays.
-/

namespace Mtg.Engine.Tests.CatalogGuards

open Mtg.Engine
open Mtg.Engine.Catalog

/-! ### Core `Catalog.lean` helpers and staples -/

#guard (legendaryCreature "Silent Legend" ManaCost.empty #[] 1 1).hasSupertype .legendary
#guard (creature "Silent Legend" ManaCost.empty #[] 1 1 (supertypes := #[.legendary])).hasSupertype .legendary
#guard (instant "Silent Bolt" (ManaCost.ofColor .red) "" (some (Effect.dealDamage 1))).isInstant
#guard (sorcery "Silent Flame" (ManaCost.ofColor .red) "" (some (Effect.dealDamage 1))).isSorcery

#guard
  let c := mountain
  c.colors.isColorless && !c.hasSorcerySpeed &&
    (c.summary.splitOn "{T}: Add {R}").length > 1 &&
    (c.summary.splitOn "{0}").length == 1 &&
    c.summary == "Mountain Basic Land — Mountain ({T}: Add {R}.)"
#guard (plains.summary.splitOn "({T}: Add {W}.)").length > 1
#guard (island.summary.splitOn "({T}: Add {U}.)").length > 1
#guard (swamp.summary.splitOn "({T}: Add {B}.)").length > 1
#guard (forest.summary.splitOn "({T}: Add {G}.)").length > 1

#guard
  let c := grizzlyBears
  c.colors.isMonocolored && c.hasSorcerySpeed && !c.hasType .instant
#guard
  let c := lightningBolt
  !c.hasSorcerySpeed && c.hasType .instant && c.hasCastKind .burn && !c.hasCastKind .pump &&
    (c.spellEffect.map Effect.castKind) == some .burn &&
    (c.summary.splitOn "deals 3 damage").length > 1 &&
    (c.summary.splitOn "{R}").length > 1
#guard
  let c := ragingGoblin
  c.hasSimpleKeyword .haste && (c.summary.splitOn "haste").length > 1
#guard (llanowarElves.summary.splitOn "{T}: Add {G}").length > 1
#guard
  let c := giantSpider
  c.hasSimpleKeyword .reach && (c.summary.splitOn "reach").length > 1
#guard
  let c := giantGrowth
  c.spellEffect == some (Effect.pump 3 3) && c.isInstant &&
    c.hasCastKind .pump && (c.spellEffect.map Effect.castKind) == some .pump

#guard
  let ab := equipAbility (ManaCost.ofGeneric 3)
  ab.isSorcerySpeed && ab.effect == Effect.attachToTargetCreatureYouControl
#guard
  let ab := activated (Effect.sourceGets 2 2) (payLife := 2) (turnLimit? := some 1)
  ab.cost.payLife == 2 && ab.isOnceEachTurn
#guard (adventure "Spew Flame" (ManaCost.ofGenericAndColor 4 .red) ""
  (Effect.dealDamageToCreature 5)).subtypes.any (· == "Adventure")
#guard (land "Silent Passage" "{T}: Add {C}.").isLand
#guard (artifact "Silent Spear" (ManaCost.ofGeneric 1) ""
  (subtypes := #[.equipment])).isEquipment
#guard
  let c := equipment "Silent Blade" (ManaCost.ofGeneric 1) "" (ManaCost.ofGeneric 2)
  c.isEquipment && c.activatedAbilities == #[equipAbility (ManaCost.ofGeneric 2)]
#guard
  let c := artifactCreature "Silent Construct" ManaCost.empty #[.construct] 1 1
    (supertypes := #[.legendary])
  c.hasSupertype .legendary && c.hasType .artifact && c.hasType .creature
#guard (KeywordAbility.mergeAll #[#[Keyword.flying], #[Keyword.trample], #[Keyword.haste]]) ==
  #[Keyword.flying, Keyword.trample, Keyword.haste]
#guard (aura "Silent Strands" (ManaCost.ofGenericAndColor 3 .green) "").isAura

/-! ### Individual card spot checks (relocated from set catalog modules) -/

#guard
  let c := titaniaRuggedRumbler
  c.additionalCosts == #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)] &&
    c.wardCosts == #[CostSpec.discardCardOrPayGeneric 2] &&
    c.announcesAdditionalCost

#guard academicAscent.name == "Academic Ascent" && academicAscent.empowerPlaneswalkerAmount? == some 2
#guard
  let c := blossomBlessedAngel
  c.name == "Blossom-Blessed Angel" && c.entersPrepared &&
    c.prepareFace.any (fun a => a.name == "Seed Suture")
#guard
  let c := countersculpt
  c.name == "Countersculpt" &&
    c.additionalCosts == #[AdditionalCostSpec.mandatory (CostSpec.beholdOrPayGeneric .jace 1)]

#guard
  let c := ussEnterpriseDGalaxyClass
  c.name == "U.S.S. Enterprise-D, Galaxy-Class" && c.hasSimpleKeyword .station && c.hasSubtype .spacecraft
#guard federationResupply.name == "Federation Resupply" && federationResupply.beamMeUpCost?.isSome
#guard engineeredExplosives.name == "Engineered Explosives" && engineeredExplosives.hasSimpleKeyword .sunburst
#guard hitIt.name == "Hit It!" && hitIt.modellingError?.isNone
#guard allGoodThings.name == "All Good Things . . ." && allGoodThings.modellingError?.isNone

#guard worldAtWar.name == "World at War" && worldAtWar.hasSimpleKeyword (.mechanic .rebound)
#guard ownTheDay.name == "Own the Day" && ownTheDay.modellingError?.isNone
#guard
  let c := chronomanticEscape
  c.name == "Chronomantic Escape" && c.keywords.any (fun | .suspend 3 _ => true | _ => false)
#guard
  let c := imperialHullbreachers
  c.name == "Imperial Hullbreachers" &&
    c.keywords.any (fun | .squad _ => true | _ => false) &&
    c.hasSimpleKeyword (.mechanic .battleCry)
#guard
  let c := everflowingChalice
  c.name == "Everflowing Chalice" && c.keywords.any (fun | .multikicker _ => true | _ => false)
#guard hughFirstOfMany.name == "Hugh, First of Many" && hughFirstOfMany.modellingError?.isNone
#guard voxChildOfTheCollective.name == "Võx, Child of the Collective" && voxChildOfTheCollective.modellingError?.isNone
#guard
  let c := queensDiamond
  c.name == "Queen's Diamond" && c.hasSimpleKeyword .station && c.hasSubtype .spacecraft

#guard drivnodCarnageDominus.name == "Drivnod, Carnage Dominus" &&
  drivnodCarnageDominus.activatedAbilities.any (·.cost.mana.hasPhyrexian)
#guard flareOfFortitude.name == "Flare of Fortitude" && flareOfFortitude.modellingError?.isNone
#guard mogisGodOfSlaughter.name == "Mogis, God of Slaughter" && mogisGodOfSlaughter.modellingError?.isNone
#guard rikuOfManyPaths.name == "Riku of Many Paths" && rikuOfManyPaths.modellingError?.isNone
#guard senTriplets.name == "Sen Triplets" && senTriplets.modellingError?.isNone
#guard talonGatesOfMadara.name == "Talon Gates of Madara" && talonGatesOfMadara.modellingError?.isNone

#guard ashayasEnduringBond.name == "Ashaya's Enduring Bond" && ashayasEnduringBond.isLegendarySorcery &&
  ashayasEnduringBond.canBeCommander && ashayasEnduringBond.modellingError?.isNone
#guard dragonsSmile.name == "Dragon's Smile" && dragonsSmile.modellingError?.isNone
#guard eldaConjurerOfSpectacle.name == "Elda, Conjurer of Spectacle" && eldaConjurerOfSpectacle.modellingError?.isNone
#guard itazuraLingeringWick.name == "Itazura, Lingering Wick" && itazuraLingeringWick.modellingError?.isNone
#guard jeweledAmulet.name == "Jeweled Amulet" && jeweledAmulet.modellingError?.isNone
#guard missHighwater.name == "Miss Highwater" && missHighwater.modellingError?.isNone
#guard seleniaTheCursedHeart.name == "Selenia, the Cursed Heart" && seleniaTheCursedHeart.modellingError?.isNone
#guard theUnluckiestPlaneswalker.name == "The Unluckiest Planeswalker" &&
  theUnluckiestPlaneswalker.canBeCommander && theUnluckiestPlaneswalker.modellingError?.isNone
#guard yumeChroniclerOfValor.name == "Yume, Chronicler of Valor" && yumeChroniclerOfValor.modellingError?.isNone

#guard rubyCollector.name == "Ruby Collector" && rubyCollector.modellingError?.isNone
#guard caseOfTheLostWitness.name == "Case of the Lost Witness" &&
  caseOfTheLostWitness.hasSubtype .«case» && caseOfTheLostWitness.modellingError?.isNone
#guard emeraldCollector.name == "Emerald Collector" && emeraldCollector.modellingError?.isNone
#guard oracleOfTheAlpha.name == "Oracle of the Alpha" && oracleOfTheAlpha.modellingError?.isNone
#guard pearlCollector.name == "Pearl Collector" && pearlCollector.modellingError?.isNone
#guard perforatorCrocodile.name == "Perforator Crocodile" && perforatorCrocodile.modellingError?.isNone
#guard overcooked.name == "Overcooked" && overcooked.modellingError?.isNone
#guard sapphireCollector.name == "Sapphire Collector" && sapphireCollector.modellingError?.isNone
#guard jetCollector.name == "Jet Collector" && jetCollector.modellingError?.isNone
#guard euruAcornScrounger.name == "Euru, Acorn Scrounger" && euruAcornScrounger.modellingError?.isNone

#guard lordOfAtlantis.name == "Lord of Atlantis" && lordOfAtlantis.modellingError?.isNone
#guard manaCrypt.name == "Mana Crypt" && manaCrypt.modellingError?.isNone
#guard showAndTell.name == "Show and Tell" && showAndTell.modellingError?.isNone
#guard brazenBorrower.name == "Brazen Borrower" &&
  brazenBorrower.adventure.any (fun a => a.name == "Petty Theft") &&
  brazenBorrower.modellingError?.isNone
#guard expressiveIteration.name == "Expressive Iteration" && expressiveIteration.modellingError?.isNone
#guard solitude.name == "Solitude" &&
  solitude.keywords.any (fun | .evoke _ => true | _ => false) &&
  solitude.modellingError?.isNone
#guard underworldBreach.name == "Underworld Breach" && underworldBreach.modellingError?.isNone
#guard expropriate.name == "Expropriate" && expropriate.modellingError?.isNone
#guard maddeningHex.name == "Maddening Hex" && maddeningHex.modellingError?.isNone
#guard sphinxsTutelage.name == "Sphinx's Tutelage" && sphinxsTutelage.modellingError?.isNone
#guard mistbindClique.name == "Mistbind Clique" &&
  mistbindClique.keywords.any (fun | .champion _ => true | _ => false) &&
  mistbindClique.modellingError?.isNone
#guard sylvanLibrary.name == "Sylvan Library" && sylvanLibrary.modellingError?.isNone
#guard codieVociferousCodex.name == "Codie, Vociferous Codex" && codieVociferousCodex.modellingError?.isNone
#guard libraryOfLeng.name == "Library of Leng" && libraryOfLeng.modellingError?.isNone
#guard necrodominance.name == "Necrodominance" && necrodominance.modellingError?.isNone
#guard rootMaze.name == "Root Maze" && rootMaze.modellingError?.isNone
#guard fleshDuplicate.name == "Flesh Duplicate" && fleshDuplicate.modellingError?.isNone
#guard dargoTheShipwrecker.name == "Dargo, the Shipwrecker" &&
  dargoTheShipwrecker.hasSimpleKeyword (.mechanic .partner) &&
  dargoTheShipwrecker.modellingError?.isNone

#guard animateDead.name == "Animate Dead" && animateDead.modellingError?.isNone
#guard doomsday.name == "Doomsday" && doomsday.modellingError?.isNone
#guard garthOneEye.name == "Garth One-Eye" && garthOneEye.modellingError?.isNone
#guard obekaBruteChronologist.name == "Obeka, Brute Chronologist" &&
  obekaBruteChronologist.modellingError?.isNone
#guard raffineSchemingSeer.name == "Raffine, Scheming Seer" &&
  raffineSchemingSeer.modellingError?.isNone
#guard clownCar.name == "Clown Car" && clownCar.modellingError?.isNone
#guard panopticMirror.name == "Panoptic Mirror" && panopticMirror.modellingError?.isNone
#guard vandalblast.name == "Vandalblast" &&
  vandalblast.keywords.any (fun | .overload _ => true | _ => false) &&
  vandalblast.modellingError?.isNone
#guard fireball.name == "Fireball" && fireball.modellingError?.isNone
#guard chromaticOrrery.name == "Chromatic Orrery" && chromaticOrrery.modellingError?.isNone
#guard darksteelMonolith.name == "Darksteel Monolith" && darksteelMonolith.modellingError?.isNone
#guard laboratoryManiac.name == "Laboratory Maniac" && laboratoryManiac.modellingError?.isNone
#guard lifeFromTheLoam.name == "Life from the Loam" &&
  lifeFromTheLoam.keywords.any (fun | .counted .dredge 3 => true | _ => false) &&
  lifeFromTheLoam.modellingError?.isNone
#guard digThroughTime.name == "Dig Through Time" &&
  digThroughTime.hasSimpleKeyword (.mechanic .delve) &&
  digThroughTime.modellingError?.isNone
#guard wheelOfMisfortune.name == "Wheel of Misfortune" && wheelOfMisfortune.modellingError?.isNone
#guard impsMischief.name == "Imp's Mischief" && impsMischief.modellingError?.isNone
#guard invigorate.name == "Invigorate" && invigorate.modellingError?.isNone
#guard moxTantalite.name == "Mox Tantalite" &&
  moxTantalite.keywords.any (fun | .suspend 3 _ => true | _ => false) &&
  moxTantalite.modellingError?.isNone

#guard peterParker.name == "Peter Parker" &&
  peterParker.otherFace.any (fun b => b.name == "Amazing Spider-Man") &&
  peterParker.modellingError?.isNone
#guard amazingSpiderMan.name == "Amazing Spider-Man" && amazingSpiderMan.modellingError?.isNone
#guard granGran.name == "Gran-Gran" && granGran.modellingError?.isNone
#guard superShredder.name == "Super Shredder" && superShredder.modellingError?.isNone
#guard beholdTheSinisterSix.name == "Behold the Sinister Six!" && beholdTheSinisterSix.modellingError?.isNone
#guard dayOfBlackSun.name == "Day of Black Sun" && dayOfBlackSun.modellingError?.isNone
#guard irohGrandLotus.name == "Iroh, Grand Lotus" &&
  irohGrandLotus.keywords.any (fun | .counted .firebending 2 => true | _ => false) &&
  irohGrandLotus.modellingError?.isNone
#guard jJonahJameson.name == "J. Jonah Jameson" && jJonahJameson.modellingError?.isNone
#guard kataraTheFearless.name == "Katara, the Fearless" && kataraTheFearless.modellingError?.isNone
#guard spicyOatmealPizza.name == "Spicy Oatmeal Pizza" && spicyOatmealPizza.modellingError?.isNone
#guard unluckyCabbageMerchant.name == "Unlucky Cabbage Merchant" && unluckyCabbageMerchant.modellingError?.isNone
#guard courierOfComestibles.name == "Courier of Comestibles" && courierOfComestibles.modellingError?.isNone
#guard sokkaBoldBoomeranger.name == "Sokka, Bold Boomeranger" && sokkaBoldBoomeranger.modellingError?.isNone

#guard moleculeMan.name == "Molecule Man" && moleculeMan.modellingError?.isNone
#guard galactusDevourerOfWorlds.name == "Galactus, Devourer of Worlds" &&
  galactusDevourerOfWorlds.modellingError?.isNone
#guard councilOfReeds.name == "Council of Reeds" && councilOfReeds.modellingError?.isNone
#guard sparkDouble.name == "Spark Double" && sparkDouble.modellingError?.isNone
#guard heroicSacrifice.name == "Heroic Sacrifice" && heroicSacrifice.modellingError?.isNone
#guard reedRichardsSmartestMan.name == "Reed Richards, Smartest Man" &&
  reedRichardsSmartestMan.modellingError?.isNone
#guard hyperionSupremeHero.name == "Hyperion, Supreme Hero" && hyperionSupremeHero.modellingError?.isNone
#guard typhoidMaryFractured.name == "Typhoid Mary, Fractured" && typhoidMaryFractured.modellingError?.isNone
#guard powerPack.name == "Power Pack" && powerPack.modellingError?.isNone
#guard hulksThunderclap.name == "Hulk's Thunderclap" && hulksThunderclap.modellingError?.isNone
#guard collectiveEffort.name == "Collective Effort" &&
  collectiveEffort.keywords.any (fun | .escalate _ => true | _ => false) &&
  collectiveEffort.modellingError?.isNone
#guard tragicArrogance.name == "Tragic Arrogance" && tragicArrogance.modellingError?.isNone
#guard progenitorsIcon.name == "Progenitor's Icon" && progenitorsIcon.modellingError?.isNone
#guard damoclesBaseSwordOfKang.name == "Damocles Base, Sword of Kang" &&
  damoclesBaseSwordOfKang.modellingError?.isNone
#guard triSentinelActOfVengeance.name == "Tri-Sentinel, Act of Vengeance" &&
  triSentinelActOfVengeance.modellingError?.isNone

#guard blackPantherWakandanKing.name == "Black Panther, Wakandan King" &&
  blackPantherWakandanKing.modellingError?.isNone
#guard captainAmericaFirstAvenger.name == "Captain America, First Avenger" &&
  captainAmericaFirstAvenger.modellingError?.isNone
#guard comeuppance.name == "Comeuppance" && comeuppance.modellingError?.isNone
#guard dauthiVoidwalker.name == "Dauthi Voidwalker" && dauthiVoidwalker.modellingError?.isNone
#guard finalShowdown.name == "Final Showdown" &&
  finalShowdown.hasSimpleKeyword (.mechanic .spree) && finalShowdown.modellingError?.isNone
#guard ironManTitanOfInnovation.name == "Iron Man, Titan of Innovation" &&
  ironManTitanOfInnovation.modellingError?.isNone
#guard monstrousRage.name == "Monstrous Rage" && monstrousRage.modellingError?.isNone
#guard mysticConfluence.name == "Mystic Confluence" && mysticConfluence.modellingError?.isNone
#guard nineLives.name == "Nine Lives" && nineLives.modellingError?.isNone
#guard oppositionAgent.name == "Opposition Agent" && oppositionAgent.modellingError?.isNone
#guard ravenousTyrannosaurus.name == "Ravenous Tyrannosaurus" &&
  ravenousTyrannosaurus.keywords.any (fun | .counted .devour 3 => true | _ => false) &&
  ravenousTyrannosaurus.modellingError?.isNone
#guard savageBeating.name == "Savage Beating" &&
  savageBeating.keywords.any (fun | .entwine _ => true | _ => false) &&
  savageBeating.modellingError?.isNone
#guard sawInHalf.name == "Saw in Half" && sawInHalf.modellingError?.isNone
#guard skithiryxTheBlightDragon.name == "Skithiryx, the Blight Dragon" &&
  skithiryxTheBlightDragon.hasSimpleKeyword (.mechanic .infect) &&
  skithiryxTheBlightDragon.modellingError?.isNone
#guard stormForceOfNature.name == "Storm, Force of Nature" &&
  stormForceOfNature.modellingError?.isNone
#guard threeStepsAhead.name == "Three Steps Ahead" &&
  threeStepsAhead.hasSimpleKeyword (.mechanic .spree) && threeStepsAhead.modellingError?.isNone
#guard wolverineBestThereIs.name == "Wolverine, Best There Is" &&
  wolverineBestThereIs.modellingError?.isNone

#guard theDawningArchaic.name == "The Dawning Archaic" &&
  theDawningArchaic.modellingError?.isNone
#guard restorationSeminar.name == "Restoration Seminar" &&
  restorationSeminar.hasSimpleKeyword (.mechanic .paradigm) &&
  restorationSeminar.modellingError?.isNone
#guard pensiveProfessor.name == "Pensive Professor" &&
  pensiveProfessor.hasSimpleKeyword (.mechanic .increment) &&
  pensiveProfessor.modellingError?.isNone
#guard eliteInterceptor.name == "Elite Interceptor" &&
  eliteInterceptor.entersPrepared &&
  eliteInterceptor.prepareFace.any (fun a => a.name == "Rejoinder") &&
  eliteInterceptor.modellingError?.isNone
#guard silverquillTheDisputant.name == "Silverquill, the Disputant" &&
  silverquillTheDisputant.modellingError?.isNone
#guard quandrixTheProof.name == "Quandrix, the Proof" &&
  quandrixTheProof.hasSimpleKeyword .cascade &&
  quandrixTheProof.modellingError?.isNone
#guard prismariTheInspiration.name == "Prismari, the Inspiration" &&
  prismariTheInspiration.modellingError?.isNone
#guard loreholdTheHistorian.name == "Lorehold, the Historian" &&
  loreholdTheHistorian.modellingError?.isNone
#guard witherbloomTheBalancer.name == "Witherbloom, the Balancer" &&
  witherbloomTheBalancer.modellingError?.isNone
#guard choreographedSparks.name == "Choreographed Sparks" &&
  choreographedSparks.modellingError?.isNone
#guard impracticalJoke.name == "Impractical Joke" &&
  impracticalJoke.modellingError?.isNone
#guard petrifiedHamlet.name == "Petrified Hamlet" &&
  petrifiedHamlet.modellingError?.isNone
#guard ralZarekGuestLecturer.name == "Ral Zarek, Guest Lecturer" &&
  ralZarekGuestLecturer.modellingError?.isNone
#guard improvisationCapstone.name == "Improvisation Capstone" &&
  improvisationCapstone.hasSimpleKeyword (.mechanic .paradigm) &&
  improvisationCapstone.modellingError?.isNone
#guard poxPlague.name == "Pox Plague" &&
  poxPlague.modellingError?.isNone
#guard wildgrowthArchaic.name == "Wildgrowth Archaic" &&
  wildgrowthArchaic.modellingError?.isNone
#guard greatHallOfTheBiblioplex.name == "Great Hall of the Biblioplex" &&
  greatHallOfTheBiblioplex.modellingError?.isNone

#guard abstractPerformance.name == "Abstract Performance" &&
  abstractPerformance.modellingError?.isNone
#guard advancedReconstruction.name == "Advanced Reconstruction" &&
  advancedReconstruction.hasSubtype .class &&
  advancedReconstruction.modellingError?.isNone
#guard angelOfIndemnity.name == "Angel of Indemnity" &&
  angelOfIndemnity.modellingError?.isNone
#guard eidolonOfCountlessBattles.name == "Eidolon of Countless Battles" &&
  eidolonOfCountlessBattles.modellingError?.isNone
#guard eldraziConscription.name == "Eldrazi Conscription" &&
  eldraziConscription.modellingError?.isNone
#guard guardianScalelord.name == "Guardian Scalelord" &&
  guardianScalelord.modellingError?.isNone
#guard fatefulTempest.name == "Fateful Tempest" &&
  fatefulTempest.modellingError?.isNone
#guard danceWithCalamity.name == "Dance with Calamity" &&
  danceWithCalamity.modellingError?.isNone
#guard darksteelMutation.name == "Darksteel Mutation" &&
  darksteelMutation.modellingError?.isNone
#guard flickeringWard.name == "Flickering Ward" &&
  flickeringWard.modellingError?.isNone
#guard inkshield.name == "Inkshield" &&
  inkshield.modellingError?.isNone
#guard serraParagon.name == "Serra Paragon" &&
  serraParagon.modellingError?.isNone
#guard shadrixSilverquill.name == "Shadrix Silverquill" &&
  shadrixSilverquill.modellingError?.isNone
#guard veyranVoiceOfDuality.name == "Veyran, Voice of Duality" &&
  veyranVoiceOfDuality.modellingError?.isNone
#guard unboundFlourishing.name == "Unbound Flourishing" &&
  unboundFlourishing.modellingError?.isNone
#guard mirrorwingDragon.name == "Mirrorwing Dragon" &&
  mirrorwingDragon.modellingError?.isNone
#guard defacingDuskmage.name == "Defacing Duskmage" &&
  defacingDuskmage.prepareFace.any (fun a => a.name == "Vandal's Edit") &&
  defacingDuskmage.modellingError?.isNone

#guard adNauseam.name == "Ad Nauseam" &&
  adNauseam.modellingError?.isNone
#guard akromasWill.name == "Akroma's Will" &&
  akromasWill.modellingError?.isNone
#guard angelsGrace.name == "Angel's Grace" &&
  angelsGrace.hasSimpleKeyword .splitSecond &&
  angelsGrace.modellingError?.isNone
#guard berserk.name == "Berserk" &&
  berserk.modellingError?.isNone
#guard bringToLight.name == "Bring to Light" &&
  bringToLight.modellingError?.isNone
#guard brotherhoodsEnd.name == "Brotherhood's End" &&
  brotherhoodsEnd.modellingError?.isNone
#guard burstLightning.name == "Burst Lightning" &&
  burstLightning.modellingError?.isNone
#guard crackleWithPower.name == "Crackle with Power" &&
  crackleWithPower.modellingError?.isNone
#guard deflectingPalm.name == "Deflecting Palm" &&
  deflectingPalm.modellingError?.isNone
#guard glimpseOfNature.name == "Glimpse of Nature" &&
  glimpseOfNature.modellingError?.isNone
#guard livingEnd.name == "Living End" &&
  livingEnd.manaCost == ManaCost.empty &&
  livingEnd.colors == ColorSet.singleton .black &&
  livingEnd.modellingError?.isNone
#guard returnTheFavor.name == "Return the Favor" &&
  returnTheFavor.hasSimpleKeyword (.mechanic .spree) &&
  returnTheFavor.modellingError?.isNone
#guard royalTreatment.name == "Royal Treatment" &&
  royalTreatment.modellingError?.isNone
#guard smallpox.name == "Smallpox" &&
  smallpox.modellingError?.isNone
#guard stargaze.name == "Stargaze" &&
  stargaze.modellingError?.isNone
#guard veilOfSummer.name == "Veil of Summer" &&
  veilOfSummer.modellingError?.isNone
#guard windsOfAbandon.name == "Winds of Abandon" &&
  windsOfAbandon.modellingError?.isNone

#guard brillianceUnleashed.name == "Brilliance Unleashed" &&
  brillianceUnleashed.modellingError?.isNone
#guard coolButRude.name == "Cool but Rude" &&
  coolButRude.hasSubtype .class &&
  coolButRude.modellingError?.isNone
#guard doesMachines.name == "Does Machines" &&
  doesMachines.hasSubtype .class &&
  doesMachines.modellingError?.isNone
#guard karaiFutureOfTheFoot.name == "Karai, Future of the Foot" &&
  karaiFutureOfTheFoot.sneakCost.isSome &&
  karaiFutureOfTheFoot.modellingError?.isNone
#guard kitsuneDragonsDaughter.name == "Kitsune, Dragon's Daughter" &&
  kitsuneDragonsDaughter.modellingError?.isNone
#guard koyaDeathFromAbove.name == "Koya, Death from Above" &&
  koyaDeathFromAbove.modellingError?.isNone
#guard krangAndShredder.name == "Krang & Shredder" &&
  krangAndShredder.modellingError?.isNone
#guard krangMasterMind.name == "Krang, Master Mind" &&
  krangMasterMind.modellingError?.isNone
#guard leonardoSewerSamurai.name == "Leonardo, Sewer Samurai" &&
  leonardoSewerSamurai.modellingError?.isNone
#guard madameNullPowerBroker.name == "Madame Null, Power Broker" &&
  madameNullPowerBroker.modellingError?.isNone
#guard michelangeloImproviser.name == "Michelangelo, Improviser" &&
  michelangeloImproviser.modellingError?.isNone
#guard mikeyAndDonPartyPlanners.name == "Mikey & Don, Party Planners" &&
  mikeyAndDonPartyPlanners.modellingError?.isNone
#guard mondoGecko.name == "Mondo Gecko" &&
  mondoGecko.modellingError?.isNone
#guard ninjaTeen.name == "Ninja Teen" &&
  ninjaTeen.hasSubtype .class &&
  ninjaTeen.modellingError?.isNone
#guard oldHobAlleycatBlues.name == "Old Hob, Alleycat Blues" &&
  oldHobAlleycatBlues.modellingError?.isNone
#guard raphAndLeoSiblingRivals.name == "Raph & Leo, Sibling Rivals" &&
  raphAndLeoSiblingRivals.modellingError?.isNone
#guard raphaelNinjaDestroyer.name == "Raphael, Ninja Destroyer" &&
  raphaelNinjaDestroyer.modellingError?.isNone
#guard ratKingVerminister.name == "Rat King, Verminister" &&
  ratKingVerminister.modellingError?.isNone
#guard retroMutation.name == "Retro-Mutation" &&
  retroMutation.modellingError?.isNone
#guard sharkShredderKillerClone.name == "Shark Shredder, Killer Clone" &&
  sharkShredderKillerClone.modellingError?.isNone
#guard theCloningOfShredder.name == "The Cloning of Shredder" &&
  theCloningOfShredder.hasSubtype .saga &&
  theCloningOfShredder.modellingError?.isNone
#guard theNeutrinos.name == "The Neutrinos" &&
  theNeutrinos.modellingError?.isNone
#guard turtleVan.name == "Turtle Van" &&
  turtleVan.hasSubtype .vehicle &&
  turtleVan.modellingError?.isNone
#guard turtlesForever.name == "Turtles Forever" &&
  turtlesForever.modellingError?.isNone
#guard turtlesInTime.name == "Turtles in Time" &&
  turtlesInTime.modellingError?.isNone

#guard aprilOneilLiveOnTheScene.name == "April O'Neil, Live on the Scene" &&
  aprilOneilLiveOnTheScene.keywords.contains (.partnerLabel "Character select") &&
  aprilOneilLiveOnTheScene.modellingError?.isNone
#guard bebopSkullAndCrossbones.name == "Bebop, Skull & Crossbones" &&
  bebopSkullAndCrossbones.keywords.contains (.partnerWith "Rocksteady, Mutant Marauder") &&
  bebopSkullAndCrossbones.modellingError?.isNone
#guard bigMotherMouser.name == "Big Mother Mouser" &&
  bigMotherMouser.modellingError?.isNone
#guard caseyAndRaphHotheads.name == "Casey & Raph, Hotheads" &&
  caseyAndRaphHotheads.modellingError?.isNone
#guard coinOfMastery.name == "Coin of Mastery" &&
  coinOfMastery.modellingError?.isNone
#guard commandersPlate.name == "Commander's Plate" &&
  commandersPlate.modellingError?.isNone
#guard donatelloTheBrains.name == "Donatello, the Brains" &&
  donatelloTheBrains.keywords.contains (.partnerLabel "Character select") &&
  donatelloTheBrains.modellingError?.isNone
#guard donnieAndAprilAdorkableDuo.name == "Donnie & April, Adorkable Duo" &&
  donnieAndAprilAdorkableDuo.modellingError?.isNone
#guard doubleJumpFlyingKick.name == "Double Jump" &&
  doubleJumpFlyingKick.combinedName == "Double Jump // Flying Kick" &&
  doubleJumpFlyingKick.splitFace.isSome &&
  doubleJumpFlyingKick.hasSimpleKeyword (.mechanic .fuse) &&
  doubleJumpFlyingKick.manaValue == 4 &&
  doubleJumpFlyingKick.modellingError?.isNone
#guard explodingBarrel.name == "Exploding Barrel" &&
  explodingBarrel.modellingError?.isNone
#guard foodChain.name == "Food Chain" &&
  foodChain.modellingError?.isNone
#guard footChopper.name == "Foot Chopper" &&
  footChopper.modellingError?.isNone
#guard gameOver.name == "Game Over" &&
  gameOver.modellingError?.isNone
#guard heroesInAHalfShell.name == "Heroes in a Half Shell" &&
  heroesInAHalfShell.modellingError?.isNone
#guard highScore.name == "High Score" &&
  highScore.modellingError?.isNone
#guard irmaPartTimeMutant.name == "Irma, Part-Time Mutant" &&
  irmaPartTimeMutant.modellingError?.isNone
#guard krangTheAllPowerful.name == "Krang, the All-Powerful" &&
  krangTheAllPowerful.modellingError?.isNone
#guard leonardoTheBalance.name == "Leonardo, the Balance" &&
  leonardoTheBalance.keywords.contains (.partnerLabel "Character select") &&
  leonardoTheBalance.modellingError?.isNone
#guard michelangeloTheHeart.name == "Michelangelo, the Heart" &&
  michelangeloTheHeart.keywords.contains (.partnerLabel "Character select") &&
  michelangeloTheHeart.modellingError?.isNone
#guard mikeyAndMonaMutantSitters.name == "Mikey & Mona, Mutant Sitters" &&
  mikeyAndMonaMutantSitters.modellingError?.isNone
#guard raphaelTheMuscle.name == "Raphael, the Muscle" &&
  raphaelTheMuscle.keywords.contains (.partnerLabel "Character select") &&
  raphaelTheMuscle.modellingError?.isNone
#guard rocksteadyMutantMarauder.name == "Rocksteady, Mutant Marauder" &&
  rocksteadyMutantMarauder.keywords.contains (.partnerWith "Bebop, Skull & Crossbones") &&
  rocksteadyMutantMarauder.modellingError?.isNone
#guard shellshock.name == "Shellshock" &&
  shellshock.modellingError?.isNone
#guard shredderShadowMaster.name == "Shredder, Shadow Master" &&
  shredderShadowMaster.modellingError?.isNone
#guard specialMove.name == "Special Move" &&
  specialMove.modellingError?.isNone
#guard splinterAndLeoFatherAndSon.name == "Splinter & Leo, Father & Son" &&
  splinterAndLeoFatherAndSon.modellingError?.isNone
#guard splinterTheMentor.name == "Splinter, the Mentor" &&
  splinterTheMentor.keywords.contains (.partnerLabel "Character select") &&
  splinterTheMentor.modellingError?.isNone
#guard swordOfHearthAndHome.name == "Sword of Hearth and Home" &&
  swordOfHearthAndHome.modellingError?.isNone
#guard togetherForever.name == "Together Forever" &&
  togetherForever.modellingError?.isNone
#guard turtleTracks.name == "Turtle Tracks" &&
  turtleTracks.modellingError?.isNone
#guard vigor.name == "Vigor" &&
  vigor.modellingError?.isNone

#guard allWillBeOne.name == "All Will Be One" &&
  allWillBeOne.modellingError?.isNone
#guard arcboundRavager.name == "Arcbound Ravager" &&
  arcboundRavager.keywords.contains (.counted .modular 1) &&
  arcboundRavager.modellingError?.isNone
#guard ashcoatOfTheShadowSwarm.name == "Ashcoat of the Shadow Swarm" &&
  ashcoatOfTheShadowSwarm.modellingError?.isNone
#guard conquerorsFlail.name == "Conqueror's Flail" &&
  conquerorsFlail.modellingError?.isNone
#guard cytoplastManipulator.name == "Cytoplast Manipulator" &&
  cytoplastManipulator.keywords.contains (.counted .graft 2) &&
  cytoplastManipulator.modellingError?.isNone
#guard doublingSeason.name == "Doubling Season" &&
  doublingSeason.modellingError?.isNone
#guard plagueOfVermin.name == "Plague of Vermin" &&
  plagueOfVermin.modellingError?.isNone
#guard rhythmOfTheWild.name == "Rhythm of the Wild" &&
  rhythmOfTheWild.modellingError?.isNone
#guard shadowspear.name == "Shadowspear" &&
  shadowspear.modellingError?.isNone
#guard silvercladFerocidons.name == "Silverclad Ferocidons" &&
  silvercladFerocidons.modellingError?.isNone
#guard swordOfSinewAndSteel.name == "Sword of Sinew and Steel" &&
  swordOfSinewAndSteel.modellingError?.isNone
#guard teleportationCircle.name == "Teleportation Circle" &&
  teleportationCircle.modellingError?.isNone
#guard troubleInPairs.name == "Trouble in Pairs" &&
  troubleInPairs.modellingError?.isNone
#guard umezawasJitte.name == "Umezawa's Jitte" &&
  umezawasJitte.modellingError?.isNone
#guard undercitySewers.name == "Undercity Sewers" &&
  undercitySewers.modellingError?.isNone
#guard wavesOfAggression.name == "Waves of Aggression" &&
  wavesOfAggression.modellingError?.isNone

#guard ashlingRekindled.name == "Ashling, Rekindled" &&
  ashlingRekindled.otherFace.any (fun b => b.name == "Ashling, Rimebound") &&
  ashlingRekindled.modellingError?.isNone
#guard okoLorwynLiege.name == "Oko, Lorwyn Liege" &&
  okoLorwynLiege.otherFace.any (fun b => b.name == "Oko, Shadowmoor Scion") &&
  okoLorwynLiege.modellingError?.isNone
#guard eirduCarrierOfDawn.name == "Eirdu, Carrier of Dawn" &&
  eirduCarrierOfDawn.otherFace.any (fun b => b.name == "Isilu, Carrier of Twilight") &&
  eirduCarrierOfDawn.modellingError?.isNone
#guard grubStoriedMatriarch.name == "Grub, Storied Matriarch" &&
  grubStoriedMatriarch.otherFace.any (fun b => b.name == "Grub, Notorious Auntie") &&
  grubStoriedMatriarch.modellingError?.isNone
#guard celestialReunion.name == "Celestial Reunion" &&
  celestialReunion.modellingError?.isNone
#guard pyrrhicStrike.name == "Pyrrhic Strike" &&
  pyrrhicStrike.modellingError?.isNone
#guard dawnhandDissident.name == "Dawnhand Dissident" &&
  dawnhandDissident.modellingError?.isNone
#guard goliathDaydreamer.name == "Goliath Daydreamer" &&
  goliathDaydreamer.modellingError?.isNone
#guard maralenFaeAscendant.name == "Maralen, Fae Ascendant" &&
  maralenFaeAscendant.modellingError?.isNone
#guard spinerockTyrant.name == "Spinerock Tyrant" &&
  spinerockTyrant.hasSimpleKeyword (.mechanic .wither) &&
  spinerockTyrant.modellingError?.isNone
#guard kindleTheInnerFlame.name == "Kindle the Inner Flame" &&
  kindleTheInnerFlame.modellingError?.isNone
#guard raidingSchemes.name == "Raiding Schemes" &&
  raidingSchemes.modellingError?.isNone
#guard mornsongAria.name == "Mornsong Aria" &&
  mornsongAria.modellingError?.isNone
#guard glenElendrasAnswer.name == "Glen Elendra's Answer" &&
  glenElendrasAnswer.modellingError?.isNone
#guard mutableExplorer.name == "Mutable Explorer" &&
  mutableExplorer.modellingError?.isNone
#guard catharsis.name == "Catharsis" &&
  catharsis.keywords.any (fun | .evoke _ => true | _ => false) &&
  catharsis.modellingError?.isNone

#guard ashlingTheLimitless.name == "Ashling, the Limitless" &&
  ashlingTheLimitless.modellingError?.isNone
#guard ferraforYoungYew.name == "Ferrafor, Young Yew" &&
  ferraforYoungYew.modellingError?.isNone
#guard hauntingVoyage.name == "Haunting Voyage" &&
  hauntingVoyage.keywords.any (fun | .foretell _ => true | _ => false) &&
  hauntingVoyage.modellingError?.isNone
#guard hoardersGreed.name == "Hoarder's Greed" &&
  hoardersGreed.modellingError?.isNone
#guard jeganthaTheWellspring.name == "Jegantha, the Wellspring" &&
  jeganthaTheWellspring.keywords.any (fun | .companion .noDuplicateManaSymbols => true | _ => false) &&
  jeganthaTheWellspring.modellingError?.isNone
#guard muldrothaTheGravetide.name == "Muldrotha, the Gravetide" &&
  muldrothaTheGravetide.modellingError?.isNone
#guard nestingGrounds.name == "Nesting Grounds" &&
  nestingGrounds.modellingError?.isNone
#guard oftNabbedGoat.name == "Oft-Nabbed Goat" &&
  oftNabbedGoat.modellingError?.isNone
#guard selvalaHeartOfTheWilds.name == "Selvala, Heart of the Wilds" &&
  selvalaHeartOfTheWilds.modellingError?.isNone
#guard treeOfPerdition.name == "Tree of Perdition" &&
  treeOfPerdition.modellingError?.isNone
#guard vraskaBetrayalsSting.name == "Vraska, Betrayal's Sting" &&
  vraskaBetrayalsSting.hasSimpleKeyword (.mechanic .compleated) &&
  vraskaBetrayalsSting.modellingError?.isNone

#guard avatarAang.name == "Avatar Aang" &&
  avatarAang.otherFace.any (fun b => b.name == "Aang, Master of Elements") &&
  avatarAang.keywords.any (fun | .counted .firebending 2 => true | _ => false) &&
  avatarAang.modellingError?.isNone
#guard aangSwiftSavior.name == "Aang, Swift Savior" &&
  aangSwiftSavior.otherFace.any (fun b => b.name == "Aang and La, Ocean's Fury") &&
  aangSwiftSavior.modellingError?.isNone
#guard aangAtTheCrossroads.name == "Aang, at the Crossroads" &&
  aangAtTheCrossroads.otherFace.any (fun b => b.name == "Aang, Destined Savior") &&
  aangAtTheCrossroads.modellingError?.isNone
#guard hamaTheBloodbender.name == "Hama, the Bloodbender" &&
  hamaTheBloodbender.modellingError?.isNone
#guard ozaiThePhoenixKing.name == "Ozai, the Phoenix King" &&
  ozaiThePhoenixKing.modellingError?.isNone
#guard theLegendOfYangchen.name == "The Legend of Yangchen" &&
  theLegendOfYangchen.otherFace.any (fun b => b.name == "Avatar Yangchen") &&
  theLegendOfYangchen.modellingError?.isNone
#guard theRiseOfSozin.name == "The Rise of Sozin" &&
  theRiseOfSozin.otherFace.any (fun b => b.name == "Fire Lord Sozin" && b.colorIndicator == some (ColorSet.singleton .black)) &&
  theRiseOfSozin.modellingError?.isNone
#guard theUnagiOfKyoshiIsland.name == "The Unagi of Kyoshi Island" &&
  theUnagiOfKyoshiIsland.modellingError?.isNone
#guard secretOfBloodbending.name == "Secret of Bloodbending" &&
  secretOfBloodbending.modellingError?.isNone
#guard kohTheFaceStealer.name == "Koh, the Face Stealer" &&
  kohTheFaceStealer.modellingError?.isNone
#guard redirectLightning.name == "Redirect Lightning" &&
  redirectLightning.modellingError?.isNone
#guard wanShiTongLibrarian.name == "Wan Shi Tong, Librarian" &&
  wanShiTongLibrarian.modellingError?.isNone

#guard mysticRemora.name == "Mystic Remora" &&
  mysticRemora.keywords.any (fun | .cumulativeUpkeep _ => true | _ => false) &&
  mysticRemora.modellingError?.isNone
#guard trainingGrounds.name == "Training Grounds" &&
  trainingGrounds.modellingError?.isNone
#guard diaochanArtfulBeauty.name == "Diaochan, Artful Beauty" &&
  diaochanArtfulBeauty.modellingError?.isNone
#guard emptyCityRuse.name == "Empty City Ruse" &&
  emptyCityRuse.modellingError?.isNone
#guard tauntingChallenge.name == "Taunting Challenge" &&
  tauntingChallenge.modellingError?.isNone
#guard tectonicSplit.name == "Tectonic Split" &&
  tectonicSplit.modellingError?.isNone
#guard sakashimaOfAThousandFaces.name == "Sakashima of a Thousand Faces" &&
  sakashimaOfAThousandFaces.modellingError?.isNone
#guard komaCosmosSerpent.name == "Koma, Cosmos Serpent" &&
  komaCosmosSerpent.modellingError?.isNone
#guard darkDeal.name == "Dark Deal" &&
  darkDeal.modellingError?.isNone
#guard fireLordOzai.name == "Fire Lord Ozai" &&
  fireLordOzai.modellingError?.isNone
#guard princessYue.name == "Princess Yue" &&
  princessYue.modellingError?.isNone
#guard wanShiTongAllKnowing.name == "Wan Shi Tong, All-Knowing" &&
  wanShiTongAllKnowing.modellingError?.isNone
#guard animalAttendant.name == "Animal Attendant" &&
  animalAttendant.modellingError?.isNone
#guard bisonWhistle.name == "Bison Whistle" &&
  bisonWhistle.modellingError?.isNone
#guard descendantsPath.name == "Descendants' Path" &&
  descendantsPath.modellingError?.isNone
#guard recklessBlaze.name == "Reckless Blaze" &&
  recklessBlaze.modellingError?.isNone
#guard darkDepths.name == "Dark Depths" &&
  darkDepths.modellingError?.isNone
#guard irohDragonOfTheWest.name == "Iroh, Dragon of the West" &&
  irohDragonOfTheWest.hasSimpleKeyword (.mechanic .mentor) &&
  irohDragonOfTheWest.modellingError?.isNone
#guard sokkaSwordmaster.name == "Sokka, Swordmaster" &&
  sokkaSwordmaster.modellingError?.isNone

#guard arachnePsionicWeaver.name == "Arachne, Psionic Weaver" &&
  arachnePsionicWeaver.modellingError?.isNone
#guard doctorOctopusMasterPlanner.name == "Doctor Octopus, Master Planner" &&
  doctorOctopusMasterPlanner.modellingError?.isNone
#guard eddieBrock.name == "Eddie Brock" &&
  eddieBrock.otherFace.any (fun b => b.name == "Venom, Lethal Protector") &&
  eddieBrock.modellingError?.isNone
#guard electroAssaultingBattery.name == "Electro, Assaulting Battery" &&
  electroAssaultingBattery.modellingError?.isNone
#guard gwenStacy.name == "Gwen Stacy" &&
  gwenStacy.otherFace.any (fun b => b.name == "Ghost-Spider") &&
  gwenStacy.modellingError?.isNone
#guard gwenomRemorseless.name == "Gwenom, Remorseless" &&
  gwenomRemorseless.modellingError?.isNone
#guard interdimensionalWebWatch.name == "Interdimensional Web Watch" &&
  interdimensionalWebWatch.modellingError?.isNone
#guard ironSpiderStarkUpgrade.name == "Iron Spider, Stark Upgrade" &&
  ironSpiderStarkUpgrade.modellingError?.isNone
#guard kravenTheHunter.name == "Kraven the Hunter" &&
  kravenTheHunter.modellingError?.isNone
#guard maximumCarnage.name == "Maximum Carnage" &&
  maximumCarnage.modellingError?.isNone
#guard milesMorales.name == "Miles Morales" &&
  milesMorales.otherFace.any (fun b => b.name == "Ultimate Spider-Man") &&
  milesMorales.modellingError?.isNone
#guard misterNegative.name == "Mister Negative" &&
  misterNegative.modellingError?.isNone
#guard multiversalPassage.name == "Multiversal Passage" &&
  multiversalPassage.modellingError?.isNone
#guard mysterioMasterOfIllusion.name == "Mysterio, Master of Illusion" &&
  mysterioMasterOfIllusion.modellingError?.isNone
#guard normanOsborn.name == "Norman Osborn" &&
  normanOsborn.otherFace.any (fun b => b.name == "Green Goblin") &&
  normanOsborn.modellingError?.isNone
#guard oscorpIndustries.name == "Oscorp Industries" &&
  oscorpIndustries.modellingError?.isNone
#guard parkerLuck.name == "Parker Luck" &&
  parkerLuck.modellingError?.isNone
#guard peterParkersCamera.name == "Peter Parker's Camera" &&
  peterParkersCamera.modellingError?.isNone
#guard scarletSpiderBenReilly.name == "Scarlet Spider, Ben Reilly" &&
  scarletSpiderBenReilly.modellingError?.isNone
#guard shadowOfTheGoblin.name == "Shadow of the Goblin" &&
  shadowOfTheGoblin.modellingError?.isNone
#guard spiderMan2099.name == "Spider-Man 2099" &&
  spiderMan2099.modellingError?.isNone
#guard spiderPunk.name == "Spider-Punk" &&
  spiderPunk.modellingError?.isNone
#guard spiderSlayerHatredHoned.name == "Spider-Slayer, Hatred Honed" &&
  spiderSlayerHatredHoned.modellingError?.isNone
#guard spinneretAndSpiderling.name == "Spinneret and Spiderling" &&
  spinneretAndSpiderling.modellingError?.isNone
#guard superiorSpiderMan.name == "Superior Spider-Man" &&
  superiorSpiderMan.modellingError?.isNone
#guard symbioteSpiderMan.name == "Symbiote Spider-Man" &&
  symbioteSpiderMan.modellingError?.isNone
#guard theSpotLivingPortal.name == "The Spot, Living Portal" &&
  theSpotLivingPortal.modellingError?.isNone
#guard withGreatPower.name == "With Great Power . . ." &&
  withGreatPower.modellingError?.isNone

#guard amazingAlliance.name == "Amazing Alliance" &&
  amazingAlliance.modellingError?.isNone
#guard docOckEvilInventor.name == "Doc Ock, Evil Inventor" &&
  docOckEvilInventor.modellingError?.isNone
#guard doubleTrouble.name == "Double Trouble" &&
  doubleTrouble.modellingError?.isNone
#guard ghostSpiderGwenStacy.name == "Ghost-Spider, Gwen Stacy" &&
  ghostSpiderGwenStacy.modellingError?.isNone
#guard graspingTentacles.name == "Grasping Tentacles" &&
  graspingTentacles.modellingError?.isNone
#guard prowlerMisguidedMentor.name == "Prowler, Misguided Mentor" &&
  prowlerMisguidedMentor.modellingError?.isNone
#guard pumpkinBombs.name == "Pumpkin Bombs" &&
  pumpkinBombs.modellingError?.isNone
#guard sensationalSpiderMan.name == "Sensational Spider-Man" &&
  sensationalSpiderMan.modellingError?.isNone
#guard spiderManMilesMorales.name == "Spider-Man, Miles Morales" &&
  spiderManMilesMorales.modellingError?.isNone
#guard theMaryJanes.name == "The Mary Janes" &&
  theMaryJanes.modellingError?.isNone
#guard venomDeadlyDevourer.name == "Venom, Deadly Devourer" &&
  venomDeadlyDevourer.modellingError?.isNone
#guard venomEddieBrock.name == "Venom, Eddie Brock" &&
  venomEddieBrock.modellingError?.isNone

#guard ademiOfTheSilkchutes.name == "Ademi of the Silkchutes" &&
  ademiOfTheSilkchutes.modellingError?.isNone
#guard yeraAndOskiWeaverAndGuide.name == "Yera and Oski, Weaver and Guide" &&
  yeraAndOskiWeaverAndGuide.modellingError?.isNone
#guard neachPinnaclePariah.name == "Neach, Pinnacle Pariah" &&
  neachPinnaclePariah.modellingError?.isNone
#guard viggoEnforcerOfIgsCrossing.name == "Viggo, Enforcer of Ig's Crossing" &&
  viggoEnforcerOfIgsCrossing.otherFace.any (fun b => b.name == "Viggo, End of Ig's Crossing") &&
  viggoEnforcerOfIgsCrossing.modellingError?.isNone
#guard bayoIrritableInstructor.name == "Bayo, Irritable Instructor" &&
  bayoIrritableInstructor.modellingError?.isNone
#guard niaSkysailStoryteller.name == "Nia, Skysail Storyteller" &&
  niaSkysailStoryteller.otherFace.any (fun b => b.name == "Nia, Fabled Skyclimber") &&
  niaSkysailStoryteller.modellingError?.isNone
#guard gobenGeneSpliceSavant.name == "Goben, Gene-Splice Savant" &&
  gobenGeneSpliceSavant.otherFace.any (fun b => b.name == "Fleem, Goben's Creation") &&
  gobenGeneSpliceSavant.modellingError?.isNone
#guard egrixTheBileBulwark.name == "Egrix the Bile Bulwark" &&
  egrixTheBileBulwark.modellingError?.isNone
#guard realityFulcrum.name == "Reality Fulcrum" &&
  realityFulcrum.modellingError?.isNone
#guard theTerminusOfReturn.name == "The Terminus of Return" &&
  theTerminusOfReturn.hasSubtype .terminus &&
  theTerminusOfReturn.modellingError?.isNone
#guard lavabrinkRepelsTheMagmaloth.name == "Lavabrink Repels the Magmaloth" &&
  lavabrinkRepelsTheMagmaloth.modellingError?.isNone
#guard crenUndercityDreamer.name == "Cren, Undercity Dreamer" &&
  crenUndercityDreamer.otherFace.any (fun b => b.name == "Cren of the Spider Brood") &&
  crenUndercityDreamer.modellingError?.isNone
#guard surrisSpidersilkInnovator.name == "Surris, Spidersilk Innovator" &&
  surrisSpidersilkInnovator.otherFace.any (fun b => b.name == "Surris, Silk-Tech Vanguard") &&
  surrisSpidersilkInnovator.modellingError?.isNone
#guard surrisSilkTechVanguard.name == "Surris, Silk-Tech Vanguard" &&
  surrisSilkTechVanguard.modellingError?.isNone
#guard theWatcherOnTheRoad.name == "The Watcher on the Road" &&
  theWatcherOnTheRoad.modellingError?.isNone
#guard exclusiveNightclub.name == "Exclusive Nightclub" &&
  exclusiveNightclub.modellingError?.isNone
#guard phenomenaRecorder.name == "Phenomena Recorder" &&
  phenomenaRecorder.modellingError?.isNone
#guard borysTheSpiderRider.name == "Borys, the Spider Rider" &&
  borysTheSpiderRider.modellingError?.isNone
#guard krazaTheSwarmAsOne.name == "Kraza, the Swarm as One" &&
  krazaTheSwarmAsOne.modellingError?.isNone
#guard riznaTheSpiderCrowned.name == "Rizna, the Spider-Crowned" &&
  riznaTheSpiderCrowned.modellingError?.isNone
#guard kavaeroMindBitten.name == "Kavaero, Mind-Bitten" &&
  kavaeroMindBitten.modellingError?.isNone
#guard qoneusHorizonSplicer.name == "Qoneus, Horizon Splicer" &&
  qoneusHorizonSplicer.modellingError?.isNone
#guard darvalWhoseWebProtects.name == "Darval, Whose Web Protects" &&
  darvalWhoseWebProtects.modellingError?.isNone
#guard arachnomania.name == "Arachnomania" &&
  arachnomania.modellingError?.isNone
#guard theClutterCluster.name == "The Clutter Cluster" &&
  theClutterCluster.modellingError?.isNone
#guard belionTheParched.name == "Belion, the Parched" &&
  belionTheParched.modellingError?.isNone
#guard olxMouthToManyEyes.name == "Olx, Mouth to Many Eyes" &&
  olxMouthToManyEyes.modellingError?.isNone
#guard theScouringStormsoul.name == "The Scouring Stormsoul" &&
  theScouringStormsoul.modellingError?.isNone
#guard perfectedPastry.name == "Perfected Pastry" &&
  perfectedPastry.modellingError?.isNone

#guard alibouAncientWitness.name == "Alibou, Ancient Witness" &&
  alibouAncientWitness.modellingError?.isNone
#guard leylineBinding.name == "Leyline Binding" &&
  leylineBinding.modellingError?.isNone
#guard mindbreakTrap.name == "Mindbreak Trap" &&
  mindbreakTrap.modellingError?.isNone
#guard parallelLives.name == "Parallel Lives" &&
  parallelLives.modellingError?.isNone
#guard riteOfReplication.name == "Rite of Replication" &&
  riteOfReplication.modellingError?.isNone
#guard silkguard.name == "Silkguard" &&
  silkguard.modellingError?.isNone

#guard adagiaWindsweptBastion.name == "Adagia, Windswept Bastion" &&
  adagiaWindsweptBastion.hasSubtype .planet &&
  adagiaWindsweptBastion.hasSimpleKeyword .station &&
  adagiaWindsweptBastion.modellingError?.isNone
#guard dawnsireSunstarDreadnought.name == "Dawnsire, Sunstar Dreadnought" &&
  dawnsireSunstarDreadnought.hasSubtype .spacecraft &&
  dawnsireSunstarDreadnought.hasSimpleKeyword .station &&
  dawnsireSunstarDreadnought.modellingError?.isNone
#guard quantumRiddler.name == "Quantum Riddler" &&
  quantumRiddler.keywords.any (fun | .warp _ => true | _ => false) &&
  quantumRiddler.modellingError?.isNone
#guard timelineCuller.name == "Timeline Culler" &&
  timelineCuller.keywords.any (fun | .warp _ => true | _ => false) &&
  timelineCuller.modellingError?.isNone
#guard famishedWorldsire.name == "Famished Worldsire" &&
  famishedWorldsire.keywords.any (fun | .counted .devourLand 3 => true | _ => false) &&
  famishedWorldsire.modellingError?.isNone
#guard frenziedBaloth.name == "Frenzied Baloth" &&
  frenziedBaloth.modellingError?.isNone
#guard tapestryWarden.name == "Tapestry Warden" &&
  tapestryWarden.modellingError?.isNone
#guard theDominionBracelet.name == "The Dominion Bracelet" &&
  theDominionBracelet.modellingError?.isNone
#guard closeEncounter.name == "Close Encounter" &&
  closeEncounter.modellingError?.isNone
#guard lightstallInquisitor.name == "Lightstall Inquisitor" &&
  lightstallInquisitor.modellingError?.isNone
#guard kavLandseeker.name == "Kav Landseeker" &&
  kavLandseeker.modellingError?.isNone
#guard singularityRupture.name == "Singularity Rupture" &&
  singularityRupture.modellingError?.isNone
#guard secludedStarforge.name == "Secluded Starforge" &&
  secludedStarforge.modellingError?.isNone
#guard possibilityTechnician.name == "Possibility Technician" &&
  possibilityTechnician.modellingError?.isNone
#guard weftwalking.name == "Weftwalking" &&
  weftwalking.modellingError?.isNone
#guard sotheraTheSupervoid.name == "Sothera, the Supervoid" &&
  sotheraTheSupervoid.modellingError?.isNone
#guard tannukSteadfastSecond.name == "Tannuk, Steadfast Second" &&
  tannukSteadfastSecond.modellingError?.isNone
#guard moonlitMeditation.name == "Moonlit Meditation" &&
  moonlitMeditation.modellingError?.isNone
#guard xuIfitOsteoharmonist.name == "Xu-Ifit, Osteoharmonist" &&
  xuIfitOsteoharmonist.modellingError?.isNone
#guard cryoshatter.name == "Cryoshatter" &&
  cryoshatter.modellingError?.isNone

#guard moraugFuryOfAkoum.name == "Moraug, Fury of Akoum" &&
  moraugFuryOfAkoum.modellingError?.isNone
#guard patrollingPeacemaker.name == "Patrolling Peacemaker" &&
  patrollingPeacemaker.modellingError?.isNone
#guard solarArray.name == "Solar Array" &&
  solarArray.modellingError?.isNone
#guard luxArtillery.name == "Lux Artillery" &&
  luxArtillery.modellingError?.isNone
#guard tekuthalInquiryDominus.name == "Tekuthal, Inquiry Dominus" &&
  tekuthalInquiryDominus.modellingError?.isNone
#guard planetaryAnnihilation.name == "Planetary Annihilation" &&
  planetaryAnnihilation.modellingError?.isNone
#guard eumidianWastewaker.name == "Eumidian Wastewaker" &&
  eumidianWastewaker.modellingError?.isNone
#guard braidsArisenNightmare.name == "Braids, Arisen Nightmare" &&
  braidsArisenNightmare.modellingError?.isNone
#guard evendoBrushrazer.name == "Evendo Brushrazer" &&
  evendoBrushrazer.modellingError?.isNone
#guard explorationBroodship.name == "Exploration Broodship" &&
  explorationBroodship.hasSubtype .spacecraft &&
  explorationBroodship.hasSimpleKeyword .station &&
  explorationBroodship.modellingError?.isNone
#guard myriadLandscape.name == "Myriad Landscape" &&
  myriadLandscape.modellingError?.isNone
#guard resourcefulDefense.name == "Resourceful Defense" &&
  resourcefulDefense.modellingError?.isNone
#guard ripplesOfPotential.name == "Ripples of Potential" &&
  ripplesOfPotential.modellingError?.isNone
#guard loamcrafterFaun.name == "Loamcrafter Faun" &&
  loamcrafterFaun.modellingError?.isNone
#guard moxiteRefinery.name == "Moxite Refinery" &&
  moxiteRefinery.modellingError?.isNone
#guard inspiritFlagshipVessel.name == "Inspirit, Flagship Vessel" &&
  inspiritFlagshipVessel.hasSubtype .spacecraft &&
  inspiritFlagshipVessel.hasSimpleKeyword .station &&
  inspiritFlagshipVessel.modellingError?.isNone
#guard hearthhullTheWorldseed.name == "Hearthhull, the Worldseed" &&
  hearthhullTheWorldseed.hasSubtype .spacecraft &&
  hearthhullTheWorldseed.hasSimpleKeyword .station &&
  hearthhullTheWorldseed.modellingError?.isNone
#guard szarelGenesisShepherd.name == "Szarel, Genesis Shepherd" &&
  szarelGenesisShepherd.modellingError?.isNone
#guard kiloApogeeMind.name == "Kilo, Apogee Mind" &&
  kiloApogeeMind.modellingError?.isNone
#guard wastes.name == "Wastes" &&
  wastes.hasSupertype .basic &&
  wastes.isLand &&
  wastes.subtypes.isEmpty &&
  wastes.modellingError?.isNone

#guard ancientTomb.name == "Ancient Tomb" &&
  ancientTomb.modellingError?.isNone
#guard blastZone.name == "Blast Zone" &&
  blastZone.modellingError?.isNone
#guard blinkmothNexus.name == "Blinkmoth Nexus" &&
  blinkmothNexus.modellingError?.isNone
#guard creepingTarPit.name == "Creeping Tar Pit" &&
  creepingTarPit.modellingError?.isNone
#guard echoingDeeps.name == "Echoing Deeps" &&
  echoingDeeps.hasSubtype .cave &&
  echoingDeeps.modellingError?.isNone
#guard eldraziTemple.name == "Eldrazi Temple" &&
  eldraziTemple.modellingError?.isNone
#guard endlessSands.name == "Endless Sands" &&
  endlessSands.hasSubtype .desert &&
  endlessSands.modellingError?.isNone
#guard gemstoneCaverns.name == "Gemstone Caverns" &&
  gemstoneCaverns.hasSupertype .legendary &&
  gemstoneCaverns.modellingError?.isNone
#guard groveOfTheBurnwillows.name == "Grove of the Burnwillows" &&
  groveOfTheBurnwillows.modellingError?.isNone
#guard inkmothNexus.name == "Inkmoth Nexus" &&
  inkmothNexus.modellingError?.isNone
#guard inventorsFair.name == "Inventors' Fair" &&
  inventorsFair.hasSupertype .legendary &&
  inventorsFair.modellingError?.isNone
#guard meteorCrater.name == "Meteor Crater" &&
  meteorCrater.modellingError?.isNone
#guard mirrorpool.name == "Mirrorpool" &&
  mirrorpool.modellingError?.isNone
#guard powerDepot.name == "Power Depot" &&
  powerDepot.isArtifact && powerDepot.isLand &&
  powerDepot.modellingError?.isNone
#guard sunkenCitadel.name == "Sunken Citadel" &&
  sunkenCitadel.hasSubtype .cave &&
  sunkenCitadel.modellingError?.isNone
#guard thespiansStage.name == "Thespian's Stage" &&
  thespiansStage.modellingError?.isNone
#guard wanderingFumarole.name == "Wandering Fumarole" &&
  wanderingFumarole.modellingError?.isNone

#guard absoluteVirtue.name == "Absolute Virtue" &&
  absoluteVirtue.modellingError?.isNone
#guard ancientAdamantoise.name == "Ancient Adamantoise" &&
  ancientAdamantoise.modellingError?.isNone
#guard balthierAndFran.name == "Balthier and Fran" &&
  balthierAndFran.modellingError?.isNone
#guard cloudMidgarMercenary.name == "Cloud, Midgar Mercenary" &&
  cloudMidgarMercenary.modellingError?.isNone
#guard edgarKingOfFigaro.name == "Edgar, King of Figaro" &&
  edgarKingOfFigaro.modellingError?.isNone
#guard esperOrigins.name == "Esper Origins" &&
  esperOrigins.isSorcery &&
  esperOrigins.otherFace.any (fun b => b.name == "Summon: Esper Maduin" && b.hasSubtype .saga && b.isCreature) &&
  esperOrigins.modellingError?.isNone
#guard fangFearlessLCie.name == "Fang, Fearless l'Cie" &&
  fangFearlessLCie.modellingError?.isNone
#guard firionWildRoseWarrior.name == "Firion, Wild Rose Warrior" &&
  firionWildRoseWarrior.modellingError?.isNone
#guard gogoMasterOfMimicry.name == "Gogo, Master of Mimicry" &&
  gogoMasterOfMimicry.modellingError?.isNone
#guard ishgardTheHolySee.name == "Ishgard, the Holy See" &&
  ishgardTheHolySee.isLand &&
  ishgardTheHolySee.adventure.any (fun a => a.name == "Faith & Grief") &&
  ishgardTheHolySee.modellingError?.isNone
#guard kefkaCourtMage.name == "Kefka, Court Mage" &&
  kefkaCourtMage.otherFace.any (fun b => b.name == "Kefka, Ruler of Ruin") &&
  kefkaCourtMage.modellingError?.isNone
#guard memoriesReturning.name == "Memories Returning" &&
  memoriesReturning.modellingError?.isNone
#guard sephirothFabledSOLDIER.name == "Sephiroth, Fabled SOLDIER" &&
  sephirothFabledSOLDIER.otherFace.any (fun b => b.name == "Sephiroth, One-Winged Angel") &&
  sephirothFabledSOLDIER.modellingError?.isNone
#guard sidequestCatchAFish.name == "Sidequest: Catch a Fish" &&
  sidequestCatchAFish.otherFace.any (fun b => b.name == "Cooking Campsite") &&
  sidequestCatchAFish.modellingError?.isNone
#guard sidequestPlayBlitzball.name == "Sidequest: Play Blitzball" &&
  sidequestPlayBlitzball.otherFace.any (fun b => b.name == "World Champion, Celestial Weapon") &&
  sidequestPlayBlitzball.modellingError?.isNone
#guard stolenUniform.name == "Stolen Uniform" &&
  stolenUniform.modellingError?.isNone
#guard summonersGrimoire.name == "Summoner's Grimoire" &&
  summonersGrimoire.hasSimpleKeyword (.mechanic .jobSelect) &&
  summonersGrimoire.modellingError?.isNone
#guard terraMagicalAdept.name == "Terra, Magical Adept" &&
  terraMagicalAdept.otherFace.any (fun b => b.name == "Esper Terra" && b.hasSubtype .saga) &&
  terraMagicalAdept.modellingError?.isNone
#guard theMasamune.name == "The Masamune" &&
  theMasamune.modellingError?.isNone
#guard theWanderingMinstrel.name == "The Wandering Minstrel" &&
  theWanderingMinstrel.modellingError?.isNone
#guard tripleTriad.name == "Triple Triad" &&
  tripleTriad.modellingError?.isNone
#guard ultimaOriginOfOblivion.name == "Ultima, Origin of Oblivion" &&
  ultimaOriginOfOblivion.modellingError?.isNone
#guard unexpectedRequest.name == "Unexpected Request" &&
  unexpectedRequest.modellingError?.isNone
#guard vanilleCheerfulLCie.name == "Vanille, Cheerful l'Cie" &&
  vanilleCheerfulLCie.modellingError?.isNone
#guard yshtolaRhul.name == "Y'shtola Rhul" &&
  yshtolaRhul.modellingError?.isNone
#guard zackFair.name == "Zack Fair" &&
  zackFair.modellingError?.isNone
#guard zenosYaeGalvus.name == "Zenos yae Galvus" &&
  zenosYaeGalvus.otherFace.any (fun b => b.name == "Shinryu, Transcendent Rival") &&
  zenosYaeGalvus.modellingError?.isNone
#guard zodiarkUmbralGod.name == "Zodiark, Umbral God" &&
  zodiarkUmbralGod.modellingError?.isNone

#guard cloudExSOLDIER.name == "Cloud, Ex-SOLDIER" &&
  cloudExSOLDIER.modellingError?.isNone
#guard terraHeraldOfHope.name == "Terra, Herald of Hope" &&
  terraHeraldOfHope.modellingError?.isNone
#guard tidusYunasGuardian.name == "Tidus, Yuna's Guardian" &&
  tidusYunasGuardian.modellingError?.isNone
#guard yshtolaNightsBlessed.name == "Y'shtola, Night's Blessed" &&
  yshtolaNightsBlessed.modellingError?.isNone
#guard blitzballStadium.name == "Blitzball Stadium" &&
  blitzballStadium.modellingError?.isNone
#guard celesRuneKnight.name == "Celes, Rune Knight" &&
  celesRuneKnight.modellingError?.isNone
#guard coinOfFate.name == "Coin of Fate" &&
  coinOfFate.modellingError?.isNone
#guard edgarMasterMachinist.name == "Edgar, Master Machinist" &&
  edgarMasterMachinist.modellingError?.isNone
#guard flashPhotography.name == "Flash Photography" &&
  flashPhotography.modellingError?.isNone
#guard garlandRoyalKidnapper.name == "Garland, Royal Kidnapper" &&
  garlandRoyalKidnapper.modellingError?.isNone
#guard gattaAndLuzzu.name == "Gatta and Luzzu" &&
  gattaAndLuzzu.modellingError?.isNone
#guard gogoMysteriousMime.name == "Gogo, Mysterious Mime" &&
  gogoMysteriousMime.modellingError?.isNone
#guard hildibrandManderville.name == "Hildibrand Manderville" &&
  hildibrandManderville.adventure.any (fun a => a.name == "Gentleman's Rise") &&
  hildibrandManderville.modellingError?.isNone
#guard judgmentOfAlexander.name == "Judgment of Alexander" &&
  judgmentOfAlexander.modellingError?.isNone
#guard kefkaDancingMad.name == "Kefka, Dancing Mad" &&
  kefkaDancingMad.modellingError?.isNone
#guard lifestreamsBlessing.name == "Lifestream's Blessing" &&
  lifestreamsBlessing.modellingError?.isNone
#guard lockeTreasureHunter.name == "Locke, Treasure Hunter" &&
  lockeTreasureHunter.modellingError?.isNone
#guard mogMoogleWarrior.name == "Mog, Moogle Warrior" &&
  mogMoogleWarrior.modellingError?.isNone
#guard noctisHeirApparent.name == "Noctis, Heir Apparent" &&
  noctisHeirApparent.modellingError?.isNone
#guard professorHojo.name == "Professor Hojo" &&
  professorHojo.modellingError?.isNone
#guard rejoinTheFight.name == "Rejoin the Fight" &&
  rejoinTheFight.modellingError?.isNone
#guard ruinGrinder.name == "Ruin Grinder" &&
  ruinGrinder.modellingError?.isNone
#guard scholarOfNewHorizons.name == "Scholar of New Horizons" &&
  scholarOfNewHorizons.modellingError?.isNone
#guard sinUnendingCataclysm.name == "Sin, Unending Cataclysm" &&
  sinUnendingCataclysm.modellingError?.isNone
#guard snort.name == "Snort" &&
  snort.modellingError?.isNone
#guard squallGunbladeDuelist.name == "Squall, Gunblade Duelist" &&
  squallGunbladeDuelist.modellingError?.isNone
#guard stragoAndRelm.name == "Strago and Relm" &&
  stragoAndRelm.modellingError?.isNone
#guard summonMagusSisters.name == "Summon: Magus Sisters" &&
  summonMagusSisters.hasSubtype .saga &&
  summonMagusSisters.modellingError?.isNone
#guard tifaMartialArtist.name == "Tifa, Martial Artist" &&
  tifaMartialArtist.modellingError?.isNone
#guard umaroRagingYeti.name == "Umaro, Raging Yeti" &&
  umaroRagingYeti.modellingError?.isNone
#guard uriangerAugurelt.name == "Urianger Augurelt" &&
  uriangerAugurelt.modellingError?.isNone
#guard yuffieMateriaHunter.name == "Yuffie, Materia Hunter" &&
  yuffieMateriaHunter.modellingError?.isNone
#guard yunaGrandSummoner.name == "Yuna, Grand Summoner" &&
  yunaGrandSummoner.modellingError?.isNone

#guard adelineResplendentCathar.name == "Adeline, Resplendent Cathar" &&
  adelineResplendentCathar.modellingError?.isNone
#guard atraxaGrandUnifier.name == "Atraxa, Grand Unifier" &&
  atraxaGrandUnifier.modellingError?.isNone
#guard bolassCitadel.name == "Bolas's Citadel" &&
  bolassCitadel.modellingError?.isNone
#guard carpetOfFlowers.name == "Carpet of Flowers" &&
  carpetOfFlowers.modellingError?.isNone
#guard dovinsVeto.name == "Dovin's Veto" &&
  dovinsVeto.modellingError?.isNone
#guard fatalPush.name == "Fatal Push" &&
  fatalPush.modellingError?.isNone
#guard gixYawgmothPraetor.name == "Gix, Yawgmoth Praetor" &&
  gixYawgmothPraetor.modellingError?.isNone
#guard inallaArchmageRitualist.name == "Inalla, Archmage Ritualist" &&
  inallaArchmageRitualist.modellingError?.isNone
#guard jodahTheUnifier.name == "Jodah, the Unifier" &&
  jodahTheUnifier.modellingError?.isNone
#guard kinnanBonderProdigy.name == "Kinnan, Bonder Prodigy" &&
  kinnanBonderProdigy.modellingError?.isNone
#guard krrikSonOfYawgmoth.name == "K'rrik, Son of Yawgmoth" &&
  krrikSonOfYawgmoth.modellingError?.isNone
#guard lightUpTheStage.name == "Light Up the Stage" &&
  lightUpTheStage.keywords.any (fun | .spectacle _ => true | _ => false) &&
  lightUpTheStage.modellingError?.isNone
#guard mizzixsMastery.name == "Mizzix's Mastery" &&
  mizzixsMastery.modellingError?.isNone
#guard nyxbloomAncient.name == "Nyxbloom Ancient" &&
  nyxbloomAncient.modellingError?.isNone
#guard ragavanNimblePilferer.name == "Ragavan, Nimble Pilferer" &&
  ragavanNimblePilferer.keywords.any (fun | .dash _ => true | _ => false) &&
  ragavanNimblePilferer.modellingError?.isNone
#guard rangerCaptainOfEos.name == "Ranger-Captain of Eos" &&
  rangerCaptainOfEos.modellingError?.isNone
#guard rhysticStudy.name == "Rhystic Study" &&
  rhysticStudy.modellingError?.isNone
#guard strixhavenStadium.name == "Strixhaven Stadium" &&
  strixhavenStadium.modellingError?.isNone
#guard syrKonradTheGrim.name == "Syr Konrad, the Grim" &&
  syrKonradTheGrim.modellingError?.isNone
#guard teferiMageOfZhalfir.name == "Teferi, Mage of Zhalfir" &&
  teferiMageOfZhalfir.modellingError?.isNone
#guard tymnaTheWeaver.name == "Tymna the Weaver" &&
  tymnaTheWeaver.modellingError?.isNone
#guard urzaLordHighArtificer.name == "Urza, Lord High Artificer" &&
  urzaLordHighArtificer.modellingError?.isNone
#guard varragothBloodskySire.name == "Varragoth, Bloodsky Sire" &&
  varragothBloodskySire.modellingError?.isNone
#guard venserShaperSavant.name == "Venser, Shaper Savant" &&
  venserShaperSavant.modellingError?.isNone
#guard vialSmasherTheFierce.name == "Vial Smasher the Fierce" &&
  vialSmasherTheFierce.modellingError?.isNone
#guard winotaJoinerOfForces.name == "Winota, Joiner of Forces" &&
  winotaJoinerOfForces.modellingError?.isNone
#guard yawgmothThranPhysician.name == "Yawgmoth, Thran Physician" &&
  yawgmothThranPhysician.modellingError?.isNone
#guard yurikoTheTigersShadow.name == "Yuriko, the Tiger's Shadow" &&
  yurikoTheTigersShadow.keywords.any (fun | .commanderNinjutsu _ => true | _ => false) &&
  yurikoTheTigersShadow.modellingError?.isNone

#guard anafenzaUnyieldingLineage.name == "Anafenza, Unyielding Lineage" &&
  anafenzaUnyieldingLineage.modellingError?.isNone
#guard avengerOfTheFallen.name == "Avenger of the Fallen" &&
  avengerOfTheFallen.keywords.any (fun | .mobilizeX _ => true | _ => false) &&
  avengerOfTheFallen.modellingError?.isNone
#guard bloomvineRegent.name == "Bloomvine Regent" &&
  bloomvineRegent.omenFace.any (·.name == "Claim Territory") &&
  bloomvineRegent.modellingError?.isNone
#guard callTheSpiritDragons.name == "Call the Spirit Dragons" &&
  callTheSpiritDragons.modellingError?.isNone
#guard channeledDragonfire.name == "Channeled Dragonfire" &&
  channeledDragonfire.keywords.any (fun | .harmonize _ => true | _ => false) &&
  channeledDragonfire.modellingError?.isNone
#guard coriSteelCutter.name == "Cori-Steel Cutter" &&
  coriSteelCutter.modellingError?.isNone
#guard dragonbroodsRelic.name == "Dragonbroods' Relic" &&
  dragonbroodsRelic.modellingError?.isNone
#guard dragonfireBlade.name == "Dragonfire Blade" &&
  dragonfireBlade.modellingError?.isNone
#guard elspethStormSlayer.name == "Elspeth, Storm Slayer" &&
  elspethStormSlayer.modellingError?.isNone
#guard embermouthSentinel.name == "Embermouth Sentinel" &&
  embermouthSentinel.modellingError?.isNone
#guard kotisTheFangkeeper.name == "Kotis, the Fangkeeper" &&
  kotisTheFangkeeper.modellingError?.isNone
#guard lotuslightDancers.name == "Lotuslight Dancers" &&
  lotuslightDancers.modellingError?.isNone
#guard maelstromOfTheSpiritDragon.name == "Maelstrom of the Spirit Dragon" &&
  maelstromOfTheSpiritDragon.modellingError?.isNone
#guard magmaticHellkite.name == "Magmatic Hellkite" &&
  magmaticHellkite.modellingError?.isNone
#guard moltenExhale.name == "Molten Exhale" &&
  moltenExhale.modellingError?.isNone
#guard narsetJeskaiWaymaster.name == "Narset, Jeskai Waymaster" &&
  narsetJeskaiWaymaster.modellingError?.isNone
#guard naturesRhythm.name == "Nature's Rhythm" &&
  naturesRhythm.keywords.any (fun | .harmonize _ => true | _ => false) &&
  naturesRhythm.modellingError?.isNone
#guard newWayForward.name == "New Way Forward" &&
  newWayForward.modellingError?.isNone
#guard songcrafterMage.name == "Songcrafter Mage" &&
  songcrafterMage.modellingError?.isNone
#guard stalwartSuccessor.name == "Stalwart Successor" &&
  stalwartSuccessor.modellingError?.isNone
#guard taigamMasterOpportunist.name == "Taigam, Master Opportunist" &&
  taigamMasterOpportunist.modellingError?.isNone
#guard uginEyeOfTheStorms.name == "Ugin, Eye of the Storms" &&
  uginEyeOfTheStorms.modellingError?.isNone
#guard voiceOfVictory.name == "Voice of Victory" &&
  voiceOfVictory.keywords.any (fun | .counted .mobilize 2 => true | _ => false) &&
  voiceOfVictory.modellingError?.isNone
#guard wardenOfTheGrove.name == "Warden of the Grove" &&
  wardenOfTheGrove.modellingError?.isNone
#guard zurgoThundersDecree.name == "Zurgo, Thunder's Decree" &&
  zurgoThundersDecree.keywords.any (fun | .counted .mobilize 2 => true | _ => false) &&
  zurgoThundersDecree.modellingError?.isNone

#guard betorAncestorsVoice.name == "Betor, Ancestor's Voice" &&
  betorAncestorsVoice.modellingError?.isNone
#guard elshaThreefoldMaster.name == "Elsha, Threefold Master" &&
  elshaThreefoldMaster.modellingError?.isNone
#guard eshkiTemursRoar.name == "Eshki, Temur's Roar" &&
  eshkiTemursRoar.modellingError?.isNone
#guard felotharTheSteadfast.name == "Felothar the Steadfast" &&
  felotharTheSteadfast.modellingError?.isNone
#guard kotisSibsigChampion.name == "Kotis, Sibsig Champion" &&
  kotisSibsigChampion.modellingError?.isNone
#guard nerivCracklingVanguard.name == "Neriv, Crackling Vanguard" &&
  nerivCracklingVanguard.modellingError?.isNone
#guard shikoAndNarsetUnified.name == "Shiko and Narset, Unified" &&
  shikoAndNarsetUnified.modellingError?.isNone
#guard tevalTheBalancedScale.name == "Teval, the Balanced Scale" &&
  tevalTheBalancedScale.modellingError?.isNone
#guard ureniOfTheUnwritten.name == "Ureni of the Unwritten" &&
  ureniOfTheUnwritten.modellingError?.isNone
#guard zurgoStormrender.name == "Zurgo Stormrender" &&
  zurgoStormrender.keywords.any (fun | .counted .mobilize 1 => true | _ => false) &&
  zurgoStormrender.modellingError?.isNone
#guard curseOfOpulence.name == "Curse of Opulence" &&
  curseOfOpulence.modellingError?.isNone
#guard frontierSiege.name == "Frontier Siege" &&
  frontierSiege.modellingError?.isNone
#guard leylineTyrant.name == "Leyline Tyrant" &&
  leylineTyrant.modellingError?.isNone
#guard lierDiscipleOfTheDrowned.name == "Lier, Disciple of the Drowned" &&
  lierDiscipleOfTheDrowned.modellingError?.isNone
#guard myrBattlesphere.name == "Myr Battlesphere" &&
  myrBattlesphere.modellingError?.isNone
#guard necromanticSelection.name == "Necromantic Selection" &&
  necromanticSelection.modellingError?.isNone
#guard reunionOfTheHouse.name == "Reunion of the House" &&
  reunionOfTheHouse.modellingError?.isNone
#guard stewardOfTheHarvest.name == "Steward of the Harvest" &&
  stewardOfTheHarvest.modellingError?.isNone
#guard temptWithVengeance.name == "Tempt with Vengeance" &&
  temptWithVengeance.modellingError?.isNone
#guard territorialHellkite.name == "Territorial Hellkite" &&
  territorialHellkite.modellingError?.isNone
#guard thalisseReverentMedium.name == "Thalisse, Reverent Medium" &&
  thalisseReverentMedium.modellingError?.isNone
#guard thundermaneDragon.name == "Thundermane Dragon" &&
  thundermaneDragon.modellingError?.isNone
#guard timelessWitness.name == "Timeless Witness" &&
  timelessWitness.keywords.any (fun | .eternalize _ => true | _ => false) &&
  timelessWitness.modellingError?.isNone
#guard transcendentDragon.name == "Transcendent Dragon" &&
  transcendentDragon.modellingError?.isNone
#guard voraciousBibliophile.name == "Voracious Bibliophile" &&
  voraciousBibliophile.modellingError?.isNone
#guard wallOfRoots.name == "Wall of Roots" &&
  wallOfRoots.modellingError?.isNone
#guard weatheredSentinels.name == "Weathered Sentinels" &&
  weatheredSentinels.modellingError?.isNone
#guard willOfTheJeskai.name == "Will of the Jeskai" &&
  willOfTheJeskai.modellingError?.isNone

#guard theAetherspark.name == "The Aetherspark" &&
  theAetherspark.isArtifact && theAetherspark.isPlaneswalker &&
  theAetherspark.hasSubtype .equipment &&
  theAetherspark.modellingError?.isNone
#guard ketramoseTheNewDawn.name == "Ketramose, the New Dawn" &&
  ketramoseTheNewDawn.modellingError?.isNone
#guard mimeoplasmReveredOne.name == "Mimeoplasm, Revered One" &&
  mimeoplasmReveredOne.modellingError?.isNone
#guard fullThrottle.name == "Full Throttle" &&
  fullThrottle.modellingError?.isNone
#guard sabSunenLuxaEmbodied.name == "Sab-Sunen, Luxa Embodied" &&
  sabSunenLuxaEmbodied.modellingError?.isNone
#guard curseclothWrappings.name == "Cursecloth Wrappings" &&
  curseclothWrappings.modellingError?.isNone
#guard monumentToEndurance.name == "Monument to Endurance" &&
  monumentToEndurance.modellingError?.isNone
#guard lootThePathfinder.name == "Loot, the Pathfinder" &&
  lootThePathfinder.modellingError?.isNone
#guard radiantLotus.name == "Radiant Lotus" &&
  radiantLotus.modellingError?.isNone
#guard basriTomorrowsChampion.name == "Basri, Tomorrow's Champion" &&
  basriTomorrowsChampion.modellingError?.isNone
#guard elvishRefueler.name == "Elvish Refueler" &&
  elvishRefueler.modellingError?.isNone
#guard pitAutomaton.name == "Pit Automaton" &&
  pitAutomaton.modellingError?.isNone
#guard gontiNightMinister.name == "Gonti, Night Minister" &&
  gontiNightMinister.modellingError?.isNone
#guard lifecraftEngine.name == "Lifecraft Engine" &&
  lifecraftEngine.hasSubtype .vehicle &&
  lifecraftEngine.modellingError?.isNone
#guard interfaceAce.name == "Interface Ace" &&
  interfaceAce.modellingError?.isNone
#guard spikeshellHarrier.name == "Spikeshell Harrier" &&
  spikeshellHarrier.modellingError?.isNone
#guard fearlessSwashbuckler.name == "Fearless Swashbuckler" &&
  fearlessSwashbuckler.modellingError?.isNone
#guard coalstokeGearhulk.name == "Coalstoke Gearhulk" &&
  coalstokeGearhulk.modellingError?.isNone
#guard tuneUp.name == "Tune Up" &&
  tuneUp.modellingError?.isNone
#guard quagFeast.name == "Quag Feast" &&
  quagFeast.modellingError?.isNone
#guard riverchurnMonument.name == "Riverchurn Monument" &&
  riverchurnMonument.modellingError?.isNone
#guard guidelightPathmaker.name == "Guidelight Pathmaker" &&
  guidelightPathmaker.modellingError?.isNone
#guard transitMage.name == "Transit Mage" &&
  transitMage.modellingError?.isNone
#guard bleachboneVerge.name == "Bleachbone Verge" &&
  bleachboneVerge.modellingError?.isNone
#guard vnwxtVerboseHost.name == "Vnwxt, Verbose Host" &&
  vnwxtVerboseHost.keywords.contains .startYourEngines &&
  vnwxtVerboseHost.modellingError?.isNone
#guard farFortuneEndBoss.name == "Far Fortune, End Boss" &&
  farFortuneEndBoss.keywords.contains .startYourEngines &&
  farFortuneEndBoss.modellingError?.isNone
#guard mendicantCoreGuidelight.name == "Mendicant Core, Guidelight" &&
  mendicantCoreGuidelight.keywords.contains .startYourEngines &&
  mendicantCoreGuidelight.modellingError?.isNone

#guard aetherHub.name == "Aether Hub" &&
  aetherHub.modellingError?.isNone
#guard aetherfluxConduit.name == "Aetherflux Conduit" &&
  aetherfluxConduit.modellingError?.isNone
#guard aethericAmplifier.name == "Aetheric Amplifier" &&
  aethericAmplifier.modellingError?.isNone
#guard aetherworksMarvel.name == "Aetherworks Marvel" &&
  aetherworksMarvel.modellingError?.isNone
#guard confiscationCoup.name == "Confiscation Coup" &&
  confiscationCoup.modellingError?.isNone
#guard damn.name == "Damn" &&
  damn.modellingError?.isNone
#guard druidOfPurification.name == "Druid of Purification" &&
  druidOfPurification.modellingError?.isNone
#guard duplicant.name == "Duplicant" &&
  duplicant.modellingError?.isNone
#guard duskDawn.name == "Dusk" &&
  duskDawn.rightSplitCardDef?.isSome &&
  (duskDawn.rightSplitCardDef?.any (fun r => r.name == "Dawn" && KeywordAbility.hasAftermath r.keywords)) &&
  duskDawn.modellingError?.isNone
#guard godPharaohsGift.name == "God-Pharaoh's Gift" &&
  godPharaohsGift.modellingError?.isNone
#guard hashatonScarabsFist.name == "Hashaton, Scarab's Fist" &&
  hashatonScarabsFist.modellingError?.isNone
#guard maskwoodNexus.name == "Maskwood Nexus" &&
  maskwoodNexus.modellingError?.isNone
#guard neverReturn.name == "Never" &&
  neverReturn.rightSplitCardDef?.isSome &&
  (neverReturn.rightSplitCardDef?.any (fun r => r.name == "Return" && KeywordAbility.hasAftermath r.keywords)) &&
  neverReturn.modellingError?.isNone
#guard nissaWorldsoulSpeaker.name == "Nissa, Worldsoul Speaker" &&
  nissaWorldsoulSpeaker.modellingError?.isNone
#guard peemaAetherSeer.name == "Peema Aether-Seer" &&
  peemaAetherSeer.modellingError?.isNone
#guard piaNalaarChiefMechanic.name == "Pia Nalaar, Chief Mechanic" &&
  piaNalaarChiefMechanic.modellingError?.isNone
#guard rampagingAetherhood.name == "Rampaging Aetherhood" &&
  rampagingAetherhood.modellingError?.isNone
#guard saheeliRadiantCreator.name == "Saheeli, Radiant Creator" &&
  saheeliRadiantCreator.modellingError?.isNone
#guard stridehangarAutomaton.name == "Stridehangar Automaton" &&
  stridehangarAutomaton.modellingError?.isNone
#guard temmetNaktamunsWill.name == "Temmet, Naktamun's Will" &&
  temmetNaktamunsWill.modellingError?.isNone
#guard territorialAetherkite.name == "Territorial Aetherkite" &&
  territorialAetherkite.modellingError?.isNone
#guard theScarabGod.name == "The Scarab God" &&
  theScarabGod.modellingError?.isNone
#guard triplicateTitan.name == "Triplicate Titan" &&
  triplicateTitan.modellingError?.isNone
#guard vizierOfManyFaces.name == "Vizier of Many Faces" &&
  vizierOfManyFaces.keywords.any (fun | .embalm _ => true | _ => false) &&
  vizierOfManyFaces.modellingError?.isNone
#guard wizenedMentor.name == "Wizened Mentor" &&
  wizenedMentor.modellingError?.isNone

#guard archangelAvacyn.name == "Archangel Avacyn" &&
  archangelAvacyn.otherFace.any (·.name == "Avacyn, the Purifier") &&
  archangelAvacyn.modellingError?.isNone
#guard arlinnKord.name == "Arlinn Kord" &&
  arlinnKord.otherFace.any (·.name == "Arlinn, Embraced by the Moon") &&
  arlinnKord.modellingError?.isNone
#guard brunaTheFadingLight.name == "Bruna, the Fading Light" &&
  brunaTheFadingLight.modellingError?.isNone
#guard giselaTheBrokenBlade.name == "Gisela, the Broken Blade" &&
  giselaTheBrokenBlade.modellingError?.isNone
#guard collectiveBrutality.name == "Collective Brutality" &&
  collectiveBrutality.keywords.any (fun | .escalate _ => true | _ => false) &&
  collectiveBrutality.modellingError?.isNone
#guard deadeyeNavigator.name == "Deadeye Navigator" &&
  deadeyeNavigator.hasSimpleKeyword (.mechanic .soulbond) &&
  deadeyeNavigator.modellingError?.isNone
#guard delverOfSecrets.name == "Delver of Secrets" &&
  delverOfSecrets.otherFace.any (·.name == "Insectile Aberration") &&
  delverOfSecrets.modellingError?.isNone
#guard edgarMarkov.name == "Edgar Markov" && edgarMarkov.modellingError?.isNone
#guard elderDeepFiend.name == "Elder Deep-Fiend" &&
  elderDeepFiend.keywords.any (fun | .emerge _ => true | _ => false) &&
  elderDeepFiend.modellingError?.isNone
#guard emrakulThePromisedEnd.name == "Emrakul, the Promised End" &&
  emrakulThePromisedEnd.modellingError?.isNone
#guard falkenrathGorger.name == "Falkenrath Gorger" &&
  falkenrathGorger.modellingError?.isNone
#guard fieryTemper.name == "Fiery Temper" &&
  fieryTemper.keywords.any (fun | .madness _ => true | _ => false) &&
  fieryTemper.modellingError?.isNone
#guard garrukRelentless.name == "Garruk Relentless" &&
  garrukRelentless.otherFace.any (·.name == "Garruk, the Veil-Cursed") &&
  garrukRelentless.modellingError?.isNone
#guard grafRats.name == "Graf Rats" && grafRats.modellingError?.isNone
#guard midnightScavengers.name == "Midnight Scavengers" && midnightScavengers.modellingError?.isNone
#guard hanweirBattlements.name == "Hanweir Battlements" && hanweirBattlements.modellingError?.isNone
#guard hanweirGarrison.name == "Hanweir Garrison" && hanweirGarrison.modellingError?.isNone
#guard invasionOfInnistrad.name == "Invasion of Innistrad" &&
  invasionOfInnistrad.isBattle && invasionOfInnistrad.hasSubtype .siege &&
  invasionOfInnistrad.defense == some 5 &&
  invasionOfInnistrad.otherFace.any (·.name == "Deluge of the Dead") &&
  invasionOfInnistrad.modellingError?.isNone
#guard lilianaOfTheVeil.name == "Liliana of the Veil" && lilianaOfTheVeil.modellingError?.isNone
#guard lunarchVeteran.name == "Lunarch Veteran" &&
  lunarchVeteran.keywords.any (fun | .disturb _ => true | _ => false) &&
  lunarchVeteran.otherFace.any (·.name == "Luminous Phantom") &&
  lunarchVeteran.modellingError?.isNone
#guard overchargedAmalgam.name == "Overcharged Amalgam" &&
  overchargedAmalgam.hasSimpleKeyword (.mechanic .exploit) &&
  overchargedAmalgam.modellingError?.isNone
#guard sigardaHostOfHerons.name == "Sigarda, Host of Herons" &&
  sigardaHostOfHerons.modellingError?.isNone
#guard snapcasterMage.name == "Snapcaster Mage" && snapcasterMage.modellingError?.isNone
#guard throughTheBreach.name == "Through the Breach" &&
  throughTheBreach.keywords.any (fun | .splice sub _ => sub == .arcane | _ => false) &&
  throughTheBreach.modellingError?.isNone
#guard triskaidekaphobia.name == "Triskaidekaphobia" && triskaidekaphobia.modellingError?.isNone
#guard vexingDevil.name == "Vexing Devil" && vexingDevil.modellingError?.isNone
#guard weddingAnnouncement.name == "Wedding Announcement" &&
  weddingAnnouncement.otherFace.any (·.name == "Wedding Festivity") &&
  weddingAnnouncement.modellingError?.isNone

/-! ### Foundations Jumpstart (J25) spot checks -/

#guard avernaTheChaosBloom.name == "Averna, the Chaos Bloom" &&
  avernaTheChaosBloom.modellingError?.isNone
#guard undergrowthChampion.name == "Undergrowth Champion" &&
  undergrowthChampion.modellingError?.isNone
#guard obstinateBaloth.name == "Obstinate Baloth" &&
  obstinateBaloth.modellingError?.isNone
#guard remand.name == "Remand" && remand.modellingError?.isNone
#guard frontlineHeroism.name == "Frontline Heroism" &&
  frontlineHeroism.modellingError?.isNone
#guard brimazKingOfOreskos.name == "Brimaz, King of Oreskos" &&
  brimazKingOfOreskos.modellingError?.isNone
#guard moggFlunkies.name == "Mogg Flunkies" && moggFlunkies.modellingError?.isNone
#guard maraleafRider.name == "Maraleaf Rider" && maraleafRider.modellingError?.isNone
#guard carnelianOrbOfDragonkind.name == "Carnelian Orb of Dragonkind" &&
  carnelianOrbOfDragonkind.modellingError?.isNone
#guard whirlwindDenial.name == "Whirlwind Denial" &&
  whirlwindDenial.modellingError?.isNone
#guard dragonWhelp.name == "Dragon Whelp" && dragonWhelp.modellingError?.isNone
#guard playWithFire.name == "Play with Fire" && playWithFire.modellingError?.isNone
#guard treasureKeeper.name == "Treasure Keeper" &&
  treasureKeeper.modellingError?.isNone
#guard neerdivDeviousDiver.name == "Neerdiv, Devious Diver" &&
  neerdivDeviousDiver.modellingError?.isNone
#guard godsend.name == "Godsend" && godsend.modellingError?.isNone
#guard brothersYamazaki.name == "Brothers Yamazaki" &&
  brothersYamazaki.modellingError?.isNone
#guard bloodBeckoning.name == "Blood Beckoning" &&
  bloodBeckoning.keywords.any (fun | .kicker _ => true | _ => false) &&
  bloodBeckoning.modellingError?.isNone
#guard dragonsFire.name == "Dragon's Fire" && dragonsFire.modellingError?.isNone
#guard suddenInsight.name == "Sudden Insight" && suddenInsight.modellingError?.isNone
#guard padeemConsulOfInnovation.name == "Padeem, Consul of Innovation" &&
  padeemConsulOfInnovation.modellingError?.isNone
#guard plagonLordOfTheBeach.name == "Plagon, Lord of the Beach" &&
  plagonLordOfTheBeach.modellingError?.isNone
#guard zadaHedronGrinder.name == "Zada, Hedron Grinder" &&
  zadaHedronGrinder.modellingError?.isNone
#guard timeToFeed.name == "Time to Feed" && timeToFeed.modellingError?.isNone
#guard basrisLieutenant.name == "Basri's Lieutenant" &&
  basrisLieutenant.modellingError?.isNone
#guard goblinRabblemaster.name == "Goblin Rabblemaster" &&
  goblinRabblemaster.modellingError?.isNone
#guard isarethTheAwakener.name == "Isareth the Awakener" &&
  isarethTheAwakener.modellingError?.isNone
#guard revTitheExtractor.name == "Rev, Tithe Extractor" &&
  revTitheExtractor.modellingError?.isNone
#guard bountyOfSkemfar.name == "Bounty of Skemfar" &&
  bountyOfSkemfar.modellingError?.isNone

/-! ### Magic: The Gathering Foundations (FDN) spot checks -/

#guard abyssalHarvester.name == "Abyssal Harvester" && abyssalHarvester.modellingError?.isNone
#guard bannerOfKinship.name == "Banner of Kinship" && bannerOfKinship.modellingError?.isNone
#guard blasphemousEdict.name == "Blasphemous Edict" && blasphemousEdict.modellingError?.isNone
#guard catCollector.name == "Cat Collector" && catCollector.modellingError?.isNone
#guard chandraFlameshaper.name == "Chandra, Flameshaper" && chandraFlameshaper.modellingError?.isNone
#guard crystalBarricade.name == "Crystal Barricade" && crystalBarricade.modellingError?.isNone
#guard curatorOfDestinies.name == "Curator of Destinies" && curatorOfDestinies.modellingError?.isNone
#guard desecrationDemon.name == "Desecration Demon" && desecrationDemon.modellingError?.isNone
#guard drakusethMawOfFlames.name == "Drakuseth, Maw of Flames" && drakusethMawOfFlames.modellingError?.isNone
#guard dryadMilitant.name == "Dryad Militant" && dryadMilitant.modellingError?.isNone
#guard elendaSaintOfDusk.name == "Elenda, Saint of Dusk" && elendaSaintOfDusk.modellingError?.isNone
#guard etaliPrimalStorm.name == "Etali, Primal Storm" && etaliPrimalStorm.modellingError?.isNone
#guard fishingPole.name == "Fishing Pole" && fishingPole.modellingError?.isNone
#guard fleetingFlight.name == "Fleeting Flight" && fleetingFlight.modellingError?.isNone
#guard fogBank.name == "Fog Bank" && fogBank.modellingError?.isNone
#guard genesisWave.name == "Genesis Wave" && genesisWave.modellingError?.isNone
#guard gratuitousViolence.name == "Gratuitous Violence" && gratuitousViolence.modellingError?.isNone
#guard harbingerOfTheTides.name == "Harbinger of the Tides" && harbingerOfTheTides.modellingError?.isNone
#guard hidetsugusSecondRite.name == "Hidetsugu's Second Rite" && hidetsugusSecondRite.modellingError?.isNone
#guard hoardingDragon.name == "Hoarding Dragon" && hoardingDragon.modellingError?.isNone
#guard knightOfGrace.name == "Knight of Grace" && knightOfGrace.modellingError?.isNone
#guard knightOfMalice.name == "Knight of Malice" && knightOfMalice.modellingError?.isNone
#guard lilianaDreadhordeGeneral.name == "Liliana, Dreadhorde General" && lilianaDreadhordeGeneral.modellingError?.isNone
#guard nineLivesFamiliar.name == "Nine-Lives Familiar" && nineLivesFamiliar.modellingError?.isNone
#guard ovikaEnigmaGoliath.name == "Ovika, Enigma Goliath" && ovikaEnigmaGoliath.modellingError?.isNone
#guard perforatingArtist.name == "Perforating Artist" && perforatingArtist.modellingError?.isNone
#guard redcapGutterDweller.name == "Redcap Gutter-Dweller" && redcapGutterDweller.modellingError?.isNone
#guard sorcerousSpyglass.name == "Sorcerous Spyglass" && sorcerousSpyglass.modellingError?.isNone
#guard soulShackledZombie.name == "Soul-Shackled Zombie" && soulShackledZombie.modellingError?.isNone
#guard soulstoneSanctuary.name == "Soulstone Sanctuary" && soulstoneSanctuary.modellingError?.isNone
#guard sphinxOfForgottenLore.name == "Sphinx of Forgotten Lore" && sphinxOfForgottenLore.modellingError?.isNone
#guard thousandYearStorm.name == "Thousand-Year Storm" && thousandYearStorm.modellingError?.isNone
#guard tinybonesBaubleBurglar.name == "Tinybones, Bauble Burglar" && tinybonesBaubleBurglar.modellingError?.isNone
#guard vizierOfTheMenagerie.name == "Vizier of the Menagerie" && vizierOfTheMenagerie.modellingError?.isNone

/-! ### Magic: The Gathering Foundations Commander (FDC) spot checks -/

#guard allIsDust.name == "All Is Dust" && allIsDust.modellingError?.isNone
#guard angelicFieldMarshal.name == "Angelic Field Marshal" && angelicFieldMarshal.modellingError?.isNone
#guard archangelOfTithes.name == "Archangel of Tithes" && archangelOfTithes.modellingError?.isNone
#guard consumedByGreed.name == "Consumed by Greed" &&
  consumedByGreed.keywords.contains (.gift .card) &&
  consumedByGreed.modellingError?.isNone
#guard defyDeath.name == "Defy Death" && defyDeath.modellingError?.isNone
#guard dragonhawkFatesTempest.name == "Dragonhawk, Fate's Tempest" && dragonhawkFatesTempest.modellingError?.isNone
#guard emeriaShepherd.name == "Emeria Shepherd" && emeriaShepherd.modellingError?.isNone
#guard endlessAtlas.name == "Endless Atlas" && endlessAtlas.modellingError?.isNone
#guard ezurisPredation.name == "Ezuri's Predation" && ezurisPredation.modellingError?.isNone
#guard fallFromFavor.name == "Fall from Favor" && fallFromFavor.modellingError?.isNone
#guard goddricCloakedReveler.name == "Goddric, Cloaked Reveler" && goddricCloakedReveler.modellingError?.isNone
#guard goreclawTerrorOfQalSisma.name == "Goreclaw, Terror of Qal Sisma" && goreclawTerrorOfQalSisma.modellingError?.isNone
#guard graazUnstoppableJuggernaut.name == "Graaz, Unstoppable Juggernaut" && graazUnstoppableJuggernaut.modellingError?.isNone
#guard hitTheMotherLode.name == "Hit the Mother Lode" && hitTheMotherLode.modellingError?.isNone
#guard ichorWellspring.name == "Ichor Wellspring" && ichorWellspring.modellingError?.isNone
#guard kalitasTraitorOfGhet.name == "Kalitas, Traitor of Ghet" && kalitasTraitorOfGhet.modellingError?.isNone
#guard kenrithsTransformation.name == "Kenrith's Transformation" && kenrithsTransformation.modellingError?.isNone
#guard linvalaThePreserver.name == "Linvala, the Preserver" && linvalaThePreserver.modellingError?.isNone
#guard misleadingSignpost.name == "Misleading Signpost" && misleadingSignpost.modellingError?.isNone
#guard monstrousOnslaught.name == "Monstrous Onslaught" && monstrousOnslaught.modellingError?.isNone
#guard outpostSiege.name == "Outpost Siege" && outpostSiege.modellingError?.isNone
#guard oversoldCemetery.name == "Oversold Cemetery" && oversoldCemetery.modellingError?.isNone
#guard pugnaciousHammerskull.name == "Pugnacious Hammerskull" && pugnaciousHammerskull.modellingError?.isNone
#guard ramThrough.name == "Ram Through" && ramThrough.modellingError?.isNone
#guard scrapshooter.name == "Scrapshooter" &&
  scrapshooter.keywords.contains (.gift .card) &&
  scrapshooter.modellingError?.isNone
#guard serraAvenger.name == "Serra Avenger" && serraAvenger.modellingError?.isNone
#guard spinerockKnoll.name == "Spinerock Knoll" && spinerockKnoll.modellingError?.isNone
#guard surrakAndGoreclaw.name == "Surrak and Goreclaw" && surrakAndGoreclaw.modellingError?.isNone
#guard tangleweaveArmor.name == "Tangleweave Armor" && tangleweaveArmor.modellingError?.isNone
#guard theElderDragonWar.name == "The Elder Dragon War" &&
  theElderDragonWar.hasSimpleKeyword (.mechanic .readAhead) &&
  theElderDragonWar.modellingError?.isNone
#guard thickestInTheThicket.name == "Thickest in the Thicket" && thickestInTheThicket.modellingError?.isNone
#guard tyrantsFamiliar.name == "Tyrant's Familiar" && tyrantsFamiliar.modellingError?.isNone
#guard whiptongueHydra.name == "Whiptongue Hydra" && whiptongueHydra.modellingError?.isNone
#guard wojekInvestigator.name == "Wojek Investigator" && wojekInvestigator.modellingError?.isNone

/-! ### Mystery Booster 2 (MB2) spot checks -/

#guard karnTheGreatCreator.name == "Karn, the Great Creator" && karnTheGreatCreator.modellingError?.isNone
#guard giverOfRunes.name == "Giver of Runes" && giverOfRunes.modellingError?.isNone
#guard spiritOfTheLabyrinth.name == "Spirit of the Labyrinth" && spiritOfTheLabyrinth.modellingError?.isNone
#guard narsetParterOfVeils.name == "Narset, Parter of Veils" && narsetParterOfVeils.modellingError?.isNone
#guard pactOfNegation.name == "Pact of Negation" && pactOfNegation.colorIndicator == some { blue := true } && pactOfNegation.modellingError?.isNone
#guard summonersPact.name == "Summoner's Pact" && summonersPact.colorIndicator == some { green := true } && summonersPact.modellingError?.isNone
#guard dryadArbor.name == "Dryad Arbor" && dryadArbor.colorIndicator == some { green := true } && dryadArbor.modellingError?.isNone
#guard koboldsOfKherKeep.name == "Kobolds of Kher Keep" && koboldsOfKherKeep.colorIndicator == some { red := true } && koboldsOfKherKeep.modellingError?.isNone
#guard urzasSaga.name == "Urza's Saga" && urzasSaga.modellingError?.isNone
#guard finalFortune.name == "Final Fortune" && finalFortune.modellingError?.isNone
#guard chainLightning.name == "Chain Lightning" && chainLightning.modellingError?.isNone
#guard goblinCharbelcher.name == "Goblin Charbelcher" && goblinCharbelcher.modellingError?.isNone
#guard oathOfDruids.name == "Oath of Druids" && oathOfDruids.modellingError?.isNone
#guard limDulsVault.name == "Lim-Dûl's Vault" && limDulsVault.modellingError?.isNone
#guard minscAndBooTimelessHeroes.name == "Minsc & Boo, Timeless Heroes" && minscAndBooTimelessHeroes.modellingError?.isNone
#guard ruskoClockmaker.name == "Rusko, Clockmaker" && ruskoClockmaker.modellingError?.isNone
#guard tenaciousPup.name == "Tenacious Pup" && tenaciousPup.modellingError?.isNone
#guard indicate.name == "Indicate" && indicate.modellingError?.isNone
#guard kozilekCompleated.name == "Kozilek, Compleated" && kozilekCompleated.modellingError?.isNone
#guard youCompleatMe.name == "You Compleat Me" && youCompleatMe.modellingError?.isNone
#guard plainWalker.name == "Plain Walker" &&
  plainWalker.hasSimpleKeyword (.playtest .planeswalkerwalk) &&
  plainWalker.modellingError?.isNone
#guard cleaverBlow.name == "Cleaver Blow" && cleaverBlow.modellingError?.isNone
#guard boulderJockey.name == "Boulder Jockey" && boulderJockey.modellingError?.isNone
#guard theHeronMoon.name == "The Heron Moon" && theHeronMoon.modellingError?.isNone
#guard wowzerTheAspirational.name == "Wowzer, the Aspirational" && wowzerTheAspirational.modellingError?.isNone
#guard flankingLicid.name == "Flanking Licid" && flankingLicid.modellingError?.isNone
#guard championOfTheHareish.name == "Champion of the Hareish" && championOfTheHareish.modellingError?.isNone
#guard essenceOfAjani.name == "Essence of Ajani" && essenceOfAjani.modellingError?.isNone
#guard deadRingers.name == "Dead Ringers" && deadRingers.modellingError?.isNone
#guard snowCoveredIsland.name == "Snow-Covered Island" && snowCoveredIsland.modellingError?.isNone

/-! ### Mystery Booster 2: Convention Edition Eternal (EB2) spot checks -/

#guard marduOutrider.name == "Mardu Outrider" &&
  marduOutrider.additionalCosts == #[AdditionalCostSpec.mandatory CostSpec.discardCard] &&
  marduOutrider.modellingError?.isNone
#guard goblinGangLeader.name == "Goblin Gang Leader" &&
  goblinGangLeader.hasSubtype .goblin &&
  goblinGangLeader.hasSubtype .warrior &&
  goblinGangLeader.modellingError?.isNone
#guard velukanDragon.name == "Velukan Dragon" &&
  velukanDragon.hasSimpleKeyword .flying &&
  velukanDragon.hasSubtype .dragon &&
  velukanDragon.modellingError?.isNone

end Mtg.Engine.Tests.CatalogGuards
