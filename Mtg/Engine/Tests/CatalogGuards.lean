import Mtg.Engine.Tests.AstBuilders
import Mtg.Engine.Card.NamedCards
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
import Mtg.Engine.Catalog.WildsOfEldraineEnchantingTales
import Mtg.Engine.Catalog.CommanderMasters
import Mtg.Engine.Catalog.MarchOfTheMachineTheAftermath
import Mtg.Engine.Catalog.MarchOfTheMachineCommander
import Mtg.Engine.Catalog.MarchOfTheMachineMultiverseLegends
import Mtg.Engine.Catalog.MarchOfTheMachine
import Mtg.Engine.Catalog.ShadowsOfThePast
import Mtg.Engine.Catalog.ShadowsOverInnistradRemastered
import Mtg.Engine.Catalog.PhyrexiaAllWillBeOne
import Mtg.Engine.Catalog.PhyrexiaAllWillBeOneCommander
import Mtg.Engine.Catalog.DominariaRemastered
import Mtg.Engine.Catalog.Jumpstart2022
import Mtg.Engine.Catalog.TheBrothersWar
import Mtg.Engine.Catalog.TheBrothersWarRetroArtifacts
import Mtg.Engine.Catalog.TheBrothersWarCommander
import Mtg.Engine.Catalog.TheBrothersWarTransformers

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

private def spotOk (c : CardDef) (name : String) : Bool :=
  c.name == name && c.modellingError?.isNone

#guard
  (
    let c := titaniaRuggedRumbler
    c.additionalCosts == #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)] &&
    c.wardCosts == #[CostSpec.discardCardOrPayGeneric 2] &&
    c.announcesAdditionalCost
  ) &&
  (let c := academicAscent; c.name == "Academic Ascent" && c.empowerPlaneswalkerAmount? == some 2) &&
  (
    let c := blossomBlessedAngel
    c.name == "Blossom-Blessed Angel" && c.entersPrepared &&
    c.prepareFace.any (fun a => a.name == "Seed Suture")
  ) &&
  (
    let c := countersculpt
    c.name == "Countersculpt" &&
    c.additionalCosts == #[AdditionalCostSpec.mandatory (CostSpec.beholdOrPayGeneric .jace 1)]
  ) &&
  (
    let c := ussEnterpriseDGalaxyClass
    c.name == "U.S.S. Enterprise-D, Galaxy-Class" && c.hasSimpleKeyword .station && c.hasSubtype .spacecraft
  ) &&
  (let c := federationResupply; c.name == "Federation Resupply" && c.beamMeUpCost?.isSome) &&
  (let c := engineeredExplosives; c.name == "Engineered Explosives" && c.hasSimpleKeyword .sunburst) &&
  (let c := worldAtWar; c.name == "World at War" && c.hasSimpleKeyword (.mechanic .rebound)) &&
  (
    let c := chronomanticEscape
    c.name == "Chronomantic Escape" && c.keywords.any (fun | .suspend 3 _ => true | _ => false)
  ) &&
  (
    let c := imperialHullbreachers
    c.name == "Imperial Hullbreachers" &&
    c.keywords.any (fun | .squad _ => true | _ => false) &&
    c.hasSimpleKeyword (.mechanic .battleCry)
  ) &&
  (
    let c := everflowingChalice
    c.name == "Everflowing Chalice" && c.keywords.any (fun | .multikicker _ => true | _ => false)
  ) &&
  (
    let c := queensDiamond
    c.name == "Queen's Diamond" && c.hasSimpleKeyword .station && c.hasSubtype .spacecraft
  ) &&
  (let c := drivnodCarnageDominus; c.name == "Drivnod, Carnage Dominus" && c.activatedAbilities.any (·.cost.mana.hasPhyrexian)) &&
  (let c := ashayasEnduringBond; c.name == "Ashaya's Enduring Bond" && c.isLegendarySorcery && c.canBeCommander && c.modellingError?.isNone) &&
  (let c := theUnluckiestPlaneswalker; c.name == "The Unluckiest Planeswalker" && c.canBeCommander && c.modellingError?.isNone) &&
  (let c := caseOfTheLostWitness; c.name == "Case of the Lost Witness" && c.hasSubtype .«case» && c.modellingError?.isNone) &&
  (let c := brazenBorrower; c.name == "Brazen Borrower" && c.adventure.any (fun a => a.name == "Petty Theft") && c.modellingError?.isNone) &&
  (let c := solitude; c.name == "Solitude" && c.keywords.any (fun | .evoke _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := mistbindClique; c.name == "Mistbind Clique" && c.keywords.any (fun | .champion _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := dargoTheShipwrecker; c.name == "Dargo, the Shipwrecker" && c.hasSimpleKeyword (.mechanic .partner) && c.modellingError?.isNone) &&
  (let c := vandalblast; c.name == "Vandalblast" && c.keywords.any (fun | .overload _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := lifeFromTheLoam; c.name == "Life from the Loam" && c.keywords.any (fun | .counted .dredge 3 => true | _ => false) && c.modellingError?.isNone) &&
  (let c := digThroughTime; c.name == "Dig Through Time" && c.hasSimpleKeyword (.mechanic .delve) && c.modellingError?.isNone) &&
  (let c := moxTantalite; c.name == "Mox Tantalite" && c.keywords.any (fun | .suspend 3 _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := peterParker; c.name == "Peter Parker" && c.otherFace.any (fun b => b.name == "Amazing Spider-Man") && c.modellingError?.isNone)

#guard #[
  (hitIt, "Hit It!"),
  (allGoodThings, "All Good Things . . ."),
  (ownTheDay, "Own the Day"),
  (hughFirstOfMany, "Hugh, First of Many"),
  (voxChildOfTheCollective, "Võx, Child of the Collective"),
  (flareOfFortitude, "Flare of Fortitude"),
  (mogisGodOfSlaughter, "Mogis, God of Slaughter"),
  (rikuOfManyPaths, "Riku of Many Paths"),
  (senTriplets, "Sen Triplets"),
  (talonGatesOfMadara, "Talon Gates of Madara"),
  (dragonsSmile, "Dragon's Smile"),
  (eldaConjurerOfSpectacle, "Elda, Conjurer of Spectacle"),
  (itazuraLingeringWick, "Itazura, Lingering Wick"),
  (jeweledAmulet, "Jeweled Amulet"),
  (missHighwater, "Miss Highwater"),
  (seleniaTheCursedHeart, "Selenia, the Cursed Heart"),
  (yumeChroniclerOfValor, "Yume, Chronicler of Valor"),
  (rubyCollector, "Ruby Collector"),
  (emeraldCollector, "Emerald Collector"),
  (oracleOfTheAlpha, "Oracle of the Alpha"),
  (pearlCollector, "Pearl Collector"),
  (perforatorCrocodile, "Perforator Crocodile"),
  (overcooked, "Overcooked"),
  (sapphireCollector, "Sapphire Collector"),
  (jetCollector, "Jet Collector"),
  (euruAcornScrounger, "Euru, Acorn Scrounger"),
  (lordOfAtlantis, "Lord of Atlantis"),
  (manaCrypt, "Mana Crypt"),
  (showAndTell, "Show and Tell"),
  (expressiveIteration, "Expressive Iteration"),
  (underworldBreach, "Underworld Breach"),
  (expropriate, "Expropriate"),
  (maddeningHex, "Maddening Hex"),
  (sphinxsTutelage, "Sphinx's Tutelage"),
  (sylvanLibrary, "Sylvan Library"),
  (codieVociferousCodex, "Codie, Vociferous Codex"),
  (libraryOfLeng, "Library of Leng"),
  (necrodominance, "Necrodominance"),
  (rootMaze, "Root Maze"),
  (fleshDuplicate, "Flesh Duplicate"),
  (animateDead, "Animate Dead"),
  (doomsday, "Doomsday"),
  (garthOneEye, "Garth One-Eye"),
  (obekaBruteChronologist, "Obeka, Brute Chronologist"),
  (raffineSchemingSeer, "Raffine, Scheming Seer"),
  (clownCar, "Clown Car"),
  (panopticMirror, "Panoptic Mirror"),
  (fireball, "Fireball"),
  (chromaticOrrery, "Chromatic Orrery"),
  (darksteelMonolith, "Darksteel Monolith"),
  (laboratoryManiac, "Laboratory Maniac"),
  (wheelOfMisfortune, "Wheel of Misfortune"),
  (impsMischief, "Imp's Mischief"),
  (invigorate, "Invigorate"),
  (amazingSpiderMan, "Amazing Spider-Man"),
  (granGran, "Gran-Gran"),
  (superShredder, "Super Shredder"),
  (beholdTheSinisterSix, "Behold the Sinister Six!"),
  (dayOfBlackSun, "Day of Black Sun"),
  (jJonahJameson, "J. Jonah Jameson"),
  (kataraTheFearless, "Katara, the Fearless"),
  (spicyOatmealPizza, "Spicy Oatmeal Pizza"),
  (unluckyCabbageMerchant, "Unlucky Cabbage Merchant"),
  (courierOfComestibles, "Courier of Comestibles"),
  (sokkaBoldBoomeranger, "Sokka, Bold Boomeranger"),
  (moleculeMan, "Molecule Man"),
  (galactusDevourerOfWorlds, "Galactus, Devourer of Worlds"),
  (councilOfReeds, "Council of Reeds"),
  (sparkDouble, "Spark Double"),
  (heroicSacrifice, "Heroic Sacrifice"),
  (reedRichardsSmartestMan, "Reed Richards, Smartest Man"),
  (hyperionSupremeHero, "Hyperion, Supreme Hero"),
  (typhoidMaryFractured, "Typhoid Mary, Fractured"),
  (powerPack, "Power Pack"),
  (hulksThunderclap, "Hulk's Thunderclap"),
  (tragicArrogance, "Tragic Arrogance"),
  (progenitorsIcon, "Progenitor's Icon"),
  (damoclesBaseSwordOfKang, "Damocles Base, Sword of Kang"),
  (triSentinelActOfVengeance, "Tri-Sentinel, Act of Vengeance"),
  (blackPantherWakandanKing, "Black Panther, Wakandan King")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := irohGrandLotus; c.name == "Iroh, Grand Lotus" && c.keywords.any (fun | .counted .firebending 2 => true | _ => false) && c.modellingError?.isNone) &&
  (let c := collectiveEffort; c.name == "Collective Effort" && c.keywords.any (fun | .escalate _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := finalShowdown; c.name == "Final Showdown" && c.hasSimpleKeyword (.mechanic .spree) && c.modellingError?.isNone) &&
  (let c := ravenousTyrannosaurus; c.name == "Ravenous Tyrannosaurus" && c.keywords.any (fun | .counted .devour 3 => true | _ => false) && c.modellingError?.isNone) &&
  (let c := savageBeating; c.name == "Savage Beating" && c.keywords.any (fun | .entwine _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := skithiryxTheBlightDragon; c.name == "Skithiryx, the Blight Dragon" && c.hasSimpleKeyword (.mechanic .infect) && c.modellingError?.isNone) &&
  (let c := threeStepsAhead; c.name == "Three Steps Ahead" && c.hasSimpleKeyword (.mechanic .spree) && c.modellingError?.isNone) &&
  (let c := restorationSeminar; c.name == "Restoration Seminar" && c.hasSimpleKeyword (.mechanic .paradigm) && c.modellingError?.isNone) &&
  (let c := pensiveProfessor; c.name == "Pensive Professor" && c.hasSimpleKeyword (.mechanic .increment) && c.modellingError?.isNone) &&
  (let c := eliteInterceptor; c.name == "Elite Interceptor" && c.entersPrepared && c.prepareFace.any (fun a => a.name == "Rejoinder") && c.modellingError?.isNone) &&
  (let c := quandrixTheProof; c.name == "Quandrix, the Proof" && c.hasSimpleKeyword .cascade && c.modellingError?.isNone) &&
  (let c := improvisationCapstone; c.name == "Improvisation Capstone" && c.hasSimpleKeyword (.mechanic .paradigm) && c.modellingError?.isNone) &&
  (let c := advancedReconstruction; c.name == "Advanced Reconstruction" && c.hasSubtype .class && c.modellingError?.isNone) &&
  (let c := defacingDuskmage; c.name == "Defacing Duskmage" && c.prepareFace.any (fun a => a.name == "Vandal's Edit") && c.modellingError?.isNone) &&
  (let c := angelsGrace; c.name == "Angel's Grace" && c.hasSimpleKeyword .splitSecond && c.modellingError?.isNone) &&
  (let c := livingEnd; c.name == "Living End" && c.manaCost == ManaCost.empty && c.colors == ColorSet.singleton .black && c.modellingError?.isNone) &&
  (let c := returnTheFavor; c.name == "Return the Favor" && c.hasSimpleKeyword (.mechanic .spree) && c.modellingError?.isNone) &&
  (let c := coolButRude; c.name == "Cool but Rude" && c.hasSubtype .class && c.modellingError?.isNone) &&
  (let c := doesMachines; c.name == "Does Machines" && c.hasSubtype .class && c.modellingError?.isNone) &&
  (let c := karaiFutureOfTheFoot; c.name == "Karai, Future of the Foot" && c.sneakCost.isSome && c.modellingError?.isNone) &&
  (let c := ninjaTeen; c.name == "Ninja Teen" && c.hasSubtype .class && c.modellingError?.isNone) &&
  (let c := theCloningOfShredder; c.name == "The Cloning of Shredder" && c.hasSubtype .saga && c.modellingError?.isNone) &&
  (let c := turtleVan; c.name == "Turtle Van" && c.hasSubtype .vehicle && c.modellingError?.isNone) &&
  (let c := aprilOneilLiveOnTheScene; c.name == "April O'Neil, Live on the Scene" && c.keywords.contains (.partnerLabel "Character select") && c.modellingError?.isNone) &&
  (let c := bebopSkullAndCrossbones; c.name == "Bebop, Skull & Crossbones" && c.keywords.contains (.partnerWith "Rocksteady, Mutant Marauder") && c.modellingError?.isNone)

#guard #[
  (captainAmericaFirstAvenger, "Captain America, First Avenger"),
  (comeuppance, "Comeuppance"),
  (dauthiVoidwalker, "Dauthi Voidwalker"),
  (ironManTitanOfInnovation, "Iron Man, Titan of Innovation"),
  (monstrousRage, "Monstrous Rage"),
  (mysticConfluence, "Mystic Confluence"),
  (nineLives, "Nine Lives"),
  (oppositionAgent, "Opposition Agent"),
  (sawInHalf, "Saw in Half"),
  (stormForceOfNature, "Storm, Force of Nature"),
  (wolverineBestThereIs, "Wolverine, Best There Is"),
  (theDawningArchaic, "The Dawning Archaic"),
  (silverquillTheDisputant, "Silverquill, the Disputant"),
  (prismariTheInspiration, "Prismari, the Inspiration"),
  (loreholdTheHistorian, "Lorehold, the Historian"),
  (witherbloomTheBalancer, "Witherbloom, the Balancer"),
  (choreographedSparks, "Choreographed Sparks"),
  (impracticalJoke, "Impractical Joke"),
  (petrifiedHamlet, "Petrified Hamlet"),
  (ralZarekGuestLecturer, "Ral Zarek, Guest Lecturer"),
  (poxPlague, "Pox Plague"),
  (wildgrowthArchaic, "Wildgrowth Archaic"),
  (greatHallOfTheBiblioplex, "Great Hall of the Biblioplex"),
  (abstractPerformance, "Abstract Performance"),
  (angelOfIndemnity, "Angel of Indemnity"),
  (eidolonOfCountlessBattles, "Eidolon of Countless Battles"),
  (eldraziConscription, "Eldrazi Conscription"),
  (guardianScalelord, "Guardian Scalelord"),
  (fatefulTempest, "Fateful Tempest"),
  (danceWithCalamity, "Dance with Calamity"),
  (darksteelMutation, "Darksteel Mutation"),
  (flickeringWard, "Flickering Ward"),
  (inkshield, "Inkshield"),
  (serraParagon, "Serra Paragon"),
  (shadrixSilverquill, "Shadrix Silverquill"),
  (veyranVoiceOfDuality, "Veyran, Voice of Duality"),
  (unboundFlourishing, "Unbound Flourishing"),
  (mirrorwingDragon, "Mirrorwing Dragon"),
  (adNauseam, "Ad Nauseam"),
  (akromasWill, "Akroma's Will"),
  (berserk, "Berserk"),
  (bringToLight, "Bring to Light"),
  (brotherhoodsEnd, "Brotherhood's End"),
  (burstLightning, "Burst Lightning"),
  (crackleWithPower, "Crackle with Power"),
  (deflectingPalm, "Deflecting Palm"),
  (glimpseOfNature, "Glimpse of Nature"),
  (royalTreatment, "Royal Treatment"),
  (smallpox, "Smallpox"),
  (stargaze, "Stargaze"),
  (veilOfSummer, "Veil of Summer"),
  (windsOfAbandon, "Winds of Abandon"),
  (brillianceUnleashed, "Brilliance Unleashed"),
  (kitsuneDragonsDaughter, "Kitsune, Dragon's Daughter"),
  (koyaDeathFromAbove, "Koya, Death from Above"),
  (krangAndShredder, "Krang & Shredder"),
  (krangMasterMind, "Krang, Master Mind"),
  (leonardoSewerSamurai, "Leonardo, Sewer Samurai"),
  (madameNullPowerBroker, "Madame Null, Power Broker"),
  (michelangeloImproviser, "Michelangelo, Improviser"),
  (mikeyAndDonPartyPlanners, "Mikey & Don, Party Planners"),
  (mondoGecko, "Mondo Gecko"),
  (oldHobAlleycatBlues, "Old Hob, Alleycat Blues"),
  (raphAndLeoSiblingRivals, "Raph & Leo, Sibling Rivals"),
  (raphaelNinjaDestroyer, "Raphael, Ninja Destroyer"),
  (ratKingVerminister, "Rat King, Verminister"),
  (retroMutation, "Retro-Mutation"),
  (sharkShredderKillerClone, "Shark Shredder, Killer Clone"),
  (theNeutrinos, "The Neutrinos"),
  (turtlesForever, "Turtles Forever"),
  (turtlesInTime, "Turtles in Time"),
  (bigMotherMouser, "Big Mother Mouser"),
  (caseyAndRaphHotheads, "Casey & Raph, Hotheads"),
  (coinOfMastery, "Coin of Mastery"),
  (commandersPlate, "Commander's Plate"),
  (donnieAndAprilAdorkableDuo, "Donnie & April, Adorkable Duo"),
  (explodingBarrel, "Exploding Barrel"),
  (foodChain, "Food Chain"),
  (footChopper, "Foot Chopper"),
  (gameOver, "Game Over")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := donatelloTheBrains; c.name == "Donatello, the Brains" && c.keywords.contains (.partnerLabel "Character select") && c.modellingError?.isNone) &&
  (let c := doubleJumpFlyingKick; c.name == "Double Jump" && c.combinedName == "Double Jump // Flying Kick" && c.splitFace.isSome && c.hasSimpleKeyword (.mechanic .fuse) && c.manaValue == 4 && c.modellingError?.isNone) &&
  (let c := leonardoTheBalance; c.name == "Leonardo, the Balance" && c.keywords.contains (.partnerLabel "Character select") && c.modellingError?.isNone) &&
  (let c := michelangeloTheHeart; c.name == "Michelangelo, the Heart" && c.keywords.contains (.partnerLabel "Character select") && c.modellingError?.isNone) &&
  (let c := raphaelTheMuscle; c.name == "Raphael, the Muscle" && c.keywords.contains (.partnerLabel "Character select") && c.modellingError?.isNone) &&
  (let c := rocksteadyMutantMarauder; c.name == "Rocksteady, Mutant Marauder" && c.keywords.contains (.partnerWith "Bebop, Skull & Crossbones") && c.modellingError?.isNone) &&
  (let c := splinterTheMentor; c.name == "Splinter, the Mentor" && c.keywords.contains (.partnerLabel "Character select") && c.modellingError?.isNone) &&
  (let c := arcboundRavager; c.name == "Arcbound Ravager" && c.keywords.contains (.counted .modular 1) && c.modellingError?.isNone) &&
  (let c := cytoplastManipulator; c.name == "Cytoplast Manipulator" && c.keywords.contains (.counted .graft 2) && c.modellingError?.isNone) &&
  (let c := ashlingRekindled; c.name == "Ashling, Rekindled" && c.otherFace.any (fun b => b.name == "Ashling, Rimebound") && c.modellingError?.isNone) &&
  (let c := okoLorwynLiege; c.name == "Oko, Lorwyn Liege" && c.otherFace.any (fun b => b.name == "Oko, Shadowmoor Scion") && c.modellingError?.isNone) &&
  (let c := eirduCarrierOfDawn; c.name == "Eirdu, Carrier of Dawn" && c.otherFace.any (fun b => b.name == "Isilu, Carrier of Twilight") && c.modellingError?.isNone) &&
  (let c := grubStoriedMatriarch; c.name == "Grub, Storied Matriarch" && c.otherFace.any (fun b => b.name == "Grub, Notorious Auntie") && c.modellingError?.isNone) &&
  (let c := spinerockTyrant; c.name == "Spinerock Tyrant" && c.hasSimpleKeyword (.mechanic .wither) && c.modellingError?.isNone) &&
  (let c := catharsis; c.name == "Catharsis" && c.keywords.any (fun | .evoke _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := hauntingVoyage; c.name == "Haunting Voyage" && c.keywords.any (fun | .foretell _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := jeganthaTheWellspring; c.name == "Jegantha, the Wellspring" && c.keywords.any (fun | .companion .noDuplicateManaSymbols => true | _ => false) && c.modellingError?.isNone) &&
  (let c := vraskaBetrayalsSting; c.name == "Vraska, Betrayal's Sting" && c.hasSimpleKeyword (.mechanic .compleated) && c.modellingError?.isNone) &&
  (let c := avatarAang; c.name == "Avatar Aang" && c.otherFace.any (fun b => b.name == "Aang, Master of Elements") && c.keywords.any (fun | .counted .firebending 2 => true | _ => false) && c.modellingError?.isNone) &&
  (let c := aangSwiftSavior; c.name == "Aang, Swift Savior" && c.otherFace.any (fun b => b.name == "Aang and La, Ocean's Fury") && c.modellingError?.isNone) &&
  (let c := aangAtTheCrossroads; c.name == "Aang, at the Crossroads" && c.otherFace.any (fun b => b.name == "Aang, Destined Savior") && c.modellingError?.isNone) &&
  (let c := theLegendOfYangchen; c.name == "The Legend of Yangchen" && c.otherFace.any (fun b => b.name == "Avatar Yangchen") && c.modellingError?.isNone) &&
  (let c := theRiseOfSozin; c.name == "The Rise of Sozin" && c.otherFace.any (fun b => b.name == "Fire Lord Sozin" && b.colorIndicator == some (ColorSet.singleton .black)) && c.modellingError?.isNone) &&
  (let c := mysticRemora; c.name == "Mystic Remora" && c.keywords.any (fun | .cumulativeUpkeep _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := irohDragonOfTheWest; c.name == "Iroh, Dragon of the West" && c.hasSimpleKeyword (.mechanic .mentor) && c.modellingError?.isNone)

#guard #[
  (heroesInAHalfShell, "Heroes in a Half Shell"),
  (highScore, "High Score"),
  (irmaPartTimeMutant, "Irma, Part-Time Mutant"),
  (krangTheAllPowerful, "Krang, the All-Powerful"),
  (mikeyAndMonaMutantSitters, "Mikey & Mona, Mutant Sitters"),
  (shellshock, "Shellshock"),
  (shredderShadowMaster, "Shredder, Shadow Master"),
  (specialMove, "Special Move"),
  (splinterAndLeoFatherAndSon, "Splinter & Leo, Father & Son"),
  (swordOfHearthAndHome, "Sword of Hearth and Home"),
  (togetherForever, "Together Forever"),
  (turtleTracks, "Turtle Tracks"),
  (vigor, "Vigor"),
  (allWillBeOne, "All Will Be One"),
  (ashcoatOfTheShadowSwarm, "Ashcoat of the Shadow Swarm"),
  (conquerorsFlail, "Conqueror's Flail"),
  (doublingSeason, "Doubling Season"),
  (plagueOfVermin, "Plague of Vermin"),
  (rhythmOfTheWild, "Rhythm of the Wild"),
  (shadowspear, "Shadowspear"),
  (silvercladFerocidons, "Silverclad Ferocidons"),
  (swordOfSinewAndSteel, "Sword of Sinew and Steel"),
  (teleportationCircle, "Teleportation Circle"),
  (troubleInPairs, "Trouble in Pairs"),
  (umezawasJitte, "Umezawa's Jitte"),
  (undercitySewers, "Undercity Sewers"),
  (wavesOfAggression, "Waves of Aggression"),
  (celestialReunion, "Celestial Reunion"),
  (pyrrhicStrike, "Pyrrhic Strike"),
  (dawnhandDissident, "Dawnhand Dissident"),
  (goliathDaydreamer, "Goliath Daydreamer"),
  (maralenFaeAscendant, "Maralen, Fae Ascendant"),
  (kindleTheInnerFlame, "Kindle the Inner Flame"),
  (raidingSchemes, "Raiding Schemes"),
  (mornsongAria, "Mornsong Aria"),
  (glenElendrasAnswer, "Glen Elendra's Answer"),
  (mutableExplorer, "Mutable Explorer"),
  (ashlingTheLimitless, "Ashling, the Limitless"),
  (ferraforYoungYew, "Ferrafor, Young Yew"),
  (hoardersGreed, "Hoarder's Greed"),
  (muldrothaTheGravetide, "Muldrotha, the Gravetide"),
  (nestingGrounds, "Nesting Grounds"),
  (oftNabbedGoat, "Oft-Nabbed Goat"),
  (selvalaHeartOfTheWilds, "Selvala, Heart of the Wilds"),
  (treeOfPerdition, "Tree of Perdition"),
  (hamaTheBloodbender, "Hama, the Bloodbender"),
  (ozaiThePhoenixKing, "Ozai, the Phoenix King"),
  (theUnagiOfKyoshiIsland, "The Unagi of Kyoshi Island"),
  (secretOfBloodbending, "Secret of Bloodbending"),
  (kohTheFaceStealer, "Koh, the Face Stealer"),
  (redirectLightning, "Redirect Lightning"),
  (wanShiTongLibrarian, "Wan Shi Tong, Librarian"),
  (trainingGrounds, "Training Grounds"),
  (diaochanArtfulBeauty, "Diaochan, Artful Beauty"),
  (emptyCityRuse, "Empty City Ruse"),
  (tauntingChallenge, "Taunting Challenge"),
  (tectonicSplit, "Tectonic Split"),
  (sakashimaOfAThousandFaces, "Sakashima of a Thousand Faces"),
  (komaCosmosSerpent, "Koma, Cosmos Serpent"),
  (darkDeal, "Dark Deal"),
  (fireLordOzai, "Fire Lord Ozai"),
  (princessYue, "Princess Yue"),
  (wanShiTongAllKnowing, "Wan Shi Tong, All-Knowing"),
  (animalAttendant, "Animal Attendant"),
  (bisonWhistle, "Bison Whistle"),
  (descendantsPath, "Descendants' Path"),
  (recklessBlaze, "Reckless Blaze"),
  (darkDepths, "Dark Depths"),
  (sokkaSwordmaster, "Sokka, Swordmaster"),
  (arachnePsionicWeaver, "Arachne, Psionic Weaver"),
  (doctorOctopusMasterPlanner, "Doctor Octopus, Master Planner"),
  (electroAssaultingBattery, "Electro, Assaulting Battery"),
  (gwenomRemorseless, "Gwenom, Remorseless"),
  (interdimensionalWebWatch, "Interdimensional Web Watch"),
  (ironSpiderStarkUpgrade, "Iron Spider, Stark Upgrade"),
  (kravenTheHunter, "Kraven the Hunter"),
  (maximumCarnage, "Maximum Carnage"),
  (misterNegative, "Mister Negative"),
  (multiversalPassage, "Multiversal Passage"),
  (mysterioMasterOfIllusion, "Mysterio, Master of Illusion")
].all (fun (c, n) => spotOk c n)

#guard #[
  (oscorpIndustries, "Oscorp Industries"),
  (parkerLuck, "Parker Luck"),
  (peterParkersCamera, "Peter Parker's Camera"),
  (scarletSpiderBenReilly, "Scarlet Spider, Ben Reilly"),
  (shadowOfTheGoblin, "Shadow of the Goblin"),
  (spiderMan2099, "Spider-Man 2099"),
  (spiderPunk, "Spider-Punk"),
  (spiderSlayerHatredHoned, "Spider-Slayer, Hatred Honed"),
  (spinneretAndSpiderling, "Spinneret and Spiderling"),
  (superiorSpiderMan, "Superior Spider-Man"),
  (symbioteSpiderMan, "Symbiote Spider-Man"),
  (theSpotLivingPortal, "The Spot, Living Portal"),
  (withGreatPower, "With Great Power . . ."),
  (amazingAlliance, "Amazing Alliance"),
  (docOckEvilInventor, "Doc Ock, Evil Inventor"),
  (doubleTrouble, "Double Trouble"),
  (ghostSpiderGwenStacy, "Ghost-Spider, Gwen Stacy"),
  (graspingTentacles, "Grasping Tentacles"),
  (prowlerMisguidedMentor, "Prowler, Misguided Mentor"),
  (pumpkinBombs, "Pumpkin Bombs"),
  (sensationalSpiderMan, "Sensational Spider-Man"),
  (spiderManMilesMorales, "Spider-Man, Miles Morales"),
  (theMaryJanes, "The Mary Janes"),
  (venomDeadlyDevourer, "Venom, Deadly Devourer"),
  (venomEddieBrock, "Venom, Eddie Brock"),
  (ademiOfTheSilkchutes, "Ademi of the Silkchutes"),
  (yeraAndOskiWeaverAndGuide, "Yera and Oski, Weaver and Guide"),
  (neachPinnaclePariah, "Neach, Pinnacle Pariah"),
  (bayoIrritableInstructor, "Bayo, Irritable Instructor"),
  (egrixTheBileBulwark, "Egrix the Bile Bulwark"),
  (realityFulcrum, "Reality Fulcrum"),
  (lavabrinkRepelsTheMagmaloth, "Lavabrink Repels the Magmaloth"),
  (surrisSilkTechVanguard, "Surris, Silk-Tech Vanguard"),
  (theWatcherOnTheRoad, "The Watcher on the Road"),
  (exclusiveNightclub, "Exclusive Nightclub"),
  (phenomenaRecorder, "Phenomena Recorder"),
  (borysTheSpiderRider, "Borys, the Spider Rider"),
  (krazaTheSwarmAsOne, "Kraza, the Swarm as One"),
  (riznaTheSpiderCrowned, "Rizna, the Spider-Crowned"),
  (kavaeroMindBitten, "Kavaero, Mind-Bitten"),
  (qoneusHorizonSplicer, "Qoneus, Horizon Splicer"),
  (darvalWhoseWebProtects, "Darval, Whose Web Protects"),
  (arachnomania, "Arachnomania"),
  (theClutterCluster, "The Clutter Cluster"),
  (belionTheParched, "Belion, the Parched"),
  (olxMouthToManyEyes, "Olx, Mouth to Many Eyes"),
  (theScouringStormsoul, "The Scouring Stormsoul"),
  (perfectedPastry, "Perfected Pastry"),
  (alibouAncientWitness, "Alibou, Ancient Witness"),
  (leylineBinding, "Leyline Binding"),
  (mindbreakTrap, "Mindbreak Trap"),
  (parallelLives, "Parallel Lives"),
  (riteOfReplication, "Rite of Replication"),
  (silkguard, "Silkguard"),
  (frenziedBaloth, "Frenzied Baloth"),
  (tapestryWarden, "Tapestry Warden"),
  (theDominionBracelet, "The Dominion Bracelet"),
  (closeEncounter, "Close Encounter"),
  (lightstallInquisitor, "Lightstall Inquisitor"),
  (kavLandseeker, "Kav Landseeker"),
  (singularityRupture, "Singularity Rupture"),
  (secludedStarforge, "Secluded Starforge"),
  (possibilityTechnician, "Possibility Technician"),
  (weftwalking, "Weftwalking"),
  (sotheraTheSupervoid, "Sothera, the Supervoid"),
  (tannukSteadfastSecond, "Tannuk, Steadfast Second"),
  (moonlitMeditation, "Moonlit Meditation"),
  (xuIfitOsteoharmonist, "Xu-Ifit, Osteoharmonist"),
  (cryoshatter, "Cryoshatter"),
  (moraugFuryOfAkoum, "Moraug, Fury of Akoum"),
  (patrollingPeacemaker, "Patrolling Peacemaker"),
  (solarArray, "Solar Array"),
  (luxArtillery, "Lux Artillery"),
  (tekuthalInquiryDominus, "Tekuthal, Inquiry Dominus"),
  (planetaryAnnihilation, "Planetary Annihilation"),
  (eumidianWastewaker, "Eumidian Wastewaker"),
  (braidsArisenNightmare, "Braids, Arisen Nightmare"),
  (evendoBrushrazer, "Evendo Brushrazer"),
  (myriadLandscape, "Myriad Landscape"),
  (resourcefulDefense, "Resourceful Defense")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := eddieBrock; c.name == "Eddie Brock" && c.otherFace.any (fun b => b.name == "Venom, Lethal Protector") && c.modellingError?.isNone) &&
  (let c := gwenStacy; c.name == "Gwen Stacy" && c.otherFace.any (fun b => b.name == "Ghost-Spider") && c.modellingError?.isNone) &&
  (let c := milesMorales; c.name == "Miles Morales" && c.otherFace.any (fun b => b.name == "Ultimate Spider-Man") && c.modellingError?.isNone) &&
  (let c := normanOsborn; c.name == "Norman Osborn" && c.otherFace.any (fun b => b.name == "Green Goblin") && c.modellingError?.isNone) &&
  (let c := viggoEnforcerOfIgsCrossing; c.name == "Viggo, Enforcer of Ig's Crossing" && c.otherFace.any (fun b => b.name == "Viggo, End of Ig's Crossing") && c.modellingError?.isNone) &&
  (let c := niaSkysailStoryteller; c.name == "Nia, Skysail Storyteller" && c.otherFace.any (fun b => b.name == "Nia, Fabled Skyclimber") && c.modellingError?.isNone) &&
  (let c := gobenGeneSpliceSavant; c.name == "Goben, Gene-Splice Savant" && c.otherFace.any (fun b => b.name == "Fleem, Goben's Creation") && c.modellingError?.isNone) &&
  (let c := theTerminusOfReturn; c.name == "The Terminus of Return" && c.hasSubtype .terminus && c.modellingError?.isNone) &&
  (let c := crenUndercityDreamer; c.name == "Cren, Undercity Dreamer" && c.otherFace.any (fun b => b.name == "Cren of the Spider Brood") && c.modellingError?.isNone) &&
  (let c := surrisSpidersilkInnovator; c.name == "Surris, Spidersilk Innovator" && c.otherFace.any (fun b => b.name == "Surris, Silk-Tech Vanguard") && c.modellingError?.isNone) &&
  (let c := adagiaWindsweptBastion; c.name == "Adagia, Windswept Bastion" && c.hasSubtype .planet && c.hasSimpleKeyword .station && c.modellingError?.isNone) &&
  (let c := dawnsireSunstarDreadnought; c.name == "Dawnsire, Sunstar Dreadnought" && c.hasSubtype .spacecraft && c.hasSimpleKeyword .station && c.modellingError?.isNone) &&
  (let c := quantumRiddler; c.name == "Quantum Riddler" && c.keywords.any (fun | .warp _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := timelineCuller; c.name == "Timeline Culler" && c.keywords.any (fun | .warp _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := famishedWorldsire; c.name == "Famished Worldsire" && c.keywords.any (fun | .counted .devourLand 3 => true | _ => false) && c.modellingError?.isNone) &&
  (let c := explorationBroodship; c.name == "Exploration Broodship" && c.hasSubtype .spacecraft && c.hasSimpleKeyword .station && c.modellingError?.isNone) &&
  (let c := inspiritFlagshipVessel; c.name == "Inspirit, Flagship Vessel" && c.hasSubtype .spacecraft && c.hasSimpleKeyword .station && c.modellingError?.isNone) &&
  (let c := hearthhullTheWorldseed; c.name == "Hearthhull, the Worldseed" && c.hasSubtype .spacecraft && c.hasSimpleKeyword .station && c.modellingError?.isNone) &&
  (let c := wastes; c.name == "Wastes" && c.hasSupertype .basic && c.isLand && c.subtypes.isEmpty && c.modellingError?.isNone) &&
  (let c := echoingDeeps; c.name == "Echoing Deeps" && c.hasSubtype .cave && c.modellingError?.isNone) &&
  (let c := endlessSands; c.name == "Endless Sands" && c.hasSubtype .desert && c.modellingError?.isNone) &&
  (let c := gemstoneCaverns; c.name == "Gemstone Caverns" && c.hasSupertype .legendary && c.modellingError?.isNone) &&
  (let c := inventorsFair; c.name == "Inventors' Fair" && c.hasSupertype .legendary && c.modellingError?.isNone) &&
  (let c := powerDepot; c.name == "Power Depot" && c.isArtifact && c.isLand && c.modellingError?.isNone) &&
  (let c := sunkenCitadel; c.name == "Sunken Citadel" && c.hasSubtype .cave && c.modellingError?.isNone)

#guard #[
  (ripplesOfPotential, "Ripples of Potential"),
  (loamcrafterFaun, "Loamcrafter Faun"),
  (moxiteRefinery, "Moxite Refinery"),
  (szarelGenesisShepherd, "Szarel, Genesis Shepherd"),
  (kiloApogeeMind, "Kilo, Apogee Mind"),
  (ancientTomb, "Ancient Tomb"),
  (blastZone, "Blast Zone"),
  (blinkmothNexus, "Blinkmoth Nexus"),
  (creepingTarPit, "Creeping Tar Pit"),
  (eldraziTemple, "Eldrazi Temple"),
  (groveOfTheBurnwillows, "Grove of the Burnwillows"),
  (inkmothNexus, "Inkmoth Nexus"),
  (meteorCrater, "Meteor Crater"),
  (mirrorpool, "Mirrorpool"),
  (thespiansStage, "Thespian's Stage"),
  (wanderingFumarole, "Wandering Fumarole"),
  (absoluteVirtue, "Absolute Virtue"),
  (ancientAdamantoise, "Ancient Adamantoise"),
  (balthierAndFran, "Balthier and Fran"),
  (cloudMidgarMercenary, "Cloud, Midgar Mercenary"),
  (edgarKingOfFigaro, "Edgar, King of Figaro"),
  (fangFearlessLCie, "Fang, Fearless l'Cie"),
  (firionWildRoseWarrior, "Firion, Wild Rose Warrior"),
  (gogoMasterOfMimicry, "Gogo, Master of Mimicry"),
  (memoriesReturning, "Memories Returning"),
  (stolenUniform, "Stolen Uniform"),
  (theMasamune, "The Masamune"),
  (theWanderingMinstrel, "The Wandering Minstrel"),
  (tripleTriad, "Triple Triad"),
  (ultimaOriginOfOblivion, "Ultima, Origin of Oblivion"),
  (unexpectedRequest, "Unexpected Request"),
  (vanilleCheerfulLCie, "Vanille, Cheerful l'Cie"),
  (yshtolaRhul, "Y'shtola Rhul"),
  (zackFair, "Zack Fair"),
  (zodiarkUmbralGod, "Zodiark, Umbral God"),
  (cloudExSOLDIER, "Cloud, Ex-SOLDIER"),
  (terraHeraldOfHope, "Terra, Herald of Hope"),
  (tidusYunasGuardian, "Tidus, Yuna's Guardian"),
  (yshtolaNightsBlessed, "Y'shtola, Night's Blessed"),
  (blitzballStadium, "Blitzball Stadium"),
  (celesRuneKnight, "Celes, Rune Knight"),
  (coinOfFate, "Coin of Fate"),
  (edgarMasterMachinist, "Edgar, Master Machinist"),
  (flashPhotography, "Flash Photography"),
  (garlandRoyalKidnapper, "Garland, Royal Kidnapper"),
  (gattaAndLuzzu, "Gatta and Luzzu"),
  (gogoMysteriousMime, "Gogo, Mysterious Mime"),
  (judgmentOfAlexander, "Judgment of Alexander"),
  (kefkaDancingMad, "Kefka, Dancing Mad"),
  (lifestreamsBlessing, "Lifestream's Blessing"),
  (lockeTreasureHunter, "Locke, Treasure Hunter"),
  (mogMoogleWarrior, "Mog, Moogle Warrior"),
  (noctisHeirApparent, "Noctis, Heir Apparent"),
  (professorHojo, "Professor Hojo"),
  (rejoinTheFight, "Rejoin the Fight"),
  (ruinGrinder, "Ruin Grinder"),
  (scholarOfNewHorizons, "Scholar of New Horizons"),
  (sinUnendingCataclysm, "Sin, Unending Cataclysm"),
  (snort, "Snort"),
  (squallGunbladeDuelist, "Squall, Gunblade Duelist"),
  (stragoAndRelm, "Strago and Relm"),
  (tifaMartialArtist, "Tifa, Martial Artist"),
  (umaroRagingYeti, "Umaro, Raging Yeti"),
  (uriangerAugurelt, "Urianger Augurelt"),
  (yuffieMateriaHunter, "Yuffie, Materia Hunter"),
  (yunaGrandSummoner, "Yuna, Grand Summoner"),
  (adelineResplendentCathar, "Adeline, Resplendent Cathar"),
  (atraxaGrandUnifier, "Atraxa, Grand Unifier"),
  (bolassCitadel, "Bolas's Citadel"),
  (carpetOfFlowers, "Carpet of Flowers"),
  (dovinsVeto, "Dovin's Veto"),
  (fatalPush, "Fatal Push"),
  (gixYawgmothPraetor, "Gix, Yawgmoth Praetor"),
  (inallaArchmageRitualist, "Inalla, Archmage Ritualist"),
  (jodahTheUnifier, "Jodah, the Unifier"),
  (kinnanBonderProdigy, "Kinnan, Bonder Prodigy"),
  (krrikSonOfYawgmoth, "K'rrik, Son of Yawgmoth"),
  (mizzixsMastery, "Mizzix's Mastery"),
  (nyxbloomAncient, "Nyxbloom Ancient"),
  (rangerCaptainOfEos, "Ranger-Captain of Eos")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := esperOrigins; c.name == "Esper Origins" && c.isSorcery && c.otherFace.any (fun b => b.name == "Summon: Esper Maduin" && b.hasSubtype .saga && b.isCreature) && c.modellingError?.isNone) &&
  (let c := ishgardTheHolySee; c.name == "Ishgard, the Holy See" && c.isLand && c.adventure.any (fun a => a.name == "Faith & Grief") && c.modellingError?.isNone) &&
  (let c := kefkaCourtMage; c.name == "Kefka, Court Mage" && c.otherFace.any (fun b => b.name == "Kefka, Ruler of Ruin") && c.modellingError?.isNone) &&
  (let c := sephirothFabledSOLDIER; c.name == "Sephiroth, Fabled SOLDIER" && c.otherFace.any (fun b => b.name == "Sephiroth, One-Winged Angel") && c.modellingError?.isNone) &&
  (let c := sidequestCatchAFish; c.name == "Sidequest: Catch a Fish" && c.otherFace.any (fun b => b.name == "Cooking Campsite") && c.modellingError?.isNone) &&
  (let c := sidequestPlayBlitzball; c.name == "Sidequest: Play Blitzball" && c.otherFace.any (fun b => b.name == "World Champion, Celestial Weapon") && c.modellingError?.isNone) &&
  (let c := summonersGrimoire; c.name == "Summoner's Grimoire" && c.hasSimpleKeyword (.mechanic .jobSelect) && c.modellingError?.isNone) &&
  (let c := terraMagicalAdept; c.name == "Terra, Magical Adept" && c.otherFace.any (fun b => b.name == "Esper Terra" && b.hasSubtype .saga) && c.modellingError?.isNone) &&
  (let c := zenosYaeGalvus; c.name == "Zenos yae Galvus" && c.otherFace.any (fun b => b.name == "Shinryu, Transcendent Rival") && c.modellingError?.isNone) &&
  (let c := hildibrandManderville; c.name == "Hildibrand Manderville" && c.adventure.any (fun a => a.name == "Gentleman's Rise") && c.modellingError?.isNone) &&
  (let c := summonMagusSisters; c.name == "Summon: Magus Sisters" && c.hasSubtype .saga && c.modellingError?.isNone) &&
  (let c := lightUpTheStage; c.name == "Light Up the Stage" && c.keywords.any (fun | .spectacle _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := ragavanNimblePilferer; c.name == "Ragavan, Nimble Pilferer" && c.keywords.any (fun | .dash _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := yurikoTheTigersShadow; c.name == "Yuriko, the Tiger's Shadow" && c.keywords.any (fun | .commanderNinjutsu _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := avengerOfTheFallen; c.name == "Avenger of the Fallen" && c.keywords.any (fun | .mobilizeX _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := bloomvineRegent; c.name == "Bloomvine Regent" && c.omenFace.any (·.name == "Claim Territory") && c.modellingError?.isNone) &&
  (let c := channeledDragonfire; c.name == "Channeled Dragonfire" && c.keywords.any (fun | .harmonize _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := naturesRhythm; c.name == "Nature's Rhythm" && c.keywords.any (fun | .harmonize _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := voiceOfVictory; c.name == "Voice of Victory" && c.keywords.any (fun | .counted .mobilize 2 => true | _ => false) && c.modellingError?.isNone) &&
  (let c := zurgoThundersDecree; c.name == "Zurgo, Thunder's Decree" && c.keywords.any (fun | .counted .mobilize 2 => true | _ => false) && c.modellingError?.isNone) &&
  (let c := zurgoStormrender; c.name == "Zurgo Stormrender" && c.keywords.any (fun | .counted .mobilize 1 => true | _ => false) && c.modellingError?.isNone) &&
  (let c := timelessWitness; c.name == "Timeless Witness" && c.keywords.any (fun | .eternalize _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := theAetherspark; c.name == "The Aetherspark" && c.isArtifact && c.isPlaneswalker && c.hasSubtype .equipment && c.modellingError?.isNone) &&
  (let c := lifecraftEngine; c.name == "Lifecraft Engine" && c.hasSubtype .vehicle && c.modellingError?.isNone) &&
  (let c := vnwxtVerboseHost; c.name == "Vnwxt, Verbose Host" && c.keywords.contains .startYourEngines && c.modellingError?.isNone)

#guard #[
  (rhysticStudy, "Rhystic Study"),
  (strixhavenStadium, "Strixhaven Stadium"),
  (syrKonradTheGrim, "Syr Konrad, the Grim"),
  (teferiMageOfZhalfir, "Teferi, Mage of Zhalfir"),
  (tymnaTheWeaver, "Tymna the Weaver"),
  (urzaLordHighArtificer, "Urza, Lord High Artificer"),
  (varragothBloodskySire, "Varragoth, Bloodsky Sire"),
  (venserShaperSavant, "Venser, Shaper Savant"),
  (vialSmasherTheFierce, "Vial Smasher the Fierce"),
  (winotaJoinerOfForces, "Winota, Joiner of Forces"),
  (yawgmothThranPhysician, "Yawgmoth, Thran Physician"),
  (anafenzaUnyieldingLineage, "Anafenza, Unyielding Lineage"),
  (callTheSpiritDragons, "Call the Spirit Dragons"),
  (coriSteelCutter, "Cori-Steel Cutter"),
  (dragonbroodsRelic, "Dragonbroods' Relic"),
  (dragonfireBlade, "Dragonfire Blade"),
  (elspethStormSlayer, "Elspeth, Storm Slayer"),
  (embermouthSentinel, "Embermouth Sentinel"),
  (kotisTheFangkeeper, "Kotis, the Fangkeeper"),
  (lotuslightDancers, "Lotuslight Dancers"),
  (maelstromOfTheSpiritDragon, "Maelstrom of the Spirit Dragon"),
  (magmaticHellkite, "Magmatic Hellkite"),
  (moltenExhale, "Molten Exhale"),
  (narsetJeskaiWaymaster, "Narset, Jeskai Waymaster"),
  (newWayForward, "New Way Forward"),
  (songcrafterMage, "Songcrafter Mage"),
  (stalwartSuccessor, "Stalwart Successor"),
  (taigamMasterOpportunist, "Taigam, Master Opportunist"),
  (uginEyeOfTheStorms, "Ugin, Eye of the Storms"),
  (wardenOfTheGrove, "Warden of the Grove"),
  (betorAncestorsVoice, "Betor, Ancestor's Voice"),
  (elshaThreefoldMaster, "Elsha, Threefold Master"),
  (eshkiTemursRoar, "Eshki, Temur's Roar"),
  (felotharTheSteadfast, "Felothar the Steadfast"),
  (kotisSibsigChampion, "Kotis, Sibsig Champion"),
  (nerivCracklingVanguard, "Neriv, Crackling Vanguard"),
  (shikoAndNarsetUnified, "Shiko and Narset, Unified"),
  (tevalTheBalancedScale, "Teval, the Balanced Scale"),
  (ureniOfTheUnwritten, "Ureni of the Unwritten"),
  (curseOfOpulence, "Curse of Opulence"),
  (frontierSiege, "Frontier Siege"),
  (leylineTyrant, "Leyline Tyrant"),
  (lierDiscipleOfTheDrowned, "Lier, Disciple of the Drowned"),
  (myrBattlesphere, "Myr Battlesphere"),
  (necromanticSelection, "Necromantic Selection"),
  (reunionOfTheHouse, "Reunion of the House"),
  (stewardOfTheHarvest, "Steward of the Harvest"),
  (temptWithVengeance, "Tempt with Vengeance"),
  (territorialHellkite, "Territorial Hellkite"),
  (thalisseReverentMedium, "Thalisse, Reverent Medium"),
  (thundermaneDragon, "Thundermane Dragon"),
  (transcendentDragon, "Transcendent Dragon"),
  (voraciousBibliophile, "Voracious Bibliophile"),
  (wallOfRoots, "Wall of Roots"),
  (weatheredSentinels, "Weathered Sentinels"),
  (willOfTheJeskai, "Will of the Jeskai"),
  (ketramoseTheNewDawn, "Ketramose, the New Dawn"),
  (mimeoplasmReveredOne, "Mimeoplasm, Revered One"),
  (fullThrottle, "Full Throttle"),
  (sabSunenLuxaEmbodied, "Sab-Sunen, Luxa Embodied"),
  (curseclothWrappings, "Cursecloth Wrappings"),
  (monumentToEndurance, "Monument to Endurance"),
  (lootThePathfinder, "Loot, the Pathfinder"),
  (radiantLotus, "Radiant Lotus"),
  (basriTomorrowsChampion, "Basri, Tomorrow's Champion"),
  (elvishRefueler, "Elvish Refueler"),
  (pitAutomaton, "Pit Automaton"),
  (gontiNightMinister, "Gonti, Night Minister"),
  (interfaceAce, "Interface Ace"),
  (spikeshellHarrier, "Spikeshell Harrier"),
  (fearlessSwashbuckler, "Fearless Swashbuckler"),
  (coalstokeGearhulk, "Coalstoke Gearhulk"),
  (tuneUp, "Tune Up"),
  (quagFeast, "Quag Feast"),
  (riverchurnMonument, "Riverchurn Monument"),
  (guidelightPathmaker, "Guidelight Pathmaker"),
  (transitMage, "Transit Mage"),
  (bleachboneVerge, "Bleachbone Verge"),
  (aetherHub, "Aether Hub"),
  (aetherfluxConduit, "Aetherflux Conduit")
].all (fun (c, n) => spotOk c n)

#guard #[
  (aethericAmplifier, "Aetheric Amplifier"),
  (aetherworksMarvel, "Aetherworks Marvel"),
  (confiscationCoup, "Confiscation Coup"),
  (damn, "Damn"),
  (druidOfPurification, "Druid of Purification"),
  (duplicant, "Duplicant"),
  (godPharaohsGift, "God-Pharaoh's Gift"),
  (hashatonScarabsFist, "Hashaton, Scarab's Fist"),
  (maskwoodNexus, "Maskwood Nexus"),
  (nissaWorldsoulSpeaker, "Nissa, Worldsoul Speaker"),
  (peemaAetherSeer, "Peema Aether-Seer"),
  (piaNalaarChiefMechanic, "Pia Nalaar, Chief Mechanic"),
  (rampagingAetherhood, "Rampaging Aetherhood"),
  (saheeliRadiantCreator, "Saheeli, Radiant Creator"),
  (stridehangarAutomaton, "Stridehangar Automaton"),
  (temmetNaktamunsWill, "Temmet, Naktamun's Will"),
  (territorialAetherkite, "Territorial Aetherkite"),
  (theScarabGod, "The Scarab God"),
  (triplicateTitan, "Triplicate Titan"),
  (wizenedMentor, "Wizened Mentor"),
  (brunaTheFadingLight, "Bruna, the Fading Light"),
  (giselaTheBrokenBlade, "Gisela, the Broken Blade"),
  (edgarMarkov, "Edgar Markov"),
  (emrakulThePromisedEnd, "Emrakul, the Promised End"),
  (falkenrathGorger, "Falkenrath Gorger"),
  (grafRats, "Graf Rats"),
  (midnightScavengers, "Midnight Scavengers"),
  (hanweirBattlements, "Hanweir Battlements"),
  (hanweirGarrison, "Hanweir Garrison"),
  (lilianaOfTheVeil, "Liliana of the Veil"),
  (sigardaHostOfHerons, "Sigarda, Host of Herons"),
  (snapcasterMage, "Snapcaster Mage"),
  (triskaidekaphobia, "Triskaidekaphobia"),
  (vexingDevil, "Vexing Devil")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := farFortuneEndBoss; c.name == "Far Fortune, End Boss" && c.keywords.contains .startYourEngines && c.modellingError?.isNone) &&
  (let c := mendicantCoreGuidelight; c.name == "Mendicant Core, Guidelight" && c.keywords.contains .startYourEngines && c.modellingError?.isNone) &&
  (let c := duskDawn; c.name == "Dusk" && c.rightSplitCardDef?.isSome && (c.rightSplitCardDef?.any (fun r => r.name == "Dawn" && KeywordAbility.hasAftermath r.keywords)) && c.modellingError?.isNone) &&
  (let c := neverReturn; c.name == "Never" && c.rightSplitCardDef?.isSome && (c.rightSplitCardDef?.any (fun r => r.name == "Return" && KeywordAbility.hasAftermath r.keywords)) && c.modellingError?.isNone) &&
  (let c := vizierOfManyFaces; c.name == "Vizier of Many Faces" && c.keywords.any (fun | .embalm _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := archangelAvacyn; c.name == "Archangel Avacyn" && c.otherFace.any (·.name == "Avacyn, the Purifier") && c.modellingError?.isNone) &&
  (let c := arlinnKord; c.name == "Arlinn Kord" && c.otherFace.any (·.name == "Arlinn, Embraced by the Moon") && c.modellingError?.isNone) &&
  (let c := collectiveBrutality; c.name == "Collective Brutality" && c.keywords.any (fun | .escalate _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := deadeyeNavigator; c.name == "Deadeye Navigator" && c.hasSimpleKeyword (.mechanic .soulbond) && c.modellingError?.isNone) &&
  (let c := delverOfSecrets; c.name == "Delver of Secrets" && c.otherFace.any (·.name == "Insectile Aberration") && c.modellingError?.isNone) &&
  (let c := elderDeepFiend; c.name == "Elder Deep-Fiend" && c.keywords.any (fun | .emerge _ _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := fieryTemper; c.name == "Fiery Temper" && c.keywords.any (fun | .madness _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := garrukRelentless; c.name == "Garruk Relentless" && c.otherFace.any (·.name == "Garruk, the Veil-Cursed") && c.modellingError?.isNone) &&
  (let c := invasionOfInnistrad; c.name == "Invasion of Innistrad" && c.isBattle && c.hasSubtype .siege && c.defense == some 5 && c.otherFace.any (·.name == "Deluge of the Dead") && c.modellingError?.isNone) &&
  (let c := lunarchVeteran; c.name == "Lunarch Veteran" && c.keywords.any (fun | .disturb _ => true | _ => false) && c.otherFace.any (·.name == "Luminous Phantom") && c.modellingError?.isNone) &&
  (let c := overchargedAmalgam; c.name == "Overcharged Amalgam" && c.hasSimpleKeyword (.mechanic .exploit) && c.modellingError?.isNone) &&
  (let c := throughTheBreach; c.name == "Through the Breach" && c.keywords.any (fun | .splice sub _ => sub == .arcane | _ => false) && c.modellingError?.isNone) &&
  (let c := weddingAnnouncement; c.name == "Wedding Announcement" && c.otherFace.any (·.name == "Wedding Festivity") && c.modellingError?.isNone)

/-! ### Foundations Jumpstart (J25) spot checks -/

#guard #[
  (avernaTheChaosBloom, "Averna, the Chaos Bloom"),
  (undergrowthChampion, "Undergrowth Champion"),
  (obstinateBaloth, "Obstinate Baloth"),
  (remand, "Remand"),
  (frontlineHeroism, "Frontline Heroism"),
  (brimazKingOfOreskos, "Brimaz, King of Oreskos"),
  (moggFlunkies, "Mogg Flunkies"),
  (maraleafRider, "Maraleaf Rider"),
  (carnelianOrbOfDragonkind, "Carnelian Orb of Dragonkind"),
  (whirlwindDenial, "Whirlwind Denial"),
  (dragonWhelp, "Dragon Whelp"),
  (playWithFire, "Play with Fire"),
  (treasureKeeper, "Treasure Keeper"),
  (neerdivDeviousDiver, "Neerdiv, Devious Diver"),
  (godsend, "Godsend"),
  (brothersYamazaki, "Brothers Yamazaki"),
  (dragonsFire, "Dragon's Fire"),
  (suddenInsight, "Sudden Insight"),
  (padeemConsulOfInnovation, "Padeem, Consul of Innovation"),
  (plagonLordOfTheBeach, "Plagon, Lord of the Beach"),
  (zadaHedronGrinder, "Zada, Hedron Grinder"),
  (timeToFeed, "Time to Feed"),
  (basrisLieutenant, "Basri's Lieutenant"),
  (goblinRabblemaster, "Goblin Rabblemaster"),
  (isarethTheAwakener, "Isareth the Awakener"),
  (revTitheExtractor, "Rev, Tithe Extractor"),
  (bountyOfSkemfar, "Bounty of Skemfar")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := bloodBeckoning; c.name == "Blood Beckoning" && c.keywords.any (fun | .kicker _ => true | _ => false) && c.modellingError?.isNone)

/-! ### Magic: The Gathering Foundations (FDN) spot checks -/

#guard #[
  (abyssalHarvester, "Abyssal Harvester"),
  (bannerOfKinship, "Banner of Kinship"),
  (blasphemousEdict, "Blasphemous Edict"),
  (catCollector, "Cat Collector"),
  (chandraFlameshaper, "Chandra, Flameshaper"),
  (crystalBarricade, "Crystal Barricade"),
  (curatorOfDestinies, "Curator of Destinies"),
  (desecrationDemon, "Desecration Demon"),
  (drakusethMawOfFlames, "Drakuseth, Maw of Flames"),
  (dryadMilitant, "Dryad Militant"),
  (elendaSaintOfDusk, "Elenda, Saint of Dusk"),
  (etaliPrimalStorm, "Etali, Primal Storm"),
  (fishingPole, "Fishing Pole"),
  (fleetingFlight, "Fleeting Flight"),
  (fogBank, "Fog Bank"),
  (genesisWave, "Genesis Wave"),
  (gratuitousViolence, "Gratuitous Violence"),
  (harbingerOfTheTides, "Harbinger of the Tides"),
  (hidetsugusSecondRite, "Hidetsugu's Second Rite"),
  (hoardingDragon, "Hoarding Dragon"),
  (knightOfGrace, "Knight of Grace"),
  (knightOfMalice, "Knight of Malice"),
  (lilianaDreadhordeGeneral, "Liliana, Dreadhorde General"),
  (nineLivesFamiliar, "Nine-Lives Familiar"),
  (ovikaEnigmaGoliath, "Ovika, Enigma Goliath"),
  (perforatingArtist, "Perforating Artist"),
  (redcapGutterDweller, "Redcap Gutter-Dweller"),
  (sorcerousSpyglass, "Sorcerous Spyglass"),
  (soulShackledZombie, "Soul-Shackled Zombie"),
  (soulstoneSanctuary, "Soulstone Sanctuary"),
  (sphinxOfForgottenLore, "Sphinx of Forgotten Lore"),
  (thousandYearStorm, "Thousand-Year Storm"),
  (tinybonesBaubleBurglar, "Tinybones, Bauble Burglar"),
  (vizierOfTheMenagerie, "Vizier of the Menagerie")
].all (fun (c, n) => spotOk c n)

/-! ### Magic: The Gathering Foundations Commander (FDC) spot checks -/

#guard #[
  (allIsDust, "All Is Dust"),
  (angelicFieldMarshal, "Angelic Field Marshal"),
  (archangelOfTithes, "Archangel of Tithes"),
  (defyDeath, "Defy Death"),
  (dragonhawkFatesTempest, "Dragonhawk, Fate's Tempest"),
  (emeriaShepherd, "Emeria Shepherd"),
  (endlessAtlas, "Endless Atlas"),
  (ezurisPredation, "Ezuri's Predation"),
  (fallFromFavor, "Fall from Favor"),
  (goddricCloakedReveler, "Goddric, Cloaked Reveler"),
  (goreclawTerrorOfQalSisma, "Goreclaw, Terror of Qal Sisma"),
  (graazUnstoppableJuggernaut, "Graaz, Unstoppable Juggernaut"),
  (hitTheMotherLode, "Hit the Mother Lode"),
  (ichorWellspring, "Ichor Wellspring"),
  (kalitasTraitorOfGhet, "Kalitas, Traitor of Ghet"),
  (kenrithsTransformation, "Kenrith's Transformation"),
  (linvalaThePreserver, "Linvala, the Preserver"),
  (misleadingSignpost, "Misleading Signpost"),
  (monstrousOnslaught, "Monstrous Onslaught"),
  (outpostSiege, "Outpost Siege"),
  (oversoldCemetery, "Oversold Cemetery"),
  (pugnaciousHammerskull, "Pugnacious Hammerskull"),
  (ramThrough, "Ram Through"),
  (serraAvenger, "Serra Avenger"),
  (spinerockKnoll, "Spinerock Knoll"),
  (surrakAndGoreclaw, "Surrak and Goreclaw"),
  (tangleweaveArmor, "Tangleweave Armor"),
  (thickestInTheThicket, "Thickest in the Thicket"),
  (tyrantsFamiliar, "Tyrant's Familiar"),
  (whiptongueHydra, "Whiptongue Hydra"),
  (wojekInvestigator, "Wojek Investigator")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := consumedByGreed; c.name == "Consumed by Greed" && c.keywords.contains (.gift .card) && c.modellingError?.isNone) &&
  (let c := scrapshooter; c.name == "Scrapshooter" && c.keywords.contains (.gift .card) && c.modellingError?.isNone) &&
  (let c := theElderDragonWar; c.name == "The Elder Dragon War" && c.hasSimpleKeyword (.mechanic .readAhead) && c.modellingError?.isNone)

/-! ### Mystery Booster 2 (MB2) spot checks -/

#guard #[
  (karnTheGreatCreator, "Karn, the Great Creator"),
  (giverOfRunes, "Giver of Runes"),
  (spiritOfTheLabyrinth, "Spirit of the Labyrinth"),
  (narsetParterOfVeils, "Narset, Parter of Veils"),
  (urzasSaga, "Urza's Saga"),
  (finalFortune, "Final Fortune"),
  (chainLightning, "Chain Lightning"),
  (goblinCharbelcher, "Goblin Charbelcher"),
  (oathOfDruids, "Oath of Druids"),
  (limDulsVault, "Lim-Dûl's Vault"),
  (minscAndBooTimelessHeroes, "Minsc & Boo, Timeless Heroes"),
  (ruskoClockmaker, "Rusko, Clockmaker"),
  (tenaciousPup, "Tenacious Pup"),
  (indicate, "Indicate"),
  (kozilekCompleated, "Kozilek, Compleated"),
  (youCompleatMe, "You Compleat Me"),
  (cleaverBlow, "Cleaver Blow"),
  (boulderJockey, "Boulder Jockey"),
  (theHeronMoon, "The Heron Moon"),
  (wowzerTheAspirational, "Wowzer, the Aspirational"),
  (flankingLicid, "Flanking Licid"),
  (championOfTheHareish, "Champion of the Hareish"),
  (essenceOfAjani, "Essence of Ajani"),
  (deadRingers, "Dead Ringers"),
  (snowCoveredIsland, "Snow-Covered Island")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := pactOfNegation; c.name == "Pact of Negation" && c.colorIndicator == some { blue := true } && c.modellingError?.isNone) &&
  (let c := summonersPact; c.name == "Summoner's Pact" && c.colorIndicator == some { green := true } && c.modellingError?.isNone) &&
  (let c := dryadArbor; c.name == "Dryad Arbor" && c.colorIndicator == some { green := true } && c.modellingError?.isNone) &&
  (let c := koboldsOfKherKeep; c.name == "Kobolds of Kher Keep" && c.colorIndicator == some { red := true } && c.modellingError?.isNone) &&
  (let c := plainWalker; c.name == "Plain Walker" && c.hasSimpleKeyword (.playtest .planeswalkerwalk) && c.modellingError?.isNone)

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

/-! ### Duskmourn: House of Horror (DSK) spot checks -/

#guard #[
  (valgavothTerrorEater, "Valgavoth, Terror Eater"),
  (kaitoBaneOfNightmares, "Kaito, Bane of Nightmares"),
  (theMindskinner, "The Mindskinner"),
  (abhorrentOculus, "Abhorrent Oculus"),
  (screamingNemesis, "Screaming Nemesis"),
  (overlordOfTheHauntwoods, "Overlord of the Hauntwoods"),
  (enduringInnocence, "Enduring Innocence"),
  (marinaVendrell, "Marina Vendrell"),
  (nikoLightOfHope, "Niko, Light of Hope"),
  (doomsdayExcruciator, "Doomsday Excruciator"),
  (nowhereToRun, "Nowhere to Run"),
  (unableToScream, "Unable to Scream"),
  (hauntwoodsShrieker, "Hauntwoods Shrieker"),
  (paranormalAnalyst, "Paranormal Analyst"),
  (twitchingDoll, "Twitching Doll"),
  (unidentifiedHovership, "Unidentified Hovership"),
  (reluctantRoleModel, "Reluctant Role Model"),
  (ripSpawnHunter, "Rip, Spawn Hunter"),
  (trialOfAgony, "Trial of Agony"),
  (osseousSticktwister, "Osseous Sticktwister"),
  (inquisitiveGlimmer, "Inquisitive Glimmer"),
  (grievousWound, "Grievous Wound"),
  (marvinMurderousMimic, "Marvin, Murderous Mimic"),
  (fearOfMissingOut, "Fear of Missing Out"),
  (ghostVacuum, "Ghost Vacuum")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := dollmakersShopPorcelainGallery; c.name == "Dollmaker's Shop" && c.isRoomCard && c.splitFace.any (fun r => r.name == "Porcelain Gallery") && c.modellingError?.isNone) &&
  (let c := centralElevatorPromisingStairs; c.name == "Central Elevator" && c.isRoomCard && c.splitFace.any (fun r => r.name == "Promising Stairs") && c.modellingError?.isNone) &&
  (let c := roaringFurnaceSteamingSauna; c.name == "Roaring Furnace" && c.isRoomCard && c.splitFace.any (fun r => r.name == "Steaming Sauna") && c.modellingError?.isNone) &&
  (let c := walkInClosetForgottenCellar; c.name == "Walk-In Closet" && c.isRoomCard && c.splitFace.any (fun r => r.name == "Forgotten Cellar") && c.modellingError?.isNone) &&
  (let c := mirrorRoomFracturedRealm; c.name == "Mirror Room" && c.isRoomCard && c.splitFace.any (fun r => r.name == "Fractured Realm") && c.modellingError?.isNone)

/-! ### Duskmourn: House of Horror Commander (DSC) spot checks -/

#guard #[
  (aminatouVeilPiercer, "Aminatou, Veil Piercer"),
  (valgavothHarrowerOfSouls, "Valgavoth, Harrower of Souls"),
  (theLordOfPain, "The Lord of Pain"),
  (winterCynicalOpportunist, "Winter, Cynical Opportunist"),
  (zimoneMysteryUnraveler, "Zimone, Mystery Unraveler"),
  (rendmawCreakingNest, "Rendmaw, Creaking Nest"),
  (fearOfSleepParalysis, "Fear of Sleep Paralysis"),
  (yedoraGraveGardener, "Yedora, Grave Gardener"),
  (deathmistRaptor, "Deathmist Raptor"),
  (aminatousAugury, "Aminatou's Augury"),
  (arvinoxTheMindFlail, "Arvinox, the Mind Flail"),
  (rashmiEternitiesCrafter, "Rashmi, Eternities Crafter"),
  (ancientCellarspawn, "Ancient Cellarspawn"),
  (shriekwoodDevourer, "Shriekwood Devourer"),
  (scrollOfFate, "Scroll of Fate"),
  (kheruSpellsnatcher, "Kheru Spellsnatcher"),
  (gristTheHungerTide, "Grist, the Hunger Tide"),
  (sphereOfSafety, "Sphere of Safety"),
  (demonicCovenant, "Demonic Covenant"),
  (sadisticShellGame, "Sadistic Shell Game"),
  (demonOfFatesDesign, "Demon of Fate's Design"),
  (rakdosLordOfRiots, "Rakdos, Lord of Riots"),
  (metamorphosisFanatic, "Metamorphosis Fanatic"),
  (aPremonitionOfYourDemise, "A Premonition of Your Demise"),
  (iAmDuskmourn, "I Am Duskmourn")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := crampedVentsAccessMaze; c.name == "Cramped Vents" && c.isRoomCard && c.splitFace.any (fun r => r.name == "Access Maze") && c.modellingError?.isNone) &&
  (let c := experimentalLabStaffRoom; c.name == "Experimental Lab" && c.isRoomCard && c.splitFace.any (fun r => r.name == "Staff Room") && c.modellingError?.isNone) &&
  (let c := pollutedCisternDimOubliette; c.name == "Polluted Cistern" && c.isRoomCard && c.splitFace.any (fun r => r.name == "Dim Oubliette") && c.modellingError?.isNone) &&
  (let c := secretArcadeDustyParlor; c.name == "Secret Arcade" && c.isRoomCard && c.splitFace.any (fun r => r.name == "Dusty Parlor") && c.modellingError?.isNone) &&
  (let c := spikedCorridorTorturePit; c.name == "Spiked Corridor" && c.isRoomCard && c.splitFace.any (fun r => r.name == "Torture Pit") && c.modellingError?.isNone) &&
  (let c := beanstalkGiant; c.name == "Beanstalk Giant" && c.adventure.any (fun a => a.name == "Fertile Footsteps") && c.modellingError?.isNone) &&
  (let c := deathmistRaptor; c.megamorph.isSome && c.morph.isSome && c.modellingError?.isNone) &&
  (let c := iAmDuskmourn; c.types == #[.scheme] && c.supertypes == #[.ongoing] && c.modellingError?.isNone)

/-! ### Bloomburrow (BLB) spot checks -/

#guard #[
  (alaniaDivergentStorm, "Alania, Divergent Storm"),
  (bezaTheBoundingSpring, "Beza, the Bounding Spring"),
  (camelliaTheSeedmiser, "Camellia, the Seedmiser"),
  (coilingRebirth, "Coiling Rebirth"),
  (elugeTheShorelessSea, "Eluge, the Shoreless Sea"),
  (feedTheCycle, "Feed the Cycle"),
  (finneasAceArcher, "Finneas, Ace Archer"),
  (glarbCalamitysAugur, "Glarb, Calamity's Augur"),
  (heartfireHero, "Heartfire Hero"),
  (heirloomEpic, "Heirloom Epic"),
  (innkeepersTalent, "Innkeeper's Talent"),
  (intoTheFloodMaw, "Into the Flood Maw"),
  (jollyGerbils, "Jolly Gerbils"),
  (mabelHeirToCragflame, "Mabel, Heir to Cragflame"),
  (mahaItsFeathersNight, "Maha, Its Feathers Night"),
  (mockingbird, "Mockingbird"),
  (muerraTrashTactician, "Muerra, Trash Tactician"),
  (osteomancerAdept, "Osteomancer Adept"),
  (ralCracklingWit, "Ral, Crackling Wit"),
  (rottenmouthViper, "Rottenmouth Viper"),
  (salvationSwan, "Salvation Swan"),
  (seasonOfGathering, "Season of Gathering"),
  (seasonOfTheBurrow, "Season of the Burrow"),
  (theInfamousCruelclaw, "The Infamous Cruelclaw"),
  (threeTreeCity, "Three Tree City"),
  (vrenTheRelentless, "Vren, the Relentless"),
  (ygraEaterOfAll, "Ygra, Eater of All")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := flowerfootSwordmaster; c.keywords.any (fun | .offspring _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := seasonOfGathering; c.spellEffect.any (fun e => match e.body with | .chooseModes ms => ms.pawprintBudget? == some 5 && ms.modePawprints == #[1, 2, 3] | _ => false) && c.modellingError?.isNone) &&
  (let c := heirloomEpic; c.activatedAbilities.any (·.convokeCreatures) && c.modellingError?.isNone) &&
  (let c := innkeepersTalent; c.hasSubtype .class && c.modellingError?.isNone)

/-! ### Bloomburrow Commander (BLC) spot checks -/

#guard #[
  (academyManufactor, "Academy Manufactor"),
  (arthurMarigoldKnight, "Arthur, Marigold Knight"),
  (belloBardOfTheBrambles, "Bello, Bard of the Brambles"),
  (brightcapBadger, "Brightcap Badger"),
  (chatterfangSquirrelGeneral, "Chatterfang, Squirrel General"),
  (communalBrewing, "Communal Brewing"),
  (dereviEmpyrialTactician, "Derevi, Empyrial Tactician"),
  (echoingAssault, "Echoing Assault"),
  (evercoatUrsine, "Evercoat Ursine"),
  (fishersTalent, "Fisher's Talent"),
  (grothamaAllDevouring, "Grothama, All-Devouring"),
  (hazelOfTheRootbloom, "Hazel of the Rootbloom"),
  (hazelsBrewmaster, "Hazel's Brewmaster"),
  (illusionistsGambit, "Illusionist's Gambit"),
  (kodamaOfTheEastTree, "Kodama of the East Tree"),
  (kwainItinerantMeddler, "Kwain, Itinerant Meddler"),
  (lilianaOfTheDarkRealms, "Liliana of the Dark Realms"),
  (msBumbleflower, "Ms. Bumbleflower"),
  (perchProtection, "Perch Protection"),
  (rainOfRiches, "Rain of Riches"),
  (realmCloakedGiant, "Realm-Cloaked Giant"),
  (rollingHamsphere, "Rolling Hamsphere"),
  (selvalaExplorerReturned, "Selvala, Explorer Returned"),
  (skyfisherSpider, "Skyfisher Spider"),
  (temptWithBunnies, "Tempt with Bunnies"),
  (temptWithDiscovery, "Tempt with Discovery"),
  (twentyToedToad, "Twenty-Toed Toad"),
  (zinniaValleysVoice, "Zinnia, Valley's Voice")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := brightcapBadger; c.name == "Brightcap Badger" && c.adventure.any (fun a => a.name == "Fungus Frolic") && c.modellingError?.isNone) &&
  (let c := realmCloakedGiant; c.name == "Realm-Cloaked Giant" && c.adventure.any (fun a => a.name == "Cast Off") && c.modellingError?.isNone) &&
  (let c := fishersTalent; c.hasSubtype .class && c.modellingError?.isNone) &&
  (let c := dereviEmpyrialTactician; c.activatedAbilities.any (fun ab => ab.activeZones == #[.command]) && c.modellingError?.isNone) &&
  (let c := selvalaExplorerReturned; c.activatedAbilities.all (fun ab => !ab.isManaAbility) && c.modellingError?.isNone)

/-! ### Assassin's Creed (ACR) spot checks -/

#guard #[
  (abstergoEntertainment, "Abstergo Entertainment"),
  (adrestia, "Adrestia"),
  (alexiosDeimosOfKosmos, "Alexios, Deimos of Kosmos"),
  (altairIbnLaahad, "Altaïr Ibn-La'Ahad"),
  (appleOfEdenIsuRelic, "Apple of Eden, Isu Relic"),
  (arnoDorian, "Arno Dorian"),
  (avelineDeGrandpre, "Aveline de Grandpré"),
  (bayekOfSiwa, "Bayek of Siwa"),
  (becomeAnonymous, "Become Anonymous"),
  (bleedingEffect, "Bleeding Effect"),
  (brotherhoodHeadquarters, "Brotherhood Headquarters"),
  (bureauHeadmaster, "Bureau Headmaster"),
  (chainAssassination, "Chain Assassination"),
  (conspiracy, "Conspiracy"),
  (crystalSkullIsuSpyglass, "Crystal Skull, Isu Spyglass"),
  (edwardKenway, "Edward Kenway"),
  (eivorWolfKissed, "Eivor, Wolf-Kissed"),
  (evieFrye, "Evie Frye"),
  (excaliburSwordOfEden, "Excalibur, Sword of Eden"),
  (ezioAuditoreDaFirenze, "Ezio Auditore da Firenze"),
  (fallOfTheFirstCivilization, "Fall of the First Civilization"),
  (haviTheAllFather, "Havi, the All-Father"),
  (haythamKenway, "Haytham Kenway"),
  (jacobFrye, "Jacob Frye"),
  (leonardoDaVinci, "Leonardo da Vinci"),
  (mjolnirStormHammer, "Mjölnir, Storm Hammer"),
  (ratonhnhaketon, "Ratonhnhaké:ton"),
  (roshanHiddenMagister, "Roshan, Hidden Magister"),
  (senuKeenEyedProtector, "Senu, Keen-Eyed Protector"),
  (shaunAndRebeccaAgents, "Shaun & Rebecca, Agents"),
  (shayCormac, "Shay Cormac"),
  (sigurdJarlOfRavensthorpe, "Sigurd, Jarl of Ravensthorpe"),
  (sokratesAthenianTeacher, "Sokrates, Athenian Teacher"),
  (theAesirEscapeValhalla, "The Aesir Escape Valhalla"),
  (theAnimus, "The Animus"),
  (theCapitolineTriad, "The Capitoline Triad"),
  (viewpointSynchronization, "Viewpoint Synchronization")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := arnoDorian; c.disguise.isSome && c.morphCost?.isSome && c.modellingError?.isNone) &&
  (let c := avelineDeGrandpre; c.disguise.isSome && c.hasSimpleKeyword .deathtouch && c.modellingError?.isNone) &&
  (let c := bayekOfSiwa; c.disguise.isSome && c.modellingError?.isNone) &&
  (let c := ezioAuditoreDaFirenze; c.hasSimpleKeyword .menace && c.modellingError?.isNone) &&
  (let c := evieFrye; c.keywords.contains (.partnerWith "Jacob Frye") && c.modellingError?.isNone) &&
  (let c := jacobFrye; c.keywords.contains (.partnerWith "Evie Frye") && c.modellingError?.isNone) &&
  (let c := fallOfTheFirstCivilization; c.hasSubtype .saga && c.modellingError?.isNone) &&
  (let c := theAesirEscapeValhalla; c.hasSubtype .saga && c.modellingError?.isNone) &&
  (let c := brotherhoodHeadquarters; c.types == #[.land] && c.modellingError?.isNone)

/-! ### Modern Horizons 3 Commander (M3C) spot checks -/

#guard #[
  (aetherRefinery, "Aether Refinery"),
  (azlaskTheSwellingScourge, "Azlask, the Swelling Scourge"),
  (barrowgoyf, "Barrowgoyf"),
  (benthicAnomaly, "Benthic Anomaly"),
  (blasterHulk, "Blaster Hulk"),
  (caythFamedMechanist, "Cayth, Famed Mechanist"),
  (coramTheUndertaker, "Coram, the Undertaker"),
  (corruptedCrossroads, "Corrupted Crossroads"),
  (desertWarfare, "Desert Warfare"),
  (disaTheRestless, "Disa the Restless"),
  (dryadOfTheIlysianGrove, "Dryad of the Ilysian Grove"),
  (exterminatorMagmarch, "Exterminator Magmarch"),
  (jyotiMoagAncient, "Jyoti, Moag Ancient"),
  (marchFromVelisVel, "March from Velis Vel"),
  (morophonTheBoundless, "Morophon, the Boundless"),
  (mutatedCultist, "Mutated Cultist"),
  (nissaStewardOfElements, "Nissa, Steward of Elements"),
  (omoQueenOfVesuva, "Omo, Queen of Vesuva"),
  (overclockedElectromancer, "Overclocked Electromancer"),
  (planarNexus, "Planar Nexus"),
  (rampantFrogantua, "Rampant Frogantua"),
  (razorfieldRipper, "Razorfield Ripper"),
  (satyaAetherfluxGenius, "Satya, Aetherflux Genius"),
  (sawhornNemesis, "Sawhorn Nemesis"),
  (selectiveObliteration, "Selective Obliteration"),
  (sunkenPalace, "Sunken Palace"),
  (temptWithMayhem, "Tempt with Mayhem"),
  (uginTheIneffable, "Ugin, the Ineffable"),
  (ulalekFusedAtrocity, "Ulalek, Fused Atrocity"),
  (wonderscapeSage, "Wonderscape Sage")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := ulalekFusedAtrocity; c.hasSimpleKeyword (.mechanic .devoid) && c.manaCost.manaValue == 5 && c.modellingError?.isNone) &&
  (let c := razorfieldRipper; c.keywords.any (fun | .reconfigure _ => true | _ => false) && c.hasSubtype .equipment && c.isCreature && c.modellingError?.isNone) &&
  (let c := nissaStewardOfElements; c.loyaltyIsX && c.hasType .planeswalker && c.modellingError?.isNone) &&
  (let c := findFinality; c.name == "Find" && c.combinedName == "Find // Finality" && c.splitFace.isSome && c.manaValue == 8 && c.modellingError?.isNone) &&
  (let c := planarNexus; c.types == #[.land] && c.modellingError?.isNone) &&
  (let c := morophonTheBoundless; KeywordAbility.hasChangeling c.keywords && c.modellingError?.isNone)

/-! ### Modern Horizons 3 (MH3) spot checks -/

#guard #[
  (aetherRevolt, "Aether Revolt"),
  (ajaniNacatlPariah, "Ajani, Nacatl Pariah"),
  (ampedRaptor, "Amped Raptor"),
  (arenaOfGlory, "Arena of Glory"),
  (arnaKennerudSkycaptain, "Arna Kennerüd, Skycaptain"),
  (ashlingFlameDancer, "Ashling, Flame Dancer"),
  (baskingBroodscale, "Basking Broodscale"),
  (birthingRitual, "Birthing Ritual"),
  (chthonianNightmare, "Chthonian Nightmare"),
  (corruptedShapeshifter, "Corrupted Shapeshifter"),
  (detectivesPhoenix, "Detective's Phoenix"),
  (devourerOfDestiny, "Devourer of Destiny"),
  (disruptorFlute, "Disruptor Flute"),
  (echoesOfEternity, "Echoes of Eternity"),
  (eladamriKorvecdal, "Eladamri, Korvecdal"),
  (emrakulTheWorldAnew, "Emrakul, the World Anew"),
  (etchedSlith, "Etched Slith"),
  (flareOfDenial, "Flare of Denial"),
  (frogmyrEnforcer, "Frogmyr Enforcer"),
  (galvanicDischarge, "Galvanic Discharge"),
  (gristVoraciousLarva, "Grist, Voracious Larva"),
  (guideOfSouls, "Guide of Souls"),
  (herigastEruptingNullkite, "Herigast, Erupting Nullkite"),
  (hydroelectricSpecimen, "Hydroelectric Specimen"),
  (kozilekTheBrokenReality, "Kozilek, the Broken Reality"),
  (naduWingedWisdom, "Nadu, Winged Wisdom"),
  (nethergoyf, "Nethergoyf"),
  (ocelotPride, "Ocelot Pride"),
  (onduKnotmaster, "Ondu Knotmaster"),
  (pheliaExuberantShepherd, "Phelia, Exuberant Shepherd"),
  (phlageTitanOfFiresFury, "Phlage, Titan of Fire's Fury"),
  (primalPrayers, "Primal Prayers"),
  (psychicFrog, "Psychic Frog"),
  (ralMonsoonMage, "Ral, Monsoon Mage"),
  (shadowOfTheSecondSun, "Shadow of the Second Sun"),
  (shiftingWoodland, "Shifting Woodland"),
  (shilgengarSireOfFamine, "Shilgengar, Sire of Famine"),
  (sinkIntoStupor, "Sink into Stupor"),
  (six, "Six"),
  (sorinOfHouseMarkov, "Sorin of House Markov"),
  (springheartNantuko, "Springheart Nantuko"),
  (tamiyoInquisitiveStudent, "Tamiyo, Inquisitive Student"),
  (theCreationOfAvacyn, "The Creation of Avacyn"),
  (theNecrobloom, "The Necrobloom"),
  (uginsLabyrinth, "Ugin's Labyrinth"),
  (ulamogTheDefiler, "Ulamog, the Defiler"),
  (voidpouncer, "Voidpouncer"),
  (wastescapeBattlemage, "Wastescape Battlemage"),
  (wheelOfPotential, "Wheel of Potential"),
  (witchEnchanter, "Witch Enchanter"),
  (wrathOfTheSkies, "Wrath of the Skies")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := ajaniNacatlPariah; c.name == "Ajani, Nacatl Pariah" && !c.isModalDfc && c.otherFace.any (fun b => b.name == "Ajani, Nacatl Avenger" && b.isPlaneswalker) && c.modellingError?.isNone) &&
  (let c := gristVoraciousLarva; c.name == "Grist, Voracious Larva" && !c.isModalDfc && c.otherFace.any (fun b => b.name == "Grist, the Plague Swarm" && b.isPlaneswalker) && c.modellingError?.isNone) &&
  (let c := ralMonsoonMage; c.name == "Ral, Monsoon Mage" && !c.isModalDfc && c.otherFace.any (fun b => b.name == "Ral, Leyline Prodigy" && b.isPlaneswalker) && c.modellingError?.isNone) &&
  (let c := sorinOfHouseMarkov; c.name == "Sorin of House Markov" && !c.isModalDfc && c.otherFace.any (fun b => b.name == "Sorin, Ravenous Neonate" && b.isPlaneswalker) && c.modellingError?.isNone) &&
  (let c := tamiyoInquisitiveStudent; c.name == "Tamiyo, Inquisitive Student" && !c.isModalDfc && c.otherFace.any (fun b => b.name == "Tamiyo, Seasoned Scholar" && b.isPlaneswalker) && c.modellingError?.isNone) &&
  (let c := sinkIntoStupor; c.isModalDfc && c.otherFace.any (fun b => b.name == "Soporific Springs" && b.isLand) && c.modellingError?.isNone) &&
  (let c := witchEnchanter; c.isModalDfc && c.otherFace.any (fun b => b.name == "Witch-Blessed Meadow" && b.isLand) && c.modellingError?.isNone) &&
  (let c := hydroelectricSpecimen; c.isModalDfc && c.otherFace.any (fun b => b.name == "Hydroelectric Laboratory" && b.isLand) && c.modellingError?.isNone) &&
  (let c := onduKnotmaster; c.name == "Ondu Knotmaster" && c.adventure.any (fun a => a.name == "Throw a Line") && c.modellingError?.isNone) &&
  (let c := frogmyrEnforcer; c.prototypeSpec?.isSome && c.modellingError?.isNone) &&
  (let c := ulamogTheDefiler; c.staticAbilities.any (fun | .continuous _ _ (.grantKeywords kws) => kws.any (fun | .annihilatorX _ => true | _ => false) | _ => false) && c.modellingError?.isNone) &&
  (let c := wastescapeBattlemage; (c.keywords.filter (fun | .kicker _ => true | _ => false)).size == 2 && c.modellingError?.isNone) &&
  (let c := detectivesPhoenix; c.keywords.any (fun | .bestow _ => true | _ => false) && c.modellingError?.isNone)

/-! ### Outlaws of Thunder Junction (`OutlawsOfThunderJunction.lean`) -/

#guard [
  (aloeAlchemist, "Aloe Alchemist"),
  (archmagesNewt, "Archmage's Newt"),
  (assimilationAegis, "Assimilation Aegis"),
  (avenInterrupter, "Aven Interrupter"),
  (boundingFelidar, "Bounding Felidar"),
  (breechesTheBlastmaker, "Breeches, the Blastmaker"),
  (calamityGallopingInferno, "Calamity, Galloping Inferno"),
  (docAurlockGrizzledGenius, "Doc Aurlock, Grizzled Genius"),
  (erietteTheBeguiler, "Eriette, the Beguiler"),
  (erthaJoFrontierMentor, "Ertha Jo, Frontier Mentor"),
  (fblthpLostOnTheRange, "Fblthp, Lost on the Range"),
  (fortuneLoyalSteed, "Fortune, Loyal Steed"),
  (geralfTheFleshwright, "Geralf, the Fleshwright"),
  (hollowMarauder, "Hollow Marauder"),
  (jaceReawakened, "Jace Reawakened"),
  (kellanJoinsUp, "Kellan Joins Up"),
  (kellanTheKid, "Kellan, the Kid"),
  (lilahUndefeatedSlickshot, "Lilah, Undefeated Slickshot"),
  (longhornSharpshooter, "Longhorn Sharpshooter"),
  (makeYourOwnLuck, "Make Your Own Luck"),
  (obekaSplitterOfSeconds, "Obeka, Splitter of Seconds"),
  (outlawStitcher, "Outlaw Stitcher"),
  (rakishCrew, "Rakish Crew"),
  (rushOfDread, "Rush of Dread"),
  (satoruTheInfiltrator, "Satoru, the Infiltrator"),
  (shootTheSheriff, "Shoot the Sheriff"),
  (slickshotShowOff, "Slickshot Show-Off"),
  (steerClear, "Steer Clear"),
  (stepBetweenWorlds, "Step Between Worlds"),
  (taiiWakeenPerfectShot, "Taii Wakeen, Perfect Shot"),
  (terrorOfThePeaks, "Terror of the Peaks"),
  (theGitrogRavenousRide, "The Gitrog, Ravenous Ride"),
  (vraskaTheSilencer, "Vraska, the Silencer")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := slickshotShowOff; c.keywords.any (fun | .plot _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := stepBetweenWorlds; c.keywords.any (fun | .plot _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := jaceReawakened; c.isPlaneswalker && c.modellingError?.isNone) &&
  (let c := fblthpLostOnTheRange; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := docAurlockGrizzledGenius; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := obekaSplitterOfSeconds; !c.triggeredAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := erietteTheBeguiler; !c.triggeredAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := vraskaTheSilencer; !c.triggeredAbilities.isEmpty && c.modellingError?.isNone)

/-! ### Outlaws of Thunder Junction Breaking News (`OutlawsOfThunderJunctionBreakingNews.lean`) -/

#guard [
  (archiveTrap, "Archive Trap"),
  (archmagesCharm, "Archmage's Charm"),
  (backForMore, "Back for More"),
  (buriedInTheGarden, "Buried in the Garden"),
  (commandeer, "Commandeer"),
  (contagionEngine, "Contagion Engine"),
  (cruelUltimatum, "Cruel Ultimatum"),
  (detentionSphere, "Detention Sphere"),
  (essenceCapture, "Essence Capture"),
  (fellTheMighty, "Fell the Mighty"),
  (fierceRetribution, "Fierce Retribution"),
  (grindstone, "Grindstone"),
  (heartlessPillage, "Heartless Pillage"),
  (hinderingLight, "Hindering Light"),
  (humiliate, "Humiliate"),
  (hypothesizzle, "Hypothesizzle"),
  (indomitableCreativity, "Indomitable Creativity"),
  (ionize, "Ionize"),
  (journeyToNowhere, "Journey to Nowhere"),
  (manaDrain, "Mana Drain"),
  (mindslaver, "Mindslaver"),
  (okoThiefOfCrowns, "Oko, Thief of Crowns"),
  (outlawsMerriment, "Outlaws' Merriment"),
  (overwhelmingForces, "Overwhelming Forces"),
  (pariah, "Pariah"),
  (primalCommand, "Primal Command"),
  (repulse, "Repulse"),
  (rideDown, "Ride Down"),
  (savageSmash, "Savage Smash"),
  (siphonInsight, "Siphon Insight"),
  (skewerTheCritics, "Skewer the Critics"),
  (skullcrack, "Skullcrack"),
  (surgicalExtraction, "Surgical Extraction"),
  (terminalAgony, "Terminal Agony"),
  (thornado, "Thornado"),
  (thoughtseize, "Thoughtseize"),
  (tyrantsScorn, "Tyrant's Scorn"),
  (unlicensedHearse, "Unlicensed Hearse"),
  (villainousWealth, "Villainous Wealth"),
  (voidslime, "Voidslime")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := fierceRetribution; c.keywords.any (fun | .cleave _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := crimePunishment; c.name == "Crime" && c.subFaces.any (fun h => h.name == "Punishment") && c.modellingError?.isNone) &&
  (let c := okoThiefOfCrowns; c.isPlaneswalker && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := archiveTrap; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := detentionSphere; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := fellTheMighty; c.spellEffect.any (fun e => e.targets.slots.size == 1) && c.modellingError?.isNone) &&
  (let c := surgicalExtraction; c.spellEffect.any (fun e => e.targets.slots.size == 1) && c.modellingError?.isNone) &&
  (let c := unlicensedHearse; c.hasSubtype .vehicle && c.modellingError?.isNone)

/-! ### Outlaws of Thunder Junction Commander (`OutlawsOfThunderJunctionCommander.lean`) -/

#guard [
  (aetherbornMarauder, "Aetherborn Marauder"),
  (angelicSellSword, "Angelic Sell-Sword"),
  (arcaneBombardment, "Arcane Bombardment"),
  (arcaneHeist, "Arcane Heist"),
  (balefulMastery, "Baleful Mastery"),
  (bladegriffPrototype, "Bladegriff Prototype"),
  (bloodthirstyAdversary, "Bloodthirsty Adversary"),
  (bountyBoard, "Bounty Board"),
  (brainstealerDragon, "Brainstealer Dragon"),
  (cataclysmicProspecting, "Cataclysmic Prospecting"),
  (councilsJudgment, "Council's Judgment"),
  (cracklingSpellslinger, "Crackling Spellslinger"),
  (duneChanter, "Dune Chanter"),
  (elementalEruption, "Elemental Eruption"),
  (erisRoarOfTheStorm, "Eris, Roar of the Storm"),
  (felixFiveBoots, "Felix Five-Boots"),
  (finaleOfPromise, "Finale of Promise"),
  (forgersFoundry, "Forger's Foundry"),
  (gontiCannyAcquisitor, "Gonti, Canny Acquisitor"),
  (graywatersFixer, "Graywater's Fixer"),
  (heartlessConscription, "Heartless Conscription"),
  (kazaRoilChaser, "Kaza, Roil Chaser"),
  (kirriTalentedSprout, "Kirri, Talented Sprout"),
  (lockAndLoad, "Lock and Load"),
  (mariTheKillingQuill, "Mari, the Killing Quill"),
  (marshlandBloodcaster, "Marshland Bloodcaster"),
  (mistmeadowSkulk, "Mistmeadow Skulk"),
  (nantukoCultivator, "Nantuko Cultivator"),
  (oliviaOpulentOutlaw, "Olivia, Opulent Outlaw"),
  (pyreticCharge, "Pyretic Charge"),
  (rumbleweed, "Rumbleweed"),
  (sandScout, "Sand Scout"),
  (savvyTrader, "Savvy Trader"),
  (seizeTheSpotlight, "Seize the Spotlight"),
  (smirkingSpelljacker, "Smirking Spelljacker"),
  (smolderingStagecoach, "Smoldering Stagecoach"),
  (stellaLeeWildCard, "Stella Lee, Wild Card"),
  (stolenGoods, "Stolen Goods"),
  (theMimeoplasm, "The Mimeoplasm"),
  (thievingSkydiver, "Thieving Skydiver"),
  (thievingVarmint, "Thieving Varmint"),
  (thunderclapDrake, "Thunderclap Drake"),
  (towerWinder, "Tower Winder"),
  (ukkimaStalkingShadow, "Ukkima, Stalking Shadow"),
  (vengefulRegrowth, "Vengeful Regrowth"),
  (vihaanGoldwaker, "Vihaan, Goldwaker"),
  (voidAttendant, "Void Attendant"),
  (weRideAtDawn, "We Ride at Dawn"),
  (windingWay, "Winding Way"),
  (yumaProudProtector, "Yuma, Proud Protector")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := arcaneHeist; c.hasSimpleKeyword (.mechanic .cipher) && c.modellingError?.isNone) &&
  (let c := heavenEarth; c.name == "Heaven" && c.combinedName == "Heaven // Earth" && c.subFaces.any (fun h => h.name == "Earth") && c.modellingError?.isNone) &&
  (let c := councilsJudgment; c.spellEffect.any (fun e => e.targets.slots.isEmpty) && c.modellingError?.isNone) &&
  (let c := theMimeoplasm; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := balefulMastery; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := forgersFoundry; c.activatedAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := felixFiveBoots; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := duneChanter; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := graywatersFixer; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := thievingSkydiver; c.keywords.any (fun | .kicker _ true => true | _ => false) && c.modellingError?.isNone) &&
  (let c := stellaLeeWildCard; c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := yumaProudProtector; !c.staticAbilities.isEmpty && c.triggeredAbilities.size == 2 && c.modellingError?.isNone)

/-! ### Outlaws of Thunder Junction: The Big Score (`OutlawsOfThunderJunctionTheBigScore.lean`) -/

#guard [
  (ancientCornucopia, "Ancient Cornucopia"),
  (bristlebudFarmer, "Bristlebud Farmer"),
  (collectorsCage, "Collector's Cage"),
  (esotericDuplicator, "Esoteric Duplicator"),
  (fomoriVault, "Fomori Vault"),
  (generousPlunderer, "Generous Plunderer"),
  (grandAbolisher, "Grand Abolisher"),
  (greedsGambit, "Greed's Gambit"),
  (harvesterOfMisery, "Harvester of Misery"),
  (hostileInvestigator, "Hostile Investigator"),
  (legionExtruder, "Legion Extruder"),
  (lootTheKeyToEverything, "Loot, the Key to Everything"),
  (lostJitte, "Lost Jitte"),
  (lotusRing, "Lotus Ring"),
  (memoryVessel, "Memory Vessel"),
  (moltenDuplication, "Molten Duplication"),
  (nexusOfBecoming, "Nexus of Becoming"),
  (oltecMatterweaver, "Oltec Matterweaver"),
  (omenpathJourney, "Omenpath Journey"),
  (sandstormSalvager, "Sandstorm Salvager"),
  (swordOfWealthAndPower, "Sword of Wealth and Power"),
  (tarnationVista, "Tarnation Vista"),
  (territoryForge, "Territory Forge"),
  (transmutationFont, "Transmutation Font"),
  (vaultbornTyrant, "Vaultborn Tyrant"),
  (worldwalkerHelm, "Worldwalker Helm")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := ancientCornucopia; c.activatedAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := collectorsCage; c.keywords.any (fun | .counted .hideaway 5 => true | _ => false) && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := grandAbolisher; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := hostileInvestigator; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := memoryVessel; c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := nexusOfBecoming; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := omenpathJourney; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := territoryForge; c.triggeredAbilities.size == 1 && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := transmutationFont; c.activatedAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := vaultbornTyrant; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := worldwalkerHelm; c.staticAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone)

/-! ### Magic: The Gathering—Fallout (`Fallout.lean`) -/

#guard [
  (aradeshTheFounder, "Aradesh, the Founder"),
  (bloatflySwarm, "Bloatfly Swarm"),
  (caesarLegionsEmperor, "Caesar, Legion's Emperor"),
  (caitCageBrawler, "Cait, Cage Brawler"),
  (camp, "C.A.M.P."),
  (cassHandOfVengeance, "Cass, Hand of Vengeance"),
  (desdemonaFreedomsEdge, "Desdemona, Freedom's Edge"),
  (dogmeatEverLoyal, "Dogmeat, Ever Loyal"),
  (drMadisonLi, "Dr. Madison Li"),
  (expertLevelSafe, "Expert-Level Safe"),
  (gemrazer, "Gemrazer"),
  (haroldAndBobFirstNumens, "Harold and Bob, First Numens"),
  (jamesWanderingDad, "James, Wandering Dad"),
  (lilyBowenRagingGrandma, "Lily Bowen, Raging Grandma"),
  (luckBobblehead, "Luck Bobblehead"),
  (mariposaMilitaryBase, "Mariposa Military Base"),
  (mrHousePresidentAndCeo, "Mr. House, President and CEO"),
  (mutationalAdvantage, "Mutational Advantage"),
  (mysteriousStranger, "Mysterious Stranger"),
  (nuclearFallout, "Nuclear Fallout"),
  (overseerOfVault76, "Overseer of Vault 76"),
  (screechingScorchbeast, "Screeching Scorchbeast"),
  (strongBack, "Strong Back"),
  (strongTheBrutishThespian, "Strong, the Brutish Thespian"),
  (survivorsMedKit, "Survivor's Med Kit"),
  (theWiseMothman, "The Wise Mothman"),
  (threeDogGalaxyNewsDj, "Three Dog, Galaxy News DJ"),
  (vats, "V.A.T.S."),
  (vault11VotersDilemma, "Vault 11: Voter's Dilemma"),
  (vault21HouseGambit, "Vault 21: House Gambit"),
  (wearTear, "Wear"),
  (yesManPersonalSecuritron, "Yes Man, Personal Securitron")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := aradeshTheFounder; c.keywords.contains (.simple (.mechanic .enlist)) && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := camp; c.keywords.any (fun | .fortify _ => true | _ => false) && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := gemrazer; c.keywords.any (fun | .mutate _ => true | _ => false) && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := jamesWanderingDad; c.hasAdventure && c.modellingError?.isNone) &&
  (let c := wearTear; c.isSplitCard && c.keywords.contains (.simple (.mechanic .fuse)) && c.modellingError?.isNone) &&
  (let c := theWiseMothman; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := mrHousePresidentAndCeo; c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := strongTheBrutishThespian; c.triggeredAbilities.size == 1 && !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := haroldAndBobFirstNumens; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := vats; c.keywords.contains (.simple .splitSecond) && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := bloatflySwarm; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := mutationalAdvantage; c.spellEffect.isSome && c.modellingError?.isNone)

/-! ### Murders at Karlov Manor (`MurdersAtKarlovManor.lean`) -/

#guard [
  (aKillerAmongUs, "A Killer Among Us"),
  (analyzeThePollen, "Analyze the Pollen"),
  (archdruidsCharm, "Archdruid's Charm"),
  (aureliasVindicator, "Aurelia's Vindicator"),
  (behindTheMask, "Behind the Mask"),
  (biteDownOnCrime, "Bite Down on Crime"),
  (breakOut, "Break Out"),
  (bubbleSmuggler, "Bubble Smuggler"),
  (caseOfTheBurningMasks, "Case of the Burning Masks"),
  (caseOfTheGatewayExpress, "Case of the Gateway Express"),
  (caseOfTheGorgonsKiss, "Case of the Gorgon's Kiss"),
  (caseOfTheStashedSkeleton, "Case of the Stashed Skeleton"),
  (ceaseDesist, "Cease"),
  (conspiracyUnraveler, "Conspiracy Unraveler"),
  (crimestopperSprite, "Crimestopper Sprite"),
  (crowdControlWarden, "Crowd-Control Warden"),
  (cryptex, "Cryptex"),
  (crypticCoat, "Cryptic Coat"),
  (deadlyCoverUp, "Deadly Cover-Up"),
  (delneyStreetwiseLookout, "Delney, Streetwise Lookout"),
  (doorkeeperThrull, "Doorkeeper Thrull"),
  (etrataDeadlyFugitive, "Etrata, Deadly Fugitive"),
  (evidenceExaminer, "Evidence Examiner"),
  (exposeTheCulprit, "Expose the Culprit"),
  (extractAConfession, "Extract a Confession"),
  (flotsamJetsam, "Flotsam"),
  (fugitiveCodebreaker, "Fugitive Codebreaker"),
  (fussBother, "Fuss"),
  (hustleBustle, "Hustle"),
  (incineratorOfTheGuilty, "Incinerator of the Guilty"),
  (intrudeOnTheMind, "Intrude on the Mind"),
  (judithCarnageConnoisseur, "Judith, Carnage Connoisseur"),
  (kayaSpiritsJustice, "Kaya, Spirits' Justice"),
  (kellanInquisitiveProdigy, "Kellan, Inquisitive Prodigy"),
  (kyloxVisionaryInventor, "Kylox, Visionary Inventor"),
  (kyloxsVoltstrider, "Kylox's Voltstrider"),
  (lamplightPhoenix, "Lamplight Phoenix"),
  (livingConundrum, "Living Conundrum"),
  (nivMizzetGuildpact, "Niv-Mizzet, Guildpact"),
  (noWitnesses, "No Witnesses"),
  (outrageousRobbery, "Outrageous Robbery"),
  (pushPull, "Push"),
  (slimeAgainstHumanity, "Slime Against Humanity"),
  (surveillanceMonitor, "Surveillance Monitor"),
  (tenthDistrictHero, "Tenth District Hero"),
  (teysaOpulentOligarch, "Teysa, Opulent Oligarch"),
  (tinStreetGossip, "Tin Street Gossip"),
  (tolsimirMidnightsLight, "Tolsimir, Midnight's Light"),
  (urgentNecropsy, "Urgent Necropsy"),
  (vengefulCreeper, "Vengeful Creeper"),
  (yarusRoarOfTheOldGods, "Yarus, Roar of the Old Gods")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := aureliasVindicator; c.disguiseCost?.isSome && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := caseOfTheBurningMasks; c.hasSubtype .«case» && c.modellingError?.isNone) &&
  (let c := ceaseDesist; c.isSplitCard && c.modellingError?.isNone) &&
  (let c := flotsamJetsam; c.isSplitCard && c.modellingError?.isNone) &&
  (let c := fussBother; c.isSplitCard && c.modellingError?.isNone) &&
  (let c := hustleBustle; c.isSplitCard && c.modellingError?.isNone) &&
  (let c := pushPull; c.isSplitCard && c.modellingError?.isNone) &&
  (let c := kellanInquisitiveProdigy; c.hasAdventure && c.modellingError?.isNone) &&
  (let c := slimeAgainstHumanity; c.deckLimitOverride == some .unlimited && c.modellingError?.isNone) &&
  (let c := aKillerAmongUs; c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := urgentNecropsy; c.spellEffect.isSome && !c.additionalCosts.isEmpty && c.modellingError?.isNone) &&
  (let c := livingConundrum; !c.staticAbilities.isEmpty && c.modellingError?.isNone)

/-! ### Ravnica: Clue Edition (`RavnicaClueEdition.lean`) -/

#guard [
  (aegisOfTheLegion, "Aegis of the Legion"),
  (amzuSwarmsHunger, "Amzu, Swarm's Hunger"),
  (apothecaryWhite, "Apothecary White"),
  (borosStrikeCaptain, "Boros Strike-Captain"),
  (carnageInterpreter, "Carnage Interpreter"),
  (commanderMustard, "Commander Mustard"),
  (conclaveEvangelist, "Conclave Evangelist"),
  (corporealProjection, "Corporeal Projection"),
  (deposeDeploy, "Depose"),
  (dimirStrandcatcher, "Dimir Strandcatcher"),
  (discoveryDispersal, "Discovery"),
  (duskmantleSeer, "Duskmantle Seer"),
  (emissaryGreen, "Emissary Green"),
  (firespout, "Firespout"),
  (frenziedGorespawn, "Frenzied Gorespawn"),
  (headlinerScarlett, "Headliner Scarlett"),
  (incubationIncongruity, "Incubation"),
  (integrityIntervention, "Integrity"),
  (kraulHarpooner, "Kraul Harpooner"),
  (laviniaFoilToConspiracy, "Lavinia, Foil to Conspiracy"),
  (masterBiomancer, "Master Biomancer"),
  (mausoleumTurnkey, "Mausoleum Turnkey"),
  (memoryVampire, "Memory Vampire"),
  (orneryGoblin, "Ornery Goblin"),
  (portalManipulator, "Portal Manipulator"),
  (predatoryImpetus, "Predatory Impetus"),
  (rakdosTheShowstopper, "Rakdos, the Showstopper"),
  (rescuerSphinx, "Rescuer Sphinx"),
  (scuttlingSentinel, "Scuttling Sentinel"),
  (senatorPeacock, "Senator Peacock"),
  (stampedeSurfer, "Stampede Surfer"),
  (statusStatue, "Status"),
  (streetSpasm, "Street Spasm"),
  (suppressorSkyguard, "Suppressor Skyguard"),
  (syndicateHeavy, "Syndicate Heavy"),
  (trostaniDiscordant, "Trostani Discordant"),
  (underrealmLich, "Underrealm Lich"),
  (unrulyKrasis, "Unruly Krasis")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := deposeDeploy; c.isSplitCard && c.combinedName == "Depose // Deploy" && c.modellingError?.isNone) &&
  (let c := discoveryDispersal; c.isSplitCard && c.combinedName == "Discovery // Dispersal" && c.modellingError?.isNone) &&
  (let c := incubationIncongruity; c.isSplitCard && c.combinedName == "Incubation // Incongruity" && c.modellingError?.isNone) &&
  (let c := integrityIntervention; c.isSplitCard && c.combinedName == "Integrity // Intervention" && c.modellingError?.isNone) &&
  (let c := statusStatue; c.isSplitCard && c.combinedName == "Status // Statue" && c.modellingError?.isNone) &&
  (let c := aegisOfTheLegion; !c.staticAbilities.isEmpty && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := underrealmLich; !c.staticAbilities.isEmpty && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := rescuerSphinx; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := masterBiomancer; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := portalManipulator; c.hasSimpleKeyword .flash && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := rakdosTheShowstopper; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := emissaryGreen; c.triggeredAbilities.size == 1 && c.modellingError?.isNone)

/-! ### Murders at Karlov Manor Commander (`MurdersAtKarlovManorCommander.lean`) -/

#guard [
  (agitatorAnt, "Agitator Ant"),
  (armedWithProof, "Armed with Proof"),
  (boltbender, "Boltbender"),
  (caseOfTheShiftingVisage, "Case of the Shifting Visage"),
  (charnelSerenade, "Charnel Serenade"),
  (conniveConcoct, "Connive"),
  (copyCatchers, "Copy Catchers"),
  (counterpoint, "Counterpoint"),
  (detectiveOfTheMonth, "Detective of the Month"),
  (duskanaTheRageMother, "Duskana, the Rage Mother"),
  (enhancedSurveillance, "Enhanced Surveillance"),
  (esixFractalBloom, "Esix, Fractal Bloom"),
  (eyeOfDuskmantle, "Eye of Duskmantle"),
  (featherRadiantArbiter, "Feather, Radiant Arbiter"),
  (finalWordPhantom, "Final-Word Phantom"),
  (followTheBodies, "Follow the Bodies"),
  (forebodingSteamboat, "Foreboding Steamboat"),
  (frontierWarmonger, "Frontier Warmonger"),
  (giselaBladeOfGoldnight, "Gisela, Blade of Goldnight"),
  (havocEater, "Havoc Eater"),
  (hotPursuit, "Hot Pursuit"),
  (immortalObligation, "Immortal Obligation"),
  (innocuousResearcher, "Innocuous Researcher"),
  (kaustEyesOfTheGlade, "Kaust, Eyes of the Glade"),
  (marvoDeepOperative, "Marvo, Deep Operative"),
  (mirkoObsessiveTheorist, "Mirko, Obsessive Theorist"),
  (mobVerdict, "Mob Verdict"),
  (morskaUnderseaSleuth, "Morska, Undersea Sleuth"),
  (necromancy, "Necromancy"),
  (nehebTheEternal, "Neheb, the Eternal"),
  (nellyBorcaImpulsiveAccuser, "Nelly Borca, Impulsive Accuser"),
  (obscuringAether, "Obscuring Aether"),
  (orzhovAdvokist, "Orzhov Advokist"),
  (panopticProjektor, "Panoptic Projektor"),
  (printlifterOoze, "Printlifter Ooze"),
  (prisonersDilemma, "Prisoner's Dilemma"),
  (riverOfTears, "River of Tears"),
  (selflessSquire, "Selfless Squire"),
  (sereneSleuth, "Serene Sleuth"),
  (showstoppingSurprise, "Showstopping Surprise"),
  (smugglersShare, "Smuggler's Share"),
  (stalkingLeonin, "Stalking Leonin"),
  (tangletroveKelp, "Tangletrove Kelp"),
  (tesakJudithsHellhound, "Tesak, Judith's Hellhound"),
  (tezzeretBetrayerOfFlesh, "Tezzeret, Betrayer of Flesh"),
  (unshakableTail, "Unshakable Tail"),
  (watcherOfHours, "Watcher of Hours"),
  (whisperingSnitch, "Whispering Snitch")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := conniveConcoct; c.isSplitCard && c.combinedName == "Connive // Concoct" && c.modellingError?.isNone) &&
  (let c := caseOfTheShiftingVisage; c.hasSubtype .case && c.modellingError?.isNone) &&
  (let c := duskanaTheRageMother; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := kaustEyesOfTheGlade; c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := mirkoObsessiveTheorist; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := morskaUnderseaSleuth; !c.staticAbilities.isEmpty && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := nellyBorcaImpulsiveAccuser; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := marvoDeepOperative; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := eyeOfDuskmantle; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := forebodingSteamboat; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := esixFractalBloom; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := panopticProjektor; !c.staticAbilities.isEmpty && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := featherRadiantArbiter; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := watcherOfHours; c.triggeredAbilities.size == 1 && c.modellingError?.isNone)

/-! ### Ravnica Remastered (`RavnicaRemastered.lean`) -/

#guard [
  (aetherplasm, "Aetherplasm"),
  (assureAssemble, "Assure"),
  (aureliaExemplarOfJustice, "Aurelia, Exemplar of Justice"),
  (bedeckBedazzle, "Bedeck"),
  (blindHunter, "Blind Hunter"),
  (bottledCloister, "Bottled Cloister"),
  (carom, "Carom"),
  (civicSaber, "Civic Saber"),
  (cloudstoneCurio, "Cloudstone Curio"),
  (copyEnchantment, "Copy Enchantment"),
  (demonfire, "Demonfire"),
  (expansionExplosion, "Expansion"),
  (findFinality, "Find"),
  (gideonBlackblade, "Gideon Blackblade"),
  (gigantoplasm, "Gigantoplasm"),
  (illusionistsBracers, "Illusionist's Bracers"),
  (infernalTutor, "Infernal Tutor"),
  (kayaOrzhovUsurper, "Kaya, Orzhov Usurper"),
  (magewrightsStone, "Magewright's Stone"),
  (masterOfCruelties, "Master of Cruelties"),
  (nicolBolasDragonGod, "Nicol Bolas, Dragon-God"),
  (nivMizzetReborn, "Niv-Mizzet Reborn"),
  (orzhovEuthanist, "Orzhov Euthanist"),
  (pariahsShield, "Pariah's Shield"),
  (persistentPetitioners, "Persistent Petitioners"),
  (phytohydra, "Phytohydra"),
  (pithingNeedle, "Pithing Needle"),
  (proteanHulk, "Protean Hulk"),
  (quicken, "Quicken"),
  (ralZarek, "Ral Zarek"),
  (repudiateReplicate, "Repudiate"),
  (responseResurgence, "Response"),
  (revivalRevenge, "Revival"),
  (sealOfTheGuildpact, "Seal of the Guildpact"),
  (simicGuildmage, "Simic Guildmage"),
  (skyHussar, "Sky Hussar"),
  (thrashThreat, "Thrash"),
  (tomikDistinguishedAdvokist, "Tomik, Distinguished Advokist"),
  (turnabout, "Turnabout"),
  (utopiaSprawl, "Utopia Sprawl"),
  (voyagerStaff, "Voyager Staff"),
  (warrantWarden, "Warrant"),
  (woebringerDemon, "Woebringer Demon")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := responseResurgence; c.isSplitCard && c.combinedName == "Response // Resurgence" && c.modellingError?.isNone) &&
  (let c := expansionExplosion; c.isSplitCard && c.combinedName == "Expansion // Explosion" && c.modellingError?.isNone) &&
  (let c := blindHunter; c.keywords.contains (.simple (.mechanic .haunt)) && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := orzhovEuthanist; c.keywords.contains (.simple (.mechanic .haunt)) && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := skyHussar; c.activatedAbilities.any (·.tag? == some .forecast) && c.modellingError?.isNone) &&
  (let c := nicolBolasDragonGod; !c.staticAbilities.isEmpty && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := nivMizzetReborn; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := masterOfCruelties; !c.staticAbilities.isEmpty && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := phytohydra; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := sealOfTheGuildpact; c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := simicGuildmage; c.activatedAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := tomikDistinguishedAdvokist; c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := persistentPetitioners; c.deckLimitOverride == some .unlimited && c.modellingError?.isNone)

#guard #[
  (admiralBeckettBrass, "Admiral Beckett Brass"),
  (altarOfTheWretched, "Altar of the Wretched"),
  (amuletOfVigor, "Amulet of Vigor"),
  (charismaticConqueror, "Charismatic Conqueror"),
  (clavilenoFirstOfTheBlessed, "Clavileño, First of the Blessed"),
  (coatOfArms, "Coat of Arms"),
  (coercivePortal, "Coercive Portal"),
  (commitMemory, "Commit"),
  (deathgorgeScavenger, "Deathgorge Scavenger"),
  (eyeOfOjerTaq, "Eye of Ojer Taq"),
  (gemcutterBuccaneer, "Gemcutter Buccaneer"),
  (ghostOfRamirezDepietro, "Ghost of Ramirez DePietro"),
  (hakbalOfTheSurgingSoul, "Hakbal of the Surging Soul"),
  (heirloomBlade, "Heirloom Blade"),
  (kopalaWardenOfWaves, "Kopala, Warden of Waves"),
  (mimicVat, "Mimic Vat"),
  (newBlood, "New Blood"),
  (oreRichStalactite, "Ore-Rich Stalactite"),
  (paleontologistsPickAxe, "Paleontologist's Pick-Axe"),
  (pantlazaSunFavored, "Pantlaza, Sun-Favored"),
  (ruinousIntrusion, "Ruinous Intrusion"),
  (sirenStormtamer, "Siren Stormtamer"),
  (sorinLordOfInnistrad, "Sorin, Lord of Innistrad"),
  (tetzinGnomeChampion, "Tetzin, Gnome Champion"),
  (theGrimCaptainsLocker, "The Grim Captain's Locker"),
  (timotharBaronOfBats, "Timothar, Baron of Bats"),
  (topographyTracker, "Topography Tracker"),
  (waytaTrainerProdigy, "Wayta, Trainer Prodigy"),
  (wrathfulRaptors, "Wrathful Raptors"),
  (zaraRenegadeRecruiter, "Zara, Renegade Recruiter")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := commitMemory; c.isSplitCard && c.combinedName == "Commit // Memory" && c.modellingError?.isNone) &&
  (let c := altarOfTheWretched; c.keywords.any (fun | .craft .. => true | _ => false) && c.otherFace.any (fun b => b.name == "Wretched Bonemass") && c.modellingError?.isNone) &&
  (let c := eyeOfOjerTaq; c.keywords.any (fun | .craft .. => true | _ => false) && c.otherFace.any (fun b => b.name == "Apex Observatory") && c.modellingError?.isNone) &&
  (let c := oreRichStalactite; c.keywords.any (fun | .craft .. => true | _ => false) && c.otherFace.any (fun b => b.name == "Cosmium Catalyst") && c.modellingError?.isNone) &&
  (let c := paleontologistsPickAxe; c.keywords.any (fun | .craft .. => true | _ => false) && c.otherFace.any (fun b => b.name == "Dinosaur Headdress") && c.modellingError?.isNone) &&
  (let c := tetzinGnomeChampion; c.keywords.any (fun | .craft .. => true | _ => false) && c.otherFace.any (fun b => b.name == "The Golden-Gear Colossus") && c.modellingError?.isNone) &&
  (let c := waytaTrainerProdigy; c.activatedAbilities.size == 1 && !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := coercivePortal; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := kopalaWardenOfWaves; c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := topographyTracker; c.triggeredAbilities.size == 1 && !c.staticAbilities.isEmpty && c.modellingError?.isNone)

#guard #[
  (aclazotzDeepestBetrayal, "Aclazotz, Deepest Betrayal"),
  (animPakalThousandthMoon, "Anim Pakal, Thousandth Moon"),
  (bringerOfTheLastGift, "Bringer of the Last Gift"),
  (contestedGameBall, "Contested Game Ball"),
  (cosmiumConfluence, "Cosmium Confluence"),
  (curatorOfSunsCreation, "Curator of Sun's Creation"),
  (deepfathomEcho, "Deepfathom Echo"),
  (fabricationFoundry, "Fabrication Foundry"),
  (ghaltaStampedeTyrant, "Ghalta, Stampede Tyrant"),
  (huntersBlowgun, "Hunter's Blowgun"),
  (intiSeneschalOfTheSun, "Inti, Seneschal of the Sun"),
  (intrepidPaleontologist, "Intrepid Paleontologist"),
  (jadeSeedstones, "Jade Seedstones"),
  (jadelightSpelunker, "Jadelight Spelunker"),
  (kutzilsFlanker, "Kutzil's Flanker"),
  (magmaticGalleon, "Magmatic Galleon"),
  (malcolmAlluringScoundrel, "Malcolm, Alluring Scoundrel"),
  (marketGnome, "Market Gnome"),
  (matzalantliTheGreatDoor, "Matzalantli, the Great Door"),
  (merfolkCaveDiver, "Merfolk Cave-Diver"),
  (moltenCollapse, "Molten Collapse"),
  (nicanzilCurrentConductor, "Nicanzil, Current Conductor"),
  (ojerAxonilDeepestMight, "Ojer Axonil, Deepest Might"),
  (ojerKaslemDeepestGrowth, "Ojer Kaslem, Deepest Growth"),
  (ojerPakpatiqDeepestEpoch, "Ojer Pakpatiq, Deepest Epoch"),
  (ojerTaqDeepestFoundation, "Ojer Taq, Deepest Foundation"),
  (preacherOfTheSchism, "Preacher of the Schism"),
  (quintoriusKand, "Quintorius Kand"),
  (spelunking, "Spelunking"),
  (starvingRevenant, "Starving Revenant"),
  (tarriansJournal, "Tarrian's Journal"),
  (theBelligerent, "The Belligerent"),
  (theEnigmaJewel, "The Enigma Jewel"),
  (theEverflowingWell, "The Everflowing Well"),
  (theMillenniumCalendar, "The Millennium Calendar"),
  (throneOfTheGrimCaptain, "Throne of the Grim Captain"),
  (tishanasTidebinder, "Tishana's Tidebinder"),
  (twistsAndTurns, "Twists and Turns"),
  (unstableGlyphbridge, "Unstable Glyphbridge"),
  (blueLoyalRaptor, "Blue, Loyal Raptor"),
  (compySwarm, "Compy Swarm"),
  (crestingMosasaurus, "Cresting Mosasaurus"),
  (dinoDna, "Dino DNA"),
  (ellieAndAlanPaleontologists, "Ellie and Alan, Paleontologists"),
  (grimGiganotosaurus, "Grim Giganotosaurus"),
  (henryWuInGenGeneticist, "Henry Wu, InGen Geneticist"),
  (huntingVelociraptor, "Hunting Velociraptor"),
  (ianMalcolmChaotician, "Ian Malcolm, Chaotician"),
  (indominusRexAlpha, "Indominus Rex, Alpha"),
  (indoraptorThePerfectHybrid, "Indoraptor, the Perfect Hybrid"),
  (lifeFindsAWay, "Life Finds a Way"),
  (owenGradyRaptorTrainer, "Owen Grady, Raptor Trainer"),
  (permissionDenied, "Permission Denied"),
  (savageOrder, "Savage Order"),
  (spittingDilophosaurus, "Spitting Dilophosaurus"),
  (swoopingPteranodon, "Swooping Pteranodon"),
  (welcomeTo, "Welcome to . . ."),
  (aragornCompanyLeader, "Aragorn, Company Leader"),
  (bewitchingLeechcraft, "Bewitching Leechcraft"),
  (callOfTheRing, "Call of the Ring"),
  (castIntoTheFire, "Cast into the Fire"),
  (delightedHalfling, "Delighted Halfling"),
  (eowynFearlessKnight, "Éowyn, Fearless Knight"),
  (faramirPrinceOfIthilien, "Faramir, Prince of Ithilien"),
  (firesOfMountDoom, "Fires of Mount Doom"),
  (forgeAnew, "Forge Anew"),
  (frodoDeterminedHero, "Frodo, Determined Hero"),
  (frodoSauronsBane, "Frodo, Sauron's Bane"),
  (gandalfTheWhite, "Gandalf the White"),
  (goldberryRiverDaughter, "Goldberry, River-Daughter"),
  (gollumSchemingGuide, "Gollum, Scheming Guide"),
  (grishnakhBrashInstigator, "Grishnákh, Brash Instigator"),
  (hewTheEntwood, "Hew the Entwood"),
  (isildursFatefulStrike, "Isildur's Fateful Strike"),
  (kingOfTheOathbreakers, "King of the Oathbreakers"),
  (longListOfTheEnts, "Long List of the Ents"),
  (merryEsquireOfRohan, "Merry, Esquire of Rohan"),
  (mountDoom, "Mount Doom"),
  (orcishBowmasters, "Orcish Bowmasters"),
  (phialOfGaladriel, "Phial of Galadriel"),
  (pippinGuardOfTheCitadel, "Pippin, Guard of the Citadel"),
  (riseOfTheWitchKing, "Rise of the Witch-king"),
  (sauronTheNecromancer, "Sauron, the Necromancer"),
  (sharkeyTyrantOfTheShire, "Sharkey, Tyrant of the Shire"),
  (shelobChildOfUngoliant, "Shelob, Child of Ungoliant"),
  (smeagolHelpfulGuide, "Sméagol, Helpful Guide"),
  (theOneRing, "The One Ring"),
  (youCannotPass, "You Cannot Pass!"),
  (abyssalPersecutor, "Abyssal Persecutor"),
  (boseijuWhoSheltersAll, "Boseiju, Who Shelters All"),
  (callForAid, "Call for Aid"),
  (cirdanTheShipwright, "Círdan the Shipwright"),
  (courageousResolve, "Courageous Resolve"),
  (elrondOfTheWhiteCouncil, "Elrond of the White Council"),
  (erestorOfTheCouncil, "Erestor of the Council"),
  (fealtyToTheRealm, "Fealty to the Realm"),
  (feastingHobbit, "Feasting Hobbit"),
  (fellBeastsShriek, "Fell Beast's Shriek"),
  (fieldTestedFryingPan, "Field-Tested Frying Pan"),
  (gandalfOfTheSecretFire, "Gandalf of the Secret Fire"),
  (gollumObsessedStalker, "Gollum, Obsessed Stalker"),
  (hammerheim, "Hammerheim"),
  (hithlainRope, "Hithlain Rope"),
  (knollspineDragon, "Knollspine Dragon"),
  (korHaven, "Kor Haven"),
  (lobeliaDefenderOfBagEnd, "Lobelia, Defender of Bag End"),
  (mirkwoodTrapper, "Mirkwood Trapper"),
  (modelOfUnity, "Model of Unity"),
  (monstrosityOfTheLake, "Monstrosity of the Lake"),
  (nazgulBattleMace, "Nazgûl Battle-Mace"),
  (olorinsSearingLight, "Olórin's Searing Light"),
  (pillarOfTheParuns, "Pillar of the Paruns"),
  (sailIntoTheWest, "Sail into the West"),
  (seasonsPast, "Seasons Past"),
  (sorcerousSquall, "Sorcerous Squall"),
  (stonehewerGiant, "Stonehewer Giant"),
  (theOzolith, "The Ozolith"),
  (timberProtector, "Timber Protector"),
  (trapTheTrespassers, "Trap the Trespassers"),
  (treasureNabber, "Treasure Nabber"),
  (urborg, "Urborg"),
  (visionsOfGlory, "Visions of Glory"),
  (wellOfLostDreams, "Well of Lost Dreams"),
  (acesBaseballBat, "Ace's Baseball Bat"),
  (claraOswald, "Clara Oswald"),
  (cowardKiller, "Coward"),
  (cybermenSquadron, "Cybermen Squadron"),
  (davrosDalekCreator, "Davros, Dalek Creator"),
  (displacedDinosaurs, "Displaced Dinosaurs"),
  (dontBlink, "Don't Blink"),
  (gallifreyFallsNoMore, "Gallifrey Falls"),
  (humanTimeLordMetaCrisis, "Human–Time Lord Meta-Crisis"),
  (idrisSoulOfTheTardis, "Idris, Soul of the TARDIS"),
  (karvanistaLoyalLupari, "Karvanista, Loyal Lupari"),
  (meTheImmortal, "Me, the Immortal"),
  (oodSphere, "Ood Sphere"),
  (outOfTime, "Out of Time"),
  (psychicPaper, "Psychic Paper"),
  (riverSong, "River Song"),
  (singingTowersOfDarillium, "Singing Towers of Darillium"),
  (tardis, "TARDIS"),
  (templeOfAtropos, "Temple of Atropos"),
  (theDoctorsTomb, "The Doctor's Tomb"),
  (theEighthDoctor, "The Eighth Doctor"),
  (theFourthDoctor, "The Fourth Doctor"),
  (theMasterMultiplied, "The Master, Multiplied"),
  (theMoment, "The Moment"),
  (thePandorica, "The Pandorica"),
  (theSeventhDoctor, "The Seventh Doctor"),
  (theTenthDoctor, "The Tenth Doctor"),
  (theToymakersTrap, "The Toymaker's Trap"),
  (theTwelfthDoctor, "The Twelfth Doctor"),
  (theValeyard, "The Valeyard"),
  (theWarDoctor, "The War Doctor"),
  (twiceUponATime, "Twice Upon a Time"),
  (weepingAngel, "Weeping Angel"),
  (agathaOfTheVileCauldron, "Agatha of the Vile Cauldron"),
  (agathasSoulCauldron, "Agatha's Soul Cauldron"),
  (ashiokWickedManipulator, "Ashiok, Wicked Manipulator"),
  (backForSeconds, "Back for Seconds"),
  (belunaGrandsquall, "Beluna Grandsquall"),
  (beseechTheMirror, "Beseech the Mirror"),
  (braveTheWilds, "Brave the Wilds"),
  (breakTheSpell, "Break the Spell"),
  (candyGrapple, "Candy Grapple"),
  (curseOfTheWerefox, "Curse of the Werefox"),
  (faerieSlumberParty, "Faerie Slumber Party"),
  (farsightRitual, "Farsight Ritual"),
  (feralEncounter, "Feral Encounter"),
  (hyldaOfTheIcyCrown, "Hylda of the Icy Crown"),
  (iceOut, "Ice Out"),
  (imodaneThePyrohammer, "Imodane, the Pyrohammer"),
  (johannApprenticeSorcerer, "Johann, Apprentice Sorcerer"),
  (lichKnightsConquest, "Lich-Knights' Conquest"),
  (notDeadAfterAll, "Not Dead After All"),
  (rowanScionOfWar, "Rowan, Scion of War"),
  (sharaeOfNumbingDepths, "Sharae of Numbing Depths"),
  (solitarySanctuary, "Solitary Sanctuary"),
  (specterOfMortality, "Specter of Mortality"),
  (talionTheKindlyLord, "Talion, the Kindly Lord"),
  (tangledColony, "Tangled Colony"),
  (theEnd, "The End"),
  (thunderousDebut, "Thunderous Debut"),
  (torchTheTower, "Torch the Tower"),
  (virtueOfKnowledge, "Virtue of Knowledge"),
  (virtueOfStrength, "Virtue of Strength"),
  (willScionOfPeace, "Will, Scion of Peace"),
  (yennaRedtoothRegent, "Yenna, Redtooth Regent"),
  (alelaCunningConqueror, "Alela, Cunning Conqueror"),
  (archmageOfEchoes, "Archmage of Echoes"),
  (auraGnarlid, "Aura Gnarlid"),
  (blightwingBandit, "Blightwing Bandit"),
  (brenardGingerSculptor, "Brenard, Ginger Sculptor"),
  (carefulCultivation, "Careful Cultivation"),
  (courtOfArdenvale, "Court of Ardenvale"),
  (courtOfEmbereth, "Court of Embereth"),
  (courtOfGarenbrig, "Court of Garenbrig"),
  (courtOfLocthwain, "Court of Locthwain"),
  (courtOfVantress, "Court of Vantress"),
  (ellivereOfTheWildCourt, "Ellivere of the Wild Court"),
  (gylwainCastingDirector, "Gylwain, Casting Director"),
  (haloForager, "Halo Forager"),
  (indomitableMight, "Indomitable Might"),
  (korvoldGleefulGlutton, "Korvold, Gleeful Glutton"),
  (liberatedLivestock, "Liberated Livestock"),
  (retether, "Retether"),
  (shadowPuppeteers, "Shadow Puppeteers"),
  (tegwyllDukeOfSplendor, "Tegwyll, Duke of Splendor"),
  (tegwyllsScouring, "Tegwyll's Scouring"),
  (throneOfEldraine, "Throne of Eldraine"),
  (timberPaladin, "Timber Paladin"),
  (titheTaker, "Tithe Taker"),
  (aggravatedAssault, "Aggravated Assault"),
  (bloodMoon, "Blood Moon"),
  (compulsion, "Compulsion"),
  (curiosity, "Curiosity"),
  (darkTutelage, "Dark Tutelage"),
  (dragonMantle, "Dragon Mantle"),
  (forcedFruition, "Forced Fruition"),
  (gravePact, "Grave Pact"),
  (greaterAuramancy, "Greater Auramancy"),
  (griffinAerie, "Griffin Aerie"),
  (groundSeal, "Ground Seal"),
  (hatchingPlans, "Hatching Plans"),
  (karmicJustice, "Karmic Justice"),
  (knightlyValor, "Knightly Valor"),
  (leylineOfAbundance, "Leyline of Abundance"),
  (leylineOfAnticipation, "Leyline of Anticipation"),
  (leylineOfLightning, "Leyline of Lightning"),
  (naturesWill, "Nature's Will"),
  (necropotence, "Necropotence"),
  (oppression, "Oppression"),
  (phyrexianUnlife, "Phyrexian Unlife"),
  (pollutedBonds, "Polluted Bonds"),
  (prismaticOmen, "Prismatic Omen"),
  (raidBombardment, "Raid Bombardment"),
  (repercussion, "Repercussion"),
  (seasonOfGrowth, "Season of Growth"),
  (smotheringTithe, "Smothering Tithe"),
  (sneakAttack, "Sneak Attack"),
  (spreadingSeas, "Spreading Seas")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := aclazotzDeepestBetrayal; c.otherFace.any (fun b => b.name == "Temple of the Dead") && c.modellingError?.isNone) &&
  (let c := ojerAxonilDeepestMight; c.otherFace.any (fun b => b.name == "Temple of Power") && c.modellingError?.isNone) &&
  (let c := ojerTaqDeepestFoundation; c.otherFace.any (fun b => b.name == "Temple of Civilization") && c.modellingError?.isNone) &&
  (let c := ojerPakpatiqDeepestEpoch; c.otherFace.any (fun b => b.name == "Temple of Cyclical Time") && c.modellingError?.isNone) &&
  (let c := ojerKaslemDeepestGrowth; c.otherFace.any (fun b => b.name == "Temple of Cultivation") && c.modellingError?.isNone) &&
  (let c := theEnigmaJewel; c.keywords.any (fun | .craft .. => true | _ => false) && c.otherFace.any (fun b => b.name == "Locus of Enlightenment") && c.modellingError?.isNone) &&
  (let c := throneOfTheGrimCaptain; c.keywords.any (fun | .craft .. => true | _ => false) && c.otherFace.any (fun b => b.name == "The Grim Captain") && c.modellingError?.isNone) &&
  (let c := tarriansJournal; c.otherFace.any (fun b => b.name == "The Tomb of Aclazotz") && c.modellingError?.isNone) &&
  (let c := matzalantliTheGreatDoor; c.otherFace.any (fun b => b.name == "The Core") && c.modellingError?.isNone) &&
  (let c := unstableGlyphbridge; c.keywords.any (fun | .craft .. => true | _ => false) && c.otherFace.any (fun b => b.name == "Sandswirl Wanderglyph") && c.modellingError?.isNone) &&
  (let c := theMillenniumCalendar; c.triggeredAbilities.size == 2 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := tishanasTidebinder; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := twistsAndTurns; !c.staticAbilities.isEmpty && c.otherFace.any (fun b => b.name == "Mycoid Maze") && c.modellingError?.isNone) &&
  (let c := welcomeTo; c.hasSubtype .saga && c.otherFace.any (fun b => b.name == "Jurassic Park") && c.modellingError?.isNone) &&
  (let c := blueLoyalRaptor; c.keywords.any (fun | .partnerWith _ => true | _ => false) && !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := indominusRexAlpha; !c.staticAbilities.isEmpty && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := ianMalcolmChaotician; c.triggeredAbilities.size == 1 && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := henryWuInGenGeneticist; c.staticAbilities.size == 2 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := crestingMosasaurus; c.keywords.any (fun | .emerge .. => true | _ => false) && c.modellingError?.isNone) &&
  (let c := indoraptorThePerfectHybrid; KeywordAbility.hasBloodthirstX c.keywords && c.modellingError?.isNone) &&
  (let c := isildursFatefulStrike; c.isLegendaryInstant && c.modellingError?.isNone) &&
  (let c := theOneRing; c.hasSimpleKeyword .indestructible && c.triggeredAbilities.size == 2 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := gandalfTheWhite; c.hasSimpleKeyword .flash && !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := forgeAnew; c.triggeredAbilities.size == 1 && !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := sauronTheNecromancer; c.hasSimpleKeyword .menace && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := shelobChildOfUngoliant; !c.staticAbilities.isEmpty && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := kingOfTheOathbreakers; c.hasSimpleKeyword .flying && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := sharkeyTyrantOfTheShire; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := goldberryRiverDaughter; c.activatedAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := gollumSchemingGuide; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := longListOfTheEnts; c.hasSubtype .saga && c.modellingError?.isNone) &&
  (let c := castIntoTheFire; c.isModal && c.modellingError?.isNone) &&
  (let c := cirdanTheShipwright; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := elrondOfTheWhiteCouncil; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := fealtyToTheRealm; c.isAura && !c.staticAbilities.isEmpty && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := feastingHobbit; c.keywords.any (fun | .counted .devourFood 3 => true | _ => false) && c.modellingError?.isNone) &&
  (let c := gandalfOfTheSecretFire; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := boseijuWhoSheltersAll; c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := pillarOfTheParuns; c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := stonehewerGiant; c.hasSimpleKeyword .vigilance && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := fellBeastsShriek; c.keywords.any (fun | .playtest (.spliceInstantOrSorcery _) => true | _ => false) && c.modellingError?.isNone) &&
  (let c := theOzolith; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := claraOswald; c.hasSimpleKeyword (.mechanic .doctorsCompanion) && c.rulebreaker? == some .chooseCommanderColor && c.modellingError?.isNone) &&
  (let c := theTenthDoctor; c.hasSubtype .timeLord && c.hasSubtype .doctor && c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := cowardKiller; c.name == "Coward" && c.combinedName == "Coward // Killer" && c.splitFace.isSome && c.modellingError?.isNone) &&
  (let c := gallifreyFallsNoMore; c.name == "Gallifrey Falls" && c.combinedName == "Gallifrey Falls // No More" && c.splitFace.isSome && c.hasSimpleKeyword (.mechanic .fuse) && c.modellingError?.isNone) &&
  (let c := karvanistaLoyalLupari; c.adventure.any (fun a => a.name == "Lupari Shield") && c.modellingError?.isNone) &&
  (let c := twiceUponATime; c.adventure.any (fun a => a.name == "Unlikely Meeting") && c.modellingError?.isNone) &&
  (let c := theValeyard; !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := meTheImmortal; !c.staticAbilities.isEmpty && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := riverSong; !c.staticAbilities.isEmpty && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := theMasterMultiplied; c.hasSimpleKeyword .myriad && !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := weepingAngel; c.hasSimpleKeyword .flash && c.hasSimpleKeyword .vigilance && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := psychicPaper; c.isEquipment && !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := humanTimeLordMetaCrisis; c.types.contains .phenomenon && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := templeOfAtropos; c.types.contains .plane && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := agathasSoulCauldron; c.staticAbilities.size == 2 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := ashiokWickedManipulator; c.isPlaneswalker && c.staticAbilities.size == 1 && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := beseechTheMirror; c.hasBargain && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := braveTheWilds; c.hasBargain && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := iceOut; c.hasBargain && !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := torchTheTower; c.hasBargain && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := beanstalkWurm; c.adventure.any (fun a => a.name == "Plant Beans") && c.modellingError?.isNone) &&
  (let c := belunaGrandsquall; c.adventure.any (fun a => a.name == "Seek Thrills") && !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := virtueOfStrength; c.adventure.any (fun a => a.name == "Garenbrig Growth") && !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := virtueOfKnowledge; c.adventure.any (fun a => a.name == "Vantress Visions") && !c.staticAbilities.isEmpty && c.modellingError?.isNone) &&
  (let c := rowanScionOfWar; c.hasSimpleKeyword .menace && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := willScionOfPeace; c.hasSimpleKeyword .vigilance && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := imodaneThePyrohammer; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := hyldaOfTheIcyCrown; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := sharaeOfNumbingDepths; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := solitarySanctuary; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := talionTheKindlyLord; c.hasSimpleKeyword .flying && !c.staticAbilities.isEmpty && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := yennaRedtoothRegent; c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := alelaCunningConqueror; c.hasSimpleKeyword .flying && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := archmageOfEchoes; c.hasSimpleKeyword .flying && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := blightwingBandit; c.hasSimpleKeyword .flying && c.hasSimpleKeyword .deathtouch && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := carefulCultivation; c.isAura && c.staticAbilities.size == 2 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := courtOfArdenvale; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := courtOfVantress; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := ellivereOfTheWildCourt; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := haloForager; c.hasSimpleKeyword .flying && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := indomitableMight; c.isAura && c.hasSimpleKeyword .flash && c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := korvoldGleefulGlutton; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := liberatedLivestock; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := retether; c.isSorcery && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := tegwyllsScouring; c.isSorcery && c.staticAbilities.size == 1 && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := throneOfEldraine; c.staticAbilities.size == 1 && c.activatedAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := timberPaladin; c.staticAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := titheTaker; c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := aggravatedAssault; c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := bloodMoon; c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := gravePact; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := groundSeal; c.triggeredAbilities.size == 1 && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := karmicJustice; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := leylineOfAbundance; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := leylineOfAnticipation; c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := necropotence; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := phyrexianUnlife; c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := prismaticOmen; c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := raidBombardment; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := smotheringTithe; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := sneakAttack; c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := spreadingSeas; c.isAura && c.staticAbilities.size == 2 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := abundantHarvest; c.isSorcery && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := almsCollector; c.hasSimpleKeyword .flash && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := ashlingThePilgrim; c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := calixDestinysHand; c.isPlaneswalker && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := commodoreGuff; c.isPlaneswalker && c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := custodiSquire; c.hasSimpleKeyword .flying && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := demonlordBelzenlok; c.hasSimpleKeyword .flying && c.hasSimpleKeyword .trample && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := entourageOfTrest; c.triggeredAbilities.size == 1 && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := faerieArtisans; c.hasSimpleKeyword .flying && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := firemindVessel; c.staticAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := gideonJura; c.isPlaneswalker && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := guffRewritesHistory; c.isInstant && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := harshMercy; c.isSorcery && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := interplanarBeacon; c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := jaceMirrorMage; c.isPlaneswalker && c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := leoriSparktouchedHunter; c.hasSimpleKeyword .flying && c.hasSimpleKeyword .vigilance && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := mindsAglow; c.isSorcery && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := oathOfTeferi; c.triggeredAbilities.size == 1 && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := odricMasterTactician; c.hasSimpleKeyword .firstStrike && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := omnathLocusOfMana; c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := semestersEnd; c.isInstant && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := sowerOfDiscord; c.hasSimpleKeyword .flying && c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := teferiTemporalArchmage; c.isPlaneswalker && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := teyoGeometricTactician; c.isPlaneswalker && c.activatedAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := theChainVeil; c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := theWanderer; c.isPlaneswalker && c.staticAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := tromokratis; c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := zhulodokVoidGorger; c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := zilorthaStrengthIncarnate; c.hasSimpleKeyword .trample && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := animistsMight; c.isSorcery && c.staticAbilities.size == 1 && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := arniMetalbrow; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := ayarasOathsworn; c.hasSimpleKeyword .menace && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := calixGuidedByFate; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := coppercoatVanguard; c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := deification; c.staticAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := feastOfTheVictoriousDead; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := kioraSovereignOfTheDeep; c.hasSimpleKeyword .vigilance && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := nahiriForgedInFury; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := nahirisResolve; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := narsetEnlightenedExile; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := nashiMoonsLegacy; c.hasSimpleKeyword .menace && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := nissaResurgentAnimist; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := nivMizzetSupreme; c.hasSimpleKeyword .flying && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := obNixilisCaptiveKingpin; c.hasSimpleKeyword .flying && c.hasSimpleKeyword .trample && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := roccoStreetChef; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := sparkRupture; c.triggeredAbilities.size == 1 && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := tazriStalwartSurvivor; c.staticAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := tolarianContempt; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := tranquilFrillback; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := tyvarTheBellicose; c.triggeredAbilities.size == 1 && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := undercityUpheaval; c.isSorcery && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := vesuvanDrifter; c.hasSimpleKeyword .flying && c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := angelOfSalvation; c.hasSimpleKeyword .flash && c.hasSimpleKeyword .convoke && c.hasSimpleKeyword .flying && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := chantOfVituGhazi; c.isInstant && c.hasSimpleKeyword .convoke && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := conclaveSledgeCaptain; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := fracturedPowerstone; c.activatedAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := gimbalGremlinProdigy; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := haakonStromgaldScourge; c.staticAbilities.size == 2 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := ichorElixir; c.staticAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := ionStorm; c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := knightsOfTheBlackRose; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := rashmiAndRagavan; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := chaoticAether; c.hasType .phenomenon && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := glimmervoidBasin; c.hasType .plane && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := inysHaen; c.hasType .plane && c.triggeredAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := naktamun; c.hasType .plane && c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := nornsSeedcore; c.hasType .plane && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := selesnyaLoftGardens; c.hasType .plane && c.staticAbilities.size == 2 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := spatialMerging; c.hasType .phenomenon && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := stensia; c.hasType .plane && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := theFertileLandsOfSaulvinia; c.hasType .plane && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := theGreatAerie; c.hasType .plane && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := thePit; c.hasType .plane && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := unyaro; c.hasType .plane && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := valorsReach; c.hasType .plane && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := aegarTheFreezingFlame; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := atrisOracleOfHalfTruths; c.hasSimpleKeyword .menace && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := baralChiefOfCompliance; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := firesongAndSunspeaker; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := gyrudaDoomOfDepths; c.keywords.contains (.companion .evenManaValues) && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := imotiCelebrantOfBounty; c.hasSimpleKeyword .cascade && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := jinGitaxiasCoreAugur; c.hasSimpleKeyword .flash && c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := kaheeraTheOrphanguard; c.hasSimpleKeyword .vigilance && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := kroxaTitanOfDeathsHunger; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := lathielTheBounteousDawn; c.hasSimpleKeyword .lifelink && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := lurrusOfTheDreamDen; c.keywords.contains (.companion (.permanentMvAtMost 2)) && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := lutriTheSpellchaser; c.keywords.contains (.companion .nonlandDistinctNames) && c.hasSimpleKeyword .flash && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := oboshThePreypiercer; c.keywords.contains (.companion .oddManaValuesOrLand) && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := shannaSisaysLegacy; c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := squeeTheImmortal; c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := taigamOjutaiMaster; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := umoriTheCollector; c.keywords.contains (.companion .nonlandShareCardType) && c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := zirdaTheDawnwaker; c.keywords.contains (.companion .permanentsHaveActivatedAbility) && c.staticAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := breachTheMultiverse; c.isSorcery && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := dranaAndLinvala; c.hasSimpleKeyword .flying && c.hasSimpleKeyword .vigilance && c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := eleshNorn; c.hasSimpleKeyword .vigilance && c.otherFace.isSome && c.modellingError?.isNone) &&
  (let c := hoardingBroodlord; c.hasSimpleKeyword .convoke && c.hasSimpleKeyword .flying && c.triggeredAbilities.size == 1 && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := ingaAndEsika; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := invasionOfAlara; c.hasType .battle && c.hasSubtype .siege && c.otherFace.isSome && c.otherFace.any (fun b => b.staticAbilities.contains (.characteristicDefining (.setColors (ColorSet.ofList Color.all)))) && c.modellingError?.isNone) &&
  (let c := invasionOfNewPhyrexia; c.hasType .battle && c.hasSubtype .siege && c.otherFace.isSome && c.modellingError?.isNone) &&
  (let c := invasionOfTarkir; c.hasType .battle && c.hasSubtype .siege && c.otherFace.isSome && c.modellingError?.isNone) &&
  (let c := jinGitaxias; c.keywords.any (fun | .ward _ => true | _ => false) && c.otherFace.isSome && c.modellingError?.isNone) &&
  (let c := knightErrantOfEos; c.hasSimpleKeyword .convoke && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := mirrorShieldHoplite; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := omnathLocusOfAll; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := seeDouble; c.isInstant && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := sheoldred; c.hasSimpleKeyword .menace && c.otherFace.isSome && c.modellingError?.isNone) &&
  (let c := urabrask; c.hasSimpleKeyword .firstStrike && c.otherFace.isSome && c.modellingError?.isNone) &&
  (let c := vorinclex; c.hasSimpleKeyword .trample && c.hasSimpleKeyword .reach && c.otherFace.isSome && c.modellingError?.isNone) &&
  (let c := wrennAndRealmbreaker; c.hasType .planeswalker && c.staticAbilities.size == 1 && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := zurgoAndOjutai; c.hasSimpleKeyword .flying && c.hasSimpleKeyword .haste && c.triggeredAbilities.size == 1 && c.modellingError?.isNone)

#guard
  (let c := angelOfFlightAlabaster; c.hasSimpleKeyword .flying && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := avacynsCollar; c.isEquipment && c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := barterInBlood; c.isSorcery && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := bondsOfFaith; c.isAura && c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := divineReckoning; c.isSorcery && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := falkenrathAristocrat; c.hasSimpleKeyword .flying && c.hasSimpleKeyword .haste && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := geistOfSaintTraft; c.keywords.contains (.hexproof none) && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := gutterGrime; c.hasType .enchantment && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := havengulLich; c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := immerwolf; c.hasSimpleKeyword (.mechanic .intimidate) && c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := moonmist; c.isInstant && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := pastInFlames; c.isSorcery && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := seance; c.hasType .enchantment && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := stromkirkCaptain; c.hasSimpleKeyword .firstStrike && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := vesselOfEndlessRest; c.hasType .artifact && c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone)

#guard
  (let c := accursedWitch; c.otherFace.isSome && c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := avacynsJudgment; c.isSorcery && c.keywords.any (fun | .madness _ => true | _ => false) && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := brainInAJar; c.hasType .artifact && c.activatedAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := briarbridgePatrol; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := burnFromWithin; c.isSorcery && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := declarationInStone; c.isSorcery && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := epiphanyAtTheDrownyard; c.isInstant && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := goldnightCastigator; c.hasSimpleKeyword .flying && c.hasSimpleKeyword .haste && c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := invasiveSurgery; c.isInstant && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := nahirisWrath; c.isSorcery && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := permeatingMass; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := pickTheBrain; c.isSorcery && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := prizedAmalgam; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := relentlessDead; c.hasSimpleKeyword .menace && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := sinProdder; c.hasSimpleKeyword .menace && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := sorinGrimNemesis; c.hasType .planeswalker && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := startledAwake; c.isSorcery && c.otherFace.isSome && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := ulrichOfTheKrallenhorde; c.otherFace.isSome && c.triggeredAbilities.size == 2 && c.modellingError?.isNone)

#guard
  (let c := eleshNornMotherOfMachines; c.hasSimpleKeyword .vigilance && c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := encroachingMycosynth; c.hasType .artifact && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := jaceThePerfectedMind; c.hasType .planeswalker && c.hasSimpleKeyword (.mechanic .compleated) && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := lukkaBoundToRuin; c.hasType .planeswalker && c.hasSimpleKeyword (.mechanic .compleated) && c.manaValue == 5 && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := nahiriTheUnforgiving; c.hasType .planeswalker && c.hasSimpleKeyword (.mechanic .compleated) && c.manaValue == 4 && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := nissaAscendedAnimist; c.hasType .planeswalker && c.hasSimpleKeyword (.mechanic .compleated) && c.manaValue == 7 && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := meliraTheLivingCure; c.staticAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := phyrexianVindicator; c.hasSimpleKeyword .flying && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := phyrexianObliterator; c.hasSimpleKeyword .trample && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := theEternalWanderer; c.hasType .planeswalker && c.subtypes.isEmpty && c.staticAbilities.size == 1 && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := kaitoDancingShadow; c.hasType .planeswalker && c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := kayaIntangibleSlayer; c.hasType .planeswalker && c.keywords.contains (.hexproof none) && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := skrelvDefectorMite; c.keywords.contains (.toxic 1) && c.staticAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := riaIvorBaneOfBladehold; c.hasSimpleKeyword (.mechanic .battleCry) && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := mondrakGloryDominus; c.staticAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := greenSunsTwilight; c.isSorcery && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := expandTheSphere; c.isSorcery && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := goliathHatchery; c.hasType .enchantment && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := kinzuOfTheBleakCoven; c.hasSimpleKeyword .flying && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := bladeholdWarWhip; c.isEquipment && c.hasSimpleKeyword (.mechanic .forMirrodin) && c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := mirranSafehouse; c.hasType .artifact && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := monumentToPerfection; c.hasType .artifact && c.activatedAbilities.size == 2 && c.modellingError?.isNone)

/-! ### Phyrexia: All Will Be One Commander (ONC) spot checks -/

#guard #[
  (adrianaCaptainOfTheGuard, "Adriana, Captain of the Guard"),
  (blightMamba, "Blight Mamba"),
  (callTheCoppercoats, "Call the Coppercoats"),
  (caressOfPhyrexia, "Caress of Phyrexia"),
  (carrionCall, "Carrion Call"),
  (chissGoriaForgeTyrant, "Chiss-Goria, Forge Tyrant"),
  (contaminantGrafter, "Contaminant Grafter"),
  (elspethTirel, "Elspeth Tirel"),
  (gethsSummons, "Geth's Summons"),
  (glimmerLens, "Glimmer Lens"),
  (glissasRetriever, "Glissa's Retriever"),
  (glisteningSphere, "Glistening Sphere"),
  (goldwardensGambit, "Goldwardens' Gambit"),
  (graftedExoskeleton, "Grafted Exoskeleton"),
  (harmoniousArchon, "Harmonious Archon"),
  (hateMirage, "Hate Mirage"),
  (hexplateWallbreaker, "Hexplate Wallbreaker"),
  (ichorRats, "Ichor Rats"),
  (ichorclawMyr, "Ichorclaw Myr"),
  (ixhelScionOfAtraxa, "Ixhel, Scion of Atraxa"),
  (jorKadeenThePrevailer, "Jor Kadeen, the Prevailer"),
  (kembasBanner, "Kemba's Banner"),
  (loxodonWarhammer, "Loxodon Warhammer"),
  (mercilessEviction, "Merciless Eviction"),
  (mirageMockery, "Mirage Mockery"),
  (monumentalCorruption, "Monumental Corruption"),
  (mycosynthFiend, "Mycosynth Fiend"),
  (neyaliSunsVanguard, "Neyali, Suns' Vanguard"),
  (nornsDecree, "Norn's Decree"),
  (otharriSunsGlory, "Otharri, Suns' Glory"),
  (phantomGeneral, "Phantom General"),
  (phyresisOutbreak, "Phyresis Outbreak"),
  (phyrexianSwarmlord, "Phyrexian Swarmlord"),
  (pravaOfTheSteelLegion, "Prava of the Steel Legion"),
  (roarOfResistance, "Roar of Resistance"),
  (skyhunterStrikeForce, "Skyhunter Strike Force"),
  (synthesisPod, "Synthesis Pod"),
  (urtetRemnantOfMemnarch, "Urtet, Remnant of Memnarch"),
  (viridianCorrupter, "Viridian Corrupter"),
  (vishgrazTheDoomhive, "Vishgraz, the Doomhive"),
  (vulshokFactory, "Vulshok Factory"),
  (wurmquake, "Wurmquake")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := ixhelScionOfAtraxa; c.hasSimpleKeyword .flying && c.hasSimpleKeyword .vigilance && c.keywords.contains (.toxic 2) && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := neyaliSunsVanguard; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := vishgrazTheDoomhive; c.hasSimpleKeyword .menace && c.keywords.contains (.toxic 1) && c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := otharriSunsGlory; c.hasSimpleKeyword .flying && c.hasSimpleKeyword .lifelink && c.hasSimpleKeyword .haste && c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := chissGoriaForgeTyrant; c.hasSimpleKeyword .flying && c.hasSimpleKeyword .haste && c.keywords.any (fun | .affinity _ => true | _ => false) && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := goldwardensGambit; c.isSorcery && c.keywords.any (fun | .affinity _ => true | _ => false) && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := synthesisPod; c.hasType .artifact && c.manaValue == 4 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := wurmquake; c.isSorcery && c.keywords.any (fun | .flashback _ => true | _ => false) && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := mirageMockery; c.isSorcery && c.keywords.any (fun | .entwine _ => true | _ => false) && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := callTheCoppercoats; c.isInstant && c.manaValue == 3 && c.staticAbilities.size == 1 && c.spellEffect.isSome && c.modellingError?.isNone) &&
  (let c := elspethTirel; c.hasType .planeswalker && c.loyalty == some 4 && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := graftedExoskeleton; c.isEquipment && c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := hexplateWallbreaker; c.isEquipment && c.hasSimpleKeyword (.mechanic .forMirrodin) && c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := glimmerLens; c.isEquipment && c.hasSimpleKeyword (.mechanic .forMirrodin) && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := nornsDecree; c.hasType .enchantment && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := roarOfResistance; c.hasType .enchantment && c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := skyhunterStrikeForce; c.hasSimpleKeyword .flying && c.hasSimpleKeyword (.mechanic .melee) && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := urtetRemnantOfMemnarch; c.hasType .artifact && c.hasType .creature && c.activatedAbilities.size == 1 && c.triggeredAbilities.size == 2 && c.modellingError?.isNone)

/-! ### Dominaria Remastered (DMR) spot checks -/

#guard #[
  (arboria, "Arboria"),
  (arcadesSabboth, "Arcades Sabboth"),
  (arcanisTheOmnipotent, "Arcanis the Omnipotent"),
  (battlefieldScrounger, "Battlefield Scrounger"),
  (bodySnatcher, "Body Snatcher"),
  (chainerDementiaMaster, "Chainer, Dementia Master"),
  (circularLogic, "Circular Logic"),
  (coalStoker, "Coal Stoker"),
  (congregate, "Congregate"),
  (crawlspace, "Crawlspace"),
  (crypticGateway, "Cryptic Gateway"),
  (dampingSphere, "Damping Sphere"),
  (deadwoodTreefolk, "Deadwood Treefolk"),
  (dodecapod, "Dodecapod"),
  (dralnusCrusade, "Dralnu's Crusade"),
  (elvishSpiritGuide, "Elvish Spirit Guide"),
  (faadiyahSeer, "Fa'adiyah Seer"),
  (facelessButcher, "Faceless Butcher"),
  (fleshReaver, "Flesh Reaver"),
  (floodgate, "Floodgate"),
  (gamekeeper, "Gamekeeper"),
  (gauntletOfPower, "Gauntlet of Power"),
  (gemstoneMine, "Gemstone Mine"),
  (helmOfAwakening, "Helm of Awakening"),
  (icatianJavelineers, "Icatian Javelineers"),
  (ichorSlick, "Ichor Slick"),
  (legacyWeapon, "Legacy Weapon"),
  (lotusBlossom, "Lotus Blossom"),
  (mazeOfIth, "Maze of Ith"),
  (nightscapeFamiliar, "Nightscape Familiar"),
  (orimsThunder, "Orim's Thunder"),
  (ovinomancer, "Ovinomancer"),
  (phantomFlock, "Phantom Flock"),
  (phantomNishoba, "Phantom Nishoba"),
  (recoil, "Recoil"),
  (remedy, "Remedy"),
  (rithTheAwakener, "Rith, the Awakener"),
  (setonsDesire, "Seton's Desire"),
  (spinalEmbrace, "Spinal Embrace"),
  (spiritmonger, "Spiritmonger"),
  (stormEntity, "Storm Entity"),
  (sulfuricVortex, "Sulfuric Vortex"),
  (tianaShipsCaretaker, "Tiana, Ship's Caretaker"),
  (timeStretch, "Time Stretch"),
  (veiledSerpent, "Veiled Serpent"),
  (vexingSphinx, "Vexing Sphinx"),
  (wallOfJunk, "Wall of Junk"),
  (wildDogs, "Wild Dogs"),
  (worldgorgerDragon, "Worldgorger Dragon"),
  (wormfangDrake, "Wormfang Drake")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := arboria; c.hasSupertype .world && c.hasType .enchantment && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := arcadesSabboth; c.hasSimpleKeyword .flying && c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := assaultBattery; c.name == "Assault" && c.combinedName == "Assault // Battery" && c.splitFace.isSome && c.modellingError?.isNone) &&
  (let c := fireIce; c.name == "Fire" && c.combinedName == "Fire // Ice" && c.splitFace.isSome && c.modellingError?.isNone) &&
  (let c := illusionReality; c.name == "Illusion" && c.combinedName == "Illusion // Reality" && c.splitFace.isSome && c.modellingError?.isNone) &&
  (let c := lifeDeath; c.name == "Life" && c.combinedName == "Life // Death" && c.splitFace.isSome && c.modellingError?.isNone) &&
  (let c := nightDay; c.name == "Night" && c.combinedName == "Night // Day" && c.splitFace.isSome && c.modellingError?.isNone) &&
  (let c := orderChaos; c.name == "Order" && c.combinedName == "Order // Chaos" && c.splitFace.isSome && c.modellingError?.isNone) &&
  (let c := painSuffering; c.name == "Pain" && c.combinedName == "Pain // Suffering" && c.splitFace.isSome && c.modellingError?.isNone) &&
  (let c := spiteMalice; c.name == "Spite" && c.combinedName == "Spite // Malice" && c.splitFace.isSome && c.modellingError?.isNone) &&
  (let c := standDeliver; c.name == "Stand" && c.combinedName == "Stand // Deliver" && c.splitFace.isSome && c.modellingError?.isNone) &&
  (let c := waxWane; c.name == "Wax" && c.combinedName == "Wax // Wane" && c.splitFace.isSome && c.modellingError?.isNone) &&
  (let c := dampingSphere; c.hasType .artifact && c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := deadwoodTreefolk; c.keywords.any (fun | .counted .vanishing 3 => true | _ => false) && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := ichorSlick; c.isSorcery && c.keywords.any (fun | .cycling none _ => true | _ => false) && c.keywords.any (fun | .madness _ => true | _ => false) && c.modellingError?.isNone) &&
  (let c := phantomNishoba; c.hasSimpleKeyword .trample && c.staticAbilities.size == 2 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := stormEntity; c.hasSimpleKeyword .haste && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := sulfuricVortex; c.hasType .enchantment && c.triggeredAbilities.size == 1 && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := wildDogs; c.keywords.any (fun | .cycling none _ => true | _ => false) && c.triggeredAbilities.size == 1 && c.modellingError?.isNone)

/-! ### Jumpstart 2022 (J22) spot checks -/

#guard #[
  (agrusKosEternalSoldier, "Agrus Kos, Eternal Soldier"),
  (barrinTolarianArchmage, "Barrin, Tolarian Archmage"),
  (bergStrider, "Berg Strider"),
  (brazenCannonade, "Brazen Cannonade"),
  (cellarDoor, "Cellar Door"),
  (coneOfFlame, "Cone of Flame"),
  (cryptRats, "Crypt Rats"),
  (emielTheBlessed, "Emiel the Blessed"),
  (giantOx, "Giant Ox"),
  (gideonChampionOfJustice, "Gideon, Champion of Justice"),
  (goblinPsychopath, "Goblin Psychopath"),
  (holdForQuestioning, "Hold for Questioning"),
  (iridescentHornbeetle, "Iridescent Hornbeetle"),
  (isuTheAbominable, "Isu the Abominable"),
  (karnLiberated, "Karn Liberated"),
  (kenessosPriestOfThassa, "Kenessos, Priest of Thassa"),
  (magnanimousMagistrate, "Magnanimous Magistrate"),
  (masterOfTheWildHunt, "Master of the Wild Hunt"),
  (mizzixReplicaRider, "Mizzix, Replica Rider"),
  (multipleChoice, "Multiple Choice"),
  (muxusGoblinGrandee, "Muxus, Goblin Grandee"),
  (notForgotten, "Not Forgotten"),
  (ogreBattlecaster, "Ogre Battlecaster"),
  (piratedCopy, "Pirated Copy"),
  (soTiny, "So Tiny"),
  (troveOfTemptation, "Trove of Temptation"),
  (vendilionClique, "Vendilion Clique"),
  (weightOfConscience, "Weight of Conscience"),
  (yidaroWanderingMonster, "Yidaro, Wandering Monster"),
  (zaskSkitteringSwarmlord, "Zask, Skittering Swarmlord")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := agrusKosEternalSoldier; c.hasSimpleKeyword .vigilance && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := cryptRats; c.activatedAbilities.size == 1 && c.activatedAbilities[0]?.any (·.spendOnlyColorOnX? == some .black) && c.modellingError?.isNone) &&
  (let c := karnLiberated; c.isPlaneswalker && c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := kenessosPriestOfThassa; c.staticAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := masterOfTheWildHunt; c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := troveOfTemptation; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := yidaroWanderingMonster; c.hasSimpleKeyword .trample && c.hasSimpleKeyword .haste && c.triggeredAbilities.size == 1 && c.modellingError?.isNone)

/-! ### The Brothers' War (BRO) spot checks -/

#guard #[
  (arcaneProxy, "Arcane Proxy"),
  (argothSanctumOfNature, "Argoth, Sanctum of Nature"),
  (bladecoilSerpent, "Bladecoil Serpent"),
  (clayChampion, "Clay Champion"),
  (draconicDestiny, "Draconic Destiny"),
  (dreamsOfSteelAndOil, "Dreams of Steel and Oil"),
  (fatefulHandoff, "Fateful Handoff"),
  (feldonRonomExcavator, "Feldon, Ronom Excavator"),
  (hostileNegotiations, "Hostile Negotiations"),
  (hulkingMetamorph, "Hulking Metamorph"),
  (hurkylsFinalMeditation, "Hurkyl's Final Meditation"),
  (hurkylMasterWizard, "Hurkyl, Master Wizard"),
  (inTheTrenches, "In the Trenches"),
  (liberatorUrzasBattlethopter, "Liberator, Urza's Battlethopter"),
  (mechanizedWarfare, "Mechanized Warfare"),
  (meticulousExcavation, "Meticulous Excavation"),
  (mishraClaimedByGix, "Mishra, Claimed by Gix"),
  (mishrasCommand, "Mishra's Command"),
  (mishrasDomination, "Mishra's Domination"),
  (overTheTop, "Over the Top"),
  (phyrexianDragonEngine, "Phyrexian Dragon Engine"),
  (phyrexianFleshgorger, "Phyrexian Fleshgorger"),
  (queenKaylaBinKroog, "Queen Kayla bin-Kroog"),
  (recommission, "Recommission"),
  (rootwireAmalgam, "Rootwire Amalgam"),
  (slagstoneRefinery, "Slagstone Refinery"),
  (soulPartition, "Soul Partition"),
  (steelExemplar, "Steel Exemplar"),
  (surgeEngine, "Surge Engine"),
  (symmetryMatrix, "Symmetry Matrix"),
  (tawnosTheToymaker, "Tawnos, the Toymaker"),
  (teferiTemporalPilgrim, "Teferi, Temporal Pilgrim"),
  (theFallOfKroog, "The Fall of Kroog"),
  (theMightstoneAndWeakstone, "The Mightstone and Weakstone"),
  (theStoneBrain, "The Stone Brain"),
  (theTemporalAnchor, "The Temporal Anchor"),
  (titaniaVoiceOfGaea, "Titania, Voice of Gaea"),
  (urzaLordProtector, "Urza, Lord Protector"),
  (urzasSylex, "Urza's Sylex"),
  (visionsOfPhyrexia, "Visions of Phyrexia"),
  (woodcallerAutomaton, "Woodcaller Automaton")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := arcaneProxy; c.prototypeSpec?.isSome && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := hulkingMetamorph; c.prototypeSpec?.isSome && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := bladecoilSerpent; c.triggeredAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := clayChampion; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := mishraClaimedByGix; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := titaniaVoiceOfGaea; c.hasSimpleKeyword .reach && c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := urzaLordProtector; c.staticAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := NamedMeldCard.mishraLostToPhyrexia.toCardDef; c.name == "Mishra, Lost to Phyrexia" && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := NamedMeldCard.titaniaGaeaIncarnate.toCardDef; c.name == "Titania, Gaea Incarnate" && c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := NamedMeldCard.urzaPlaneswalker.toCardDef; c.name == "Urza, Planeswalker" && c.isPlaneswalker && c.staticAbilities.size == 1 && c.activatedAbilities.size == 5 && c.modellingError?.isNone)

/-! ### The Brothers' War Retro Artifacts (BRR) spot checks -/

#guard #[
  (aetherfluxReservoir, "Aetherflux Reservoir"),
  (altarOfDementia, "Altar of Dementia"),
  (blackbladeReforged, "Blackblade Reforged"),
  (boneSaw, "Bone Saw"),
  (cagedSun, "Caged Sun"),
  (chromaticStar, "Chromatic Star"),
  (defenseGrid, "Defense Grid"),
  (doorToNothingness, "Door to Nothingness"),
  (elsewhereFlask, "Elsewhere Flask"),
  (ivoryTower, "Ivory Tower"),
  (journeyersKite, "Journeyer's Kite"),
  (keeningStone, "Keening Stone"),
  (liquimetalCoating, "Liquimetal Coating"),
  (lodestoneGolem, "Lodestone Golem"),
  (mesmericOrb, "Mesmeric Orb"),
  (millstone, "Millstone"),
  (phyrexianProcessor, "Phyrexian Processor"),
  (phyrexianRevoker, "Phyrexian Revoker"),
  (platinumAngel, "Platinum Angel"),
  (precursorGolem, "Precursor Golem"),
  (quicksilverAmulet, "Quicksilver Amulet"),
  (quietusSpike, "Quietus Spike"),
  (runechantersPike, "Runechanter's Pike"),
  (semblanceAnvil, "Semblance Anvil"),
  (sigilOfValor, "Sigil of Valor"),
  (staffOfDomination, "Staff of Domination"),
  (sunderingTitan, "Sundering Titan"),
  (wurmcoilEngine, "Wurmcoil Engine")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := cagedSun; c.staticAbilities.size == 2 && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := defenseGrid; c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := elsewhereFlask; c.triggeredAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := lodestoneGolem; c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := phyrexianProcessor; c.staticAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := precursorGolem; c.triggeredAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := semblanceAnvil; c.triggeredAbilities.size == 1 && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := sunderingTitan; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := wurmcoilEngine; c.hasSimpleKeyword .deathtouch && c.hasSimpleKeyword .lifelink && c.triggeredAbilities.size == 1 && c.modellingError?.isNone)

/-! ### The Brothers' War Commander (BRC) spot checks -/

#guard #[
  (alelaArtfulProvocateur, "Alela, Artful Provocateur"),
  (armixFiligreeThrasher, "Armix, Filigree Thrasher"),
  (ashnodTheUncaring, "Ashnod the Uncaring"),
  (audaciousReshapers, "Audacious Reshapers"),
  (blastFurnaceHellkite, "Blast-Furnace Hellkite"),
  (chromeCourier, "Chrome Courier"),
  (cranialPlating, "Cranial Plating"),
  (digsiteEngineer, "Digsite Engineer"),
  (discipleOfCaelusNin, "Disciple of Caelus Nin"),
  (drossforgeBridge, "Drossforge Bridge"),
  (etchedChampion, "Etched Champion"),
  (executionersCapsule, "Executioner's Capsule"),
  (faridEnterprisingSalvager, "Farid, Enterprising Salvager"),
  (gethLordOfTheVault, "Geth, Lord of the Vault"),
  (glintRaker, "Glint Raker"),
  (heraldOfAnguish, "Herald of Anguish"),
  (hexavus, "Hexavus"),
  (indomitableArchangel, "Indomitable Archangel"),
  (kaylasMusicBox, "Kayla's Music Box"),
  (liquimetalTorque, "Liquimetal Torque"),
  (lithoformEngine, "Lithoform Engine"),
  (machineGodsEffigy, "Machine God's Effigy"),
  (marchOfProgress, "March of Progress"),
  (marionetteMaster, "Marionette Master"),
  (mirrorworks, "Mirrorworks"),
  (mishraEminentOne, "Mishra, Eminent One"),
  (mistvaultBridge, "Mistvault Bridge"),
  (mnemonicSphere, "Mnemonic Sphere"),
  (muzzioVisionaryArchitect, "Muzzio, Visionary Architect"),
  (mycosynthWellspring, "Mycosynth Wellspring"),
  (nihilSpellbomb, "Nihil Spellbomb"),
  (oniCultAnvil, "Oni-Cult Anvil"),
  (rootpathPurifier, "Rootpath Purifier"),
  (sanwellAvengerAce, "Sanwell, Avenger Ace"),
  (sardianAvenger, "Sardian Avenger"),
  (scavengedBrawler, "Scavenged Brawler"),
  (servoSchematic, "Servo Schematic"),
  (sharuumTheHegemon, "Sharuum the Hegemon"),
  (silasRennSeekerAdept, "Silas Renn, Seeker Adept"),
  (slobadGoblinTinkerer, "Slobad, Goblin Tinkerer"),
  (smeltingVat, "Smelting Vat"),
  (staffOfTitania, "Staff of Titania"),
  (tawnosSolemnSurvivor, "Tawnos, Solemn Survivor"),
  (terisiaresDevastation, "Terisiare's Devastation"),
  (theArchimandrite, "The Archimandrite"),
  (theBrothersWar, "The Brothers' War"),
  (thopterShop, "Thopter Shop"),
  (urzasWorkshop, "Urza's Workshop"),
  (urzaChiefArtificer, "Urza, Chief Artificer"),
  (wireSurgeons, "Wire Surgeons"),
  (wondrousCrucible, "Wondrous Crucible"),
  (wreckHunter, "Wreck Hunter")
].all (fun (c, n) => spotOk c n)

#guard
  (let c := ashnodTheUncaring; c.hasSimpleKeyword .deathtouch && c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := blastFurnaceHellkite; c.hasOffering && c.hasSimpleKeyword .flying && c.hasSimpleKeyword .doubleStrike && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := discipleOfCaelusNin; c.triggeredAbilities.size == 1 && c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := kaylasMusicBox; c.activatedAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := lithoformEngine; c.activatedAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := machineGodsEffigy; c.staticAbilities.size == 1 && c.activatedAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := marchOfProgress; c.keywords.any (fun | .overload _ => true | _ => false) && c.spellAbility.isSome && c.modellingError?.isNone) &&
  (let c := mishraEminentOne; c.triggeredAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := rootpathPurifier; c.staticAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := tawnosSolemnSurvivor; c.activatedAbilities.size == 2 && c.modellingError?.isNone) &&
  (let c := theBrothersWar; c.hasSubtype .saga && c.triggeredAbilities.size == 3 && c.modellingError?.isNone) &&
  (let c := wireSurgeons; c.staticAbilities.size == 1 && c.modellingError?.isNone) &&
  (let c := wreckHunter; c.hasSimpleKeyword .flash && c.triggeredAbilities.size == 1 && c.modellingError?.isNone)

/-! ### The Brothers' War Transformers Cards (BOT) spot checks -/

#guard #[
  (arceeSharpshooter, "Arcee, Sharpshooter"),
  (blasterCombatDj, "Blaster, Combat DJ"),
  (blitzwingCruelTormentor, "Blitzwing, Cruel Tormentor"),
  (cyclonusTheSaboteur, "Cyclonus, the Saboteur"),
  (flamewarBrashVeteran, "Flamewar, Brash Veteran"),
  (goldbugHumanitysAlly, "Goldbug, Humanity's Ally"),
  (jetfireIngeniousScientist, "Jetfire, Ingenious Scientist"),
  (megatronTyrant, "Megatron, Tyrant"),
  (optimusPrimeHero, "Optimus Prime, Hero"),
  (prowlStoicStrategist, "Prowl, Stoic Strategist"),
  (ratchetFieldMedic, "Ratchet, Field Medic"),
  (slicerHiredMuscle, "Slicer, Hired Muscle"),
  (soundwaveSonicSpy, "Soundwave, Sonic Spy"),
  (starscreamPowerHungry, "Starscream, Power Hungry"),
  (ultraMagnusTactician, "Ultra Magnus, Tactician")
].all (fun (c, n) => spotOk c n)

#guard
  (theBrothersWarTransformersCards.all fun c =>
    c.moreThanMeetsTheEyeCost?.isSome && c.otherFace.isSome && c.modellingError?.isNone) &&
  (let c := arceeSharpshooter; c.hasSimpleKeyword .firstStrike && c.activatedAbilities.size == 1 &&
    c.otherFace.any (fun b => b.name == "Arcee, Acrobatic Coupe" && b.triggeredAbilities.size == 1)) &&
  (let c := blasterCombatDj; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 &&
    c.otherFace.any (fun b => b.name == "Blaster, Morale Booster" && b.activatedAbilities.size == 1)) &&
  (let c := blitzwingCruelTormentor; c.triggeredAbilities.size == 1 &&
    c.otherFace.any (fun b => b.name == "Blitzwing, Adaptive Assailant" && b.triggeredAbilities.size == 2)) &&
  (let c := cyclonusTheSaboteur; c.hasSimpleKeyword .flying && c.triggeredAbilities.size == 1 &&
    c.otherFace.any (fun b => b.name == "Cyclonus, Cybertronian Fighter" && b.hasSimpleKeyword .flying && b.triggeredAbilities.size == 1)) &&
  (let c := flamewarBrashVeteran; c.activatedAbilities.size == 2 &&
    c.otherFace.any (fun b => b.name == "Flamewar, Streetwise Operative" && b.hasSimpleKeyword .menace && b.hasSimpleKeyword .deathtouch && b.triggeredAbilities.size == 1)) &&
  (let c := goldbugHumanitysAlly; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 &&
    c.otherFace.any (fun b => b.name == "Goldbug, Scrappy Scout" && b.staticAbilities.size == 1 && b.triggeredAbilities.size == 1)) &&
  (let c := jetfireIngeniousScientist; c.hasSimpleKeyword .flying && c.activatedAbilities.size == 1 &&
    !c.activatedAbilities[0]!.isManaAbility &&
    c.otherFace.any (fun b => b.name == "Jetfire, Air Guardian" && b.activatedAbilities.size == 1)) &&
  (let c := megatronTyrant; c.staticAbilities.size == 1 && c.triggeredAbilities.size == 1 &&
    c.otherFace.any (fun b => b.name == "Megatron, Destructive Force" && b.triggeredAbilities.size == 1)) &&
  (let c := optimusPrimeHero; c.triggeredAbilities.size == 2 &&
    c.otherFace.any (fun b => b.name == "Optimus Prime, Autobot Leader" && b.hasSimpleKeyword .trample && b.triggeredAbilities.size == 1)) &&
  (let c := prowlStoicStrategist; c.triggeredAbilities.size == 2 &&
    c.otherFace.any (fun b => b.name == "Prowl, Pursuit Vehicle" && b.triggeredAbilities.size == 1)) &&
  (let c := ratchetFieldMedic; c.hasSimpleKeyword .lifelink && c.triggeredAbilities.size == 1 &&
    c.otherFace.any (fun b => b.name == "Ratchet, Rescue Racer" && b.hasSimpleKeyword .lifelink && b.triggeredAbilities.size == 1)) &&
  (let c := slicerHiredMuscle; c.hasSimpleKeyword .doubleStrike && c.hasSimpleKeyword .haste && c.triggeredAbilities.size == 1 &&
    c.otherFace.any (fun b => b.name == "Slicer, High-Speed Antagonist" && b.hasSimpleKeyword .firstStrike && b.hasSimpleKeyword .haste && b.triggeredAbilities.size == 1)) &&
  (let c := soundwaveSonicSpy; c.triggeredAbilities.size == 1 &&
    c.otherFace.any (fun b => b.name == "Soundwave, Superior Captain" && b.triggeredAbilities.size == 2)) &&
  (let c := starscreamPowerHungry; c.hasSimpleKeyword .flying && c.triggeredAbilities.size == 2 &&
    c.otherFace.any (fun b => b.name == "Starscream, Seeker Leader" && b.hasSimpleKeyword .flying && b.hasSimpleKeyword .menace && b.hasSimpleKeyword .haste && b.triggeredAbilities.size == 2)) &&
  (let c := ultraMagnusTactician; c.triggeredAbilities.size == 1 &&
    c.otherFace.any (fun b => b.name == "Ultra Magnus, Armored Carrier" && b.hasSimpleKeyword .haste && b.triggeredAbilities.size == 1))

end Mtg.Engine.Tests.CatalogGuards
