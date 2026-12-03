import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Tests.Builders

/-!
# Hobbit & Hobbit Eternal catalog parse guards

Relocated from `Catalog/Hobbit.lean` and `Catalog/HobbitEternal.lean` so
production catalog modules remain decoupled from `Mtg.Engine.Tests.Builders`.
-/

namespace Mtg.Engine.Tests.CatalogHobbitGuards

open Mtg.Engine
open Mtg.Engine.Catalog

/-! ### Hobbit (`HOB`) guards -/

#guard
  let card := bofurReliableGuardian
  (card.colors.isMonocolored) &&
  ((card.summary.splitOn "Concerted Care {1}{W}").length > 1)
#guard
  let card := attercop
  ((card.summary.splitOn "a land you control enters").length > 1) &&
  ((card.summary.splitOn "reach").length > 1) &&
  (card.hasSimpleKeyword .reach) &&
  (card.hasSimpleKeyword .deathtouch) &&
  (card.triggeredAbilities == #[.onLandYouControlEntersGets 1 1])
#guard
  let card := raggedShortSpear
  (card.isEquipment) &&
  (!card.isAura) &&
  (!card.requiresTarget) &&
  (card.staticAbilities == #[.equippedCreatureGets 2 0]) &&
  (card.triggeredAbilities == #[.onEnterMayDiscardDraw 2]) &&
  (card.allActivatedAbilities.size == 1) &&
  (card.allActivatedAbilities[0]!.isSorcerySpeed) &&
  (card.allActivatedAbilities[0]!.effect == Effect.attachToTargetCreatureYouControl) &&
  (card.allActivatedAbilities[0]!.cost.mana == (ManaCost.ofGeneric 3)) &&
  ((card.summary.splitOn "Equipped creature").length > 1)
#guard
  let card := crudeBentBlade
  (card.isEquipment) &&
  (!card.isAura) &&
  (!card.requiresTarget) &&
  (card.staticAbilities == #[.equippedCreatureGets 2 1]) &&
  (card.triggeredAbilities == #[.onEnterTargetOpponentSacrificesCreature]) &&
  (card.allActivatedAbilities.size == 1) &&
  (card.allActivatedAbilities[0]!.isSorcerySpeed) &&
  (card.allActivatedAbilities[0]!.effect == Effect.attachToTargetCreatureYouControl) &&
  (card.allActivatedAbilities[0]!.cost.mana == (ManaCost.ofGeneric 2)) &&
  ((card.summary.splitOn "Equipped creature").length > 1) &&
  ((card.summary.splitOn "target opponent").length > 1)
#guard
  let card := woodElves
  (card.triggeredAbilities == #[.onEnterSearchForest]) &&
  ((card.summary.splitOn "Forest card").length > 1)
#guard
  let card := galionElvenkingsButler
  (card.triggeredAbilities == #[.onAttackSetOtherBasePT]) &&
  ((card.summary.splitOn "base power and toughness").length > 1) &&
  (card.power == some (.fixed 4)) &&
  (card.toughness == some (.fixed 4))
#guard
  let card := woodlandWeavemaster
  (card.hasSimpleKeyword .vigilance) &&
  (card.triggeredAbilities == #[.onAnotherElfYouControlEntersGets1]) &&
  (card.activatedAbilities[0]?.bind (·.manaProduction?) ==
    some { spec := .oneOf .anyColor (.objectStat .power .this),
           restriction := some (.subtypeSpellOrSource .elf) }) &&
  (card.manaAbilities == #[
    .colored .white, .colored .blue, .colored .black, .colored .red, .colored .green]) &&
  (card.power == some (.fixed 1)) &&
  (card.toughness == some (.fixed 2)) &&
  ((card.summary.splitOn "vigilance").length > 1) &&
  ((card.summary.splitOn "another Elf").length > 1) &&
  ((card.summary.splitOn "any one color").length > 1)
#guard
  let card := quarrel
  (card.isInstant) &&
  (card.spellEffect == some (Effect.creatureYouControlDealsPowerToOppCreature)) &&
  (card.requiresTarget) &&
  ((card.summary.splitOn "deals damage equal to its power").length > 1)
#guard
  let card := soundTheTrumpets
  (card.isInstant) &&
  (card.spellEffect == some (Effect.counterThenRecruitIfMvAtMost 2)) &&
  (card.hasCastKind .counter)
#guard
  let card := wargTactics
  (card.isInstant) &&
  (card.isModal) &&
  (card.requiresTarget) &&
  (card.modes == #[
    Effect.destroyCreatureWithFlying,
    Effect.plusOnePlusOneTrampleHexproof]) &&
  ((card.summary.splitOn "Choose one").length > 1) &&
  ((card.summary.splitOn "hexproof").length > 1)
#guard
  let card := beornsHospitality
  (card.isEnchantment) &&
  (!card.isCreature) &&
  (card.triggeredAbilities == #[.onLandYouControlEntersPlusOnePlusOne]) &&
  (card.activatedAbilities.size == 1) &&
  (card.activatedAbilities[0]!.effect == Effect.becomeSubtypeWithLandsPT "Bear") &&
  (card.activatedAbilities[0]!.cost.mana ==
    (ManaCost.ofGenericAndColors 5 [.green, .green])) &&
  ((card.summary.splitOn "a land you control enters").length > 1) &&
  ((card.summary.splitOn "Bear creature").length > 1)
#guard
  let card := mirkwoodPathmaker
  (card.staticAbilities == #[.powerToughnessEqualLandsYouControl]) &&
  (card.power == some (.star 0)) &&
  (card.toughness == some (.star 0)) &&
  ((card.summary.splitOn "*/*").length > 1) &&
  ((card.summary.splitOn "lands you control").length > 1)
#guard
  let card := gandalfSparkStarter
  (card.hasSimpleKeyword .reach) &&
  (card.triggeredAbilities == #[.onEnterDealDividedDamage 3 3]) &&
  ((card.summary.splitOn "divided as you choose").length > 1) &&
  ((card.summary.splitOn "reach").length > 1)
#guard
  let card := guardianOfTheHalls
  (card.hasSimpleKeyword .trample) &&
  (card.activatedAbilities.size == 1) &&
  (card.activatedAbilities[0]!.effect == Effect.putPlusOnePlusOneOnSource 3) &&
  (card.activatedAbilities[0]!.cost.mana ==
    (ManaCost.ofGenericAndColors 5 [.green, .green])) &&
  (card.power == some (.fixed 2)) &&
  (card.toughness == some (.fixed 2)) &&
  ((card.summary.splitOn "trample").length > 1) &&
  ((card.summary.splitOn "+1/+1").length > 1)
#guard
  let card := desolationProwler
  (card.activatedAbilities.size == 1) &&
  (card.activatedAbilities[0]!.effect == Effect.sourceGets 2 2) &&
  (card.activatedAbilities[0]!.cost.payLife == 2) &&
  (card.activatedAbilities[0]!.isOnceEachTurn) &&
  (card.power == some (.fixed 2)) &&
  (card.toughness == some (.fixed 2)) &&
  ((card.summary.splitOn "Pay 2 life").length > 1)
#guard
  let card := raveningWarg
  (card.hasSimpleKeyword .deathtouch) &&
  (card.triggeredAbilities == #[.onAttackFerociousGainLife 2]) &&
  (card.power == some (.fixed 2)) &&
  (card.toughness == some (.fixed 2)) &&
  ((card.summary.splitOn "deathtouch").length > 1) &&
  ((card.summary.splitOn "while you control a creature with power 4 or greater").length > 1) &&
  ((card.summary.splitOn "power 4 or greater").length > 1) &&
  ((card.summary.splitOn "gain 2 life").length > 1)
#guard
  let card := frontPorchSentries
  (card.triggeredAbilities == #[.onDiesOppCreatureGets (-1) (-1)]) &&
  ((card.summary.splitOn "-1/-1").length > 1)
#guard
  let card := greatFierceBee
  (card.hasSimpleKeyword .flying) &&
  (card.triggeredAbilities == #[.onOneOrMoreOtherCreaturesDieScry 1]) &&
  ((card.summary.splitOn "other creatures die").length > 1)
#guard
  let card := stirUpTrouble
  (card.spellEffect == some (Effect.destroyCreature)) &&
  (card.additionalCosts == #[AdditionalCostSpec.mandatory (CostSpec.sacrificeArtifactOrCreatureOrPayGeneric 4)])
#guard
  let card := gollumSilentSlinker
  (card.hasSimpleKeyword .menace) &&
  ((card.summary.splitOn "menace").length > 1) &&
  (card.power == some (.fixed 4)) &&
  (card.toughness == some (.fixed 3)) &&
  (card.supertypes.any (· == .legendary)) &&
  (!(card.summary.splitOn "can't be blocked except").length > 1) &&
  ((card.summary.splitOn "Meager Meal {B}").length > 1)
#guard
  let card := bilbosDeadlySlice
  (card.spellEffect == some (Effect.destroyCreature)) &&
  (card.requiresTarget) &&
  (card.isInstant) &&
  (card.hasCastKind .destroyCreature) &&
  ((card.summary.splitOn "Destroy target creature.").length > 1)
#guard
  let card := dreadedBatCloud
  (card.staticAbilities.contains (.costReductionIfCreatureDied 3)) &&
  (card.hasSimpleKeyword .flying) &&
  (card.hasSimpleKeyword .deathtouch)
#guard
  let card := gollumTheAbandoned
  (card.staticAbilities == #[.cantBlockUnlessYouControl #[]]) &&
  (card.triggeredAbilities == #[.onEnterExileOppGyCardOppsLoseLife 2]) &&
  (card.activatedAbilities[0]!.isFromGraveyard) &&
  (card.activatedAbilities[0]!.isSorcerySpeed) &&
  (card.activatedAbilities[0]!.effect == Effect.returnFromGraveyardToHand)
#guard littleBear.triggeredAbilities == #[.onEnterUntapOtherPlusOneIfSubtype "Bear"]
#guard gandalfGoblinsBane.triggeredAbilities == #[.onCastNoncreaturePumpAndDamageOpponents 1]
#guard
  let card := gnashingOfTeeth
  (card.isModal) &&
  (card.modes ==
    #[Effect.pumpAndExileIfDies (-5) (-5),
    Effect.creaturesTargetPlayerGet (-1) (-1)])
#guard
  let card := reverentHowl
  (card.isModal) &&
  (card.modes ==
    #[Effect.targetPlayerDrawLoseLife 2 2,
    Effect.pumpAndLifelink 2 2])
#guard stonyVoicedGoblins.triggeredAbilities == #[.onEnterEachOpponentDiscards]
#guard
  let card := smaugTheGreatCalamity
  (card.hasSimpleKeyword .flying) &&
  (card.hasAdventure) &&
  (card.supertypes.any (· == .legendary)) &&
  (card.power == some (.fixed 5)) &&
  (card.toughness == some (.fixed 5)) &&
  (match card.adventure with
    | some adv =>
    adv.name == "Spew Flame" &&
    adv.manaCost == (ManaCost.ofGenericAndColor 4 .red) &&
    adv.types == #[.sorcery] &&
    adv.subtypes.any (· == "Adventure") &&
    adv.spellEffect == some (Effect.dealDamageToCreature 5)
    | none => false) &&
  ((card.summary.splitOn "//ADV//").length == 1) &&
  (!card.leftoverOracleLines.any (· == "//ADV//")) &&
  ((card.summary.splitOn "Spew Flame {4}{R}").length > 1) &&
  ((card.summary.splitOn "flying").length > 1)
#guard
  let card := beornReluctantHost
  (card.hasSimpleKeyword .trample) &&
  (card.hasAdventure) &&
  (card.supertypes.any (· == .legendary)) &&
  (card.power == some (.fixed 5)) &&
  (card.toughness == some (.fixed 5)) &&
  (match card.adventure with
    | some adv =>
    adv.name == "Till and Tend" &&
    adv.manaCost == (ManaCost.ofGenericAndColor 1 .green) &&
    adv.types == #[.sorcery] &&
    adv.subtypes.any (· == "Adventure") &&
    adv.spellEffect == some (Effect.playAdditionalLandThisTurn) &&
    !adv.toCardDef.requiresTarget
    | none => false) &&
  ((card.summary.splitOn "//ADV//").length == 1) &&
  (!card.leftoverOracleLines.any (· == "//ADV//")) &&
  ((card.summary.splitOn "Till and Tend {1}{G}").length > 1) &&
  ((card.summary.splitOn "trample").length > 1) &&
  ((card.summary.splitOn "additional land").length > 1)
#guard (velvetwingButterflies.summary.splitOn "Gaze in Wonder {1}{W}").length > 1
#guard (bilboBagginsBurglar.summary.splitOn "Take a Glance {U}").length > 1
#guard (bilboLuckwearer.summary.splitOn "Burglar's Plot {4}{U}").length > 1
#guard Effect.creatureYouControlDealsPowerToOppCreature.targetCount == 2

/-! ### Hobbit Eternal (`HOC`) guards -/

#guard
  let card := roguesPassage
  (card.isLand) &&
  (card.activatedAbilities.size == 2) &&
  (card.activatedAbilities[0]!.manaProduction? == some { spec := .fixedOne .colorless }) &&
  (card.activatedAbilities[1]!.effect == Effect.targetCantBeBlockedThisTurn) &&
  (card.activatedAbilities[1]!.cost.tap) &&
  (card.activatedAbilities[1]!.cost.mana == (ManaCost.ofGeneric 4)) &&
  ((card.summary.splitOn "can't be blocked").length > 1)
#guard elvishMystic.activatedAbilities[0]?.bind (·.manaProduction?) == some { spec := .fixedOne (.colored .green) }
#guard (wayfarersBauble.summary.splitOn "Search your library").length > 1
#guard
  let card := orcishSiegemaster
  (card.hasSimpleKeyword .trample) &&
  (card.staticAbilities == #[.otherCreaturesHaveTrample #[.orc, .goblin]]) &&
  (card.triggeredAbilities == #[.onAttackPumpByGreatestPower]) &&
  ((card.summary.splitOn "Other Orcs and Goblins").length > 1)
#guard
  let card := battleScarredGoblin
  (card.triggeredAbilities == #[.onBecomesBlockedDeal1ToBlockers]) &&
  ((card.summary.splitOn "becomes blocked").length > 1)
#guard
  let card := giftOfStrands
  (card.isAura) &&
  (card.hasSimpleKeyword .flash) &&
  (!card.hasSorcerySpeed) &&
  (card.hasInstantSpeed) &&
  (card.requiresTarget) &&
  (card.staticAbilities == #[.enchantedCreatureGets 3 3]) &&
  (card.triggeredAbilities == #[.onEnterScry 2]) &&
  ((card.summary.splitOn "flash").length > 1) &&
  ((card.summary.splitOn "Enchanted creature").length > 1)
#guard
  let card := dunedainBlade
  (card.allActivatedAbilities.size == 2) &&
  (card.allActivatedAbilities[0]!.equipSubtype? == some .human) &&
  (card.allActivatedAbilities[1]!.equipSubtype? == none) &&
  (card.allActivatedAbilities[0]!.cost.mana == (ManaCost.ofGeneric 1)) &&
  (card.allActivatedAbilities[1]!.cost.mana == (ManaCost.ofGeneric 3))
#guard
  let card := galadhrimGuide
  (card.triggeredAbilities == #[.onEnterScry 2]) &&
  ((card.summary.splitOn "scry 2").length > 1) &&
  (card.power == some (.fixed 3)) &&
  (card.toughness == some (.fixed 4))
#guard
  let card := elvishVisionary
  (card.triggeredAbilities == #[.onEnterDraw 1]) &&
  ((card.summary.splitOn "draw a card").length > 1)
#guard
  let card := elvishArchdruid
  (card.staticAbilities == #[.otherCreaturesGet #[.elf] 1 1]) &&
  (card.activatedAbilities[0]?.bind (·.manaProduction?) ==
    some { spec := .sequence #[(ManaType.colored .green,
    ValueExpr.count (.inZones .battlefield (.all #[.hasSubtype (.literal .elf), .controlledBy .you])))] }) &&
  (card.manaAbilities == #[.colored .green]) &&
  ((card.summary.splitOn "Other Elf creatures").length > 1) &&
  ((card.summary.splitOn "for each Elf").length > 1)
#guard
  let card := mirkwoodElk
  (card.hasSimpleKeyword .trample) &&
  (card.triggeredAbilities == #[.onEnterOrAttackReturnElfGainLife]) &&
  (card.power == some (.fixed 6)) &&
  (card.toughness == some (.fixed 6)) &&
  ((card.summary.splitOn "trample").length > 1) &&
  ((card.summary.splitOn "Elf card").length > 1)
#guard
  let card := celebornTheWise
  (card.triggeredAbilities ==
    #[.onAttackWithElvesScry 1, .onScryPumpSelfForEachLookedAt]) &&
  (card.power == some (.fixed 3)) &&
  (card.toughness == some (.fixed 3)) &&
  (card.subtypes.any (· == "Elf")) &&
  ((card.summary.splitOn "one or more Elves").length > 1) &&
  ((card.summary.splitOn "looked at").length > 1)
#guard
  let card := lothlorienLookout
  (card.triggeredAbilities == #[.onAttackScry 1]) &&
  ((card.summary.splitOn "scry 1").length > 1) &&
  (card.power == some (.fixed 1)) &&
  (card.toughness == some (.fixed 3))
#guard
  let card := goblinCratermaker
  (card.activatedAbilities.size == 1) &&
  (card.activatedAbilities[0]!.cost.sacrificeSource) &&
  (card.activatedAbilities[0]!.cost.mana == (ManaCost.ofGeneric 1)) &&
  (card.activatedAbilities[0]!.isModal) &&
  (card.activatedAbilities[0]!.allModes ==
    #[Effect.dealDamageToTargetCreature 2, Effect.destroyTargetColorlessNonland]) &&
  ((card.summary.splitOn "Choose one").length > 1) &&
  ((card.summary.splitOn "colorless nonland").length > 1)
#guard
  let card := smiteTheDeathless
  (card.isInstant) &&
  (card.requiresTarget) &&
  (card.spellEffect == some (Effect.dealDamageLoseIndestructibleExile 3)) &&
  ((card.summary.splitOn "loses indestructible").length > 1) &&
  ((card.summary.splitOn "exile it instead").length > 1)
#guard
  let card := ologHaiCrusher
  (card.hasSimpleKeyword .trample) &&
  (card.staticAbilities == #[.cantBlockUnlessYouControl #[.goblin, .orc]]) &&
  ((card.summary.splitOn "trample").length > 1) &&
  ((card.summary.splitOn "can't block unless").length > 1)
#guard
  let card := oliphaunt
  (card.hasSimpleKeyword .trample) &&
  (card.triggeredAbilities == #[.onAttackOtherGets2AndTrample]) &&
  (card.allActivatedAbilities.size == 1) &&
  (card.allActivatedAbilities[0]!.isFromHand) &&
  (card.allActivatedAbilities[0]!.cost.discardSource) &&
  (card.allActivatedAbilities[0]!.effect == Effect.searchLandTypeToHand "Mountain") &&
  (card.allActivatedAbilities[0]!.cost.mana == (ManaCost.ofGeneric 1)) &&
  (card.power == some (.fixed 6)) &&
  (card.toughness == some (.fixed 4)) &&
  ((card.summary.splitOn "trample").length > 1) &&
  ((card.summary.splitOn "+2/+0").length > 1) &&
  ((card.summary.splitOn "Mountaincycling").length > 1)
#guard
  let card := goblinFireleaper
  (card.activatedAbilities.size == 1) &&
  (card.activatedAbilities[0]!.effect == Effect.sourceGets 1 0) &&
  (card.activatedAbilities[0]!.cost.mana == (ManaCost.ofGenericAndColor 1 .red)) &&
  (card.triggeredAbilities == #[.onDiesDealDamageEqualToPowerToOppCreature]) &&
  ((card.summary.splitOn "+1/+0").length > 1) &&
  ((card.summary.splitOn "dies").length > 1)
#guard
  let card := infernoTitan
  (card.activatedAbilities.size == 1) &&
  (card.activatedAbilities[0]!.effect == Effect.sourceGets 1 0) &&
  (card.activatedAbilities[0]!.cost.mana == (ManaCost.ofColor .red)) &&
  (card.triggeredAbilities == #[.onEnterOrAttackDealDividedDamage 3 3]) &&
  (card.power == some (.fixed 6)) &&
  (card.toughness == some (.fixed 6)) &&
  ((card.summary.splitOn "+1/+0").length > 1) &&
  ((card.summary.splitOn "divided as you choose").length > 1)
#guard
  let card := guttersnipe
  (card.triggeredAbilities == #[.onCastInstantOrSorceryDealDamageToEachOpponent 2]) &&
  (card.power == some (.fixed 2)) &&
  (card.toughness == some (.fixed 2)) &&
  ((card.summary.splitOn "instant or sorcery").length > 1)
#guard
  let card := hauntOfTheDeadMarshes
  (card.triggeredAbilities == #[.onEnterScry 1]) &&
  (card.activatedAbilities.size == 1) &&
  (card.activatedAbilities[0]!.isFromGraveyard) &&
  (card.activatedAbilities[0]!.condition? == some ActivatedAbility.condControlsLegendaryCreature) &&
  (card.activatedAbilities[0]!.effect == Effect.returnFromGraveyardTapped)
#guard
  let card := languish
  (card.spellEffect == some (Effect.allCreaturesGet (-4) (-4))) &&
  (!card.requiresTarget)
#guard
  let card := shadowOfTheEnemy
  (card.spellEffect == some (Effect.exileGraveyardCreaturesGrantCast)) &&
  (card.requiresTarget)
#guard
  let card := trollOfKhazadDum
  (card.staticAbilities == #[.cantBeBlockedExceptBy 3]) &&
  ((card.summary.splitOn "three or more").length > 1) &&
  (card.allActivatedAbilities.size == 1) &&
  (card.allActivatedAbilities[0]!.isFromHand) &&
  (card.allActivatedAbilities[0]!.cost.discardSource) &&
  (card.allActivatedAbilities[0]!.effect == Effect.searchLandTypeToHand "Swamp") &&
  (card.allActivatedAbilities[0]!.cost.mana == (ManaCost.ofGeneric 1))
#guard mercilessExecutioner.triggeredAbilities == #[.onEnterEachPlayerSacrificesCreature]
#guard
  let card := bitterDownfall
  (card.spellEffect == some (Effect.destroyTargetCreatureControllerLosesLife 2)) &&
  (card.staticAbilities.contains (.costReductionIfTargetDamaged 3))
#guard
  let card := improvisedClub
  (card.isInstant) &&
  (card.spellEffect == some (Effect.dealDamage 4)) &&
  (card.additionalCosts == #[AdditionalCostSpec.mandatory CostSpec.sacrificeArtifactOrCreature]) &&
  (card.requiresTarget) &&
  ((card.summary.splitOn "additional cost").length > 1) &&
  ((card.summary.splitOn "4 damage").length > 1)
#guard
  let card := fireOfOrthanc
  (card.isSorcery) &&
  (card.spellEffect == some (Effect.destroyArtifactOrLandNonflyersCantBlock)) &&
  (card.requiresTarget) &&
  ((card.summary.splitOn "artifact or land").length > 1) &&
  ((card.summary.splitOn "can't block this turn").length > 1)
#guard
  let card := nightsWhisper
  (card.isSorcery) &&
  (card.spellEffect == some (Effect.drawAndLoseLife 2 2)) &&
  (!card.requiresTarget) &&
  (card.hasCastKind .draw) &&
  ((card.summary.splitOn "draw 2 cards").length > 1) &&
  ((card.summary.splitOn "lose 2 life").length > 1)
#guard
  let card := theOneRing
  (card.activatedAbilities[0]!.effect == Effect.burdenThenDraw) &&
  (card.triggeredAbilities ==
    #[.onEnterIfCastProtectionEverything, .onYourUpkeepLoseLifePerBurden])
#guard palantirOfOrthanc.triggeredAbilities == #[.onYourEndStepPalantir]
#guard
  let card := grimaSarumanSFootman
  (card.staticAbilities.contains .cantBeBlocked) &&
  (card.triggeredAbilities == #[.onCombatDamageImpulseInstantSorcery])
#guard
  let card := arwenMortalQueen
  (card.entersWithIndestructibleCounter) &&
  (card.activatedAbilities[0]!.effect == Effect.arwenShare)
#guard callForthTheTempest.spellEffect == some (Effect.damageOppCreaturesEqualOtherSpellsMv)
#guard galadrielSDismissal.spellEffect == some (Effect.phaseOutKicker)
#guard theReaverCleaver.staticAbilities == #[.equippedGetsTrampleAndCombatTreasures 1 1]
#guard
  let card := mountDoom
  (card.activatedAbilities.size == 3) &&
  (card.activatedAbilities[2]!.cost.sacrificeLegendaryArtifact)
#guard
lothoCorruptShirriff.triggeredAbilities ==
  #[.onPlayerCastsSecondSpellLoseLifeCreateTreasure]
#guard (Effect.dealDamageLoseIndestructibleExile 3).targetCount == 1

end Mtg.Engine.Tests.CatalogHobbitGuards
