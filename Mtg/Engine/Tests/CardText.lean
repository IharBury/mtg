import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Game
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Common

/-! ## Consolidated from `CardText.lean` -/

/-!
# Catalog summary and printed-text smoke tests.
-/

namespace Mtg.Engine.Tests.CardTextSuite
open Mtg.Engine
open Mtg.Engine.Catalog


/- Hands, battlefield, and other zones print keywords and abilities. -/
#guard mentions ragingGoblin.summary "haste"
#guard mentions giantSpider.summary "reach"
#guard mentions llanowarElves.summary "{T}: Add {G}"
#guard mentions lightningBolt.summary "deals 3 damage"
#guard mentions lightningBolt.summary "{R}"
#guard mentions mountain.summary "{T}: Add {R}"
#guard !mentions mountain.summary "{0}"
#guard !mentions forest.summary "{0}"
#guard !mentions roguesPassage.summary "{0}"
#guard mentions wayfarersBauble.summary "Search your library"
#guard mentions attercop.summary "reach"
#guard mentions attercop.summary "deathtouch"
#guard mentions attercop.summary "a land you control enters"
#guard KeywordAbility.hasReach attercop.keywords
#guard KeywordAbility.hasDeathtouch attercop.keywords
#guard attercop.triggeredAbilities.size == 1
#guard attercop.triggeredAbilities == #[(.onLandYouControlEntersGets 1 1)]
#guard mentions landrovalHorizonWitness.summary "flying"
#guard mentions landrovalHorizonWitness.summary "Whenever two or more creatures"
#guard mentions soldierOfTheGreyHost.summary "flash"
#guard mentions soldierOfTheGreyHost.summary "flying"
#guard mentions roguesPassage.summary "{T}: Add {C}"
#guard mentions roguesPassage.summary "can't be blocked"
#guard roguesPassage.activatedAbilities.size == 2
#guard roguesPassage.activatedAbilities[0]!.isManaAbility
#guard roguesPassage.activatedAbilities[1]!.effect == Effect.targetCantBeBlockedThisTurn
#guard roguesPassage.activatedAbilities[1]!.cost.tap
#guard roguesPassage.activatedAbilities[1]!.cost.mana == ManaCost.ofGeneric 4
#guard mentions orcishSiegemaster.summary "trample"
#guard mentions orcishSiegemaster.summary "Other Orcs and Goblins"
#guard mentions orcishSiegemaster.summary "greatest power"
#guard orcishSiegemaster.staticAbilities.size == 1
#guard orcishSiegemaster.triggeredAbilities.size == 1
#guard mentions battleScarredGoblin.summary "becomes blocked"
#guard battleScarredGoblin.triggeredAbilities.size == 1
#guard mentions giftOfStrands.summary "flash"
#guard mentions giftOfStrands.summary "Enchanted creature"
#guard giftOfStrands.staticAbilities.size == 1
#guard giftOfStrands.triggeredAbilities.size == 1
#guard mentions raggedShortSpear.summary "Equipped creature"
#guard mentions raggedShortSpear.summary "equip"
#guard raggedShortSpear.isEquipment
#guard hawkeyeSBow.isEquipment
#guard hawkeyeSBow.staticAbilities == #[.equippedCreatureGetsAndHas 1 0 #[Keyword.reach]]
#guard hawkeyeSBow.triggeredAbilities == #[.onWatch Effect.watchEquippedTappedDamage]
#guard hawkeyeSBow.allActivatedAbilities.size == 1
#guard hawkeyeSBow.allActivatedAbilities[0]!.timing == .sorcery
#guard hawkeyeSBow.allActivatedAbilities[0]!.effect == Effect.attachToTargetCreatureYouControl
#guard hawkeyeSBow.allActivatedAbilities[0]!.cost.mana == (ManaCost.ofGeneric 1)
#guard mentions hawkeyeSBow.summary "Equipped creature"
#guard mentions hawkeyeSBow.summary "becomes tapped"
#guard mentions hawkeyeSBow.summary "equip"
#guard raggedShortSpear.staticAbilities.size == 1
#guard raggedShortSpear.triggeredAbilities.size == 1
#guard raggedShortSpear.allActivatedAbilities.size == 1
#guard mentions crudeBentBlade.summary "Equipped creature"
#guard mentions crudeBentBlade.summary "equip"
#guard mentions crudeBentBlade.summary "target opponent"
#guard crudeBentBlade.isEquipment
#guard crudeBentBlade.staticAbilities.size == 1
#guard crudeBentBlade.triggeredAbilities.size == 1
#guard crudeBentBlade.allActivatedAbilities.size == 1
#guard crudeBentBlade.triggeredAbilities == #[.onEnterTargetOpponentSacrificesCreature]
#guard mentions galadhrimGuide.summary "scry 2"
#guard galadhrimGuide.triggeredAbilities.size == 1
#guard galadhrimGuide.triggeredAbilities == #[.onEnterScry 2]
#guard mentions elvishVisionary.summary "draw a card"
#guard elvishVisionary.triggeredAbilities.size == 1
#guard elvishVisionary.triggeredAbilities == #[.onEnterDraw 1]
#guard mentions quarrel.summary "deals damage equal to its power"
#guard quarrel.isInstant
#guard quarrel.requiresTarget
#guard quarrel.spellEffect == some (Effect.creatureYouControlDealsPowerToOppCreature)
#guard mentions smiteTheDeathless.summary "loses indestructible"
#guard mentions smiteTheDeathless.summary "exile it instead"
#guard smiteTheDeathless.isInstant
#guard smiteTheDeathless.requiresTarget
#guard smiteTheDeathless.spellEffect == some (Effect.dealDamageLoseIndestructibleExile 3)
#guard mentions woodElves.summary "Forest card"
#guard woodElves.triggeredAbilities.size == 1
#guard woodElves.triggeredAbilities == #[.onEnterSearchForest]
#guard mentions elvishArchdruid.summary "Other Elf creatures"
#guard mentions elvishArchdruid.summary "for each Elf"
#guard elvishArchdruid.staticAbilities.size == 1
#guard elvishArchdruid.staticAbilities == #[.otherCreaturesGet #[.elf] 1 1]
#guard elvishArchdruid.activatedAbilities.any fun ab =>
  ab.manaProduction?.any fun mp =>
    mp.spec == .sequence #[(.colored .green, .count (.inZones .battlefield (.all #[.hasSubtype (.literal .elf), .controlledBy .you])))]
#guard mentions mirkwoodElk.summary "trample"
#guard mentions mirkwoodElk.summary "Elf card"
#guard KeywordAbility.hasTrample mirkwoodElk.keywords
#guard mirkwoodElk.triggeredAbilities.size == 1
#guard mirkwoodElk.triggeredAbilities == #[.onEnterOrAttackReturnElfGainLife]
#guard mentions celebornTheWise.summary "one or more Elves"
#guard mentions celebornTheWise.summary "looked at"
#guard celebornTheWise.triggeredAbilities.size == 2
#guard celebornTheWise.triggeredAbilities ==
  #[.onAttackWithElvesScry 1, .onScryPumpSelfForEachLookedAt]
#guard mentions galionElvenkingsButler.summary "base power and toughness"
#guard galionElvenkingsButler.triggeredAbilities.size == 1
#guard galionElvenkingsButler.triggeredAbilities == #[.onAttackSetOtherBasePT]
#guard mentions lothlorienLookout.summary "scry 1"
#guard lothlorienLookout.triggeredAbilities.size == 1
#guard lothlorienLookout.triggeredAbilities == #[.onAttackScry 1]
#guard mentions woodlandWeavemaster.summary "vigilance"
#guard mentions woodlandWeavemaster.summary "another Elf"
#guard mentions woodlandWeavemaster.summary "any one color"
#guard KeywordAbility.hasVigilance woodlandWeavemaster.keywords
#guard woodlandWeavemaster.triggeredAbilities.size == 1
#guard woodlandWeavemaster.triggeredAbilities == #[.onAnotherElfYouControlEntersGets1]
#guard woodlandWeavemaster.activatedAbilities.any fun ab =>
  ab.manaProduction?.any fun mp => mp.spec == .oneOf .anyColor (.objectStat .power .this)
#guard mentions oliphaunt.summary "trample"
#guard mentions oliphaunt.summary "+2/+0"
#guard mentions oliphaunt.summary "Mountaincycling"
#guard KeywordAbility.hasTrample oliphaunt.keywords
#guard oliphaunt.triggeredAbilities.size == 1
#guard oliphaunt.triggeredAbilities == #[.onAttackOtherGets2AndTrample]
#guard oliphaunt.allActivatedAbilities.size == 1
#guard oliphaunt.allActivatedAbilities[0]!.effect == Effect.searchLandTypeToHand "Mountain"
#guard mentions wargTactics.summary "Choose one"
#guard mentions wargTactics.summary "hexproof"
#guard wargTactics.isModal
#guard wargTactics.modes.size == 2
#guard mentions goblinCratermaker.summary "Choose one"
#guard mentions goblinCratermaker.summary "colorless nonland"
#guard goblinCratermaker.activatedAbilities.size == 1
#guard mentions beornsHospitality.summary "a land you control enters"
#guard mentions beornsHospitality.summary "Bear creature"
#guard beornsHospitality.triggeredAbilities.size == 1
#guard beornsHospitality.activatedAbilities.size == 1
#guard mentions mirkwoodPathmaker.summary "lands you control"
#guard mentions mirkwoodPathmaker.summary "*/*"
#guard mirkwoodPathmaker.staticAbilities.size == 1
#guard mirkwoodPathmaker.power == some (.star 0)
#guard mirkwoodPathmaker.toughness == some (.star 0)
#guard mentions ologHaiCrusher.summary "trample"
#guard mentions ologHaiCrusher.summary "can't block unless"
#guard KeywordAbility.hasTrample ologHaiCrusher.keywords
#guard ologHaiCrusher.staticAbilities.size == 1
#guard ologHaiCrusher.staticAbilities == #[.cantBlockUnlessYouControl #[.goblin, .orc]]
#guard mentions gandalfSparkStarter.summary "reach"
#guard mentions gandalfSparkStarter.summary "divided as you choose"
#guard KeywordAbility.hasReach gandalfSparkStarter.keywords
#guard gandalfSparkStarter.triggeredAbilities.size == 1
#guard gandalfSparkStarter.triggeredAbilities == #[.onEnterDealDividedDamage 3 3]
#guard mentions goblinFireleaper.summary "+1/+0"
#guard mentions goblinFireleaper.summary "dies"
#guard goblinFireleaper.activatedAbilities.size == 1
#guard goblinFireleaper.triggeredAbilities.size == 1
#guard goblinFireleaper.triggeredAbilities == #[.onDiesDealDamageEqualToPowerToOppCreature]
#guard mentions desolationProwler.summary "Pay 2 life"
#guard mentions desolationProwler.summary "+2/+2"
#guard desolationProwler.activatedAbilities.size == 1
#guard desolationProwler.activatedAbilities[0]!.effect == Effect.sourceGets 2 2
#guard desolationProwler.activatedAbilities[0]!.cost.payLife == 2
#guard desolationProwler.activatedAbilities[0]!.turnLimit? == some 1
#guard mentions raveningWarg.summary "deathtouch"
#guard mentions raveningWarg.summary "while you control a creature with power 4 or greater"
#guard mentions raveningWarg.summary "power 4 or greater"
#guard KeywordAbility.hasDeathtouch raveningWarg.keywords
#guard raveningWarg.triggeredAbilities.size == 1
#guard raveningWarg.triggeredAbilities == #[.onAttackFerociousGainLife 2]
#guard mentions gollumSilentSlinker.summary "menace"
#guard !mentions gollumSilentSlinker.summary "can't be blocked except"
#guard KeywordAbility.hasMenace gollumSilentSlinker.keywords
#guard gollumSilentSlinker.power == some (.fixed 4)
#guard gollumSilentSlinker.toughness == some (.fixed 3)
#guard mentions bilbosDeadlySlice.summary "Destroy target creature."
#guard bilbosDeadlySlice.isInstant
#guard bilbosDeadlySlice.spellEffect == some (Effect.destroyCreature)
#guard bilbosDeadlySlice.requiresTarget
#guard bilbosDeadlySlice.hasCastKind .destroyCreature
#guard mentions infernoTitan.summary "+1/+0"
#guard mentions infernoTitan.summary "divided as you choose"
#guard infernoTitan.activatedAbilities.size == 1
#guard infernoTitan.triggeredAbilities.size == 1
#guard infernoTitan.triggeredAbilities == #[.onEnterOrAttackDealDividedDamage 3 3]
#guard mentions guttersnipe.summary "instant or sorcery"
#guard mentions guttersnipe.summary "each opponent"
#guard guttersnipe.triggeredAbilities.size == 1
#guard guttersnipe.triggeredAbilities == #[.onCastInstantOrSorceryDealDamageToEachOpponent 2]
#guard mentions guardianOfTheHalls.summary "trample"
#guard mentions guardianOfTheHalls.summary "+1/+1"
#guard KeywordAbility.hasTrample guardianOfTheHalls.keywords
#guard guardianOfTheHalls.activatedAbilities.size == 1
#guard guardianOfTheHalls.activatedAbilities[0]!.effect == Effect.putPlusOnePlusOneOnSource 3
#guard guardianOfTheHalls.activatedAbilities[0]!.cost.mana ==
  ManaCost.ofGenericAndColors 5 [.green, .green]
#guard mentions improvisedClub.summary "additional cost"
#guard mentions improvisedClub.summary "4 damage"
#guard improvisedClub.isInstant
#guard improvisedClub.spellEffect == some (Effect.dealDamage 4)
#guard improvisedClub.additionalCosts == #[AdditionalCostSpec.mandatory CostSpec.sacrificeArtifactOrCreature]
#guard improvisedClub.requiresTarget
#guard mentions fireOfOrthanc.summary "artifact or land"
#guard mentions fireOfOrthanc.summary "can't block this turn"
#guard fireOfOrthanc.isSorcery
#guard fireOfOrthanc.spellEffect == some (Effect.destroyArtifactOrLandNonflyersCantBlock)
#guard fireOfOrthanc.requiresTarget
#guard mentions smaugTheGreatCalamity.summary "flying"
#guard mentions smaugTheGreatCalamity.summary "Spew Flame"
#guard KeywordAbility.hasFlying smaugTheGreatCalamity.keywords
#guard smaugTheGreatCalamity.hasAdventure
#guard mentions beornReluctantHost.summary "trample"
#guard mentions beornReluctantHost.summary "Till and Tend"
#guard mentions beornReluctantHost.summary "additional land"
#guard KeywordAbility.hasTrample beornReluctantHost.keywords
#guard beornReluctantHost.hasAdventure

/- Structured abilities still print when Oracle text is absent. -/
#guard
  let c := creature "Silent Elves" ManaCost.empty #[] 1 1
    (activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .green, .const 1)])])
  mentions c.abilitiesText "{T}: Add {G}" &&
    mentions c.summary "{T}: Add {G}" &&
    !mentions c.summary "{0}"

#guard
  let c := creature "Silent Ornithopter" { symbols := #[.generic 0] } #[] 0 2
  mentions c.summary "{0}"

#guard
  let c := creature "Silent Siege" ManaCost.empty #[] 0 5
    (keywords := #[Keyword.trample])
    (staticAbilities := #[.otherCreaturesHaveTrample #[.orc, .goblin]])
    (triggeredAbilities := #[.onAttackPumpByGreatestPower])
  mentions c.abilitiesText "Other Orcs and Goblins" &&
    mentions c.abilitiesText "greatest power" &&
    mentions c.summary "trample"

#guard
  let c := creature "Silent Scar" ManaCost.empty #[] 2 2
    (triggeredAbilities := #[.onBecomesBlockedDeal1ToBlockers])
  mentions c.abilitiesText "becomes blocked" &&
    mentions c.abilitiesText "each creature blocking this permanent"

#guard
  let c := aura "Silent Strands" ManaCost.empty ""
    (keywords := #[Keyword.flash])
    (staticAbilities := #[.enchantedCreatureGets 3 3])
    (triggeredAbilities := #[.onEnterScry 2])
  mentions c.abilitiesText "Enchanted creature gets +3/+3" &&
    mentions c.abilitiesText "scry 2" &&
    mentions c.summary "flash"

#guard
  let c := creature "Silent Visionary" ManaCost.empty #[] 1 1
    (triggeredAbilities := #[.onEnterDraw 1])
  mentions c.abilitiesText "draw a card"

#guard
  let c := creature "Silent Wood Elves" ManaCost.empty #[] 1 1
    (triggeredAbilities := #[.onEnterSearchForest])
  mentions c.abilitiesText "Forest card" &&
    mentions c.abilitiesText "onto the battlefield"

#guard
  let c := creature "Silent Archdruid" ManaCost.empty #[.elf, .druid] 2 2
    (staticAbilities := #[.otherCreaturesGet #[.elf] 1 1])
    (activatedAbilities := #[ActivatedAbility.manaAbility
      (.sequence #[(.colored .green, .count (.inZones .battlefield (.all #[.hasSubtype (.literal .elf), .controlledBy .you])))])])
  mentions c.abilitiesText "Other Elf creatures you control get +1/+1" &&
    mentions c.abilitiesText "{T}: Add {G} for each Elf you control" &&
    !mentions c.abilitiesText "{T}: Add {G};" &&
    c.manaAbilities == #[.colored .green]

#guard
  let c := creature "Silent Weavemaster" ManaCost.empty #[.elf, .druid] 1 2
    (keywords := #[Keyword.vigilance])
    (triggeredAbilities := #[.onAnotherElfYouControlEntersGets1])
    (activatedAbilities := #[ActivatedAbility.manaAbility
      (.oneOf .anyColor (.objectStat .power .this))
      (restriction := some .elf)])
  mentions c.summary "vigilance" &&
    mentions c.abilitiesText "another Elf you control enters" &&
    mentions c.abilitiesText "any one color" &&
    mentions c.abilitiesText "Elf spells" &&
    c.manaAbilities.size == 5

#guard
  let c := artifact "Silent Spear" ManaCost.empty ""
    (subtypes := #[.equipment])
    (staticAbilities := #[.equippedCreatureGets 2 0])
    (triggeredAbilities := #[.onEnterMayDiscardDraw 2])
    (activatedAbilities := #[equipAbility (ManaCost.ofGeneric 3)])
  mentions c.abilitiesText "Equipped creature gets +2/+0" &&
    mentions c.abilitiesText "you may discard a card" &&
    mentions c.abilitiesText "Equip {3}"

#guard
  let c := artifact "Silent Blade" ManaCost.empty ""
    (subtypes := #[.equipment])
    (staticAbilities := #[.equippedCreatureGets 2 1])
    (triggeredAbilities := #[.onEnterTargetOpponentSacrificesCreature])
    (activatedAbilities := #[equipAbility (ManaCost.ofGeneric 2)])
  mentions c.abilitiesText "Equipped creature gets +2/+1" &&
    mentions c.abilitiesText "target opponent sacrifices a creature" &&
    mentions c.abilitiesText "Equip {2}"

#guard
  let c := enchantment "Silent Hospitality" ManaCost.empty ""
    (triggeredAbilities := #[.onLandYouControlEntersPlusOnePlusOne])
    (activatedAbilities := #[
      activated (Effect.becomeBearCreatureWithLandsPT)
        (ManaCost.ofGenericAndColors 5 [.green, .green])])
  mentions c.abilitiesText "land you control enters" &&
    mentions c.abilitiesText "Bear creature" &&
    mentions c.abilitiesText "{5}{G}{G}"

#guard
  let c := creature "Silent Attercop" ManaCost.empty #[.spider] 2 1
    (keywords := #[Keyword.reach, Keyword.deathtouch])
    (triggeredAbilities := #[(.onLandYouControlEntersGets 1 1)])
  mentions c.summary "reach" &&
    mentions c.summary "deathtouch" &&
    mentions c.abilitiesText "land you control enters" &&
    mentions c.abilitiesText "+1/+1 until end of turn"

#guard
  let c := card "Silent Pathmaker" #[.creature]
    (staticAbilities := #[.powerToughnessEqualLandsYouControl])
  mentions c.abilitiesText "lands you control" &&
    mentions c.summary "*/*"

#guard
  let c := card "Silent Crusher" #[.creature]
    (keywords := #[Keyword.trample])
    (staticAbilities := #[.cantBlockUnlessYouControl #[.goblin, .orc]])
  mentions c.abilitiesText "can't block unless you control a Goblin or Orc" &&
    mentions c.summary "trample"

#guard
  let c := card "Silent Spark" #[.creature]
    (keywords := #[Keyword.reach])
    (triggeredAbilities := #[.onEnterDealDividedDamage 3 3])
  mentions c.abilitiesText "divided as you choose" &&
    mentions c.abilitiesText "one, two, or three" &&
    mentions c.summary "reach"

#guard
  let c := card "Silent Fireleaper" #[.creature]
    (activatedAbilities := #[
      activated (Effect.sourceGets 1 0) (ManaCost.ofGenericAndColor 1 .red)])
    (triggeredAbilities := #[.onDiesDealDamageEqualToPowerToOppCreature])
  mentions c.abilitiesText "+1/+0" &&
    mentions c.abilitiesText "dies" &&
    mentions c.abilitiesText "{1}{R}"

#guard
  let c := land "Silent Passage" ""
    (activatedAbilities := #[
      ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)]),
      activated (Effect.targetCantBeBlockedThisTurn) (ManaCost.ofGeneric 4) (tap := true)])
  mentions c.abilitiesText "{T}: Add {C}" &&
    mentions c.abilitiesText "can't be blocked this turn" &&
    mentions c.abilitiesText "{4}" &&
    mentions c.abilitiesText "{T}"

#guard
  let c := card "Silent Titan" #[.creature]
    (activatedAbilities := #[activated (Effect.sourceGets 1 0) (ManaCost.ofColor .red)])
    (triggeredAbilities := #[.onEnterOrAttackDealDividedDamage 3 3])
  mentions c.abilitiesText "+1/+0" &&
    mentions c.abilitiesText "enters or attacks" &&
    mentions c.abilitiesText "divided as you choose" &&
    mentions c.abilitiesText "{R}"

#guard
  let c := creature "Silent Elk" ManaCost.empty #[] 6 6
    (keywords := #[Keyword.trample])
    (triggeredAbilities := #[.onEnterOrAttackReturnElfGainLife])
  mentions c.abilitiesText "Elf card" &&
    mentions c.abilitiesText "graveyard" &&
    mentions c.abilitiesText "gain life" &&
    mentions c.summary "trample"

#guard
  let c := creature "Silent Celeborn" ManaCost.empty #[] 3 3
    (triggeredAbilities := #[.onAttackWithElvesScry 1, .onScryPumpSelfForEachLookedAt])
  mentions c.abilitiesText "one or more Elves" &&
    mentions c.abilitiesText "scry 1" &&
    mentions c.abilitiesText "looked at"

#guard
  let c := creature "Silent Snipe" ManaCost.empty #[] 2 2
    (triggeredAbilities := #[.onCastInstantOrSorceryDealDamageToEachOpponent 2])
  mentions c.abilitiesText "instant or sorcery" &&
    mentions c.abilitiesText "each opponent"

#guard
  let c := creature "Silent Guardian" ManaCost.empty #[] 2 2
    (keywords := #[Keyword.trample])
    (activatedAbilities := #[
      activated (Effect.putPlusOnePlusOneOnSource 3)
        (ManaCost.ofGenericAndColors 5 [.green, .green])])
  mentions c.abilitiesText "Put 3 +1/+1 counters" &&
    mentions c.abilitiesText "{5}{G}{G}" &&
    mentions c.summary "trample"

#guard
  let c := creature "Silent Butler" ManaCost.empty #[] 4 4
    (triggeredAbilities := #[.onAttackSetOtherBasePT])
  mentions c.abilitiesText "up to one other target" &&
    mentions c.abilitiesText "base power and toughness"

#guard
  let c := creature "Silent Lookout" ManaCost.empty #[] 1 3
    (triggeredAbilities := #[.onAttackScry 1])
  mentions c.abilitiesText "Whenever this creature attacks" &&
    mentions c.abilitiesText "scry 1"

#guard
  let c := creature "Silent Warg" ManaCost.empty #[.wolf] 2 2
    (keywords := #[Keyword.deathtouch])
    (triggeredAbilities := #[.onAttackFerociousGainLife 2])
  mentions c.summary "deathtouch" &&
    mentions c.abilitiesText "power 4 or greater" &&
    mentions c.abilitiesText "you gain 2 life"

#guard
  let c := creature "Silent Slinker" ManaCost.empty #[] 4 3
    (oracleText := "Menace (This creature can't be blocked except by two or more creatures.)")
    (keywords := #[Keyword.menace])
  mentions c.summary "menace" &&
    !mentions c.summary "can't be blocked except" &&
    CardDef.isKeywordRestatement c.keywords
      "Menace (This creature can't be blocked except by two or more creatures.)"

#guard
  let c := creature "Silent Oliphaunt" ManaCost.empty #[] 6 4
    (keywords := #[Keyword.trample])
    (triggeredAbilities := #[.onAttackOtherGets2AndTrample])
  mentions c.abilitiesText "+2/+0" &&
    mentions c.abilitiesText "gains trample" &&
    mentions c.summary "trample"

end Mtg.Engine.Tests.CardTextSuite

/-! ## Consolidated from `Cases.lean` -/

/-!
# Case Cards (CR 720) & Solved (CR 702.169)

End-to-end parser, `ToOracle` round-trip, and runtime gameplay tests covering
every subrule of CR 720 (`720.1–720.3c`) and CR 702.169 (`702.169a–d`):
- `To solve — [Condition]` end-step intervening-if trigger (CR 720.3a / 603.4)
- `Solved` designation persistence across control change and phasing, Layer 6
  independence from abilities, non-copiability, and reset on leaving the
  battlefield (CR 720.3b / 702.26d / 113.7a)
- `Solved — [Static]` abilities including continuous buffs, cost reductions,
  replacements, conditional statics, and bare keyword lines (CR 702.169b / 720.3c)
- `Solved — [Triggered]` abilities including regular triggers, non-intervening-if
  destruction-in-response resolution, look-back dies triggers (`EventObject.solved`,
  CR 603.10a), intervening-if and modal triggers, state-triggered abilities
  (CR 603.8), triggered mana abilities (CR 605.1b), and explicit
  `"This ability triggers only if this Case is solved."` wording (CR 702.169c / 720.3c)
- `Solved — [Activated]` abilities including sacrifice/sorcery abilities, extra
  activation conditions, activated mana abilities with `ManaSolver` integration
  (CR 605.1a), and explicit `"Activate only if this Case is solved."` wording
  (CR 702.169d / 720.3c)
-/

namespace Mtg.Engine.Tests.CasesSuite
open Mtg.Engine
open Mtg.Engine.Catalog

private def caseMain : Game :=
  emptyHand (skipTo started .precombatMain 40) ⟨0⟩

private def caseNextMainOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "caseNextMainOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .precombatMain && g.activePlayer == p &&
          g.stack.isEmpty && g.pending == .none then g
      else
        let left' := left || g.step != .precombatMain || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def caseNextUpkeepOf (g : Game) (p : PlayerId) : Game :=
  let rec go (g : Game) (left : Bool) : Nat → Game
    | 0 => panic! "caseNextUpkeepOf fuel exhausted"
    | n + 1 =>
      if left && g.step == .upkeep && g.activePlayer == p && g.pending == .none then g
      else
        let left' := left || g.step != .upkeep || g.activePlayer != p
        go (applyIdle g) left' n
  go g false 240

private def caseRoundtripOk (c : CardDef) : Bool :=
  c.modellingError?.isNone &&
    match parseOracleCard c.renderFullOracle with
    | .ok c2 => c2 == c
    | .error _ => false

/-! ### 1. Parser & Canonical `ToOracle` Round-Trip Across All CR 720 / 702.169 Forms -/

private def caseActivatedSacCard : CardDef :=
  fromOracle [
    "Case of the Stashed Clue", "{1}{B}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — {1}{B}, Sacrifice this Case: Draw two cards. Activate only as a sorcery."
  ]

private def caseActivatedExtraCondCard : CardDef :=
  fromOracle [
    "Case of the Timed Key", "{1}{U}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — {1}: Draw a card. Activate only during your turn."
  ]

private def caseActivatedManaCard : CardDef :=
  fromOracle [
    "Case of the Hidden Grove", "{1}{G}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — {T}: Add {G}."
  ]

private def caseActivatedManaExplicitCard : CardDef :=
  fromOracle [
    "Case of the Hidden Grove", "{1}{G}", "Enchantment — Case",
    "To solve — You control a creature.",
    "{T}: Add {G}. Activate only if this Case is solved."
  ]

private def caseTriggeredCastCard : CardDef :=
  fromOracle [
    "Case of the Ransacked Scroll", "{2}{U}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Whenever you cast an instant or sorcery spell, draw a card."
  ]

private def caseTriggeredCastExplicitCard : CardDef :=
  fromOracle [
    "Case of the Ransacked Scroll", "{2}{U}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Whenever you cast an instant or sorcery spell, draw a card. This ability triggers only if this Case is solved."
  ]

private def caseTriggeredIntervCard : CardDef :=
  fromOracle [
    "Case of the Watchful Dawn", "{1}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — At the beginning of your upkeep, if you control a creature, draw a card."
  ]

private def caseTriggeredModalCard : CardDef :=
  fromOracle [
    "Case of the Twin Leads", "{2}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — At the beginning of your upkeep, choose one —",
    "• Draw a card.",
    "• You gain 2 life."
  ]

private def caseTriggeredDiesCard : CardDef :=
  fromOracle [
    "Case of the Final Testament", "{1}{B}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — When this Case is put into a graveyard from the battlefield, draw two cards."
  ]

private def caseTriggeredManaCard : CardDef :=
  fromOracle [
    "Case of the Verdant Spring", "{2}{G}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Whenever you tap a land for mana, add an additional {G}."
  ]

private def caseStateTriggerCard : CardDef :=
  fromOracle [
    "Case of the Empty Room", "{1}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — When you control no creatures, sacrifice this Case."
  ]

private def caseStateCounterCard : CardDef :=
  fromOracle [
    "Case of the Charged Sigil", "{1}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — When there are two or more charge counters on this enchantment, exile it."
  ]

private def caseStaticCostCard : CardDef :=
  fromOracle [
    "Case of the Arcane Ledger", "{1}{U}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Instant and sorcery spells you cast cost {1} less to cast."
  ]

private def caseStaticReplCard : CardDef :=
  fromOracle [
    "Case of the Growing Garden", "{1}{G}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — If one or more +1/+1 counters would be put on a creature you control, twice that many +1/+1 counters are put on that creature instead."
  ]

private def caseStaticKeywordCard : CardDef :=
  fromOracle [
    "Case of the Iron Vault", "{2}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — Indestructible"
  ]

private def caseStaticCondCard : CardDef :=
  fromOracle [
    "Case of the Sunlit Hall", "{2}{W}", "Enchantment — Case",
    "To solve — You control a creature.",
    "Solved — During your turn, creatures you control get +1/+1."
  ]

private def caseDirectManaLine? : Option ActivatedAbility :=
  Parser.parseManaAbilityLine "Solved — {T}: Add {G}." "Case of the Hidden Grove"

private def caseDirectManaExtraLine? : Option ActivatedAbility :=
  Parser.parseManaAbilityLine "Solved — {T}: Add {G}. Activate only during your turn." "Case of the Hidden Grove"

#guard
  let solvedCond := Condition.thisMatches (.hasDesignation .solved)
  caseRoundtripOk caseActivatedSacCard &&
  caseRoundtripOk caseActivatedExtraCondCard &&
  caseRoundtripOk caseActivatedManaCard &&
  caseActivatedManaCard == caseActivatedManaExplicitCard &&
  caseRoundtripOk caseTriggeredCastCard &&
  caseTriggeredCastCard == caseTriggeredCastExplicitCard &&
  caseRoundtripOk caseTriggeredIntervCard &&
  caseRoundtripOk caseTriggeredModalCard &&
  caseRoundtripOk caseTriggeredDiesCard &&
  caseRoundtripOk caseTriggeredManaCard &&
  caseRoundtripOk caseStateCounterCard &&
  caseRoundtripOk caseStaticCostCard &&
  caseRoundtripOk caseStaticReplCard &&
  caseRoundtripOk caseStaticKeywordCard &&
  caseRoundtripOk caseStaticCondCard &&
  caseStaticKeywordCard.keywords.isEmpty &&
  (caseDirectManaLine?.map (·.condition?) == some (some solvedCond)) &&
  (caseDirectManaExtraLine?.map (·.condition?) == some (some (.all #[.isYourTurn, solvedCond])))

/-! ### 2. CR 702.169d: `Solved — [Activated]` Abilities & Activated Mana Abilities -/

-- Regular sacrifice + sorcery activated ability and extra `"Activate only during your turn."` condition.
#guard
  let g0 := addPermanent (addPermanent caseMain caseActivatedSacCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withBlackMana g0 ⟨0⟩ 4
  let cid := (namedPermanent g0 "Case of the Stashed Clue").id
  -- Unsolved: cannot activate even at sorcery speed with mana available.
  let blockedUnsolved := !(g0.applyAction ⟨0⟩ (.activate cid 0)).isOk
  -- Solve at end step, then advance to opponent's main phase: sorcery timing still blocks it.
  let gSol := Idle.settle (skipTo g0 .end 40) 20
  let cidSol := (namedPermanent gSol "Case of the Stashed Clue").id
  let isSolved := (gSol.object! cidSol).status.solved
  let gOpp := caseNextMainOf gSol ⟨1⟩
  let gOpp := withBlackMana gOpp ⟨0⟩ 4
  let gOppPass := mustApply gOpp ⟨1⟩ .pass
  let blockedOppTurn := !(gOppPass.applyAction ⟨0⟩ (.activate cidSol 0)).isOk
  -- Back on player 0's main phase: activation succeeds, sacrifices the Case, and draws 2 cards.
  let gMine := withBlackMana (caseNextMainOf gSol ⟨0⟩) ⟨0⟩ 4
  let handBefore := (gMine.player ⟨0⟩).hand.size
  let gAct := Idle.settle (mustApply (mustApply gMine ⟨0⟩ (.activate cidSol 0)) ⟨0⟩ .pay) 20
  let activatedOk := !onBattlefield gAct "Case of the Stashed Clue" &&
    (gAct.player ⟨0⟩).hand.size == handBefore + 2
  -- Extra condition `"Activate only during your turn."` conjoined with Solved.
  let gE0 := withBlueMana (addPermanent (addPermanent caseMain caseActivatedExtraCondCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 2
  let eid := (namedPermanent gE0 "Case of the Timed Key").id
  let extraBlockedUnsolved := !(gE0.applyAction ⟨0⟩ (.activate eid 0)).isOk
  let gESol := Idle.settle (skipTo gE0 .end 40) 20
  let gEOpp := mustApply (withBlueMana (caseNextMainOf gESol ⟨1⟩) ⟨0⟩ 2) ⟨1⟩ .pass
  let extraBlockedOppTurn := !(gEOpp.applyAction ⟨0⟩ (.activate eid 0)).isOk
  let gEMine := withBlueMana (caseNextMainOf gESol ⟨0⟩) ⟨0⟩ 2
  let eHandBefore := (gEMine.player ⟨0⟩).hand.size
  let gEAct := Idle.settle (mustApply (mustApply gEMine ⟨0⟩ (.activate eid 0)) ⟨0⟩ .pay) 20
  let extraOk := (gEAct.player ⟨0⟩).hand.size == eHandBefore + 1
  blockedUnsolved && isSolved && blockedOppTurn && activatedOk &&
    extraBlockedUnsolved && extraBlockedOppTurn && extraOk

-- CR 702.169d + CR 605.1a: `Solved —` activated mana ability & `ManaSolver` reachability.
#guard
  let greenSpell := fromOracle ["Tiny Growth", "{G}", "Instant", "You gain 1 life."]
  let g0 := addToHand (addPermanent (addPermanent caseMain caseActivatedManaCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) greenSpell ⟨0⟩
  let mid := (namedPermanent g0 "Case of the Hidden Grove").id
  let spId := (handCardNamed g0 ⟨0⟩ "Tiny Growth").id
  -- Unsolved: cannot activate mana ability and ManaSolver cannot afford {G} using it.
  let manaBlockedUnsolved := !(g0.applyAction ⟨0⟩ (.activateManaAbility mid 0 #[.colored .green])).isOk
  let sp0 := g0.object! spId
  let solverBlockedUnsolved := !g0.canPaySpellCostFromSources ⟨0⟩ sp0 (g0.playManaCost sp0 sp0.printed)
  -- Solve at end step, advance to next main: mana ability works stacklessly and ManaSolver sees {G}!
  let gSol := caseNextMainOf (Idle.settle (skipTo g0 .end 40) 20) ⟨0⟩
  let spSol := gSol.object! spId
  let solverReadySolved := gSol.canPaySpellCostFromSources ⟨0⟩ spSol (gSol.playManaCost spSol spSol.printed)
  let gTap := mustApply gSol ⟨0⟩ (.activateManaAbility mid 0 #[.colored .green])
  let stacklessManaOk := gTap.stack.isEmpty && (gTap.player ⟨0⟩).manaPool.green == 1
  let lifeBefore := (gTap.player ⟨0⟩).life
  let gCast := Idle.settle (mustApply (mustApply gTap ⟨0⟩ (.cast spId)) ⟨0⟩ .pay) 20
  let castWithCaseManaOk := (gCast.player ⟨0⟩).life == lifeBefore + 1 &&
    (gCast.object! mid).status.tapped
  manaBlockedUnsolved && solverBlockedUnsolved && solverReadySolved && stacklessManaOk && castWithCaseManaOk

/-! ### 3. CR 702.169c: `Solved — [Triggered]` Abilities (Regular, Destroy-in-Response, LKI Dies, Intervening-If, State, Mana) -/

-- Spell-cast trigger: does not fire while unsolved; fires when solved; STILL resolves if Case is destroyed in response (CR 702.169c / 113.7a).
#guard
  let pingInstant := fromOracle ["Quick Note", "{U}", "Instant", "You gain 1 life."]
  let destroyEnch := fromOracle ["Disenchant Test", "{W}", "Instant", "Destroy target enchantment."]
  let g0 := addToHand (addPermanent (addPermanent caseMain caseTriggeredCastCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) pingInstant ⟨0⟩
  let g0 := withBlueMana g0 ⟨0⟩ 2
  -- Unsolved: casting an instant does not trigger the Case.
  let gCastUnsol := mustApply (mustApply g0 ⟨0⟩ (.cast (handCardNamed g0 ⟨0⟩ "Quick Note").id)) ⟨0⟩ .pay
  let noTrigUnsolved := gCastUnsol.stack.size == 1
  -- Solve at end step, then cast Quick Note on next main -> trigger goes on stack!
  let gSol := caseNextMainOf (Idle.settle (skipTo g0 .end 40) 20) ⟨0⟩
  let gSol := addToHand (withWhiteMana (withBlueMana gSol ⟨0⟩ 2) ⟨1⟩ 2) destroyEnch ⟨1⟩
  let cid := (namedPermanent gSol "Case of the Ransacked Scroll").id
  let handBefore := (gSol.player ⟨0⟩).hand.size
  let gCastSol := mustApply (mustApply gSol ⟨0⟩ (.cast (handCardNamed gSol ⟨0⟩ "Quick Note").id)) ⟨0⟩ .pay
  let trigOnStack := gCastSol.stack.size == 2
  -- Opponent destroys the Case in response to its Solved trigger -> trigger STILL resolves and draws a card!
  let gPass := mustApply gCastSol ⟨0⟩ .pass
  let gResp := proposeTargeted gPass ⟨1⟩ (handCardNamed gPass ⟨1⟩ "Disenchant Test").id (.permanent cid)
  let gResp := Idle.settle (mustApply gResp ⟨1⟩ .pay) 20
  let resolvedAfterDestroy := !onBattlefield gResp "Case of the Ransacked Scroll" &&
    (gResp.player ⟨0⟩).hand.size == handBefore - 1 + 1
  noTrigUnsolved && trigOnStack && resolvedAfterDestroy

-- CR 702.169c + CR 603.10a: `Solved —` look-back dies trigger (`EventObject.solved` LKI).
#guard
  let destroyEnch := fromOracle ["Break Case", "{W}", "Instant", "Destroy target enchantment."]
  -- Unsolved Case destroyed -> dies trigger does NOT fire.
  let gU := addToHand (withWhiteMana (addPermanent (addPermanent caseMain caseTriggeredDiesCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) destroyEnch ⟨0⟩
  let uId := (namedPermanent gU "Case of the Final Testament").id
  let uHand := (gU.player ⟨0⟩).hand.size
  let gU := proposeTargeted gU ⟨0⟩ (handCardNamed gU ⟨0⟩ "Break Case").id (.permanent uId)
  let gU := Idle.settle (mustApply gU ⟨0⟩ .pay) 20
  let noDiesUnsolved := !onBattlefield gU "Case of the Final Testament" &&
    (gU.player ⟨0⟩).hand.size == uHand - 1
  -- Solved Case destroyed -> dies trigger DOES fire via LKI and draws 2 cards.
  let gS := addPermanent (addPermanent caseMain caseTriggeredDiesCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gS := caseNextMainOf (Idle.settle (skipTo gS .end 40) 20) ⟨0⟩
  let gS := addToHand (withWhiteMana gS ⟨0⟩ 2) destroyEnch ⟨0⟩
  let sId := (namedPermanent gS "Case of the Final Testament").id
  let sHand := (gS.player ⟨0⟩).hand.size
  let gS := proposeTargeted gS ⟨0⟩ (handCardNamed gS ⟨0⟩ "Break Case").id (.permanent sId)
  let gS := Idle.settle (mustApply gS ⟨0⟩ .pay) 20
  let diesSolvedDrewTwo := !onBattlefield gS "Case of the Final Testament" &&
    (gS.player ⟨0⟩).hand.size == sHand - 1 + 2
  noDiesUnsolved && diesSolvedDrewTwo

-- CR 702.169c + CR 605.1b: `Solved —` triggered mana ability & `ManaSolver` integration.
#guard
  let twoGreenSpell := fromOracle ["Double Leaf", "{G}{G}", "Instant", "You gain 2 life."]
  let g0 := addToHand (addForests (addPermanent (addPermanent caseMain caseTriggeredManaCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 1) twoGreenSpell ⟨0⟩
  let fid := (namedPermanent g0 "Forest").id
  let spId := (handCardNamed g0 ⟨0⟩ "Double Leaf").id
  -- Unsolved: tapping the Forest yields only 1 {G} and ManaSolver cannot afford {G}{G}.
  let gTapU := mustApply g0 ⟨0⟩ (.tapForMana fid (.colored .green))
  let unsolOneGreen := gTapU.stack.isEmpty && (gTapU.player ⟨0⟩).manaPool.green == 1
  let sp0 := g0.object! spId
  let unsolCantAfford := !g0.canPaySpellCostFromSources ⟨0⟩ sp0 (g0.playManaCost sp0 sp0.printed)
  -- Solved: tapping the Forest yields 2 {G} without using the stack, and ManaSolver affords {G}{G}!
  let gSol := caseNextMainOf (Idle.settle (skipTo g0 .end 40) 20) ⟨0⟩
  let spSol := gSol.object! spId
  let solCanAfford := gSol.canPaySpellCostFromSources ⟨0⟩ spSol (gSol.playManaCost spSol spSol.printed)
  let gTapS := mustApply gSol ⟨0⟩ (.tapForMana fid (.colored .green))
  let solTwoGreen := gTapS.stack.isEmpty && (gTapS.player ⟨0⟩).manaPool.green == 2
  let lifeBefore := (gTapS.player ⟨0⟩).life
  let gCastS := Idle.settle (mustApply (mustApply gTapS ⟨0⟩ (.cast spId)) ⟨0⟩ .pay) 20
  let castWithBonusMana := (gCastS.player ⟨0⟩).life == lifeBefore + 2
  unsolOneGreen && unsolCantAfford && solCanAfford && solTwoGreen && castWithBonusMana

-- CR 702.169c + CR 603.8 & CR 603.4: `Solved —` state-triggered ability and intervening-if upkeep trigger.
#guard
  let killCreat := fromOracle ["Doom Test", "{B}", "Instant", "Destroy target creature."]
  -- State trigger: unsolved with no creatures does NOT trigger.
  let gStU := Idle.settle (addPermanent caseMain caseStateTriggerCard ⟨0⟩ ⟨0⟩) 10
  let stateNoFireUnsolved := onBattlefield gStU "Case of the Empty Room"
  -- Solve with a creature, then destroy the creature -> state trigger fires and sacrifices the Case!
  let gStS := addPermanent (addPermanent caseMain caseStateTriggerCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gStS := caseNextMainOf (Idle.settle (skipTo gStS .end 40) 20) ⟨0⟩
  let gStS := addToHand (withBlackMana gStS ⟨0⟩ 2) killCreat ⟨0⟩
  let stayedWithBear := onBattlefield gStS "Case of the Empty Room"
  let gStS := proposeTargeted gStS ⟨0⟩ (handCardNamed gStS ⟨0⟩ "Doom Test").id
    (.permanent (namedPermanent gStS "Grizzly Bears").id)
  let gStS := Idle.settle (mustApply gStS ⟨0⟩ .pay) 20
  let stateFiredWhenEmpty := !onBattlefield gStS "Case of the Empty Room"
  -- Intervening-if upkeep trigger: unsolved w/ creature -> no trigger; solved w/o creature -> no trigger; solved w/ creature -> triggers!
  let gI0 := addPermanent (addPermanent caseMain caseTriggeredIntervCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gIUnsolUpk := caseNextUpkeepOf (addPermanent caseMain caseTriggeredIntervCard ⟨0⟩ ⟨0⟩) ⟨0⟩
  let intervNoFireUnsol := gIUnsolUpk.stack.isEmpty
  let gISol := Idle.settle (skipTo gI0 .end 40) 20
  let gISolUpk := caseNextUpkeepOf gISol ⟨0⟩
  let intervFiredWithBear := gISolUpk.stack.size == 1
  let gIKill := addToHand (withBlackMana (caseNextMainOf gISol ⟨0⟩) ⟨0⟩ 2) killCreat ⟨0⟩
  let gIKill := proposeTargeted gIKill ⟨0⟩ (handCardNamed gIKill ⟨0⟩ "Doom Test").id
    (.permanent (namedPermanent gIKill "Grizzly Bears").id)
  let gIKill := Idle.settle (mustApply gIKill ⟨0⟩ .pay) 20
  let gINoBearUpk := caseNextUpkeepOf gIKill ⟨0⟩
  let intervNoFireNoBear := gINoBearUpk.stack.isEmpty
  stateNoFireUnsolved && stayedWithBear && stateFiredWhenEmpty &&
    intervNoFireUnsol && intervFiredWithBear && intervNoFireNoBear

/-! ### 4. CR 702.169b: `Solved — [Static]` Cost Reduction, Bare Keyword & Conditional Static -/

#guard
  let redSpell := fromOracle ["Arcane Spark", "{1}{R}", "Instant", "You gain 1 life."]
  let destroyEnch := fromOracle ["Naturalize Test", "{G}", "Instant", "Destroy target enchantment."]
  -- Cost reduction (`Solved — Instant and sorcery spells you cast cost {1} less to cast.`)
  let gC0 := addToHand (withRedMana (addPermanent (addPermanent caseMain caseStaticCostCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 1) redSpell ⟨0⟩
  let spId := (handCardNamed gC0 ⟨0⟩ "Arcane Spark").id
  let sp0 := gC0.object! spId
  let unsolNeedsTwo := !gC0.canPaySpellCostFromSources ⟨0⟩ sp0 (gC0.playManaCost sp0 sp0.printed)
  let gCSol := withRedMana (caseNextMainOf (Idle.settle (skipTo gC0 .end 40) 20) ⟨0⟩) ⟨0⟩ 1
  let spSol := gCSol.object! spId
  let solCanAffordOne := gCSol.canPaySpellCostFromSources ⟨0⟩ spSol (gCSol.playManaCost spSol spSol.printed)
  let lifeBefore := (gCSol.player ⟨0⟩).life
  let gCCast := Idle.settle (mustApply (mustApply gCSol ⟨0⟩ (.cast spId)) ⟨0⟩ .pay) 20
  let solCostsOne := solCanAffordOne && (gCCast.player ⟨0⟩).life == lifeBefore + 1
  -- Replacement (`Solved — If one or more +1/+1 counters would be put on a creature you control, twice that many ...`)
  let putCounterSpell := fromOracle ["Grow Bear", "{G}", "Instant", "Put a +1/+1 counter on target creature."]
  let gR0 := addToHand (withGreenMana (addPermanent (addPermanent caseMain caseStaticReplCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) putCounterSpell ⟨0⟩
  let rBearU := (namedPermanent gR0 "Grizzly Bears").id
  let gRUnsol := Idle.settle (mustApply (proposeTargeted gR0 ⟨0⟩ (handCardNamed gR0 ⟨0⟩ "Grow Bear").id (.permanent rBearU)) ⟨0⟩ .pay) 20
  let unsolOneCounter := (gRUnsol.object! rBearU).status.plusOnePlusOne == 1
  let gRSol := withGreenMana (caseNextMainOf (Idle.settle (skipTo gR0 .end 40) 20) ⟨0⟩) ⟨0⟩ 2
  let gRSol := Idle.settle (mustApply (proposeTargeted gRSol ⟨0⟩ (handCardNamed gRSol ⟨0⟩ "Grow Bear").id (.permanent rBearU)) ⟨0⟩ .pay) 20
  let solTwoCounters := (gRSol.object! rBearU).status.plusOnePlusOne == 2
  -- Bare keyword (`Solved — Indestructible`)
  let gK0 := addToHand (withGreenMana (addPermanent (addPermanent caseMain caseStaticKeywordCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) ⟨0⟩ 2) destroyEnch ⟨0⟩
  let kid := (namedPermanent gK0 "Case of the Iron Vault").id
  let unsolNotIndestr := !gK0.hasIndestructible (gK0.object! kid)
  let gKSol := caseNextMainOf (Idle.settle (skipTo gK0 .end 40) 20) ⟨0⟩
  let solHasIndestr := gKSol.hasIndestructible (gKSol.object! kid)
  let gKTryKill := proposeTargeted (withGreenMana gKSol ⟨0⟩ 2) ⟨0⟩ (handCardNamed gKSol ⟨0⟩ "Naturalize Test").id (.permanent kid)
  let gKTryKill := Idle.settle (mustApply gKTryKill ⟨0⟩ .pay) 20
  let solSurvivesDestroy := onBattlefield gKTryKill "Case of the Iron Vault"
  -- Conditional static (`Solved — During your turn, creatures you control get +1/+1.`)
  let gD0 := addPermanent (addPermanent caseMain caseStaticCondCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let unsolNoBuff := gD0.power (namedPermanent gD0 "Grizzly Bears") == 2
  let gDSol := caseNextMainOf (Idle.settle (skipTo gD0 .end 40) 20) ⟨0⟩
  let solBuffOnMyTurn := gDSol.power (namedPermanent gDSol "Grizzly Bears") == 3
  let gDOpp := caseNextMainOf gDSol ⟨1⟩
  let solNoBuffOnOppTurn := gDOpp.power (namedPermanent gDOpp "Grizzly Bears") == 2
  unsolNeedsTwo && solCostsOne && unsolOneCounter && solTwoCounters && unsolNotIndestr && solHasIndestr &&
    solSurvivesDestroy && unsolNoBuff && solBuffOnMyTurn && solNoBuffOnOppTurn

/-! ### 5. CR 720.3a–b: Control Change, Phasing, Layer 6 Ability Loss & Copyability -/

#guard
  let pingInstant := fromOracle ["Quick Ping", "{U}", "Instant", "You gain 1 life."]
  -- Start with a solved Case having an activated ability (`Solved — {T}: Add {G}.`)
  let g0 := addPermanent (addPermanent caseMain caseActivatedManaCard ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gSol := caseNextMainOf (Idle.settle (skipTo g0 .end 40) 20) ⟨0⟩
  let cid := (namedPermanent gSol "Case of the Hidden Grove").id
  -- (a) Control change: Player 1 gains control -> stays solved, Player 1 can activate it!
  let gStolen := gSol.createEffect (.layered (.objects #[cid]) (.control ⟨1⟩) .indefinite)
  let staysSolvedOnSteal := (gStolen.object! cid).status.solved && gStolen.controllerOf (gStolen.object! cid) == some ⟨1⟩
  let gP1Turn := caseNextMainOf gStolen ⟨1⟩
  let gP1Tap := mustApply gP1Turn ⟨1⟩ (.activateManaAbility cid 0 #[.colored .green])
  let newCtrlCanActivate := (gP1Tap.player ⟨1⟩).manaPool.green == 1
  -- (b) Phasing (CR 720.3b / 702.26d): phases out and back in -> stays solved!
  let gPhased := gSol.phaseOut (gSol.object! cid)
  let phasedOutStillSolved := (gPhased.object! cid).status.phasedOut && (gPhased.object! cid).status.solved
  let gPhasedIn := caseNextMainOf gPhased ⟨0⟩
  let phasedInStillSolved := !(gPhasedIn.object! cid).status.phasedOut &&
    (gPhasedIn.object! cid).status.solved &&
    ((gPhasedIn.applyAction ⟨0⟩ (.activateManaAbility cid 0 #[.colored .green])).isOk)
  -- (c) Layer 6 `loseAllAbilities` until end of turn: solved designation is NOT an ability!
  let gLost := gSol.createEffect (.layered (.objects #[cid]) (.abilities {} .all) .untilEndOfTurn)
  let solvedSurvivesLoseAll := (gLost.object! cid).status.solved &&
    !(gLost.applyAction ⟨0⟩ (.activateManaAbility cid 0 #[.colored .green])).isOk
  let gRecovered := caseNextMainOf gLost ⟨0⟩
  let abilitiesResumeAfterLoseAll := (gRecovered.object! cid).status.solved &&
    ((gRecovered.applyAction ⟨0⟩ (.activateManaAbility cid 0 #[.colored .green])).isOk)
  -- (d) `To solve —` trigger on the stack while Case loses all abilities (CR 113.7a / 720.3a): still solves!
  let gEnd := skipTo g0 .end 40
  let endTriggered := gEnd.stack.size == 1
  let gEndLost := gEnd.createEffect (.layered (.objects #[cid]) (.abilities {} .all) .untilEndOfTurn)
  let gEndSolved := Idle.settle gEndLost 20
  let solvedDespiteLoseAllOnStack := endTriggered && (gEndSolved.object! cid).status.solved
  -- (e) Copyability (CR 720.3b): copying a solved Case is unsolved; solved Case copying a triggered Case stays solved and triggers!
  let bearId := (namedPermanent gSol "Grizzly Bears").id
  let gCopy1 := gSol.createEffect (.copy bearId caseActivatedManaCard)
  let copyUnsolvedBlocked := !(gCopy1.object! bearId).status.solved &&
    !(gCopy1.applyAction ⟨0⟩ (.activateManaAbility bearId 0 #[.colored .green])).isOk
  let gCopy2 := addToHand (withBlueMana (gSol.createEffect (.copy cid caseTriggeredCastCard)) ⟨0⟩ 2) pingInstant ⟨0⟩
  let gCopy2Cast := mustApply (mustApply gCopy2 ⟨0⟩ (.cast (handCardNamed gCopy2 ⟨0⟩ "Quick Ping").id)) ⟨0⟩ .pay
  let solvedCopyTriggers := (gCopy2Cast.object! cid).status.solved && gCopy2Cast.stack.size == 2
  staysSolvedOnSteal && newCtrlCanActivate &&
    phasedOutStillSolved && phasedInStillSolved &&
    solvedSurvivesLoseAll && abilitiesResumeAfterLoseAll &&
    solvedDespiteLoseAllOnStack && copyUnsolvedBlocked && solvedCopyTriggers

end Mtg.Engine.Tests.CasesSuite
