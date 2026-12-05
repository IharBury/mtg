import Mtg.Engine.Tests.Builders
import Mtg.Demo.Shortcuts
import Mtg.Engine.Fixture
import Mtg.Engine.Catalog.RealityFractureCommander

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

private def mustHoldCheck9b (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Check9b failed: {label}"


/- Phase 52 Item 4a: `Demo.hasUniqueManaPayment` Treasure & *Path of Ancestry* provenance,
`ManaOutput.combination` color order with floating pool, and multi-source rider flips! -/
namespace Check9bP52

private def p0 : PlayerId := ⟨0⟩
private def gMain := afterDraw

private def oneInstDef : CardDef := {
  name := "P52 Check9 OneInst"
  manaCost := ManaCost.ofGeneric 1
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def twoArtDef : CardDef := {
  name := "P52 Check9 TwoArt"
  manaCost := ManaCost.ofGeneric 2
  types := #[.artifact]
}

-- 1. Treasure provenance (non-plain Treasure token & plain Treasure land):
#guard
  let smaugTrigDef : CardDef := {
    creature "P52 Check9 SmaugWatch" ManaCost.empty #[.dragon] 4 4 with
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger
        (.castSpell .you .anyObject (manaSpent? := some .fromTreasure))
        (Effect.gainLife 2)
    ]
  }
  let gTrSmaug0 :=
    (insertObject (addPermanent (addPermanent gMain smaugTrigDef p0 p0) Catalog.treasureToken p0 p0)
      oneInstDef p0 (.hand p0)).addMana p0 .colorless 1
  let gTrSmaugProp := mustApply gTrSmaug0 p0 (.cast (gTrSmaug0.player p0).hand.back!)
  let gTrNoSmaug0 :=
    (insertObject (addPermanent gMain Catalog.treasureToken p0 p0)
      oneInstDef p0 (.hand p0)).addMana p0 .colorless 1
  let gTrNoSmaugProp := mustApply gTrNoSmaug0 p0 (.cast (gTrNoSmaug0.player p0).hand.back!)
  let trPlainLandDef : CardDef := {
    name := "P52 Check9 PlainTreasureLand"
    types := #[.artifact, .land]
    subtypes := #[.treasure]
    activatedAbilities := #[ActivatedAbility.manaAbility (.fixedOne .colorless)]
  }
  let gTrPlainSmaug0 :=
    (insertObject (addPermanent (addPermanent gMain smaugTrigDef p0 p0) trPlainLandDef p0 p0)
      oneInstDef p0 (.hand p0)).addMana p0 .colorless 1
  let gTrPlainSmaugProp := mustApply gTrPlainSmaug0 p0 (.cast (gTrPlainSmaug0.player p0).hand.back!)
  mustHoldCheck9b "p52_treasureNonPlainSmaugNotUnique" (!hasUniqueManaPayment gTrSmaugProp) &&
  mustHoldCheck9b "p52_treasureNonPlainNoSmaugUnique" (hasUniqueManaPayment gTrNoSmaugProp) &&
  mustHoldCheck9b "p52_treasurePlainSmaugNotUnique" (!hasUniqueManaPayment gTrPlainSmaugProp)

-- 2–4. *Path of Ancestry* provenance, `ManaOutput.combination` with floating pool, and multi-source rider flip:
#guard
  let poaDef : CardDef := {
    name := "P52 Check9 PathOfAncestry"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.fixedOne (.colored .white))]
    triggeredAbilities := #[TriggeredAbility.onManaSpentCastCommanderTypeScry]
  }
  let elfCmdrDef : CardDef := {
    creature "P52 Check9 ElfCmdr" ⟨#[.colored .white, .colored .green]⟩ #[.elf] 2 2 with
    supertypes := #[.legendary]
  }
  let elfSpellDef : CardDef := creature "P52 Check9 ElfSpell" (ManaCost.ofGeneric 1) #[.elf] 2 2
  let bearSpellDef : CardDef := creature "P52 Check9 BearSpell" (ManaCost.ofGeneric 1) #[.bear] 2 2
  let cmdCfg : StartConfig := {
    seats := #[
      { name := "P0", deck := testGreenDeck, commanders := #[elfCmdrDef] },
      { name := "P1", deck := testRedDeck }
    ]
    format := .constructed
    seed := 529
    startingPlayer := some 0
  }
  let gCmdBase : Game :=
    match Start.start cmdCfg with
    | .ok g => (keepOpeningHands g 20).advanceStep
    | .error e => panic! e
  let gPoaElf0 :=
    (insertObject (addPermanent gCmdBase poaDef p0 p0) elfSpellDef p0 (.hand p0)).addMana p0 (.colored .green) 1
  let gPoaElfProp := mustApply gPoaElf0 p0 (.cast (gPoaElf0.player p0).hand.back!)
  let gPoaBear0 :=
    (insertObject (addPermanent gCmdBase poaDef p0 p0) bearSpellDef p0 (.hand p0)).addMana p0 (.colored .green) 1
  let gPoaBearProp := mustApply gPoaBear0 p0 (.cast (gPoaBear0.player p0).hand.back!)
  let comboWurDef : CardDef := {
    name := "P52 Check9 WurCombo"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility
        (.combination (.explicit #[.colored .white, .colored .blue, .colored .red]) (.const 2))
    ]
  }
  let gComboWur0 :=
    (insertObject (addPermanent gMain comboWurDef p0 p0) twoArtDef p0 (.hand p0)).addMana p0 (.colored .black) 1
  let gComboWurProp := mustApply gComboWur0 p0 (.cast (gComboWur0.player p0).hand.back!)
  let artOnlyRockDef : CardDef := {
    name := "P52 Check9 ArtRock"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne .colorless)
        (restriction := some (.onlyForSpells (.hasType .artifact)))
    ]
  }
  let addFloatRider (g : Game) : Game :=
    g.addManaUnits p0 #[
      { mana := .colored .red },
      { mana := .colored .green, riders := #[.cantBeCountered] }
    ]
  let gMultiTwo0 :=
    addFloatRider (insertObject (addPermanent (addPermanent gMain artOnlyRockDef p0 p0) artOnlyRockDef p0 p0)
      twoArtDef p0 (.hand p0))
  let gMultiTwoProp := mustApply gMultiTwo0 p0 (.cast (gMultiTwo0.player p0).hand.back!)
  let gMultiOne0 :=
    addFloatRider (insertObject (addPermanent gMain artOnlyRockDef p0 p0)
      twoArtDef p0 (.hand p0))
  let gMultiOneProp := mustApply gMultiOne0 p0 (.cast (gMultiOne0.player p0).hand.back!)
  mustHoldCheck9b "p52_poaMatchingCreatureNotUnique" (!hasUniqueManaPayment gPoaElfProp) &&
  mustHoldCheck9b "p52_poaNonMatchingCreatureUnique" (hasUniqueManaPayment gPoaBearProp) &&
  mustHoldCheck9b "p52_comboWurFloatingBlackNotUnique" (!hasUniqueManaPayment gComboWurProp) &&
  mustHoldCheck9b "p52_multiSourceTwoRocksFlipNotUnique" (!hasUniqueManaPayment gMultiTwoProp) &&
  mustHoldCheck9b "p52_multiSourceOneRockStaysUnique" (hasUniqueManaPayment gMultiOneProp)

end Check9bP52


/- Phase 53 Item 4a: `Demo.hasUniqueManaPayment` completeness across all `ManaSpentPred`
constructors & `ValueExpr.manaSpent`, non-WUBRG dual / combination-land `repPools`,
all 5 `manaAbilityDefCanChangeOutcome` / `nonPlainFlips` cases, and full
`treasureManaMatters` AST & zone coverage! -/
namespace Check9bP53

private def p0 : PlayerId := ⟨0⟩
private def gMain := afterDraw

private def oneInstDef : CardDef := {
  name := "P53 Check9 OneInst"
  manaCost := ManaCost.ofGeneric 1
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def twoInstDef : CardDef := {
  name := "P53 Check9 TwoInst"
  manaCost := ManaCost.ofGeneric 2
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def mountainDef : CardDef := {
  name := "P53 Check9 Mountain"
  types := #[.land]
  subtypes := #[.mountain]
  activatedAbilities := #[ActivatedAbility.manaAbility (.fixedOne (.colored .red))]
}

private def islandDef : CardDef := {
  name := "P53 Check9 Island"
  types := #[.land]
  subtypes := #[.island]
  activatedAbilities := #[ActivatedAbility.manaAbility (.fixedOne (.colored .blue))]
}

private def borosDualDef : CardDef := {
  name := "P53 Check9 BorosDual"
  types := #[.land]
  activatedAbilities := #[
    ActivatedAbility.manaAbility
      (.oneOf (.explicit #[.colored .red, .colored .white]) (.const 1))
  ]
}

private def ofColorRedWatchDef : CardDef := {
  name := "P53 Check9 RedWatch"
  types := #[.enchantment]
  triggeredAbilities := #[
    TriggeredAbility.mkTrigger
      (.castSpell .you .anyObject (manaSpent? := some (.ofColor .red)))
      (Effect.gainLife 1)
  ]
}

-- 1(a)-(c). `ManaSpentPred` `.ofColor`, `.colorCount`, `.fromSource`:
#guard
  let gOfColor0 :=
    (insertObject (addPermanent (addPermanent gMain ofColorRedWatchDef p0 p0) mountainDef p0 p0)
      oneInstDef p0 (.hand p0)).addMana p0 (.colored .green) 1
  let gOfColorProp := mustApply gOfColor0 p0 (.cast (gOfColor0.player p0).hand.back!)
  let colorCountWatchDef : CardDef := {
    name := "P53 Check9 ColorCountWatch"
    types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger
        (.castSpell .you .anyObject (manaSpent? := some (.colorCount .ge 2)))
        (Effect.gainLife 1)
    ]
  }
  let gColorCnt0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent gMain colorCountWatchDef p0 p0) borosDualDef p0 p0) mountainDef p0 p0)
      twoInstDef p0 (.hand p0)
  let gColorCntProp := mustApply gColorCnt0 p0 (.cast (gColorCnt0.player p0).hand.back!)
  let fromSourceLandDef : CardDef := {
    name := "P53 Check9 FromSourceLand"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.fixedOne (.colored .white))]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger
        (.castSpell .you .anyObject (manaSpent? := some .fromSource))
        (Effect.gainLife 1)
    ]
  }
  let gFromSrc0 :=
    (insertObject (addPermanent gMain fromSourceLandDef p0 p0) oneInstDef p0 (.hand p0)).addMana p0 (.colored .green) 1
  let gFromSrcProp := mustApply gFromSrc0 p0 (.cast (gFromSrc0.player p0).hand.back!)
  mustHoldCheck9b "p53_ofColorRedNotUnique" (!hasUniqueManaPayment gOfColorProp) &&
  mustHoldCheck9b "p53_colorCountNotUnique" (!hasUniqueManaPayment gColorCntProp) &&
  mustHoldCheck9b "p53_fromSourceNotUnique" (!hasUniqueManaPayment gFromSrcProp)

-- 1(d)-(e) & 2. `ValueExpr.manaSpent`, explicit `.withRider`, and non-WUBRG dual displacement:
#guard
  let twobridInstDef : CardDef := {
    name := "P53 Check9 TwobridInst"
    manaCost := ⟨#[.twobrid .blue]⟩
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let uncounterableInstDef : CardDef := {
    oneInstDef with
    name := "P53 Check9 UncInst"
    staticAbilities := #[.spellCantBeCountered]
  }
  let moonLettersWatchDef : CardDef := {
    name := "P53 Check9 MoonLettersWatch"
    types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger
        (.castSpell .you (.not (.hasType .creature)))
        { body := .player (.drawCards .you (.manaSpent .triggerSubject)) }
    ]
  }
  let gManaSpentAmt0 :=
    (insertObject (addPermanent (addPermanent gMain moonLettersWatchDef p0 p0) islandDef p0 p0)
      twobridInstDef p0 (.hand p0)).addMana p0 .colorless 2
  let gManaSpentAmtProp := mustApply gManaSpentAmt0 p0 (.cast (gManaSpentAmt0.player p0).hand.back!)
  let explicitRiderWatchDef : CardDef := {
    name := "P53 Check9 RiderWatch"
    types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger
        (.castSpell .you .anyObject (manaSpent? := some (.withRider .cantBeCountered)))
        (Effect.gainLife 1)
    ]
  }
  let cbcPlainLandDef : CardDef := {
    name := "P53 Check9 CbcLand"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne (.colored .white)) (riders := #[.cantBeCountered])
    ]
  }
  let gExplicitRider0 :=
    (insertObject (addPermanent (addPermanent gMain explicitRiderWatchDef p0 p0) cbcPlainLandDef p0 p0)
      uncounterableInstDef p0 (.hand p0)).addMana p0 (.colored .green) 1
  let gExplicitRiderProp := mustApply gExplicitRider0 p0 (.cast (gExplicitRider0.player p0).hand.back!)
  let ofColorBlackWatchDef : CardDef := {
    name := "P53 Check9 BlackWatch"
    types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger
        (.castSpell .you .anyObject (manaSpent? := some (.ofColor .black)))
        (Effect.gainLife 1)
    ]
  }
  let gBorosDisplace0 :=
    (insertObject (addPermanent (addPermanent gMain ofColorBlackWatchDef p0 p0) borosDualDef p0 p0)
      oneInstDef p0 (.hand p0)).addMana p0 (.colored .black) 1
  let gBorosDisplaceProp := mustApply gBorosDisplace0 p0 (.cast (gBorosDisplace0.player p0).hand.back!)
  mustHoldCheck9b "p53_valueExprManaSpentTwobridNotUnique" (!hasUniqueManaPayment gManaSpentAmtProp) &&
  mustHoldCheck9b "p53_explicitWithRiderUncounterableNotUnique" (!hasUniqueManaPayment gExplicitRiderProp) &&
  mustHoldCheck9b "p53_borosDualDisplacesBlackNotUnique" (!hasUniqueManaPayment gBorosDisplaceProp)

-- 3. Combination-land `repPools` (>4 distinct pre-spend pools):
#guard
  let combo5Def : CardDef := {
    name := "P53 Check9 FiveColorCombo"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility
        (.combination (.explicit #[.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green]) (.const 2))
    ]
  }
  let poaRedDef : CardDef := {
    name := "P53 Check9 PoaRed"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.fixedOne (.colored .red))]
    triggeredAbilities := #[TriggeredAbility.onManaSpentCastCommanderTypeScry]
  }
  let elfCmdrDef : CardDef := {
    creature "P53 Check9 ElfCmdr" ⟨#[.colored .red, .colored .green]⟩ #[.elf] 2 2 with
    supertypes := #[.legendary]
  }
  let twoElfSpellDef : CardDef := creature "P53 Check9 TwoElf" (ManaCost.ofGeneric 2) #[.elf] 2 2
  let cmdCfg53 : StartConfig := {
    seats := #[
      { name := "P0", deck := testGreenDeck, commanders := #[elfCmdrDef] },
      { name := "P1", deck := testRedDeck }
    ]
    format := .constructed
    seed := 539
    startingPlayer := some 0
  }
  let gCmd53 : Game :=
    match Start.start cmdCfg53 with
    | .ok g => (keepOpeningHands g 20).advanceStep
    | .error e => panic! e
  let gComboRep0 :=
    insertObject (addPermanent (addPermanent gCmd53 combo5Def p0 p0) poaRedDef p0 p0)
      twoElfSpellDef p0 (.hand p0)
  let gComboRepProp := mustApply gComboRep0 p0 (.cast (gComboRep0.player p0).hand.back!)
  mustHoldCheck9b "p53_combo5RepPoolsPoaFlipNotUnique" (!hasUniqueManaPayment gComboRepProp)

-- 4. All five `manaAbilityDefCanChangeOutcome` / `nonPlainFlips` cases:
#guard
  let hybridWgInstDef : CardDef := {
    name := "P53 Check9 HybridWgInst"
    manaCost := ⟨#[.hybrid .white .green]⟩
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let modalNonPlainDef : CardDef := {
    name := "P53 Check9 ModalLotus"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := { items := #[.tapSelf, .sacrifice (.exact 1) .self] }
      effect := {
        body := .chooseModes {
          modes := #[
            { body := .player (.addMana .you { spec := .fixedOne .colorless }) },
            { body := .player (.addMana .you { spec := .fixedOne (.colored .white), riders := #[.cantBeCountered] }) }
          ]
        }
      }
    }]
  }
  let gModalFlip0 :=
    (insertObject (addPermanent gMain modalNonPlainDef p0 p0) oneInstDef p0 (.hand p0)).addMana p0 (.colored .green) 1
  let gModalFlipProp := mustApply gModalFlip0 p0 (.cast (gModalFlip0.player p0).hand.back!)
  let sacWhiteDef : CardDef := {
    name := "P53 Check9 SacWhite"
    types := #[.artifact]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne (.colored .white)) (cost := { items := #[.sacrifice (.exact 1) .self] })
    ]
  }
  let gHybridFlip0 :=
    (insertObject (addPermanent gMain sacWhiteDef p0 p0) hybridWgInstDef p0 (.hand p0)).addManaUnits p0
      #[{ mana := .colored .green, riders := #[.cantBeCountered] }]
  let gHybridFlipProp := mustApply gHybridFlip0 p0 (.cast (gHybridFlip0.player p0).hand.back!)
  let sacWhiteHasteDef : CardDef := {
    name := "P53 Check9 SacWhiteHaste"
    types := #[.artifact]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne (.colored .white))
        (cost := { items := #[.sacrifice (.exact 1) .self] }) (riders := #[.gainsHaste])
    ]
  }
  let gTier3Flip0 :=
    (insertObject (addPermanent gMain sacWhiteHasteDef p0 p0) oneInstDef p0 (.hand p0)).addManaUnits p0
      #[{ mana := .colored .green, riders := #[.cantBeCountered] }]
  let gTier3FlipProp := mustApply gTier3Flip0 p0 (.cast (gTier3Flip0.player p0).hand.back!)
  let spiritGuideRedDef : CardDef := {
    creature "P53 Check9 SpiritGuide" (ManaCost.ofGeneric 3) #[.spirit] 2 2 with
    activatedAbilities := #[{
      cost := { items := #[.exile (.exact 1) { zones := #[.hand], owner := .ofPlayer .you } .self] }
      activeZones := #[.hand]
      effect := { body := .player (.addMana .you { spec := .fixedOne (.colored .red) }) }
    }]
  }
  let gHandFlip0 :=
    (insertObject (insertObject (addPermanent gMain ofColorRedWatchDef p0 p0) spiritGuideRedDef p0 (.hand p0))
      oneInstDef p0 (.hand p0)).addMana p0 (.colored .green) 1
  let gHandFlipProp := mustApply gHandFlip0 p0 (.cast (gHandFlip0.player p0).hand.back!)
  let restrMtnDef : CardDef := {
    name := "P53 Check9 RestrMtn"
    types := #[.land]
    subtypes := #[.mountain]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne (.colored .green))
        (cost := { items := #[.tapSelf, .payLife (.const 1)] })
        (restriction := some (.onlyForSpells (.hasSubtype .dragon)))
    ]
  }
  let gMtnExtra0 :=
    (insertObject (addPermanent (addPermanent gMain ofColorRedWatchDef p0 p0) restrMtnDef p0 p0)
      oneInstDef p0 (.hand p0)).addMana p0 (.colored .green) 1
      |>.createEffect (.playerRule p0 (.mountainExtraRed 1) .untilEndOfTurn) (cause := some (.gameRule .staticAbility))
  let gMtnExtraProp := mustApply gMtnExtra0 p0 (.cast (gMtnExtra0.player p0).hand.back!)
  mustHoldCheck9b "p53_modalNonPlainModeChoicesNotUnique" (!hasUniqueManaPayment gModalFlipProp) &&
  mustHoldCheck9b "p53_hybridDisplacedByPlainNonPlainNotUnique" (!hasUniqueManaPayment gHybridFlipProp) &&
  mustHoldCheck9b "p53_tier3CrossRiderDisplacesCbcNotUnique" (!hasUniqueManaPayment gTier3FlipProp) &&
  mustHoldCheck9b "p53_handNonPlainManaAbilityNotUnique" (!hasUniqueManaPayment gHandFlipProp) &&
  mustHoldCheck9b "p53_restrictedMountainExtraRedNotUnique" (!hasUniqueManaPayment gMtnExtraProp)

-- 5(a)-(d). `treasureManaMatters` AST walker (`TriggerPattern.or`, `whenCond`, `entersTapped`, `grantTriggered`):
private def trCond : Condition := .castPred (.manaSpentMatches .fromTreasure .triggerSubject)
private def trCastPat : TriggerPattern := .castSpell .you .anyObject (manaSpent? := some .fromTreasure)
private def mkTrCheckGame (setup : Game → Game) (spell : CardDef := oneInstDef) : Game :=
  let g0 := (insertObject (setup (addPermanent gMain Catalog.treasureToken p0 p0)) spell p0 (.hand p0)).addMana p0 .colorless 1
  mustApply g0 p0 (.cast (g0.player p0).hand.back!)

#guard
  let trigOrDef : CardDef := {
    name := "P53 Check9 TrigOr", types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.mkTrigger (.or .thisEnters trCastPat) (Effect.gainLife 1)]
  }
  let gTrOrProp := mkTrCheckGame (fun g => addPermanent g trigOrDef p0 p0)
  let trigWhenDef : CardDef := {
    name := "P53 Check9 TrigWhen", types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.mkTrigger (.whenCond (.castSpell .you .anyObject) trCond) (Effect.gainLife 1)]
  }
  let gTrWhenProp := mkTrCheckGame (fun g => addPermanent g trigWhenDef p0 p0)
  let staticEntTapDef : CardDef := {
    creature "P53 Check9 EntTap" (ManaCost.ofGeneric 1) #[.elf] 2 2 with
    staticAbilities := #[.replacement none (.all #[.entersTapped .self (some (.castPred (.manaSpentMatches .fromTreasure .this)))])]
  }
  let gTrEntTapProp := mkTrCheckGame id staticEntTapDef
  let grantTrigDef : CardDef := {
    name := "P53 Check9 GrantTrig", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.battlefield], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.all #[.grantTriggered #[TriggeredAbility.mkTrigger trCastPat (Effect.gainLife 1)]])
    ]
  }
  let gTrGrantProp := mkTrCheckGame (fun g => addPermanent g grantTrigDef p0 p0)
  mustHoldCheck9b "p53_treasureTriggerOrNotUnique" (!hasUniqueManaPayment gTrOrProp) &&
  mustHoldCheck9b "p53_treasureTriggerWhenCondNotUnique" (!hasUniqueManaPayment gTrWhenProp) &&
  mustHoldCheck9b "p53_treasureEntersTappedAllNotUnique" (!hasUniqueManaPayment gTrEntTapProp) &&
  mustHoldCheck9b "p53_treasureGrantTriggeredAllNotUnique" (!hasUniqueManaPayment gTrGrantProp)

-- 5(e)-(h). `treasureManaMatters` AST walker (`ModalSpec.altCountIf?`, `installEffect`, `delayedTriggers`, graveyard `activeZones`):
#guard
  let modalAltSpellDef : CardDef := {
    oneInstDef with
    name := "P53 Check9 ModalAlt"
    spellAbility := some {
      effect := {
        body := .chooseModes {
          altCountIf? := some (.castPred (.manaSpentMatches .fromTreasure .this), .const 2, .const 2)
          chooseAtResolution := true
          modes := #[Effect.gainLife 1, Effect.gainLife 2]
        }
      }
    }
  }
  let gTrModalAltProp := mkTrCheckGame id modalAltSpellDef
  let installEffSpellDef : CardDef := {
    oneInstDef with
    name := "P53 Check9 InstallEff"
    spellAbility := some {
      effect := {
        body := .installEffect (.applyReplacement .untilEndOfTurn
          (.entersTapped .self (some (.castPred (.manaSpentMatches .fromTreasure .this)))))
      }
    }
  }
  let gTrInstallProp := mkTrCheckGame id installEffSpellDef
  let gTrDelayedProp := mkTrCheckGame (fun g =>
    g.registerDelayedTrigger {
      controller := p0
      kind := .copyNextInstantSorceryThisTurn
      cause := .gameRule .staticAbility
      instruction? := some (.ifCond trCond (Instruction.gainLifeFixed 1 .you) .noop)
    })
  let gyTrigDef : CardDef := {
    name := "P53 Check9 GyTrig", types := #[.enchantment]
    triggeredAbilities := #[{
      TriggeredAbility.mkTrigger trCastPat (Effect.gainLife 1) with
      activeZones := #[.graveyard]
    }]
  }
  let gTrGyProp := mkTrCheckGame (fun g => insertObject g gyTrigDef p0 (.graveyard p0))
  mustHoldCheck9b "p53_treasureModalAltCountIfNotUnique" (!hasUniqueManaPayment gTrModalAltProp) &&
  mustHoldCheck9b "p53_treasureInstallEffectNotUnique" (!hasUniqueManaPayment gTrInstallProp) &&
  mustHoldCheck9b "p53_treasureDelayedTriggerNotUnique" (!hasUniqueManaPayment gTrDelayedProp) &&
  mustHoldCheck9b "p53_treasureGraveyardActiveZoneNotUnique" (!hasUniqueManaPayment gTrGyProp)

end Check9bP53


/- Phase 54 Item 4: `Demo.hasGameStatePriorityAction` exile Layer-3 self-flash `timingAllowsCast (card? := some o)`
(front face and Adventure), `Demo.uniqueDiscardCommand` filtering bounced creature tokens (CR 108.2b / 111.8), and
all four `Demo.hasUniqueManaPayment` soundness fixes (plain Mountain `.mountainExtraRed` `fromSource` attribution,
chained `.hybrid` + `.twobrid` `anyAmount` displacement, Layer-3 color-word `spellManaSpentInterest`, and
conservative `canExtraPlainSourcesChangeOutcome` DFS budget exhaustion for `anyColorCount`). -/
namespace Check9bP54

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def gMain := emptyHand afterDraw p0

-- 1–2. Exile Layer-3 self-flash (front face & Adventure) and `uniqueDiscardCommand` token filter:
#guard
  let exileSelfFlashDef : CardDef := {
    creature "P54 Check9 ExSwampFlash" ManaCost.zero #[.beast] 2 2 with
    staticAbilities := #[
      .ruleModifying (some (.exists (.inZones { zones := #[.battlefield], owner := .ofPlayer .you } (.hasSubtype (.literal .swamp)))))
        (.play (.castAsThoughFlash .you .anyObject true none))
    ]
  }
  let exileAdvFlashDef : CardDef := {
    creature "P54 Check9 ExAdvHost" (ManaCost.ofGeneric 5) #[.beast] 4 4 with
    subFaces := #[{
      kind := .adventure
      name := "P54 Check9 ExAdvSorc"
      manaCost := ManaCost.zero
      types := #[.sorcery]
      staticAbilities := #[
        .ruleModifying (some (.exists (.inZones { zones := #[.battlefield], owner := .ofPlayer .you } (.hasSubtype (.literal .swamp)))))
          (.play (.castAsThoughFlash .you .anyObject true none))
      ]
      spellAbility := some { effect := Effect.gainLife 1 }
    }]
  }
  let gWithTappedForest :=
    (gMain.allocObject forest p0 .battlefield (some p0) { tapped := true }).1
  let gExFlash0 :=
    ((insertObject gWithTappedForest exileSelfFlashDef p0 .exile).record
      (GameEvent.turnBegan 2 p1)).change (.priority p0)
  let exFlashId := (gExFlash0.objects.filter (·.zone == .exile)).back!.id
  let gExFlashPerm :=
    gExFlash0.createEffect (.permission (some p0) (.playFromExile exFlashId { player := p0 }) .untilEndOfTurn)
      (cause := some (.gameRule .staticAbility))
  let gExFlashChanged :=
    gExFlashPerm.createEffect
      (.layered (.objects #[exFlashId]) (.text (.replaceCreatureType .swamp .forest)) .untilEndOfTurn)
      (cause := some (.gameRule .staticAbility))
  let gExAdv0 :=
    ((insertObject gWithTappedForest exileAdvFlashDef p0 .exile).record
      (GameEvent.turnBegan 2 p1)).change (.priority p0)
  let exAdvId := (gExAdv0.objects.filter (·.zone == .exile)).back!.id
  let gExAdvPerm :=
    gExAdv0.createEffect (.permission (some p0) (.playFromExile exAdvId { player := p0 }) .untilEndOfTurn)
      (cause := some (.gameRule .staticAbility))
  let gExAdvChanged :=
    gExAdvPerm.createEffect
      (.layered (.objects #[exAdvId]) (.text (.replaceCreatureType .swamp .forest)) .untilEndOfTurn)
      (cause := some (.gameRule .staticAbility))
  let tokBearDef : CardDef := { grizzlyBears with name := "P54 Check9 TokBear", isToken := true }
  let gDiscOnlyTok :=
    (insertObject gMain tokBearDef p0 (.hand p0)).change (.pending (.resolutionChoice p0 (.payProposalCost ⟨0⟩ .discardCard)))
  let gDiscTokPlusCard := insertObject gDiscOnlyTok grizzlyBears p0 (.hand p0)
  let realCardHandId := (gDiscTokPlusCard.player p0).hand.back!
  mustHoldCheck9b "p54_exileLayer3SelfFlashFrontFace"
    (!hasGameStatePriorityAction gExFlashPerm p0 && hasGameStatePriorityAction gExFlashChanged p0) &&
  mustHoldCheck9b "p54_exileLayer3SelfFlashAdventure"
    (!hasGameStatePriorityAction gExAdvPerm p0 && hasGameStatePriorityAction gExAdvChanged p0) &&
  mustHoldCheck9b "p54_uniqueDiscardCommandFiltersToken"
    (uniqueDiscardCommand gDiscOnlyTok == none &&
     uniqueDiscardCommand gDiscTokPlusCard == some s!"discard {realCardHandId}")

-- 3–4. Plain Mountain `.mountainExtraRed` `fromSource` attribution & chained `.hybrid` + `.twobrid`:
#guard
  let mtnBoostWatchDef : CardDef := {
    name := "P54 Check9 MtnBoostWatch", types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger (.castSpell .you .anyObject (manaSpent? := some .fromSource)) (Effect.gainLife 1)
    ]
  }
  let twoInstDef : CardDef := {
    name := "P54 Check9 TwoInst", manaCost := ManaCost.ofGeneric 2, types := #[.instant],
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gMtnFromSrc0 :=
    (insertObject (addPermanent (addPermanent gMain mtnBoostWatchDef p0 p0) mountain p0 p0)
      twoInstDef p0 (.hand p0)).addMana p0 (.colored .green) 2
  let boostId := (gMtnFromSrc0.permanentsOf p0).find? (·.name == mtnBoostWatchDef.name) |>.get!.id
  let gMtnFromSrc1 :=
    gMtnFromSrc0.createEffect (.playerRule p0 (.mountainExtraRed 1) .untilEndOfTurn)
      (cause := some (.oneShotEffect none (some boostId) (some p0)))
  let gMtnFromSrcProp := mustApply gMtnFromSrc1 p0 (.cast (gMtnFromSrc1.player p0).hand.back!)
  let chainSpellDef : CardDef := {
    name := "P54 Check9 ChainHybTwo"
    manaCost := ⟨#[.hybrid .white .blue, .twobrid .blue]⟩
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let sacWhiteArtDef : CardDef := {
    name := "P54 Check9 SacWhite", types := #[.artifact]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne (.colored .white)) (cost := { items := #[.sacrifice (.exact 1) .self] })
    ]
  }
  let amtWatchDef : CardDef := {
    name := "P54 Check9 AmtWatch", types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger (.castSpell .you .anyObject)
        { body := .player (.drawCards .you (.manaSpent .triggerSubject)) }
    ]
  }
  let gChain0 :=
    (insertObject (addPermanent (addPermanent gMain amtWatchDef p0 p0) sacWhiteArtDef p0 p0)
      chainSpellDef p0 (.hand p0)).addMana p0 (.colored .blue) 1 |>.addMana p0 .colorless 2
  let gChainProp := mustApply gChain0 p0 (.cast (gChain0.player p0).hand.back!)
  mustHoldCheck9b "p54_plainMountainExtraRedFromSourceNotUnique" (!hasUniqueManaPayment gMtnFromSrcProp) &&
  mustHoldCheck9b "p54_chainedHybridTwobridAnyAmountNotUnique" (!hasUniqueManaPayment gChainProp)

-- 5–6. Layer-3 color-word `spellManaSpentInterest` & conservative DFS budget exhaustion:
#guard
  let blueCheckSpellDef : CardDef := {
    name := "P54 Check9 BlueCheck"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some {
      effect := {
        body := .ifCond (.castPred (.manaSpentMatches (.ofColor .blue) .this))
          (Instruction.gainLifeFixed 5 .you) .noop
      }
    }
  }
  let gL3Mana0 :=
    (insertObject (addPermanent gMain mountain p0 p0) blueCheckSpellDef p0 (.hand p0)).addMana p0 (.colored .green) 1
  let gL3ManaProp0 := mustApply gL3Mana0 p0 (.cast (gL3Mana0.player p0).hand.back!)
  let l3SpellId := gL3ManaProp0.proposedSpell.get!.spellId
  let gL3ManaProp :=
    gL3ManaProp0.createEffect
      (.layered (.objects #[l3SpellId]) (.text (.replaceColorWord .blue .red)) .untilEndOfTurn)
      (cause := some (.gameRule .staticAbility))
  let fiveColorLandDef : CardDef := {
    name := "P54 Check9 CityOfBrass", types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.oneOf (.explicit #[.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green]) (.const 1))]
  }
  let fourColorWatchDef : CardDef := {
    name := "P54 Check9 FourColorWatch", types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger (.castSpell .you .anyObject (manaSpent? := some (.colorCount .ge 4)))
        (Effect.gainLife 1)
    ]
  }
  let fourInstDef : CardDef := {
    name := "P54 Check9 FourInst", manaCost := ManaCost.ofGeneric 4, types := #[.instant],
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gBudget0 :=
    Id.run do
      let mut g := addPermanent gMain fourColorWatchDef p0 p0
      for _ in [0:10] do
        g := addPermanent g fiveColorLandDef p0 p0
      g := insertObject g fourInstDef p0 (.hand p0)
      return g.addMana p0 .colorless 4
  let gBudgetProp := mustApply gBudget0 p0 (.cast (gBudget0.player p0).hand.back!)
  mustHoldCheck9b "p54_layer3ColorWordSpellManaSpentInterestNotUnique" (!hasUniqueManaPayment gL3ManaProp) &&
  mustHoldCheck9b "p54_manyFiveColorLandsAnyColorCountNotUnique" (!hasUniqueManaPayment gBudgetProp)

end Check9bP54


/- Phase 55 Item 4b: `Demo.hasGameStatePriorityAction` graveyard/library-top
playables, Sneak, Convoke/Improvise, and target-reduced costs, plus
`Demo.hasUniqueManaPayment` `extra`-before-`minSub` & `minSub` tap-order flips,
filter-land/signet `spendsPoolMana` laundering, and `instrInterest` AST
traversals (`MoveMods.choice?`, `ManaSpec`, `DelayedTokenAction`). -/
namespace Check9bP55

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def gMain := emptyHand afterDraw p0

-- 1–2. Graveyard Flashback/land & library-top creature/Morph/land priority actions:
#guard
  let fbSorcDef : CardDef := {
    name := "P55 Check9 FlashbackSpark"
    manaCost := ManaCost.ofGeneric 4
    types := #[.sorcery]
    keywords := #[.flashback (CostSpec.ofItems #[.mana (ManaCost.ofGenericAndColor 1 .red)])]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gFb0 := insertObject gMain fbSorcDef p0 (.graveyard p0)
  let gFb1 := gFb0.addMana p0 (.colored .red) 1
  let gFb2 := gFb1.addMana p0 .colorless 1
  let moleManLikeDef : CardDef := {
    grizzlyBears with
    name := "P55 Check9 MoleMan"
    staticAbilities := #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard (.hasType .land) true false))]
  }
  let inertLandDef : CardDef := { name := "P55 Check9 InertLand", types := #[.land] }
  let gGyLandNoPerm := insertObject gMain mountain p0 (.graveyard p0)
  let gGyLandWithPerm := addPermanent gGyLandNoPerm moleManLikeDef p0 p0
  let gGyLandPlayed :=
    let gWithHandLand := insertObject gGyLandWithPerm inertLandDef p0 (.hand p0)
    mustApply gWithHandLand p0 (.playLand (gWithHandLand.player p0).hand.back!)
  let elvenChorusLikeDef : CardDef := {
    name := "P55 Check9 ElvenChorus"
    types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.play (.mayPlayFrom .you .library (.hasType .creature) false false))]
  }
  let libLandPermDef : CardDef := {
    name := "P55 Check9 Courser"
    types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.play (.mayPlayFrom .you .library (.hasType .land) true false))]
  }
  let topMorphDef : CardDef := {
    grizzlyBears with
    name := "P55 Check9 TopMorph"
    manaCost := ManaCost.ofGeneric 6
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let gTopCr0 := insertObject (addPermanent gMain elvenChorusLikeDef p0 p0) grizzlyBears p0 (.library p0)
  let gTopCrPay := gTopCr0.addMana p0 (.colored .green) 1 |>.addMana p0 .colorless 1
  let gTopMorph0 := insertObject (addPermanent gMain elvenChorusLikeDef p0 p0) topMorphDef p0 (.library p0)
  let gTopMorphPay := gTopMorph0.addMana p0 .colorless 3
  let gTopLandNoPerm := insertObject gMain forest p0 (.library p0)
  let gTopLandWithPerm := addPermanent gTopLandNoPerm libLandPermDef p0 p0
  mustHoldCheck9b "p55_prioFlashbackAndGyLand"
    (!hasGameStatePriorityAction gFb0 p0 &&
     !hasGameStatePriorityAction gFb1 p0 &&
     hasGameStatePriorityAction gFb2 p0 &&
     !hasGameStatePriorityAction gGyLandNoPerm p0 &&
     hasGameStatePriorityAction gGyLandWithPerm p0 &&
     !hasGameStatePriorityAction gGyLandPlayed p0) &&
  mustHoldCheck9b "p55_prioLibraryTopCreatureMorphLand"
    (!hasGameStatePriorityAction gTopCr0 p0 &&
     hasGameStatePriorityAction gTopCrPay p0 &&
     !hasGameStatePriorityAction gTopMorph0 p0 &&
     hasGameStatePriorityAction gTopMorphPay p0 &&
     !hasGameStatePriorityAction gTopLandNoPerm p0 &&
     hasGameStatePriorityAction gTopLandWithPerm p0)

-- 3–4. Sneak casting (CR 702.190a) & Convoke / Improvise priority actions:
#guard
  let sneakNinjaDef : CardDef := {
    grizzlyBears with
    name := "P55 Check9 SneakNinja"
    manaCost := ManaCost.ofGenericAndColor 4 .black
    keywords := #[.sneak (CostSpec.ofItems #[.mana { symbols := #[.colored .black] }])]
  }
  let sneakSacNinjaDef : CardDef := {
    sneakNinjaDef with
    name := "P55 Check9 SneakSacNinja"
    spellAbility := some {
      effect := { body := .noop }
      additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeArtifactOrCreature]
    }
  }
  let gBlk0 :=
    (addPermanent (addPermanent gMain grizzlyBears p0 p0) grizzlyBears p1 p1).record
      (GameEvent.stepBegan gMain.turnNumber .declareBlockers p0 (cause := some (.turnBased .declareBlockers)))
    |>.change (.priority p0)
  let atkObj := (gBlk0.permanentsOf p0)[0]!
  let blkObj := (gBlk0.permanentsOf p1)[0]!
  let gBlkUnblocked :=
    gBlk0.record (GameEvent.attackersDeclared gBlk0.turnNumber p0 #[(gBlk0.snapshot atkObj, .player p1)])
  let gBlkBlocked :=
    gBlkUnblocked.record (GameEvent.becameBlocked gBlkUnblocked.turnNumber (gBlkUnblocked.snapshot atkObj) #[blkObj.id])
  let gSnkUnblkPay :=
    (insertObject gBlkUnblocked sneakNinjaDef p0 (.hand p0)).addMana p0 (.colored .black) 1
  let gSnkUnblkNoMana := insertObject gBlkUnblocked sneakNinjaDef p0 (.hand p0)
  let gSnkBlockedPay :=
    (insertObject gBlkBlocked sneakNinjaDef p0 (.hand p0)).addMana p0 (.colored .black) 1
  let gSnkSacOnlyAtk :=
    (insertObject gBlkUnblocked sneakSacNinjaDef p0 (.hand p0)).addMana p0 (.colored .black) 1
  let gSnkSacExtraCr := addPermanent gSnkSacOnlyAtk grizzlyBears p0 p0
  let convSpellDef : CardDef := {
    name := "P55 Check9 ConvokeSpell"
    manaCost := ManaCost.ofGenericAndColor 2 .green
    types := #[.sorcery]
    keywords := #[Keyword.convoke]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let impSpellDef : CardDef := {
    name := "P55 Check9 ImproviseSpell"
    manaCost := ManaCost.ofGenericAndColor 2 .blue
    types := #[.sorcery]
    keywords := #[.simple .improvise]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let inertCogDef : CardDef := { name := "P55 Check9 Cog", types := #[.artifact] }
  let gConvShort :=
    insertObject
      (addPermanent (addPermanent gMain grizzlyBears p0 p0) grizzlyBears p0 p0)
      convSpellDef p0 (.hand p0)
  let gConvEnough := addPermanent gConvShort grizzlyBears p0 p0
  let gImpShort :=
    (insertObject (addPermanent gMain inertCogDef p0 p0) impSpellDef p0 (.hand p0)).addMana
      p0 (.colored .blue) 1
  let gImpEnough := addPermanent gImpShort inertCogDef p0 p0
  mustHoldCheck9b "p55_prioSneak"
    (hasGameStatePriorityAction gSnkUnblkPay p0 &&
     !hasGameStatePriorityAction gSnkUnblkNoMana p0 &&
     !hasGameStatePriorityAction gSnkBlockedPay p0 &&
     !hasGameStatePriorityAction gSnkSacOnlyAtk p0 &&
     hasGameStatePriorityAction gSnkSacExtraCr p0) &&
  mustHoldCheck9b "p55_prioConvokeAndImprovise"
    (!hasGameStatePriorityAction gConvShort p0 &&
     hasGameStatePriorityAction gConvEnough p0 &&
     !hasGameStatePriorityAction gImpShort p0 &&
     hasGameStatePriorityAction gImpEnough p0)

-- 5. Target-reduced spell (`mentionsTarget`) & equip (`nEquip`) costs:
#guard
  let goblinDef : CardDef := {
    grizzlyBears with
    name := "P55 Check9 Goblin"
    subtypes := #[.goblin]
  }
  let tgtRedSpellDef : CardDef := {
    name := "P55 Check9 GoblinBolt"
    manaCost := ManaCost.ofGenericAndColor 4 .red
    types := #[.instant]
    staticAbilities := #[
      .costModifier (some (.forAll (.target 0) (.hasSubtype (.literal .goblin)))) .thisSpell (.reduceGeneric (.const 3))
    ]
    spellAbility := some {
      effect := {
        targets := TargetSpec.creature
        body := .damage (.deal .this (.targetSlot 0) (.const 2))
      }
    }
  }
  let gTgtNoGob :=
    (insertObject (addPermanent gMain grizzlyBears p0 p0) tgtRedSpellDef p0 (.hand p0)).addMana
      p0 (.colored .red) 1 |>.addMana p0 .colorless 1
  let gTgtWithGob := addPermanent gTgtNoGob goblinDef p0 p0
  let equip4Def : CardDef := {
    name := "P55 Check9 HeavySword"
    types := #[.artifact]
    subtypes := #[.equipment]
    keywords := #[.equip (.hasType .creature) (CostSpec.ofGeneric 4)]
  }
  let cheapEquipBearerDef : CardDef := {
    grizzlyBears with
    name := "P55 Check9 Squire"
    staticAbilities := #[
      .costModifier none (.abilities .you (some (.equip none)) { zones := .battlefield, pred := .anyObject } (some (.sameAs .this)) none)
        (.reduceGeneric (.const 3))
    ]
  }
  let gEquipNoDisc :=
    (addPermanent (addPermanent gMain equip4Def p0 p0) grizzlyBears p0 p0).addMana p0 .colorless 1
  let gEquipWithDisc := addPermanent gEquipNoDisc cheapEquipBearerDef p0 p0
  mustHoldCheck9b "p55_prioTargetReducedSpellAndEquip"
    (!hasGameStatePriorityAction gTgtNoGob p0 &&
     hasGameStatePriorityAction gTgtWithGob p0 &&
     !hasGameStatePriorityAction gEquipNoDisc p0 &&
     hasGameStatePriorityAction gEquipWithDisc p0)

-- 6–8. `extra`-before-`minSub`, `minSub` tap-order flip, and filter-land `spendsPoolMana` laundering:
#guard
  let redGobCmdDef : CardDef := {
    grizzlyBears with
    name := "P55 Check9 CmdGoblin"
    manaCost := { symbols := #[.colored .red] }
    supertypes := #[.legendary]
    subtypes := #[.goblin]
  }
  let redGobSpellDef : CardDef := {
    grizzlyBears with
    name := "P55 Check9 GobSpell"
    manaCost := { symbols := #[.colored .red] }
    subtypes := #[.goblin]
  }
  let ancDeck := Array.replicate 60 mountain
  let gAncStart : Game :=
    match Start.start {
      seats := #[
        { name := "Alice", deck := ancDeck, commanders := #[redGobCmdDef] },
        { name := "Bob", deck := ancDeck }
      ]
      format := .constructed
      seed := 1
      startingPlayer := some 0
    } with
    | .ok g =>
      let g1 := mustApply g p0 .keep
      let g2 := mustApply g1 p1 .keep
      let g3 := mustApply g2 p0 .pass
      let g4 := mustApply g3 p1 .pass
      emptyHand g4 p0
    | .error e => panic! s!"gAncStart failed: {e}"
  let gAncLands :=
    insertObject
      (addPermanent (addPermanent gAncStart mountain p0 p0) pathOfAncestry p0 p0)
      redGobSpellDef p0 (.hand p0)
  let gAncProp := mustApply gAncLands p0 (.cast (gAncLands.player p0).hand.back!)
  let doubleRedLandDef : CardDef := {
    name := "P55 Check9 DoubleRedLand"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .red, .const 2)])]
  }
  let rrrSpellDef : CardDef := {
    name := "P55 Check9 TripleRed"
    manaCost := { symbols := #[.colored .red, .colored .red, .colored .red] }
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gMinOrder0 :=
    insertObject
      (addPermanent (addPermanent gMain doubleRedLandDef p0 p0) doubleRedLandDef p0 p0)
      rrrSpellDef p0 (.hand p0)
  let gMinOrderProp := mustApply gMinOrder0 p0 (.cast (gMinOrder0.player p0).hand.back!)
  let trWatchDef : CardDef := {
    name := "P55 Check9 TrWatch"
    types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger (.castSpell .you .anyObject (manaSpent? := some .fromTreasure))
        (Effect.gainLife 1)
    ]
  }
  let filterRtoRRDef : CardDef := {
    name := "P55 Check9 FilterRtoRR"
    types := #[.land]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana { symbols := #[.colored .red] }, .tapSelf]
      effect := Effect.addMana #[.colored .red, .colored .red]
    }]
  }
  let rInstDef : CardDef := {
    name := "P55 Check9 RedInst"
    manaCost := { symbols := #[.colored .red] }
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gFilterLaunder0 :=
    let g0 :=
      insertObject
        (addPermanent (addPermanent gMain trWatchDef p0 p0) filterRtoRRDef p0 p0)
        rInstDef p0 (.hand p0)
    g0.record (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .red, fromTreasure := true }])
  let gFilterLaunderProp := mustApply gFilterLaunder0 p0 (.cast (gFilterLaunder0.player p0).hand.back!)
  mustHoldCheck9b "p55_uniqueManaExtraBeforeMinSub" (!hasUniqueManaPayment gAncProp) &&
  mustHoldCheck9b "p55_uniqueManaMinSubTapOrder" (!hasUniqueManaPayment gMinOrderProp) &&
  mustHoldCheck9b "p55_uniqueManaFilterLandSpendsPoolMana" (!hasUniqueManaPayment gFilterLaunderProp)

-- 9. `instrInterest` AST traversals (`MoveMods.choice?`, `ManaSpec`, `DelayedTokenAction`):
#guard
  let twoWhiteCost : ManaCost := ⟨#[.twobrid .white]⟩
  let moveChoiceSpellDef : CardDef := {
    name := "P55 Check9 MoveChoiceMana"
    manaCost := twoWhiteCost
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        body := .moveZone (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject) .graveyard .discard
          { choice? := some { count := .exact (.manaSpent .this) } }
      }
    }
  }
  let addManaSpecSpellDef : CardDef := {
    name := "P55 Check9 AddManaSpec"
    manaCost := twoWhiteCost
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        body := .player (.addMana .you { spec := .sequence #[(.colored .red, .manaSpent .this)] })
      }
    }
  }
  let delayedTokSpellDef : CardDef := {
    name := "P55 Check9 DelayedTokMana"
    manaCost := ManaCost.ofGeneric 1
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        body := .create (.tokens .you (.const 1) (.predefined .treasure)
          { delayedAction? := some (.sacrificeAtEndStepUnless
              (.castPred (.manaSpentMatches (.ofColor .red) .this))) })
      }
    }
  }
  let gMoveChoice0 :=
    (insertObject (addPermanent gMain plains p0 p0) moveChoiceSpellDef p0 (.hand p0)).addMana p0 .colorless 2
  let gMoveChoiceProp := mustApply gMoveChoice0 p0 (.cast (gMoveChoice0.player p0).hand.back!)
  let gManaSpec0 :=
    (insertObject (addPermanent gMain plains p0 p0) addManaSpecSpellDef p0 (.hand p0)).addMana p0 .colorless 2
  let gManaSpecProp := mustApply gManaSpec0 p0 (.cast (gManaSpec0.player p0).hand.back!)
  let gDelayedTok0 :=
    (insertObject (addPermanent gMain mountain p0 p0) delayedTokSpellDef p0 (.hand p0)).addMana p0 (.colored .green) 1
  let gDelayedTokProp := mustApply gDelayedTok0 p0 (.cast (gDelayedTok0.player p0).hand.back!)
  mustHoldCheck9b "p55_uniqueManaInstrInterestAst"
    (!hasUniqueManaPayment gMoveChoiceProp &&
     !hasUniqueManaPayment gManaSpecProp &&
     !hasUniqueManaPayment gDelayedTokProp)

end Check9bP55


/- Phase 56 Item 4: `Demo.hasGameStatePriorityAction` stack-granted Convoke,
Morph & Impending Convoke/Improvise/target-reduction, zero-output mana abilities,
and `Demo.hasUniqueManaPayment` `minSub`-interleaved `extra`, non-covering
`spendsPoolMana` laundering across both branches, pain-land `damageYou`, and
remaining `spellManaSpentInterest` AST nodes. -/
namespace Check9bP56

private def p0 : PlayerId := ⟨0⟩
private def gMain := emptyHand afterDraw p0

private def cost1SpellDef : CardDef := {
  name := "P56 Check9 Cost1", manaCost := ManaCost.ofGeneric 1, types := #[.instant],
  spellAbility := some { effect := Effect.gainLife 1 }
}

-- 1–2. Stack-granted Convoke, Morph Convoke, Impending Improvise, and zero-output mana ability:
#guard
  let convokeLordDef : CardDef := {
    name := "P56 Check9 ConvokeLord"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .stack, pred := .all #[.hasType .creature, .controlledBy .you] }
        (.grantKeywords #[Keyword.convoke])
    ]
  }
  let bear3Def : CardDef := creature "P56 Check9 Bear3" (ManaCost.ofGeneric 3) #[.bear] 3 3
  let gStackConv0 :=
    insertObject (addPermanent (addPermanent (addPermanent gMain grizzlyBears p0 p0) grizzlyBears p0 p0) grizzlyBears p0 p0)
      bear3Def p0 (.hand p0)
  let gStackConv1 := addPermanent gStackConv0 convokeLordDef p0 p0
  let morphDef : CardDef := {
    creature "P56 Check9 MorphCr" (ManaCost.ofGeneric 6) #[.human] 5 5 with
    keywords := #[.morph (CostSpec.ofGeneric 4)]
  }
  let gMorphConv0 :=
    insertObject (addPermanent (addPermanent (addPermanent gMain grizzlyBears p0 p0) grizzlyBears p0 p0) grizzlyBears p0 p0)
      morphDef p0 (.hand p0)
  let gMorphConv1 := addPermanent gMorphConv0 convokeLordDef p0 p0
  let impImpDef : CardDef := {
    creature "P56 Check9 ImpImp" (ManaCost.ofGeneric 6) #[.avatar] 5 5 with
    keywords := #[Keyword.improvise, .impending 3 (CostSpec.ofGeneric 2)]
  }
  let art0Def : CardDef := { name := "P56 Check9 Relic", types := #[.artifact] }
  let gImpImp0 := insertObject gMain impImpDef p0 (.hand p0)
  let gImpImp1 := addPermanent (addPermanent gImpImp0 art0Def p0 p0) art0Def p0 p0
  let zeroOutManaDef : CardDef := {
    name := "P56 Check9 ChargeRock"
    types := #[.artifact]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.sequence #[(.colored .red, .counterCount (some .charge) .this)])
    ]
  }
  let gZeroOut := addPermanent gMain zeroOutManaDef p0 p0
  mustHoldCheck9b "p56_prioStackConvoke"
    (!hasGameStatePriorityAction gStackConv0 p0 &&
     hasGameStatePriorityAction gStackConv1 p0) &&
  mustHoldCheck9b "p56_prioMorphConvokeImpendingImproviseZeroOut"
    (!hasGameStatePriorityAction gMorphConv0 p0 &&
     hasGameStatePriorityAction gMorphConv1 p0 &&
     !hasGameStatePriorityAction gImpImp0 p0 &&
     hasGameStatePriorityAction gImpImp1 p0 &&
     hasGameStatePriorityAction gZeroOut p0)

-- 3 & 4b(i). `minSub`-interleaved `extra` and k >= 5 distinct `minSub` blocks + extra plain source:
#guard
  let s0Def : CardDef := {
    name := "P56 Check9 S0"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.sequence #[(.colored .white, .const 1), (.colored .green, .const 1)])
        (riders := #[.entersWithPlusOneCounters 2])
    ]
  }
  let s1Def : CardDef := {
    name := "P56 Check9 S1"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.sequence #[(.colored .blue, .const 1), (.colored .green, .const 1)])
        (riders := #[.entersWithPlusOneCounters 1])
    ]
  }
  let eDef : CardDef := {
    name := "P56 Check9 E"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.sequence #[(.colored .green, .const 1)])
        (riders := #[.entersWithPlusOneCounters 1])
    ]
  }
  let wu2CreatureDef : CardDef :=
    creature "P56 Check9 WU2" { symbols := #[.generic 2, .colored .white, .colored .blue] } #[.beast] 2 2
  let gInterleave0 :=
    insertObject (addPermanent (addPermanent (addPermanent gMain s0Def p0 p0) s1Def p0 p0) eDef p0 p0)
      wu2CreatureDef p0 (.hand p0)
  let gInterleaveProp := mustApply gInterleave0 p0 (.cast (gInterleave0.player p0).hand.back!)
  let bigRiderSpellDef : CardDef :=
    creature "P56 Check9 BigRider"
      { symbols := #[.colored .white, .colored .blue, .colored .black, .colored .red, .colored .green, .generic 1] }
      #[.human] 5 5
  let mkDistinctRiderLand (nm : String) (m : ManaType) (n : Nat) : CardDef := {
    name := nm
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.sequence #[(m, .const 1)])
        (riders := #[.entersWithPlusOneCounters n])
    ]
  }
  let gPerm6_0 :=
    insertObject
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent
              (addPermanent
                (addPermanent
                  (addPermanent gMain (mkDistinctRiderLand "P56 L1" (.colored .white) 1) p0 p0)
                  (mkDistinctRiderLand "P56 L2" (.colored .blue) 2) p0 p0)
                (mkDistinctRiderLand "P56 L3" (.colored .black) 3) p0 p0)
              (mkDistinctRiderLand "P56 L4" (.colored .red) 4) p0 p0)
            (mkDistinctRiderLand "P56 L5" (.colored .green) 5) p0 p0)
          (mkDistinctRiderLand "P56 L6" .colorless 6) p0 p0)
        (mkDistinctRiderLand "P56 LExtra" .colorless 7) p0 p0)
      bigRiderSpellDef p0 (.hand p0)
  let gPerm6Prop := mustApply gPerm6_0 p0 (.cast (gPerm6_0.player p0).hand.back!)
  mustHoldCheck9b "p56_uniqueManaInterleavedExtra"
    (!hasUniqueManaPayment gInterleaveProp &&
     !hasUniqueManaPayment gPerm6Prop)

-- 4–5. Non-covering `spendsPoolMana` filter laundering across both branches & pain land `damageYou`:
#guard
  let filterRtoGDef : CardDef := {
    name := "P56 Check9 RtoG"
    types := #[.artifact]
    activatedAbilities := #[
      { ActivatedAbility.manaAbility (.sequence #[(.colored .green, .const 1)])
          (CostSpec.ofMana { symbols := #[.colored .red] }) with }
    ]
  }
  let trWatchDef : CardDef := {
    name := "P56 Check9 TrWatch"
    types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger
        (.castSpell .you .anyObject none (some .fromTreasure)) (Effect.gainLife 1)
    ]
  }
  let rSpellDef : CardDef := {
    name := "P56 Check9 RSpell", manaCost := { symbols := #[.colored .red] }, types := #[.instant],
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let ruSpellDef : CardDef := {
    name := "P56 Check9 RUSpell", manaCost := { symbols := #[.colored .red, .colored .blue] }, types := #[.instant],
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gLaunderSome0 :=
    let g := insertObject
      (addPermanent (addPermanent (addPermanent gMain trWatchDef p0 p0) filterRtoGDef p0 p0) mountain p0 p0)
      rSpellDef p0 (.hand p0)
    g.record (GameEvent.manaAdded g.turnNumber p0 #[{ mana := .colored .red, fromTreasure := true }])
  let gLaunderSomeProp := mustApply gLaunderSome0 p0 (.cast (gLaunderSome0.player p0).hand.back!)
  let gLaunderNone0 :=
    let g := insertObject
      (addPermanent (addPermanent (addPermanent gMain trWatchDef p0 p0) filterRtoGDef p0 p0) island p0 p0)
      ruSpellDef p0 (.hand p0)
    g.record (GameEvent.manaAdded g.turnNumber p0 #[{ mana := .colored .red, fromTreasure := true }])
  let gLaunderNoneProp := mustApply gLaunderNone0 p0 (.cast (gLaunderNone0.player p0).hand.back!)
  let painLandDef : CardDef := {
    name := "P56 Check9 PainLand"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)]),
      ActivatedAbility.manaAbility (.oneOf (.explicit #[.colored .red, .colored .white]) (.const 1)) (damageYou := 1)
    ]
  }
  let gPain0 := insertObject (addPermanent gMain painLandDef p0 p0) cost1SpellDef p0 (.hand p0)
  let gPainProp := mustApply gPain0 p0 (.cast (gPain0.player p0).hand.back!)
  mustHoldCheck9b "p56_uniqueManaNonCoveringPoolSpendBothBranches"
    (!hasUniqueManaPayment gLaunderSomeProp &&
     !hasUniqueManaPayment gLaunderNoneProp) &&
  mustHoldCheck9b "p56_uniqueManaPainLand" (!hasUniqueManaPayment gPainProp)

-- 6. Remaining AST nodes in `spellManaSpentInterest`:
#guard
  let twoWhiteCost : ManaCost := ⟨#[.twobrid .white]⟩
  let stackMayCastSpellDef : CardDef := {
    name := "P56 Check9 StackMayCast"
    manaCost := twoWhiteCost
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .ofPlayer .you } .anyObject)
          { maxTotalManaValue? := some (.manaSpent .this) })
      }
    }
  }
  let optCostSpellDef : CardDef := {
    name := "P56 Check9 OptCost"
    manaCost := twoWhiteCost
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        body := .optional .you (some (CostSpec.ofItems #[.payLife (.manaSpent .this)]))
          (Effect.gainLife 1).body .noop
      }
    }
  }
  let playerPredSpellDef : CardDef := {
    name := "P56 Check9 PlayerPred"
    manaCost := twoWhiteCost
    types := #[.sorcery]
    spellAbility := some {
      effect := {
        body := .ifCond (.playerPred .you (.metric .life .ge (.manaSpent .this)))
          (Effect.gainLife 1).body .noop
      }
    }
  }
  let actCondPermDef : CardDef := {
    name := "P56 Check9 ActCondPerm"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf]
      effect := Effect.gainLife 1
      condition? := some (.castPred (.manaSpentMatches (.ofColor .red) .this))
    }]
  }
  let gAst1 :=
    (insertObject (addPermanent gMain plains p0 p0) stackMayCastSpellDef p0 (.hand p0)).addMana p0 .colorless 2
  let gAst1Prop := mustApply gAst1 p0 (.cast (gAst1.player p0).hand.back!)
  let gAst2 :=
    (insertObject (addPermanent gMain plains p0 p0) optCostSpellDef p0 (.hand p0)).addMana p0 .colorless 2
  let gAst2Prop := mustApply gAst2 p0 (.cast (gAst2.player p0).hand.back!)
  let gAst3 :=
    (insertObject (addPermanent gMain plains p0 p0) playerPredSpellDef p0 (.hand p0)).addMana p0 .colorless 2
  let gAst3Prop := mustApply gAst3 p0 (.cast (gAst3.player p0).hand.back!)
  let gAst4 :=
    (insertObject (addPermanent (addPermanent gMain actCondPermDef p0 p0) mountain p0 p0)
      cost1SpellDef p0 (.hand p0)).addMana p0 (.colored .green) 1
  let gAst4Prop := mustApply gAst4 p0 (.cast (gAst4.player p0).hand.back!)
  mustHoldCheck9b "p56_uniqueManaRemainingAstNodes"
    (!hasUniqueManaPayment gAst1Prop &&
     !hasUniqueManaPayment gAst2Prop &&
     !hasUniqueManaPayment gAst3Prop &&
     !hasUniqueManaPayment gAst4Prop)

end Check9bP56
