import Mtg.Engine.Tests.Builders
import Mtg.Demo.Shortcuts
import Mtg.Engine.Fixture
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

private def mustHoldCheck9 (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Check9d failed: {label}"


/- Phase 48 Items 2 & 4: `Demo.hasGameStatePriorityAction` Null Summoner `anyMana` &
`useImplicitPermissions := false` + usable non-plain CR 605 mana abilities,
`uniquePayingSourceSetLarge` post-mana cost-preserving subset check (`anySubsetOk rest`),
`hasUniqueManaPayment` non-plain CR 605 guard, and mixed-color `.combination` `autopay`. -/
namespace Check9aP48

private def p0 : PlayerId := ⟨0⟩
private def gMain := emptyHand afterDraw p0

-- 1–2. Null Summoner `anyMana` & non-plain CR 605 mana abilities (`Catalog.treasureToken`):
#guard
  let nullSummonerDef : CardDef := {
    grizzlyBears with
    name := "P48 NullSummoner"
    staticAbilities := #[.castExiledWithSevenInGraveyard]
    activatedAbilities := #[]
  }
  let rrSorcDef : CardDef := {
    name := "P48 RedPyre"
    manaCost := { symbols := #[.colored .red, .colored .red] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gNullBase :=
    Id.run do
      let mut g := addPermanent gMain nullSummonerDef p0 p0
      for _ in [0:7] do
        g := insertObject g grizzlyBears p0 (.graveyard p0)
      return g
  let nullId := (gNullBase.permanentsOf p0).find? (·.name == nullSummonerDef.name) |>.get!.id
  let gNullHand := insertObject gNullBase rrSorcDef p0 (.hand p0)
  let (gNullExRaw, nullExId) := gNullHand.move (gNullHand.player p0).hand.back! .exile none
  let gNullEx := (gNullExRaw.changeObject nullExId (.exiledBy (some nullId))).loseLife p0 19
  let gNullUnpayableLifeNoMana :=
    gNullEx.createEffect
      (.permission (some p0) (.playFromExile nullExId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
  let gNullUnpayableLifeGreen := gNullUnpayableLifeNoMana.addMana p0 (.colored .green) 2
  let gNullFromAdvGreen :=
    (gNullEx.createEffect
      (.permission (some p0) (.playFromExile nullExId { player := p0, fromAdventure := true }) .untilEndOfTurn)).addMana
      p0 (.colored .green) 2
  let (gWithTreasure, trObj) := gMain.createOneToken p0 Catalog.treasureToken
  let gGreenSpellDef : CardDef := {
    name := "P48 GreenChant"
    manaCost := { symbols := #[.colored .green] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gTrForest0 := insertObject (addPermanent gWithTreasure forest p0 p0) gGreenSpellDef p0 (.hand p0)
  let gTrForestProp := mustApply gTrForest0 p0 (.cast (gTrForest0.player p0).hand.back!)
  let (gNoTrForestProp, _) := gTrForestProp.move trObj.id .exile none
  mustHoldCheck9 "p48_demoNullPrioOk"
    (!hasGameStatePriorityAction gNullUnpayableLifeNoMana p0 &&
     hasGameStatePriorityAction gNullUnpayableLifeGreen p0 &&
     hasGameStatePriorityAction gNullFromAdvGreen p0) &&
  mustHoldCheck9 "p48_demoNonPlainOk"
    (!hasGameStatePriorityAction gMain p0 &&
     hasGameStatePriorityAction gWithTreasure p0 &&
     !hasUniqueManaPayment gTrForestProp &&
     hasUniqueManaPayment gNoTrForestProp)

-- 3–4. `uniquePayingSourceSetLarge` post-mana subset check & mixed-color `.combination` `autopay`:
#guard
  let solRingDef : CardDef := {
    name := "P48 SolRing"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 2)])]
  }
  let hasteElfDef : CardDef := {
    llanowarElves with
    name := "P48 HasteElf"
    keywords := #[Keyword.haste]
  }
  let tapCreature2Def : CardDef := {
    name := "P48 TapShrine"
    types := #[.enchantment]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
      effect := Effect.gainLife 2
    }]
  }
  let gLargeTap0 :=
    Id.run do
      let mut g := addPermanent (addPermanent gMain tapCreature2Def p0 p0) solRingDef p0 p0
      for _ in [0:20] do
        g := addPermanent g hasteElfDef p0 p0
      return g
  let shrineId := (gLargeTap0.permanentsOf p0).find? (·.name == tapCreature2Def.name) |>.get!.id
  let solRingId := (gLargeTap0.permanentsOf p0).find? (·.name == solRingDef.name) |>.get!.id
  let gLargeTapProp := mustApply gLargeTap0 p0 (.activate shrineId 0)
  let largeTapProp := gLargeTapProp.proposedSpell.get!
  let largeTapSrcs := gLargeTapProp.manaSourcesForProposed p0 largeTapProp
  let ccCost : ManaCost := { symbols := #[.colorless, .colorless] }
  let largePostManaSubsetOk :=
    largeTapSrcs.size == 21 &&
    (uniquePayingSourceSetLarge gLargeTapProp ManaPool.empty (ManaCost.ofGeneric 2)
      largeTapSrcs (gLargeTapProp.proposedManaSpend largeTapProp) (some (p0, largeTapProp))).isNone &&
    !hasUniqueManaPayment gLargeTapProp &&
    (match uniquePayingSourceSetLarge gLargeTapProp ManaPool.empty ccCost
        largeTapSrcs (gLargeTapProp.proposedManaSpend largeTapProp) (some (p0, largeTapProp)) with
     | some #[src] => src.1.id == solRingId
     | _ => false)
  let comboFilterDef : CardDef := {
    name := "P48 CascadeConduit"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.combination (.explicit #[.colored .blue, .colored .red]) (.const 2))]
  }
  let urSpellDef : CardDef := {
    name := "P48 SteamSurge"
    manaCost := { symbols := #[.colored .blue, .colored .red] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gCombo0 := insertObject (addPermanent gMain comboFilterDef p0 p0) urSpellDef p0 (.hand p0)
  let conduitId := (gCombo0.permanentsOf p0).find? (·.name == comboFilterDef.name) |>.get!.id
  let gComboProp := mustApply gCombo0 p0 (.cast (gCombo0.player p0).hand.back!)
  let demoComboAutopayOk :=
    match applyAutopay gComboProp p0 [] with
    | .ok res =>
      res.game.stack.size == 1 &&
      res.commands == #[s!"mana {conduitId} 1 UR", "pay"]
    | .error _ => false
  mustHoldCheck9 "p48_largePostManaSubsetOk" largePostManaSubsetOk &&
  mustHoldCheck9 "p48_demoComboAutopayOk" demoComboAutopayOk

end Check9aP48


/- Phase 49 Items 2 & 4: `Demo.hasGameStatePriorityAction` `canCastFrontFace` vs
`canCastAndPayMorphFaceDown`, `canPaySpellCostFromSources` /
`canPayAnnouncedAdditionalFromSources` / `canPayAbilityCostFromSources` on
`.combination` sources, and `hasUsableNonPlainManaAbility` `canPayFromSources` parity. -/
namespace Check9aP49

private def p0 : PlayerId := ⟨0⟩
private def gMain := emptyHand afterDraw p0

private def comboFilterDef : CardDef := {
  name := "P49 SteamConduit"
  types := #[.land]
  activatedAbilities := #[ActivatedAbility.manaAbility (.combination (.explicit #[.colored .blue, .colored .red]) (.const 2))]
}
private def gComboBase := addPermanent gMain comboFilterDef p0 p0

-- 1. `hasGameStatePriorityAction` separates `canCastFrontFace` from `canCastAndPayMorphFaceDown`:
#guard
  let gyThresholdMorphDef : CardDef := {
    grizzlyBears with
    name := "P49 ThresholdMorph"
    manaCost := ManaCost.ofGeneric 2
    staticAbilities := #[.castOnlyIfGraveyardAtLeast 3]
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let bigMorphDef : CardDef := {
    grizzlyBears with
    name := "P49 ColossusMorph"
    manaCost := ManaCost.ofGeneric 6
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let gForbidFront2 := (insertObject gMain gyThresholdMorphDef p0 (.hand p0)).addMana p0 .colorless 2
  let gForbidFront3 := gForbidFront2.addMana p0 .colorless 1
  let gBigMorph2 := (insertObject gMain bigMorphDef p0 (.hand p0)).addMana p0 .colorless 2
  let gBigMorph3 := gBigMorph2.addMana p0 .colorless 1
  mustHoldCheck9 "p49_demoMorphSplitOk"
    (!hasGameStatePriorityAction gForbidFront2 p0 &&
     hasGameStatePriorityAction gForbidFront3 p0 &&
     !hasGameStatePriorityAction gBigMorph2 p0 &&
     hasGameStatePriorityAction gBigMorph3 p0)

-- 2–3. `.combination` source affordability & `hasUsableNonPlainManaAbility` `canPayFromSources`:
#guard
  let urSpellDef : CardDef := {
    name := "P49 SteamBolt"
    manaCost := { symbols := #[.colored .blue, .colored .red] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let urAdvCardDef : CardDef := {
    grizzlyBears with
    name := "P49 SteamKnight"
    manaCost := ManaCost.ofGeneric 5
    subFaces := #[{
      kind := .adventure
      name := "P49 SteamSpark"
      manaCost := { symbols := #[.colored .blue, .colored .red] }
      types := #[.instant]
      spellAbility := some { effect := Effect.gainLife 1 }
    }]
  }
  let urShrineDef : CardDef := {
    name := "P49 SteamShrine"
    types := #[.enchantment]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana { symbols := #[.colored .blue, .colored .red] }]
      effect := Effect.gainLife 1
    }]
  }
  let gComboSpell := insertObject gComboBase urSpellDef p0 (.hand p0)
  let urSpellObj := gComboSpell.object! (gComboSpell.player p0).hand.back!
  let gComboAdv := insertObject gComboBase urAdvCardDef p0 (.hand p0)
  let urAdvObj := gComboAdv.object! (gComboAdv.player p0).hand.back!
  let gComboAct := addPermanent gComboBase urShrineDef p0 p0
  let shrineObj := (gComboAct.permanentsOf p0).find? (·.name == urShrineDef.name) |>.get!
  let demoComboPayOk :=
    !(gComboBase.availableMana p0).canPay urSpellDef.manaCost &&
    gComboSpell.canPaySpellCostFromSources p0 urSpellObj urSpellDef.manaCost &&
    gComboAdv.canPaySpellCostFromSources p0 urAdvObj
      (urAdvCardDef.adventure.get!.toCardDef).manaCost &&
    gComboAct.canPayAbilityCostFromSources p0 shrineObj
      shrineObj.printed.activatedAbilities[0]!
      shrineObj.printed.activatedAbilities[0]!.cost.mana
  let filter1ToGGDef : CardDef := {
    name := "P49 Signet1GG"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf]
      effect := Effect.addMana #[.colored .green, .colored .green]
    }]
  }
  let filterURToGGDef : CardDef := {
    name := "P49 SignetURGG"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana { symbols := #[.colored .blue, .colored .red] }, .tapSelf]
      effect := Effect.addMana #[.colored .green, .colored .green]
    }]
  }
  let gUnpayableFilter := addPermanent gMain filter1ToGGDef p0 p0
  let gPayableFilter := gUnpayableFilter.addMana p0 .colorless 1
  let gComboFilterSignet := addPermanent gComboBase filterURToGGDef p0 p0
  let demoFilterManaOk :=
    !hasGameStatePriorityAction gUnpayableFilter p0 &&
    hasGameStatePriorityAction gPayableFilter p0 &&
    gComboFilterSignet.hasUsableNonPlainManaAbility p0
  mustHoldCheck9 "p49_demoComboPayOk" demoComboPayOk &&
  mustHoldCheck9 "p49_demoFilterManaOk" demoFilterManaOk

end Check9aP49


/- Phase 50 Items 2b & 4a: `Demo.hasGameStatePriorityAction` recognizes Impending (`CR 702.176a`)
and `Demo.hasUniqueManaPayment` respects post-mana sacrifice & `.crew` reservations in
`hasUsableNonPlainManaAbility`. -/
#guard
  let p0 : PlayerId := ⟨0⟩
  let gMain := emptyHand afterDraw p0
  let impCardDef : CardDef := {
    grizzlyBears with
    name := "P50 DemoOverlord"
    types := #[.enchantment, .creature]
    manaCost := ManaCost.ofGeneric 6
    keywords := #[.impending 4 (CostSpec.ofGeneric 2)]
  }
  let gImp1 := (insertObject gMain impCardDef p0 (.hand p0)).addMana p0 .colorless 1
  let gImp2 := (insertObject gMain impCardDef p0 (.hand p0)).addMana p0 .colorless 2
  let demoImpendingPrioOk :=
    !hasGameStatePriorityAction gImp1 p0 &&
    hasGameStatePriorityAction gImp2 p0
  let sacSpellDef : CardDef := {
    name := "P50 DemoSacBolt"
    manaCost := { symbols := #[.colored .green] }
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 2, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeArtifactOrCreature] }
  }
  let (gTrOnly0, _) :=
    (insertObject (addPermanent gMain forest p0 p0) sacSpellDef p0 (.hand p0)).createOneToken
      p0 Game.treasureToken (cause := some (.gameRule .staticAbility))
  let gTrOnlyProp := mustApply gTrOnly0 p0 (.cast (gTrOnly0.player p0).hand.back!)
  let gTrExtra0 := addPermanent gTrOnly0 grizzlyBears p0 p0
  let gTrExtraProp := mustApply gTrExtra0 p0 (.cast (gTrExtra0.player p0).hand.back!)
  let demoUniqueManaSacOk :=
    hasUniqueManaPayment gTrOnlyProp &&
    !hasUniqueManaPayment gTrExtraProp
  mustHoldCheck9 "p50_demoImpendingPrioOk" demoImpendingPrioOk &&
  mustHoldCheck9 "p50_demoUniqueManaSacOk" demoUniqueManaSacOk


/- Phase 51 Item 4b: `Demo.hasUniqueManaPayment` / `uniquePayingSourceSet` /
`uniquePayingSourceSetLarge` soundness for `ManaSpendRestriction.legendarySpell` riders,
`ManaOutput.combination` leftover mana (CR 106.4), and post-mana preconditions
(`teamworkCreatures`, `needsBehold`, `sneakAttacker` exclusion, tap-less
`costPicksPayable`, and `zemoBoast`). -/
namespace Check9aP51

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def gMain := emptyHand afterDraw p0
private def gBaseForest := addPermanent gMain forest p0 p0

private def gen1SorcDef : CardDef := {
  name := "P51 Spark1"
  manaCost := ManaCost.ofGeneric 1
  types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def hasteHalflingDef : CardDef := {
  Catalog.delightedHalfling with
  name := "P51 HasteHalfling"
  keywords := #[Keyword.haste]
}

-- 1(a)-(b). `ManaSpendRestriction.legendarySpell` (*Delighted Halfling*) floating & single-source:
#guard
  let legGreen2Def : CardDef := {
    grizzlyBears with
    name := "P51 LegendBear"
    supertypes := #[.legendary]
    manaCost := ManaCost.ofGenericAndColor 1 .green
  }
  let uncounterableLegDef : CardDef := {
    legGreen2Def with
    name := "P51 UncounterableLegend"
    staticAbilities := #[.spellCantBeCountered]
  }
  let legGeneric1Def : CardDef := {
    grizzlyBears with
    name := "P51 LegendConstruct"
    supertypes := #[.legendary]
    manaCost := ManaCost.ofGeneric 1
  }
  let legGreen1Def : CardDef := {
    grizzlyBears with
    name := "P51 LegendElf"
    supertypes := #[.legendary]
    manaCost := { symbols := #[.colored .green] }
  }
  let gFloat0 :=
    ((insertObject (addPermanent gMain hasteHalflingDef p0 p0) legGreen2Def p0 (.hand p0)).addMana
      p0 .colorless 1).addMana p0 (.colored .green) 1
  let gFloatProp := mustApply gFloat0 p0 (.cast (gFloat0.player p0).hand.back!)
  let gFloatUnc0 :=
    ((insertObject (addPermanent gMain hasteHalflingDef p0 p0) uncounterableLegDef p0 (.hand p0)).addMana
      p0 .colorless 1).addMana p0 (.colored .green) 1
  let gFloatUncProp0 := mustApply gFloatUnc0 p0 (.cast (gFloatUnc0.player p0).hand.back!)
  let gFloatUncProp :=
    gFloatUncProp0.createEffect (.uncounterableThisCast gFloatUncProp0.proposedSpell.get!.spellId)
  let gFloatNonLeg0 :=
    ((insertObject (addPermanent gMain hasteHalflingDef p0 p0) grizzlyBears p0 (.hand p0)).addMana
      p0 .colorless 1).addMana p0 (.colored .green) 1
  let gFloatNonLegProp := mustApply gFloatNonLeg0 p0 (.cast (gFloatNonLeg0.player p0).hand.back!)
  let gSingleGen0 := insertObject (addPermanent gMain hasteHalflingDef p0 p0) legGeneric1Def p0 (.hand p0)
  let gSingleGenProp := mustApply gSingleGen0 p0 (.cast (gSingleGen0.player p0).hand.back!)
  let gSingleGreen0 := insertObject (addPermanent gMain hasteHalflingDef p0 p0) legGreen1Def p0 (.hand p0)
  let gSingleGreenProp := mustApply gSingleGreen0 p0 (.cast (gSingleGreen0.player p0).hand.back!)
  mustHoldCheck9 "p51_demoRiderFloatAndSingleOk"
    (!hasUniqueManaPayment gFloatProp &&
     hasUniqueManaPayment gFloatUncProp &&
     hasUniqueManaPayment gFloatNonLegProp &&
     !hasUniqueManaPayment gSingleGenProp &&
     hasUniqueManaPayment gSingleGreenProp)

-- 1(c) & 2. Superset rider flip (small & >20 sources) and `ManaOutput.combination` leftover mana:
#guard
  let legGeneric2Def : CardDef := {
    grizzlyBears with
    name := "P51 LegendGolem"
    supertypes := #[.legendary]
    manaCost := ManaCost.ofGeneric 2
  }
  let solRingDef : CardDef := {
    name := "P51 SolRing"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 2)])]
  }
  let gSup0 :=
    insertObject (addPermanent (addPermanent gMain solRingDef p0 p0) hasteHalflingDef p0 p0)
      legGeneric2Def p0 (.hand p0)
  let gSupProp := mustApply gSup0 p0 (.cast (gSup0.player p0).hand.back!)
  let restrictedElfManaDef : CardDef := {
    name := "P51 ElfOnlyRock"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf]
      effect := Effect.addAnyColorSpendOnlySubtype "Elf"
    }]
  }
  let gSupLarge0 := Id.run do
    let mut g := gSup0
    for _ in [0:20] do
      g := addPermanent g restrictedElfManaDef p0 p0
    return g
  let gSupLargeProp := mustApply gSupLarge0 p0 (.cast (gSupLarge0.player p0).hand.back!)
  let supLargeP := gSupLargeProp.proposedSpell.get!
  let supLargeAllSrcs :=
    (gSupLargeProp.permanentsOf p0).filterMap fun o =>
      if o.name == restrictedElfManaDef.name then some (o, #[ManaType.colored .green])
      else (gSupLargeProp.manaSourcesForProposed p0 supLargeP).find? (·.1.id == o.id)
  let rgComboDef : CardDef := {
    name := "P51 FirelitGrove"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.combination (.explicit #[.colored .red, .colored .green]) (.const 2))]
  }
  let rgSorcDef : CardDef := {
    name := "P51 RgPulse"
    manaCost := { symbols := #[.colored .red, .colored .green] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gCombo1 := insertObject (addPermanent gMain rgComboDef p0 p0) gen1SorcDef p0 (.hand p0)
  let gCombo1Prop := mustApply gCombo1 p0 (.cast (gCombo1.player p0).hand.back!)
  let gComboRg := insertObject (addPermanent gMain rgComboDef p0 p0) rgSorcDef p0 (.hand p0)
  let gComboRgProp := mustApply gComboRg p0 (.cast (gComboRg.player p0).hand.back!)
  mustHoldCheck9 "p51_demoRiderSupersetOk"
    (!hasUniqueManaPayment gSupProp &&
     supLargeAllSrcs.size == 22 &&
     (uniquePayingSourceSetLarge gSupLargeProp ManaPool.empty supLargeP.cost
       supLargeAllSrcs (gSupLargeProp.proposedManaSpend supLargeP) (some (p0, supLargeP))).isNone) &&
  mustHoldCheck9 "p51_demoComboLeftoverOk"
    (!hasUniqueManaPayment gCombo1Prop &&
     hasUniqueManaPayment gComboRgProp)

-- 3(a)-(c). Post-mana preconditions: `teamworkCreatures`, `needsBehold`, `sneakAttacker`:
#guard
  let gTw0 := insertObject (addPermanent gBaseForest grizzlyBears p0 p0) gen1SorcDef p0 (.hand p0)
  let twBearId := (gTw0.permanentsOf p0).find? (·.name == grizzlyBears.name) |>.get!.id
  let gTwProp0 := mustApply gTw0 p0 (.cast (gTw0.player p0).hand.back!)
  let gTwUntapped :=
    gTwProp0.change (.proposedSpell (some { gTwProp0.proposedSpell.get! with
      teamworkPaid := true, teamworkCreatures := #[twBearId] }))
  let gTwTapped := setTapped gTwUntapped twBearId true
  let gBeholdMissing :=
    gTwProp0.change (.proposedSpell (some { gTwProp0.proposedSpell.get! with needsBehold := some .dragon }))
  let dragonDef : CardDef := creature "P51 Whelp" ManaCost.empty #[.dragon] 2 2
  let gBeholdPresent := addPermanent gBeholdMissing dragonDef p0 p0
  let sacCreatureSpellDef : CardDef := {
    name := "P51 SneakSac"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
  }
  let gSneak0 :=
    ((insertObject (addPermanent gBaseForest grizzlyBears p0 p0) sacCreatureSpellDef p0 (.hand p0)).record
      (GameEvent.phaseBegan afterDraw.turnNumber .combat)).record
      (GameEvent.stepBegan afterDraw.turnNumber .declareBlockers p0)
  let snkBearId := (gSneak0.permanentsOf p0).find? (·.name == grizzlyBears.name) |>.get!.id
  let gSneak1 :=
    gSneak0.record (GameEvent.becameAttacking gSneak0.turnNumber
      (gSneak0.snapshot (gSneak0.object! snkBearId)) (.player p1) (.turnBased .declareAttackers))
  let gSneakProp0 := mustApply gSneak1 p0 (.cast (gSneak1.player p0).hand.back!)
  let gSneakSole :=
    gSneakProp0.change (.proposedSpell (some { gSneakProp0.proposedSpell.get! with
      needsSacrificeOther := true, sneakAttacker := some snkBearId }))
  let gSneakWithExtra := addPermanent gSneakSole grizzlyBears p0 p0
  mustHoldCheck9 "p51_demoPostManaTeamBeholdSneakOk"
    (hasUniqueManaPayment gTwUntapped &&
     !hasUniqueManaPayment gTwTapped &&
     !hasUniqueManaPayment gBeholdMissing &&
     hasUniqueManaPayment gBeholdPresent &&
     !hasUniqueManaPayment gSneakSole &&
     hasUniqueManaPayment gSneakWithExtra)

-- 3(d)-(e). Post-mana preconditions: tap-less `costPicksPayable` & `zemoBoast`:
#guard
  let taplessAltarDef : CardDef := {
    name := "P51 SacAltar"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))]
      effect := Effect.gainLife 1
    }]
  }
  let gAltar0 := addPermanent gBaseForest taplessAltarDef p0 p0
  let altarId := (gAltar0.permanentsOf p0).find? (·.name == taplessAltarDef.name) |>.get!.id
  let gAltarWithBear := addPermanent gAltar0 grizzlyBears p0 p0
  let bearOnAltarId := (gAltarWithBear.permanentsOf p0).find? (·.name == grizzlyBears.name) |>.get!.id
  let gAltarPropOk := mustApply gAltarWithBear p0 (.activate altarId 0)
  let (gAltarPropMissing, _) := gAltarPropOk.move bearOnAltarId .exile none
  let zemoPaidDef : CardDef := {
    Catalog.baronHelmutZemo with
    name := "P51 BaronZemo"
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .exile (.totalManaSymbolsAtLeast (some .black) (.const 15)) .yourGraveyard (.filter (.all #[.hasColor (.literal .black), .isKind .card]))]
      effect := Effect.gainLife 1
    }]
  }
  let bbbCardDef : CardDef := {
    name := "P51 DarkRitualists"
    manaCost := { symbols := #[.colored .black, .colored .black, .colored .black] }
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  let gZemo0 := Id.run do
    let mut g := addPermanent gBaseForest zemoPaidDef p0 p0
    for _ in [0:5] do
      g := insertObject g bbbCardDef p0 (.graveyard p0)
    return g
  let zemoId := (gZemo0.permanentsOf p0).find? (·.name == zemoPaidDef.name) |>.get!.id
  let gZemoAtk :=
    gZemo0.record (GameEvent.attacked gZemo0.turnNumber p0 (gZemo0.snapshot (gZemo0.object! zemoId)) p1)
  let gZemoPropOk := mustApply gZemoAtk p0 (.activate zemoId 0)
  let oneGyId := (gZemoPropOk.player p0).graveyard.back!
  let (gZemoPropShort, _) := gZemoPropOk.move oneGyId .exile none
  mustHoldCheck9 "p51_demoPostManaAltarZemoOk"
    (hasUniqueManaPayment gAltarPropOk &&
     !hasUniqueManaPayment gAltarPropMissing &&
     hasUniqueManaPayment gZemoPropOk &&
     !hasUniqueManaPayment gZemoPropShort)

end Check9aP51


/- Phase 5: Extended `SpellRiderSpec` (`.gainsHaste` & `.entersWithPlusOneCounters n`)
in `Demo.hasUniqueManaPayment` — tapping a rider land vs. floating/plain mana changes
the creature spell's material rider outcome, whereas for a noncreature spell it does not! -/
#guard
  let p0 : PlayerId := ⟨0⟩
  let gMain := afterDraw
  let hasteLandDef : CardDef := {
    name := "P5 Check9 HasteLand"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne (.colored .green)) (riders := #[.gainsHaste])
    ]
  }
  let counterLandDef : CardDef := {
    name := "P5 Check9 CounterLand"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne (.colored .green))
        (riders := #[.entersWithPlusOneCounters 2])
    ]
  }
  let gInstantDef : CardDef := {
    name := "P5 Check9 GreenInstant"
    manaCost := ManaCost.ofColor .green
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gCreatureDef : CardDef := {
    name := "P5 Check9 GreenCreature"
    manaCost := ManaCost.ofColor .green
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  let gHasteCre0 :=
    (insertObject (addPermanent gMain hasteLandDef p0 p0) gCreatureDef p0 (.hand p0)).addMana
      p0 (.colored .green) 1
  let gHasteCreProp := mustApply gHasteCre0 p0 (.cast (gHasteCre0.player p0).hand.back!)
  let gHasteInst0 :=
    (insertObject (addPermanent gMain hasteLandDef p0 p0) gInstantDef p0 (.hand p0)).addMana
      p0 (.colored .green) 1
  let gHasteInstProp := mustApply gHasteInst0 p0 (.cast (gHasteInst0.player p0).hand.back!)
  let gCtrBoth0 :=
    insertObject (addPermanent (addPermanent gMain forest p0 p0) counterLandDef p0 p0)
      gCreatureDef p0 (.hand p0)
  let gCtrBothProp := mustApply gCtrBoth0 p0 (.cast (gCtrBoth0.player p0).hand.back!)
  let gCtrOnly0 :=
    insertObject (addPermanent gMain counterLandDef p0 p0) gCreatureDef p0 (.hand p0)
  let gCtrOnlyProp := mustApply gCtrOnly0 p0 (.cast (gCtrOnly0.player p0).hand.back!)
  let gCtrInst0 :=
    (insertObject (addPermanent gMain counterLandDef p0 p0) gInstantDef p0 (.hand p0)).addMana
      p0 (.colored .green) 1
  let gCtrInstProp := mustApply gCtrInst0 p0 (.cast (gCtrInst0.player p0).hand.back!)
  mustHoldCheck9 "p5_hasteCreNotUnique" (!hasUniqueManaPayment gHasteCreProp) &&
  mustHoldCheck9 "p5_hasteInstUnique" (hasUniqueManaPayment gHasteInstProp) &&
  mustHoldCheck9 "p5_ctrBothNotUnique" (!hasUniqueManaPayment gCtrBothProp) &&
  mustHoldCheck9 "p5_ctrOnlyUnique" (hasUniqueManaPayment gCtrOnlyProp) &&
  mustHoldCheck9 "p5_ctrInstUnique" (hasUniqueManaPayment gCtrInstProp)
