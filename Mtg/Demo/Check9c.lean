import Mtg.Engine.Tests.Builders
import Mtg.Engine.Agent
import Mtg.Engine.Fixture

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

private def mustHoldCheck9c (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Check9c failed: {label}"


/- Phase 57 Item 4b: `Demo.hasUniqueManaPayment` empty-initial-`pool` laundering on the
`| none =>` branch, `manaAbilityDefCanChangeOutcome` / `hasUniqueManaPayment` `extraEffect?`
and modal `m.output? = none` non-mana modes, unprojected `CostItem`s in `isPlainTap` /
`isPlainTapManaAbilityDef`, and `spellManaSpentInterest` active `.abilities` effects. -/
namespace Check9cP57

private def p0 : PlayerId := ⟨0⟩
private def gMain := afterDraw
private def cause57 : EventCause := .oneShotEffect (some ⟨1⟩) none (some p0)

private def gSpell57Def : CardDef := {
  name := "P57 Check9 GSpell"
  manaCost := { symbols := #[.colored .green] }
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

-- 1 & 3 & 4. Empty-pool laundering, unprojected CostItems, and activeEffects spellManaSpentInterest:
#guard
  let cbcRedLandDef : CardDef := {
    name := "P57 Check9 CbcRedLand"
    types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.sequence #[(.colored .red, .const 1)])
        (riders := #[.cantBeCountered])
    ]
  }
  let filterRtoG57Def : CardDef := {
    name := "P57 Check9 FilterRtoG"
    types := #[.artifact]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.sequence #[(.colored .green, .const 1)])
        (CostSpec.ofMana { symbols := #[.colored .red] })
    ]
  }
  let oneUSpellDef : CardDef := {
    name := "P57 Check9 OneUSpell"
    manaCost := { symbols := #[.generic 1, .colored .blue] }
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gEmptyLaunder0 :=
    insertObject
      (addPermanent
        (addPermanent (addPermanent gMain cbcRedLandDef p0 p0) filterRtoG57Def p0 p0)
        island p0 p0)
      oneUSpellDef p0 (.hand p0)
  let gEmptyLaunderProp := mustApply gEmptyLaunder0 p0 (.cast (gEmptyLaunder0.player p0).hand.back!)
  let unprojCostManaDef : CardDef := {
    name := "P57 Check9 UnprojCostMana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .putCounters (.const 1) .charge .self]
      effect := Effect.addMana #[.colored .green]
    }]
  }
  let gUnproj0 := insertObject (addPermanent gMain unprojCostManaDef p0 p0) gSpell57Def p0 (.hand p0)
  let unprojObj := (gUnproj0.permanentsOf p0).find? (·.name == unprojCostManaDef.name) |>.get!
  let unprojDef := (gUnproj0.manaAbilityDefs unprojObj)[0]!
  let gUnprojProp := mustApply gUnproj0 p0 (.cast (gUnproj0.player p0).hand.back!)
  let gActEff0 :=
    ((insertObject (addPermanent gMain Catalog.treasureToken p0 p0) gSpell57Def p0 (.hand p0)).createEffect
      (.layered (.creaturesControlledBy p0)
        (.abilities {
          triggeredAbilities := #[
            TriggeredAbility.mkTrigger
              (.castSpell .you .anyObject none (some .fromTreasure)) (Effect.gainLife 1)
          ]
        } .none)
        .untilEndOfTurn)
      (cause := some cause57)).record
      (GameEvent.manaAdded gMain.turnNumber p0 #[{ mana := .colored .green }])
  let gActEffProp := mustApply gActEff0 p0 (.cast (gActEff0.player p0).hand.back!)
  let actEffInterestOk :=
    match gActEffProp.proposedSpell with
    | some prop => (spellManaSpentInterest gActEffProp (gActEffProp.proposedManaSpend prop) (some prop)).fromTreasure
    | none => false
  mustHoldCheck9c "p57_emptyPoolLaundering"
    ((gEmptyLaunderProp.player p0).manaPool.units.isEmpty &&
     !hasUniqueManaPayment gEmptyLaunderProp) &&
  mustHoldCheck9c "p57_unprojectedCostNotPlainTap"
    (!unprojDef.isPlainTap &&
     !gUnproj0.isPlainTapManaAbilityDef p0 unprojObj unprojDef &&
     !hasUniqueManaPayment gUnprojProp) &&
  mustHoldCheck9c "p57_activeEffectsSpellManaInterest"
    (actEffInterestOk &&
     !hasUniqueManaPayment gActEffProp)

-- 2. `manaAbilityDefCanChangeOutcome` & `hasUniqueManaPayment` with `extraEffect?` and modal non-mana modes:
#guard
  let extraEffManaDef : CardDef := {
    name := "P57 Check9 ExtraEffMana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf]
      effect := { body := .seq #[Instruction.addSimpleMana #[.colored .green],
        .life (.gain .you (.const 1))] }
    }]
  }
  let modalNonManaDef : CardDef := {
    name := "P57 Check9 ModalNonMana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf]
      effect := { body := .chooseModes {
        modes := #[
          { body := Instruction.addSimpleMana #[.colored .green] },
          { body := .life (.gain .you (.const 1)) }
        ]
      } }
    }]
  }
  let trWatch57Def : CardDef := {
    name := "P57 Check9 TrWatch"
    types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger
        (.castSpell .you .anyObject none (some .fromTreasure)) (Effect.gainLife 1)
    ]
  }
  let gExtraMatters0 :=
    (insertObject (addPermanent (addPermanent gMain trWatch57Def p0 p0) extraEffManaDef p0 p0)
      gSpell57Def p0 (.hand p0)).record
      (GameEvent.manaAdded gMain.turnNumber p0 #[{ mana := .colored .green }])
  let gExtraMattersProp := mustApply gExtraMatters0 p0 (.cast (gExtraMatters0.player p0).hand.back!)
  let gModalMatters0 :=
    (insertObject (addPermanent (addPermanent gMain trWatch57Def p0 p0) modalNonManaDef p0 p0)
      gSpell57Def p0 (.hand p0)).record
      (GameEvent.manaAdded gMain.turnNumber p0 #[{ mana := .colored .green }])
  let gModalMattersProp := mustApply gModalMatters0 p0 (.cast (gModalMatters0.player p0).hand.back!)
  let gExtraPlain0 :=
    (insertObject (addPermanent gMain extraEffManaDef p0 p0) gSpell57Def p0 (.hand p0)).record
      (GameEvent.manaAdded gMain.turnNumber p0 #[{ mana := .colored .green }])
  let gExtraPlainProp := mustApply gExtraPlain0 p0 (.cast (gExtraPlain0.player p0).hand.back!)
  let gModalPlain0 :=
    (insertObject (addPermanent gMain modalNonManaDef p0 p0) gSpell57Def p0 (.hand p0)).record
      (GameEvent.manaAdded gMain.turnNumber p0 #[{ mana := .colored .green }])
  let gModalPlainProp := mustApply gModalPlain0 p0 (.cast (gModalPlain0.player p0).hand.back!)
  let extraObj := (gExtraMattersProp.permanentsOf p0).find? (·.name == extraEffManaDef.name) |>.get!
  let extraDef := (gExtraMattersProp.manaAbilityDefs extraObj)[0]!
  let modalObj := (gModalMattersProp.permanentsOf p0).find? (·.name == modalNonManaDef.name) |>.get!
  let modalDef := (gModalMattersProp.manaAbilityDefs modalObj)[0]!
  let extraCanChange :=
    match gExtraMattersProp.proposedSpell with
    | some prop =>
      manaAbilityDefCanChangeOutcome gExtraMattersProp (gExtraMattersProp.proposedManaSpend prop)
        prop extraObj extraDef {}
    | none => false
  let modalCanChange :=
    match gModalMattersProp.proposedSpell with
    | some prop =>
      manaAbilityDefCanChangeOutcome gModalMattersProp (gModalMattersProp.proposedManaSpend prop)
        prop modalObj modalDef {}
    | none => false
  mustHoldCheck9c "p57_extraEffectAndModalNonMana"
    (extraDef.extraEffect?.isSome &&
     modalDef.modeChoices.any (·.output?.isNone) &&
     extraCanChange && modalCanChange &&
     !hasUniqueManaPayment gExtraMattersProp &&
     !hasUniqueManaPayment gModalMattersProp &&
     !hasUniqueManaPayment gExtraPlainProp &&
     !hasUniqueManaPayment gModalPlainProp)

end Check9cP57


/- Phase 58: `mayPlayLand` cast-only exclusion in `Demo.hasGameStatePriorityAction` and
`Agent.choose`, `Demo.spellManaSpentInterest` `bc.otherFace` & active `.copy` effects,
`advObj` Layer-1 `.copy` immunity in `Demo.hasGameStatePriorityAction` & `Agent.choose`,
and hybrid/twobrid + `{X}` + multi-ability `tapChoicesForSource` + unprojected `CostItem`
mana soundness. -/
namespace Check9cP58

private def p0 : PlayerId := ⟨0⟩
private def gMain := emptyHand afterDraw p0
private def cause58 : EventCause := .oneShotEffect (some ⟨1⟩) none (some p0)

-- 1–2. `mayPlayLand` cast-only exclusion & `spellManaSpentInterest` `otherFace`/`.copy`:
#guard
  let elven58Def : CardDef := {
    name := "P58 Check9 ElvenPerm"
    types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.play (.mayPlayFrom .you .library (.hasType .creature) false false false false))
    ]
  }
  let dryad58Def : CardDef := {
    name := "P58 Check9 DryadArbor"
    types := #[.land, .creature]
    subtypes := #[.forest, .dryad]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
  }
  let gCastOnlyLib :=
    insertObject (addPermanent gMain elven58Def p0 p0) dryad58Def p0 (.library p0)
  let gCastOnlyEx0 := insertObject gMain forest p0 .exile
  let exLandId := (gCastOnlyEx0.objects.find? (fun o => o.zone == .exile && o.name == forest.name)).get!.id
  let gCastOnlyEx :=
    gCastOnlyEx0.createEffect
      (.permission (some p0) (.playFromExile exLandId { player := p0, withoutManaCost := true })
        .untilEndOfTurn)
      (cause := some cause58)
  let gPlayableEx :=
    gCastOnlyEx0.createEffect
      (.permission (some p0) (.playFromExile exLandId { player := p0 }) .untilEndOfTurn)
      (cause := some cause58)
  let mayPlayLandDemoOk :=
    !hasGameStatePriorityAction gCastOnlyLib p0 &&
    !(match Agent.choose gCastOnlyLib p0 with | some (.playLand _) => true | _ => false) &&
    !hasGameStatePriorityAction gCastOnlyEx p0 &&
    !(match Agent.choose gCastOnlyEx p0 with | some (.playLand _) => true | _ => false) &&
    hasGameStatePriorityAction gPlayableEx p0 &&
    (match Agent.choose gPlayableEx p0 with | some (.playLand id) => id == exLandId | _ => false)
  let backWatchesTreasureDef : CardDef := {
    creature "P58 Check9 NightWolf" ManaCost.empty #[.wolf] 3 3 with
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger
        (.castSpell .you .anyObject none (some .fromTreasure)) (Effect.gainLife 1)
    ]
  }
  let dfcFront58Def : CardDef := {
    creature "P58 Check9 DayWolf" { symbols := #[.colored .green] } #[.wolf] 2 2 with
    otherFace := some backWatchesTreasureDef
  }
  let gDfc0 :=
    (insertObject (addPermanent gMain Catalog.treasureToken p0 p0) dfcFront58Def p0 (.hand p0)).record
      (GameEvent.manaAdded gMain.turnNumber p0 #[{ mana := .colored .green }])
  let gDfcProp := mustApply gDfc0 p0 (.cast (gDfc0.player p0).hand.back!)
  let dfcInterestOk :=
    match gDfcProp.proposedSpell with
    | some prop => (spellManaSpentInterest gDfcProp (gDfcProp.proposedManaSpend prop) (some prop)).fromTreasure
    | none => false
  let plainGSpell58Def : CardDef := {
    name := "P58 Check9 PlainGSpell"
    manaCost := { symbols := #[.colored .green] }
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gCopyEff0 :=
    ((insertObject (addPermanent gMain Catalog.treasureToken p0 p0) plainGSpell58Def p0 (.hand p0)).createEffect
      (.layered (.creaturesControlledBy p0) (.copy backWatchesTreasureDef) .untilEndOfTurn)
      (cause := some cause58)).record
      (GameEvent.manaAdded gMain.turnNumber p0 #[{ mana := .colored .green }])
  let gCopyEffProp := mustApply gCopyEff0 p0 (.cast (gCopyEff0.player p0).hand.back!)
  let copyEffInterestOk :=
    match gCopyEffProp.proposedSpell with
    | some prop => (spellManaSpentInterest gCopyEffProp (gCopyEffProp.proposedManaSpend prop) (some prop)).fromTreasure
    | none => false
  mustHoldCheck9c "p58_mayPlayLandDemo" mayPlayLandDemoOk &&
  mustHoldCheck9c "p58_dfcAndCopyInterest"
    (dfcInterestOk && !hasUniqueManaPayment gDfcProp &&
     copyEffInterestOk && !hasUniqueManaPayment gCopyEffProp)

-- 3–4. `advObj` Layer-1 `.copy` immunity & hybrid/`{X}`/multi-ability plain `{T}` mana soundness:
#guard
  let advSub : SubFace := {
    kind := .adventure
    name := "P58 Check9 QuickSpark"
    manaCost := { symbols := #[.colored .red] }
    types := #[.instant]
    subtypes := #[.adventure]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let advCard58Def : CardDef := {
    creature "P58 Check9 SparkKnight" { symbols := #[.generic 4, .colored .red] } #[.knight] 3 3 with
    subFaces := #[advSub]
  }
  let gAdv0 :=
    (insertObject gMain advCard58Def p0 (.hand p0)).record
      (GameEvent.manaAdded gMain.turnNumber p0
        #[{ mana := .colored .red, restriction := some ManaSpendRestriction.instantOrSorcery }])
  let advId := (gAdv0.player p0).hand.back!
  let gAdvCopied :=
    gAdv0.createEffect (.layered (.objects #[advId]) (.copy advCard58Def) .indefinite) (cause := some cause58)
  let advLayer1CopyOk :=
    hasGameStatePriorityAction gAdvCopied p0 &&
    (match Agent.choose gAdvCopied p0 with | some (.castAdventure id) => id == advId | _ => false)
  let hybridSpell58Def : CardDef := {
    name := "P58 Check9 HybridBG_B"
    manaCost := { symbols := #[.hybrid .black .green, .colored .black] }
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gHybrid58 :=
    (insertObject gMain hybridSpell58Def p0 (.hand p0)).record
      (GameEvent.manaAdded gMain.turnNumber p0
        #[{ mana := .colored .black }, { mana := .colored .green }])
  let xMana58Def : CardDef := {
    name := "P58 Check9 XMana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana { symbols := #[.x] }, .tapSelf]
      effect := Effect.addMana #[.colored .green]
    }]
  }
  let gXMana58 := addPermanent gMain xMana58Def p0 p0
  let multiTap58Def : CardDef := {
    name := "P58 Check9 MultiTap"
    types := #[.artifact]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.tapSelf]
        effect := Effect.addMana #[.colored .green] },
      { cost := CostSpec.ofItems #[.tapSelf]
        effect := { body := .player (.addMana .you {
          spec := ManaSpec.fixed #[.colored .green, .colored .green]
          restriction := some (.onlyForSpells (.hasType .creature))
        }) } }
    ]
  }
  let ggCreat58Def : CardDef :=
    creature "P58 Check9 GGCreat" { symbols := #[.colored .green, .colored .green] } #[.beast] 2 2
  let gMultiTap58 := insertObject (addPermanent gMain multiTap58Def p0 p0) ggCreat58Def p0 (.hand p0)
  mustHoldCheck9c "p58_advLayer1Copy" advLayer1CopyOk &&
  mustHoldCheck9c "p58_manaDemo58"
    (hasGameStatePriorityAction gHybrid58 p0 &&
     !hasGameStatePriorityAction gXMana58 p0 &&
     hasGameStatePriorityAction gMultiTap58 p0)

end Check9cP58


/- Phase 59: `Demo.manaAbilityDefCanChangeOutcome` & `canExtraPlainSourcesChangeOutcome`
`.hybrid` color-`b` check (no false-unique auto-pay on `{2/W}{W/U}`), Layer-6 Improvise
in `Demo`, `PlayPermission.landsAllowed := false`, and synthetic `morphObj` Layer-5
color immunity in `Demo`/`Agent`. -/
namespace Check9cP59

private def p0 : PlayerId := ⟨0⟩
private def gMain := emptyHand afterDraw p0
private def cause59 : EventCause := .oneShotEffect (some ⟨1⟩) none (some p0)

-- 1–2. Hybrid color-`b` check & `PlayPermission.landsAllowed := false`:
#guard
  let hybridRiderSpell59 : CardDef := {
    name := "P59 Check9 HybridRider"
    manaCost := { symbols := #[.twobrid .white, .hybrid .white .blue] }
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let watchAmt59 : CardDef := {
    name := "P59 Check9 WatchAmt"
    types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger
        (.castSpell .you (.not (.hasType .creature)))
        { body := .player (.drawCards .you (.manaSpent .triggerSubject)) }
    ]
  }
  let gHyb0 :=
    (insertObject (addPermanent (addPermanent gMain watchAmt59 p0 p0) island p0 p0)
      hybridRiderSpell59 p0 (.hand p0)).record
      (GameEvent.manaAdded gMain.turnNumber p0
        #[{ mana := .colored .white }, { mana := .colorless }, { mana := .colorless }])
  let gHybProp := mustApply gHyb0 p0 (.cast (gHyb0.player p0).hand.back!)
  let gExLand0 := insertObject gMain forest p0 .exile
  let exLandId := (gExLand0.objects.find? (fun o => o.zone == .exile && o.name == forest.name)).get!.id
  let gCastOnlyEx :=
    gExLand0.createEffect
      (.permission (some p0) (.playFromExile exLandId { player := p0, landsAllowed := false })
        .untilEndOfTurn)
      (cause := some cause59)
  mustHoldCheck9c "p59_hybridColorB" (!hasUniqueManaPayment gHybProp) &&
  mustHoldCheck9c "p59_landsAllowedDemo"
    (!hasGameStatePriorityAction gCastOnlyEx p0 &&
     !(match Agent.choose gCastOnlyEx p0 with | some (.playLand _) => true | _ => false))

-- 3–4. Layer-6 Improvise & synthetic `morphObj` Layer-5 color immunity:
#guard
  let impAura59 : CardDef := {
    name := "P59 Check9 ImpStatic"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .stack, pred := .controlledBy .you }
        (.grantKeywords #[Keyword.improvise])
    ]
  }
  let plainArt59 : CardDef := { name := "P59 Check9 Relic", types := #[.artifact] }
  let plainInst59 : CardDef := {
    name := "P59 Check9 TwoInst"
    manaCost := ManaCost.ofGeneric 2
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gImp0 :=
    (insertObject (addPermanent (addPermanent gMain impAura59 p0 p0) plainArt59 p0 p0)
      plainInst59 p0 (.hand p0)).record
      (GameEvent.manaAdded gMain.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }])
  let gImpProp := mustApply gImp0 p0 (.cast (gImp0.player p0).hand.back!)
  let redTax59 : CardDef := {
    name := "P59 Check9 RedTax"
    types := #[.enchantment]
    staticAbilities := #[
      .costModifier none (.spells .any (.hasColor (.literal .red)))
        (.increaseGeneric (.const 5))
    ]
  }
  let morphDef59 : CardDef := {
    creature "P59 Check9 MorphCreature" { symbols := #[.generic 5, .colored .green] } #[.beast] 4 4 with
    keywords := #[.morph (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])]
  }
  let gMorph0 :=
    (insertObject (addPermanent gMain redTax59 p0 p0) morphDef59 p0 (.hand p0)).record
      (GameEvent.manaAdded gMain.turnNumber p0
        #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let morphHandId := (gMorph0.player p0).hand.back!
  let gMorphColored :=
    gMorph0.createEffect
      (.layered (.objects #[morphHandId]) (.colors .set (ColorSet.ofList [.red])) .indefinite)
      (cause := some cause59)
  mustHoldCheck9c "p59_improviseDemo" (!hasUniqueManaPayment gImpProp) &&
  mustHoldCheck9c "p59_morphColorImmune" (hasGameStatePriorityAction gMorphColored p0)

end Check9cP59


/- Phase 60: Layer-6 hand/graveyard mana abilities in `Demo`, non-mana `crewExcludesSelf`
in `Agent`/`Demo`, `PlayPermission.landsAllowed := true` with `anyManaColor := true`, and
origin-zone Layer-6 Morph + Layer-6 Sneak in `Agent`. -/
namespace Check9cP60

private def p0 : PlayerId := ⟨0⟩
private def gMain := emptyHand afterDraw p0
private def cause60 : EventCause := .oneShotEffect (some ⟨1⟩) none (some p0)
private def plainVanilla60 : CardDef := creature "P60 Check9 Vanilla" (ManaCost.ofGeneric 9) #[.bear] 2 2

-- 1–2. Layer-6 granted hand/graveyard mana abilities & non-mana `crewExcludesSelf`:
#guard
  let handManaGrant60 : CardDef := {
    name := "P60 Check9 HandManaGrant", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.hand], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.grantActivated #[{
          cost := CostSpec.ofItems #[.exile (.exact 1) .yourHand .self]
          effect := Effect.addMana #[.colored .red]
        }])
    ]
  }
  let gyManaGrant60 : CardDef := {
    name := "P60 Check9 GyManaGrant", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.graveyard], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.grantActivated #[{
          cost := CostSpec.ofItems #[.exile (.exact 1) .yourGraveyard .self]
          effect := Effect.addMana #[.colored .black]
        }])
    ]
  }
  let gHandMana60 := insertObject (addPermanent gMain handManaGrant60 p0 p0) plainVanilla60 p0 (.hand p0)
  let gGyMana60 := insertObject (addPermanent gMain gyManaGrant60 p0 p0) plainVanilla60 p0 (.graveyard p0)
  let selfCrew60 : CardDef := {
    creature "P60 Check9 SelfCrew" ManaCost.zero #[.bear] 2 2 with
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
      effect := Effect.gainLife 2
    }]
  }
  let gSelfCrew60 := addPermanent gMain selfCrew60 p0 p0
  let selfCrewId60 := (gSelfCrew60.permanentsOf p0).find? (·.name == selfCrew60.name) |>.get!.id
  mustHoldCheck9c "p60_handGyManaDemo"
    (hasGameStatePriorityAction gHandMana60 p0 &&
     hasGameStatePriorityAction gGyMana60 p0) &&
  mustHoldCheck9c "p60_selfCrewAgent"
    (hasGameStatePriorityAction gSelfCrew60 p0 &&
     (match Agent.choose gSelfCrew60 p0 with
      | some (.activate sid 0) => sid == selfCrewId60
      | _ => false))

-- 3–4. `landsAllowed := true` with `anyManaColor := true` & origin-zone Layer-6 Morph in `Agent`:
#guard
  let gExLand60 := insertObject gMain forest p0 .exile
  let gExLandPerm60 :=
    gExLand60.applyUnified p0
      { body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
          { duration := .untilEndOfTurn, anyManaColor := true, landsAllowed := true, freeCast := false }) } #[]
  let morphExLord60 : CardDef := {
    name := "P60 Check9 MorphExLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.exile], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.grantKeywords #[.morph (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])])
    ]
  }
  let gMorphEx60 :=
    (insertObject (addPermanent gMain morphExLord60 p0 p0) plainVanilla60 p0 .exile).record
      (GameEvent.manaAdded gMain.turnNumber p0
        #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let morphExId60 := (gMorphEx60.objects.find? (fun o => o.zone == .exile && o.name == plainVanilla60.name)).get!.id
  let gMorphExPerm60 :=
    gMorphEx60.createEffect
      (.permission (some p0) (.playFromExile morphExId60 { player := p0 }) .untilEndOfTurn)
      (cause := some cause60)
  let gMorphExProp60 := mustApply gMorphExPerm60 p0 (.cast morphExId60)
  mustHoldCheck9c "p60_landsAllowedAnyMana"
    (hasGameStatePriorityAction gExLandPerm60 p0 &&
     (match Agent.choose gExLandPerm60 p0 with
      | some (.playLand _) => true
      | _ => false)) &&
  mustHoldCheck9c "p60_agentOriginMorph"
    (gMorphExProp60.pending == .chooseAlternativeCast p0 .morph &&
     (match Agent.choose gMorphExProp60 p0 with
      | some (.announceAlternativeCast true) => true
      | _ => false))

end Check9cP60


/- Phase 61: Origin-zone Layer-6 Flash in `Demo`/`Agent`, Aura Layer-3 `TextChange`
in `Demo`/`Agent`, Myriad 3-player planeswalker choice via `Agent`, `ResolutionChoices`
empty-option default action safety, and `flashbackUntilEot` + `freeSelf` CR 118.9a. -/
namespace Check9cP61

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩
private def gMain := emptyHand afterDraw p0
private def cause61 : EventCause := .oneShotEffect (some ⟨1⟩) none (some p0)

-- 1–2. Origin-zone Layer-6 Flash & Aura Layer-3 `TextChange`:
#guard
  let handFlashLord61 : CardDef := {
    name := "P61 Check9 HandFlashLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.hand], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.grantKeywords #[Keyword.flash])
    ]
  }
  let zeroBear61 : CardDef := creature "P61 Check9 ZeroBear" ManaCost.zero #[.bear] 2 2
  let gFlashUpkeep61 :=
    (insertObject (addPermanent gMain handFlashLord61 p0 p0) zeroBear61 p0 (.hand p0)).record
      (GameEvent.stepBegan gMain.turnNumber .upkeep)
  let flashHandId61 := (gFlashUpkeep61.player p0).hand.back!
  let gobAura61 : CardDef := {
    name := "P61 Check9 GobAura", manaCost := ManaCost.zero
    types := #[.enchantment], subtypes := #[.aura]
    staticAbilities := #[.enchantRestriction { domain := .object .battlefield (.hasSubtype (.literal .goblin)) }]
  }
  let gAura61Base := addPermanent (insertObject gMain gobAura61 p0 (.hand p0)) grizzlyBears p0 p0
  let auraId61 := (gAura61Base.player p0).hand.back!
  let gAura61Tc :=
    gAura61Base.createEffect
      (.layered (.objects #[auraId61]) (.text (.replaceCreatureType .goblin .bear)) .indefinite)
      (cause := some cause61)
  mustHoldCheck9c "p61_originFlashDemo"
    (hasGameStatePriorityAction gFlashUpkeep61 p0 &&
     (match Agent.choose gFlashUpkeep61 p0 with
      | some (.cast id) => id == flashHandId61
      | _ => false)) &&
  mustHoldCheck9c "p61_auraTcDemo"
    (!hasGameStatePriorityAction gAura61Base p0 &&
     hasGameStatePriorityAction gAura61Tc p0 &&
     (match Agent.choose gAura61Tc p0 with
      | some (.cast id) => id == auraId61
      | _ => false))

-- 3–5. Myriad 3-player planeswalker choice, `ResolutionChoices` empty-option safety, `flashbackUntilEot` + `freeSelf`:
#guard
  let myriad61 : CardDef := {
    creature "P61 Check9 Myriad" ManaCost.zero #[.scout] 2 2 with
    keywords := #[Keyword.myriad]
  }
  let pw61 : CardDef := { name := "P61 Check9 Walker", types := #[.planeswalker], loyalty := some 4 }
  let gMyr3Raw :=
    addPermanent
      (addPermanent (gMain.change (.addPlayer { id := p2, name := "Liliana" })) myriad61 p0 p0)
      pw61 p2 p2
  let pwId61 := (gMyr3Raw.permanentsOf p2).find? (·.name == pw61.name) |>.get!.id
  let gMyr3 := gMyr3Raw.recordPutCounters pwId61 .loyalty 4 (some p2) (cause := some cause61)
  let myrId61 := (gMyr3.permanentsOf p0).find? (·.name == myriad61.name) |>.get!.id
  let gMyrAtk61 := mustApply (gMyr3.beginStep .declareAttackers) p0 (.declareAttackers #[myrId61] (some p1))
  let gMyrMay61 := mustApply (mustApply (mustApply gMyrAtk61 p0 .pass) p1 .pass) p2 .pass
  let gMyrPrompt61 := mustApply gMyrMay61 p0 .accept
  let gMyrAgentDone :=
    match Agent.choose gMyrPrompt61 p0 with
    | some act => mustApply gMyrPrompt61 p0 act
    | none => gMyrPrompt61
  let myrToks61 := (gMyrAgentDone.permanentsOf p0).filter (·.printed.isToken)
  let myriadAgentOk :=
    (match gMyrPrompt61.pending with | .resolutionChoice _ (.chooseEnteringAttackTarget ..) => true | _ => false) &&
    gMyrAgentDone.pending == .none &&
    myrToks61.size == 1 &&
    myrToks61[0]!.status.attacking &&
    (match myrToks61[0]!.status.attackingTarget with
     | some (.player q) => q == p2
     | some (.planeswalker pwId) => (gMyrAgentDone.findObject? pwId).any (gMyrAgentDone.controlledBy · p2)
     | _ => false)
  let staleId61 : ObjectId := ⟨99981⟩
  let emptyChoices61 : Array ResolutionChoice := #[
    .chooseOption (.subtype #[] true "choose a creature type"),
    .chooseOption (.player #[] (some staleId61) "choose a player"),
    .chooseEnteringAttackTarget #[] #[] none,
    .chooseObjects {
      candidates := #[staleId61], prompt := "choose a card",
      policy := .range 0 1, defaultPick := .decline,
      action := .extrapolatePick p0
    },
    .chooseObjects {
      candidates := #[staleId61], prompt := "may reveal",
      policy := .range 0 1, defaultPick := .decline,
      action := .toHand
    }
  ]
  let emptyAgentOk :=
    emptyChoices61.all fun ch =>
      let gP := gMain.change (.pending (.resolutionChoice p0 ch))
      match Agent.choose gP p0 with
      | some act =>
        match gP.apply p0 act with
        | .ok gDone => gDone.pending == .none
        | .error _ => false
      | none => false
  let freeSelfFb61 : CardDef := {
    name := "P61 Check9 FreeSelfFb", manaCost := ManaCost.ofGenericAndColor 2 .white
    types := #[.instant]
    staticAbilities := #[.costModifier none .thisSpell .alternativeFree]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gFb61Base := insertObject gMain freeSelfFb61 p0 (.graveyard p0)
  let fbId61 := (gFb61Base.player p0).graveyard.back!
  let gFb61 := gFb61Base.createEffect (ContinuousEffectSpec.flashbackUntilEot fbId61) (cause := some cause61)
  let gFb61Mana :=
    gFb61.record (GameEvent.manaAdded gMain.turnNumber p0
      #[{ mana := .colorless }, { mana := .colorless }, { mana := .colored .white }])
  mustHoldCheck9c "p61_myriadAgent" myriadAgentOk &&
  mustHoldCheck9c "p61_emptyAgent" emptyAgentOk &&
  mustHoldCheck9c "p61_fbFreeSelfDemo"
    (!hasGameStatePriorityAction gFb61 p0 &&
     hasGameStatePriorityAction gFb61Mana p0)

end Check9cP61


/- Phase 62: Beam Me Up parity in `Demo.hasGameStatePriorityAction` (printed & Layer-6,
with/without creature), origin-zone Layer-6 Flash for Morph in Demo, `Agent.choose` `.chooseX`
clamping to `maxCastManaValue?` & Morph `maxCastManaValue?` without looping, and 4-player Myriad
with replacement-choice pause via `Agent`. -/
namespace Check9cP62

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩
private def p3 : PlayerId := ⟨3⟩
private def gMain := emptyHand afterDraw p0
private def cause62 : EventCause := .oneShotEffect (some ⟨1⟩) none (some p0)

private def morphUpkeep62 : CardDef := {
  creature "P62 Check9 UpkeepMorph" (ManaCost.ofGeneric 6) #[.beast] 5 5 with
  keywords := #[.morph (CostSpec.ofGeneric 2)]
}

-- 1–2. Beam Me Up parity & origin-zone Layer-6 Flash for Morph:
#guard
  let bmuSpell62 : CardDef := {
    name := "P62 Check9 BeamSorc", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    keywords := #[.beamMeUp (CostSpec.ofGeneric 1)]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gBmuNoCrea :=
    (insertObject gMain bmuSpell62 p0 (.graveyard p0)).record
      (GameEvent.manaAdded gMain.turnNumber p0 #[{ mana := .colorless }])
  let gBmuWithCrea := addPermanent gBmuNoCrea grizzlyBears p0 p0
  let plainGySorc62 : CardDef := {
    name := "P62 Check9 PlainGySorc", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let bmuLord62 : CardDef := {
    name := "P62 Check9 BmuLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.graveyard], owner := .ofPlayer .you }, pred := .hasType .sorcery }
        (.grantKeywords #[.beamMeUp (CostSpec.ofGeneric 1)])
    ]
  }
  let gBmuL6Demo :=
    (addPermanent (insertObject (addPermanent gMain bmuLord62 p0 p0) plainGySorc62 p0 (.graveyard p0))
      grizzlyBears p0 p0).record (GameEvent.manaAdded gMain.turnNumber p0 #[{ mana := .colorless }])
  let handFlash62 : CardDef := {
    name := "P62 Check9 AllFlash", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.hand], owner := .ofPlayer .you }, pred := .anyObject }
        (.grantKeywords #[Keyword.flash])
    ]
  }
  let gMorphUpkeep :=
    ((insertObject (addPermanent gMain handFlash62 p0 p0) morphUpkeep62 p0 (.hand p0)).record
      (GameEvent.manaAdded gMain.turnNumber p0
        #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])).record
      (GameEvent.stepBegan gMain.turnNumber .upkeep)
  mustHoldCheck9c "p62_demoBeamMeUp"
    (!hasGameStatePriorityAction gBmuNoCrea p0 &&
     hasGameStatePriorityAction gBmuWithCrea p0 &&
     hasGameStatePriorityAction gBmuL6Demo p0) &&
  mustHoldCheck9c "p62_demoMorphFlash" (hasGameStatePriorityAction gMorphUpkeep p0)

-- 3. `Agent.choose` `.chooseX` clamping to `maxCastManaValue?` & Morph under `maxCastManaValue?`:
#guard
  let xSpell62 : CardDef := {
    name := "P62 Check9 XSpell", manaCost := { symbols := #[.x, .colored .green] }, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gXMax62 :=
    (insertObject gMain xSpell62 p0 .exile).record
      (GameEvent.manaAdded gMain.turnNumber p0
        #[{ mana := .colored .green }, { mana := .colorless }, { mana := .colorless },
          { mana := .colorless }, { mana := .colorless }])
  let xExId62 := (gXMax62.objects.filter (·.zone == .exile)).back!.id
  let gXProp62 :=
    match (gXMax62.change (.pending (.resolutionChoice p0 (.castDuringResolution {
      eligible := #[xExId62], withoutPaying := false, maxManaValue? := some 3,
      filter := .fromExileNonland, acceptSingle := true
    })))).apply p0 (.cast xExId62) with
    | .ok g => g
    | .error e => panic! s!"gXProp62 failed: {e}"
  let gXAgentStep :=
    match Agent.choose gXProp62 p0 with
    | some act => mustApply gXProp62 p0 act
    | none => gXProp62
  let gMorphMax62 :=
    (insertObject gMain morphUpkeep62 p0 .exile).record
      (GameEvent.manaAdded gMain.turnNumber p0
        #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let mExId62 := (gMorphMax62.objects.filter (·.zone == .exile)).back!.id
  let gMProp62 :=
    match (gMorphMax62.change (.pending (.resolutionChoice p0 (.castDuringResolution {
      eligible := #[mExId62], withoutPaying := false, maxManaValue? := some 3,
      filter := .fromExileNonland, acceptSingle := true
    })))).apply p0 (.cast mExId62) with
    | .ok g => g
    | .error e => panic! s!"gMProp62 failed: {e}"
  let gMAgentDone := Id.run do
    let mut g := gMProp62
    for _ in [0:6] do
      if g.pending == .none then break
      match Agent.choose g p0 with
      | some act => g := mustApply g p0 act
      | none => break
    return g
  mustHoldCheck9c "p62_agentMaxMv"
    (gXAgentStep.pending == .activateManaAbilities p0 &&
     gXAgentStep.proposedSpell.any (fun pr => (gXAgentStep.object! pr.spellId).chosenX.any (· ≤ 2)) &&
     gMAgentDone.pending == .none &&
     gMAgentDone.stack.size == 1 &&
     (gMAgentDone.object! gMAgentDone.stack[0]!.objectId).status.faceDown)

-- 4–5. 4-player Myriad with token replacement effects & graveyard Impending/Adventure flashback:
#guard
  let myriad62 : CardDef := {
    creature "P62 Check9 Myriad" ManaCost.zero #[.scout] 2 2 with
    keywords := #[Keyword.myriad]
  }
  let pw62 : CardDef := { name := "P62 Check9 Walker", types := #[.planeswalker], loyalty := some 4 }
  let myrReplSpec62A : CustomTokenSpec := {
    name? := some "P62 Check9 Beast", types := #[.creature]
    power? := some (.const 3), toughness? := some (.const 3), abilities := #[]
  }
  let myrReplSpec62B : CustomTokenSpec := {
    name? := some "P62 Check9 Angel", types := #[.creature]
    power? := some (.const 4), toughness? := some (.const 4), abilities := #[]
  }
  let tokRepl62A : CardDef := {
    name := "P62 Check9 TokReplA", types := #[.enchantment]
    staticAbilities := #[.replacement none (.replaceTokens .you (.hasType .creature) (.custom myrReplSpec62A))]
  }
  let tokRepl62B : CardDef := {
    name := "P62 Check9 TokReplB", types := #[.enchantment]
    staticAbilities := #[.replacement none (.replaceTokens .you (.hasType .creature) (.custom myrReplSpec62B))]
  }
  let g4Base :=
    ((gMain.change (.addPlayer { id := p2, name := "Liliana" })).change
      (.addPlayer { id := p3, name := "Jace" }))
  let gMyr4Raw :=
    addPermanent (addPermanent (addPermanent (addPermanent g4Base myriad62 p0 p0) pw62 p2 p2)
      tokRepl62A p0 p0) tokRepl62B p0 p0
  let pwId62 := (gMyr4Raw.permanentsOf p2).find? (·.name == pw62.name) |>.get!.id
  let gMyr4 := gMyr4Raw.recordPutCounters pwId62 .loyalty 4 (some p2) (cause := some cause62)
  let myrId62 := (gMyr4.permanentsOf p0).find? (·.name == myriad62.name) |>.get!.id
  let gMyr4Atk := mustApply (gMyr4.beginStep .declareAttackers) p0 (.declareAttackers #[myrId62] (some p1))
  let gMyr4May := mustApply (mustApply (mustApply (mustApply gMyr4Atk p0 .pass) p1 .pass) p2 .pass) p3 .pass
  let gMyr4Done := Id.run do
    let mut g := gMyr4May
    for _ in [0:20] do
      if g.pending == .none then break
      match g.pending with
      | .resolutionChoice q (.chooseBool ..) => g := mustApply g q .accept
      | _ =>
        match Agent.choose g p0 with
        | some act => g := mustApply g p0 act
        | none => break
    return g
  let myr4Toks := (gMyr4Done.permanentsOf p0).filter (·.printed.isToken)
  let myr4EocIds := gMyr4Done.delayedTriggers.filterMap fun dt =>
    match dt.kind with | .endOfCombatExile oid => some oid | _ => none
  let myriad4AgentOk :=
    gMyr4Done.pending == .none &&
    myr4Toks.size >= 2 &&
    myr4Toks.all (fun t => myr4EocIds.contains t.id)
  let gyPlayAny62 : CardDef := {
    name := "P62 Check9 GyPlayAny", types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.play (.mayPlayFrom .you .graveyard .anyObject false))]
  }
  let impEmptyFb62 : CardDef := {
    creature "P62 Check9 ImpEmptyFb" (ManaCost.ofGeneric 5) #[.avatar] 4 4 with
    keywords := #[.impending 2 (CostSpec.ofGeneric 1), .flashback {}]
  }
  let gImpEfb0 := addPermanent (insertObject gMain impEmptyFb62 p0 (.graveyard p0)) gyPlayAny62 p0 p0
  let impEfbId := (gImpEfb0.player p0).graveyard.back!
  let gImpEfb1 := gImpEfb0.record (GameEvent.manaAdded gImpEfb0.turnNumber p0 #[{ mana := .colorless }])
  let advNoMc62 : CardDef := {
    creature "P62 Check9 AdvHost" (ManaCost.ofGeneric 5) #[.elf] 2 2 with
    subFaces := #[{
      kind := .adventure
      name := "P62 Check9 FreeAdv"
      manaCost := ManaCost.empty
      types := #[.instant]
      spellAbility := some { effect := Effect.gainLife 1 }
      staticAbilities := #[.costModifier none .thisSpell .alternativeFree]
    }]
  }
  let thaliaTax62 : CardDef := {
    name := "P62 Check9 Thalia", types := #[.enchantment]
    staticAbilities := #[.costModifier none (.spells .any .anyObject) (.increaseGeneric (.const 1))]
  }
  let gAdvFb0 :=
    addPermanent (addPermanent (insertObject gMain advNoMc62 p0 (.graveyard p0)) gyPlayAny62 p0 p0)
      thaliaTax62 p0 p0
  let advFbId := (gAdvFb0.player p0).graveyard.back!
  let gAdvFbNoMana := gAdvFb0.createEffect (ContinuousEffectSpec.flashbackUntilEot advFbId) (cause := some cause62)
  let gAdvFb1 := gAdvFbNoMana.record (GameEvent.manaAdded gAdvFbNoMana.turnNumber p0 #[{ mana := .colorless }])
  let demoGyImpAdvFbOk :=
    !hasGameStatePriorityAction gImpEfb0 p0 &&
    hasGameStatePriorityAction gImpEfb1 p0 &&
    gImpEfb1.canCastAndPayImpending p0 (gImpEfb1.object! impEfbId) &&
    (gImpEfb1.castSpell p0 impEfbId).isOk &&
    !hasGameStatePriorityAction gAdvFbNoMana p0 &&
    hasGameStatePriorityAction gAdvFb1 p0 &&
    gAdvFb1.canCastAdventure p0 (gAdvFb1.object! advFbId) &&
    (gAdvFb1.castSpell p0 advFbId (asAdventure := true)).isOk
  mustHoldCheck9c "p62_myriad4Agent" myriad4AgentOk &&
  mustHoldCheck9c "p62_demoGyImpendingAndAdvFb" demoGyImpAdvFbOk

end Check9cP62
