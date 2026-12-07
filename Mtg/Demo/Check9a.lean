import Mtg.Engine.Tests.Builders
import Mtg.Demo
import Mtg.Engine.Fixture

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests
open Mtg.Demo
open Mtg.Demo.Render

#guard
  match parseArgs [
      "--name", "Elspeth", "--deck", "white",
      "--name", "Jace", "--deck", "blue"] with
  | .ok opt => opt.players == elspethJace
  | _ => false


#guard
  match parseArgs ["--interactive", "--name", "Elspeth", "--deck", "W",
      "--name", "Chandra", "--deck", "r"] with
  | .ok opt =>
    opt.interactive &&
    opt.players[0]!.name == "Elspeth" && opt.players[0]!.deck == .welcome .white &&
    opt.players[1]!.name == "Chandra" && opt.players[1]!.deck == .welcome .red
  | _ => false


#guard
  match parseDeckList (hobbitRed.map (·.name)) with
  | .ok cards =>
    cards.size == 40 && cards.map (·.name) == hobbitRed.map (·.name)
  | .error _ => false


/- Phase 33 Item 4: `randomChoiceLines`, `parseAttackDest`, and `applyTap` read
layered `g.nameWithToken` and `g.isPlaneswalker` rather than printed fields. -/
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let pwDef : CardDef := { name := "Printed Walker", types := #[.planeswalker], loyalty := some 4 }
  let cloneCardDef : CardDef := { grizzlyBears with name := "Cloned Relic" }
  let cloneGroveDef : CardDef := { forest with name := "Cloned Grove" }
  let tokDef : CardDef := { grizzlyBears with name := "Printed Cub", isToken := true }
  let cloneTokDef : CardDef := { grizzlyBears with name := "Cloned Wolf" }
  let g0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent afterDraw grizzlyBears p1 p1) pwDef p1 p1)
        grizzlyBears p0 p0)
      forest p0 p0
  let (g0, tokObj) := g0.createOneToken p0 tokDef (cause := some (.gameRule .staticAbility))
  let p1BearId := (g0.permanentsOf p1).find? (·.name == grizzlyBears.name) |>.get!.id
  let p1PwId := (g0.permanentsOf p1).find? (·.name == "Printed Walker") |>.get!.id
  let p0BearId := (g0.permanentsOf p0).find? (·.name == grizzlyBears.name) |>.get!.id
  let p0ForestId := (g0.permanentsOf p0).find? (·.name == forest.name) |>.get!.id
  -- Apply Layer 1 copy names and Layer 4 type modifications:
  let g :=
    (((((g0.createEffect (.layered (.objects #[p1BearId]) (.types .add #[.planeswalker] #[] #[]) .indefinite)).createEffect
      (ContinuousEffectSpec.copy p1PwId cloneCardDef)).createEffect
      (ContinuousEffectSpec.onlyFoodArtifact p1PwId)).createEffect
      (ContinuousEffectSpec.copy p0BearId cloneCardDef)).createEffect
      (ContinuousEffectSpec.copy p0ForestId cloneGroveDef)).createEffect
      (ContinuousEffectSpec.copy tokObj.id cloneTokDef)
  -- 1. `randomChoiceLines` formats Layer 1 copy names (with `" (token)"` suffix for tokens):
  let choiceStr := randomChoiceLines g #[p0BearId, tokObj.id]
  let randomChoiceOk :=
    choiceStr == s!"  {p0BearId} Cloned Relic\n  {tokObj.id} Cloned Wolf (token)"
  -- 2. `parseAttackDest` accepts a creature granted `.planeswalker` in Layer 4, and rejects a
  --    printed planeswalker that lost `.planeswalker` in Layer 4 using its Layer 1 name:
  let attackGrantedPwOk :=
    match parseAttackDest g p0 s!"{p1BearId}" with
    | .ok (pid, oid) => pid == p1 && oid == some p1BearId
    | .error _ => false
  let attackLostPwOk :=
    match parseAttackDest g p0 s!"{p1PwId}" with
    | .error msg => msg == "Cloned Relic is not a planeswalker on the battlefield"
    | .ok _ => false
  -- 3. `applyTap` error messages use `g.nameWithToken`:
  let tapNoManaOk :=
    match applyTap g p0 [s!"{p0BearId}"] with
    | .error msg => msg == "Cloned Relic has no mana ability"
    | .ok _ => false
  let tapWrongColorOk :=
    match applyTap g p0 [s!"{p0ForestId}", "R"] with
    | .error msg => msg == s!"Cloned Grove cannot produce {ManaType.colored .red}"
    | .ok _ => false
  randomChoiceOk && attackGrantedPwOk && attackLostPwOk && tapNoManaOk && tapWrongColorOk


private def mustHoldCheck9 (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Check9 failed: {label}"


/- Phase 34 Item 4: `defaultTapMana`, `applySacrifice`, `applyDiscard`, `parseTarget`,
`hasGameStatePriorityAction`, `stackFaceExtras`, `exilePlayManaCost`, and `zoneLine`
use `g.baseCard` / `g.name` / `g.retainsPrintedAbilities` instead of `o.printed`. -/
namespace Check9aP34

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def gMain := emptyHand afterDraw p0

private def plainSorcery : CardDef := {
  name := "Plain Sorcery"
  manaCost := ManaCost.empty
  types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def gChooseAddPromptAndId : Game × ObjectId :=
  let gAdd0 :=
    addPermanent
      (insertObject (insertObject gMain forest p0 (.hand p0)) plainSorcery p0 (.hand p0))
      grizzlyBears p0 p0
  let handSpellId := (gAdd0.player p0).hand.back!
  let (gAddStack, stackSpellId) := gAdd0.move handSpellId .stack (some p0)
  let spellObj := gAddStack.object! stackSpellId
  let prop : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := stackSpellId
    original := spellObj
    originalSnapshot := gAddStack.snapshot spellObj
  }
  let g :=
    gAddStack.changes #[
      .pushStack { objectId := stackSpellId, controller := p0, targets := #[] },
      .proposedSpell (some prop),
      .pending (.chooseAdditionalCost p0) ]
  (g, stackSpellId)

-- 1. `defaultTapMana`: printed power-scaled any-color mana lost via Layer 6 `.abilities {} .all`
--    with a granted `{T}: Add {C}{C}` mana ability returns `.colorless` (not `.green`),
--    while a `grizzlyBears` copied in Layer 1 to `tapAnyPowerDef` uses the power-scaled branch:
#guard
  let tapAnyPowerDef : CardDef := {
    grizzlyBears with
    name := "Power Channeler"
    activatedAbilities := #[ActivatedAbility.manaAbility (.oneOf .anyColor (.objectStat .power .this))]
  }
  let gTap0 := addPermanent (addPermanent gMain tapAnyPowerDef p0 p0) grizzlyBears p0 p0
  let chanId := (gTap0.permanentsOf p0).find? (·.name == "Power Channeler") |>.get!.id
  let bearId := (gTap0.permanentsOf p0).find? (·.name == grizzlyBears.name) |>.get!.id
  let gTapLayered :=
    ((gTap0.createEffect (.layered (.objects #[chanId]) (.abilities {} .all) .indefinite)).createEffect
      (.permission (some p0) (.colorlessGrant chanId chanId) .indefinite)).createEffect
      (ContinuousEffectSpec.copy bearId tapAnyPowerDef)
  mustHoldCheck9 "defaultTapOk"
    (defaultTapMana gTapLayered p0 (gTapLayered.object! chanId) == some .colorless &&
     defaultTapMana gTapLayered p0 (gTapLayered.object! bearId) == some (.colored .green))

-- 2. `applySacrifice []` and `applyDiscard []` inspect `(g.baseCard spell)` on `chooseAdditionalCost`:
#guard
  let sacOrPayDef : CardDef := {
    name := "Sac Or Pay Copy"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1, additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.sacrificeArtifactOrCreatureOrPayGeneric 2)] }
  }
  let discOrPayDef : CardDef := {
    name := "Disc Or Pay Copy"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1, additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)] }
  }
  let (gChooseAddPrompt, stackSpellId) := gChooseAddPromptAndId
  let gSacCopied := gChooseAddPrompt.createEffect (ContinuousEffectSpec.copy stackSpellId sacOrPayDef)
  let gDiscCopied := gChooseAddPrompt.createEffect (ContinuousEffectSpec.copy stackSpellId discOrPayDef)
  mustHoldCheck9 "addCostDispatchOk"
    (!(applySacrifice gChooseAddPrompt p0 []).isOk &&
     (applySacrifice gSacCopied p0 []).isOk &&
     !(applyDiscard gChooseAddPrompt p0 []).isOk &&
     (applyDiscard gDiscCopied p0 []).isOk)

-- 3. `parseTarget` by card name matches Layer 1 `g.name o` rather than `o.name`, and
-- 4. `hasGameStatePriorityAction` reads `(g.baseCard o).manaCost` and `(g.baseCard o).adventure`:
#guard
  let boltDef : CardDef := { lightningBolt with manaCost := ManaCost.empty }
  let gTarg0 := insertObject (addPermanent gMain grizzlyBears p1 p1) boltDef p0 (.hand p0)
  let p1BearId := (gTarg0.permanentsOf p1)[0]!.id
  let boltHandId := (gTarg0.player p0).hand.back!
  let cloneTargetDef : CardDef := { grizzlyBears with name := "Cloned Target" }
  let gTargCopied := gTarg0.createEffect (ContinuousEffectSpec.copy p1BearId cloneTargetDef)
  let gTargPrompt := mustApply gTargCopied p0 (.cast boltHandId)
  let parseTargetOk :=
    (match parseTarget gTargPrompt p0 "cloned target" with
     | .ok t => t == Target.permanent p1BearId
     | .error _ => false) &&
    (match parseTarget gTargPrompt p0 "grizzly bears" with
     | .error msg => msg == targetUsage
     | .ok _ => false)
  let expensiveSpell : CardDef := {
    name := "Expensive Orb"
    manaCost := ManaCost.ofGeneric 5
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let freeSpellCopy : CardDef := {
    expensiveSpell with
    name := "Zero Orb"
    manaCost := ManaCost.empty
  }
  let advCopy : CardDef := {
    expensiveSpell with
    name := "Zero Adventure"
    subFaces := #[{
      kind := .adventure
      name := "Free Quest"
      manaCost := ManaCost.empty
      types := #[.instant]
      spellAbility := some { effect := Effect.gainLife 1 }
    }]
  }
  let gPrio0 := insertObject gMain expensiveSpell p0 (.hand p0)
  let expHandId := (gPrio0.player p0).hand.back!
  let gPrioFreeCast := gPrio0.createEffect (ContinuousEffectSpec.copy expHandId freeSpellCopy)
  let gPrioFreeAdv := gPrio0.createEffect (ContinuousEffectSpec.copy expHandId advCopy)
  let prioActionOk :=
    !hasGameStatePriorityAction gPrio0 p0 &&
    hasGameStatePriorityAction gPrioFreeCast p0 &&
    hasGameStatePriorityAction gPrioFreeAdv p0
  mustHoldCheck9 "parseTargetOk" parseTargetOk &&
  mustHoldCheck9 "prioActionOk" prioActionOk

-- 5. `stackFaceExtras`, `exilePlayManaCost`, and `zoneLine` use `g.baseCard o`:
#guard
  let copiedStackDef : CardDef := {
    plainSorcery with
    name := "Copied Stack Spell"
    keywords := #[Keyword.flying]
  }
  let (gChooseAddPrompt, stackSpellId) := gChooseAddPromptAndId
  let gStackCopied := gChooseAddPrompt.createEffect (ContinuousEffectSpec.copy stackSpellId copiedStackDef)
  let gUnlistedStack := gStackCopied.change (.removeStackEntry stackSpellId)
  let gExLand0 := insertObject gMain forest p1 .exile
  let exLandObj := (gExLand0.objects.filter (fun o => o.zone == .exile)).back!
  let gExLandPerm :=
    (gExLand0.createEffect (.playPermission exLandObj.id {
      player := p0
      whileExiled := true
      withoutManaCost := false } 0)).createEffect
      (ContinuousEffectSpec.copy exLandObj.id grayOgre)
  let gExLandFreePerm :=
    (gExLand0.createEffect (.playPermission exLandObj.id {
      player := p0
      whileExiled := true
      withoutManaCost := true } 0)).createEffect
      (ContinuousEffectSpec.copy exLandObj.id grayOgre)
  mustHoldCheck9 "5a.stackFaceExtras"
    (mentions (stackFaceExtras gStackCopied (gStackCopied.object! stackSpellId)) "flying") &&
  mustHoldCheck9 "5b.zoneLineStack"
    (mentions (zoneLine gStackCopied .stack stackSpellId) "flying") &&
  mustHoldCheck9 "5c.zoneLineUnlistedStack"
    (mentions (zoneLine gUnlistedStack .stack stackSpellId) "flying") &&
  mustHoldCheck9 "5d.zoneLineCommand"
    (mentions (zoneLine gUnlistedStack .command stackSpellId) "flying") &&
  mustHoldCheck9 "5e.exilePlayManaCost"
    (exilePlayManaCost gExLandPerm (gExLandPerm.object! exLandObj.id) == "{2}{R}") &&
  mustHoldCheck9 "5f.exilePlayManaCostFree"
    (exilePlayManaCost gExLandFreePerm (gExLandFreePerm.object! exLandObj.id) == "{0}")

end Check9aP34


/- Phase 46 Items 2 & 4: `Demo.Render` multi-grantee / `prepareSource` exile permissions and
`Demo` full `proposedManaSpend` + `tapPreservesPostManaCosts` on `uniquePayingSourceSet`. -/
namespace Check9aP46

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def gMain := emptyHand afterDraw p0

-- 1–2. Multi-grantee & stolen `prepareSource` exile permission rendering:
#guard
  let gMultiEx0 := insertObject gMain grayOgre p1 .exile
  let exId := (gMultiEx0.objects.filter (·.zone == .exile)).back!.id
  let gMultiEx :=
    ((gMultiEx0.createEffect
        (.permission (some p0) (.playFromExile exId { player := p0, withoutManaCost := true }) (.untilNextTurnOf p0))
        (cause := some (.gameRule .staticAbility))).createEffect
      (.permission (some p1) (.playFromExile exId { player := p1 }) .untilEndOfTurn)
      (cause := some (.gameRule .staticAbility)))
  let multiExObj := gMultiEx.object! exId
  let multiRenderOk :=
    exilePlayManaCost gMultiEx multiExObj == "{0}" &&
    mentions (exilePlayPermissionClause gMultiEx multiExObj) "may be played by Chandra without paying its mana cost" &&
    mentions (exilePlayPermissionClause gMultiEx multiExObj) "may be played by Nissa)"
  let prepDef : CardDef := {
    grizzlyBears with
    name := "P46 PrepScout"
    subFaces := #[{
      kind := .prepare
      name := "P46 ScoutCall"
      manaCost := ManaCost.empty
      types := #[.instant]
      spellAbility := some { effect := Effect.gainLife 1 }
    }]
  }
  let gPrep0 := addPermanent gMain prepDef p0 p0
  let prepObj := (gPrep0.permanentsOf p0).back!
  let gPrep1 := gPrep0.becomePrepared prepObj
  let prepCopyId := (gPrep1.objects.filter (·.zone == .exile)).back!.id
  let gPrepStolen :=
    gPrep1.createEffect (.layered (.objects #[prepObj.id]) (.control p1) .untilEndOfTurn)
  let stolenPrepRenderOk :=
    mentions (exilePlayPermissionClause gPrepStolen (gPrepStolen.object! prepCopyId)) "may be played by Nissa" &&
    !mentions (exilePlayPermissionClause gPrepStolen (gPrepStolen.object! prepCopyId)) "Chandra"
  mustHoldCheck9 "p46_multiRenderOk" multiRenderOk &&
  mustHoldCheck9 "p46_stolenPrepRenderOk" stolenPrepRenderOk

-- 3. `Demo` `canPayProposed`, `defaultTapMana`, `hasGameStatePriorityAction`, and `hasUniqueManaPayment`
--    with `.subtypeSpellOrSource .goblin` and post-mana `.crew 2` preservation:
#guard
  let gobShrineDef : CardDef := {
    name := "P46 GobShrine"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf]
      effect := Effect.addAnyColorSpendOnlySubtype "Goblin"
    }]
  }
  let gobAbDef : CardDef := {
    ragingGoblin with
    name := "P46 GobMage"
    activatedAbilities := #[{ cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1)], effect := Effect.gainLife 1 }]
  }
  let gGobDemo0 := addPermanent (addPermanent gMain gobShrineDef p0 p0) gobAbDef p0 p0
  let shrineObj := (gGobDemo0.permanentsOf p0).find? (·.name == "P46 GobShrine") |>.get!
  let gobMageId := (gGobDemo0.permanentsOf p0).find? (·.name == "P46 GobMage") |>.get!.id
  let gGobPool :=
    match gGobDemo0.activateManaAbility p0 shrineObj.id 0 #[.colored .red] with
    | .ok g => g
    | .error e => panic! e
  let gGobPoolProp := mustApply gGobPool p0 (.activate gobMageId 0)
  let gGobProp := mustApply gGobDemo0 p0 (.activate gobMageId 0)
  let dork22 : CardDef := {
    grizzlyBears with
    name := "P46 CrewDork"
    activatedAbilities := #[ActivatedAbility.manaAbility (.oneOf (.explicit #[.colored .green]) (.const 1))]
  }
  let crewVeh : CardDef := {
    name := "P46 Skiff"
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    activatedAbilities := #[{ cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 1 }]
  }
  let gUniqueCrew0 := addPermanent (addPermanent (addPermanent gMain crewVeh p0 p0) dork22 p0 p0) forest p0 p0
  let skiffId := (gUniqueCrew0.permanentsOf p0).find? (·.name == "P46 Skiff") |>.get!.id
  let forestId := (gUniqueCrew0.permanentsOf p0).find? (·.name == forest.name) |>.get!.id
  let gUniqueCrewProp := mustApply gUniqueCrew0 p0 (.activate skiffId 0)
  let demoAllowancesAndCrewOk :=
    hasGameStatePriorityAction gGobPool p0 &&
    canPayProposed gGobPoolProp p0 gGobPoolProp.proposedSpell.get! &&
    defaultTapMana gGobProp p0 (gGobProp.object! shrineObj.id) == some (.colored .white) &&
    hasUniqueManaPayment gUniqueCrewProp &&
    (let prop := gUniqueCrewProp.proposedSpell.get!
     let spend := gUniqueCrewProp.proposedManaSpend prop
     match uniquePayingSourceSet gUniqueCrewProp (gUniqueCrewProp.player p0).manaPool prop.cost
       (gUniqueCrewProp.manaSourcesForProposed p0 prop) spend (some (p0, prop)) with
     | some #[src] => src.1.id == forestId
     | _ => false)
  mustHoldCheck9 "p46_demoAllowancesAndCrewOk" demoAllowancesAndCrewOk

end Check9aP46


/- Phase 47 Items 2 & 4: `Demo.hasGameStatePriorityAction` exile permissions & `canActivate`
(`idx? := some idx` + `activationManaCost`), `uniquePayingSourceSetLarge` `!subOk rest`, and
`hasUniqueManaPayment` Convoke / Improvise guard. -/
namespace Check9aP47

private def p0 : PlayerId := ⟨0⟩
private def gMain := emptyHand afterDraw p0

-- 1. `hasGameStatePriorityAction` exile permissions (`withoutManaCost`, `payLifeEqualManaValue`, `fromAdventure`):
#guard
  let sorc3Def : CardDef := {
    name := "P47 Sorc3"
    manaCost := ManaCost.ofGeneric 3
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let adv3Def : CardDef := {
    grizzlyBears with
    name := "P47 AdvKnight"
    manaCost := ManaCost.ofGeneric 3
    subFaces := #[{
      kind := .adventure
      name := "P47 AdvQuest"
      manaCost := ManaCost.zero
      types := #[.instant]
      spellAbility := some { effect := Effect.gainLife 1 }
    }]
  }
  let gEx0 := insertObject gMain sorc3Def p0 .exile
  let exSorcId := (gEx0.objects.filter (·.zone == .exile)).back!.id
  let gExPaidNoMana :=
    gEx0.createEffect (.permission (some p0) (.playFromExile exSorcId { player := p0 }) .untilEndOfTurn)
  let gExFree :=
    gEx0.createEffect (.permission (some p0) (.playFromExile exSorcId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
  let gExPayLifeOk :=
    gEx0.createEffect (.permission (some p0) (.playFromExile exSorcId { player := p0, payLifeEqualManaValue := true }) .untilEndOfTurn)
  let gExPayLifeLow := gExPayLifeOk.loseLife p0 18
  let gExAdv0 := insertObject gMain adv3Def p0 .exile
  let exAdvId := (gExAdv0.objects.filter (·.zone == .exile)).back!.id
  let gExFromAdv :=
    gExAdv0.createEffect (.permission (some p0) (.playFromExile exAdvId { player := p0, fromAdventure := true }) .untilEndOfTurn)
  let gExCleanAdv :=
    gExAdv0.createEffect (.permission (some p0) (.playFromExile exAdvId { player := p0 }) .untilEndOfTurn)
  mustHoldCheck9 "p47_demoExilePrioOk"
    (!hasGameStatePriorityAction gExPaidNoMana p0 &&
     hasGameStatePriorityAction gExFree p0 &&
     hasGameStatePriorityAction gExPayLifeOk p0 &&
     !hasGameStatePriorityAction gExPayLifeLow p0 &&
     !hasGameStatePriorityAction gExFromAdv p0 &&
     hasGameStatePriorityAction gExCleanAdv p0)

-- 2. `hasGameStatePriorityAction` `canActivate` (`(idx? := some idx)` & `activationManaCost`):
#guard
  let onceAb : ActivatedAbility := {
    cost := CostSpec.empty
    turnLimit? := some 1
    effect := Effect.gainLife 1
  }
  let twinOnceDef : CardDef := {
    name := "P47 TwinShrine"
    types := #[.artifact]
    activatedAbilities := #[onceAb, onceAb]
  }
  let gTwin0 := addPermanent gMain twinOnceDef p0 p0
  let twinId := (gTwin0.permanentsOf p0).back!.id
  let gTwinUsed0 := mustApply gTwin0 p0 (.activate twinId 0)
  let gTwinUsedBoth := mustApply gTwinUsed0 p0 (.activate twinId 1)
  let legCreatureDef : CardDef := {
    grizzlyBears with
    name := "P47 LegendHero"
    supertypes := #[.legendary]
  }
  let discRelicDef : CardDef := {
    name := "P47 LegendRelic"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)]
      costReductions := #[ActivationCostReduction.ifControlLegendary 2]
      effect := Effect.gainLife 1
    }]
  }
  let gMainOneMana := gMain.addMana p0 (.colored .green) 1
  let gRelicNoLeg := addPermanent gMainOneMana discRelicDef p0 p0
  let gRelicWithLeg := addPermanent gRelicNoLeg legCreatureDef p0 p0
  mustHoldCheck9 "p47_demoCanActivateOk"
    (hasGameStatePriorityAction gTwinUsed0 p0 &&
     !hasGameStatePriorityAction gTwinUsedBoth p0 &&
     !hasGameStatePriorityAction gRelicNoLeg p0 &&
     hasGameStatePriorityAction gRelicWithLeg p0)

-- 3–4. `uniquePayingSourceSetLarge` (>20 sources) & `hasUniqueManaPayment` Convoke/Improvise guard:
#guard
  let urBoilerDef : CardDef := {
    name := "P47 Boilerworks"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .blue, .const 1), (.colored .red, .const 1)])]
  }
  let gLarge0 :=
    Id.run do
      let mut g := addPermanent gMain urBoilerDef p0 p0
      for _ in [0:20] do
        g := addPermanent g forest p0 p0
      return g
  let boilerId := (gLarge0.permanentsOf p0).find? (·.name == urBoilerDef.name) |>.get!.id
  let largeSrcs := gLarge0.manaSources p0
  let urCost : ManaCost := { symbols := #[.colored .blue, .colored .red] }
  let largeGenericNotUnique :=
    largeSrcs.size == 21 &&
    (uniquePayingSourceSetLarge gLarge0 ManaPool.empty (ManaCost.ofGeneric 2) largeSrcs).isNone
  let largeUrUnique :=
    match uniquePayingSourceSetLarge gLarge0 ManaPool.empty urCost largeSrcs with
    | some #[src] => src.1.id == boilerId
    | _ => false
  let convokeSpellDef : CardDef := {
    name := "P47 ConvokeChant"
    manaCost := ManaCost.ofGenericAndColor 1 .green
    types := #[.sorcery]
    keywords := #[Keyword.convoke]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let improviseSpellDef : CardDef := {
    name := "P47 ImproviseBolt"
    manaCost := ManaCost.ofGenericAndColor 1 .blue
    types := #[.sorcery]
    keywords := #[.simple .improvise]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let inertArtDef : CardDef := { name := "P47 InertCog", types := #[.artifact] }
  let gConv0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent gMain forest p0 p0) forest p0 p0) grizzlyBears p0 p0)
      convokeSpellDef p0 (.hand p0)
  let gConvProp := mustApply gConv0 p0 (.cast (gConv0.player p0).hand.back!)
  let convBearId := (gConv0.permanentsOf p0).find? (·.name == grizzlyBears.name) |>.get!.id
  let (gConvNoCreature, _) := gConvProp.move convBearId .exile none
  let gImp0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent gMain island p0 p0) forest p0 p0) inertArtDef p0 p0)
      improviseSpellDef p0 (.hand p0)
  let gImpProp := mustApply gImp0 p0 (.cast (gImp0.player p0).hand.back!)
  let impCogId := (gImp0.permanentsOf p0).find? (·.name == inertArtDef.name) |>.get!.id
  let (gImpNoArtifact, _) := gImpProp.move impCogId .exile none
  mustHoldCheck9 "p47_largeGenericNotUnique" largeGenericNotUnique &&
  mustHoldCheck9 "p47_largeUrUnique" largeUrUnique &&
  mustHoldCheck9 "p47_demoConvImpOk"
    (!hasUniqueManaPayment gConvProp &&
     hasUniqueManaPayment gConvNoCreature &&
     !hasUniqueManaPayment gImpProp &&
     hasUniqueManaPayment gImpNoArtifact)

end Check9aP47
