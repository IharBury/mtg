import Mtg.Engine.Tests.Builders
import Mtg.Demo.Cli
import Mtg.Engine.Fixture
import Mtg.Demo.Shortcuts
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Agent
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Demo.DeckList
import Mtg.Demo.WelcomeDecks

/-! ## Consolidated from `Check9a.lean` -/

section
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
  let battleDef : CardDef := {
    name := "Test Siege"
    types := #[.battle]
    subtypes := #[.siege]
    defense := some 4
  }
  let g0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent afterDraw grizzlyBears p1 p1) pwDef p1 p1)
          grizzlyBears p0 p0)
        forest p0 p0)
      battleDef p1 p1
  let (g0, tokObj) := g0.createOneToken p0 tokDef (cause := some (.gameRule .staticAbility))
  let p1BearId := (g0.permanentsOf p1).find? (·.name == grizzlyBears.name) |>.get!.id
  let p1PwId := (g0.permanentsOf p1).find? (·.name == "Printed Walker") |>.get!.id
  let p1BattleId := (g0.permanentsOf p1).find? (·.name == "Test Siege") |>.get!.id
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
  -- 2. `parseAttackDest` accepts a creature granted `.planeswalker` in Layer 4, accepts a Battle,
  --    and rejects a printed planeswalker that lost `.planeswalker` in Layer 4 using its Layer 1 name:
  let attackGrantedPwOk :=
    match parseAttackDest g p0 s!"{p1BearId}" with
    | .ok (pid, oid) => pid == p1 && oid == some p1BearId
    | .error _ => false
  let attackBattleOk :=
    match parseAttackDest g p0 s!"{p1BattleId}" with
    | .ok (pid, oid) => pid == p1 && oid == some p1BattleId
    | .error _ => false
  let attackLostPwOk :=
    match parseAttackDest g p0 s!"{p1PwId}" with
    | .error msg => msg == "Cloned Relic is not a planeswalker or battle on the battlefield"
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
  randomChoiceOk && attackGrantedPwOk && attackBattleOk && attackLostPwOk &&
    tapNoManaOk && tapWrongColorOk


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
end

/-! ## Consolidated from `Check9b.lean` -/

section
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
        body := .create (.tokens .you (.const 1) (.predefined .treasure #[])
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
end

/-! ## Consolidated from `Check9c.lean` -/

section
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
end

/-! ## Consolidated from `Check9d.lean` -/

section
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

private def mustHoldCheck9d (label : String) (ok : Bool) : Bool :=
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
  mustHoldCheck9d "p48_demoNullPrioOk"
    (!hasGameStatePriorityAction gNullUnpayableLifeNoMana p0 &&
     hasGameStatePriorityAction gNullUnpayableLifeGreen p0 &&
     hasGameStatePriorityAction gNullFromAdvGreen p0) &&
  mustHoldCheck9d "p48_demoNonPlainOk"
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
  mustHoldCheck9d "p48_largePostManaSubsetOk" largePostManaSubsetOk &&
  mustHoldCheck9d "p48_demoComboAutopayOk" demoComboAutopayOk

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
  mustHoldCheck9d "p49_demoMorphSplitOk"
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
  mustHoldCheck9d "p49_demoComboPayOk" demoComboPayOk &&
  mustHoldCheck9d "p49_demoFilterManaOk" demoFilterManaOk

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
  mustHoldCheck9d "p50_demoImpendingPrioOk" demoImpendingPrioOk &&
  mustHoldCheck9d "p50_demoUniqueManaSacOk" demoUniqueManaSacOk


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
  mustHoldCheck9d "p51_demoRiderFloatAndSingleOk"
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
  mustHoldCheck9d "p51_demoRiderSupersetOk"
    (!hasUniqueManaPayment gSupProp &&
     supLargeAllSrcs.size == 22 &&
     (uniquePayingSourceSetLarge gSupLargeProp ManaPool.empty supLargeP.cost
       supLargeAllSrcs (gSupLargeProp.proposedManaSpend supLargeP) (some (p0, supLargeP))).isNone) &&
  mustHoldCheck9d "p51_demoComboLeftoverOk"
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
  mustHoldCheck9d "p51_demoPostManaTeamBeholdSneakOk"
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
  mustHoldCheck9d "p51_demoPostManaAltarZemoOk"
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
  mustHoldCheck9d "p5_hasteCreNotUnique" (!hasUniqueManaPayment gHasteCreProp) &&
  mustHoldCheck9d "p5_hasteInstUnique" (hasUniqueManaPayment gHasteInstProp) &&
  mustHoldCheck9d "p5_ctrBothNotUnique" (!hasUniqueManaPayment gCtrBothProp) &&
  mustHoldCheck9d "p5_ctrOnlyUnique" (hasUniqueManaPayment gCtrOnlyProp) &&
  mustHoldCheck9d "p5_ctrInstUnique" (hasUniqueManaPayment gCtrInstProp)
end

/-! ## Consolidated from `DeckTests.lean` -/

section
/-!
# Compile-time deck-list and Welcome Deck tests (`Mtg.Demo.DeckTests`)

Relocates the `#guard` assertions formerly inline in `Mtg/Demo/DeckList.lean`
and `Mtg/Demo/WelcomeDecks.lean` so the `mtg-demo` executable elaborates with
zero `#guard`s.
-/

namespace Mtg.Demo

open Mtg.Engine

/-! ### Deck list parsing (`DeckList.lean`) -/

#guard
  match parseDeckCountPrefix "4 Lightning Bolt" with
  | some (4, "Lightning Bolt") => true
  | _ => false

#guard
  match parseDeckCountPrefix "4x Mountain" with
  | some (4, "Mountain") => true
  | _ => false

#guard
  match parseDeckCountPrefix "16X Forest" with
  | some (16, "Forest") => true
  | _ => false

#guard parseDeckCountPrefix "Lightning Bolt" == none
#guard parseDeckCountPrefix "4" == none
#guard parseDeckCountPrefix "4x" == none

#guard deckListEntry? "" == none
#guard deckListEntry? "  " == none
#guard deckListEntry? "# comment" == none
#guard deckListEntry? "Deck" == none
#guard deckListEntry? "Sideboard" == none
#guard deckListEntry? "Lightning Bolt" == some (1, "Lightning Bolt")
#guard deckListEntry? "2 Shock" == some (2, "Shock")

-- Test lookup, syntax, headers, errors, and sideboards against a small local card slice
-- so compile-time `#guard`s do not initialize full `supportedCatalogCards` in bytecode
-- (full-catalog `supportedCard?` and `hobbitRed` deck-list checks run natively in `OracleRoundtrip.lean`).
private def sampleDeckCatalog : Array CardDef := #[
  Catalog.lightningBolt,
  Catalog.mountain,
  Catalog.shock,
  Catalog.giantGrowth,
  Catalog.forest
]

#guard
  (findCardIn? sampleDeckCatalog "Lightning Bolt").isSome &&
    (findCardIn? sampleDeckCatalog "lightning bolt").isSome &&
    (findCardIn? sampleDeckCatalog "Mountain").isSome &&
    (findCardIn? sampleDeckCatalog "Black Lotus").isNone &&
    (findCardIn? sampleDeckCatalog "Treasure").isNone &&
    (match parseDeckListIn sampleDeckCatalog #["4 Lightning Bolt", "20 Mountain"] with
      | .ok cards =>
        cards.size == 24 &&
          cards[0]!.name == "Lightning Bolt" &&
          cards[4]!.name == "Mountain"
      | .error _ => false) &&
    (match parseDeckListIn sampleDeckCatalog #["# comment", "", "Shock"] with
      | .ok cards => cards.size == 1 && cards[0]!.name == "Shock"
      | .error _ => false) &&
    (match parseDeckListIn sampleDeckCatalog #["1x Giant Growth"] with
      | .ok cards => cards.size == 1 && cards[0]!.name == "Giant Growth"
      | .error _ => false) &&
    (match parseDeckListIn sampleDeckCatalog #["black lotus"] with
      | .error msg => msg == "line 1: unsupported card: black lotus"
      | .ok _ => false) &&
    (match parseDeckListIn sampleDeckCatalog #["# only comments"] with
      | .error msg => msg == "Deck list is empty"
      | .ok _ => false) &&
    (match parseDeckListIn sampleDeckCatalog #["0 Mountain"] with
      | .error msg => msg == "line 1: count must be at least 1"
      | .ok _ => false) &&
    (match parseDeckListIn sampleDeckCatalog #["Deck", "2 Lightning Bolt", "Sideboard", "1 Shock"] with
      | .ok cards =>
        cards.size == 2 && cards.all (fun c => c.name == "Lightning Bolt")
      | .error _ => false) &&
    (match parseDeckListWithSideboardIn sampleDeckCatalog #["Deck", "2 Lightning Bolt", "Sideboard", "1 Shock"] with
      | .ok (_, side) => side.size == 1 && side.all (fun c => c.name == "Shock")
      | .error _ => false) &&
    (match parseDeckListIn sampleDeckCatalog #["40 Forest"] with
      | .ok cards => cards.size == 40 && cards.all (fun c => c.name == "Forest")
      | .error _ => false)

/-! ### Hobbit Welcome Decks (`WelcomeDecks.lean`) -/

#guard hobbitWhite.size == 40
#guard hobbitBlue.size == 40
#guard hobbitBlack.size == 40
#guard hobbitRed.size == 40
#guard hobbitGreen.size == 40
#guard isLegalDeck .limited hobbitWhite
#guard isLegalDeck .limited hobbitBlue
#guard isLegalDeck .limited hobbitBlack
#guard isLegalDeck .limited hobbitRed
#guard isLegalDeck .limited hobbitGreen
#guard !isLegalDeck .constructed hobbitRed
#guard Color.all.all (fun c => (hobbitDeck c).size == 40 && isLegalDeck .limited (hobbitDeck c))
#guard (hobbitDeck .white).any (fun c => c.name == "Bofur, Reliable Guardian")
#guard (hobbitDeck .blue).any (fun c => c.name == "Bilbo Baggins, Burglar")
#guard (hobbitDeck .black).any (fun c => c.name == "Bilbo's Deadly Slice")
#guard (hobbitDeck .black).any (fun c => c.name == "Gollum, Silent Slinker")
#guard (hobbitDeck .red).any (fun c => c.name == "Smaug, the Great Calamity")
#guard (hobbitDeck .green).any (fun c => c.name == "Elvish Archdruid")

/-! ### Built-in Standard decks (`Mtg/Demo/StandardDecks.lean`) & CLI IDs -/

private def sortedCardCounts (cards : Array CardDef) : Array (String × Nat) :=
  (countNames cards).toArray.qsort (fun a b => a.1 < b.1)

#guard StandardDeck.all.all fun s =>
  s.deck.size == 60 &&
  s.sideboard.size == 15 &&
  isLegalDeck .constructed s.deck &&
  isLegalDeck .limited s.deck &&
  isLegalDeck .constructed (s.deck ++ s.sideboard) &&
  s.deck.all (·.modellingError?.isNone) &&
  s.sideboard.all (·.modellingError?.isNone)

#guard sortedCardCounts (azoriusMomoDeck ++ azoriusMomoSideboard) ==
  sortedCardCounts (azoriusMomoVs4cControlDeck ++ azoriusMomoVs4cControlSideboard)

#guard sortedCardCounts (fourColorControlDeck ++ fourColorControlSideboard) ==
  sortedCardCounts (fourColorControlVsAzoriusMomoDeck ++ fourColorControlVsAzoriusMomoSideboard)

#guard
  StandardDeck.all.all fun s =>
    (match parseStandardDeck s.id with | .ok d => d == s | .error _ => false) &&
    (match parseStandardDeck (s.id.map Char.toUpper) with | .ok d => d == s | .error _ => false) &&
    (match parseDemoDeck s.id with | .ok d => d == .standard s | .error _ => false) &&
    (match parseDemoDeck (s.id.map Char.toUpper) with | .ok d => d == .standard s | .error _ => false) &&
    (usage.splitOn s.id).length > 1

#guard
  match parseArgs [
      "--constructed",
      "--name", "Momo", "--deck", "azorius-momo",
      "--name", "Control", "--deck", "4c-control"] with
  | .ok opt =>
    opt.constructed &&
    opt.players == #[
      { name := "Momo", deck := .standard .azoriusMomo },
      { name := "Control", deck := .standard .fourColorControl }
    ] &&
    deckAssignmentLine opt.players[0]! == "Momo uses the Azorius Momo deck (azorius-momo)." &&
    deckAssignmentLine opt.players[1]! == "Control uses the 4c Control deck (4c-control)."
  | _ => false

#guard
  match parseArgs [
      "--constructed",
      "--name", "Momo", "--deck", "azorius-momo-vs-4c-control",
      "--name", "Control", "--deck", "4c-control-vs-azorius-momo"] with
  | .ok opt =>
    opt.constructed &&
    opt.players == #[
      { name := "Momo", deck := .standard .azoriusMomoVs4cControl },
      { name := "Control", deck := .standard .fourColorControlVsAzoriusMomo }
    ] &&
    deckAssignmentLine opt.players[0]! ==
      "Momo uses the Azorius Momo (vs. 4c Control) deck (azorius-momo-vs-4c-control)." &&
    deckAssignmentLine opt.players[1]! ==
      "Control uses the 4c Control (vs. Azorius Momo) deck (4c-control-vs-azorius-momo)."
  | _ => false

#guard
  let g1Seats := seatsFromPlayers #[
    { name := "Momo", deck := .standard .azoriusMomo },
    { name := "Control", deck := .standard .fourColorControl }
  ]
  let sbSeats := seatsFromPlayers #[
    { name := "Momo", deck := .standard .azoriusMomoVs4cControl },
    { name := "Control", deck := .standard .fourColorControlVsAzoriusMomo }
  ]
  let g1Ok := match Start.start { seats := g1Seats, format := .constructed, seed := 42, startingPlayer := some 0 } with
    | .ok g => g.players.size == 2 && (g.player ⟨0⟩).library.size == 53 && (g.player ⟨1⟩).library.size == 53
    | .error _ => false
  let sbOk := match Start.start { seats := sbSeats, format := .constructed, seed := 42, startingPlayer := some 0 } with
    | .ok g => g.players.size == 2 && (g.player ⟨0⟩).library.size == 53 && (g.player ⟨1⟩).library.size == 53
    | .error _ => false
  g1Ok && sbOk

/-! ### Matchup strategy scoping, engine helpers, and strategic decisions -/

-- Exact activation scope: activates iff two seats pit an Azorius Momo deck against
-- a 4c Control deck (either seat order, G1 or post-SB, arbitrary player names, or
-- exact 60-card file decks), and never activates for mirrors, Welcome Decks, other
-- decks, modified file decks, or 3+ player games.
#guard
  let mkPlayers (d0 d1 : DemoDeck) : Array DemoPlayer := #[
    { name := "Alice", deck := d0 },
    { name := "Bob", deck := d1 }
  ]
  let checkPair (d0 d1 : DemoDeck) (want : Option (PlayerId × PlayerId)) : Bool :=
    let ps := mkPlayers d0 d1
    azoriusMomoVs4cControlSeats? ps (seatsFromPlayers ps) == want
  let fileMatchOk : Bool :=
    let ps := mkPlayers (.file "momo.txt") (.file "ctrl.txt")
    let seats : Array Seat := #[
      { name := "Alice", deck := azoriusMomoDeck },
      { name := "Bob", deck := fourColorControlDeck }
    ]
    let revPs := mkPlayers (.file "ctrl.txt") (.file "momo.txt")
    let revSeats : Array Seat := #[
      { name := "Alice", deck := fourColorControlVsAzoriusMomoDeck },
      { name := "Bob", deck := azoriusMomoVs4cControlDeck }
    ]
    let modifiedSeats : Array Seat := #[
      { name := "Alice", deck := azoriusMomoDeck.pop },
      { name := "Bob", deck := fourColorControlDeck }
    ]
    azoriusMomoVs4cControlSeats? ps seats == some (⟨0⟩, ⟨1⟩) &&
    azoriusMomoVs4cControlSeats? revPs revSeats == some (⟨1⟩, ⟨0⟩) &&
    azoriusMomoVs4cControlSeats? ps modifiedSeats == none
  let threePlayerNone : Bool :=
    let ps : Array DemoPlayer := #[
      { name := "Alice", deck := .standard .azoriusMomo },
      { name := "Bob", deck := .standard .fourColorControl },
      { name := "Carol", deck := .welcome .red }
    ]
    azoriusMomoVs4cControlSeats? ps (seatsFromPlayers ps) == none
  checkPair (.standard .azoriusMomo) (.standard .fourColorControl) (some (⟨0⟩, ⟨1⟩)) &&
  checkPair (.standard .fourColorControl) (.standard .azoriusMomo) (some (⟨1⟩, ⟨0⟩)) &&
  checkPair (.standard .azoriusMomoVs4cControl) (.standard .fourColorControlVsAzoriusMomo) (some (⟨0⟩, ⟨1⟩)) &&
  checkPair (.standard .fourColorControlVsAzoriusMomo) (.standard .azoriusMomoVs4cControl) (some (⟨1⟩, ⟨0⟩)) &&
  checkPair (.standard .azoriusMomo) (.standard .fourColorControlVsAzoriusMomo) (some (⟨0⟩, ⟨1⟩)) &&
  checkPair (.standard .fourColorControl) (.standard .azoriusMomoVs4cControl) (some (⟨1⟩, ⟨0⟩)) &&
  checkPair (.welcome .red) (.welcome .green) none &&
  checkPair (.standard .azoriusMomo) (.standard .azoriusMomo) none &&
  checkPair (.standard .azoriusMomo) (.standard .azoriusMomoVs4cControl) none &&
  checkPair (.standard .fourColorControl) (.standard .fourColorControl) none &&
  checkPair (.standard .fourColorControl) (.standard .fourColorControlVsAzoriusMomo) none &&
  checkPair (.standard .azoriusMomo) (.welcome .red) none &&
  checkPair (.standard .fourColorControl) (.welcome .blue) none &&
  fileMatchOk && threePlayerNone

-- Engine `Agent.Strategy` helpers: fallback on `none` or illegal actions, plus
-- card-agnostic detection of pay-life (`Great Hall of the Biblioplex`),
-- tap-another-creature (`Springleaf Drum`, disabled by `Clarion Conqueror`), and
-- instant/sorcery multi-mana (`Tablet of Discovery`) abilities.
#guard
  let p0 : PlayerId := ⟨0⟩
  let g0 := Mtg.Engine.Tests.afterDraw
  let illegalStrat : Agent.Strategy := { choose := fun _ _ => some (.cast ⟨999999⟩) }
  let declineStrat : Agent.Strategy := { choose := fun _ _ => none }
  let fallbackOk :=
    (match Agent.stepWithAction illegalStrat g0, Agent.step g0 with
     | .ok (_, g1), .ok g2 => g1 == g2
     | _, _ => false) &&
    (match Agent.stepWithAction declineStrat g0, Agent.step g0 with
     | .ok (_, g1), .ok g2 => g1 == g2
     | _, _ => false)
  let gBase := Mtg.Engine.Tests.emptyHand g0 p0
  let gHall := Mtg.Engine.Tests.addPermanent gBase Catalog.greatHallOfTheBiblioplex p0 p0
  let hallInstOk :=
    !(Agent.untappedPayLifeManaAbilities gHall p0 (Agent.manaSpendForSpellKind true)).isEmpty &&
    (Agent.untappedPayLifeManaAbilities gHall p0 (Agent.manaSpendForSpellKind false)).isEmpty
  let gDrumNoCr := Mtg.Engine.Tests.addPermanent gBase Catalog.springleafDrum p0 p0
  let gDrumWithCr := Mtg.Engine.Tests.addPermanent gDrumNoCr Catalog.momoFriendlyFlier p0 p0
  let gDrumLocked := Mtg.Engine.Tests.addPermanent gDrumWithCr Catalog.clarionConqueror p0 p0
  let drumOk :=
    (Agent.untappedTapPickManaAbilities gDrumNoCr p0 (Agent.manaSpendForSpellKind false)).isEmpty &&
    !(Agent.untappedTapPickManaAbilities gDrumWithCr p0 (Agent.manaSpendForSpellKind false)).isEmpty &&
    (Agent.untappedTapPickManaAbilities gDrumLocked p0 (Agent.manaSpendForSpellKind false)).isEmpty
  let gTab := Mtg.Engine.Tests.addPermanent gBase Catalog.tabletOfDiscovery p0 p0
  let tabOk :=
    Agent.estimatedOpenMana gTab p0 true == 2 &&
    Agent.estimatedOpenMana gTab p0 false == 1
  fallbackOk && hallInstOk && drumOk && tabOk

-- Strategic decision checks: London mulligan keep/mulligan criteria, Control T1
-- shockland life conservation, Consult kicker, Practiced Offense mode choice,
-- Mistrise Village / Cori Mountain Monastery / Great Hall non-mana land abilities,
-- Tablet of Discovery graveyard land & spell play permissions, Game 1 Seam Rip
-- cast, and Control firing Ancestral Recall in response to opponent targeting Emeritus.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gEmpty := Mtg.Engine.Tests.emptyHand Mtg.Engine.Tests.afterDraw p0
  let addHand (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
    cards.foldl (fun acc c => Mtg.Engine.Tests.insertObject acc c p (.hand p)) g
  let addPerms (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
    cards.foldl (fun acc c => Mtg.Engine.Tests.addPermanent acc c p p) g
  -- Azorius Momo: mulligan 0-land hand, keep 3-land + Momo + Riddler hand.
  let gMomo0 := addHand gEmpty p0 #[
    Catalog.momoFriendlyFlier, Catalog.quantumRiddler, Catalog.daydream,
    Catalog.sageOfTheSkies, Catalog.steamcoreScholar, Catalog.practicedOffense, Catalog.erode]
  let gMomoGood := addHand gEmpty p0 #[
    Catalog.plains, Catalog.hallowedFountain, Catalog.floodfarmVerge,
    Catalog.momoFriendlyFlier, Catalog.quantumRiddler, Catalog.daydream, Catalog.sageOfTheSkies]
  let momoMullOk := !shouldKeepAzoriusMomo gMomo0 p0 && shouldKeepAzoriusMomo gMomoGood p0
  -- 4c Control: mulligan 1-land hand, keep 4-land + Fire Magic + Day of Judgment hand.
  let gCtrl1 := addHand gEmpty p0 #[
    Catalog.steamVents, Catalog.fireMagic, Catalog.dayOfJudgment, Catalog.stockUp,
    Catalog.jeskaiRevelation, Catalog.togetherAsOne, Catalog.noMoreLies]
  let gCtrlGood := addHand gEmpty p0 #[
    Catalog.steamVents, Catalog.sacredFoundry, Catalog.hallowedFountain, Catalog.shatteredSanctum,
    Catalog.fireMagic, Catalog.dayOfJudgment, Catalog.stockUp]
  let ctrlMullOk := !shouldKeepFourColorControl gCtrl1 p0 && shouldKeepFourColorControl gCtrlGood p0
  -- 4c Control T1 shockland: enter tapped on empty board, pay 2 life with opp creature + Fire Magic.
  let gShockEmpty := addHand gEmpty p0 #[Catalog.steamVents, Catalog.stockUp]
  let gShockPlay := Mtg.Engine.mustApply gShockEmpty p0 (.playLand (gShockEmpty.player p0).hand[0]!)
  let shockTappedOk :=
    match chooseFourColorControlAction gShockPlay p0 with
    | some (.chooseReplacement rid) => rid.kind == .entersTappedDeclinePayLife
    | _ => false
  let gShockFire :=
    Mtg.Engine.Tests.addPermanent (addHand gEmpty p0 #[Catalog.steamVents, Catalog.fireMagic])
      Catalog.momoFriendlyFlier p1 p1
  let gShockFirePlay := Mtg.Engine.mustApply gShockFire p0 (.playLand (gShockFire.player p0).hand[0]!)
  let shockPayOk :=
    match chooseFourColorControlAction gShockFirePlay p0 with
    | some (.chooseReplacement rid) =>
      match rid.kind with | .entersUntappedPayLife _ => true | _ => false
    | _ => false
  -- 4c Control kicks Consult the Star Charts at 4 mana (including Great Hall pay-life)
  -- and declines kicker at 2 mana.
  let gConsultBase := addHand gEmpty p0 #[Catalog.consultTheStarCharts]
  let consultId := (gConsultBase.player p0).hand[0]!
  let gConsult2 := addPerms gConsultBase p0 #[Catalog.island, Catalog.plains]
  let gConsult2Prop := Mtg.Engine.mustApply gConsult2 p0 (.cast consultId)
  let gConsult4 := addPerms gConsult2 p0 #[Catalog.island, Catalog.greatHallOfTheBiblioplex]
  let gConsult4Prop := Mtg.Engine.mustApply gConsult4 p0 (.cast consultId)
  let consultKickerOk :=
    (match chooseFourColorControlAction gConsult2Prop p0 with
     | some (.announceKicker false) => true
     | _ => false) &&
    (match chooseFourColorControlAction gConsult4Prop p0 with
     | some (.announceKicker true) => true
     | _ => false)
  -- Azorius Momo Practiced Offense mode choice (via real Practiced Offense resolution):
  -- Double Strike (0) at high life, Lifelink (1) at <= 6 life.
  let practicedOffensePromptAt (life : Int) : Game :=
    let g0 :=
      addPerms (addHand (gEmpty.setLifeTotal p0 life) p0 #[Catalog.practicedOffense]) p0
        #[Catalog.plains, Catalog.plains, Catalog.plains, Catalog.momoFriendlyFlier]
    let poId := (g0.player p0).hand[0]!
    let momoId := ((g0.permanentsOf p0).find? (·.printed.name == "Momo, Friendly Flier")).get!.id
    let g1 := Mtg.Engine.mustApply g0 p0 (.cast poId)
    let g2 := Mtg.Engine.mustApply g1 p0 (.target (.player p0))
    let g3 := Mtg.Engine.mustApply g2 p0 (.target (.permanent momoId))
    let lands := (g3.permanentsOf p0).filter g3.isLand
    let g4 :=
      (List.range 3).foldl (fun acc i =>
        Mtg.Engine.mustApply acc p0 (.tapForMana (lands[i]!).id (.colored .white))) g3
    let g5 := Mtg.Engine.mustApply g4 p0 .pay
    Mtg.Engine.passBoth g5
  let gPoHigh := practicedOffensePromptAt 20
  let gPoLow := practicedOffensePromptAt 5
  let practicedOffenseModeOk :=
    (match chooseAzoriusMomoAction gPoHigh p0 with
     | some (.chooseMode 0) => true
     | _ => false) &&
    (match chooseAzoriusMomoAction gPoLow p0 with
     | some (.chooseMode 1) => true
     | _ => false)
  -- 4c Control Mistrise Village activation (ability index 1) before Day of Judgment
  -- when opponent holds open blue mana.
  let gMistrise :=
    addPerms (addPerms (addHand gEmpty p0 #[Catalog.dayOfJudgment]) p0
      #[Catalog.mistriseVillage, Catalog.island, Catalog.plains, Catalog.plains, Catalog.mountain, Catalog.mountain])
      p1 #[Catalog.island, Catalog.momoFriendlyFlier, Catalog.sageOfTheSkies]
  let mvId := ((gMistrise.permanentsOf p0).find? (·.printed.name == "Mistrise Village")).get!.id
  let mistriseOk :=
    match chooseFourColorControlAction gMistrise p0 with
    | some (.activate oid idx) => oid == mvId && idx == 1
    | _ => false
  -- 4c Control Cori Mountain Monastery impulse (index 1) and Great Hall animation (index 2)
  -- on opponent's end step.
  let gOppEndBase := Mtg.Engine.Tests.emptyHand (Mtg.Engine.skipTo Mtg.Engine.Tests.afterDraw Step.end 40) p1
  let gOppEnd := Mtg.Engine.mustApply gOppEndBase p0 .pass -- p1 (Control) has priority on p0's end step
  let gCori := addPerms gOppEnd p1
    #[Catalog.coriMountainMonastery, Catalog.mountain, Catalog.mountain, Catalog.island, Catalog.plains, Catalog.plains]
  let coriId := ((gCori.permanentsOf p1).find? (·.printed.name == "Cori Mountain Monastery")).get!.id
  let coriOk :=
    match chooseFourColorControlAction gCori p1 with
    | some (.activate oid idx) => oid == coriId && idx == 1
    | _ => false
  let gHallAnim := addPerms gOppEnd p1
    #[Catalog.greatHallOfTheBiblioplex, Catalog.island, Catalog.plains, Catalog.mountain, Catalog.mountain, Catalog.plains]
  let hallId := ((gHallAnim.permanentsOf p1).find? (·.printed.name == "Great Hall of the Biblioplex")).get!.id
  let hallAnimOk :=
    match chooseFourColorControlAction gHallAnim p1 with
    | some (.activate oid idx) => oid == hallId && idx == 2
    | _ => false
  -- Tablet of Discovery graveyard play permissions (via real Tablet resolution):
  -- plays milled land from graveyard (preferring it over a hand land), casts
  -- milled Stock Up, casts milled Inevitable Defeat before hand Stock Up when
  -- opponent controls a nonland permanent, and skips milled Defeat (casting
  -- hand Stock Up instead) when opponent controls no nonland permanents.
  let resolveTabletWithTop (topCard : CardDef) (extraHand : Array CardDef)
      (extraPerms : Array CardDef := #[]) (oppPerms : Array CardDef := #[]) : Game × ObjectId :=
    let g0 :=
      addPerms
        (addPerms (addHand gEmpty p0 (#[Catalog.tabletOfDiscovery] ++ extraHand)) p0
          (#[Catalog.mountain, Catalog.mountain, Catalog.mountain, Catalog.island, Catalog.plains] ++ extraPerms))
        p1 oppPerms
    let g1 := Mtg.Engine.Tests.insertObject g0 topCard p0 (.library p0)
    let tabId := (g1.player p0).hand[0]!
    let g2 := Mtg.Engine.mustApply g1 p0 (.cast tabId)
    let g3 := Mtg.Engine.mustApply g2 p0 (.tapForMana ((g2.permanentsOf p0)[0]!).id (.colored .red))
    let g4 := Mtg.Engine.mustApply g3 p0 (.tapForMana ((g3.permanentsOf p0)[1]!).id (.colored .red))
    let g5 := Mtg.Engine.mustApply g4 p0 (.tapForMana ((g4.permanentsOf p0)[2]!).id (.colored .red))
    let g6 := Mtg.Engine.mustApply g5 p0 .pay
    -- Resolve Tablet spell, then resolve its ETB mill-and-play trigger.
    let g7 := Mtg.Engine.passBoth (Mtg.Engine.passBoth g6)
    (g7, (g7.player p0).graveyard.back!)
  let (gTabLand, milledLandId) := resolveTabletWithTop Catalog.mountain #[Catalog.plains]
  let tabletLandOk :=
    match chooseFourColorControlAction gTabLand p0 with
    | some (.playLand oid) => oid == milledLandId
    | _ => false
  let (gTabSpell, milledSpellId) := resolveTabletWithTop Catalog.stockUp #[]
  let tabletSpellOk :=
    match chooseFourColorControlAction gTabSpell p0 with
    | some (.cast oid) => oid == milledSpellId
    | _ => false
  let (gTabDefeatVsStockUp, milledDefeatId) :=
    resolveTabletWithTop Catalog.inevitableDefeat #[Catalog.stockUp]
      #[Catalog.gloomlakeVerge] #[Catalog.quantumRiddler]
  let tabletDefeatBeforeStockUpOk :=
    match chooseFourColorControlAction gTabDefeatVsStockUp p0 with
    | some (.cast oid) => oid == milledDefeatId
    | _ => false
  let (gTabDefeatNoOpp, _) :=
    resolveTabletWithTop Catalog.inevitableDefeat #[Catalog.stockUp]
      #[Catalog.gloomlakeVerge] #[]
  let stockUpHandId := (gTabDefeatNoOpp.player p0).hand[0]!
  let tabletDefeatNoOppSkipsSelfOk :=
    match chooseFourColorControlAction gTabDefeatNoOpp p0 with
    | some (.cast oid) => oid == stockUpHandId
    | _ => false
  -- Game 1 Azorius Momo casts Seam Rip against an opposing MV <= 2 nonland permanent.
  let gSeamRip :=
    addPerms (addPerms (addHand gEmpty p0 #[Catalog.seamRip]) p0 #[Catalog.plains, Catalog.plains])
      p1 #[Catalog.momoFriendlyFlier]
  let seamRipId := (gSeamRip.player p0).hand[0]!
  let seamRipOk :=
    match chooseAzoriusMomoAction gSeamRip p0 with
    | some (.cast oid) => oid == seamRipId
    | _ => false
  -- 4c Control fires prepared Ancestral Recall in response when opponent targets Emeritus of Ideation
  -- (after Ward {2} resolves and Erode is on top of the stack).
  let gEmCast0 :=
    addPerms (addHand (Mtg.Engine.Tests.emptyHand gEmpty p1) p0 #[Catalog.emeritusOfIdeation]) p0
      #[Catalog.island, Catalog.island, Catalog.island, Catalog.island, Catalog.island, Catalog.island]
  let emCardId := (gEmCast0.player p0).hand[0]!
  let gEmCast1 := Mtg.Engine.mustApply gEmCast0 p0 (.cast emCardId)
  let gEmCast2 :=
    (List.range 5).foldl (fun acc i =>
      Mtg.Engine.mustApply acc p0 (.tapForMana ((acc.permanentsOf p0)[i]!).id (.colored .blue))) gEmCast1
  let gEmOnBoard := Mtg.Engine.passBoth (Mtg.Engine.mustApply gEmCast2 p0 .pay)
  let emId := ((gEmOnBoard.permanentsOf p0).find? (·.printed.name == "Emeritus of Ideation")).get!.id
  let arId := ((gEmOnBoard.exiledPlayable p0).find? (·.printed.name == "Ancestral Recall")).get!.id
  -- Pass to p1's priority (p0 still has 1 untapped Island + exiled Ancestral Recall),
  -- have p1 cast Erode targeting p0's Emeritus and pay Ward {2}, then check p0's response!
  let gEmSetup :=
    addPerms (addHand gEmOnBoard p1 #[Catalog.erode]) p1 #[Catalog.plains, Catalog.plains, Catalog.plains]
  let gP1Prio := Mtg.Engine.mustApply gEmSetup p0 .pass
  let erodeId := (gP1Prio.player p1).hand[0]!
  let gEr1 := Mtg.Engine.mustApply gP1Prio p1 (.cast erodeId)
  let gEr2 := Mtg.Engine.mustApply gEr1 p1 (.target (.permanent emId))
  let gEr3 := Mtg.Engine.mustApply gEr2 p1 (.tapForMana ((gEr2.permanentsOf p1)[0]!).id (.colored .white))
  let gEr4 := Mtg.Engine.mustApply gEr3 p1 .pay
  -- Ward {2} is on top of Erode: resolve Ward by having p1 pay {2}, leaving Erode on top of stack.
  let gWardPrompt := Mtg.Engine.passBoth gEr4
  let gWard1 := Mtg.Engine.mustApply gWardPrompt p1 (.tapForMana ((gWardPrompt.permanentsOf p1)[1]!).id (.colored .white))
  let gWard2 := Mtg.Engine.mustApply gWard1 p1 (.tapForMana ((gWard1.permanentsOf p1)[2]!).id (.colored .white))
  let gWardPaid := Mtg.Engine.mustApply gWard2 p1 .payGeneric
  let gErResp := if gWardPaid.actor == some p0 then gWardPaid else Mtg.Engine.mustApply gWardPaid p1 .pass
  let emeritusRespOk :=
    match chooseFourColorControlAction gErResp p0 with
    | some (.cast oid) => oid == arId
    | _ => false
  momoMullOk && ctrlMullOk && shockTappedOk && shockPayOk && consultKickerOk &&
    practicedOffenseModeOk && mistriseOk && coriOk && hallAnimOk &&
    tabletLandOk && tabletSpellOk && tabletDefeatBeforeStockUpOk &&
    tabletDefeatNoOppSkipsSelfOk && seamRipOk && emeritusRespOk

-- Upgraded 4c Control post-SB engine helpers & strategy checks:
-- color counts, exact post-activation Mistrise lookahead, source-preserving mana
-- tapping (including spend-restriction safety), hand-aware Multiversal Passage
-- and land sequencing, shockland life conservation on unlocked spells, Practiced
-- Offense stack counterplay (exiling hand-cast with No More Lies, double No More
-- Lies tax, instant removal response), Warped Starfield Shepherd No More Lies skip,
-- opponent-upkeep Jace removal & Inevitable Defeat Jace priority, Jeskai Revelation
-- lethal burn & Thor opponent-only damage targeting, combat lethal-to-player
-- planeswalker override + defensive 5/5 flying wall hold-back, and low-life lone-
-- attacker Day of Judgment.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gEmpty := Mtg.Engine.Tests.emptyHand (Mtg.Engine.Tests.emptyHand Mtg.Engine.Tests.afterDraw p0) p1
  let addHand (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
    cards.foldl (fun acc c => Mtg.Engine.Tests.insertObject acc c p (.hand p)) g
  let addPerms (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
    cards.foldl (fun acc c => Mtg.Engine.Tests.addPermanent acc c p p) g
  -- 1. `countLandManaColor` (includes tapped lands & Verge activation) vs `countOpenManaColor`.
  let gColBase := addPerms gEmpty p0 #[Catalog.steamVents, Catalog.gloomlakeVerge]
  let svId := ((gColBase.permanentsOf p0).find? (·.printed.name == "Steam Vents")).get!.id
  let gColTapped := Mtg.Engine.Tests.setTapped gColBase svId true
  let colorCountsOk :=
    Agent.countLandManaColor gColTapped p0 (.colored .blue) == 2 &&
    Agent.countLandManaColor gColTapped p0 (.colored .black) == 1 &&
    Agent.countOpenManaColor gColTapped p0 (.colored .blue) == 1 &&
    Agent.countOpenManaColor gColTapped p0 (.colored .black) == 1
  -- 2. `canPaySpellAfterActivation`: Mistrise Village before Emeritus of Ideation
  --    rejected when spending {U} leaves only 1 blue, accepted with an extra Island.
  let gMvTight :=
    addPerms (addHand gEmpty p0 #[Catalog.emeritusOfIdeation]) p0
      #[Catalog.mistriseVillage, Catalog.island, Catalog.island, Catalog.plains, Catalog.plains, Catalog.plains]
  let mvTight := ((gMvTight.permanentsOf p0).find? (·.printed.name == "Mistrise Village")).get!
  let emTight := gMvTight.findObject? ((gMvTight.player p0).hand[0]!) |>.get!
  let gMvLoose := Mtg.Engine.Tests.addPermanent gMvTight Catalog.island p0 p0
  let mvLoose := ((gMvLoose.permanentsOf p0).find? (·.printed.name == "Mistrise Village")).get!
  let emLoose := gMvLoose.findObject? ((gMvLoose.player p0).hand[0]!) |>.get!
  let mistriseLookaheadOk :=
    !Agent.canPaySpellAfterActivation gMvTight p0 mvTight 1 emTight &&
    Agent.canPaySpellAfterActivation gMvLoose p0 mvLoose 1 emLoose
  -- 3. `chooseManaPaymentWithExtras` preserveSource + spend-restriction safety:
  --    casting Emeritus preserves Great Hall and skips an instant/sorcery-only
  --    mana source placed earlier in battlefield order.
  let instOnlyRockDef : CardDef := {
    name := "Test InstOnlyRock"
    types := #[.artifact]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.fixedOne (.colored .blue))
        (restriction := some (.onlyForSpells (.or (.hasType .instant) (.hasType .sorcery))))
    ]
  }
  let gPresBase :=
    addPerms (addHand gEmpty p0 #[Catalog.emeritusOfIdeation]) p0
      #[instOnlyRockDef, Catalog.greatHallOfTheBiblioplex,
        Catalog.island, Catalog.island, Catalog.plains, Catalog.plains, Catalog.plains]
  let gPresProp := Mtg.Engine.mustApply gPresBase p0 (.cast (gPresBase.player p0).hand[0]!)
  let presAct := Agent.chooseManaPaymentWithExtras gPresProp p0
    (preserveSource := fun o => o.printed.name == "Great Hall of the Biblioplex")
  let preserveManaOk :=
    match presAct with
    | some (.tapForMana oid _) =>
      match gPresProp.findObject? oid with
      | some src =>
        src.printed.name != "Great Hall of the Biblioplex" &&
        src.printed.name != "Test InstOnlyRock"
      | none => false
    | _ => false
  -- 4. Shockland life conservation at 6 lands: when Emeritus is already castable
  --    entering tapped, Control declines paying 2 life; at 4 lands needing untapped
  --    white for Day of Judgment, Control pays 2 life.
  let gShock6 :=
    addPerms (addHand gEmpty p0 #[Catalog.hallowedFountain, Catalog.emeritusOfIdeation]) p0
      #[Catalog.island, Catalog.island, Catalog.plains, Catalog.plains, Catalog.mountain, Catalog.mountain]
  let gShock6Play := Mtg.Engine.mustApply gShock6 p0 (.playLand (gShock6.player p0).hand[0]!)
  let shockSaveLifeOk :=
    match chooseFourColorControlAction gShock6Play p0 with
    | some (.chooseReplacement rid) => rid.kind == .entersTappedDeclinePayLife
    | _ => false
  let gShock4 :=
    addPerms (addPerms (addHand gEmpty p0 #[Catalog.hallowedFountain, Catalog.dayOfJudgment]) p0
      #[Catalog.island, Catalog.plains, Catalog.mountain])
      p1 #[Catalog.momoFriendlyFlier, Catalog.sageOfTheSkies]
  let gShock4Play := Mtg.Engine.mustApply gShock4 p0 (.playLand (gShock4.player p0).hand[0]!)
  let shockUnlockDojOk :=
    match chooseFourColorControlAction gShock4Play p0 with
    | some (.chooseReplacement rid) =>
      match rid.kind with | .entersUntappedPayLife _ => true | _ => false
    | _ => false
  -- 5. Hand-aware land choice & Multiversal Passage basic-type selection:
  --    picks Godless Shrine over Steam Vents when holding Inevitable Defeat with no black,
  --    and Multiversal Passage picks Plains when holding Steam Vents + Day of Judgment.
  let gLandPick :=
    addPerms (addHand gEmpty p0 #[Catalog.steamVents, Catalog.godlessShrine, Catalog.inevitableDefeat]) p0
      #[Catalog.island, Catalog.mountain, Catalog.plains]
  let gsId := (gLandPick.player p0).hand[1]!
  let landPickOk :=
    match chooseFourColorControlAction gLandPick p0 with
    | some (.playLand oid) => oid == gsId
    | _ => false
  let gMulti :=
    addPerms (addHand gEmpty p0 #[Catalog.multiversalPassage, Catalog.steamVents, Catalog.dayOfJudgment]) p0
      #[Catalog.island, Catalog.plains]
  let gMultiPlay := Mtg.Engine.mustApply gMulti p0 (.playLand (gMulti.player p0).hand[0]!)
  let multiPassageOk :=
    match chooseFourColorControlAction gMultiPlay p0 with
    | some (.chooseReplacement rid) => rid.kind == .asEntersChooseBasicLandType .plains
    | _ => false
  -- 6. Practiced Offense stack counterplay:
  --    (a) hand-cast Practiced Offense with oppOm < 3 prefers No More Lies over Negate,
  --    (b) with no counterspell, responds with Inevitable Defeat,
  --    (c) with oppOm = 4 and TWO castable No More Lies, taxes with No More Lies.
  let putPracticedOffenseOnStack (oppExtraLands : Array CardDef) (ctrlHand : Array CardDef)
      (ctrlLands : Array CardDef) : Game :=
    let g0 :=
      addPerms (addHand (addPerms (addHand gEmpty p0 #[Catalog.practicedOffense]) p0
        (#[Catalog.plains, Catalog.plains, Catalog.plains, Catalog.momoFriendlyFlier] ++ oppExtraLands))
        p1 ctrlHand) p1 ctrlLands
    let poId := (g0.player p0).hand[0]!
    let momoId := ((g0.permanentsOf p0).find? (·.printed.name == "Momo, Friendly Flier")).get!.id
    let g1 := Mtg.Engine.mustApply g0 p0 (.cast poId)
    let g2 := Mtg.Engine.mustApply g1 p0 (.target (.player p0))
    let g3 := Mtg.Engine.mustApply g2 p0 (.target (.permanent momoId))
    let lands := (g3.permanentsOf p0).filter g3.isLand
    let g4 := (List.range 3).foldl (fun acc i =>
      Mtg.Engine.mustApply acc p0 (.tapForMana (lands[i]!).id (.colored .white))) g3
    let g5 := Mtg.Engine.mustApply g4 p0 .pay
    Mtg.Engine.mustApply g5 p0 .pass
  let gPoNml := putPracticedOffenseOnStack #[] #[Catalog.negate, Catalog.noMoreLies]
    #[Catalog.island, Catalog.plains]
  let nmlId1 := (gPoNml.player p1).hand[1]!
  let poPreferNmlOk :=
    match chooseFourColorControlAction gPoNml p1 with
    | some (.cast oid) => oid == nmlId1
    | _ => false
  let gPoDefeat := putPracticedOffenseOnStack #[] #[Catalog.inevitableDefeat]
    #[Catalog.mountain, Catalog.plains, Catalog.godlessShrine, Catalog.island]
  let defId1 := (gPoDefeat.player p1).hand[0]!
  let poDefeatRespOk :=
    match chooseFourColorControlAction gPoDefeat p1 with
    | some (.cast oid) => oid == defId1
    | _ => false
  let gPoDoubleNml := putPracticedOffenseOnStack
    #[Catalog.plains, Catalog.plains, Catalog.plains, Catalog.plains]
    #[Catalog.noMoreLies, Catalog.noMoreLies]
    #[Catalog.island, Catalog.plains, Catalog.island, Catalog.plains]
  let nmlIds := (gPoDoubleNml.player p1).hand
  let poDoubleNmlOk :=
    match chooseFourColorControlAction gPoDoubleNml p1 with
    | some (.cast oid) => nmlIds.contains oid
    | _ => false
  -- 7. Skip No More Lies on Warped Starfield Shepherd (`isWarpedSpell`).
  let gWarp0 :=
    addPerms (addHand (addPerms (addHand gEmpty p0 #[Catalog.starfieldShepherd]) p0
      #[Catalog.plains, Catalog.plains]) p1 #[Catalog.noMoreLies]) p1 #[Catalog.island, Catalog.plains]
  let gWarp1 := Mtg.Engine.mustApply gWarp0 p0 (.cast (gWarp0.player p0).hand[0]!)
  let gWarp2 := Mtg.Engine.mustApply gWarp1 p0 (.announceAlternativeCast true) -- Warp {1}{W}
  let wLands := (gWarp2.permanentsOf p0).filter gWarp2.isLand
  let gWarp3 := Mtg.Engine.mustApply (Mtg.Engine.mustApply gWarp2 p0
    (.tapForMana (wLands[0]!).id (.colored .white))) p0 (.tapForMana (wLands[1]!).id (.colored .white))
  let gWarpStack := Mtg.Engine.mustApply (Mtg.Engine.mustApply gWarp3 p0 .pay) p0 .pass
  let skipWarpedShepherdOk :=
    (match Agent.topStackEntry? gWarpStack with
     | some (_, so) => Agent.isWarpedSpell gWarpStack so
     | none => false) &&
    (match chooseFourColorControlAction gWarpStack p1 with
     | some .pass => true
     | _ => false)
  -- 8. Opponent's upkeep: cast Inevitable Defeat on Jace before Momo gets main-phase priority,
  --    and prioritize Jace over Quantum Riddler when targeting Inevitable Defeat.
  let gUpkeepBase := Mtg.Engine.Tests.emptyHand (Mtg.Engine.Tests.emptyHand
    (Mtg.Engine.skipTo Mtg.Engine.Tests.afterDraw .upkeep 60) p0) p1
  let upOpp := gUpkeepBase.activePlayer
  let upCtrl := gUpkeepBase.opponent upOpp
  let gUpkeepJace0 :=
    addPerms (addPerms (addHand gUpkeepBase upCtrl #[Catalog.inevitableDefeat]) upCtrl
      #[Catalog.mountain, Catalog.plains, Catalog.godlessShrine, Catalog.island]) upOpp
      #[Catalog.theTheoristJaceBeleren, Catalog.quantumRiddler]
  let gUpkeepJace := Mtg.Engine.mustApply gUpkeepJace0 upOpp .pass
  let upkeepDefId := (gUpkeepJace.player upCtrl).hand[0]!
  let jaceId := ((gUpkeepJace.permanentsOf upOpp).find? (·.printed.name == "The Theorist, Jace Beleren")).get!.id
  let upkeepCastOk :=
    match chooseFourColorControlAction gUpkeepJace upCtrl with
    | some (.cast oid) => oid == upkeepDefId
    | _ => false
  let gDefTarget := Mtg.Engine.mustApply gUpkeepJace upCtrl (.cast upkeepDefId)
  let defeatTargetsJaceOk :=
    match chooseFourColorControlAction gDefTarget upCtrl with
    | some (.target (.permanent oid)) => oid == jaceId
    | _ => false
  -- 9. Jeskai Revelation Target 2 burns opponent for lethal at <= 4 life instead of
  --    targeting an opposing creature.
  let gJr0 :=
    addPerms (addPerms (addHand (gEmpty.setLifeTotal p1 4) p0 #[Catalog.jeskaiRevelation]) p0
      #[Catalog.island, Catalog.mountain, Catalog.plains, Catalog.island, Catalog.island, Catalog.island, Catalog.island])
      p1 #[Catalog.momoFriendlyFlier, Catalog.sageOfTheSkies]
  let gJr1 := Mtg.Engine.mustApply gJr0 p0 (.cast (gJr0.player p0).hand[0]!)
  let sageId := ((gJr1.permanentsOf p1).find? (·.printed.name == "Sage of the Skies")).get!.id
  let gJrT2 := Mtg.Engine.mustApply gJr1 p0 (.target (.permanent sageId))
  let jrLethalFaceOk :=
    match chooseFourColorControlAction gJrT2 p0 with
    | some (.target (.player pid)) => pid == p1
    | _ => false
  -- 9b. Thor, God of Thunder live triggers ("Thor, God of Thunder's ability"):
  --     (a) noncreature-spell damage trigger targets opposing creature (never own Emeritus/Thor),
  --         falls back to opponent (never own creatures) when opponent has no creatures, and
  --         burns opponent directly at <= 8 life;
  --     (b) ETB graveyard trigger picks Jeskai Revelation over Twinned Vision.
  let mkThorCastTrigger (oppLife : Int) (oppBoard : Array CardDef) : Game :=
    let g0 :=
      addPerms (addPerms (addHand (gEmpty.setLifeTotal p1 oppLife) p0 #[Catalog.consultTheStarCharts]) p0
        #[Catalog.thorGodOfThunder, Catalog.emeritusOfIdeation, Catalog.island, Catalog.island]) p1 oppBoard
    let g1 := Mtg.Engine.mustApply g0 p0 (.cast (g0.player p0).hand[0]!)
    let g2 := Mtg.Engine.mustApply g1 p0 (.announceKicker false)
    let islands := (g2.permanentsOf p0).filter (·.printed.name == "Island")
    let g3 := Mtg.Engine.mustApply (Mtg.Engine.mustApply g2 p0
      (.tapForMana (islands[0]!).id (.colored .blue))) p0
      (.tapForMana (islands[1]!).id (.colored .blue))
    Mtg.Engine.mustApply g3 p0 .pay
  let gThorOppCr := mkThorCastTrigger 20 #[Catalog.momoFriendlyFlier]
  let thorMomoId := ((gThorOppCr.permanentsOf p1).find? (·.printed.name == "Momo, Friendly Flier")).get!.id
  let thorHitsOppCreatureOk :=
    match chooseFourColorControlAction gThorOppCr p0 with
    | some (.target (.permanent oid)) => oid == thorMomoId
    | _ => false
  let gThorEmptyOpp := mkThorCastTrigger 20 #[]
  let thorNeverHitsOwnOk :=
    match chooseFourColorControlAction gThorEmptyOpp p0 with
    | some (.target (.player pid)) => pid == p1
    | _ => false
  let gThorLowLife := mkThorCastTrigger 6 #[Catalog.momoFriendlyFlier]
  let thorBurnsLowLifeOk :=
    match chooseFourColorControlAction gThorLowLife p0 with
    | some (.target (.player pid)) => pid == p1
    | _ => false
  let gThorEtb0 :=
    Mtg.Engine.Tests.insertObject
      (Mtg.Engine.Tests.insertObject
        (addPerms (addHand gEmpty p0 #[Catalog.thorGodOfThunder]) p0
          #[Catalog.mountain, Catalog.mountain, Catalog.mountain, Catalog.mountain, Catalog.mountain])
        Catalog.twinnedVision p0 (.graveyard p0))
      Catalog.jeskaiRevelation p0 (.graveyard p0)
  let jrGyId := (gThorEtb0.player p0).graveyard.back!
  let gThorEtb1 := Mtg.Engine.mustApply gThorEtb0 p0 (.cast (gThorEtb0.player p0).hand[0]!)
  let thorMtns := (gThorEtb1.permanentsOf p0).filter gThorEtb1.isLand
  let gThorEtb2 := (List.range 5).foldl (fun acc i =>
    Mtg.Engine.mustApply acc p0 (.tapForMana (thorMtns[i]!).id (.colored .red))) gThorEtb1
  let gThorEtbTrig := Mtg.Engine.passBoth (Mtg.Engine.mustApply gThorEtb2 p0 .pay)
  let thorEtbPicksJeskaiOk :=
    match chooseFourColorControlAction gThorEtbTrig p0 with
    | some (.target (.card oid)) => oid == jrGyId
    | _ => false
  -- 10. Combat: (a) lethal-to-player override attacks opponent instead of Jace,
  --     (b) lone untapped 5/5 flying Emeritus holds back on defense against flying pressure
  --     when life is threatened, (c) Day of Judgment fires at low life vs lone lethal attacker.
  let gWithEm := addPerms gEmpty p0 #[Catalog.emeritusOfIdeation]
  let gAtkPrompt := Mtg.Engine.skipToPending gWithEm .declareAttackers 40
  let gLethalPw := addPerms (gAtkPrompt.setLifeTotal p1 5) p1 #[Catalog.theTheoristJaceBeleren]
  let emLethalId := ((gLethalPw.permanentsOf p0).find? (·.printed.name == "Emeritus of Ideation")).get!.id
  let lethalOverridesPwOk :=
    match Agent.chooseCombatAttackers gLethalPw p0 (attackPlaneswalker := true) with
    | some (.declareAttackers ids _ _ pws _) => ids == #[emLethalId] && pws.isEmpty
    | _ => false
  let gWall := addPerms (gAtkPrompt.setLifeTotal p0 8) p1 #[Catalog.sageOfTheSkies, Catalog.starfieldShepherd]
  let holdBackWallOk :=
    match chooseFourColorControlAction gWall p0 with
    | some (.declareAttackers ids _ _ _ _) => ids.isEmpty
    | _ => false
  let gLowLifeDoj :=
    addPerms (addPerms (addHand (gEmpty.setLifeTotal p0 3) p0 #[Catalog.dayOfJudgment]) p0
      #[Catalog.plains, Catalog.plains, Catalog.island, Catalog.mountain]) p1 #[Catalog.starfieldShepherd]
  let lowDojId := (gLowLifeDoj.player p0).hand[0]!
  let lowLifeDojOk :=
    match chooseFourColorControlAction gLowLifeDoj p0 with
    | some (.cast oid) => oid == lowDojId
    | _ => false
  let checks : Array (String × Bool) := #[
    ("colorCountsOk", colorCountsOk),
    ("mistriseLookaheadOk", mistriseLookaheadOk),
    ("preserveManaOk", preserveManaOk),
    ("shockSaveLifeOk", shockSaveLifeOk),
    ("shockUnlockDojOk", shockUnlockDojOk),
    ("landPickOk", landPickOk),
    ("multiPassageOk", multiPassageOk),
    ("poPreferNmlOk", poPreferNmlOk),
    ("poDefeatRespOk", poDefeatRespOk),
    ("poDoubleNmlOk", poDoubleNmlOk),
    ("skipWarpedShepherdOk", skipWarpedShepherdOk),
    ("upkeepCastOk", upkeepCastOk),
    ("defeatTargetsJaceOk", defeatTargetsJaceOk),
    ("jrLethalFaceOk", jrLethalFaceOk),
    ("thorHitsOppCreatureOk", thorHitsOppCreatureOk),
    ("thorNeverHitsOwnOk", thorNeverHitsOwnOk),
    ("thorBurnsLowLifeOk", thorBurnsLowLifeOk),
    ("thorEtbPicksJeskaiOk", thorEtbPicksJeskaiOk),
    ("lethalOverridesPwOk", lethalOverridesPwOk),
    ("holdBackWallOk", holdBackWallOk),
    ("lowLifeDojOk", lowLifeDojOk)
  ]
  (checks.filter (!·.2)).map (·.1) == #[]

-- Upgraded Azorius Momo post-SB engine helpers & strategy checks:
-- `stackObjectSourceName`, Layer-6 `targetWardManaValue`, `isStackObjectTargetedBy`,
-- `chooseCombatAttackers` double-strike blocker math & go-wide guaranteed flying lethal
-- (respecting opposing lifelink), Mistrise/uncounterable counterspell skipping,
-- Spell Pierce open-mana tax discipline, contextual countering (Sear on Jace,
-- skipping 1-dmg Fire Magic on lone 1/1 Momo, Spider-Sense countering live Thor
-- trigger, refusing to Web-sling hardcast Riddler on unkicked Consult), Ward-aware
-- Jace -2 (never bouncing Tablet, saving -2 for lethal vs Emeritus), Erode fizzling
-- Inevitable Defeat ahead of Emeritus, Ward-aware Wondrous Wasp beginning-of-combat
-- flash, blue-preserving mana tapping, shockland life conservation, Multiversal
-- Passage double-blue selection, Springleaf Drum summoning-sick attacker release,
-- and total-land anti-sweeper pacing against tapped-out Control.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gEmpty := Mtg.Engine.Tests.emptyHand (Mtg.Engine.Tests.emptyHand Mtg.Engine.Tests.afterDraw p0) p1
  let addHand (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
    cards.foldl (fun acc c => Mtg.Engine.Tests.insertObject acc c p (.hand p)) g
  let addPerms (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
    cards.foldl (fun acc c => Mtg.Engine.Tests.addPermanent acc c p p) g
  -- 1. `targetWardManaValue`: Emeritus has Ward 2, Thor has Ward 0.
  let gWard := addPerms gEmpty p1 #[Catalog.emeritusOfIdeation, Catalog.thorGodOfThunder]
  let emObj := ((gWard.permanentsOf p1).find? (·.printed.name == "Emeritus of Ideation")).get!
  let thObj := ((gWard.permanentsOf p1).find? (·.printed.name == "Thor, God of Thunder")).get!
  let wardManaValOk :=
    Agent.targetWardManaValue gWard emObj == 2 &&
    Agent.targetWardManaValue gWard thObj == 0
  -- 2. `chooseCombatAttackers`:
  --    (a) 3/3 double-strike flier attacks into 5/5 Emeritus (`6 >= 5`), plain 3/3 flier does not;
  --    (b) 3x 2/3 fliers swing for guaranteed unblocked lethal vs 1 Emeritus at 4 opponent life,
  --        while an opposing lifelink flying blocker (`Sage of the Skies`) suppresses naive lethal.
  let dsFlierDef : CardDef := {
    name := "Test DS Flier"
    manaCost := ManaCost.ofGeneric 3
    types := #[.creature]
    power := some (.fixed 3)
    toughness := some (.fixed 3)
    keywords := #[.simple .flying, .simple .doubleStrike]
  }
  let plainFlierDef : CardDef := { dsFlierDef with name := "Test Plain Flier", keywords := #[.simple .flying] }
  let gDsBase := Mtg.Engine.skipToPending (addPerms gEmpty p0 #[dsFlierDef]) .declareAttackers 40
  let gDsVsEm := addPerms gDsBase p1 #[Catalog.emeritusOfIdeation]
  let dsId := ((gDsVsEm.permanentsOf p0).find? (·.printed.name == "Test DS Flier")).get!.id
  let dsAttacksEmeritusOk :=
    match Agent.chooseCombatAttackers gDsVsEm p0 with
    | some (.declareAttackers ids _ _ _ _) => ids == #[dsId]
    | _ => false
  let gPlainBase := Mtg.Engine.skipToPending (addPerms gEmpty p0 #[plainFlierDef]) .declareAttackers 40
  let gPlainVsEm := addPerms gPlainBase p1 #[Catalog.emeritusOfIdeation]
  let plainHoldsVsEmOk :=
    match Agent.chooseCombatAttackers gPlainVsEm p0 with
    | some (.declareAttackers ids _ _ _ _) => ids.isEmpty
    | _ => false
  let gGoWideBase := Mtg.Engine.skipToPending
    (addPerms gEmpty p0 #[Catalog.sageOfTheSkies, Catalog.sageOfTheSkies, Catalog.sageOfTheSkies])
    .declareAttackers 40
  let gGoWideLethal := addPerms (gGoWideBase.setLifeTotal p1 4) p1 #[Catalog.emeritusOfIdeation]
  let goWideLethalOk :=
    match Agent.chooseCombatAttackers gGoWideLethal p0 with
    | some (.declareAttackers ids _ _ _ _) => ids.size == 3
    | _ => false
  let gLlBase := Mtg.Engine.skipToPending
    (addPerms gEmpty p0 #[Catalog.momoFriendlyFlier, Catalog.momoFriendlyFlier, Catalog.momoFriendlyFlier])
    .declareAttackers 40
  let gLlBlocked := addPerms (gLlBase.setLifeTotal p1 2) p1 #[Catalog.sageOfTheSkies]
  let lifelinkSuppressesLethalOk :=
    match Agent.chooseCombatAttackers gLlBlocked p0 with
    | some (.declareAttackers ids _ _ _ _) => ids.isEmpty
    | _ => false
  -- 3. Never waste counterspells into Mistrise Village uncounterable Day of Judgment,
  --    and never throw a lone Spell Pierce into >= 2 open mana (cast Disdainful Stroke instead).
  let gMistriseDoj0 :=
    addPerms (addHand (addPerms (addHand gEmpty p0 #[Catalog.dayOfJudgment]) p0
      #[Catalog.mistriseVillage, Catalog.island, Catalog.plains, Catalog.plains, Catalog.island, Catalog.island])
      p1 #[Catalog.spellPierce, Catalog.disdainfulStroke, Catalog.spiderSense]) p1
      #[Catalog.island, Catalog.island, Catalog.momoFriendlyFlier]
  let mvId := ((gMistriseDoj0.permanentsOf p0).find? (·.printed.name == "Mistrise Village")).get!.id
  let gMv1 := Mtg.Engine.mustApply gMistriseDoj0 p0 (.activate mvId 1)
  let gMvIsl := ((gMv1.permanentsOf p0).filter (·.printed.name == "Island"))[0]!.id
  let gMv2 := Mtg.Engine.mustApply (Mtg.Engine.mustApply gMv1 p0 (.tapForMana gMvIsl (.colored .blue))) p0 .pay
  let gMvResolved := Mtg.Engine.passBoth gMv2
  let gDoj1 := Mtg.Engine.mustApply gMvResolved p0 (.cast (gMvResolved.player p0).hand[0]!)
  let untapLands := (gDoj1.permanentsOf p0).filter fun l => gDoj1.isLand l && !l.status.tapped
  let gDoj2 := untapLands.foldl (fun acc l =>
    let mt := if l.printed.name == "Plains" then ManaType.colored .white else ManaType.colored .blue
    Mtg.Engine.mustApply acc p0 (.tapForMana l.id mt)) gDoj1
  let gDojUncStack := Mtg.Engine.mustApply (Mtg.Engine.mustApply gDoj2 p0 .pay) p0 .pass
  let skipUncounterableOk :=
    match chooseAzoriusMomoAction gDojUncStack p1 with
    | some .pass => true
    | _ => false
  -- Counterable Day of Judgment with 3 open Control mana: Momo prefers Disdainful Stroke over Spell Pierce,
  -- and passes if holding only a lone Spell Pierce.
  let gDojOpen0 :=
    addPerms (addHand (addPerms (addHand gEmpty p0 #[Catalog.dayOfJudgment]) p0
      #[Catalog.plains, Catalog.plains, Catalog.island, Catalog.island, Catalog.island, Catalog.island, Catalog.island])
      p1 #[Catalog.spellPierce, Catalog.disdainfulStroke]) p1
      #[Catalog.island, Catalog.island, Catalog.momoFriendlyFlier]
  let gDojOpen1 := Mtg.Engine.mustApply gDojOpen0 p0 (.cast (gDojOpen0.player p0).hand[0]!)
  let openLands := (gDojOpen1.permanentsOf p0).filter gDojOpen1.isLand
  let gDojOpen2 := (List.range 4).foldl (fun acc i =>
    let l := openLands[i]!
    let mt := if l.printed.name == "Plains" then ManaType.colored .white else ManaType.colored .blue
    Mtg.Engine.mustApply acc p0 (.tapForMana l.id mt)) gDojOpen1
  let gDojOpenStack := Mtg.Engine.mustApply (Mtg.Engine.mustApply gDojOpen2 p0 .pay) p0 .pass
  let dsCardId := (gDojOpenStack.player p1).hand[1]!
  let dojStackId := (Agent.topStackEntry? gDojOpenStack).get!.2.id
  let gDsCast1 := Mtg.Engine.mustApply (Mtg.Engine.mustApply gDojOpenStack p1 (.cast dsCardId)) p1 (.target (.card dojStackId))
  let p1Isls := (gDsCast1.permanentsOf p1).filter (·.printed.name == "Island")
  let gDsOnStack := Mtg.Engine.mustApply
    (Mtg.Engine.mustApply (Mtg.Engine.mustApply gDsCast1 p1 (.tapForMana (p1Isls[0]!).id (.colored .blue)))
      p1 (.tapForMana (p1Isls[1]!).id (.colored .blue))) p1 .pay
  let stackTargetedByOk :=
    !Agent.isStackObjectTargetedBy gDojOpenStack p1 dojStackId &&
    Agent.isStackObjectTargetedBy gDsOnStack p1 dojStackId
  let preferDsOverSpOk :=
    match chooseAzoriusMomoAction gDojOpenStack p1 with
    | some (.cast oid) => oid == dsCardId
    | _ => false
  let gDojSpOnly0 :=
    addPerms (addHand (addPerms (addHand gEmpty p0 #[Catalog.dayOfJudgment]) p0
      #[Catalog.plains, Catalog.plains, Catalog.island, Catalog.island, Catalog.island, Catalog.island, Catalog.island])
      p1 #[Catalog.spellPierce]) p1 #[Catalog.island, Catalog.momoFriendlyFlier]
  let gDojSpOnly1 := Mtg.Engine.mustApply gDojSpOnly0 p0 (.cast (gDojSpOnly0.player p0).hand[0]!)
  let spOnlyLands := (gDojSpOnly1.permanentsOf p0).filter gDojSpOnly1.isLand
  let gDojSpOnly2 := (List.range 4).foldl (fun acc i =>
    let l := spOnlyLands[i]!
    let mt := if l.printed.name == "Plains" then ManaType.colored .white else ManaType.colored .blue
    Mtg.Engine.mustApply acc p0 (.tapForMana l.id mt)) gDojSpOnly1
  let gDojSpOnlyStack := Mtg.Engine.mustApply (Mtg.Engine.mustApply gDojSpOnly2 p0 .pay) p0 .pass
  let skipLoneSpIntoOpenManaOk :=
    match chooseAzoriusMomoAction gDojSpOnlyStack p1 with
    | some .pass => true
    | _ => false
  -- 4. Contextual stack countering:
  --    (a) Counter Sear targeting Jace Beleren with Spider-Sense;
  --    (b) Skip 1-damage Fire Magic when only a lone 1/1 Momo would die;
  --    (c) Counter live Thor noncreature-spell damage trigger with Spider-Sense (`stackObjectSourceName`).
  let gSear0Raw :=
    addPerms (addHand (addPerms (addHand gEmpty p0 #[Catalog.sear]) p0 #[Catalog.mountain, Catalog.mountain])
      p1 #[Catalog.spiderSense]) p1 #[Catalog.island, Catalog.island, Catalog.theTheoristJaceBeleren]
  let jaceTgtId := ((gSear0Raw.permanentsOf p1).find? (·.printed.name == "The Theorist, Jace Beleren")).get!.id
  let gSear0 := gSear0Raw.recordPutCounters jaceTgtId .loyalty 3 (some p1)
  let gSear1 := Mtg.Engine.mustApply (Mtg.Engine.mustApply gSear0 p0 (.cast (gSear0.player p0).hand[0]!)) p0 (.target (.permanent jaceTgtId))
  let sMtns := (gSear1.permanentsOf p0).filter gSear1.isLand
  let gSear2 := Mtg.Engine.mustApply (Mtg.Engine.mustApply gSear1 p0 (.tapForMana (sMtns[0]!).id (.colored .red))) p0 (.tapForMana (sMtns[1]!).id (.colored .red))
  let gSearStack := Mtg.Engine.mustApply (Mtg.Engine.mustApply gSear2 p0 .pay) p0 .pass
  let ssSearId := (gSearStack.player p1).hand[0]!
  let counterSearOnJaceOk :=
    match chooseAzoriusMomoAction gSearStack p1 with
    | some (.cast oid) => oid == ssSearId
    | _ => false
  let gFm10 :=
    addPerms (addHand (addPerms (addHand gEmpty p0 #[Catalog.fireMagic]) p0 #[Catalog.mountain])
      p1 #[Catalog.spiderSense]) p1 #[Catalog.island, Catalog.island, Catalog.momoFriendlyFlier]
  let gFm11 := Mtg.Engine.mustApply (Mtg.Engine.mustApply gFm10 p0 (.cast (gFm10.player p0).hand[0]!)) p0 (.chooseMode 0)
  let fmMtn := ((gFm11.permanentsOf p0).filter gFm11.isLand)[0]!.id
  let gFm1Stack := Mtg.Engine.mustApply (Mtg.Engine.mustApply (Mtg.Engine.mustApply gFm11 p0 (.tapForMana fmMtn (.colored .red))) p0 .pay) p0 .pass
  let skipFireMagicMode0OnMomoOk :=
    match chooseAzoriusMomoAction gFm1Stack p1 with
    | some .pass => true
    | _ => false
  let gThorTrig0 :=
    addPerms (addHand (addPerms (addHand gEmpty p0 #[Catalog.consultTheStarCharts]) p0
      #[Catalog.thorGodOfThunder, Catalog.island, Catalog.island])
      p1 #[Catalog.spiderSense]) p1 #[Catalog.island, Catalog.island, Catalog.momoFriendlyFlier]
  let gThorTrig1 := Mtg.Engine.mustApply (Mtg.Engine.mustApply gThorTrig0 p0 (.cast (gThorTrig0.player p0).hand[0]!)) p0 (.announceKicker false)
  let tIsls := (gThorTrig1.permanentsOf p0).filter (·.printed.name == "Island")
  let gThorTrig2 := Mtg.Engine.mustApply (Mtg.Engine.mustApply gThorTrig1 p0 (.tapForMana (tIsls[0]!).id (.colored .blue))) p0 (.tapForMana (tIsls[1]!).id (.colored .blue))
  let gThorTrigTgt := Mtg.Engine.mustApply gThorTrig2 p0 .pay
  let gThorTrigStack := Mtg.Engine.mustApply (Mtg.Engine.mustApply gThorTrigTgt p0 (.target (.player p1))) p0 .pass
  let ssThorId := (gThorTrigStack.player p1).hand[0]!
  let counterThorTriggerOk :=
    (match Agent.topStackEntry? gThorTrigStack with
     | some (_, so) => Agent.stackObjectSourceName gThorTrigStack so == "Thor, God of Thunder"
     | none => false) &&
    (match chooseAzoriusMomoAction gThorTrigStack p1 with
     | some (.cast oid) => oid == ssThorId
     | _ => false)
  -- 5. Web-slinging Spider-Sense refuses to bounce a hardcast tapped 4/6 Quantum Riddler
  --    just to counter an unkicked Consult the Star Charts.
  let gWs0 :=
    addPerms (addHand (addPerms (addHand gEmpty p0 #[Catalog.consultTheStarCharts]) p0 #[Catalog.island, Catalog.island])
      p1 #[Catalog.spiderSense]) p1 #[Catalog.island, Catalog.quantumRiddler]
  let qrId := ((gWs0.permanentsOf p1).find? (·.printed.name == "Quantum Riddler")).get!.id
  let gWsTapped := Mtg.Engine.Tests.setTapped gWs0 qrId true
  let gWs1 := Mtg.Engine.mustApply (Mtg.Engine.mustApply gWsTapped p0 (.cast (gWsTapped.player p0).hand[0]!)) p0 (.announceKicker false)
  let wsIsls := (gWs1.permanentsOf p0).filter (·.printed.name == "Island")
  let gWs2 := Mtg.Engine.mustApply (Mtg.Engine.mustApply gWs1 p0 (.tapForMana (wsIsls[0]!).id (.colored .blue))) p0 (.tapForMana (wsIsls[1]!).id (.colored .blue))
  let gWsStack := Mtg.Engine.mustApply (Mtg.Engine.mustApply gWs2 p0 .pay) p0 .pass
  let noWebSlingRiddlerOnConsultOk :=
    match chooseAzoriusMomoAction gWsStack p1 with
    | some .pass => true
    | _ => false
  -- 6. Jace loyalty discipline: +1 Illusion when Control only has Tablet of Discovery
  --    or has Emeritus at high Control life (not feeding free Ancestral Recalls),
  --    and -2 bounce Emeritus when Momo has >= 2 open mana + lethal flyers.
  let gJaceTabRaw := addPerms (addPerms gEmpty p0 #[Catalog.theTheoristJaceBeleren, Catalog.plains, Catalog.plains])
    p1 #[Catalog.tabletOfDiscovery]
  let jaceIdTab := ((gJaceTabRaw.permanentsOf p0).find? (·.printed.name == "The Theorist, Jace Beleren")).get!.id
  let gJaceTab := gJaceTabRaw.recordPutCounters jaceIdTab .loyalty 3 (some p0)
  let jaceNoBounceTabletOk :=
    match chooseAzoriusMomoAction gJaceTab p0 with
    | some (.activate oid 0) => oid == jaceIdTab
    | _ => false
  let gJaceLethalRaw :=
    addPerms (addPerms (gEmpty.setLifeTotal p1 4) p0
      #[Catalog.theTheoristJaceBeleren, Catalog.quantumRiddler, Catalog.plains, Catalog.plains])
      p1 #[Catalog.emeritusOfIdeation]
  let jaceIdLethal := ((gJaceLethalRaw.permanentsOf p0).find? (·.printed.name == "The Theorist, Jace Beleren")).get!.id
  let gJaceLethal := gJaceLethalRaw.recordPutCounters jaceIdLethal .loyalty 3 (some p0)
  let jaceBounceForLethalOk :=
    match chooseAzoriusMomoAction gJaceLethal p0 with
    | some (.activate oid 1) => oid == jaceIdLethal
    | _ => false
  -- 7. Erode in response to Inevitable Defeat targets Momo's threatened creature even when
  --    Control also controls Emeritus of Ideation.
  let gIdef0 :=
    addPerms (addHand (addPerms (addHand gEmpty p0 #[Catalog.inevitableDefeat]) p0
      #[Catalog.emeritusOfIdeation, Catalog.mountain, Catalog.plains, Catalog.godlessShrine, Catalog.island])
      p1 #[Catalog.erode]) p1 #[Catalog.plains, Catalog.plains, Catalog.plains, Catalog.quantumRiddler]
  let momoQrId := ((gIdef0.permanentsOf p1).find? (·.printed.name == "Quantum Riddler")).get!.id
  let gIdef1 := Mtg.Engine.mustApply (Mtg.Engine.mustApply gIdef0 p0 (.cast (gIdef0.player p0).hand[0]!)) p0 (.target (.permanent momoQrId))
  let idLands := (gIdef1.permanentsOf p0).filter gIdef1.isLand
  let gIdef2 := idLands.foldl (fun acc l =>
    let mt :=
      if l.printed.name == "Mountain" then ManaType.colored .red
      else if l.printed.name == "Plains" then ManaType.colored .white
      else if l.printed.name == "Godless Shrine" then ManaType.colored .black
      else ManaType.colored .blue
    Mtg.Engine.mustApply acc p0 (.tapForMana l.id mt)) gIdef1
  let gIdefStack := Mtg.Engine.mustApply (Mtg.Engine.mustApply gIdef2 p0 .pay) p0 .pass
  let erodeId := (gIdefStack.player p1).hand[0]!
  let gErodeTgt := Mtg.Engine.mustApply gIdefStack p1 (.cast erodeId)
  let erodeFizzlesDefeatOk :=
    match chooseAzoriusMomoAction gErodeTgt p1 with
    | some (.target (.permanent oid)) => oid == momoQrId
    | _ => false
  -- 8. The Wondrous Wasp in Control's beginningOfCombat: flashes when Momo has 4 mana
  --    (2 + Ward {2}) against non-summoning-sick Emeritus, holds back at 2 mana.
  let gBocBase := Mtg.Engine.Tests.emptyHand (Mtg.Engine.Tests.emptyHand
    (Mtg.Engine.skipTo Mtg.Engine.Tests.afterDraw .beginningOfCombat 40) p0) p1
  let bocOpp := gBocBase.activePlayer
  let bocMomo := gBocBase.opponent bocOpp
  let gWasp4 := Mtg.Engine.mustApply
    (addPerms (addHand (addPerms gBocBase bocOpp #[Catalog.emeritusOfIdeation]) bocMomo #[Catalog.theWondrousWasp])
      bocMomo #[Catalog.island, Catalog.island, Catalog.plains, Catalog.plains]) bocOpp .pass
  let wasp4Id := (gWasp4.player bocMomo).hand[0]!
  let waspFlashesWithWardManaOk :=
    match chooseAzoriusMomoAction gWasp4 bocMomo with
    | some (.cast oid) => oid == wasp4Id
    | _ => false
  let gWasp2 := Mtg.Engine.mustApply
    (addPerms (addHand (addPerms gBocBase bocOpp #[Catalog.emeritusOfIdeation]) bocMomo #[Catalog.theWondrousWasp])
      bocMomo #[Catalog.island, Catalog.plains]) bocOpp .pass
  let waspSkipsWithoutWardManaOk :=
    match chooseAzoriusMomoAction gWasp2 bocMomo with
    | some .pass => true
    | _ => false
  -- 9. Mana preservation, shockland conservation, Multiversal Passage double-blue,
  --    Springleaf Drum summoning-sick release, and tapped-out total-land anti-sweeper pacing.
  let gMomoPres0 :=
    addPerms (addHand gEmpty p0 #[Catalog.sageOfTheSkies, Catalog.spellPierce]) p0
      #[Catalog.island, Catalog.plains, Catalog.plains, Catalog.plains]
  let gMomoPresProp := Mtg.Engine.mustApply gMomoPres0 p0 (.cast (gMomoPres0.player p0).hand[0]!)
  let momoPreservesBlueOk :=
    match chooseAzoriusMomoAction gMomoPresProp p0 with
    | some (.tapForMana oid _) =>
      (gMomoPresProp.findObject? oid).any (·.printed.name != "Island")
    | _ => false
  let gMomoShock6 :=
    addPerms (addHand gEmpty p0 #[Catalog.hallowedFountain]) p0
      #[Catalog.plains, Catalog.plains, Catalog.plains, Catalog.island, Catalog.plains, Catalog.plains]
  let gMomoShockPlay := Mtg.Engine.mustApply gMomoShock6 p0 (.playLand (gMomoShock6.player p0).hand[0]!)
  let momoShockSaveLifeOk :=
    match chooseAzoriusMomoAction gMomoShockPlay p0 with
    | some (.chooseReplacement rid) => rid.kind == .entersTappedDeclinePayLife
    | _ => false
  let gMomoMulti :=
    addPerms (addHand gEmpty p0 #[Catalog.multiversalPassage, Catalog.theTheoristJaceBeleren]) p0
      #[Catalog.island, Catalog.plains, Catalog.plains]
  let gMomoMultiPlay := Mtg.Engine.mustApply gMomoMulti p0 (.playLand (gMomoMulti.player p0).hand[0]!)
  let momoMultiDoubleBlueOk :=
    match chooseAzoriusMomoAction gMomoMultiPlay p0 with
    | some (.chooseReplacement rid) => rid.kind == .asEntersChooseBasicLandType .island
    | _ => false
  let gDrum0 :=
    Mtg.Engine.Tests.addSickPermanent
      (addPerms (addHand gEmpty p0 #[Catalog.spellPierce]) p0
        #[Catalog.springleafDrum, Catalog.momoFriendlyFlier, Catalog.plains])
      Catalog.sageOfTheSkies p0 p0
  let gDrumAtk := Mtg.Engine.skipToPending gDrum0 .declareAttackers 40
  let momoDrumId := ((gDrumAtk.permanentsOf p0).find? (·.printed.name == "Momo, Friendly Flier")).get!.id
  let drumSickLetsMomoAttackOk :=
    match chooseAzoriusMomoAction gDrumAtk p0 with
    | some (.declareAttackers ids _ _ _ _) => ids == #[momoDrumId]
    | _ => false
  -- Tapped-out Control on 5 lands (oppOm = 0) vs Momo 2-turn flying clock (6 power, opp at 10 life):
  -- Momo avoids dumping Steamcore Scholar into upcoming Day of Judgment, but will deploy Jace.
  let gAntiWrathBase :=
    addPerms (addPerms (gEmpty.setLifeTotal p1 10) p0
      #[Catalog.quantumRiddler, Catalog.sageOfTheSkies,
        Catalog.island, Catalog.island, Catalog.plains, Catalog.plains]) p1
      #[Catalog.plains, Catalog.plains, Catalog.island, Catalog.mountain, Catalog.mountain]
  let gAntiWrathTapped :=
    ((gAntiWrathBase.permanentsOf p1).filter gAntiWrathBase.isLand).foldl
      (fun acc l => Mtg.Engine.Tests.setTapped acc l.id true) gAntiWrathBase
  let gAntiWrathScholar := addHand gAntiWrathTapped p0 #[Catalog.steamcoreScholar]
  let antiWrathHoldsScholarOk :=
    match chooseAzoriusMomoAction gAntiWrathScholar p0 with
    | some .pass => true
    | _ => false
  let gAntiWrathJace := addHand gAntiWrathTapped p0 #[Catalog.theTheoristJaceBeleren]
  let awJaceId := (gAntiWrathJace.player p0).hand[0]!
  let antiWrathPlaysJaceOk :=
    match chooseAzoriusMomoAction gAntiWrathJace p0 with
    | some (.cast oid) => oid == awJaceId
    | _ => false
  let momoChecks : Array (String × Bool) := #[
    ("wardManaValOk", wardManaValOk),
    ("dsAttacksEmeritusOk", dsAttacksEmeritusOk),
    ("plainHoldsVsEmOk", plainHoldsVsEmOk),
    ("goWideLethalOk", goWideLethalOk),
    ("lifelinkSuppressesLethalOk", lifelinkSuppressesLethalOk),
    ("skipUncounterableOk", skipUncounterableOk),
    ("stackTargetedByOk", stackTargetedByOk),
    ("preferDsOverSpOk", preferDsOverSpOk),
    ("skipLoneSpIntoOpenManaOk", skipLoneSpIntoOpenManaOk),
    ("counterSearOnJaceOk", counterSearOnJaceOk),
    ("skipFireMagicMode0OnMomoOk", skipFireMagicMode0OnMomoOk),
    ("counterThorTriggerOk", counterThorTriggerOk),
    ("noWebSlingRiddlerOnConsultOk", noWebSlingRiddlerOnConsultOk),
    ("jaceNoBounceTabletOk", jaceNoBounceTabletOk),
    ("jaceBounceForLethalOk", jaceBounceForLethalOk),
    ("erodeFizzlesDefeatOk", erodeFizzlesDefeatOk),
    ("waspFlashesWithWardManaOk", waspFlashesWithWardManaOk),
    ("waspSkipsWithoutWardManaOk", waspSkipsWithoutWardManaOk),
    ("momoPreservesBlueOk", momoPreservesBlueOk),
    ("momoShockSaveLifeOk", momoShockSaveLifeOk),
    ("momoMultiDoubleBlueOk", momoMultiDoubleBlueOk),
    ("drumSickLetsMomoAttackOk", drumSickLetsMomoAttackOk),
    ("antiWrathHoldsScholarOk", antiWrathHoldsScholarOk),
    ("antiWrathPlaysJaceOk", antiWrathPlaysJaceOk)
  ]
  (momoChecks.filter (!·.2)).map (·.1) == #[]

-- End-to-end game completion under `demoStrategyFor`: both Game 1 and reversed-seat
-- post-sideboard tables play cleanly to completion with arbitrary player names.
#guard
  let runMatch (players : Array DemoPlayer) (seed : UInt64) : Bool :=
    let seats := seatsFromPlayers players
    let cfg : StartConfig := {
      seats, format := .constructed, seed, startingPlayer := some 0
    }
    match h : Start.startWithRng cfg with
    | .ok (g0, rng0) =>
      let gEnd := Agent.playWithStrategyAndRng (demoStrategyFor players seats) g0 1200 rng0
        (Start.startWithRng_ok_rng_ne_zero cfg g0 rng0 h)
      gEnd.over
    | .error _ => false
  let g1Ok := runMatch #[
    { name := "Alice", deck := .standard .azoriusMomo },
    { name := "Bob", deck := .standard .fourColorControl }
  ] 202
  let sbRevOk := runMatch #[
    { name := "Bob", deck := .standard .fourColorControlVsAzoriusMomo },
    { name := "Alice", deck := .standard .azoriusMomoVs4cControl }
  ] 202
  g1Ok && sbRevOk

/-! ### Auto-pass & auto-pay guards for Channel (`payLifeForColorless`) and Waterbend -/

#guard
  let p0 : PlayerId := ⟨0⟩
  let gEmpty := Mtg.Engine.Tests.emptyHand Mtg.Engine.Tests.afterDraw p0
  let noActionBefore := !gEmpty.hasGameStatePriorityAction p0
  let gChannel := gEmpty.createEffect (.playerRule p0 .payLifeForColorlessAsManaAbility .untilEndOfTurn)
  let actionWithChannel := gChannel.hasGameStatePriorityAction p0
  let gCantPay := gChannel.createEffect (.playerRule p0 .lifeCantChange .untilEndOfTurn)
  let noActionWhenCantPay := !gCantPay.hasGameStatePriorityAction p0
  noActionBefore && actionWithChannel && noActionWhenCantPay

#guard
  let p0 : PlayerId := ⟨0⟩
  let addColorless (g : Game) (p : PlayerId) (n : Nat) : Game :=
    g.record (GameEvent.manaAdded g.turnNumber p (Array.replicate n { mana := .colorless }))
  let sorc : CardDef := {
    name := "Generic Two"
    manaCost := ManaCost.ofGeneric 2
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let g0 := addColorless (Mtg.Engine.Tests.insertObject (Mtg.Engine.Tests.emptyHand Mtg.Engine.Tests.afterDraw p0) sorc p0 (.hand p0)) p0 2
  let sid := (g0.player p0).hand.back!
  let gProposed := Mtg.Engine.mustApply g0 p0 (.cast sid)
  -- With exact {C}{C} in pool and no lands/alternatives, payment is unique.
  let uniqueBaseline := gProposed.hasUniqueManaPayment
  -- Channel life-for-{C} adds an alternative mana source, disabling auto-pay.
  let gWithChannel := gProposed.createEffect (.playerRule p0 .payLifeForColorlessAsManaAbility .untilEndOfTurn)
  let channelBlocksAutoPay := !gWithChannel.hasUniqueManaPayment
  -- Waterbend with an untapped creature/artifact also disables auto-pay,
  -- while tapping that creature restores unique payment.
  let gWithBear := Mtg.Engine.Tests.addPermanent gProposed Catalog.grizzlyBears p0 p0
  let bearId := (gWithBear.permanentsOf p0).find? (·.name == Catalog.grizzlyBears.name) |>.get!.id
  let propWb : ProposedSpell := {
    (gWithBear.proposedSpell.get!) with
    waterbendActive := true
    waterbendGenericCap := 2
  }
  let gWbUntapped := gWithBear.change (.proposedSpell (some propWb))
  let wbUntappedBlocksAutoPay := !gWbUntapped.hasUniqueManaPayment
  let gWbTapped := Mtg.Engine.Tests.setTapped gWbUntapped bearId true
  let wbTappedUnique := gWbTapped.hasUniqueManaPayment
  -- Channel must NOT disable auto-pay on a pure colored `{G}` cost with a single untapped Forest,
  -- because `{C}` cannot pay `{G}` unless `spendAsAnyColor` applies.
  let greenSorc : CardDef := {
    name := "Pure Green"
    manaCost := ManaCost.ofColor .green
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gGreenBase :=
    Mtg.Engine.Tests.addPermanent
      (Mtg.Engine.Tests.insertObject (Mtg.Engine.Tests.emptyHand Mtg.Engine.Tests.afterDraw p0) greenSorc p0 (.hand p0))
      Catalog.forest p0 p0
  let gGreenProp := Mtg.Engine.mustApply gGreenBase p0 (.cast (gGreenBase.player p0).hand.back!)
  let gGreenChannel := gGreenProp.createEffect (.playerRule p0 .payLifeForColorlessAsManaAbility .untilEndOfTurn)
  let coloredStaysUnique :=
    gGreenProp.hasUniqueManaPayment &&
      gGreenChannel.hasUniqueManaPayment &&
      shouldAutoPay gGreenChannel []
  -- With `spendAsAnyColor` (Chromatic Orrery), Channel `{C}` CAN pay `{G}`, so payment is non-unique.
  let gGreenAnyColor := gGreenChannel.createEffect
    (.playerRule p0 (.spendManaAsAnyColor none none none false none) .untilEndOfTurn)
  let coloredAnyColorNonUnique := !gGreenAnyColor.hasUniqueManaPayment
  -- Colorless `{C}`, colorless hybrid `{C/G}`, and twobrid `{2/G}` costs CAN use Channel `{C}`.
  let mkColorlessTest (nm : String) (sym : ManaSymbol) : Bool :=
    let c : CardDef := {
      name := nm
      manaCost := { symbols := #[sym] }
      types := #[.sorcery]
      spellAbility := some { effect := Effect.gainLife 1 }
    }
    let g1 := addColorless (Mtg.Engine.Tests.insertObject (Mtg.Engine.Tests.emptyHand Mtg.Engine.Tests.afterDraw p0) c p0 (.hand p0)) p0 2
    let gP := Mtg.Engine.mustApply g1 p0 (.cast (g1.player p0).hand.back!)
    let gC := gP.createEffect (.playerRule p0 .payLifeForColorlessAsManaAbility .untilEndOfTurn)
    !gC.hasUniqueManaPayment
  let colorlessSymbolsNonUnique :=
    mkColorlessTest "Pure Colorless" .colorless &&
    mkColorlessTest "Colorless Hybrid" (.colorlessHybrid .green) &&
    mkColorlessTest "Twobrid Green" (.twobrid .green)
  uniqueBaseline && channelBlocksAutoPay && wbUntappedBlocksAutoPay && wbTappedUnique &&
    coloredStaysUnique && coloredAnyColorNonUnique && colorlessSymbolsNonUnique

end Mtg.Demo
end
