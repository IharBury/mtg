import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-! ### Phase 36 Item 4: `Choices.sourceStillPayable` (`sneakAttacker`, CR 702.37e morph copiable values, ability-zone guards) and `CostPick` self-use exclusion, `{T}`-before-self-sacrifice payment, multi-pick disjointness, and `canPayLife` -/
section Phase36Item4EventAlignment

namespace Part7G4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def tapUntappedCrPick : CostPick := .custom CostSpec.tapUntappedCreature.items[0]!

private def sacArtOrCrPick : CostPick := .custom CostSpec.sacrificeArtifactOrCreature.items[0]!

#guard
  -- 4a(i). `sneakAttacker` in `sourceStillPayable`, `finishProposedSpell`, `proposalCostPromptStillPayable`,
  --        `.resumeChooseModeAfterLeave`, and `isProposalAbortedByLeave`:
  let sneakSpellDef : CardDef := {
    bear with
    name := "P36i4 Sneak Ninja"
    keywords := #[.sneak (CostSpec.ofGeneric 1)]
  }
  let auraDef4 : CardDef := { name := "P36i4 Aura", types := #[.enchantment] }
  let gSnkSetup :=
    insertObject
      (addPermanent (addPermanent g3 { bear with keywords := #[Keyword.haste] } p0 p0) auraDef4 p1 p1)
      sneakSpellDef p0 (.hand p0)
  let atkInitId := (gSnkSetup.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let p1SnkAuraId := (gSnkSetup.permanentsOf p1)[0]!.id
  let snkHandId := (gSnkSetup.player p0).hand.back!
  let gSnkCombat :=
    let g := mustApply (mustApply (mustApply (gSnkSetup.beginStep .beginningOfCombat) p0 .pass) p1 .pass) p2 .pass
    let g := mustApply g p0 (.declareAttackers #[atkInitId] none #[] #[])
    let g := mustApply (mustApply (mustApply g p0 .pass) p1 .pass) p2 .pass
    mustApply g p1 (.declareBlockers #[])
  let gSnkProposed := mustApply (gSnkCombat.addMana p0 .colorless 1) p0 (.castWithSneak snkHandId atkInitId)
  let snkProp := gSnkProposed.proposedSpell.get!
  let gSnkStolen := gSnkProposed.createEffect (.control atkInitId p2) (cause := some testCause)
  let gSnkNonCreature :=
    gSnkProposed.createEffect (.layered (.objects #[atkInitId]) (.types .set #[.artifact] #[] #[]) .untilEndOfTurn)
      (cause := some testCause)
  let gSnkPaidEvt :=
    (gSnkStolen.record (GameEvent.announced gSnkStolen.turnNumber snkProp.spellId
      (costs := #[.sneak atkInitId (some (.player p1))])
      (cause := some (.costPayment .returnToHand p0 (some snkProp.spellId)))))
  let gSnkFinishStolen :=
    match gSnkStolen.finishProposedSpell with
    | .ok g => g
    | .error e => panic! e
  let gSnkViaP1Aura :=
    ((gSnkProposed.createEffect (.control atkInitId p2) (cause := some testCause)).createEffect
      (.layered (.objects #[atkInitId]) (.control p0) (.whileSourceOnBattlefield p1SnkAuraId))
      (cause := some testCause))
  let gSnkViaP1Paid :=
    gSnkViaP1Aura.record (GameEvent.announced gSnkViaP1Aura.turnNumber snkProp.spellId
      (costs := #[.sneak atkInitId (some (.player p1))])
      (cause := some (.costPayment .returnToHand p0 (some snkProp.spellId))))
  let gSnkModeStolen :=
    (gSnkStolen.change (.pending (.chooseMode p0))).stepPostStep (.resumeChooseModeAfterLeave p0)
  let sneakPayabilityOk :=
    gSnkProposed.sourceStillPayable snkProp &&
    !gSnkStolen.sourceStillPayable snkProp &&
    !gSnkNonCreature.sourceStillPayable snkProp &&
    gSnkPaidEvt.sourceStillPayable snkProp &&
    !gSnkStolen.proposalCostPromptStillPayable p0 (.resolutionChoice p0 (.payProposalCost snkProp.spellId .discardCard)) &&
    gSnkFinishStolen.proposedSpell.isNone &&
    (gSnkFinishStolen.player p0).manaPool.colorless == 1 &&
    gSnkModeStolen.proposedSpell.isNone &&
    gSnkViaP1Aura.isProposalAbortedByLeave p1 &&
    !gSnkViaP1Paid.isProposalAbortedByLeave p1
  mustHold "4a.sneakPayability" sneakPayabilityOk &&
  mustHold "4.replay" (replayOk #[gSnkCombat]) &&
  mustHold "4.replay" (replayOk #[gSnkProposed]) &&
  mustHold "4.replay" (replayOk #[gSnkFinishStolen]) &&
  mustHold "4.replay" (replayOk #[gSnkModeStolen])

#guard
  -- 4a(ii). CR 702.37e morph copiable values (`(g.unmaskedCopiableValues src).morph.isSome`):
  --         granted morph makes `turnFaceUp` payable while active, losing morph before payment reverses,
  --         `isProposalAbortedByLeave` detects losing morph on `p1`'s departure, AND sacrificing the
  --         morph-granting artifact *as* the morph cost still completes `completeTurnFaceUp`!
  let plainDef : CardDef := creature "P36i4 Plain" ManaCost.empty #[.bear] 2 2
  let morphGrantFace : CardDef := {
    creature "P36i4 Morph Copy" ManaCost.empty #[.shapeshifter] 3 3 with
    keywords := #[.morph CostSpec.empty]
  }
  let granterArtDef : CardDef := { name := "P36i4 Morph Lens", types := #[.artifact] }
  let gMorphBase0 :=
    addPermanent (addPermanent (addPermanent g3 plainDef p0 p0) granterArtDef p1 p1) granterArtDef p0 p0
  let plainInitId := (gMorphBase0.permanentsOf p0).find? (·.name == plainDef.name) |>.get!.id
  let p1LensId := (gMorphBase0.permanentsOf p1)[0]!.id
  let p0LensId := (gMorphBase0.permanentsOf p0).find? (·.name == granterArtDef.name) |>.get!.id
  let gMorphFd0 := setFaceDown gMorphBase0 plainInitId true
  let fdObj := (gMorphFd0.permanentsOf p0).find? (·.status.faceDown) |>.get!
  let fdProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := fdObj.id, sourceId := some fdObj.id
    original := fdObj, originalSnapshot := gMorphFd0.snapshot fdObj, kind := .turnFaceUp
    needsSacrificeOther := true
  }
  let gFdNoMorph := gMorphFd0.change (.proposedSpell (some fdProp))
  let gFdGrantedByP1 :=
    (gMorphFd0.createEffect (.layered (.objects #[fdObj.id]) (.copy morphGrantFace) (.whileSourceOnBattlefield p1LensId))
      (cause := some testCause)).change (.proposedSpell (some fdProp))
  let gFdGrantedByP0 :=
    ((gMorphFd0.createEffect (.layered (.objects #[fdObj.id]) (.copy morphGrantFace) (.whileSourceOnBattlefield p0LensId))
      (cause := some testCause)).changes #[
      .pushProposalScope p0 .turnFaceUp,
      .proposedSpell (some fdProp),
      .pending (.resolutionChoice p0 (.payProposalCost fdObj.id .sacrificeArtifactOrCreature)) ])
  let gFdSacGranterAsCost := mustApply gFdGrantedByP0 p0 (.sacrifice p0LensId)
  let morphCopiableOk :=
    !gFdNoMorph.sourceStillPayable fdProp &&
    gFdGrantedByP1.sourceStillPayable fdProp &&
    gFdGrantedByP1.isProposalAbortedByLeave p1 &&
    !(gFdSacGranterAsCost.object! fdObj.id).status.faceDown &&
    gFdSacGranterAsCost.proposedSpell.isNone
  -- 4a(iii). `.activatedAbility` zone guards (`activeZones` graveyard / hand):
  let bfOnlyAb : ActivatedAbility := { cost := CostSpec.empty, effect := Effect.gainLife 1 }
  let gyOnlyAb : ActivatedAbility := { cost := CostSpec.empty, activeZones := #[.graveyard], effect := Effect.gainLife 1 }
  let handOnlyAb : ActivatedAbility := { cost := CostSpec.empty, activeZones := #[.hand], effect := Effect.gainLife 1 }
  let gZone0 :=
    insertObject (insertObject (addPermanent g3 bear p0 p0) bear p0 (.graveyard p0)) bear p0 (.hand p0)
  let zBfObj := (gZone0.permanentsOf p0)[0]!
  let zGyObj := gZone0.object! (gZone0.player p0).graveyard.back!
  let zHandObj := gZone0.object! (gZone0.player p0).hand.back!
  let (gZone1, zStackAb) := gZone0.putStackAbility zBfObj p0 (abilityEffect := some (Effect.gainLife 1))
  let mkZoneProp (src : GameObject) (ab? : Option ActivatedAbility) : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := zStackAb.id, original := zStackAb
    originalSnapshot := gZone1.snapshot zStackAb, kind := .activatedAbility
    sourceId := some src.id, activation := ab?
  }
  let abilityZoneGuardsOk :=
    gZone1.sourceStillPayable (mkZoneProp zBfObj (some bfOnlyAb)) &&
    !gZone1.sourceStillPayable (mkZoneProp zGyObj (some bfOnlyAb)) &&
    !gZone1.sourceStillPayable (mkZoneProp zGyObj none) &&
    !gZone1.sourceStillPayable (mkZoneProp zHandObj (some bfOnlyAb)) &&
    gZone1.sourceStillPayable (mkZoneProp zGyObj (some gyOnlyAb)) &&
    !gZone1.sourceStillPayable (mkZoneProp zBfObj (some gyOnlyAb)) &&
    gZone1.sourceStillPayable (mkZoneProp zHandObj (some handOnlyAb)) &&
    !gZone1.sourceStillPayable (mkZoneProp zBfObj (some handOnlyAb)) &&
    (gZone1.payActivationExtraCosts p0 zGyObj.id false false (ab := some bfOnlyAb)).toOption.isNone &&
    (gZone1.payActivationExtraCosts p0 zGyObj.id false false (ab := none)).toOption.isNone
  mustHold "4a.morphCopiable" morphCopiableOk &&
  mustHold "4.replay" (replayOk #[gFdSacGranterAsCost]) &&
  mustHold "4a.abilityZoneGuards" abilityZoneGuardsOk

#guard
  -- 4b(i). `CostPick` self-use exclusion (`tapSource`, `sacrificeOrExileSource`, `discardOrExileHandSource`):
  let legArtCreatureDef : CardDef := {
    name := "P36i4 Golem", supertypes := #[.legendary], types := #[.artifact, .creature]
    power := some (.fixed 2), toughness := some (.fixed 2), keywords := #[Keyword.haste]
  }
  let gSelf0 :=
    insertObject
      (addPermanent ({ g3 with players := g3.players.map (fun pl => if pl.id == p0 then { pl with hand := #[] } else pl) } |> quiet)
        legArtCreatureDef p0 p0)
      legArtCreatureDef p0 (.hand p0)
  let selfPerm := (gSelf0.permanentsOf p0)[0]!
  let selfHand := gSelf0.object! (gSelf0.player p0).hand[0]!
  let tapOtherCrAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.tapSelf, .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 1
  }
  let tapTwoArtFraAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.tapSelf, .tapObjects (.exact 2) (.all #[.hasType .artifact, .tapped false, .controlledBy .you])], effect := Effect.gainLife 1
  }
  let sacSelfAndLegArtAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.sacrifice (.exact 1) .self, .sacrifice (.exact 1) (.filter (.all #[.hasSupertype .legendary, .hasType .artifact]))], effect := Effect.gainLife 1
  }
  let sacSelfAndArtOrLandFraAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.sacrifice (.exact 1) .self, .sacrifice (.exact 1) (.filter (.any #[.hasType .artifact, .hasType .land]))], effect := Effect.gainLife 1
  }
  let discSelfAndLegHandFraAb : ActivatedAbility := {
    activeZones := #[.hand]
    cost := CostSpec.ofItems #[.discard (.exact 1) .self, .discard (.exact 1) (.matching (.hasSupertype .legendary))], effect := Effect.gainLife 1
  }
  let sacArtPick : CostPick := .custom CostSpec.sacrificeArtifact.items[0]!
  let sacLegArtPick : CostPick := .custom (.sacrifice (.exact 1) (.filter (.all #[.hasSupertype .legendary, .hasType .artifact])))
  let sacArtOrLandPick : CostPick := .custom (.sacrifice (.exact 1) (.filter (.any #[.hasType .artifact, .hasType .land])))
  let discNonlandPick : CostPick := .custom CostSpec.discardNonland.items[0]!
  let discLegPick : CostPick := .custom (.discard (.exact 1) (.matching (.hasSupertype .legendary)))
  let discLegSamePick : CostPick := .custom CostSpec.discardLegendarySameName.items[0]!
  let selfExclusionOk :=
    gSelf0.costPickAllows p0 (some selfPerm.id) tapUntappedCrPick selfPerm (tapSource := false) &&
    !gSelf0.costPickAllows p0 (some selfPerm.id) tapUntappedCrPick selfPerm (tapSource := true) &&
    !gSelf0.costPickAllows p0 (some selfPerm.id) .tapTwoUntappedArtifacts selfPerm (tapSource := true) &&
    !gSelf0.canPayActivationNonManaCost p0 selfPerm tapTwoArtFraAb &&
    (gSelf0.validateActivation p0 selfPerm tapOtherCrAb).toOption.isNone &&
    gSelf0.costPickAllows p0 (some selfPerm.id) sacArtPick selfPerm (sacrificeOrExileSource := false) &&
    !gSelf0.costPickAllows p0 (some selfPerm.id) sacArtPick selfPerm (sacrificeOrExileSource := true) &&
    !gSelf0.costPickAllows p0 (some selfPerm.id) sacLegArtPick selfPerm (sacrificeOrExileSource := true) &&
    !gSelf0.costPickAllows p0 (some selfPerm.id) sacArtOrCrPick selfPerm (sacrificeOrExileSource := true) &&
    !gSelf0.costPickAllows p0 (some selfPerm.id) sacArtOrLandPick selfPerm (sacrificeOrExileSource := true) &&
    !gSelf0.canPayActivationNonManaCost p0 selfPerm sacSelfAndArtOrLandFraAb &&
    (gSelf0.validateActivation p0 selfPerm sacSelfAndLegArtAb).toOption.isNone &&
    gSelf0.costPickAllows p0 (some selfHand.id) .discardACard selfHand (discardOrExileHandSource := false) &&
    !gSelf0.costPickAllows p0 (some selfHand.id) .discardACard selfHand (discardOrExileHandSource := true) &&
    !gSelf0.costPickAllows p0 (some selfHand.id) discNonlandPick selfHand (discardOrExileHandSource := true) &&
    !gSelf0.costPickAllows p0 (some selfHand.id) discLegPick selfHand (discardOrExileHandSource := true) &&
    !gSelf0.costPickAllows p0 (some selfHand.id) discLegSamePick selfHand (discardOrExileHandSource := true) &&
    !gSelf0.costPickAllows p0 (some selfHand.id) (.custom (.or #[CostSpec.sacrificeArtifact, CostSpec.discardNonland])) selfHand (discardOrExileHandSource := true) &&
    !gSelf0.canPayActivationNonManaCost p0 selfHand discSelfAndLegHandFraAb
  mustHold "4b.selfExclusion" selfExclusionOk

#guard
  -- 4b(ii). `{T}`-before-self-sacrifice payment when `!sacrificeOrExileSource` (both non-mana ability
  --         with `payLife` + 2nd pick AND mana ability):
  let selfSacAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.tapSelf, .payLife (.const 2), .sacrifice (.exact 1) (.filter (.hasType .artifact)), .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
    effect := Effect.gainLife 1
  }
  let selfSacArtDef : CardDef := {
    name := "P36i4 Censer", types := #[.artifact], activatedAbilities := #[selfSacAb]
  }
  let manaSelfSacArtDef : CardDef := {
    name := "P36i4 Mana Censer", types := #[.artifact]
    activatedAbilities := #[{ cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) (.filter (.hasType .artifact))], effect := Effect.addMana #[.colorless] }]
  }
  let gTapSac0 := addPermanent (addPermanent g3 selfSacArtDef p0 p0) bear p0 p0
  let censer := (gTapSac0.permanentsOf p0).find? (·.name == selfSacArtDef.name) |>.get!
  let helperBear := (gTapSac0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let baseLife4 := (gTapSac0.player p0).life
  let preTapSacIdx := gTapSac0.events.size
  let gTapSacStarted := mustApply gTapSac0 p0 (.activate censer.id 0)
  let gTapSacAfterPick0 :=
    match gTapSacStarted.answerResolutionChoice p0 (.objects #[censer.id]) with
    | .ok g => g
    | .error e => panic! e
  let midPromptPayable :=
    gTapSacAfterPick0.proposalCostPromptStillPayable p0 gTapSacAfterPick0.pending
  let gTapSacFinished :=
    match gTapSacAfterPick0.answerResolutionChoice p0 (.objects #[helperBear.id]) with
    | .ok g => g
    | .error e => panic! e
  let tapBeforeSacEvents (g : Game) (startIdx : Nat) (oid : ObjectId) : Bool :=
    let slice := g.events.extract startIdx g.events.size
    let tapIdx? := slice.findIdx? (fun e =>
      match e.change with
      | .rules (.permanent (.tapped snap _)) => snap.id == some oid
      | _ => false)
    let sacIdx? := slice.findIdx? (fun e =>
      match e.change with
      | .rules (.zone (.moved prev _ .battlefield (.graveyard _) ..)) => prev.id == some oid
      | _ => false)
    match tapIdx?, sacIdx? with
    | some ti, some si => ti < si
    | _, _ => false
  let gManaTapSac0 := addPermanent g3 manaSelfSacArtDef p0 p0
  let manaCenser := (gManaTapSac0.permanentsOf p0)[0]!
  let preManaTapSacIdx := gManaTapSac0.events.size
  let gManaTapSacDone :=
    match gManaTapSac0.activateManaAbility p0 manaCenser.id 0 #[.colorless] #[manaCenser.id] with
    | .ok g => g
    | .error e => panic! e
  let tapBeforeSelfSacOk :=
    (gTapSac0.validateActivation p0 censer selfSacAb).isOk &&
    midPromptPayable &&
    tapBeforeSacEvents gTapSacFinished preTapSacIdx censer.id &&
    (gTapSacFinished.player p0).life == baseLife4 - 2 &&
    gTapSacFinished.proposedSpell.isNone &&
    gTapSacFinished.stack.size == 1 &&
    tapBeforeSacEvents gManaTapSacDone preManaTapSacIdx manaCenser.id &&
    (gManaTapSacDone.player p0).manaPool.colorless == 1
  mustHold "4b.tapBeforeSelfSac" tapBeforeSelfSacOk &&
  mustHold "4.replay" (replayOk #[gTapSacStarted]) &&
  mustHold "4.replay" (replayOk #[gTapSacAfterPick0]) &&
  mustHold "4.replay" (replayOk #[gTapSacFinished]) &&
  mustHold "4.replay" (replayOk #[gManaTapSacDone])

#guard
  -- 4b(iii). Multi-pick disjointness (`costPicksPayable`, `firstPayableCostPickSlice?`, `answerResolutionChoice`)
  --          and pre-`completeActivation` `canPayLife` on `.costPicks`, `.crew`, `.zemoBoastExile`:
  let disjointAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.any #[.hasType .artifact, .hasType .creature])), .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
    effect := Effect.gainLife 1
  }
  let disjointFraAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.hasType .artifact)), .tapObjects (.exact 2) (.all #[.hasType .artifact, .tapped false, .controlledBy .you])]
    effect := Effect.gainLife 1
  }
  let crTokDef : CardDef := { bear with name := "P36i4 Cr Token", isToken := true }
  let plainArt2Def : CardDef := {
    name := "P36i4 MV2 Art", manaCost := ManaCost.ofGeneric 2, types := #[.artifact]
  }
  let activatorDef : CardDef := {
    name := "P36i4 Altar", types := #[.enchantment], activatedAbilities := #[disjointAb]
  }
  let gDisjOne := addPermanent (addPermanent g3 crTokDef p0 p0) activatorDef p0 p0
  let altarOne := (gDisjOne.permanentsOf p0).find? (·.name == activatorDef.name) |>.get!
  let gDisjTwo := addPermanent gDisjOne plainArt2Def p0 p0
  let crTokObj := (gDisjTwo.permanentsOf p0).find? (·.name == crTokDef.name) |>.get!
  let plainArtObj := (gDisjTwo.permanentsOf p0).find? (·.name == plainArt2Def.name) |>.get!
  let altarTwo := (gDisjTwo.permanentsOf p0).find? (·.name == activatorDef.name) |>.get!
  let gDisjFraTwo := addPermanent gDisjTwo plainArt2Def p0 p0
  let gDisjFraThree := addPermanent gDisjFraTwo plainArt2Def p0 p0
  let picks2 : Array CostPick := #[sacArtOrCrPick, tapUntappedCrPick]
  let gDisjStarted := mustApply gDisjTwo p0 (.activate altarTwo.id 0)
  let gDisjGreedy :=
    match gDisjStarted.answerResolutionChoice p0 (.objects #[crTokObj.id]) with
    | .ok g => g
    | .error e => panic! e
  let greedyStarves :=
    gDisjGreedy.proposedSpell.isNone &&
    gDisjGreedy.stack.isEmpty &&
    (gDisjGreedy.permanentsOf p0).any (·.id == crTokObj.id)
  let gDisjPick0Ok :=
    match gDisjStarted.answerResolutionChoice p0 (.objects #[plainArtObj.id]) with
    | .ok g => g
    | .error e => panic! e
  let gDisjDone :=
    match gDisjPick0Ok.answerResolutionChoice p0 (.objects #[crTokObj.id]) with
    | .ok g => g
    | .error e => panic! e
  -- Pre-`completeActivation` `canPayLife` across `.costPicks`, `.crew`, and `.zemoBoastExile`:
  let vehDef4 : CardDef := {
    name := "P36i4 Skiff", types := #[.artifact], subtypes := #[.vehicle], power := some (.fixed 4), toughness := some (.fixed 4)
  }
  let black15Def : CardDef :=
    creature "P36i4 Black15" { symbols := Array.replicate 15 (.colored .black) } #[.horror] 2 2
  let gLife0 :=
    insertObject (addPermanent (addPermanent g3 bear p0 p0) vehDef4 p0 p0) black15Def p0 (.graveyard p0)
  let lBear := (gLife0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let lVeh := (gLife0.permanentsOf p0).find? (·.name == vehDef4.name) |>.get!
  let (gLife1, lBearAb) := gLife0.putStackAbility lBear p0 (abilityEffect := some (Effect.gainLife 1))
  let (gLife2, lVehAb) := gLife1.putStackAbility lVeh p0 (abilityEffect := some (Effect.gainLife 1))
  let bearLife5Prop : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := lBearAb.id, original := lBearAb
    originalSnapshot := gLife2.snapshot lBearAb, kind := .activatedAbility
    sourceId := some lBear.id, payLife := 5
  }
  let vehLife5Prop : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := lVehAb.id, original := lVehAb
    originalSnapshot := gLife2.snapshot lVehAb, kind := .activatedAbility
    sourceId := some lVeh.id, payLife := 5
  }
  let gBearLife20 := gLife2.change (.proposedSpell (some bearLife5Prop))
  let gBearLife4 := (gBearLife20.loseLife p0 16 (cause := some testCause))
  let gVehLife20 := gLife2.change (.proposedSpell (some vehLife5Prop))
  let gVehLife4 := (gVehLife20.loseLife p0 16 (cause := some testCause))
  let cpPrompt4 : Pending := .resolutionChoice p0 (.payProposalCost lBear.id (.costPicks #[.discardACard] false))
  let crewPrompt4 : Pending := .resolutionChoice p0 (.payProposalCost lVeh.id (.crew lVehAb.id 2))
  let zemoPrompt4 : Pending := .resolutionChoice p0 (.payProposalCost lBear.id (.zemoBoastExile lBearAb.id))
  let disjointAndCanPayLifeOk :=
    !gDisjOne.costPicksPayable p0 (some altarOne.id) picks2 &&
    (gDisjOne.validateActivation p0 altarOne disjointAb).toOption.isNone &&
    !gDisjFraTwo.canPayActivationNonManaCost p0 altarTwo disjointFraAb &&
    gDisjFraThree.canPayActivationNonManaCost p0 altarTwo disjointFraAb &&
    gDisjTwo.costPicksPayable p0 (some altarTwo.id) picks2 &&
    (gDisjTwo.costPickCandidates p0 (some altarTwo.id) sacArtOrCrPick)[0]? == some crTokObj.id &&
    gDisjTwo.firstPayableCostPickSlice? p0 (some altarTwo.id) picks2 == some #[plainArtObj.id] &&
    greedyStarves &&
    gDisjDone.proposedSpell.isNone && gDisjDone.stack.size == 1 &&
    gBearLife20.proposalCostPromptStillPayable p0 cpPrompt4 &&
    !gBearLife4.proposalCostPromptStillPayable p0 cpPrompt4 &&
    gVehLife20.proposalCostPromptStillPayable p0 crewPrompt4 &&
    !gVehLife4.proposalCostPromptStillPayable p0 crewPrompt4 &&
    gBearLife20.proposalCostPromptStillPayable p0 zemoPrompt4 &&
    !gBearLife4.proposalCostPromptStillPayable p0 zemoPrompt4
  mustHold "4b.disjointAndCanPayLife" disjointAndCanPayLifeOk &&
  mustHold "4.replay" (replayOk #[gDisjStarted]) &&
  mustHold "4.replay" (replayOk #[gDisjGreedy]) &&
  mustHold "4.replay" (replayOk #[gDisjPick0Ok]) &&
  mustHold "4.replay" (replayOk #[gDisjDone]) &&
  mustHold "4.replay" (replayOk #[gBearLife4]) &&
  mustHold "4.replay" (replayOk #[gVehLife4])

end Part7G4

end Phase36Item4EventAlignment

/-! ### Phase 37 Item 1: Checkpoint-replay continuation/batch isolation, per-batch CR 610.3 `queuedLinkedExile` chronology, `runPostCastCleanup` ordering, `dropCkptTarget`, and dynamic `nonDepBatches` tracking -/
section Phase37Item1EventAlignment

private def lifeGainsSince37i1 (g : Game) (startIdx : Nat) (p : PlayerId) : Array Nat :=
  (g.events.extract startIdx g.events.size).filterMap fun e =>
    match e.change with
    | .rules (.life (.gained q amt)) => if q == p then some amt else none
    | _ => none

namespace Part7G5

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def auraDef : CardDef := { name := "P37i1 Aura", types := #[.enchantment] }

private def leyADef : CardDef := { name := "P37i1 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P37i1 LeyB", types := #[.enchantment] }

private def cageDef : CardDef := { name := "P37i1 Cage", types := #[.artifact] }

private def twoPickAb : ActivatedAbility := {
  cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.hasType .artifact)), .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])], effect := Effect.gainLife 1
}

private def altar2Def : CardDef := {
  name := "P37i1 Altar2", types := #[.enchantment], activatedAbilities := #[twoPickAb]
}

#guard
  -- 1a. `ckpt` continuation (`ckptCont? = some (.seq (+5) (.closeBatch origBid ...))`), paused batch (`origBid`),
  --     and `queuedLinkedExile` isolation during multi-departure `keptStream` replay + `restorePausedBatch (closeIfOrphaned := false)`:
  let gIso00 :=
    addPermanent (addPermanent (addPermanent (addPermanent g4 bear p3 p3) auraDef p2 p2) bear p0 p0) bear p0 p0
  let p3IsoBear := (gIso00.permanentsOf p3)[0]!
  let p2IsoAura := (gIso00.permanentsOf p2)[0]!
  let p0ExSrc := (gIso00.permanentsOf p0)[0]!
  let p0ExTarget := (gIso00.permanentsOf p0)[1]!
  let gIso0 := gIso00.exileUntilSourceLeaves (some p0ExSrc.id) p0ExTarget (cause := some testCause)
  let preExId := (gIso0.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!.id
  let origBid : BatchId := ⟨900⟩
  let origStartIdx := gIso0.events.size
  let gIso1 :=
    ((gIso0.logLookAtTop p0 1 (looked := gIso0.scryLookedIds p0 1)).createEffect
      (.layered (.objects #[p3IsoBear.id]) (.control p0) (.whileSourceOnBattlefield p2IsoAura.id))
      (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pauseBatch origBid (some testCause) none (some {
        objects := gIso0.objects, players := gIso0.players, effects := gIso0.activeEffects,
        pending := .scry p0 1, stack := gIso0.stack }),
      .queueLinkedExile #[preExId],
      .pending (.scry p0 1),
      .pushTask (.work (.closeBatch origBid origStartIdx)),
      .pushTask (.work (.gainLife p0 5 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let isoCkptIdx := gIso1.events.size
  let (gIso2, isoAb) := gIso1.putStackAbility p3IsoBear p0 (abilityEffect := some (Effect.gainLife 1))
  let isoProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := isoAb.id, original := isoAb
    originalSnapshot := gIso2.snapshot isoAb, kind := .activatedAbility
    sourceId := some p3IsoBear.id, resolutionCast := true
  }
  let gIso3 :=
    gIso2.changes #[
      .proposedSpell (some isoProp),
      .pending (.chooseX p0) ]
  let gIsoAfterP1 := mustApply gIso3 p1 .concede
  let gIsoAfterP2 := mustApply gIsoAfterP1 p2 .concede
  let isoSlice := gIsoAfterP2.events.extract isoCkptIdx gIsoAfterP2.events.size
  let isoP1Batch? :=
    (isoSlice.find? (fun e =>
      match e.change with | .rules (.player (.leftGame q)) => q == p1 | _ => false)).bind (·.batch)
  let isoP2Batch? :=
    (isoSlice.find? (fun e =>
      match e.change with | .rules (.player (.leftGame q)) => q == p2 | _ => false)).bind (·.batch)
  let scryId := (gIso0.scryLookedIds p0 1)[0]!
  let gIsoScryDone := mustApply gIsoAfterP2 p0 (.scry #[scryId] #[])
  let ckptIsolationOk :=
    isoP1Batch?.isSome && isoP2Batch?.isSome &&
    isoP1Batch? != some origBid && isoP2Batch? != some origBid && isoP1Batch? != isoP2Batch? &&
    gIsoAfterP2.proposedSpell.isNone &&
    gIsoAfterP2.pending == .scry p0 1 &&
    -- `preExId` from `ckpt.queuedLinkedExile` was NOT prematurely returned by `p1`/`p2`'s batches:
    (gIsoAfterP2.findObject? preExId).any (·.zone == .exile) &&
    gIsoAfterP2.queuedLinkedExile == #[preExId] &&
    gIsoAfterP2.currentBatch.map Prod.fst == some origBid &&
    -- Once `.scry p0 1` finishes, pre-proposal tasks run `+5`, close `origBid`, and return `preExId`!
    gIsoScryDone.currentBatch.isNone &&
    (gIsoScryDone.followMovedToZone? preExId (· == .battlefield)).isSome &&
    lifeGainsSince37i1 gIsoScryDone isoCkptIdx p0 == #[5]
  mustHold "1a.ckptIsolation" ckptIsolationOk &&
  mustHold "1.replay" (replayOk #[gIsoAfterP1]) &&
  mustHold "1.replay" (replayOk #[gIsoAfterP2]) &&
  mustHold "1.replay" (replayOk #[gIsoScryDone])

#guard
  -- 1b. Per-batch CR 610.3 `queuedLinkedExile` chronology (`[B1, return(L), B2]`),
  --     `.continueCheckpointReplay` pause chaining, and pre-proposal task preservation:
  let sacArtAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.hasType .artifact))], effect := Effect.gainLife 1
  }
  let altarDef : CardDef := {
    name := "P37i1 Altar", types := #[.enchantment], activatedAbilities := #[sacArtAb]
  }
  let gChr0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent (addPermanent g4 cageDef p1 p1) bear p2 p2) altarDef p2 p2)
          leyADef p0 p0)
        leyBDef p0 p0)
      bear p0 p0
  let p1Cage := (gChr0.permanentsOf p1)[0]!
  let p2Linked := (gChr0.permanentsOf p2).find? (·.name == bear.name) |>.get!
  let gChrSync0 :=
    ((addPermanent (gChr0.exileUntilSourceLeaves (some p1Cage.id) p2Linked (cause := some testCause)) altar2Def p2 p2).createEffect
      (.control p1Cage.id p0) (cause := some testCause))
  let p2Altar2 := (gChrSync0.permanentsOf p2).find? (·.name == altar2Def.name) |>.get!
  let gChrSync1 := gChrSync0.createEffect (.control p2Altar2.id p0) (cause := some testCause)
  let gChrStarted := mustApply gChrSync1 p0 (.activate p2Altar2.id 0)
  let ckptSyncIdx := gChrStarted.currentProposalCheckpoint?.get!.eventsSize
  let gChrAfterPick0 :=
    match gChrStarted.answerResolutionChoice p0 (.objects #[p1Cage.id]) with
    | .ok g => g
    | .error e => panic! e
  let gChrAfterP1 := mustApply gChrAfterPick0 p1 .concede
  let gChrAfterP2 := mustApply gChrAfterP1 p2 .concede
  let syncSlice := gChrAfterP2.events.extract ckptSyncIdx gChrAfterP2.events.size
  let b1Idx? := syncSlice.findIdx? (fun e =>
    match e.change with | .rules (.player (.leftGame q)) => q == p1 | _ => false)
  let retIdx? := syncSlice.findIdx? (fun e =>
    match e.change with
    | .rules (.zone (.moved prev _ .exile .battlefield ..)) => prev.name == bear.name && prev.owner == p2
    | _ => false)
  let b2Idx? := syncSlice.findIdx? (fun e =>
    match e.change with | .rules (.player (.leftGame q)) => q == p2 | _ => false)
  let b2RemovedFromBf := syncSlice.any (fun e =>
    match e.change with
    | .rules (.zone (.ceasedToExist obj)) => obj.name == bear.name && obj.owner == p2 && obj.zone == .battlefield
    | _ => false)
  let syncChronologyOk :=
    match b1Idx?, retIdx?, b2Idx? with
    | some i1, some ir, some i2 =>
      i1 < ir && ir < i2 && b2RemovedFromBf && gChrAfterP2.proposedSpell.isNone
    | _, _, _ => false
  mustHold "1b.syncChronology" syncChronologyOk &&
  mustHold "1.replay" (replayOk #[gChrAfterP1]) &&
  mustHold "1.replay" (replayOk #[gChrAfterP2])

#guard
  -- Paused `.continueCheckpointReplay` + single execution of pre-proposal task (`+9`):
  let gPauseBase0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent (addPermanent g4 cageDef p1 p1) altar2Def p2 p2) leyADef p0 p0)
        leyBDef p0 p0)
      bear p0 p0
  let p1PauseCage := (gPauseBase0.permanentsOf p1)[0]!
  let p2PauseAltar := (gPauseBase0.permanentsOf p2)[0]!
  let p0Victim := (gPauseBase0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let chrLeyA := (gPauseBase0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let chrLeyB := (gPauseBase0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let cRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some chrLeyA, counterKind := some .plusOnePlusOne }
  let cRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some chrLeyB, counterKind := some .plusOnePlusOne }
  let gPause0 :=
    ((((((gPauseBase0.exileUntilSourceLeaves (some p1PauseCage.id) p0Victim (cause := some testCause)).createEffect
      (.control p1PauseCage.id p0) (cause := some testCause)).createEffect
      (.control p2PauseAltar.id p0) (cause := some testCause)).createEffect
      (.replacement {
        id := cRidA, source := some chrLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := cRidB, source := some chrLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 9 (some testCause))),
      .pushProposalScope p0 .activatedAbility ])
  let pauseCkptIdx := gPause0.events.size
  let gPause1 := gPause0.change (.beginProposalAction .costAction)
  let (gPause2, pauseAb) := gPause1.putStackAbility p2PauseAltar p0 (abilityEffect := some (Effect.gainLife 1))
  let sacCause := some (EventCause.costPayment .sacrifice p0 (some pauseAb.id))
  -- Sacrifice `p1PauseCage` inside `.costAction` batch so `queuedLinkedExile` flushes and pauses on `cRidA`/`cRidB`:
  let gPauseSac :=
    gPause2.withBatch sacCause fun g =>
      g.sacrificeToGraveyard (g.object! p1PauseCage.id) "sac" (cause := sacCause)
  let gPauseRet := mustApply gPauseSac p0 (.chooseReplacement cRidA)
  let pauseProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := pauseAb.id, original := pauseAb
    originalSnapshot := gPauseRet.snapshot pauseAb, kind := .activatedAbility
    sourceId := some p2PauseAltar.id, resolutionCast := true
  }
  let gPauseReady :=
    (gPauseRet.changes #[.proposedSpell (some pauseProp), .pending (.chooseX p0)]).change .endProposalAction
  let gPauseP1 := mustApply gPauseReady p1 .concede
  let gPauseP2 := mustApply gPauseP1 p2 .concede
  let pausedBeforeB2 :=
    gPauseP2.sbaPaused &&
    !(gPauseP2.events.extract pauseCkptIdx gPauseP2.events.size).any (fun e =>
      match e.change with | .rules (.player (.leftGame q)) => q == p2 | _ => false)
  let gPauseDone := mustApply gPauseP2 p0 (.chooseReplacement cRidB)
  let pSlice := gPauseDone.events.extract pauseCkptIdx gPauseDone.events.size
  let pb1? := pSlice.findIdx? (fun e =>
    match e.change with | .rules (.player (.leftGame q)) => q == p1 | _ => false)
  let pret? := pSlice.findIdx? (fun e =>
    match e.change with
    | .rules (.zone (.moved prev _ .exile .battlefield ..)) => prev.owner == p0 && prev.name == bear.name
    | _ => false)
  let pb2? := pSlice.findIdx? (fun e =>
    match e.change with | .rules (.player (.leftGame q)) => q == p2 | _ => false)
  let pauseReplayAndDropOk :=
    pausedBeforeB2 &&
    (match pb1?, pret?, pb2? with
     | some i1, some ir, some i2 => i1 < ir && ir < i2
     | _, _, _ => false) &&
    gPauseDone.proposedSpell.isNone &&
    (gPauseDone.permanentsOf p0).any (fun o => o.name == bear.name && o.status.plusOnePlusOne == 3) &&
    lifeGainsSince37i1 gPauseDone pauseCkptIdx p0 == #[9]
  mustHold "1b.pauseReplayAndDrop" pauseReplayAndDropOk &&
  mustHold "1.replay" (replayOk #[gPauseP1]) &&
  mustHold "1.replay" (replayOk #[gPauseP2]) &&
  mustHold "1.replay" (replayOk #[gPauseDone])

#guard
  -- 1c. `runPostCastCleanup` runs BEFORE `ckptPending` on reversal so multi-card
  --     `.cascadeBottom` opens `Pending.resolveRandom (.orderInto ...)` and chains `.restorePending ckptPending`:
  let gClean00 :=
    insertObject
      (addPermanent
        (addPermanent
          (addPermanent (addPermanent (addPermanent g4 bear p3 p3) auraDef p1 p1) bear p0 p0)
          bear p0 p0)
        bear p0 p0)
      bear p0 .exile
  let cOuterCard := (gClean00.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!
  let p0Bears := gClean00.permanentsOf p0
  let (gClean0a, cCardId) := gClean00.move p0Bears[0]!.id .exile (cause := some testCause)
  let (gClean0b, cOther1) := gClean0a.move p0Bears[1]!.id .exile (cause := some testCause)
  let (gClean0, cOther2) := gClean0b.move p0Bears[2]!.id .exile (cause := some testCause)
  let p3CleanBear := (gClean0.permanentsOf p3)[0]!
  let p1CleanAura := (gClean0.permanentsOf p1)[0]!
  let outerPrompt : Pending := .resolutionChoice p0 (.castDuringResolution { eligible := #[cOuterCard.id], withoutPaying := true })
  let gClean1 :=
    (gClean0.createEffect (.layered (.objects #[p3CleanBear.id]) (.control p0) (.whileSourceOnBattlefield p1CleanAura.id))
      (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pending outerPrompt,
      .postCastCleanup (some (.cascadeBottom p0 cCardId #[cOther1, cOther2])),
      .pushProposalScope p0 .activatedAbility ]
  let (gClean2, cleanAb) := gClean1.putStackAbility p3CleanBear p0 (abilityEffect := some (Effect.gainLife 1))
  let cleanProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := cleanAb.id, original := cleanAb
    originalSnapshot := gClean2.snapshot cleanAb, kind := .activatedAbility
    sourceId := some p3CleanBear.id, resolutionCast := true
  }
  let gCleanReady := gClean2.changes #[.proposedSpell (some cleanProp), .pending (.chooseX p0)]
  let gCleanAborted :=
    match gCleanReady.apply p1 .concede with
    | .ok g => g
    | .error e => panic! e
  let orderOpenedFirst :=
    match gCleanAborted.pending with
    | .resolveRandom (.orderInto ids (.library q) _) => q == p0 && ids.size == 3
    | _ => false
  let gCleanOrdered := mustApply gCleanAborted p0 (.supplyOrder #[cCardId, cOther1, cOther2])
  let postCastCleanupBeforePendingOk :=
    orderOpenedFirst &&
    gCleanOrdered.pending == outerPrompt
  mustHold "1c.postCastCleanupBeforePending" postCastCleanupBeforePendingOk &&
  mustHold "1.replay" (replayOk #[gCleanAborted]) &&
  mustHold "1.replay" (replayOk #[gCleanOrdered])

#guard
  -- 1d. Inter-departure `nonDepBatches`: `p1` departs -> `p0` opens reversible mana batch pausing on
  --     `.chooseReplacement` -> `p2` departs -> `p0` finishes `.chooseReplacement` -> `p3` departs (aborting):
  let petalDef : CardDef := { name := "P37i1 Petal", types := #[.artifact], activatedAbilities := #[ActivatedAbility.manaTapSacrificeAnyColor] }
  let rgInstDef : CardDef := {
    name := "P37i1 RG Instant", manaCost := ⟨#[.colored .red, .colored .green]⟩, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let p4 : PlayerId := ⟨4⟩
  let g5 := g4.change (.addPlayer { id := p4, name := "Chandra" })
  let gInter0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent g5 petalDef p0 p0) leyADef p0 p0) leyBDef p0 p0)
      rgInstDef p3 .exile
  let iPetId := (gInter0.permanentsOf p0).find? (·.name == petalDef.name) |>.get!.id
  let iLeyA := (gInter0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let iLeyB := (gInter0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let p3SpellId := (gInter0.objects.filter (fun o => o.zone == .exile && o.owner == p3))[0]!.id
  let iRidA : ReplacementId := { kind := .exileOppDeath, object := some iLeyA }
  let iRidB : ReplacementId := { kind := .exileOppDeath, object := some iLeyB }
  let gInter1 :=
    (((gInter0.createEffect (.permission p0 (.playFromExile p3SpellId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.replacement {
        id := iRidA, source := some iLeyA, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard (some iPetId) false }) (cause := some testCause)).createEffect
      (.replacement {
        id := iRidB, source := some iLeyB, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfGraveyard (some iPetId) false }) (cause := some testCause))
  let gInterCast := mustApply gInter1 p0 (.cast p3SpellId)
  let gInterAfterP1 := mustApply gInterCast p1 .concede
  let gInterManaPaused := mustApply gInterAfterP1 p0 (.tapForMana iPetId (.colored .red))
  let gInterAfterP2 := mustApply gInterManaPaused p2 .concede
  let gInterManaDone := mustApply gInterAfterP2 p0 (.chooseReplacement iRidA)
  let gInterAborted := mustApply gInterManaDone p3 .concede
  let interDepManaReversedOk :=
    (gInterManaDone.player p0).manaPool.red == 1 &&
    (gInterAborted.player p1).leftTheGame &&
    (gInterAborted.player p2).leftTheGame &&
    (gInterAborted.player p3).leftTheGame &&
    gInterAborted.proposedSpell.isNone &&
    gInterAborted.proposalCheckpoints.isEmpty &&
    (gInterAborted.player p0).manaPool.total == 0 &&
    (gInterAborted.permanentsOf p0).any (fun o => o.id == iPetId && !o.status.tapped)
  mustHold "1d.interDepManaReversed" interDepManaReversedOk &&
  mustHold "1.replay" (replayOk #[gInterAfterP1]) &&
  mustHold "1.replay" (replayOk #[gInterManaPaused]) &&
  mustHold "1.replay" (replayOk #[gInterAfterP2]) &&
  mustHold "1.replay" (replayOk #[gInterManaDone]) &&
  mustHold "1.replay" (replayOk #[gInterAborted])

end Part7G5

end Phase37Item1EventAlignment

/-! ### Phase 37 Item 2: `Decisions.reverseOrResumePopped` alignment, `.restorePending` `shouldSplitBatch` LIFO split, multi-departure `saved?` clearing, and `.chooseLegend` / pre-SBA flush continuations -/
section Phase37Item2EventAlignment

private def lifeGainsSince37i2 (g : Game) (startIdx : Nat) (p : PlayerId) : Array Nat :=
  (g.events.extract startIdx g.events.size).filterMap fun e =>
    match e.change with
    | .rules (.life (.gained q amt)) => if q == p then some amt else none
    | _ => none

namespace Part7G6

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def auraDef : CardDef := { name := "P37i2 Aura", types := #[.enchantment] }

private def leyADef : CardDef := { name := "P37i2 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P37i2 LeyB", types := #[.enchantment] }

private def morphDef2 : CardDef := {
  creature "P37i2 Morph" ManaCost.empty #[.human] 2 2 with keywords := #[.morph CostSpec.empty]
}

#guard
  -- 2a(i). Proposal-scope reversal preserves pre-proposal tasks (`+3`), discards proposal-internal
  --        tasks (`+88`), and sequences `ckptPending` (`.mayCastCards`) AFTER departure work (`+4`)
  --        and BEFORE pre-proposal tasks (`+3` / `+8`):
  let gRr00 := insertObject (addPermanent (addPermanent g4 morphDef2 p0 p0) bear p0 p0) bear p0 .exile
  let rrMorphInitId := (gRr00.permanentsOf p0).find? (fun (o : GameObject) => o.name == morphDef2.name) |>.get!.id
  let gRr0 := setFaceDown gRr00 rrMorphInitId true
  let rrMorph := gRr0.object! rrMorphInitId
  let rrExCard := (gRr0.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!
  let rrOuterPrompt : Pending := .resolutionChoice p0 (.castDuringResolution { eligible := #[rrExCard.id], withoutPaying := true })
  let gRr1 :=
    gRr0.changes #[
      .pushContinuationFrame {},
      .pending rrOuterPrompt,
      .pushTask (.work (.gainLife p0 3 (some testCause))),
      .pushProposalScope p0 .turnFaceUp ]
  let rrProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := rrMorph.id, original := rrMorph
    originalSnapshot := gRr1.snapshot rrMorph, kind := .turnFaceUp
    sourceId := some rrMorph.id, resolutionCast := true
  }
  let gRr3 :=
    ((gRr1.changes #[
      .proposedSpell (some rrProp),
      .pending .none ]).record
      (GameEvent.playerLeftGame gRr1.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))).record
      (GameEvent.playerLeftGame gRr1.turnNumber p2 (cause := some (.gameRule .playerLeftGame)))
  let gRrStolen := gRr3.createEffect (.control rrMorph.id p2) (cause := some testCause)
  let gRrResumed :=
    (gRrStolen.changes #[
      .pushTask (.work (.gainLife p0 88 (some testCause))),
      .pushTask (.work (.restorePending (.resolutionChoice p0 (.payProposalCost rrMorph.id (.costPicks #[.custom CostSpec.tapUntappedCreature.items[0]!] false))) none #[p1, p2])),
      .pushTask (.work (.gainLife p0 4 (some testCause))) ]).runUntilIdleOrPrompt 0
  -- Departure work (`+4`) ran BEFORE `rrOuterPrompt` reopened; pre-proposal `+3` waits behind `rrOuterPrompt`;
  -- and aborted proposal-tail `+88` never ran!
  let rrBeforeDeclineOk :=
    gRrResumed.proposedSpell.isNone &&
    gRrResumed.pending == rrOuterPrompt &&
    lifeGainsSince37i2 gRrResumed 0 p0 == #[4]
  let gRrFinished := (mustApply gRrResumed p0 .decline).runUntilIdleOrPrompt 0
  -- Also verify pre-proposal `+8` behind `rrOuterPrompt`: `+4` -> `rrOuterPrompt` -> `+8`:
  let gRrUncons1 :=
    gRr0.changes #[
      .pushContinuationFrame {},
      .pending rrOuterPrompt,
      .pushTask (.work (.gainLife p0 8 (some testCause))),
      .pushProposalScope p0 .turnFaceUp ]
  let rrUnconsProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := rrMorph.id, original := rrMorph
    originalSnapshot := gRrUncons1.snapshot rrMorph, kind := .turnFaceUp
    sourceId := some rrMorph.id, resolutionCast := true
  }
  let gRrUnconsStolen :=
    ((gRrUncons1.changes #[
      .proposedSpell (some rrUnconsProp),
      .pending .none ]).record
      (GameEvent.playerLeftGame gRrUncons1.turnNumber p2 (cause := some (.gameRule .playerLeftGame)))).createEffect
      (.control rrMorph.id p2) (cause := some testCause)
  let gRrUnconsResumed :=
    (gRrUnconsStolen.changes #[
      .pushTask (.work (.restorePending (.resolutionChoice p0 (.payProposalCost rrMorph.id (.costPicks #[.custom CostSpec.tapUntappedCreature.items[0]!] false))) none #[p2])),
      .pushTask (.work (.gainLife p0 4 (some testCause))) ]).runUntilIdleOrPrompt 0
  let gRrUnconsFinished := (mustApply gRrUnconsResumed p0 .decline).runUntilIdleOrPrompt 0
  let reverseOrResumeSomeOk :=
    rrBeforeDeclineOk &&
    lifeGainsSince37i2 gRrFinished 0 p0 == #[4, 3] &&
    gRrUnconsResumed.pending == rrOuterPrompt &&
    lifeGainsSince37i2 gRrUnconsResumed 0 p0 == #[4] &&
    lifeGainsSince37i2 gRrUnconsFinished 0 p0 == #[4, 8] &&
    replayOk #[gRrUnconsResumed, gRrUnconsFinished]
  mustHold "2a.reverseOrResumeSome" reverseOrResumeSomeOk &&
  mustHold "2.replay" (replayOk #[gRrResumed]) &&
  mustHold "2.replay" (replayOk #[gRrFinished])

#guard
  -- 2a(ii). Proposal-scope reversal discards proposal-internal `+77` and runs pre-proposal `+5` below `.proposalScope`:
  let gRn00 := addPermanent (addPermanent g4 morphDef2 p0 p0) bear p0 p0
  let rnMorphInitId := (gRn00.permanentsOf p0).find? (fun (o : GameObject) => o.name == morphDef2.name) |>.get!.id
  let gRn0 := setFaceDown gRn00 rnMorphInitId true
  let rnMorph := gRn0.object! rnMorphInitId
  let gRn1 :=
    gRn0.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 5 (some testCause))),
      .pushProposalScope p0 .turnFaceUp ]
  let rnProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := rnMorph.id, original := rnMorph
    originalSnapshot := gRn1.snapshot rnMorph, kind := .turnFaceUp
    sourceId := some rnMorph.id, resolutionCast := true
  }
  let gRn3 :=
    (((gRn1.changes #[.proposedSpell (some rnProp), .pending .none]).record
      (GameEvent.playerLeftGame gRn1.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))).createEffect
      (.control rnMorph.id p2) (cause := some testCause)).changes #[
      .pushTask (.work (.gainLife p0 77 (some testCause))),
      .pushTask (.work (.restorePending (.resolutionChoice p0 (.payProposalCost rnMorph.id (.costPicks #[.custom CostSpec.tapUntappedCreature.items[0]!] false))) none #[p1])) ]
  let gRnDone := gRn3.runUntilIdleOrPrompt 0
  let reverseOrResumeNoneOk :=
    gRnDone.proposedSpell.isNone &&
    lifeGainsSince37i2 gRnDone 0 p0 == #[5]
  -- 2b. `.restorePending` `shouldSplitBatch` inserts below `.closeBatch` when `rewindProposal == true`,
  --     so batch work (`+6`) and `.closeBatch` finish BEFORE rewinding and draining pre-proposal `+9` (`#[6, 9]`):
  let gSp0 := addPermanent (addPermanent g4 bear p3 p3) auraDef p2 p2
  let spBear := (gSp0.permanentsOf p3)[0]!
  let spAura := (gSp0.permanentsOf p2)[0]!
  let gSp1 :=
    (gSp0.createEffect (.layered (.objects #[spBear.id]) (.control p0) (.whileSourceOnBattlefield spAura.id))
      (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 9 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gSp2, spAb) := gSp1.putStackAbility spBear p0 (abilityEffect := some (Effect.gainLife 1))
  let spProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := spAb.id, original := spAb
    originalSnapshot := gSp2.snapshot spAb, kind := .activatedAbility
    sourceId := some spBear.id, resolutionCast := true
  }
  let splitBid : BatchId := ⟨910⟩
  let gSpAfterP2 :=
    (gSp2.changes #[.proposedSpell (some spProp), .pending .none]).record
      (GameEvent.playerLeftGame gSp2.turnNumber p2 (cause := some (.gameRule .playerLeftGame)))
  let splitStartIdx := gSpAfterP2.events.size
  let gSpSplitReady :=
    gSpAfterP2.changes #[
      .pauseBatch splitBid (some (.gameRule .playerLeftGame)) (some splitStartIdx) (some {
        objects := gSpAfterP2.objects, players := gSpAfterP2.players, effects := gSpAfterP2.activeEffects,
        pending := .chooseReplacement p2 #[], stack := gSpAfterP2.stack }),
      .pushTask (.work (.closeBatch splitBid splitStartIdx)),
      .pushTask (.work (.gainLife p0 6 (some testCause))),
      .pushTask (.work (.restorePending .none none #[p2] (rewindProposal := true))) ]
  let gSpDrained := gSpSplitReady.runUntilIdleOrPrompt 0
  let shouldSplitLifoOk :=
    gSpDrained.proposedSpell.isNone &&
    gSpDrained.currentBatch.isNone &&
    lifeGainsSince37i2 gSpDrained 0 p0 == #[6, 9]
  mustHold "2a.reverseOrResumeNone" reverseOrResumeNoneOk &&
  mustHold "2.replay" (replayOk #[gRnDone]) &&
  mustHold "2b.shouldSplitLifo" shouldSplitLifoOk &&
  mustHold "2.replay" (replayOk #[gSpDrained])

#guard
  -- 2c. Multi-departure loop (`leavePlayersWhoLostCore`) clearing `saved?` proposal prompt when subsequent
  --     departing player aborts `p0`'s proposal:
  let gMd0 :=
    addPermanent
      (addPermanent
        (addPermanent (addPermanent (addPermanent g4 bear p3 p3) auraDef p2 p2) bear p1 p1)
        leyADef p0 p0)
      leyBDef p0 p0
  let mdBear := (gMd0.permanentsOf p3)[0]!
  let mdAura := (gMd0.permanentsOf p2)[0]!
  let mdP1Perm := (gMd0.permanentsOf p1)[0]!
  let mdLeyA := (gMd0.permanentsOf p0).find? (fun (o : GameObject) => o.name == leyADef.name) |>.get!.id
  let mdLeyB := (gMd0.permanentsOf p0).find? (fun (o : GameObject) => o.name == leyBDef.name) |>.get!.id
  let mdRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some mdLeyA, counterKind := some .plusOnePlusOne }
  let mdRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some mdLeyB, counterKind := some .plusOnePlusOne }
  let p0Link := addPermanent gMd0 bear p0 p0
  let p0LinkBear := (p0Link.permanentsOf p0).find? (fun (o : GameObject) => o.name == bear.name) |>.get!
  let gMd1 :=
    ((((p0Link.exileUntilSourceLeaves (some mdP1Perm.id) p0LinkBear (cause := some testCause)).createEffect
      (.layered (.objects #[mdBear.id]) (.control p0) (.whileSourceOnBattlefield mdAura.id))
      (cause := some testCause)).createEffect
      (.replacement {
        id := mdRidA, source := some mdLeyA, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := mdRidB, source := some mdLeyB, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)).change
      (.pushProposalScope p0 .activatedAbility)
  let (gMd2, mdAb) := gMd1.putStackAbility mdBear p0 (abilityEffect := some (Effect.gainLife 1))
  let mdProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := mdAb.id, original := mdAb
    originalSnapshot := gMd2.snapshot mdAb, kind := .activatedAbility, sourceId := some mdBear.id
  }
  -- `p2` is at 0 life while `p1` concedes: `p1` leaves first (stashing `saved? = some (.chooseX p0)` and
  -- pausing on `mdRidA`/`mdRidB`), then once `mdRidA` is chosen `checkSBACountedWithLeaves` processes `p2` at 0 life
  -- via `leavePlayersWhoLostCore (savedIn := some (.chooseX p0))`, where `p2`'s departure aborts `mdProp` and clears `saved?`:
  let gMdZeroP2 :=
    (gMd2.changes #[.proposedSpell (some mdProp), .pending (.chooseX p0)]).loseLife p2 20 (cause := some testCause)
  let gMdSbaPaused := mustApply gMdZeroP2 p1 .concede
  let gMdResolved := mustApply gMdSbaPaused p0 (.chooseReplacement mdRidA)
  let multiDepSavedClearOk :=
    gMdSbaPaused.sbaPaused &&
    (gMdResolved.player p1).leftTheGame &&
    (gMdResolved.player p2).leftTheGame &&
    gMdResolved.proposedSpell.isNone &&
    gMdResolved.proposalCheckpoints.isEmpty &&
    gMdResolved.pending == Pending.none
  mustHold "2c.multiDepSavedClear" multiDepSavedClearOk &&
  mustHold "2.replay" (replayOk #[gMdSbaPaused]) &&
  mustHold "2.replay" (replayOk #[gMdResolved])

#guard
  -- 2d. Pre-SBA flush `.sbaFixpoint` chaining, `finishAndGrantPriority` `.chooseLegend` priority driver,
  --     and `afterWardResolved` `.chooseLegend` chaining:
  -- 2d(i) `checkSBA` flushes dismissed paused batch that opens `.chooseReplacement`, chaining `.sbaFixpoint`
  --       so 0-toughness creature dies once `.chooseReplacement` is answered:
  let zeroDef : CardDef := creature "P37i2 Zero" ManaCost.empty #[.spirit] 0 0
  let gFl0 :=
    addPermanent
      (addPermanent (addPermanent (addPermanent g4 bear p1 p1) bear p0 p0) leyADef p0 p0)
      leyBDef p0 p0
  let flJail := (gFl0.permanentsOf p1)[0]!
  let flVic := (gFl0.permanentsOf p0).find? (fun (o : GameObject) => o.name == bear.name) |>.get!
  let flLeyA := (gFl0.permanentsOf p0).find? (fun (o : GameObject) => o.name == leyADef.name) |>.get!.id
  let flLeyB := (gFl0.permanentsOf p0).find? (fun (o : GameObject) => o.name == leyBDef.name) |>.get!.id
  let flRidA : ReplacementId := { kind := .entersWithExtraCounters, object := some flLeyA, counterKind := some .plusOnePlusOne }
  let flRidB : ReplacementId := { kind := .entersWithExtraCounters, object := some flLeyB, counterKind := some .plusOnePlusOne }
  let flBid : BatchId := ⟨920⟩
  let gFlBase :=
    addPermanent
      (((gFl0.exileUntilSourceLeaves (some flJail.id) flVic (cause := some testCause)).createEffect
        (.replacement {
          id := flRidA, source := some flLeyA, controller := some p0, affectedPlayer := p0,
          kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
        (.replacement {
          id := flRidB, source := some flLeyB, controller := some p0, affectedPlayer := p0,
          kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause))
      zeroDef p0 p0
  let gFlLeft := gFlBase.record (GameEvent.playerLeftGame gFlBase.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))
  let flExiledId := (gFlLeft.objects.filter (fun (o : GameObject) => o.zone == .exile && o.owner == p0))[0]!.id
  let gFlPaused :=
    gFlLeft.changes #[
      .pushContinuationFrame {},
      .pauseBatch flBid (some testCause) none (some {
        objects := gFlLeft.objects, players := gFlLeft.players, effects := gFlLeft.activeEffects,
        pending := .chooseReplacement p1 #[], stack := gFlLeft.stack }),
      .queueLinkedExile #[flExiledId],
      .pushTask (.work (.closeBatch flBid gFlLeft.events.size)) ]
  let gFlSba1 := gFlPaused.checkSBA
  let gFlSbaDone := mustApply gFlSba1 p0 (.chooseReplacement flRidA)
  let preSbaFlushChainsCheckSbaOk :=
    gFlSba1.sbaPaused &&
    (gFlSba1.permanentsOf p0).any (fun (o : GameObject) => o.name == zeroDef.name) &&
    !(gFlSbaDone.permanentsOf p0).any (fun (o : GameObject) => o.name == zeroDef.name)
  -- 2d(ii) `finishAndGrantPriority p1` preserves `.driver (.receivePriority p1)` when drain opens `.chooseLegend`:
  let legDef : CardDef := { bear with name := "P37i2 Legend", supertypes := #[.legendary] }
  let gFg0 := addPermanent (addPermanent g4 legDef p0 p0) legDef p0 p0
  let legs := gFg0.permanentsOf p0
  let gFg1 :=
    (gFg0.changes #[
      .pushContinuationFrame {},
      .pushTask (.sbaFixpoint {}) ]).finishAndGrantPriority p1
  let gFgKept := mustApply gFg1 p0 (.keepLegend legs[0]!.id)
  let finishGrantLegendPrioOk :=
    (match gFg1.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
    gFg1.queuedPriorityRecipient? == some p1 &&
    gFgKept.priority == p1
  -- 2d(iii) `afterWardResolved` chains `.driver .afterWard` below `.sbaFixpoint` when draining opens `.chooseLegend`:
  let gWd0 := addPermanent (addPermanent g4 legDef p0 p0) legDef p0 p0
  let wdLegs := gWd0.permanentsOf p0
  let gWd1 :=
    (gWd0.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 4 (some testCause))),
      .pushTask (.sbaFixpoint {}) ]).afterWardResolved
  let gWdKept := mustApply gWd1 p0 (.keepLegend wdLegs[0]!.id)
  let afterWardLegendOk :=
    (match gWd1.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
    gWdKept.pending == Pending.none &&
    (gWdKept.player p0).life == (24 : Int)
  mustHold "2d.preSbaFlushChainsCheckSba" preSbaFlushChainsCheckSbaOk &&
  mustHold "2.replay" (replayOk #[gFlSba1]) &&
  mustHold "2.replay" (replayOk #[gFlSbaDone]) &&
  mustHold "2d.finishGrantLegendPrio" finishGrantLegendPrioOk &&
  mustHold "2.replay" (replayOk #[gFg1]) &&
  mustHold "2.replay" (replayOk #[gFgKept]) &&
  mustHold "2d.afterWardLegend" afterWardLegendOk &&
  mustHold "2.replay" (replayOk #[gWd1]) &&
  mustHold "2.replay" (replayOk #[gWdKept])

end Part7G6

end Phase37Item2EventAlignment

end Mtg.Engine.EventTests
