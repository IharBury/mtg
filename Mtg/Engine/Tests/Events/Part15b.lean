import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests


section Phase49Item4EventAlignment

namespace Part15G4

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := emptyHand (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })) p0

#guard
  -- 4a(i)-(ii). `availableManaExceptIds` unrestricted selection, `hasUsableNonPlainManaAbility` reserved sources,
  --             and `Casting.hasCostPreservingPaymentSubset` Vehicle `prop.sourceId` `equivKey` (>20 sources):
  let dragonRockDef : CardDef := {
    name := "P49i4 DragonLantern"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .red, .const 1)]) (restriction := some .dragonSpell)]
  }
  let lanternGrantDef : CardDef := {
    name := "P49i4 ChromaticOrb"
    types := #[.artifact]
    staticAbilities := #[.grantLandsTapAnyColor]
  }
  let gAvail0 := addPermanent (addPermanent g3 dragonRockDef p0 p0) lanternGrantDef p0 p0
  let availPaysGreen := (gAvail0.availableMana p0).canPay { symbols := #[.colored .green] }
  let tapCreatureManaArtDef : CardDef := {
    name := "P49i4 SpringleafDrum"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .tapObjects (.exact 1) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
      effect := { body := Instruction.addSimpleMana #[.colored .blue] }
    }]
  }
  let gDrum0 := addPermanent (addPermanent g3 tapCreatureManaArtDef p0 p0) bear p0 p0
  let bearDrumId := (gDrum0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let drumUsableFree := gDrum0.hasUsableNonPlainManaAbility p0
  let dummyPropReservingBear : ProposedSpell := {
    caster := p0
    spellId := bearDrumId
    original := gDrum0.object! bearDrumId
    cost := ManaCost.ofGeneric 1
    teamworkCreatures := #[bearDrumId]
  }
  let gDrumReserved := gDrum0.change (.proposedSpell (some dummyPropReservingBear))
  let drumBlockedWhenReserved := !gDrumReserved.hasUsableNonPlainManaAbility p0 (prop? := some dummyPropReservingBear)
  let animVehicleManaDef : CardDef := {
    creature "P49i4 ManaSkiff" ManaCost.empty #[.vehicle] 3 3 with
    types := #[.artifact, .creature]
    keywords := #[Keyword.haste]
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 20), .tapObjects (.totalPowerAtLeast (.const 3)) (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])]
        effect := Effect.gainLife 2 },
      ActivatedAbility.manaAbility (.sequence #[(.colorless, .const 1)])
    ]
  }
  let onePowManaElfDef : CardDef := {
    llanowarElves with
    name := "P49i4 QuickElf"
    power := some (.fixed 1)
    toughness := some (.fixed 1)
    keywords := #[Keyword.haste]
  }
  let gSkiff0 :=
    Id.run do
      let mut g := addPermanent g3 animVehicleManaDef p0 p0
      for _ in [0:22] do
        g := addPermanent g onePowManaElfDef p0 p0
      return g
  let skiffId := (gSkiff0.permanentsOf p0).find? (·.name == animVehicleManaDef.name) |>.get!.id
  let gSkiffProp := mustApply gSkiff0 p0 (.activate skiffId 0)
  let skiffProp := gSkiffProp.proposedSpell.get!
  let skiffSubsetPreserves3Elves :=
    gSkiffProp.hasCostPreservingPaymentSubset ManaPool.empty (ManaCost.ofGeneric 20)
      (gSkiffProp.manaSourcesForProposed p0 skiffProp) (gSkiffProp.proposedManaSpend skiffProp)
      (prop? := some (p0, skiffProp))
  mustHold "4a_availUnrestrictedAndNonPlainReserved"
    (availPaysGreen && drumUsableFree && drumBlockedWhenReserved) &&
  mustHold "4a_vehiclePropSourceEquivKey" skiffSubsetPreserves3Elves &&
  mustHold "4.replay" (replayOk #[gSkiffProp])

#guard
  -- 4a(iii)-(iv). `Agent.payGenericOrTapFirstSource` `.mountainExtraRed` & `Agent` `.chooseX` cost reduction / `.combination`:
  let restrictedMtnOrbDef : CardDef := {
    name := "P49i4 SpellMountainOrb"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.manaAbility (.oneOf .anyColor (.const 1)) (restriction := some .instantOrSorcery)]
  }
  let gMtnOrb0 := addPermanent g3 restrictedMtnOrbDef p0 p0
  let mtnOrbId := (gMtnOrb0.permanentsOf p0)[0]!.id
  let gMtnOrb1 :=
    (gMtnOrb0.createEffect
      (.layered (.objects #[mtnOrbId]) (.types .add #[] #[.mountain] #[]) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.playerRule p0 (.mountainExtraRed 1) .untilEndOfTurn) (cause := some testCause)
  let payGen (q : PlayerId) (n : Nat) : Pending :=
    .resolutionChoice q (.chooseBool s!"may pay \{{n}}"
      (cost? := some (CostSpec.ofGeneric n))
      (defaultAns := .payManaForAgent) (kind := .interp true none))
  let gMayPay1 := gMtnOrb1.change (.pending (payGen p0 1))
  let gMayPay2 := gMtnOrb1.change (.pending (payGen p0 2))
  let agPicksTruePeak :=
    (match Agent.choose gMayPay1 p0 with
     | some (.tapForMana id _) => id == mtnOrbId
     | _ => false) &&
    (match Agent.choose gMayPay2 p0 with
     | some .decline => true
     | _ => false)
  let xSorcDef : CardDef := {
    name := "P49i4 MindBlaze"
    manaCost := { symbols := #[.x] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gRedX0 :=
    insertObject (g3.grantTypeCostLessThisTurn p0 .sorcery 1) xSorcDef p0 (.hand p0)
  let gRedXProp := mustApply gRedX0 p0 (.cast (gRedX0.player p0).hand.back!)
  let redXChoseOne :=
    match Agent.choose gRedXProp p0 with | some (.chooseX 1) => true | _ => false
  let urComboLandDef : CardDef := {
    name := "P49i4 SteamFalls"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.combination (.explicit #[.colored .blue, .colored .red]) (.const 2))]
  }
  let xUrSorcDef : CardDef := {
    name := "P49i4 SteamX"
    manaCost := { symbols := #[.x, .colored .blue, .colored .red] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gComboX0 :=
    insertObject (addPermanent (addPermanent g3 urComboLandDef p0 p0) forest p0 p0) xUrSorcDef p0 (.hand p0)
  let gComboXProp := mustApply gComboX0 p0 (.cast (gComboX0.player p0).hand.back!)
  let comboXChoseOne :=
    match Agent.choose gComboXProp p0 with | some (.chooseX 1) => true | _ => false
  mustHold "4a_restrictedMountainExtraRedTapPick" agPicksTruePeak &&
  mustHold "4a_chooseXCostReducedAndCombination" (redXChoseOne && comboXChoseOne)

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 4b(i) & 4b(iii). `chosenX` across trigger / tapAndStun / createTokens & `Event.isTreasureSourceInLog`:
  let xEtbLifeDef : CardDef := {
    creature "P49i4 XHydraLifegiver" { symbols := #[.x] } #[.hydra] 2 2 with
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .thisEnters { body := Instruction.gainLife .chosenX }
    ]
  }
  let gXEtb0 := (insertObject g3 xEtbLifeDef p0 (.hand p0)).addMana p0 .colorless 4
  let gXEtbCast :=
    mustApply (mustApply (mustApply gXEtb0 p0 (.cast (gXEtb0.player p0).hand.back!)) p0 (.chooseX 4)) p0 .pay
  let gXEtbEntered := mustApply (mustApply (mustApply gXEtbCast p0 .pass) p1 .pass) p2 .pass
  let gXEtbResolved := mustApply (mustApply (mustApply gXEtbEntered p0 .pass) p1 .pass) p2 .pass
  let stunRodDef : CardDef := {
    name := "P49i4 StunWand"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana { symbols := #[.x] }]
      effect := { targets := .creature, body := Instruction.tapAndStun (.target 0) .chosenX }
    }]
  }
  let gStun0 := (addPermanent (addPermanent g3 stunRodDef p0 p0) bear p1 p1).addMana p0 .colorless 3
  let wandId := (gStun0.permanentsOf p0).find? (·.name == stunRodDef.name) |>.get!.id
  let p1BearId := (gStun0.permanentsOf p1)[0]!.id
  let gStunAct :=
    mustApply (mustApply (mustApply (mustApply gStun0 p0 (.activate wandId 0)) p0 (.chooseX 3)) p0 (.target (.permanent p1BearId))) p0 .pay
  let gStunResolved := mustApply (mustApply (mustApply gStunAct p0 .pass) p1 .pass) p2 .pass
  let warriorsXEffect : Effect := {
    body := Instruction.createTokens .warrior .chosenX
  }
  let gWarriorsX := g3.applyEffect p0 warriorsXEffect #[] (chosenX := some 2)
  let trArtDef : CardDef := { name := "P49i4 Chest", types := #[.artifact], subtypes := #[.treasure] }
  let gPoTr0 := addPermanent g3 trArtDef p0 p0
  let poTrObj := (gPoTr0.permanentsOf p0)[0]!
  let gPoTr1 := (quiet gPoTr0).phaseOut poTrObj (cause := some testCause)
  let gPoTrMana := gPoTr1.addMana p0 (.colored .red) 1 (source := some poTrObj.id)
  let createdTrId : ObjectId := ⟨888001⟩
  let gCrTr0 :=
    (quiet g3).record (GameEvent.created g3.turnNumber p0
      { id := some createdTrId, name := "Treasure", owner := p0, controller := some p0,
        zone := .battlefield, types := #[.artifact], subtypes := #[.treasure], token := true }
      (cause := testCause))
  let gCrTrMana := gCrTr0.addMana p0 (.colored .blue) 1 (source := some createdTrId)
  let gGyTr0 := quiet (insertObject g3 trArtDef p0 (.graveyard p0))
  let gyTrId := (gGyTr0.player p0).graveyard.back!
  let gyTrSnap := gGyTr0.snapshot (gGyTr0.object! gyTrId)
  let gGyTrLogged :=
    gGyTr0.record (GameEvent.abilityActivated gGyTr0.turnNumber ⟨888002⟩ gyTrSnap p0 (.nonMana none false false false) (cause := some testCause))
  let gGyTrMana := gGyTrLogged.addMana p0 (.colored .black) 1 (source := some gyTrId)
  mustHold "4b_chosenXAcrossTriggerFraAndFrc"
    ((gXEtbResolved.player p0).life == 24 &&
     (gStunResolved.object! p1BearId).status.stun == 3 &&
     ((gWarriorsX.permanentsOf p0).filter (fun o => gWarriorsX.hasSubtype o .warrior || o.name.contains "Warrior")).size == 2) &&
  mustHold "4b_treasureSourceInLogPhasedOutCreatedAndBfZone"
    (GameEvent.isTreasureSourceInLog gPoTr1.events poTrObj.id &&
     (gPoTrMana.player p0).manaPool.units.all (·.fromTreasure) &&
     GameEvent.isTreasureSourceInLog gCrTr0.events createdTrId &&
     (gCrTrMana.player p0).manaPool.units.all (·.fromTreasure) &&
     !GameEvent.isTreasureSourceInLog gGyTrLogged.events gyTrId &&
     (gGyTrMana.player p0).manaPool.units.all (!·.fromTreasure)) &&
  mustHold "4.replay" (replayOk #[gXEtbResolved, gStunResolved, gWarriorsX])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 4b(ii). Unified `Interpreter` (`.chooseModes` singleton/or, `.ifCond`), `beginMay`/`acceptMay`,
  --         `beginSpellOr`/`chooseMode`, and `applyTriggeredAbility` Vision LKI forwarding:
  let rPow : Instruction := Instruction.loseLife (.objectStat .power .this) .opponents
  let rTgh : Instruction := Instruction.loseLife (.objectStat .toughness .this) .opponents
  let rChX : Instruction := Instruction.loseLife .chosenX .opponents
  let mkSpellEff (body : Instruction) : Effect := { body }
  let gOrSingleton :=
    g3.applyUnified p0 (mkSpellEff (.chooseModes { modes := #[{ body := rTgh }], chooseAtResolution := true })) #[]
      (lastKnownPower := some 4) (lastKnownToughness := some 6)
  let gIfGy :=
    g3.applyUnified p0 (mkSpellEff (Instruction.ifThen (.castPred (.castFrom .graveyard .this)) rPow)) #[]
      (castFromGraveyard := true) (lastKnownPower := some 4) (lastKnownToughness := some 6)
  let gIfElseGift :=
    g3.applyUnified p0 (mkSpellEff (.ifCond (.castPred (.giftPromised .this)) rChX (Instruction.loseLifeFixed 1 .opponents))) #[]
      (giftPromised := true) (chosenX := some 3) (lastKnownPower := some 4) (lastKnownToughness := some 6)
  let gMayPrompt :=
    g3.applyUnified p0 (mkSpellEff (Instruction.may .you none rTgh)) #[]
      (chosenX := some 3) (lastKnownPower := some 4) (lastKnownToughness := some 6)
  let gMayAccepted := mustApply gMayPrompt p0 .accept
  let gSpellOrPrompt :=
    g3.applyUnified p0 (mkSpellEff (.chooseModes { modes := #[{ body := rPow }, { body := rTgh }], chooseAtResolution := true })) #[]
      (chosenX := some 3) (lastKnownPower := some 4) (lastKnownToughness := some 6)
  let gSpellOrChosen :=
    match gSpellOrPrompt.apply p0 (.chooseMode 1) with
    | .ok g' => g'
    | .error msg => panic! s!"chooseMode failed: {msg}"
  let gVis0 := addPermanent g3 bear p0 p0
  let visId := (gVis0.permanentsOf p0)[0]!.id
  let visAb : TriggeredAbility := TriggeredAbility.mkTrigger .youCastSpell Effect.castingVisionModes
  let gVisOffered :=
    gVis0.applyTriggeredAbility p0 visAb (some visId) #[]
      (lastKnownPower := some 4) (lastKnownToughness := some 6)
  mustHold "4b_lkiForwardingAcrossUnifiedMaySpellOrAndVision"
    ((gOrSingleton.player p1).life == 14 &&
     (gIfGy.player p1).life == 16 &&
     (gIfElseGift.player p1).life == 17 &&
     (gMayAccepted.player p1).life == 14 &&
     (gSpellOrChosen.player p1).life == 14 &&
     gVisOffered.topInterp?.any (fun st => st.ctx.lastKnownPower == some 4 && st.ctx.lastKnownToughness == some 6)) &&
  mustHold "4.replay" (replayOk #[gOrSingleton, gIfGy, gIfElseGift, gMayAccepted, gSpellOrChosen, gVisOffered])

end Part15G4


end Phase49Item4EventAlignment

section Phase1AbilityAlignmentReview

namespace Part15G5

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := miniAfterDraw

private def exploreSelfEff : Effect := { body := .player (.explore .this) }

private def isExploreGraveyardPrompt (g : Game) (q : PlayerId) (cid : ObjectId) : Bool :=
  match g.pending with
  | .resolutionChoice p (.chooseBool _ _ _ _ (.exploreGraveyard id _) ..) => p == q && id == cid
  | _ => false

-- 2b. CR 701.44a noncreature & empty library; CR 701.44c departed permanent uses LKI controller
private def relicDef : CardDef := { name := "Explore Relic", types := #[.artifact] }

private def gRelic0 :=
  let g := addPermanent g0 relicDef p0 p0
  let g := addPermanent g bear p0 p0
  let topId := g.battlefield.back!.id
  (g.move topId (.library p0) none (libraryPosition := some .top)).1

private def relicObj := (gRelic0.permanentsOf p0).find? (·.name == "Explore Relic") |>.get!

private def gRelicExp := gRelic0.applyEffect p0 exploreSelfEff #[] (sourceId := some relicObj.id)

private def gRelicExpAccept := mustApply gRelicExp p0 .accept

private def gEmptyLib0 :=
  let g := addPermanent g0 bear p0 p0
  (g.player p0).library.foldl (fun acc id => (acc.move id .exile none).1) g

private def emptyBear := (gEmptyLib0.permanentsOf p0).find? (·.name == bear.name) |>.get!

private def gEmptyExp := gEmptyLib0.applyEffect p0 exploreSelfEff #[] (sourceId := some emptyBear.id)

-- Departed permanent: owned by p0, controlled by p1 on battlefield before leaving;
-- ability controller is p0, yet CR 701.44c reveals p1's library (LKI controller).
private def gStolen0 := addPermanent g0 bear p0 p1

private def stolenObj := (gStolen0.permanentsOf p1).find? (·.name == bear.name) |>.get!

private def _sharedTuple40 := gStolen0.move stolenObj.id (.graveyard p0) none
private def gDepartedBase := _sharedTuple40.1

private def gDepNonland0 :=
  let g := addPermanent gDepartedBase bear p1 p1
  let topId := g.battlefield.back!.id
  (g.move topId (.library p1) none (libraryPosition := some .top)).1

private def gDepNonland := gDepNonland0.applyEffect p0 exploreSelfEff #[] (sourceId := some stolenObj.id)

private def gDepNonlandAccept := mustApply gDepNonland p1 .accept

private def gDepLand0 :=
  let g := addPermanent gDepartedBase forest p1 p1
  let topId := g.battlefield.back!.id
  (g.move topId (.library p1) none (libraryPosition := some .top)).1

private def gDepLand := gDepLand0.applyEffect p0 exploreSelfEff #[] (sourceId := some stolenObj.id)

-- CR 400.3: top card of p0's library owned by p1 goes to p1's hand (land) or p1's graveyard (nonland)
private def gOwnBase := addPermanent g0 bear p0 p0

private def ownExplorer := (gOwnBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

private def gOwnLand0 :=
  let g := addPermanent gOwnBase forest p1 p1
  let topId := g.battlefield.back!.id
  (g.move topId (.library p0) none (libraryPosition := some .top)).1

private def gOwnLand := gOwnLand0.applyEffect p0 exploreSelfEff #[] (sourceId := some ownExplorer.id)

private def gOwnNonland0 :=
  let g := addPermanent gOwnBase bear p1 p1
  let topId := g.battlefield.back!.id
  (g.move topId (.library p0) none (libraryPosition := some .top)).1

private def gOwnNonland := gOwnNonland0.applyEffect p0 exploreSelfEff #[] (sourceId := some ownExplorer.id)

private def gOwnNonlandAccept := mustApply gOwnNonland p0 .accept

-- 5. TokenSpec.copyOf: copies real object's copiable values + CR 707.9 mods (including 707.9d CDA strip);
--    nonexistent object creates no tokens (CR 111.12); instant/sorcery copy creates no tokens unless
--    CopyModification adds a permanent type (CR 111.5).
private def cdaLegendDef : CardDef := {
  name := "Multani Test"
  manaCost := ManaCost.ofGenericAndColors 2 [.green]
  supertypes := #[.legendary]
  types := #[.creature]
  subtypes := #[.elf]
  power := some (.fixed 0)
  toughness := some (.fixed 0)
  staticAbilities := #[.powerToughnessEqualLandsYouControl]
}

private def gCopy0 := addPermanent (addPermanent (addPermanent g0 cdaLegendDef p0 p0) forest p0 p0) forest p0 p0

private def origObj := (gCopy0.permanentsOf p0).find? (·.name == "Multani Test") |>.get!

private def copySpec : TokenSpec :=
  .copyOf (.target 0) #[
    .setName "Shadow Copy",
    .setBasePT 1 1,
    .removeSupertype .legendary,
    .addTypes #[.artifact],
    .addSubtypes #[.zombie],
    .addColors (ColorSet.singleton .black),
    .addKeywords #[Keyword.haste],
    .addAbilities #[.onAttackMayMill 1]
  ]

private def bfCountBeforeMissing := gCopy0.battlefield.size

-- 5b. CR 111.5 / 304.4 / 307.4: no token is created for a copy of an instant/sorcery
--     (even with CopyModification.addTypes #[.creature]) or any token with instant/sorcery type
private def testInstDef : CardDef := {
  name := "Test Bolt"
  manaCost := ManaCost.ofColors [.red]
  types := #[.instant]
}

private def testSorcDef : CardDef := {
  name := "Test Ritual"
  manaCost := ManaCost.ofColors [.black]
  types := #[.sorcery]
}

private def gInst0 := insertObject (insertObject g0 testInstDef p0 (.graveyard p0)) testSorcDef p0 (.graveyard p0)

private def instId := (gInst0.player p0).graveyard[0]!

private def gInstNone := gInst0.createKindTokens p0 (.copyOf (.target 0) #[]) 1 (copyEnv := { targetSlots := #[#[.card instId]] })

private def gInstWithCreatureNone :=
  gInst0.createKindTokens p0 (.copyOf (.target 0) #[.addTypes #[.creature], .setBasePT 2 2]) 1
    (copyEnv := { targetSlots := #[#[.card instId]] })

private def gCreatureAddInstNone :=
  gCopy0.createKindTokens p0 (.copyOf (.target 0) #[.addTypes #[.instant]]) 1
    (copyEnv := { targetSlots := #[#[.permanent origObj.id]] })

private def customInstSpec : TokenSpec := .custom {
  name? := some "Illegal Instant Token"
  types := #[.instant, .creature]
  power? := some (.const 1)
  toughness? := some (.const 1)
}

private def gCustomInstNone := g0.createKindTokens p0 customInstSpec 1

-- 7. StoredEvalEnv propagation across createAndMarkTokensAttacking (both holds arms &
--    across WorkStep pause), unified life-gained token creation, and
--    `chooseBool` + `InterpCont.onBoolChoice` optional token creation
private def gCopyAtk0 := gCopy0.beginStep .declareAttackers

private def atkCopyNoHolds :=
  gCopyAtk0.createAndMarkTokensAttacking p0 copySpec 1 false false
    (copyEnv := { targetSlots := #[#[.permanent origObj.id]] })

private def atkCopyHolds :=
  gCopyAtk0.createAndMarkTokensAttacking p0 copySpec 1 true true
    (copyEnv := { targetSlots := #[#[.permanent origObj.id]] })

private def atkCopySubjSpec : TokenSpec := .copyOf .triggerSubject #[.setName "Subject Copy", .setBasePT 2 2]

private def atkCopySubj :=
  gCopyAtk0.createAndMarkTokensAttacking p0 atkCopySubjSpec 1 true true
    (copyEnv := { triggerSubjectId := some origObj.id })

-- Replacement pause inside createAndMarkTokensAttacking preserves copyEnv across both
-- promptChooseReplacement and chainWork:
private def foodCopySpec : TokenSpec :=
  .copyOf (.target 0) #[.setName "Paused Copy", .setBasePT 1 1, .removeSupertype .legendary,
    .addTypes #[.artifact], .addSubtypes #[.food]]

private def chainedCopySpec : TokenSpec :=
  .copyOf (.target 0) #[.setName "Chained Copy", .setBasePT 3 3, .removeSupertype .legendary]

private def idPauseExtra : ReplacementId := { kind := .foodAlsoCreatesTreasure, player := some p0 }

private def idPauseBecome : ReplacementId := { kind := .artifactTokensBecome, player := some p0 }

private def bonusBearDef : CardDef := { bear with name := "Bonus Food Bear", isToken := true }

private def replacedArtDef : CardDef := { bear with name := "Replaced Artifact", isToken := true }

private def gPause0 :=
  (gCopyAtk0.createEffect (.replacement {
    id := idPauseExtra, affectedPlayer := p0,
    kind := .createExtraTokenWithFood p0 bonusBearDef
  })).createEffect (.replacement {
    id := idPauseBecome, affectedPlayer := p0,
    kind := .artifactTokensBecome p0 replacedArtDef
  })

private def gPause1 :=
  gPause0.createAndMarkTokensAttacking p0 foodCopySpec 1 true true
    (copyEnv := { targetSlots := #[#[.permanent origObj.id]] })

private def gPauseChained :=
  gPause1.createAndMarkTokensAttacking p0 chainedCopySpec 1 true true
    (copyEnv := { targetSlots := #[#[.permanent origObj.id]] })

private def gPauseDone := mustApply gPauseChained p0 (.chooseReplacement idPauseExtra)

-- Triggered caller (`applyTriggeredAbility`) forwards targets into attacking copy token creation:
private def atkSeqAb : TriggeredAbility :=
  TriggeredAbility.mkTrigger .thisAttacks {
    targets := .creature
    body := .create (.tokens .you (.const 1) copySpec { tapped := true, attacking := true })
  }

private def gSeqRes := gCopyAtk0.applyTriggeredAbility p0 atkSeqAb none #[.permanent origObj.id]

-- Unified `.create (.tokens ...)` with `.lifeGainedThisTurn` forwards copyEnv:
private def gLifeGain0 := gCopy0.gainLife p0 2

private def gLifeGainTok :=
  gLifeGain0.applyEffect p0 {
    targets := .creature
    body := .create (.tokens .you (.playerMetric .lifeGainedThisTurn .you) copySpec {})
  } #[.permanent origObj.id]

-- Optional token creation (`chooseBool` + `InterpCont.onBoolChoice`) forwards targetSlots:
private def gMayTok0 :=
  (gCopy0.chainTask (.interp {
    ctx := { controller := p0, targetSlots := #[#[.permanent origObj.id]] }
    queue := #[]
    stack := #[.onBoolChoice (.create (.tokens .you (.const 1) copySpec {})) .noop] })).beginResolutionChoice p0
      (.chooseBool "may create 1 token(s) (accept or decline)" (defaultAns := .accept))

private def gMayTokAccept := mustApply gMayTok0 p0 .accept

#guard
  -- 1. Incubator back face named "Phyrexian Token" (CR 111.10i)
  let transformSelfEff : Effect := { body := .permanent (.transform .this) }
  let gInc0 := g0.createKindTokens p0 .incubator 1
  let incObj := (gInc0.permanentsOf p0).find? (·.name == "Incubator") |>.get!
  let gIncTr := gInc0.withResolvingContext (some incObj.id) p0 (fun g =>
    g.applyEffect p0 transformSelfEff #[] (sourceId := some incObj.id))
  let incAfter := gIncTr.object! incObj.id
  let incubatorOk :=
    (Game.predefinedTokenPrinted .incubator).otherFace.map (·.name) == some "Phyrexian Token" &&
    incAfter.status.transformed &&
    incAfter.name == "Phyrexian Token" &&
    gIncTr.isArtifact incAfter && gIncTr.isCreature incAfter
  mustHold "1.incubatorName" incubatorOk

#guard
  -- 2. Map token (CR 111.10s) & Explore (CR 701.44a / 701.44c):
  --    sorcery speed, targets creature you control, explores targeted creature;
  --    nonland puts +1/+1 counter BEFORE offering optional graveyard put;
  --    noncreature permanent exploring nonland still gets +1/+1 counter + may-graveyard;
  --    empty library still puts +1/+1 counter on exploring permanent;
  --    departed permanent uses LKI controller (CR 701.44c) and still reveals/offers choice.
  let mapDef := Game.predefinedTokenPrinted .map
  let mapAb := mapDef.activatedAbilities[0]!
  let gMap0 := addPermanent (g0.createKindTokens p0 .map 1) bear p0 p0
  let gMap0 := addPermanent gMap0 bear p1 p1
  let myBear := (gMap0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let oppBear := (gMap0.permanentsOf p1).find? (·.name == bear.name) |>.get!
  let mapTok := (gMap0.permanentsOf p0).find? (·.name == "Map") |>.get!
  -- Nonland on top -> +1/+1 counter on targeted creature BEFORE `chooseBool ... (.exploreGraveyard ...)`
  let gMapNonland0 :=
    let g := addPermanent gMap0 bear p0 p0
    let topId := g.battlefield.back!.id
    (g.move topId (.library p0) none (libraryPosition := some .top)).1
  let topNonlandId := (gMapNonland0.player p0).library.back!
  let gyBeforeMap := (gMapNonland0.player p0).graveyard.size
  let gMapNonland :=
    gMapNonland0.applyEffect p0 mapAb.effect #[.permanent myBear.id] (sourceId := some mapTok.id)
  let gMapNonlandAccept := mustApply gMapNonland p0 .accept
  let gMapNonlandDecline := mustApply gMapNonland p0 .decline
  -- Land on top -> land moved into hand, no graveyard prompt
  let gMapLand0 :=
    let g := addPermanent gMap0 forest p0 p0
    let topId := g.battlefield.back!.id
    (g.move topId (.library p0) none (libraryPosition := some .top)).1
  let handBeforeLand := (gMapLand0.player p0).hand.size
  let gMapLand :=
    gMapLand0.applyEffect p0 mapAb.effect #[.permanent myBear.id] (sourceId := some mapTok.id)
  -- Illegal target (opponent's creature) -> no counter added, no prompt
  let gMapIllegal :=
    gMapNonland0.applyEffect p0 mapAb.effect #[.permanent oppBear.id] (sourceId := some mapTok.id)
  let mapOk :=
    mapAb.timing == .sorcery &&
    mapAb.cost == CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf, .sacrifice (.exact 1) .self] &&
    mapAb.effect.targetSpec == .creatureYouControl &&
    (gMapNonland.object! myBear.id).status.plusOnePlusOne == 1 &&
    isExploreGraveyardPrompt gMapNonland p0 topNonlandId &&
    gMapNonlandAccept.pending == .none &&
    (gMapNonlandAccept.player p0).graveyard.size == gyBeforeMap + 1 &&
    (gMapNonlandAccept.player p0).library.back? != some topNonlandId &&
    gMapNonlandDecline.pending == .none &&
    (gMapNonlandDecline.player p0).graveyard.size == gyBeforeMap &&
    (gMapNonlandDecline.player p0).library.back? == some topNonlandId &&
    (gMapLand.player p0).hand.size == handBeforeLand + 1 &&
    gMapLand.pending == .none &&
    (gMapIllegal.object! oppBear.id).status.plusOnePlusOne == 0 &&
    gMapIllegal.pending == .none
  let replayOk :=
    replayOk #[
      gMapNonland, gMapNonlandAccept, gMapNonlandDecline, gMapLand,
      gRelicExp, gRelicExpAccept, gEmptyExp,
      gDepNonland, gDepNonlandAccept, gDepLand,
      gOwnLand, gOwnNonland, gOwnNonlandAccept,
      gInstNone, gInstWithCreatureNone, gCreatureAddInstNone, gCustomInstNone,
      atkCopyNoHolds, atkCopyHolds, atkCopySubj, gPause1, gPauseDone, gSeqRes, gLifeGainTok,
      gMayTok0, gMayTokAccept
    ]
  mustHold "2.mapToken" mapOk &&
  mustHold "8.replayEquivalence" replayOk

#guard
  let relicTopId := (gRelic0.player p0).library.back!
  let p1TopNonland := (gDepNonland0.player p1).library.back!
  let p0LibSizeBefore := (gDepNonland0.player p0).library.size
  let p1GyBefore := (gDepNonland0.player p1).graveyard.size
  let p1HandBefore := (gDepLand0.player p1).hand.size
  let p0HandBeforeOwn := (gOwnLand0.player p0).hand.size
  let p1HandBeforeOwn := (gOwnLand0.player p1).hand.size
  let p0GyBeforeOwn := (gOwnNonland0.player p0).graveyard.size
  let p1GyBeforeOwn := (gOwnNonland0.player p1).graveyard.size
  let exploreCr70144Ok :=
    !gRelic0.isCreature relicObj &&
    (gRelicExp.object! relicObj.id).status.plusOnePlusOne == 1 &&
    isExploreGraveyardPrompt gRelicExp p0 relicTopId &&
    (gRelicExpAccept.player p0).graveyard.size == (gRelic0.player p0).graveyard.size + 1 &&
    (gEmptyLib0.player p0).library.isEmpty &&
    (gEmptyExp.object! emptyBear.id).status.plusOnePlusOne == 1 &&
    gEmptyExp.pending == .none &&
    isExploreGraveyardPrompt gDepNonland p1 p1TopNonland &&
    (gDepNonlandAccept.player p1).graveyard.size == p1GyBefore + 1 &&
    (gDepNonlandAccept.player p0).library.size == p0LibSizeBefore &&
    (gDepLand.player p1).hand.size == p1HandBefore + 1 &&
    gDepLand.pending == .none &&
    (gOwnLand.player p1).hand.size == p1HandBeforeOwn + 1 &&
    (gOwnLand.player p0).hand.size == p0HandBeforeOwn &&
    gOwnLand.log.any (·.contains "'s hand") &&
    (gOwnNonlandAccept.player p1).graveyard.size == p1GyBeforeOwn + 1 &&
    (gOwnNonlandAccept.player p0).graveyard.size == p0GyBeforeOwn &&
    gOwnNonlandAccept.log.any (·.contains "'s graveyard")
  mustHold "2b.exploreCr70144" exploreCr70144Ok

#guard
  -- 3. Junk (CR 111.10t), Lander (CR 111.10u), Mutagen (CR 111.10v)
  let junkDef := Game.predefinedTokenPrinted .junk
  let junkAb := junkDef.activatedAbilities[0]!
  let gJunk0 := g0.createKindTokens p0 .junk 1
  let topLibId := (gJunk0.player p0).library.back!
  let gJunk := gJunk0.applyEffect p0 junkAb.effect #[]
  let junkMoved? := gJunk.followMovedToZone? topLibId (· == .exile)
  let junkExiled := junkMoved?.isSome
  let junkPlayableThisTurn :=
    match junkMoved? with
    | none => false
    | some moved =>
      gJunk.activeEffects.any fun (_, s) =>
        match s with
        | .permission _ (.playFromExile oid perm) .untilEndOfTurn => oid == moved.id && perm.player == p0
        | _ => false
  let landerDef := Game.predefinedTokenPrinted .lander
  let landerAb := landerDef.activatedAbilities[0]!
  let gLander := (g0.createKindTokens p0 .lander 1).applyEffect p0 landerAb.effect #[]
  let landerSearches := match gLander.pending with
    | .resolutionChoice q (.chooseObjects { policy := .range _ 1 .., action := .finishSearch (.battlefield true) .., .. }) => q == p0
    | _ => false
  let mutagenDef := Game.predefinedTokenPrinted .mutagen
  let mutagenAb := mutagenDef.activatedAbilities[0]!
  let gMut0 := addPermanent (g0.createKindTokens p0 .mutagen 1) bear p0 p0
  let mutBear := (gMut0.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let gMut := gMut0.applyEffect p0 mutagenAb.effect #[.permanent mutBear.id]
  let junkLanderMutagenOk :=
    mustHold "3a.junk" (junkAb.timing == .sorcery &&
      junkAb.cost == CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self] &&
      junkExiled && junkPlayableThisTurn) &&
    mustHold "3b.lander" (landerAb.timing == .instant &&
      landerAb.cost == CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2), .tapSelf, .sacrifice (.exact 1) .self] &&
      landerSearches) &&
    mustHold "3c.mutagen" (mutagenAb.timing == .sorcery &&
      mutagenAb.cost == CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .tapSelf, .sacrifice (.exact 1) .self] &&
      mutagenAb.effect.targetSpec == .creature &&
      (gMut.object! mutBear.id).status.plusOnePlusOne == 1)
  -- 4. Moloid .onAttackMayMill 1 (and generalized n = 2) wired onto printed CardDef & runtime
  let gMol0 := g0.createKindTokens p0 .moloid 1
  let molObj := (gMol0.permanentsOf p0).find? (·.name == "Moloid") |>.get!
  let molAb := molObj.printed.triggeredAbilities[0]!
  let gyBeforeMol := (gMol0.player p0).graveyard.size
  let gMolPrompt := gMol0.applyTriggeredAbility p0 molAb (some molObj.id) #[]
  let gMolAccept := mustApply gMolPrompt p0 .accept
  let gMolDecline := mustApply gMolPrompt p0 .decline
  let mill2Spec : TokenSpec :=
    TokenSpec.creature #[.minion] 1 1 (ColorSet.singleton .green)
      (name? := some "Big Moloid") (abilities := #[.onAttackMayMill 2])
  let gMol20 := g0.createKindTokens p0 mill2Spec 1
  let mol2Obj := (gMol20.permanentsOf p0).find? (·.name == "Big Moloid") |>.get!
  let gMol2Accept :=
    mustApply (gMol20.applyTriggeredAbility p0 mol2Obj.printed.triggeredAbilities[0]! (some mol2Obj.id) #[])
      p0 .accept
  let moloidOk :=
    molObj.printed.triggeredAbilities.size == 1 &&
    molAb.firesOn .thisAttacks &&
    (match gMolPrompt.pending with | .resolutionChoice q (.chooseBool ..) => q == p0 | _ => false) &&
    (gMolAccept.player p0).graveyard.size == gyBeforeMol + 1 &&
    (gMolDecline.player p0).graveyard.size == gyBeforeMol &&
    (gMol2Accept.player p0).graveyard.size == gyBeforeMol + 2
  mustHold "3.junkLanderMutagen" junkLanderMutagenOk &&
  mustHold "4.moloidAttackMayMill" moloidOk

#guard
  let gCopyReal := gCopy0.createKindTokens p0 copySpec 1 (copyEnv := { targetSlots := #[#[.permanent origObj.id]] })
  let copyTok? := (gCopyReal.permanentsOf p0).find? (·.name == "Shadow Copy")
  let copyRealOk :=
    match copyTok? with
    | none => false
    | some tok =>
      tok.printed.isToken &&
      !gCopyReal.isLegendary tok &&
      gCopyReal.isArtifact tok && gCopyReal.isCreature tok &&
      gCopyReal.hasSubtype tok .elf && gCopyReal.hasSubtype tok .zombie &&
      (gCopyReal.colors tok).contains .green && (gCopyReal.colors tok).contains .black &&
      gCopyReal.hasHaste tok &&
      gCopyReal.power tok == 1 && gCopyReal.toughness tok == 1 &&
      tok.printed.triggeredAbilities.size == 1
  let gCopyMissing := gCopy0.createKindTokens p0 (.copyOf (.target 0) #[]) 2
  let gCopyBadId := gCopy0.createKindTokens p0 (.copyOf (.target 0) #[]) 2 (copyEnv := { targetSlots := #[#[.permanent ⟨999999⟩]] })
  let copyMissingOk :=
    (gCopy0.resolveTokenPrinted? (.copyOf (.target 0) #[]) 0 {}).isNone &&
    (Game.tokenPrinted? (.copyOf (.target 0) #[])).isNone &&
    gCopyMissing.battlefield.size == bfCountBeforeMissing &&
    gCopyMissing.recentTokenIds.isEmpty &&
    gCopyBadId.battlefield.size == bfCountBeforeMissing &&
    gCopyBadId.recentTokenIds.isEmpty
  mustHold "5.copyOfReal" copyRealOk &&
  mustHold "5.copyOfMissing" copyMissingOk

#guard
  let sorcId := (gInst0.player p0).graveyard[1]!
  let bfBeforeInst := gInst0.battlefield.size
  let gSorcNone := gInst0.createKindTokens p0 (.copyOf (.target 0) #[]) 1 (copyEnv := { targetSlots := #[#[.card sorcId]] })
  let gCreatureAddSorcNone :=
    gCopy0.createKindTokens p0 (.copyOf (.target 0) #[.addTypes #[.sorcery]]) 1
      (copyEnv := { targetSlots := #[#[.permanent origObj.id]] })
  let copyInstantSorceryOk :=
    (gInst0.resolveTokenPrinted? (.copyOf (.target 0) #[]) 0 { targetSlots := #[#[.card instId]] }).isNone &&
    (gInst0.resolveTokenPrinted? (.copyOf (.target 0) #[]) 0 { targetSlots := #[#[.card sorcId]] }).isNone &&
    (gInst0.resolveTokenPrinted? (.copyOf (.target 0) #[.addTypes #[.creature], .setBasePT 2 2]) 0
      { targetSlots := #[#[.card instId]] }).isNone &&
    (gCopy0.resolveTokenPrinted? (.copyOf (.target 0) #[.addTypes #[.instant]]) 0
      { targetSlots := #[#[.permanent origObj.id]] }).isNone &&
    (gCopy0.resolveTokenPrinted? (.copyOf (.target 0) #[.addTypes #[.sorcery]]) 0
      { targetSlots := #[#[.permanent origObj.id]] }).isNone &&
    (g0.resolveTokenPrinted? customInstSpec 0 {}).isNone &&
    gInstNone.battlefield.size == bfBeforeInst && gInstNone.recentTokenIds.isEmpty &&
    gSorcNone.battlefield.size == bfBeforeInst && gSorcNone.recentTokenIds.isEmpty &&
    gInstWithCreatureNone.battlefield.size == bfBeforeInst && gInstWithCreatureNone.recentTokenIds.isEmpty &&
    gCreatureAddInstNone.battlefield.size == bfCountBeforeMissing && gCreatureAddInstNone.recentTokenIds.isEmpty &&
    gCreatureAddSorcNone.battlefield.size == bfCountBeforeMissing && gCreatureAddSorcNone.recentTokenIds.isEmpty &&
    gCustomInstNone.battlefield.size == g0.battlefield.size && gCustomInstNone.recentTokenIds.isEmpty
  mustHold "5b.copyOfInstantSorceryCr1115" copyInstantSorceryOk

#guard
  -- 6. ManaSpendRestriction.notFromZone across graveyard, exile, hand, and live proposedManaSpend
  let gyRestrPool :=
    ManaPool.empty.addUnit { mana := .colorless, restriction := some (.notFromZone .graveyard) }
  let exileRestrPool :=
    ManaPool.empty.addUnit { mana := .colorless, restriction := some (.notFromZone .exile) }
  let gCastGy0 := insertObject g0 bear p0 (.graveyard p0)
  let gyBearId := (gCastGy0.player p0).graveyard.back!
  let gyBearObj := gCastGy0.object! gyBearId
  let fakeProp : ProposedSpell := {
    kind := .spell
    spellId := gyBearId
    caster := p0
    original := gyBearObj
    cost := ManaCost.ofGeneric 1
  }
  let gySpend := gCastGy0.proposedManaSpend fakeProp
  let notFromZoneOk :=
    !gyRestrPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true, castFromZone := some .graveyard }) &&
    gyRestrPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true, castFromZone := some .exile }) &&
    gyRestrPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true, fromHand := true, castFromZone := some .hand }) &&
    gyRestrPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := false }) &&
    !exileRestrPool.canPay (ManaCost.ofGeneric 1) (spend := { spell := true, castFromZone := some .exile }) &&
    gySpend.castFromZone == some .graveyard &&
    !gySpend.fromHand &&
    !gCastGy0.restrictionAllowsProposed (some (.notFromZone .graveyard)) fakeProp &&
    gCastGy0.restrictionAllowsProposed (some .notSpellsFromHand) fakeProp
  mustHold "6.notFromZone" notFromZoneOk

#guard
  let lifeGainCopies := (gLifeGainTok.permanentsOf p0).filter (·.name == "Shadow Copy")
  let copyEnvSitesOk :=
    ((atkCopyNoHolds.permanentsOf p0).find? (·.name == "Shadow Copy")).any (fun o => !o.status.attacking) &&
    ((atkCopyHolds.permanentsOf p0).find? (·.name == "Shadow Copy")).any (fun o => o.status.attacking) &&
    ((atkCopySubj.permanentsOf p0).find? (·.name == "Subject Copy")).any (fun o => o.status.attacking) &&
    gPause1.pending == .chooseReplacement p0 #[idPauseExtra, idPauseBecome] &&
    ((gPauseDone.permanentsOf p0).find? (·.name == "Bonus Food Bear")).any (·.status.attacking) &&
    ((gPauseDone.permanentsOf p0).find? (·.name == "Replaced Artifact")).any (·.status.attacking) &&
    ((gPauseDone.permanentsOf p0).find? (·.name == "Chained Copy")).any (·.status.attacking) &&
    ((gSeqRes.permanentsOf p0).find? (·.name == "Shadow Copy")).any (fun o => o.status.attacking) &&
    lifeGainCopies.size == 2 &&
    ((gMayTokAccept.permanentsOf p0).find? (·.name == "Shadow Copy")).isSome
  mustHold "7.copyEnvSites" copyEnvSitesOk

end Part15G5


end Phase1AbilityAlignmentReview

end Mtg.Engine.EventTests
