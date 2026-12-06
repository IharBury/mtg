import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-! ### Phase 31 Item 1: `redirectPendingAfterLeave` `q != p` revalidation, `TaskFrame.interp` departure cleanup, and `stepWorkStep` `.restorePending` (`departed`) revalidation -/
section Phase31Item1EventAlignment

namespace Part6G12

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase := addPermanent (addPermanent g3 bear p0 p0) bear p1 p1

private def p0BearId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

private def p1BearId := (gBase.permanentsOf p1).find? (·.name == bear.name) |>.get!.id

private def gNoP0Bear := addPermanent g3 bear p1 p1

private def eqDef : CardDef := { name := "P31 Spear", manaCost := ManaCost.empty, types := #[.artifact], subtypes := #[.equipment] }

private def gWithEq := addPermanent gBase eqDef p0 p0

private def eqId := (gWithEq.permanentsOf p0).find? (·.name == "P31 Spear") |>.get!.id

-- 1a. `redirectPendingAfterLeave` (`q != p`) on `.sacrificeOne`, `.chooseLegend p0`,
--     `.attachEquipment`, optional creature sacrifice, and library placement:
private def p1BearInNoP0 := (gNoP0Bear.permanentsOf p1)[0]!.id

private def gP0ControlsP1Bear := gNoP0Bear.changeControl (gNoP0Bear.object! p1BearInNoP0) p0 (untilEot := true)

#guard
  let sacCrPrompt : Pending := .resolutionChoice p0 (.chooseObjects {
    candidates := #[p1BearInNoP0]
    prompt := "sacrifice a creature"
    policy := .range 1 1 false
    defaultPick := .first 1
    action := .sacrificeOne ""
    acceptSacrificeAlias := true
    liveZone? := some .battlefield
  })
  let gPendSacCr := gP0ControlsP1Bear.change (.pending sacCrPrompt)
  let gAfterSacCr := gPendSacCr.concede p1
  let gPendLegend :=
    (gBase.changeControl (gBase.object! p1BearId) p0 (untilEot := true)).change
      (.pending (.chooseLegend p0 bear.name #[p0BearId, p1BearId]))
  let gAfterLegend := gPendLegend.concede p1
  let mayAttachEqPrompt : Pending := .resolutionChoice p0 (.chooseObjects {
    candidates := #[eqId]
    prompt := "may attach an Equipment you control"
    policy := .range 0 1 true
    defaultPick := .canAttachTo p1BearId
    action := .attachEquipment p1BearId (some eqId) false
    liveZone? := some .battlefield
  })
  let gPendMayAttachEq := gWithEq.change (.pending mayAttachEqPrompt)
  let gAfterMayAttachEq := gPendMayAttachEq.concede p1
  let mayBolgPrompt : Pending := .resolutionChoice p0 (.chooseObjects {
    candidates := #[p1BearInNoP0]
    prompt := "may sacrifice another creature"
    policy := .range 0 1 true
    action := .resumeInterp
    liveZone? := some .battlefield
  })
  let gPendMayBolg := gP0ControlsP1Bear.change (.pending mayBolgPrompt)
  let gAfterMayBolg := gPendMayBolg.concede p1
  let libPlacePrompt : Pending :=
    .resolutionChoice p0 (.chooseOption (.mode (.interp (isLibrary := true) (cardId? := some p1BearId))))
  let gPendLibPlace :=
    (gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }
        queue := #[]
        stack := #[.chooseBranch #[Instruction.drawFixed 1, Instruction.noop] true]
      }),
      .pending libPlacePrompt ])
  let gAfterLibPlace := gPendLibPlace.concede p1
  let nonFraLeaveRevalOk :=
    gAfterSacCr.pending != sacCrPrompt &&
    gAfterLegend.pending != Pending.chooseLegend p0 bear.name #[p0BearId, p1BearId] &&
    gAfterMayAttachEq.pending != mayAttachEqPrompt &&
    gAfterMayBolg.pending != mayBolgPrompt &&
    gAfterLibPlace.pending != libPlacePrompt
  mustHold "1a.nonFraLeaveRevalOk" nonFraLeaveRevalOk &&
  mustHold "1.replay"
    (replayOk #[gAfterSacCr]) &&
  mustHold "1.replay"
    (replayOk #[gAfterLegend]) &&
  mustHold "1.replay"
    (replayOk #[gAfterMayAttachEq]) &&
  mustHold "1.replay"
    (replayOk #[gAfterMayBolg]) &&
  mustHold "1.replay"
    (replayOk #[gAfterLibPlace])

#guard
  -- 1b. `redirectPendingAfterLeave` (`q != p`) on `.resolutionChoice p0`:
  --     `.amassArmy`, `.attachEquipment`, `requiredLiveObject?`, `liveOnBattlefield`,
  --     `liveTarget?`, and least-power `.sacrificeOne`:
  let armyDef : CardDef := { bear with name := "P31 Army", subtypes := #[.orc, .army] }
  let gTwoArmies :=
    let g := addPermanent (addPermanent g3 armyDef p0 p0) armyDef p1 p1
    let p1Army := (g.permanentsOf p1).find? (·.name == "P31 Army") |>.get!
    g.changeControl p1Army p0 (untilEot := true)
  let p0ArmyId := (gTwoArmies.battlefield.filter (fun o => o.owner == p0 && o.name == "P31 Army"))[0]!.id
  let p1ArmyId := (gTwoArmies.battlefield.filter (fun o => o.owner == p1 && o.name == "P31 Army"))[0]!.id
  let gPendAmass :=
    (gTwoArmies.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.chooseObjects {
        candidates := #[p0ArmyId, p1ArmyId]
        prompt := "choose an Army to amass Orcs 2"
        policy := .range 1 1 false
        defaultPick := .newest
        action := .amassArmy .orc 2 none
        liveZone? := some .battlefield
        autoResolveOnSingle := true
      })))
  let gAfterAmassLeave := gPendAmass.concede p1
  let attachAnyChoice : ResolutionChoice := .chooseObjects {
    candidates := #[eqId]
    prompt := "choose any number of Equipment to attach"
    policy := .range 0 1 true
    defaultPick := .canAttachTo p1BearId
    action := .attachEquipment p1BearId none true
    liveZone? := some .battlefield
  }
  let gPendAttachAny :=
    (gWithEq.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 attachAnyChoice))
  let gAfterAttachAnyLeave := gPendAttachAny.concede p1
  let sacPowChoice : ResolutionChoice := .chooseObjects {
    candidates := #[p1BearInNoP0]
    prompt := "may sacrifice another creature"
    policy := .range 0 1 true
    action := .resumeInterp
    requiredLiveObject? := some p1BearInNoP0
    liveZone? := some .battlefield
  }
  let gPendSacPow :=
    (gP0ControlsP1Bear.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 sacPowChoice))
  let gAfterSacPowLeave := gPendSacPow.concede p1
  let sacDrawChoice : ResolutionChoice :=
    .chooseBool "may sacrifice another creature" (guard := { liveOnBattlefield := #[p1BearInNoP0] })
  let gPendSacDraw :=
    (gP0ControlsP1Bear.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 sacDrawChoice))
  let gAfterSacDrawLeave := gPendSacDraw.concede p1
  let sheHulkChoice : ResolutionChoice :=
    .chooseBool "may deal 2 damage" (sourceId := some p0BearId)
      (guard := { liveTarget? := some (.permanent p1BearId) })
  let gPendSheHulk :=
    (gBase.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 sheHulkChoice))
  let gAfterSheHulkLeave := gPendSheHulk.concede p1
  let widowChoice : ResolutionChoice :=
    .chooseBool "may put a +1/+1 counter on it" (sourceId := some p1BearId)
      (guard := { liveOnBattlefield := #[p1BearId] })
  let gPendWidow :=
    (gBase.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 widowChoice))
  let gAfterWidowLeave := gPendWidow.concede p1
  let leastPowChoice : ResolutionChoice := .chooseObjects {
    candidates := #[p0BearId, p1BearId]
    prompt := "choose a least-power creature to sacrifice"
    policy := .range 1 1 false
    defaultPick := .first 1
    action := .sacrificeOne " (least power)"
    acceptSacrificeAlias := true
    liveZone? := some .battlefield
    autoResolveOnSingle := true
  }
  let gPendLeastPow :=
    (gBase.changeControl (gBase.object! p1BearId) p0 (untilEot := true)).change
      (.pending (.resolutionChoice p0 leastPowChoice))
  let gAfterLeastPowLeave := gPendLeastPow.concede p1
  let fraChoiceLeaveRevalOk :=
    (gAfterAmassLeave.object! p0ArmyId).status.plusOnePlusOne == 2 &&
    gAfterAttachAnyLeave.pending != Pending.resolutionChoice p0 attachAnyChoice &&
    gAfterSacPowLeave.pending != Pending.resolutionChoice p0 sacPowChoice &&
    gAfterSacDrawLeave.pending != Pending.resolutionChoice p0 sacDrawChoice &&
    gAfterSheHulkLeave.pending != Pending.resolutionChoice p0 sheHulkChoice &&
    gAfterWidowLeave.pending != Pending.resolutionChoice p0 widowChoice &&
    (gAfterLeastPowLeave.followMovedToZone? p0BearId (· == .graveyard p0)).isSome
  mustHold "1b.fraChoiceLeaveRevalOk" fraChoiceLeaveRevalOk &&
  mustHold "1.replay"
    (replayOk #[gAfterAmassLeave]) &&
  mustHold "1.replay"
    (replayOk #[gAfterAttachAnyLeave]) &&
  mustHold "1.replay"
    (replayOk #[gAfterSacPowLeave]) &&
  mustHold "1.replay"
    (replayOk #[gAfterSacDrawLeave]) &&
  mustHold "1.replay"
    (replayOk #[gAfterSheHulkLeave]) &&
  mustHold "1.replay"
    (replayOk #[gAfterWidowLeave]) &&
  mustHold "1.replay"
    (replayOk #[gAfterLeastPowLeave])

#guard
  -- 1c. `TaskFrame.interp` `.onBoolChoice` in `redirectPendingAfterLeave` declines cleanly
  --     when `p1` concedes during `.putFromHand`:
  let mayLandPrompt : Pending := .resolutionChoice p1 (.chooseObjects {
    candidates := #[]
    prompt := "may put a land card from your hand onto the battlefield"
    policy := .range 0 1 true
    action := .putFromHand
    liveZone? := some .hand
  })
  let gPendMayLand :=
    gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p1 }
        queue := #[]
        stack := #[.onBoolChoice (Instruction.drawFixed 1) .noop]
      }),
      .pending mayLandPrompt ]
  let gAfterMayLandLeave := gPendMayLand.concede p1
  let mayThenDropLeaveOk :=
    gAfterMayLandLeave.topInterp?.isNone
  -- 1d. `Continuations.stepWorkStep` `.restorePending saved promptLog departed`:
  --     revalidates `saved` after post-leave exile / SBA and routes `departed` through
  --     `redirectPendingAfterLeave`:
  let (gP1BearGone, _) := gBase.move p1BearId (.graveyard p1) none (cause := some testCause)
  let gRestoreLegend :=
    gP1BearGone.stepWorkStep
      (.restorePending (.chooseLegend p0 bear.name #[p0BearId, p1BearId]))
  let gLeftP1 := gBase.playerLeavesGame p1
  let gRestoreDeparted :=
    (gLeftP1.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p1 }
        queue := #[]
        stack := #[.onBoolChoice (Instruction.drawFixed 1) .noop]
      }) ]).stepWorkStep
      (.restorePending mayLandPrompt none #[p1])
  let restorePendingRevalOk :=
    gRestoreLegend.pending == .none &&
    gRestoreDeparted.topInterp?.isNone &&
    gRestoreDeparted.pending == .none
  mustHold "1c.mayThenDropLeaveOk" mayThenDropLeaveOk &&
  mustHold "1.replay"
    (replayOk #[gAfterMayLandLeave]) &&
  mustHold "1d.restorePendingRevalOk" restorePendingRevalOk &&
  mustHold "1.replay"
    (replayOk #[gRestoreLegend]) &&
  mustHold "1.replay"
    (replayOk #[gRestoreDeparted])

end Part6G12


end Phase31Item1EventAlignment

/-! ### Phase 31 Item 2: `ContinuationFrame` entry and exit guards across Scry, Surveil, May, ChooseModes, UnlessPays, Saga chapters, `Interpreter`, and `finishAndGrantPriority` -/
section Phase31Item2EventAlignment

#guard
  let p0 : PlayerId := ⟨0⟩
  let gBase := insertObject (insertObject miniAfterDraw bear p0 (.library p0)) bear p0 (.library p0)
  let topId := (gBase.player p0).library.back!

  -- 2a. Direct calls when `gBase.continuations.isEmpty`:
  --     `beginScry`, `scryThenDraw`, `beginSurveil`, unified `.optional`, `.chooseModes`, and `.unlessPays`
  --     each push a `ContinuationFrame` on entry (`continuations.size == 1`) and pop it on exit (`continuations.isEmpty`):
  let gScry0 := gBase.beginScry p0 1
  let gScry1 := mustApply gScry0 p0 (.scry #[topId] #[])
  let gScryDraw0 := gBase.scryThenDraw p0 1 1
  let gScryDraw1 := mustApply gScryDraw0 p0 (.scry #[topId] #[])
  let gSurv0 := gBase.beginSurveil p0 1
  let gSurv1 := mustApply gSurv0 p0 (.surveil #[topId] #[])
  let gMay0 := gBase.applyEffect p0 { body := Instruction.may .you none (Instruction.drawFixed 1) } #[]
  let gMay1 := mustApply gMay0 p0 .decline
  let gOr0 := gBase.applyEffect p0 {
    body := .chooseModes {
      modes := #[{ body := Instruction.drawFixed 1 }, { body := Instruction.gainLifeFixed 2 }]
      chooseAtResolution := true
    }
  } #[]
  let gOr1 :=
    match gOr0.apply p0 (.chooseMode 1) with
    | .ok g => g
    | .error _ => gOr0
  let gUnless0 := gBase.applyEffect p0 {
    targets := .player
    body := .unlessPays (.target 0) (CostSpec.ofGeneric 1) (Instruction.drawFixed 1)
  } #[Target.player p0]
  let gUnless1 := mustApply gUnless0 p0 .decline

  let directFramesOk :=
    gBase.continuations.isEmpty &&
    gScry0.continuations.size == 1 && gScry1.continuations.isEmpty &&
    gScryDraw0.continuations.size == 1 && gScryDraw1.continuations.isEmpty &&
    gSurv0.continuations.size == 1 && gSurv1.continuations.isEmpty &&
    gMay0.continuations.size == 1 && gMay1.continuations.isEmpty &&
    gOr0.continuations.size == 1 && gOr1.continuations.isEmpty &&
    gUnless0.continuations.size == 1 && gUnless1.continuations.isEmpty

  -- 2b. Direct calls to `applyAbilityEffect` (chapter mana, each-player damage, monarch token) when
  --     `gBase.continuations.isEmpty` wrap cleanly and leave no stray `ContinuationFrame` when finished:
  let gChap0 := gBase.applyAbilityEffect p0 (Effect.chapterAddMana (.colored .green)) #[] none
  let gFra0 := gBase.applyAbilityEffect p0 { body := Instruction.dealDamageFixed (.players .eachPlayer) 1 } #[] none
  let gFrc0 :=
    gBase.applyAbilityEffect p0
      { body := Instruction.ifThen (.playerPred .you .isMonarch) (Instruction.createTokensFixed .gingerbrute 1) } #[] none

  let entrypointsFramesOk :=
    gChap0.continuations.isEmpty &&
    gFra0.continuations.isEmpty && (gFra0.player p0).life == 19 &&
    gFrc0.continuations.isEmpty

  mustHold "2a.directFramesOk" directFramesOk &&
  mustHold "2b.entrypointsFramesOk" entrypointsFramesOk &&
  mustHold "2.replay"
    (replayOk #[gScry0, gScry1, gScryDraw0, gScryDraw1, gSurv0, gSurv1,
      gMay0, gMay1, gOr0, gOr1, gUnless0, gUnless1,
      gChap0, gFra0, gFrc0])

end Phase31Item2EventAlignment

/-! ### Phase 31 Item 3: Post-pause arrival logging order and departed-player `stillInGame` guards -/
section Phase31Item3EventAlignment

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gBase := addPermanent (addPermanent miniAfterDraw bear p0 p0) bear p1 p1
  let p0Hand0 := (gBase.player p0).hand[0]!
  let p0Hand1 := (gBase.player p0).hand[1]!

  -- 3a. `Library.moveIdsInOrderLoop` with `prevMoved := some (p0Hand0, .library p0)` counts `p0Hand0`
  --     when it arrived in `.library p0` and logs the arrival message after moving `p0Hand1`:
  let (gMoved0, _) := gBase.move p0Hand0 (.library p0) none (libraryPosition := some .bottom) (cause := some testCause)
  let gLoopDone :=
    gMoved0.stepPostStep
      (.moveIdsInOrderLoop #[p0Hand1] (.library p0) "puts cards on bottom" (some testCause) 0 (some (p0Hand0, .library p0)))
  let moveOrderPrevOk :=
    gLoopDone.log.back? == some "puts cards on bottom" &&
    (gLoopDone.followMovedToZone? p0Hand1 (· == .library p0)).isSome

  -- 3b. Departed-player `stillInGame` guards across `Library`, `ResolutionEffects`,
  --     `Tokens`, `Interpreter`, `TriggeredAbilities`, and `Decisions`:
  let gLeft := gBase.playerLeavesGame p1
  let sIdx := gLeft.events.size
  let gReqShuf := gLeft.requestShuffle p1
  let gExTopPlay := gLeft.applyEffect p1
    { body := .moveZone (.topOfLibrary .you (.const 2)) .exile .exile
        { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } } } #[]
  let gEmpJace := gLeft.empowerJace p1 2
  let gHandDisc := gLeft.applyEffect p1
    { body := .moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard } #[]
  let gSurvLoop := gLeft.surveilMoveLoop p1 #[p0Hand0] none

  let noRulesSince (g : Game) : Bool :=
    g.pending == .none &&
    !(g.events.extract sIdx g.events.size).any (fun e =>
      match e.change with | .rules _ => true | .engine _ => false)
  let departedStillInGameOk :=
    #[gReqShuf, gEmpJace, gSurvLoop].all (fun g => g.events.size == sIdx) &&
    noRulesSince gExTopPlay &&
    noRulesSince gHandDisc

  mustHold "3a.moveOrderPrevOk" moveOrderPrevOk &&
  mustHold "3b.departedStillInGameOk" departedStillInGameOk &&
  mustHold "3.replay"
    (replayOk #[gMoved0, gLoopDone, gLeft])

end Phase31Item3EventAlignment

/-! ### Phase 31 Item 4: CR 608.2h `.equalSourceToughness` LKI propagation and Layer 1–6 characteristic reads -/
section Phase31Item4EventAlignment

#guard
  let p0 : PlayerId := ⟨0⟩
  -- 4a. CR 608.2h `.equalSourceToughness` LKI propagation:
  --     When a creature with toughness 5 leaves the battlefield before its trigger resolves,
  --     `applyGainLife` / `TriggerRead` uses `lastKnownToughness` (`wallSnap.toughness == some 5`)
  --     so `p0` gains 5 life!
  let wallDef : CardDef := {
    bear with
    name := "P31 Wall"
    power := some (.fixed 1)
    toughness := some (.fixed 5)
  }
  let gWall0 := addPermanent miniAfterDraw wallDef p0 p0
  let wallObj := (gWall0.permanentsOf p0).find? (·.name == "P31 Wall") |>.get!
  let wallSnap := gWall0.snapshot wallObj
  let (gWallGone, _) := gWall0.move wallObj.id (.graveyard p0) none (cause := some testCause)
  let lifeBefore := (gWallGone.player p0).life
  let gWallResolved :=
    gWallGone.applyTriggeredAbility p0
      (TriggeredAbility.mkTrigger .thisLeaves { body := Instruction.gainLife (.objectStat .toughness .this) })
      (some wallObj.id) #[] #[] wallSnap.power wallSnap.toughness
  let lkiToughnessOk :=
    wallSnap.toughness == some 5 &&
    (gWallResolved.player p0).life == lifeBefore + 5

  -- 4b. Layer 1–4 graveyard queries (`gyCreatureCards`, `graveyardCardTypeCount`,
  --     `instantSorceryInGraveyard`, and `.fra .powerPerCreatureAndPlaneswalkerCard`):
  --     An artifact card in `p0`'s graveyard with an active Layer 1 `.copy` effect copying a creature
  --     or an instant is counted by `gyCreatureCards`, `graveyardCardTypeCount`,
  --     `instantSorceryInGraveyard`, and `.fra .powerPerCreatureAndPlaneswalkerCard`:
  let relicDef : CardDef := { name := "P31 Relic", manaCost := ManaCost.empty, types := #[.artifact] }
  let boltDef : CardDef := { name := "P31 Bolt", manaCost := ManaCost.empty, types := #[.instant] }
  let goyfDef : CardDef := {
    bear with
    name := "P31 Goyf"
    power := some (.fixed 0)
    toughness := some (.fixed 1)
    staticAbilities := #[.powerPerCreatureAndPlaneswalkerCard]
  }
  let gGy0 := insertObject (addPermanent miniAfterDraw goyfDef p0 p0) relicDef p0 (.graveyard p0)
  let relicGyId := (gGy0.player p0).graveyard.back!
  let goyfId := (gGy0.permanentsOf p0).find? (·.name == "P31 Goyf") |>.get!.id
  let gGyAsCreature :=
    gGy0.createEffect (.layered (.objects #[relicGyId]) (.copy bear) .indefinite)
      (cause := some testCause)
  let gGyAsInstant :=
    gGy0.createEffect (.layered (.objects #[relicGyId]) (.copy boltDef) .indefinite)
      (cause := some testCause)
  let layeredGyReadsOk :=
    gGy0.gyCreatureCards p0 == 0 &&
    gGyAsCreature.gyCreatureCards p0 == 1 &&
    gGyAsCreature.power (gGyAsCreature.object! goyfId) == 1 &&
    gGy0.instantSorceryInGraveyard p0 == 0 &&
    gGyAsInstant.instantSorceryInGraveyard p0 == 1 &&
    gGyAsInstant.graveyardCardTypeCount == 1

  mustHold "4a.lkiToughnessOk" lkiToughnessOk &&
  mustHold "4b.layeredGyReadsOk" layeredGyReadsOk &&
  mustHold "4.replay"
    (replayOk #[gWallGone, gWallResolved, gGy0, gGyAsCreature, gGyAsInstant])

end Phase31Item4EventAlignment

/-! ### Phase 32 Item 1: `ContinuationFrame` exit cleanup and game-over resolution teardown -/
section Phase32Item1EventAlignment

namespace Part6G16

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def gBase := addPermanent (addPermanent miniAfterDraw bear p0 p0) hero p1 p1

#guard
  let p0Bear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!
  -- 1a. `finishResolutionChoice` pops an empty `ContinuationFrame {}` pushed by `beginResolutionChoice`
  --     before `promptTriggerTargetsIfNeeded` opens `Pending.chooseTargets`:
  let gHkStack :=
    gBase.putReflexiveTrigger p0 (some p0Bear.id)
      { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
      (lastKnownPower := some 1)
  let gHkChoseNet := mustApply gHkStack p0 (.chooseMode 0)
  let emptyFramePoppedBeforeTargetsOk :=
    gBase.continuations.isEmpty &&
    gHkStack.continuations.size == 1 &&
    (match gHkStack.pending with | .resolutionChoice q (.chooseOption (.mode (.stackTrigger _ 0 1 #[]) ..)) => q == p0 | _ => false) &&
    gHkChoseNet.pending == .chooseTargets p0 &&
    gHkChoseNet.continuations.isEmpty
  -- 1b. `finishResolutionChoice` and `finishAndGrantPriority` tear down active resolving stack entries
  --     and pop all `ContinuationFrame`s when `g.over` becomes true during `drainPendingContinuations`:
  let simpleAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) (Effect.gainLife 1)
  let gWithAbOnStack := gBase.putTriggeredAbilityOnStack p0 p0Bear simpleAb "triggers" (eventCause := some testCause)
  let abObjId := gWithAbOnStack.stack.back!.objectId
  let abSnap := gWithAbOnStack.snapshot (gWithAbOnStack.object! abObjId)
  let gResolvingLethal :=
    (((gWithAbOnStack.loseLife p1 20 (cause := some testCause)).change
      (.pushContinuationFrame {
        resolutionFinish := some (.ability abObjId abSnap p0 (some p0Bear.id) none)
      })).change (.pushContinuationFrame {})).change (.pushTask (.sbaFixpoint {}))
  let gFraGameOver := gResolvingLethal.finishResolutionChoice
  let gPrioGameOver := gResolvingLethal.finishAndGrantPriority p0
  let gameOverTeardownOk :=
    gFraGameOver.over &&
    gFraGameOver.continuations.isEmpty &&
    gFraGameOver.stack.isEmpty &&
    (gFraGameOver.findObject? abObjId).isNone &&
    gPrioGameOver.over &&
    gPrioGameOver.continuations.isEmpty &&
    gPrioGameOver.stack.isEmpty &&
    (gPrioGameOver.findObject? abObjId).isNone
  mustHold "1a.emptyFramePoppedBeforeTargetsOk" emptyFramePoppedBeforeTargetsOk &&
  mustHold "1.replay"
    (replayOk #[gHkStack]) &&
  mustHold "1.replay"
    (replayOk #[gHkChoseNet]) &&
  mustHold "1b.gameOverTeardownOk" gameOverTeardownOk &&
  mustHold "1.replay"
    (replayOk #[gResolvingLethal]) &&
  mustHold "1.replay"
    (replayOk #[gFraGameOver]) &&
  mustHold "1.replay"
    (replayOk #[gPrioGameOver])

#guard
  -- 1c. `ResolutionEffects.finishChooseCards` `.landsTappedGainLife` and
  --     `Continuations.stepPostStep` `.shuffleThenGainLife` pop their `ContinuationFrame` when
  --     `(g.player p0).library.size ≤ 1` and `g.continuations.isEmpty`:
  let gOneCardLib := gBase.mill p0 ((gBase.player p0).library.size - 1) (cause := some testCause)
  let gTwoCardWithForest := insertObject gOneCardLib forest p0 (.library p0)
  let forestId := (gTwoCardWithForest.player p0).library.back!
  let lifeBefore := (gTwoCardWithForest.player p0).life
  let gAfterLandsGain :=
    gTwoCardWithForest.finishChooseCards p0 #[forestId] (.landsTappedGainLife 3) (cause := some testCause)
  let gAfterShuffleGain :=
    gOneCardLib.stepPostStep (.shuffleThenGainLife p0 4)
  let smallLibShuffleFrameOk :=
    (gOneCardLib.player p0).library.size == 1 &&
    gOneCardLib.continuations.isEmpty &&
    gAfterLandsGain.pending == .none &&
    gAfterLandsGain.afterRandom == .none &&
    gAfterLandsGain.continuations.isEmpty &&
    (gAfterLandsGain.player p0).life == lifeBefore + 3 &&
    (gAfterLandsGain.permanentsOf p0).any (fun o => o.name == forest.name && o.status.tapped) &&
    gAfterShuffleGain.pending == .none &&
    gAfterShuffleGain.afterRandom == .none &&
    gAfterShuffleGain.continuations.isEmpty &&
    (gAfterShuffleGain.player p0).life == (gOneCardLib.player p0).life + 4
  mustHold "1c.smallLibShuffleFrameOk" smallLibShuffleFrameOk &&
  mustHold "1.replay"
    (replayOk #[gOneCardLib]) &&
  mustHold "1.replay"
    (replayOk #[gTwoCardWithForest]) &&
  mustHold "1.replay"
    (replayOk #[gAfterLandsGain]) &&
  mustHold "1.replay"
    (replayOk #[gAfterShuffleGain])

end Part6G16


end Phase32Item1EventAlignment

/-! ### Phase 32 Item 2: Stack-placed modal trigger prompt revalidation and unified `.restorePending` departed-player revalidation -/
section Phase32Item2EventAlignment

namespace Part6G17

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase := addPermanent (addPermanent g3 bear p0 p0) hero p1 p1

private def p0Bear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

#guard
  -- 2a. `.upToTriggerModes` revalidation on `q != p` and `q == p`:
  --     (i) Re-opens `.upToTriggerModes` when remaining choosable modes still exist;
  --     (ii) Finalizes `chosen == #[]` (recording `announced #[]` and `targetsAnnounced := true`)
  --          when no choosable mode remains after `p1` leaves;
  --     (iii) Finalizes non-empty `chosen == #[0]` when no further mode is choosable after `p1` leaves;
  --     (iv) Clears pending when `q == p` (`p0` concedes).
  let upToAb : TriggeredAbility := TriggeredAbility.mkTrigger .thisEnters Effect.enterChooseUpToXModes
  let xTwoSrc : GameObject := { p0Bear with chosenX := some 2 }
  let gUpToReopen0 := gBase.putTriggeredAbilityOnStack p0 xTwoSrc upToAb "enters" (eventCause := some testCause)
  let upToObjId1 := gUpToReopen0.stack.back!.objectId
  let gUpToReopen1 := gUpToReopen0.concede p1
  let gUpToLeaverConcede := gUpToReopen0.concede p0
  let tokenOnlyUpToAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger .thisEnters
      { Effect.enterChooseUpToXModes with
        body := .chooseModes {
          minModes := .const 0
          maxModes := .chosenX
          modes := #[
            { targets := (.ofDomain (.object .battlefield (.isToken true)))
              body := Instruction.destroy (.target 0) }
          ] } }
  let tokenOnlyModesDef : CardDef := {
    bear with
    name := "P32 UpTo Token Modal"
    triggeredAbilities := #[tokenOnlyUpToAb]
  }
  let (gWithP1Tok0, _) := (addPermanent g3 tokenOnlyModesDef p0 p0).createOneToken p1
    { bear with name := "P32 Token", isToken := true } (cause := some testCause)
  let tokModalSrc := { (gWithP1Tok0.permanentsOf p0).find? (·.name == "P32 UpTo Token Modal") |>.get! with chosenX := some 1 }
  let gUpToEmpty0 := gWithP1Tok0.putTriggeredAbilityOnStack p0 tokModalSrc tokenOnlyUpToAb "enters" (eventCause := some testCause)
  let upToEmptyId := gUpToEmpty0.stack.back!.objectId
  let preEmptyLeaveIdx := gUpToEmpty0.events.size
  let gUpToEmptyAfterLeave := gUpToEmpty0.concede p1
  let emptyFinalizedAnnounced :=
    (gUpToEmptyAfterLeave.events.extract preEmptyLeaveIdx gUpToEmptyAfterLeave.events.size).any fun e =>
      match e.change with
      | .rules (.cast (.announced oid #[] _ _)) => oid == upToEmptyId
      | _ => false
  let twoModesUpToAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger .thisEnters
      { Effect.enterChooseUpToXModes with
        body := .chooseModes {
          minModes := .const 0
          maxModes := .chosenX
          modes := #[
            { body := Instruction.gainLifeFixed 2 },
            { targets := (.ofDomain (.object .battlefield (.isToken true)))
              body := Instruction.destroy (.target 0) }
          ] } }
  let twoModesDef : CardDef := {
    bear with
    name := "P32 UpTo Two Modal"
    triggeredAbilities := #[twoModesUpToAb]
  }
  let (gWithTwoModal0, _) := (addPermanent g3 twoModesDef p0 p0).createOneToken p1
    { bear with name := "P32 Token 2", isToken := true } (cause := some testCause)
  let twoModalSrc := { (gWithTwoModal0.permanentsOf p0).find? (·.name == "P32 UpTo Two Modal") |>.get! with chosenX := some 2 }
  let gUpToChosen0 := gWithTwoModal0.putTriggeredAbilityOnStack p0 twoModalSrc twoModesUpToAb "enters" (eventCause := some testCause)
  let upToChosenId := gUpToChosen0.stack.back!.objectId
  let gUpToPicked0 := mustApply gUpToChosen0 p0 (.chooseMode 0)
  let preChosenLeaveIdx := gUpToPicked0.events.size
  let gUpToChosenAfterLeave := gUpToPicked0.concede p1
  let nonEmptyFinalizedAnnounced :=
    (gUpToChosenAfterLeave.events.extract preChosenLeaveIdx gUpToChosenAfterLeave.events.size).any fun e =>
      match e.change with
      | .rules (.cast (.announced oid #[0] _ _)) => oid == upToChosenId
      | _ => false
  let upToModesLeaveOk :=
    (match gUpToReopen1.pending with
     | .resolutionChoice q (.chooseOption (.mode (.stackTrigger oid 0 2 #[]) ..)) =>
       q == p0 && oid == upToObjId1
     | _ => false) &&
    gUpToLeaverConcede.pending == .none &&
    gUpToEmptyAfterLeave.pending == .none &&
    emptyFinalizedAnnounced &&
    (gUpToEmptyAfterLeave.stack.find? (·.objectId == upToEmptyId)).any (·.targetsAnnounced) &&
    gUpToChosenAfterLeave.pending == .none &&
    nonEmptyFinalizedAnnounced &&
    (gUpToChosenAfterLeave.stack.find? (·.objectId == upToChosenId)).any (·.targetsAnnounced)
  mustHold "2a.upToModesLeaveOk" upToModesLeaveOk &&
  mustHold "2.replay"
    (replayOk #[gUpToReopen0]) &&
  mustHold "2.replay"
    (replayOk #[gUpToReopen1]) &&
  mustHold "2.replay"
    (replayOk #[gUpToLeaverConcede]) &&
  mustHold "2.replay"
    (replayOk #[gUpToEmpty0]) &&
  mustHold "2.replay"
    (replayOk #[gUpToEmptyAfterLeave]) &&
  mustHold "2.replay"
    (replayOk #[gUpToChosen0]) &&
  mustHold "2.replay"
    (replayOk #[gUpToPicked0]) &&
  mustHold "2.replay"
    (replayOk #[gUpToChosenAfterLeave])

#guard
  -- 2b. `.stackTrigger` (`0..max`, `.eventAmount` reflexive trigger) revalidation on `q != p`:
  --     (i) Re-opens `.stackTrigger` when modes remain choosable;
  --     (ii) Finalizes `chosen == #[1, 2]` (when `left == 3` and mode 0 `Net — Target creature`
  --          loses the only creature on the battlefield with `p1`), announcing `#[1, 2]` and
  --          transitioning to `Pending.chooseTargets p0` for mode 1 (`Explosive`);
  --     (iii) Clears `.stackTrigger` when `objId` is not on the stack.
  let gHkReopen0 :=
    gBase.putReflexiveTrigger p0 (some p0Bear.id)
      { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
      (lastKnownPower := some 2)
  let hkObjId1 := gHkReopen0.stack.back!.objectId
  let gHkReopen1 := gHkReopen0.concede p1
  let gNoP0Creature := addPermanent g3 hero p1 p1
  let gHkFin0 :=
    gNoP0Creature.putReflexiveTrigger p0 none
      { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
      (lastKnownPower := some 3)
  let hkFinObjId := gHkFin0.stack.back!.objectId
  let gHkPicked12 := mustApply (mustApply gHkFin0 p0 (.chooseMode 1)) p0 (.chooseMode 2)
  let preHkLeaveIdx := gHkPicked12.events.size
  let gHkAfterP1Leave := gHkPicked12.concede p1
  let hkFinalizedAnnounced :=
    (gHkAfterP1Leave.events.extract preHkLeaveIdx gHkAfterP1Leave.events.size).any fun e =>
      match e.change with
      | .rules (.cast (.announced oid #[1, 2] _ _)) => oid == hkFinObjId
      | _ => false
  let gHkNoneObj :=
    ((gBase.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.chooseOption (.mode (.stackTrigger ⟨99999⟩ 0 2 #[])))))).concede p1
  let hawkeyeLeaveOk :=
    (match gHkReopen1.pending with
     | .resolutionChoice q (.chooseOption (.mode (.stackTrigger oid 0 2 #[]) ..)) =>
       q == p0 && oid == hkObjId1
     | _ => false) &&
    hkFinalizedAnnounced &&
    gHkAfterP1Leave.pending == .chooseTargets p0 &&
    gHkAfterP1Leave.continuations.isEmpty &&
    gHkNoneObj.pending == .none
  mustHold "2b.hawkeyeLeaveOk" hawkeyeLeaveOk &&
  mustHold "2.replay"
    (replayOk #[gHkReopen0]) &&
  mustHold "2.replay"
    (replayOk #[gHkReopen1]) &&
  mustHold "2.replay"
    (replayOk #[gHkFin0]) &&
  mustHold "2.replay"
    (replayOk #[gHkPicked12]) &&
  mustHold "2.replay"
    (replayOk #[gHkAfterP1Leave]) &&
  mustHold "2.replay"
    (replayOk #[gHkNoneObj])

#guard
  -- 2c. `.stackTrigger` (off-stack) and `.stackTriggerUnused` on `q != p` (on-stack vs off-stack) and `q == p`:
  let unusedAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) Effect.triggerGollumMode
  let gUnused0 := gBase.putTriggeredAbilityOnStack p0 p0Bear unusedAb "triggers" (eventCause := some testCause)
  let unusedObjId := gUnused0.stack.back!.objectId
  let gUnusedKeep := gUnused0.concede p1
  let gUnusedGone := (gUnused0.ceaseToExist unusedObjId (cause := some testCause)).concede p1
  let gHydeOnStack :=
    ((gBase.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.chooseOption (.mode (.stackTrigger unusedObjId 1 1 #[]) #[0, 1])))))
  let gHydeGone := gHydeOnStack.concede p1
  let stackHydeAndUnusedOk :=
    (match gUnusedKeep.pending with
     | .resolutionChoice q (.chooseOption (.mode (.stackTriggerUnused oid ..) ..)) => q == p0 && oid == unusedObjId
     | _ => false) &&
    gUnusedGone.pending == .none &&
    gHydeGone.pending == .none
  mustHold "2c.stackHydeAndUnusedOk" stackHydeAndUnusedOk &&
  mustHold "2.replay"
    (replayOk #[gUnused0]) &&
  mustHold "2.replay"
    (replayOk #[gUnusedKeep]) &&
  mustHold "2.replay"
    (replayOk #[gUnusedGone]) &&
  mustHold "2.replay"
    (replayOk #[gHydeGone])

#guard
  -- 2d. `Pending.promptPlayer?` and unified `Continuations.stepWorkStep` `.restorePending`:
  let p1CostPickPrompt : Pending := .resolutionChoice p1 (.chooseObjects {
    prompt := "may discard a card"
    policy := .costPick .discardACard none true
    action := .payPickThen .discardACard (Instruction.drawFixed 1) none
  })
  let promptPlayerHelperOk :=
    Pending.none.promptPlayer? == none &&
    Pending.declareAttackers.promptPlayer? == none &&
    Pending.declareBlockers.promptPlayer? == none &&
    (Pending.resolveRandom (.chooseIndex 2)).promptPlayer? == none &&
    (Pending.chooseMode p0).promptPlayer? == some p0 &&
    (Pending.chooseTargets p0).promptPlayer? == some p0 &&
    p1CostPickPrompt.promptPlayer? == some p1 &&
    (Pending.resolveRandom (.shuffleLibrary p1)).promptPlayer? == some p1 &&
    (Pending.resolveRandom (.orderInto #[] (.library p1) none)).promptPlayer? == some p1 &&
    (Pending.resolveRandom (.orderInto #[] (.hand p1) none)).promptPlayer? == some p1 &&
    (Pending.resolveRandom (.orderInto #[] (.graveyard p1) none)).promptPlayer? == some p1 &&
    (Pending.resolveRandom (.orderInto #[] (.outside p1) none)).promptPlayer? == some p1
  -- When `p0` is still in game and `p1` departed (`departed == #[p1]`), `.restorePending (.chooseTargets p0)`
  -- runs `redirectPendingAfterLeave p1` -> `.resumeChooseTargetsAfterLeave p0`, removing `p0`'s targetless
  -- stack trigger (CR 603.3d) rather than short-circuiting to `openPrompt`:
  let oppCreatureTrig : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.gainLife .you) { targets := .oppCreature, body := Instruction.tap (.target 0) }
  let gTrigOnP1 := gBase.putTriggeredAbilityOnStack p0 p0Bear oppCreatureTrig "triggers" (eventCause := some testCause)
  let trigTargetId := gTrigOnP1.stack.back!.objectId
  let gP1Gone := gTrigOnP1.playerLeavesGame p1
  let gRestoreTargetsAfterDep :=
    (gP1Gone.stepWorkStep (.restorePending (.chooseTargets p0) none #[p1])).runUntilIdleOrPrompt 0
  -- When `p1` ALREADY left the game before `.restorePending` was queued (`departed == #[]`),
  -- `effectiveDeparted` prepends `p1` from `p.promptPlayer?` so `p1CostPickPrompt` is declined:
  let gLeftP1 := gBase.playerLeavesGame p1
  let gRestorePreDeparted :=
    gLeftP1.stepWorkStep (.restorePending p1CostPickPrompt none #[])
  let gLeftP0 := gBase.playerLeavesGame p0
  let gRestorePreDepartedAttackers :=
    gLeftP0.stepWorkStep (.restorePending .declareAttackers none #[])
  let unifiedRestorePendingOk :=
    promptPlayerHelperOk &&
    gRestoreTargetsAfterDep.pending != .chooseTargets p0 &&
    (gRestoreTargetsAfterDep.findObject? trigTargetId).isNone &&
    gRestorePreDeparted.pending == .none &&
    gRestorePreDeparted.log.back? == some s!"{(gLeftP1.player p1).name} declines (CR 800.4f)" &&
    gRestorePreDepartedAttackers.pending != .declareAttackers
  mustHold "2d.unifiedRestorePendingOk" unifiedRestorePendingOk &&
  mustHold "2.replay"
    (replayOk #[gTrigOnP1]) &&
  mustHold "2.replay"
    (replayOk #[gP1Gone]) &&
  mustHold "2.replay"
    (replayOk #[gRestoreTargetsAfterDep]) &&
  mustHold "2.replay"
    (replayOk #[gLeftP1]) &&
  mustHold "2.replay"
    (replayOk #[gRestorePreDeparted]) &&
  mustHold "2.replay"
    (replayOk #[gLeftP0]) &&
  mustHold "2.replay"
    (replayOk #[gRestorePreDepartedAttackers])

end Part6G17


end Phase32Item2EventAlignment

/-! ### Phase 32 Item 3: `redirectPendingAfterLeave` `q != p` `.mayCastExiledElseDamage` & object-referencing `ResolutionChoice` revalidation, and `stillInGame` entry guards -/
section Phase32Item3EventAlignment

namespace Part6G18

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def dfcDef : CardDef := { bear with name := "P32 DFC", otherFace := some { hero with name := "P32 Back" } }

private def gBase :=
  addPermanent
    (addPermanent (addPermanent g3 bear p0 p0) bear p1 p1)
    dfcDef p1 p1

private def p0BearId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

#guard
  -- 3a. `.mayCastExiledElseDamage`:
  --     (i) `q != p` when `cardId` (owned by `p1` in `.exile`) leaves the game with `p1`:
  --         clears the prompt and deals `n` damage to remaining opponent `p2`;
  --     (ii) `q != p` when `cardId` is owned by `p0` (still in `.exile`): keeps the prompt open;
  --     (iii) `q == p` with `TaskFrame.interp`: declines cleanly, logs
  --         `"declines (CR 800.4f)"`, and deals `n` damage to remaining opponents.
  let gWithP1Exiled := insertObject gBase bear p1 .exile
  let p1ExiledId := (gWithP1Exiled.objects.filter (fun o => o.owner == p1 && o.zone == .exile))[0]!.id
  let p2LifeBefore := (gWithP1Exiled.player p2).life
  let p1ExPrompt : Pending := .resolutionChoice p0 (.castDuringResolution {
    eligible := #[p1ExiledId]
    withoutPaying := false
    acceptSingle := true
    filter := .fromExileNonland
    cleanup := .none
  })
  let gCastExP1Card :=
    (gWithP1Exiled.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0, sourceId := some p0BearId }
        queue := #[]
        stack := #[.onBoolChoice .noop (Instruction.dealDamageFixed (.players .opponents) 3)]
      }),
      .pending p1ExPrompt ]).concede p1
  let gWithP0Exiled := insertObject gBase bear p0 .exile
  let p0ExiledId := (gWithP0Exiled.objects.filter (fun o => o.owner == p0 && o.zone == .exile))[0]!.id
  let p0ExPrompt : Pending := .resolutionChoice p0 (.castDuringResolution {
    eligible := #[p0ExiledId]
    withoutPaying := false
    acceptSingle := true
    filter := .fromExileNonland
    cleanup := .none
  })
  let gCastExP0Card :=
    ((gWithP0Exiled.change (.pushContinuationFrame {})).change (.pending p0ExPrompt)).concede p1
  let gCastExSelfLeave :=
    (gWithP0Exiled.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p1 }
        queue := #[]
        stack := #[.onBoolChoice (Instruction.drawFixed 1) (Instruction.dealDamageFixed (.players .opponents) 2)]
      }),
      .pending (.resolutionChoice p1 (.chooseBool "may cast or deal 2 damage")) ]).concede p1
  let mayCastExiledLeaveOk :=
    gCastExP1Card.pending != p1ExPrompt &&
    (gCastExP1Card.player p2).life == p2LifeBefore - 3 &&
    gCastExP0Card.pending == p0ExPrompt &&
    gCastExSelfLeave.topInterp?.isNone &&
    gCastExSelfLeave.log.any (·.endsWith "declines (CR 800.4f)") &&
    (gCastExSelfLeave.player p0).life == (gWithP0Exiled.player p0).life - 2 &&
    (gCastExSelfLeave.player p2).life == (gWithP0Exiled.player p2).life - 2
  mustHold "3a.mayCastExiledLeaveOk" mayCastExiledLeaveOk &&
  mustHold "3.replay"
    (replayOk #[gCastExP1Card]) &&
  mustHold "3.replay"
    (replayOk #[gCastExP0Card]) &&
  mustHold "3.replay"
    (replayOk #[gCastExSelfLeave])

#guard
  let p1BearId := (gBase.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let p1DfcId := (gBase.permanentsOf p1).find? (·.name == "P32 DFC") |>.get!.id
  -- 3b. Object-referencing `ResolutionChoice` prompts on `q != p` when `p1`'s permanent leaves with `p1`:
  let gTopBot :=
    (gBase.beginResolutionChoice p0 (.chooseOption (.mode (.interp (isLibrary := true) (cardId? := some p1BearId))))).concede p1
  let gChooseKw :=
    (gBase.beginResolutionChoice p0 (.chooseOption (.keyword p1BearId #[Keyword.trample, Keyword.deathtouch]))).concede p1
  let gBecomePT :=
    (gBase.beginResolutionChoice p0 (.chooseBool "may become base 4/4" (guard := { liveOnBattlefield := #[p1BearId] }))).concede p1
  let gPlusOne :=
    ((gBase.addPlusOnePlusOneTo (gBase.object! p1BearId) 1 (cause := some testCause)).beginResolutionChoice
      p0 (.chooseBool "may move a +1/+1 counter" (guard := { counterOnSource? := some (p1BearId, .plusOnePlusOne) }))).concede p1
  let gMoveAll :=
    (gBase.beginResolutionChoice p0 (.chooseBool "may move all counters" (guard := { liveOnBattlefield := #[p0BearId, p1BearId] }))).concede p1
  let gTapSrc :=
    (gBase.beginResolutionChoice p0
      (.chooseBool "may tap it" (cost? := some (CostSpec.ofItems #[.tapSelf])) (sourceId := some p1BearId)
        (guard := { untappedSource? := some p1BearId }))).concede p1
  let gWithRestCard := insertObject gBase hero p0 .exile
  let restCardId := (gWithRestCard.objects.filter (fun o => o.owner == p0 && o.zone == .exile && o.name == hero.name))[0]!.id
  let gNickFury :=
    ((gWithRestCard.beginResolutionChoice p0
      (.chooseBool "may transform it" (guard := { liveOnBattlefield := #[p1DfcId] }))).pushTask
      (.work (.finishPostStep (.putRestOnBottomRandom p0 #[restCardId] none)))).concede p1
  let gWithTwoRestCards := insertObject gWithRestCard forest p0 .exile
  let restCard2Id := (gWithTwoRestCards.objects.filter (fun o => o.owner == p0 && o.zone == .exile && o.name == forest.name))[0]!.id
  let gNickFuryTwoRest :=
    ((gWithTwoRestCards.beginResolutionChoice p0
      (.chooseBool "may transform it" (guard := { liveOnBattlefield := #[p1DfcId] }))).pushTask
      (.work (.finishPostStep (.putRestOnBottomRandom p0 #[restCardId, restCard2Id] none)))).concede p1
  let nickFuryTwoRestRandomOk :=
    match gNickFuryTwoRest.pending with
    | .resolveRandom (.orderInto ids (.library q) _) =>
      q == p0 && ids == #[restCardId, restCard2Id]
    | _ => false
  let objFraChoicesLeaveOk :=
    gTopBot.pending == .none && gTopBot.continuations.isEmpty &&
    gChooseKw.pending == .none && gChooseKw.continuations.isEmpty &&
    gBecomePT.pending == .none && gBecomePT.continuations.isEmpty &&
    gPlusOne.pending == .none && gPlusOne.continuations.isEmpty &&
    gMoveAll.pending == .none && gMoveAll.continuations.isEmpty &&
    gTapSrc.pending == .none && gTapSrc.continuations.isEmpty &&
    gNickFury.pending == .none && gNickFury.continuations.isEmpty &&
    (gNickFury.followMovedToZone? restCardId (· == .library p0)).isSome &&
    (gNickFury.player p0).library[0]? == (gNickFury.followMovedToZone? restCardId (· == .library p0)).map (·.id) &&
    nickFuryTwoRestRandomOk
  mustHold "3b.objFraChoicesLeaveOk" objFraChoicesLeaveOk &&
  mustHold "3.replay"
    (replayOk #[gTopBot]) &&
  mustHold "3.replay"
    (replayOk #[gChooseKw]) &&
  mustHold "3.replay"
    (replayOk #[gBecomePT]) &&
  mustHold "3.replay"
    (replayOk #[gPlusOne]) &&
  mustHold "3.replay"
    (replayOk #[gMoveAll]) &&
  mustHold "3.replay"
    (replayOk #[gTapSrc]) &&
  mustHold "3.replay"
    (replayOk #[gNickFury]) &&
  mustHold "3.replay"
    (replayOk #[gNickFuryTwoRest])

#guard
  -- 3c. Departed-player `stillInGame` guards on `beginMayDiscardDraw`, `beginSacrificeCreature`,
  --     and unified greatest-mana-value sacrifice:
  let gLeft := gBase.playerLeavesGame p1
  let sIdx := gLeft.events.size
  let gMayDisc := gLeft.beginMayDiscardDraw p1 2
  let gSacCr := gLeft.beginSacrificeCreature p1
  let sacGreatestEff : Effect := {
    body := .moveZone
      (.inZones .battlefield (.all #[.any #[.hasType .creature, .hasType .planeswalker], .controlledBy .you]))
      .graveyard .sacrifice
      { choice? := some { chooser := .player .you, count := .exact (.const 1), extremeMetric? := some (true, .stat .manaValue) } }
  }
  let gSacGreatest := gLeft.applyEffect p1 sacGreatestEff #[]
  let noRulesChange (g : Game) : Bool :=
    g.pending == .none &&
    g.continuations.isEmpty &&
    (g.events.extract sIdx g.events.size).all (fun e => match e.change with | .rules _ => false | _ => true)
  let stillInGameGuardsOk :=
    gMayDisc.events.size == sIdx && gMayDisc.pending == .none &&
    gSacCr.events.size == sIdx && gSacCr.pending == .none &&
    noRulesChange gSacGreatest
  mustHold "3c.stillInGameGuardsOk" stillInGameGuardsOk &&
  mustHold "3.replay"
    (replayOk #[gLeft])

end Part6G18


end Phase32Item3EventAlignment

/-! ### Phase 33 Item 1: Game-over active-resolution teardown, ward `outerCont?` ordering, `Core.clearMay`, and `redirectPendingAfterLeave` scratch cleanup -/
section Phase33Item1EventAlignment

private def mustApply33i1 (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Phase33Item1EventAlignment apply failed: {e}"

namespace Part6G19

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def gBase := addPermanent (addPermanent miniAfterDraw bear p0 p0) hero p1 p1

private def p0Bear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

-- 1a. Game-over active-resolution & transient prompt/proposal/task teardown across
--     `completeActiveResolutions`, `concede`, `receivePriority`, `Concede.runConcedeTail`,
--     and `finishHostRandom`:
private def simpleAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) (Effect.gainLife 1)

#guard
  let gAbStack := gBase.putTriggeredAbilityOnStack p0 p0Bear simpleAb "triggers" (eventCause := some testCause)
  let abObjId := gAbStack.stack.back!.objectId
  let abSnap := gAbStack.snapshot (gAbStack.object! abObjId)
  let dummyProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := abObjId
    original := gAbStack.object! abObjId
    originalSnapshot := abSnap
  }
  let gMidResDirty :=
    (gAbStack.change (.pushContinuationFrame {
      resolutionFinish := some (.ability abObjId abSnap p0 (some p0Bear.id) none)
    })).changes #[
      .pending (.chooseMode p0),
      .afterRandom (.gainLife p0 1),
      .proposedSpell (some dummyProp),
      .pushProposalScope p0 (.spell true),
      .pushTask (.sbaFixpoint {}),
      .pushTask (.sbaFixpoint {}) ]
  let isTornDown (g : Game) : Bool :=
    g.over &&
    g.continuations.isEmpty &&
    g.stack.isEmpty &&
    (g.findObject? abObjId).isNone &&
    g.pending == .none &&
    g.afterRandom == .none &&
    g.proposedSpell.isNone &&
    g.proposalCheckpoints.isEmpty &&
    g.tasks.isEmpty
  let gConcedeOver := gMidResDirty.concede p1
  let gLethalMidRes := gMidResDirty.loseLife p1 20 (cause := some testCause)
  let gLethalOver := gLethalMidRes.checkSBACounted.1
  let gReceivePrioEntryOver := gLethalOver.receivePriority p0
  let gReceivePrioSbaOver :=
    (gLethalMidRes.changes #[
      .pending .none,
      .afterRandom .none,
      .setTasks (gLethalMidRes.tasks.filter TaskFrame.isProposalScope) ]).receivePriority p0
  let gFinishConcedeOver :=
    gLethalOver.runConcedeTail {}
  let gConcedeLoopOver :=
    gLethalOver.runConcedeTail { remaining := #[p1], midResolutionOrBatch := true }
  let gHostRandomOver := gLethalOver.finishHostRandom
  let gameOverTeardownOk :=
    isTornDown gConcedeOver &&
    isTornDown gReceivePrioEntryOver &&
    isTornDown gReceivePrioSbaOver &&
    isTornDown gFinishConcedeOver &&
    isTornDown gConcedeLoopOver &&
    isTornDown gHostRandomOver
  mustHold "1a.gameOverTeardownOk" gameOverTeardownOk &&
  mustHold "1.replay"
    (replayOk #[gConcedeOver]) &&
  mustHold "1.replay"
    (replayOk #[gReceivePrioEntryOver]) &&
  mustHold "1.replay"
    (replayOk #[gReceivePrioSbaOver]) &&
  mustHold "1.replay"
    (replayOk #[gFinishConcedeOver]) &&
  mustHold "1.replay"
    (replayOk #[gConcedeLoopOver]) &&
  mustHold "1.replay"
    (replayOk #[gHostRandomOver])

#guard
  -- 1b. `popEmptyTopContinuationFrames` in `drainPendingContinuations` and `.restorePending`
  --     (and `openPromptWith` frame push for `.resolutionChoice`):
  let gEmptyFrameBeforeTargets :=
    ((gBase.change (.pushContinuationFrame {})).change
      (.pushTask (.work (.restorePending (.chooseTargets p0))))).drainPendingContinuations
  let restoreChoice : ResolutionChoice := .chooseBool "may create a Treasure token"
  let gRestoreFraPushesFrame :=
    ((gBase.change (.pushContinuationFrame {})).change
      (.pushTask (.work (.restorePending (.resolutionChoice p0 restoreChoice))))).drainPendingContinuations
  let emptyTopFrameOk :=
    gBase.continuations.isEmpty &&
    gEmptyFrameBeforeTargets.pending == .chooseTargets p0 &&
    gEmptyFrameBeforeTargets.continuations.isEmpty &&
    gRestoreFraPushesFrame.pending == .resolutionChoice p0 restoreChoice &&
    gRestoreFraPushesFrame.continuations.size == 1
  -- 1c. Ward task ordering (`finishWardAndDrain`, `sacrificeForActivation` `.payWard`,
  --     and `afterWardResolved` guard):
  --     Paying ward with a queued `.work` task runs the `.work` task (which pauses on a
  --     prompt) BEFORE `.driver .afterWard` grants idle priority or pops frames prematurely:
  let gWithForest := addPermanent gBase forest p0 p0
  let fId := (gWithForest.permanentsOf p0).find? (·.name == forest.name) |>.get!.id
  let gWithMana := mustApply33i1 gWithForest p0 (.tapForMana fId (.colored .green))
  let gWardStack1 := gWithMana.putTriggeredAbilityOnStack p0 p0Bear simpleAb "triggers" (eventCause := some testCause)
  let wardAbId1 := gWardStack1.stack.back!.objectId
  let mayDisc1Prompt : Pending := .resolutionChoice p0 (.chooseObjects {
    candidates := gBase.discardableHandIds p0
    prompt := "may discard a card, then draw 1"
    policy := .range 0 1 true
    defaultPick := .agentLast 1
    action := .discardChain #[] (drawAfter := 1)
    acceptDiscardAlias := true
  })
  let gWardSetup :=
    ((gWardStack1.change (.pushContinuationFrame {})).changes #[
      .pending (.payWard p0 wardAbId1 (CostSpec.ofGeneric 1)),
      .pushTask (.work (.restorePending mayDisc1Prompt)) ])
  let gWardPaidMana := mustApply33i1 gWardSetup p0 .payGeneric
  let gWardStack2 := gBase.putTriggeredAbilityOnStack p0 p0Bear simpleAb "triggers" (eventCause := some testCause)
  let wardAbId2 := gWardStack2.stack.back!.objectId
  let gWardSacSetup :=
    ((gWardStack2.change (.pushContinuationFrame {})).changes #[
      .pending (.payWard p0 wardAbId2 (CostSpec.sacrificePermanents 1) #[]),
      .pushTask (.work (.restorePending mayDisc1Prompt)) ])
  let gWardPaidSac := mustApply33i1 gWardSacSetup p0 (.sacrifice p0Bear.id)
  let wardOuterOrderOk :=
    gWardPaidMana.pending == mayDisc1Prompt &&
    gWardPaidMana.tasks == #[.driver .afterWard] &&
    gWardPaidSac.pending == mayDisc1Prompt &&
    gWardPaidSac.tasks == #[.driver .afterWard]
  mustHold "1b.emptyTopFrameOk" emptyTopFrameOk &&
  mustHold "1.replay"
    (replayOk #[gEmptyFrameBeforeTargets]) &&
  mustHold "1.replay"
    (replayOk #[gRestoreFraPushesFrame]) &&
  mustHold "1c.wardOuterOrderOk" wardOuterOrderOk &&
  mustHold "1.replay"
    (replayOk #[gWardPaidMana]) &&
  mustHold "1.replay"
    (replayOk #[gWardPaidSac])

#guard
  let p2 : PlayerId := ⟨2⟩
  let g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })
  let g3Base := addPermanent (addPermanent (addPermanent g3 bear p0 p0) hero p1 p1) bear p2 p2
  let p1Hero3 := (g3Base.permanentsOf p1).find? (·.name == hero.name) |>.get!
  -- 1d. Unified `.chooseBool` departure handling (`.onBoolChoice` decline & illegal targets),
  --     `.chooseObjects` `.stashedCause none`, `.orderObjects`, and `.finishSearch` / `.maySearch`:
  let tapEff : Effect := {
    targets := .creature
    body := Instruction.may .you none (Instruction.tap (.target 0))
  }
  let gBeginMayAfterStale :=
    g3Base.applyEffect p0 tapEff #[Target.permanent p1Hero3.id]
  -- `q != p` on `.chooseBool` cancels when all targets became illegal:
  let gMayTargetGone := gBeginMayAfterStale.concede p1
  -- `q == p` on `.chooseBool` with `.onBoolChoice` `onNo` resumes `.ifYouDont` branch:
  let gMayIfYouDont :=
    (g3Base.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p1, sourceId := some p1Hero3.id }
        queue := #[]
        stack := #[.onBoolChoice (Instruction.gainLifeFixed 1) (Instruction.loseLifeFixed 3 .opponents)]
      }),
      .pending (.resolutionChoice p1 (.chooseBool "may gain 1 life")) ]).concede p1
  -- `.chooseObjects` (`.toHand`, `q == p`) clears `.stashedCause none`:
  let gChooseCardsLeave :=
    ((g3Base.change (.pushContinuationFrame { stashedCause := some testCause })).change
      (.pending (.resolutionChoice p1 (.chooseObjects {
        candidates := #[]
        prompt := "choose up to 1 card(s) for your hand"
        policy := .range 0 1 true
        action := .toHand
      })))).concede p1
  -- `.orderObjects` (`q != p` with `liveIds.size == 1` moves remaining card to bottom):
  let p0TopId := (g3Base.player p0).library.back!
  let p1TopId := (g3Base.player p1).library.back!
  let gOrderBotSingle :=
    ((g3Base.change (.pushContinuationFrame { stashedCause := some testCause })).change
      (.pending (.resolutionChoice p0 (.orderObjects #[p0TopId, p1TopId] (.library p0) "order bottom" (onTop := false))))).concede p1
  -- `.finishSearch` / `.maySearch` (`q == p` clears pending and frame; and `q != p` filters vanished `candidates`):
  let gSearchTargetLeaves :=
    ((g3Base.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p1 (.chooseObjects {
        candidates := #[p1TopId]
        prompt := "search for a card"
        policy := .range 0 1 true
        action := .finishSearch .hand none "a card"
      })))).concede p1
  let maySearchChoice (cands : Array ObjectId) : ResolutionChoice :=
    .chooseBool "may search for a card"
      (kind := .maySearch {
        candidates := cands
        prompt := "search for a card"
        policy := .range 0 1 true
        action := .finishSearch .hand none "a card"
      } none "a card")
  let gSearchOtherLeaves :=
    ((g3Base.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (maySearchChoice #[p0TopId, p1TopId])))).concede p1
  let mayAndScratchCleanupOk :=
    gMayTargetGone.pending == .none &&
    gMayTargetGone.topInterp?.isNone &&
    gMayTargetGone.continuations.isEmpty &&
    gMayTargetGone.log.any (· == "The target is no longer legal") &&
    gMayIfYouDont.pending == .none &&
    gMayIfYouDont.continuations.isEmpty &&
    gMayIfYouDont.log.any (·.endsWith "declines (CR 800.4f)") &&
    (gMayIfYouDont.player p0).life == (g3Base.player p0).life - 3 &&
    gChooseCardsLeave.stashedCause.isNone &&
    gOrderBotSingle.pending == .none &&
    gOrderBotSingle.continuations.isEmpty &&
    (gOrderBotSingle.player p0).library[0]? == (gOrderBotSingle.followMovedToZone? p0TopId (· == .library p0)).map (·.id) &&
    gSearchTargetLeaves.pending == .none &&
    gSearchTargetLeaves.continuations.isEmpty &&
    gSearchOtherLeaves.pending == .resolutionChoice p0 (maySearchChoice #[p0TopId])
  mustHold "1d.mayAndScratchCleanupOk" mayAndScratchCleanupOk &&
  mustHold "1.replay"
    (replayOk #[gBeginMayAfterStale]) &&
  mustHold "1.replay"
    (replayOk #[gMayTargetGone]) &&
  mustHold "1.replay"
    (replayOk #[gMayIfYouDont]) &&
  mustHold "1.replay"
    (replayOk #[gChooseCardsLeave]) &&
  mustHold "1.replay"
    (replayOk #[gOrderBotSingle]) &&
  mustHold "1.replay"
    (replayOk #[gSearchTargetLeaves]) &&
  mustHold "1.replay"
    (replayOk #[gSearchOtherLeaves])

end Part6G19


end Phase33Item1EventAlignment

end Mtg.Engine.EventTests
