import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/- Phase 16 isolation & replay tests:
   1. Pause-safe `amass` (fresh Army token & `+1/+1` counter `chooseReplacement`
      before `attachSourceTo`), library-reveal (`resolveRandomCreatureReveal`
      pausing before `putRestOnBottomRandom`), and mill-then-choose
      (`millThenPutFromGy` / `millThenChooseForHand` across replacement).
   2. `mayThen` `.maySacArtifactOrDiscard` (both sync and paused inside an active
      resolution frame before frame pop), `chooseTriggerOr` preserving outer
      `PendingReplacement`, and `turnFaceUp` (`SacrificeDiscard.sacrificeForActivation`
      deferring `turnedFaceUp` across `.chooseReplacement`).
   3. Sync-vs-paused replacement parity: Aura/permanent spell entry redirected to
      `.exile` (no `"enters the battlefield"` log or `afterPermanentEnters`, while
      normal paused Aura entry logs `"attached to {host}"`), and `Pumps` counter
      `putter` attribution + `n' == 0` early-exit + `.time` `syncImpendingNotACreature`.
   4. CR 603.2 / 603.4 `putQueuedTrigger` (already-triggered `wt.checked == true`
      not rechecked against post-event state), CR 603.4 / 608.2a resolution removal
      (`removedOnResolution` without `StackObjectEvent.resolved`), non-intervening
      trigger conditions unrechecked on resolution, and CR 702.176a Impending
      end-step trigger + intervening-`"if"` re-check.
   5. CR 608.2b / 115.1c / 702.16b target legality: targeted activated & non-FRA
      triggered ability all-targets-illegal removal, multi-slot spell per-slot
      validation & `skippedOptionalSlots : Array Nat` (`#[0]`), and CR 702.16b
      protection against ability sources.
   6. CR 704.3 / 704.8 SBA pre-704.5q counter-annihilation LKI & single-batch
      `Pending.chooseLegend` keeping Pass 1 open through `finishSbaSweep` (tokens
      704.5d, Sagas 715.4, Auras 704.5m, Equipment 704.5n).
   7. CR 111.8 token-flicker prohibition & simultaneous two-batch multi-target
      flicker.
   8. CR 603.10 `.creatureCardsPutIntoYourGy` (`after.creature && !after.token`)
      & CR 701.17c `ZoneVerb.mill` in public zones (`followMilledPublic?`).
   9. CR 800.4a/h leave-game continuation handling (`.chooseTargets` trigger
      checkpoint safety, `.chooseSacrificeCreature` last-player `finishChosenSacrifices`,
      multi-player `ResolutionChoice` queue advance, and `.chooseReplacement` transfer).
   10. CR 702.131a/b/d `citysBlessing` / `enduringStory` batch evaluation in
       `Core.closeBatch` + instant/sorcery `ascend` in `resolveTop`, and
       `Option BatchId` (`none` vs `some ⟨0⟩`) envelope fidelity. -/
section Phase16EventAlignment

private def headHuntDef : CardDef :=
  { bear with name := "Phase16 Head Hunt", staticAbilities := #[.exileOppDeathCreateWolf] }
private def samsonDef16 : CardDef :=
  { bear with name := "Phase16 Doc Samson", staticAbilities := #[.extraCounterOnPermanents] }
private def equipDef16 : CardDef := {
  name := "Phase16 Sword"
  manaCost := ManaCost.empty
  types := #[.artifact]
  subtypes := #[.equipment]
}
-- 1. Pause-safe `amass`, library-reveal, and mill-then-choose.
#guard
  -- 1a1. `amass` fresh Army token creation pausing on two non-commuting `entersWithExtraCounters`
  --      (`+1` vs `+2` `.plusOnePlusOne`) BEFORE `finishAmassOn` and BEFORE `attachSourceTo`!
  let gAF0 : Game := addPermanent (addPermanent miniAfterDraw equipDef16 me me) bear me me
  let eqFId := (gAF0.battlefield.filter (·.name == "Phase16 Sword"))[0]!.id
  let bFId := (gAF0.battlefield.filter (·.name == bear.name))[0]!.id
  let idEnt1 : ReplacementId := { kind := .entersWithExtraCounters, object := some eqFId, counterKind := some .plusOnePlusOne }
  let idEnt2 : ReplacementId := { kind := .entersWithExtraCounters, object := some bFId, counterKind := some .plusOnePlusOne }
  let gAF0 : Game := (gAF0.createEffect
    (.replacement { id := idEnt1, source := some eqFId, controller := some me, affectedPlayer := me,
                    kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
    (.replacement { id := idEnt2, source := some bFId, controller := some me, affectedPlayer := me,
                    kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)
  let gAFPaused : Game := gAF0.amass me .orc 2 (attach := some eqFId) (cause := some testCause)
  let freshArmyPausedOk : Bool :=
    (match gAFPaused.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    (gAFPaused.object! eqFId).attachedTo.isNone &&
    !(gAFPaused.permanentsOf me).any (fun o => gAFPaused.hasSubtype o .army)
  let gAFDone : Game := mustApply gAFPaused me (.chooseReplacement idEnt1)
  let freshArmiesDone := (gAFDone.permanentsOf me).filter (fun o => gAFDone.hasSubtype o .army)
  let freshArmyDoneOk : Bool :=
    gAFDone.pending == .none &&
    freshArmiesDone.size == 1 &&
    -- Entered with 1 + 2 = 3 `+1/+1` counters, then `finishAmassOn` added 2 -> 5 total, THEN `eqFId` attached!
    freshArmiesDone[0]!.status.plusOnePlusOne == 5 &&
    (gAFDone.object! eqFId).attachedTo == some freshArmiesDone[0]!.id

  -- 1a2. `finishAmassOn` pausing on two counter-put replacements (`+1` vs `×2`) BEFORE `attachSourceTo`!
  let gA0 : Game := addPermanent (addPermanent miniAfterDraw equipDef16 me me) samsonDef16 me me
  let eqId := (gA0.battlefield.filter (·.name == "Phase16 Sword"))[0]!.id
  let docId := (gA0.battlefield.filter (·.name == "Phase16 Doc Samson"))[0]!.id
  let idDocPlus : ReplacementId := { kind := .extraCounterOnPermanents, object := some docId, counterKind := some .plusOnePlusOne }
  let idCntDbl : ReplacementId := { kind := .multiplyCountersPut, object := some eqId }
  let gA0 : Game := gA0.createEffect
    (.replacement { id := idCntDbl, source := some eqId, controller := some me, affectedPlayer := me,
                    kind := .modifyCountersPut none (some .plusOnePlusOne) 0 2 }) (cause := some testCause)
  let gAP2 : Game := gA0.amass me .orc 2 (attach := some eqId) (cause := some testCause)
  let armiesAtP2 := (gAP2.permanentsOf me).filter (fun o => gAP2.hasSubtype o .army)
  let amassPaused2 : Bool :=
    armiesAtP2.size == 1 &&
    (match gAP2.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    (gAP2.object! eqId).attachedTo.isNone
  let gADone : Game := mustApply gAP2 me (.chooseReplacement idDocPlus)
  let armiesDone := (gADone.permanentsOf me).filter (fun o => gADone.hasSubtype o .army)
  let amassFinishedOk : Bool :=
    gADone.pending == .none &&
    armiesDone.size == 1 &&
    armiesDone[0]!.status.plusOnePlusOne == 6 &&
    (gADone.object! eqId).attachedTo == some armiesDone[0]!.id

  -- 1b. `resolveRandomCreatureReveal` pausing on `chooseReplacement` before `putRestOnBottomRandom`.
  let oddCreatureDef : CardDef := { bear with name := "Phase16 Odd Bear", staticAbilities := #[.asEntersChooseOddEven] }
  let gR0 : Game := insertObject miniAfterDraw oddCreatureDef me (.library me)
  let lib := (gR0.player me).library
  let chosenId := lib.back!
  let restId := lib[lib.size - 2]!
  let gRP : Game := gR0.resolveRandomCreatureReveal me #[chosenId, restId] chosenId (cause := some testCause)
  let revPausedOk : Bool :=
    (match gRP.pending with | .chooseReplacement p _ => p == me | _ => false) &&
    (gRP.player me).library.back? == some chosenId &&
    (gRP.player me).library[0]? != some restId
  let gRD : Game := mustApply gRP me (.chooseMode 1)
  let movedRest? := (gRD.followMovedToZone? restId (· == .library me)).map (·.id)
  let revDoneOk : Bool :=
    gRD.pending == .none &&
    gRD.battlefield.any (fun o => o.name == "Phase16 Odd Bear" && o.status.chosenOdd == some true) &&
    movedRest?.isSome &&
    movedRest? != some restId &&
    (gRD.player me).library[0]? == movedRest?

  -- 1c. `millThenPutFromGy` pausing on `chooseReplacement` when two graveyard exile redirects compete,
  --     AND still finding the milled creature card in `.exile` via CR 701.17c `followMilledPublic?`!
  let gM0 : Game := insertObject miniAfterDraw hero me (.library me)
  let topHero := (gM0.player me).library.back!
  let idEx1 : ReplacementId := { kind := .finalityCounterExile, object := some topHero }
  let idEx2 : ReplacementId := { kind := .exileOppDeath, object := some topHero }
  let gM0 : Game := (gM0.createEffect
    (.replacement { id := idEx1, affectedPlayer := me, kind := .exileInsteadOfGraveyard (some topHero) false })
    (cause := some testCause)).createEffect
    (.replacement { id := idEx2, affectedPlayer := me, kind := .exileInsteadOfGraveyard (some topHero) false })
    (cause := some testCause)
  let gMP : Game := gM0.millThenPutFromGy me 1 (fun o => gM0.isCreature o) (maxPut := some 1) (types := #[.creature])
  let millPausedOk : Bool :=
    (match gMP.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    !(gMP.player me).hand.any (fun id => (gMP.object! id).name == hero.name)
  let gMD : Game := mustApply gMP me (.chooseReplacement idEx1)
  let millDoneOk : Bool :=
    gMD.pending == .none &&
    (gMD.player me).hand.any (fun id => (gMD.object! id).name == hero.name)

  mustHold "1a1.freshArmyPausedOk" freshArmyPausedOk &&
  mustHold "1a1.freshArmyDoneOk" freshArmyDoneOk &&
  mustHold "1a2.amassPaused2" amassPaused2 &&
  mustHold "1a2.amassFinishedOk" amassFinishedOk &&
  mustHold "1b.revPausedOk" revPausedOk &&
  mustHold "1b.revDoneOk" revDoneOk &&
  mustHold "1c.millPausedOk" millPausedOk &&
  mustHold "1c.millDoneOk" millDoneOk &&
  mustHold "1.replay" ([gAFPaused, gAFDone, gAP2, gADone, gRP, gRD, gMP, gMD].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 2. `mayThen` `.maySacArtifactOrDiscard`, `chooseTriggerOr`, and `turnFaceUp` continuation ordering.
namespace Part3G2

private def _h0 :=
  let relicDef : CardDef := { name := "Phase16 Relic", manaCost := ManaCost.empty, types := #[.artifact] }
  -- Sequence `[may (sacrificeArtifactOrDiscardCard) (drawFixed 1), gainLifeFixed 3]` so we prove
  -- the optional body (draw 1) runs BEFORE the outer sequence step (gain 3 life) and BEFORE frame pop in BOTH sync and paused cases!
  let seqAb : TriggeredAbility :=
    TriggeredAbility.ofPattern .thisEnters (.seq #[
      Instruction.may .you (some CostSpec.sacrificeArtifactOrDiscardCard) (Instruction.drawFixed 1),
      Instruction.gainLifeFixed 3
    ])
  let gS0 := addPermanent (addPermanent miniAfterDraw bear me me) relicDef me me
  let srcId := (gS0.battlefield.filter (·.name == bear.name))[0]!.id
  let relId := (gS0.battlefield.filter (·.name == "Phase16 Relic"))[0]!.id
  let handBefore := (gS0.player me).hand.size
  -- 2a. Synchronous sacrifice inside `resolveTop` of `seqAb`:
  let gStSync := gS0.putTriggeredAbilityOnStack me (gS0.object! srcId) seqAb "enters"
    (eventCause := some testCause)
  let gPromptSync := gStSync.resolveTop
  let gSyncDone := mustApply gPromptSync me (.sacrifice relId)
  let syncMayOk :=
    (match gPromptSync.pending with | .resolutionChoice p (.chooseObjects { action := .payPickThen (.custom (.or _)) .., .. }) => p == me | _ => false) &&
    (gPromptSync.player me).life == 20 &&
    gSyncDone.pending == .none &&
    gSyncDone.stack.isEmpty &&
    gSyncDone.continuations.isEmpty &&
    (gSyncDone.player me).hand.size == handBefore + 1 &&
    (gSyncDone.player me).life == 23
  -- 2b. Paused sacrifice (`.finality` + `.untilEotExileIfDies` -> `Pending.chooseReplacement`) inside `resolveTop` of `seqAb`:
  let idExRel : ReplacementId := { kind := .untilEotExileIfDies, object := some relId }
  let gP0 := (gS0.createEffect
    (.replacement { id := idExRel, affectedPlayer := me, kind := .exileInsteadOfGraveyard (some relId) false })
    (cause := some testCause)).recordPutCounters relId .finality 1 (some me) (cause := some testCause)
  let gStP := gP0.putTriggeredAbilityOnStack me (gP0.object! srcId) seqAb "enters"
    (eventCause := some testCause)
  let gPromptP := gStP.resolveTop
  let gSacPaused := mustApply gPromptP me (.sacrifice relId)
  let gSacDone := mustApply gSacPaused me (.chooseReplacement idExRel)
  let pausedMayOk :=
    (match gSacPaused.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    (gSacPaused.player me).hand.size == handBefore &&
    (gSacPaused.player me).life == 20 &&
    !gSacPaused.stack.isEmpty &&
    gSacDone.pending == .none &&
    gSacDone.stack.isEmpty &&
    gSacDone.continuations.isEmpty &&
    (gSacDone.player me).hand.size == handBefore + 1 &&
    (gSacDone.player me).life == 23

  -- 2c. `chooseTriggerOr` preserving outer sequence step (`gainLifeFixed 4`):
  let orAb : TriggeredAbility :=
    TriggeredAbility.ofPattern .thisEnters (.seq #[
      .chooseModes {
        modes := #[{ body := Instruction.gainLifeFixed 2 }, { body := Instruction.drawFixed 1 }]
        chooseAtResolution := true
      },
      Instruction.gainLifeFixed 4
    ])
  let gOrSt := gS0.putTriggeredAbilityOnStack me (gS0.object! srcId) orAb "enters"
    (eventCause := some testCause)
  let gOrPrompt := gOrSt.resolveTop
  let gOrResolved := mustApply gOrPrompt me (.chooseMode 0)
  let trigOrOk :=
    (match gOrPrompt.pending with | .resolutionChoice p (.chooseOption (.mode (.interp false ..) ..)) => p == me | _ => false) &&
    (gOrPrompt.player me).life == 20 &&
    gOrResolved.pending == .none &&
    gOrResolved.stack.isEmpty &&
    gOrResolved.continuations.isEmpty &&
    (gOrResolved.player me).life == 26

  -- 2d. `SacrificeDiscard.sacrificeForActivation` `.turnFaceUp` deferring `GameEvent.turnedFaceUp`
  --     across `Pending.chooseReplacement` when sacrificing a creature to turn face up:
  let morphFaceDef : CardDef :=
    { creature "Phase16 MorphSpy" ManaCost.empty #[.human] 3 3 with keywords := #[.morph CostSpec.empty] }
  let gMf0 := addPermanent (addPermanent miniAfterDraw morphFaceDef me me) bear me me
  let mId := (gMf0.battlefield.filter (·.name == "Phase16 MorphSpy"))[0]!.id
  let fodderId := (gMf0.battlefield.filter (·.name == bear.name))[0]!.id
  let idExFod : ReplacementId := { kind := .untilEotExileIfDies, object := some fodderId }
  let gMf0 := ((setFaceDown gMf0 mId true).createEffect
    (.replacement { id := idExFod, affectedPlayer := me, kind := .exileInsteadOfGraveyard (some fodderId) false })
    (cause := some testCause)).recordPutCounters fodderId .finality 1 (some me) (cause := some testCause)
  let mObj := gMf0.object! mId
  let propMorph : ProposedSpell := {
    caster := me
    cost := ManaCost.empty
    spellId := mId
    sourceId := some mId
    original := mObj
    originalSnapshot := gMf0.snapshot mObj
    kind := .turnFaceUp
    needsSacrificeOther := true
  }
  let gMfPrompt := gMf0.changes #[.pushProposalScope me .turnFaceUp, .proposedSpell (some propMorph),
    .pending (.resolutionChoice me (.payProposalCost mId .sacrificeArtifactOrCreature))]
  let gMfPaused := mustApply gMfPrompt me (.sacrifice fodderId)
  let gMfDone := mustApply gMfPaused me (.chooseReplacement idExFod)
  let morphSacOk :=
    (match gMfPaused.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    -- Still face-down while sacrifice replacement choice is pending (CR 708.8)!
    (gMfPaused.object! mId).status.faceDown &&
    !gMfPaused.events.any (fun e =>
      match e.change with | .rules (.permanent (.turnedFaceUp eo)) => eo.id == some mId | _ => false) &&
    gMfDone.pending == .none &&
    !(gMfDone.object! mId).status.faceDown &&
    gMfDone.proposalCheckpoints.isEmpty &&
    gMfDone.proposedSpell.isNone &&
    gMfDone.events.any (fun e =>
      match e.change with | .rules (.permanent (.turnedFaceUp eo)) => eo.id == some mId | _ => false)
  let _ := headHuntDef
  (gSyncDone, gSacPaused, gSacDone, gOrPrompt, gOrResolved, gMfPaused, gMfDone,
   syncMayOk && pausedMayOk && trigOrOk && morphSacOk)
private def gMaySync := _h0.1
private def gMayPause := _h0.2.1
private def gMayPauseDone := _h0.2.2.1
private def gTrigOrPause := _h0.2.2.2.1
private def gTrigOrDone := _h0.2.2.2.2.1
private def gMorphSacPause := _h0.2.2.2.2.2.1
private def gMorphSacDone := _h0.2.2.2.2.2.2.1
private def step2ContOk := _h0.2.2.2.2.2.2.2

#guard
  mustHold "step2AllOk" step2ContOk

#guard
  mustHold "step2AllOk" ([gMaySync, gMayPause, gMayPauseDone, gTrigOrPause, gTrigOrDone, gMorphSacPause, gMorphSacDone].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G2

-- 3. Sync-vs-paused replacement parity (Aura/permanent `.exileInsteadOfStackLeave` & `Pumps` counter putters).
#guard
  let etbAuraDef : CardDef :=
    aura "Phase16 Exile Aura" ManaCost.empty "Enchant creature\nWhen Phase16 Exile Aura enters, you gain 5 life."
      (triggeredAbilities := #[TriggeredAbility.ofPattern .thisEnters (Instruction.gainLifeFixed 5)])
  let etbPermDef : CardDef := {
    bear with
    name := "Phase16 Exile Bear"
    triggeredAbilities := #[TriggeredAbility.ofPattern .thisEnters (Instruction.gainLifeFixed 5)]
  }
  let gE0 : Game := addPermanent miniAfterDraw bear me me
  let hostId := (gE0.battlefield.filter (·.name == bear.name))[0]!.id
  -- 3a. Aura spell redirected to `.exile` on stack leave: no `"enters the battlefield"` log, no ETB life gain!
  let gEA0 : Game := insertObject gE0 etbAuraDef me (.hand me)
  let auraH := (gEA0.player me).hand.back!
  let gEA1 : Game := mustApply (mustApply gEA0 me (.cast auraH)) me (.target (.permanent hostId))
  let auraSpellId := gEA1.stack.back!.objectId
  let gEA1 : Game := gEA1.createEffect
    (.replacement { id := { kind := .flashbackExile, object := some auraSpellId },
                    affectedPlayer := me, kind := .exileInsteadOfStackLeave (some auraSpellId) })
    (cause := some testCause)
  let logBeforeEA := gEA1.log.size
  let gEA2 : Game := gEA1.resolveTop
  let auraExileOk : Bool :=
    gEA2.objects.any (fun o => o.name == "Phase16 Exile Aura" && o.zone == .exile) &&
    !(gEA2.log.extract logBeforeEA gEA2.log.size).any (fun s => (s.splitOn "enters the battlefield").length > 1) &&
    gEA2.waitingTriggers.isEmpty &&
    (gEA2.player me).life == 20
  -- 3b. Creature spell redirected to `.exile` on stack leave: no `"enters the battlefield"` log, no ETB life gain!
  let gEP0 : Game := insertObject gE0 etbPermDef me (.hand me)
  let permH := (gEP0.player me).hand.back!
  let gEP1 : Game := mustApply gEP0 me (.cast permH)
  let permSpellId := gEP1.stack.back!.objectId
  let gEP1 : Game := gEP1.createEffect
    (.replacement { id := { kind := .flashbackExile, object := some permSpellId },
                    affectedPlayer := me, kind := .exileInsteadOfStackLeave (some permSpellId) })
    (cause := some testCause)
  let logBeforeEP := gEP1.log.size
  let gEP2 : Game := gEP1.resolveTop
  let permExileOk : Bool :=
    gEP2.objects.any (fun o => o.name == "Phase16 Exile Bear" && o.zone == .exile) &&
    !(gEP2.log.extract logBeforeEP gEP2.log.size).any (fun s => (s.splitOn "enters the battlefield").length > 1) &&
    gEP2.waitingTriggers.isEmpty &&
    (gEP2.player me).life == 20
  -- 3c. Normal paused Aura spell entry DOES log `"attached to Event Bear"` once the as-enters choice resolves!
  let oddAuraDef : CardDef := {
    aura "Phase16 Odd Aura" ManaCost.empty "Enchant creature" with
    staticAbilities := #[.asEntersChooseOddEven]
  }
  let gOA0 : Game := insertObject gE0 oddAuraDef me (.hand me)
  let oddAuraH := (gOA0.player me).hand.back!
  let gOA1 : Game := mustApply (mustApply gOA0 me (.cast oddAuraH)) me (.target (.permanent hostId))
  let logBeforeOA := gOA1.log.size
  let gOAPaused : Game := gOA1.resolveTop
  let gOADone : Game := mustApply gOAPaused me (.chooseMode 1)
  let oddAuraAttachLogOk : Bool :=
    (gOADone.log.extract logBeforeOA gOADone.log.size).any (fun s =>
      (s.splitOn "Phase16 Odd Aura enters the battlefield attached to Event Bear").length > 1)
  -- 3d. `Pumps` counter `putter` attribution (`opp` resolving context -> `putter == some opp`),
  --     `n' == 0` early-exit (`mult := 0`), and `addCounters .time` `syncImpendingNotACreature`:
  let impBearDef16 : CardDef := { bear with name := "Phase16 Impending Bear", keywords := #[.impending 1 CostSpec.empty] }
  let gPP0 : Game := insertObject gE0 impBearDef16 me (.hand me)
  let impH := (gPP0.player me).hand.back!
  let gPP1 : Game := mustApply (mustApply gPP0 me (.cast impH)) me (.announceAlternativeCast true)
  let gPP1Res : Game := gPP1.resolveTop
  let impId0 := (gPP1Res.battlefield.filter (·.name == "Phase16 Impending Bear"))[0]!.id
  let gPP2 : Game := gPP1Res.recordRemoveCountersMulti impId0 (gPP1Res.object! impId0).status.toCounterBag
    (byPlayer := some me) (cause := some testCause)
  let impPermId := (gPP2.battlefield.filter (·.name == "Phase16 Impending Bear"))[0]!.id
  let wasCreatureAtZero : Bool := gPP2.isCreature (gPP2.object! impPermId)
  let gPP3 : Game := gPP2.withResolvingContext none opp fun g =>
    g.addCounters (g.object! hostId) .indestructible 1 (cause := some (.oneShotEffect none none (some opp)))
  let gPP4 : Game := gPP3.addCounters (gPP3.object! impPermId) .time 1 (cause := some testCause)
  let gPP5 : Game := gPP4.createEffect
    (.replacement { id := { kind := .multiplyCountersPut, object := some hostId },
                    affectedPlayer := me, kind := .modifyCountersPut (some hostId) (some .lifelink) 0 0 })
    (cause := some testCause)
  let evBeforeZero := gPP5.events.size
  let logBeforeZero := gPP5.log.size
  let gPP6 : Game := gPP5.addCounters (gPP5.object! hostId) .lifelink 1 (cause := some testCause)
  let pumpsSubOk : Bool :=
    mustHold "3d.wasCrea" wasCreatureAtZero &&
    mustHold "3d.notCrea" (!gPP4.isCreature (gPP4.object! impPermId)) &&
    mustHold "3d.putter" (gPP3.events.any (fun e =>
      match e.change with
      | .rules (.permanent (.counters (.object eo) .indestructible (.put 1) (some p))) =>
        p == opp && eo.id == some hostId
      | _ => false)) &&
    mustHold "3d.zeroCnt" ((gPP6.object! hostId).status.toCounterBag.count .lifelink == 0) &&
    mustHold "3d.zeroEv" (!(gPP6.events.extract evBeforeZero gPP6.events.size).any (fun e =>
      match e.change with | .rules (.permanent (.counters ..)) => true | _ => false)) &&
    mustHold "3d.zeroLog" (gPP6.log.size == logBeforeZero)
  mustHold "3a.auraExileOk" auraExileOk &&
  mustHold "3b.permExileOk" permExileOk &&
  mustHold "3c.oddAuraAttachLogOk" oddAuraAttachLogOk &&
  pumpsSubOk &&
  mustHold "3.replayEA" (Game.replayEvents gEA2.events == gEA2 && allRulesEventsClassified gEA2) &&
  mustHold "3.replayEP" (Game.replayEvents gEP2.events == gEP2 && allRulesEventsClassified gEP2) &&
  mustHold "3.replayOA" (Game.replayEvents gOADone.events == gOADone && allRulesEventsClassified gOADone) &&
  mustHold "3.replayPP" (Game.replayEvents gPP6.events == gPP6 && allRulesEventsClassified gPP6)

-- 4. CR 603.2 / 603.4 `putQueuedTrigger`, CR 603.4 / 608.2a `removedOnResolution` without `resolved`,
--    non-intervening trigger condition unrechecked on resolution, & CR 702.176a Impending trigger.
#guard
  let whipTrig := TriggeredAbility.onThisAttack Effect.thisAttackEquippedDrain
  let gQ0 : Game := addPermanent miniAfterDraw bear me me
  let bId := (gQ0.battlefield.filter (·.name == bear.name))[0]!.id
  let wtChecked : WaitingTrigger := {
    controller := me
    source := gQ0.object! bId
    ability := whipTrig
    pattern := .thisAttacks
    checked := true
  }
  let gQ1 : Game := (gQ0.enqueueWaitingTriggers #[wtChecked]).receivePriority me
  let queuedWentOnStack : Bool := gQ1.stack.size == 1
  let abStackId := gQ1.stack.back!.objectId
  let preResIdx := gQ1.events.size
  let gQ2 : Game := gQ1.resolveTop
  let resSlice := gQ2.events.extract preResIdx gQ2.events.size
  let intervRemovedNoResolved : Bool :=
    gQ2.stack.isEmpty &&
    (gQ2.player opp).life == 20 &&
    resSlice.any (fun e =>
      match e.change with
      | .rules (.stackObject (.removedOnResolution eo)) => eo.id == some abStackId
      | _ => false) &&
    !resSlice.any (fun e =>
      match e.change with
      | .rules (.stackObject (.resolved ..)) => true
      | _ => false)

  let harnTrig := TriggeredAbility.onStep Effect.stepHarnessedFlicker
  let (gN1, harnStObj) : Game × GameObject := gQ0.putStackAbility (gQ0.object! bId) me (triggeredAbility := some harnTrig)
  let preNIdx := gN1.events.size
  let gN2 : Game := gN1.resolveTop
  let nonIntervResolved : Bool :=
    gN2.stack.isEmpty &&
    (gN2.events.extract preNIdx gN2.events.size).any (fun e =>
      match e.change with
      | .rules (.stackObject (.resolved eo ..)) => eo.id == some harnStObj.id
      | _ => false)

  let impDef4 : CardDef := { bear with name := "Phase16 Impending Elemental", keywords := #[.impending 2 CostSpec.empty] }
  let gI0 : Game := insertObject miniAfterDraw impDef4 me (.hand me)
  let impCard := (gI0.player me).hand.back!
  let gI1 : Game := (mustApply (mustApply gI0 me (.cast impCard)) me (.announceAlternativeCast true)).resolveTop
  let impPerm := (gI1.battlefield.filter (·.name == "Phase16 Impending Elemental"))[0]!.id
  let gI2 : Game := gI1.beginStep .end
  let impTrigStackId := gI2.stack.back!.objectId
  let impOnStackOk : Bool :=
    gI2.stack.size == 1 &&
    (gI2.object! impPerm).status.time == 2 &&
    !gI2.isCreature (gI2.object! impPerm)
  let gI3 : Game := gI2.recordRemoveCountersMulti impPerm (gI2.object! impPerm).status.toCounterBag (byPlayer := some me) (cause := some testCause)
  let preImpRes := gI3.events.size
  let gI4 : Game := gI3.resolveTop
  let impSlice := gI4.events.extract preImpRes gI4.events.size
  let impFizzledOk : Bool :=
    gI4.stack.isEmpty &&
    gI4.isCreature (gI4.object! impPerm) &&
    impSlice.any (fun e =>
      match e.change with
      | .rules (.stackObject (.removedOnResolution eo)) => eo.id == some impTrigStackId
      | _ => false) &&
    !impSlice.any (fun e =>
      match e.change with
      | .rules (.stackObject (.resolved ..)) => true
      | _ => false)
  mustHold "4a.queuedWentOnStack" queuedWentOnStack &&
  mustHold "4a.intervRemovedNoResolved" intervRemovedNoResolved &&
  mustHold "4b.nonIntervResolved" nonIntervResolved &&
  mustHold "4c.impOnStackOk" impOnStackOk &&
  mustHold "4c.impFizzledOk" impFizzledOk &&
  mustHold "4.replay" ([gQ1, gQ2, gN2, gI2, gI4].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 5. CR 608.2b / 115.1c / 702.16b multi-slot & ability target legality.
#guard
  let pingActDef : CardDef := {
    bear with
    name := "Phase16 Prodigal Bear"
    activatedAbilities := #[{
      cost := CostSpec.empty
      effect := Effect.dealDamageToTargetCreature 1
    }]
  }
  let gT0 : Game := addPermanent (addPermanent miniAfterDraw pingActDef me me) hero opp opp
  let pingerId := (gT0.battlefield.filter (·.name == "Phase16 Prodigal Bear"))[0]!.id
  let tgtHero := (gT0.battlefield.filter (·.name == hero.name))[0]!.id
  let gAct1 : Game := mustApply (mustApply gT0 me (.activate pingerId 0)) me (.target (.permanent tgtHero))
  let actStId := gAct1.stack.back!.objectId
  let (gAct2, _) : Game × ObjectId := gAct1.move tgtHero .exile none (cause := some testCause)
  let preActRes := gAct2.events.size
  let gAct3 : Game := gAct2.resolveTop
  let actFizzledOk : Bool :=
    gAct3.stack.isEmpty &&
    (gAct3.events.extract preActRes gAct3.events.size).any (fun e =>
      match e.change with
      | .rules (.stackObject (.removedOnResolution eo)) => eo.id == some actStId
      | _ => false) &&
    !(gAct3.events.extract preActRes gAct3.events.size).any (fun e =>
      match e.change with | .rules (.stackObject (.resolved ..)) => true | _ => false)

  let gTr0 : Game := addPermanent miniAfterDraw hero opp opp
  let trTgt := (gTr0.battlefield.filter (·.name == hero.name))[0]!.id
  let blinkAb := TriggeredAbility.onThisAttack Effect.thisAttackBlinkNontoken
  let (gTr1, trObj) : Game × GameObject := gTr0.putStackAbility (gTr0.object! trTgt) me (triggeredAbility := some blinkAb)
  let gTr1 : Game := (gTr1.setStackEntryTargets trObj.id #[Target.permanent trTgt] #[]).markTargetsAnnounced trObj.id true
  let (gTr2, _) : Game × ObjectId := gTr1.move trTgt (.graveyard opp) none (cause := some testCause)
  let preTrRes := gTr2.events.size
  let gTr3 : Game := gTr2.resolveTop
  let trigFizzledOk : Bool :=
    gTr3.stack.isEmpty &&
    (gTr3.events.extract preTrRes gTr3.events.size).any (fun e =>
      match e.change with
      | .rules (.stackObject (.removedOnResolution eo)) => eo.id == some trObj.id
      | _ => false) &&
    !(gTr3.events.extract preTrRes gTr3.events.size).any (fun e =>
      match e.change with | .rules (.stackObject (.resolved ..)) => true | _ => false)

  let mealSpellDef : CardDef := {
    name := "Phase16 Meal"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := Effect.plusOneUpToOneAndPlayerGainsLife 2 }
  }
  let gSlt0 : Game := insertObject (addPermanent miniAfterDraw bear me me) mealSpellDef me (.hand me)
  let sltBear := (gSlt0.battlefield.filter (·.name == bear.name))[0]!.id
  let mealH := (gSlt0.player me).hand.back!
  let gSlt1 : Game := mustApply gSlt0 me (.cast mealH)
  let gSlt2 : Game := mustApply gSlt1 me .decline
  let gSlt3 : Game := mustApply gSlt2 me (.target (.player opp))
  let mealSpellId := gSlt3.stack.back!.objectId
  let skippedRecordedOk : Bool :=
    gSlt3.stack.back!.skippedOptionalSlots == #[0] &&
    gSlt3.events.any (fun e =>
      match e.change with
      | .rules (.cast (.targeted sid #[Target.player p] #[] #[0])) => sid == mealSpellId && p == opp
      | _ => false)
  let gSlt4 : Game := gSlt3.resolveTop
  let swappedSlotsIllegal : Bool :=
    gSlt4.targetsAllIllegalForSpec me .upToOneCreatureThenPlayer
      #[Target.player opp, Target.permanent sltBear] (skippedOptionalSlots := #[])
  let skipSlotOk : Bool :=
    skippedRecordedOk &&
    (gSlt4.player opp).life == 22 &&
    (gSlt4.object! sltBear).status.plusOnePlusOne == 0 &&
    swappedSlotsIllegal

  let redPingerDef : CardDef := {
    pingActDef with
    name := "Phase16 Red Pinger"
    manaCost := ⟨#[.colored .red]⟩
  }
  let protRedDef : CardDef := {
    hero with
    name := "Phase16 Red-Proof Hero"
    keywords := #[.protection (.color (.literal .red))]
  }
  let gPr0 : Game := addPermanent (addPermanent miniAfterDraw redPingerDef me me) protRedDef opp opp
  let rPingId := (gPr0.battlefield.filter (·.name == "Phase16 Red Pinger"))[0]!.id
  let protId := (gPr0.battlefield.filter (·.name == "Phase16 Red-Proof Hero"))[0]!.id
  let legalsFromRed := gPr0.legalTargetsForSpec me .creature (some rPingId)
  let protSourceOk : Bool :=
    !legalsFromRed.contains (Target.permanent protId) &&
    legalsFromRed.contains (Target.permanent rPingId)

  mustHold "5a.actFizzledOk" actFizzledOk &&
  mustHold "5b.trigFizzledOk" trigFizzledOk &&
  mustHold "5c.skipSlotOk" skipSlotOk &&
  mustHold "5d.protSourceOk" protSourceOk &&
  mustHold "5.replay" ([gAct3, gTr3, gSlt4, gPr0].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 6. CR 704.3 / 704.8 pre-704.5q SBA LKI & single-batch `chooseLegend` resuming `finishSbaSweep`.
#guard
  let tinyDef : CardDef := creature "Phase16 Tiny" ManaCost.empty #[.spirit] 1 1
  let gL0 : Game := addPermanent miniAfterDraw tinyDef me me
  let tinyId := (gL0.battlefield.filter (·.name == "Phase16 Tiny"))[0]!.id
  let gL0 : Game := (gL0.recordPutCounters tinyId .plusOnePlusOne 1 (some me) (cause := some testCause)).recordPutCounters
    tinyId .minusOneMinusOne 2 (some me) (cause := some testCause)
  let preLIdx := gL0.events.size
  let gL1 : Game := gL0.checkSBA
  let lkiCountersOk : Bool :=
    (gL1.events.extract preLIdx gL1.events.size).any (fun e =>
      match e.change with
      | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _ _ _)) =>
        before.id == some tinyId &&
        before.counters.contains (.plusOnePlusOne, 1) &&
        before.counters.contains (.minusOneMinusOne, 2)
      | _ => false)

  let zeroDef : CardDef := creature "Phase16 Zero" ManaCost.empty #[.germ] 0 0
  let legDef : CardDef := { bear with name := "Phase16 Twin Legend", supertypes := #[.legendary] }
  let saga1Def : CardDef :=
    saga "Phase16 One-Chapter Saga" ManaCost.empty "" "I" #[chapter "I" "You gain 1 life." (Effect.gainLife 1)]
  let bareAuraDef : CardDef := aura "Phase16 Stray Aura" ManaCost.empty "Enchant creature"
  let noncreaArtDef : CardDef := { name := "Phase16 Pedestal", manaCost := ManaCost.empty, types := #[.artifact] }
  let (gB0, tokBf) : Game × GameObject := miniAfterDraw.createToken me
    { creature "Phase16 Dead Token" ManaCost.empty #[.construct] 1 1 with isToken := true }
    (cause := some testCause)
  let (gB0, tokGyId) : Game × ObjectId := gB0.move tokBf.id (.graveyard me) none (cause := some testCause)
  let gB0 : Game := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent gB0
    zeroDef me me) legDef me me) legDef me me) bareAuraDef me me) noncreaArtDef me me
  let gB0 : Game := insertObject gB0 saga1Def me .battlefield (some me) { counters := #[(.lore, 1)] }
  let gB0 : Game := addPermanent gB0 equipDef16 me me
  let zeroId := (gB0.battlefield.filter (·.name == "Phase16 Zero"))[0]!.id
  let legs := (gB0.battlefield.filter (·.name == "Phase16 Twin Legend")).map (·.id)
  let legKeep := legs[0]!
  let legDrop := legs[1]!
  let sagaId := (gB0.battlefield.filter (·.name == "Phase16 One-Chapter Saga"))[0]!.id
  let auraId := (gB0.battlefield.filter (·.name == "Phase16 Stray Aura"))[0]!.id
  let pedId := (gB0.battlefield.filter (·.name == "Phase16 Pedestal"))[0]!.id
  let eqId6 := (gB0.battlefield.filter (·.name == "Phase16 Sword"))[0]!.id
  let gB0 : Game := gB0.record
    (GameEvent.attached gB0.turnNumber (gB0.snapshot (gB0.object! eqId6)) pedId (cause := testCause))
  let preSbaIdx := gB0.events.size
  let gBPaused : Game := gB0.checkSBA
  let pausedBatchOk : Bool :=
    (match gBPaused.pending with | .chooseLegend p "Phase16 Twin Legend" ids => p == me && ids.size == 2 | _ => false) &&
    gBPaused.currentBatch.isSome &&
    (gBPaused.findObject? sagaId).any (·.isOnBattlefield) &&
    (gBPaused.findObject? auraId).any (·.isOnBattlefield) &&
    (gBPaused.findObject? tokGyId).isSome &&
    (gBPaused.object! eqId6).attachedTo == some pedId
  let gBResumed : Game := mustApply gBPaused me (.keepLegend legKeep)
  let sbaSlice : Array GameEvent := gBResumed.events.extract preSbaIdx gBResumed.events.size
  let batchOfPred (pred : RulesEvent → Bool) : Option BatchId :=
    (sbaSlice.find? (fun e => match e.change with | .rules r => pred r | _ => false)).bind (·.batch)
  let bZero := batchOfPred (fun | .zone (.moved b _ .battlefield _ _ _ _ _) => b.id == some zeroId | _ => false)
  let bLeg := batchOfPred (fun | .zone (.moved b _ .battlefield _ _ _ _ _) => b.id == some legDrop | _ => false)
  let bTok := batchOfPred (fun | .zone (.ceasedToExist eo) => eo.id == some tokGyId | _ => false)
  let bSaga := batchOfPred (fun | .zone (.moved b _ .battlefield _ _ _ _ _) => b.id == some sagaId | _ => false)
  let bAura := batchOfPred (fun | .zone (.moved b _ .battlefield _ _ _ _ _) => b.id == some auraId | _ => false)
  let bEq := batchOfPred (fun | .permanent (.unattached eo h) => eo.id == some eqId6 && h == pedId | _ => false)
  let sameSingleBatchOk : Bool :=
    gBResumed.pending == Pending.none &&
    gBResumed.currentBatch.isNone &&
    (gBResumed.findObject? legKeep).any (·.isOnBattlefield) &&
    bZero.isSome &&
    bZero == bLeg && bZero == bTok && bZero == bSaga && bZero == bAura && bZero == bEq

  mustHold "6a.lkiCountersOk" lkiCountersOk &&
  mustHold "6b.pausedBatchOk" pausedBatchOk &&
  mustHold "6b.sameSingleBatchOk" sameSingleBatchOk &&
  mustHold "6.replay" ([gL1, gBPaused, gBResumed].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 7. CR 111.8 token-flicker prohibition & simultaneous two-batch multi-target flicker.
#guard
  let (gF0, tokObj) : Game × GameObject := (addPermanent (addPermanent miniAfterDraw bear me me) hero me me).createToken me
    { creature "Phase16 Ephemeral Token" ManaCost.empty #[.spirit] 1 1 with isToken := true }
    (cause := some testCause)
  let bId := (gF0.battlefield.filter (·.name == bear.name))[0]!.id
  let hId := (gF0.battlefield.filter (·.name == hero.name))[0]!.id
  let tId := tokObj.id
  let preFIdx := gF0.events.size
  let gF1 : Game := gF0.flickerPermanents #[bId, hId, tId] (cause := some testCause)
  let fSlice : Array GameEvent := gF1.events.extract preFIdx gF1.events.size
  let exileBatches := fSlice.filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ .battlefield .exile _ _ _ _)) => e.batch
    | _ => none
  let returnBatches := fSlice.filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ .exile .battlefield _ _ _ _)) => e.batch
    | _ => none
  let exTokId := (gF1.objects.filter (fun o => o.name == "Phase16 Ephemeral Token" && o.zone == Zone.exile))[0]!.id
  let (gF1Stay, stayId) : Game × ObjectId := gF1.move exTokId .battlefield (some me) (cause := some testCause)
  let gF2 : Game := gF1Stay.checkSBA
  let flickerOk : Bool :=
    exileBatches.size == 3 &&
    exileBatches[0]! == exileBatches[1]! && exileBatches[1]! == exileBatches[2]! &&
    returnBatches.size == 2 &&
    returnBatches[0]! == returnBatches[1]! &&
    exileBatches[0]! != returnBatches[0]! &&
    gF1.battlefield.any (·.name == bear.name) &&
    gF1.battlefield.any (·.name == hero.name) &&
    !gF1.battlefield.any (·.name == "Phase16 Ephemeral Token") &&
    stayId == exTokId &&
    (gF1Stay.object! exTokId).zone == Zone.exile &&
    (gF2.findObject? exTokId).isNone

  mustHold "7.flickerOk" flickerOk &&
  mustHold "7.replay" ([gF1Stay, gF2].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 8. CR 603.10 `.creatureCardsPutIntoYourGy` (`after.creature && !after.token`) & CR 701.17c `ZoneVerb.mill`.
#guard
  let animArtMoved := GameEvent.moved 1
    { id := some ⟨200⟩, controller := some me, owner := me, types := #[.artifact, .creature] }
    .battlefield (.graveyard me)
    (after := some { id := some ⟨201⟩, owner := me, zone := .graveyard me, types := #[.artifact] })
    (cause := testCause)
  let impCreaMoved := GameEvent.moved 1
    { id := some ⟨202⟩, controller := some me, owner := me, types := #[.enchantment] }
    .battlefield (.graveyard me)
    (after := some { id := some ⟨203⟩, owner := me, zone := .graveyard me, types := #[.enchantment, .creature] })
    (cause := testCause)
  let tokCreaMoved := GameEvent.moved 1
    { id := some ⟨204⟩, controller := some me, owner := me, types := #[.creature], token := true }
    .battlefield (.graveyard me)
    (after := some { id := some ⟨205⟩, owner := me, zone := .graveyard me, types := #[.creature], token := true })
    (cause := testCause)
  let gyTriggerOk : Bool :=
    !eventMatchesViaCore miniAfterDraw animArtMoved me none .creatureCardPutIntoYourGy &&
    eventMatchesViaCore miniAfterDraw impCreaMoved me none .creatureCardPutIntoYourGy &&
    !eventMatchesViaCore miniAfterDraw tokCreaMoved me none .creatureCardPutIntoYourGy

  let gM0 : Game := quiet miniAfterDraw
  let lib0 := (gM0.player me).library
  let cMillEx := lib0.back!
  let cSurveilGy := lib0[lib0.size - 2]!
  let gM1 : Game := gM0.createEffect
    (.replacement { id := { kind := .finalityCounterExile, object := some cMillEx },
                    affectedPlayer := me, kind := .exileInsteadOfGraveyard (some cMillEx) false })
    (cause := some testCause)
  let gM2 : Game := gM1.mill me 1 (cause := some testCause)
  let (gM3, _) : Game × ObjectId := gM2.move cSurveilGy (.graveyard me) none (verb := some .put) (cause := some testCause)
  let millVerbOk : Bool :=
    GameEvent.milled gM3.events gM3.turnNumber me == 1 &&
    (gM3.followMilledPublic? cMillEx).any (fun o => o.zone == Zone.exile) &&
    (gM3.followMilledPublic? cSurveilGy).isNone
  let gMReplay : Game := (miniAfterDraw.createEffect
    (.replacement { id := { kind := .finalityCounterExile, object := some ((miniAfterDraw.player me).library.back!) },
                    affectedPlayer := me,
                    kind := .exileInsteadOfGraveyard (some ((miniAfterDraw.player me).library.back!)) false })
    (cause := some testCause)).mill me 1 (cause := some testCause)

  mustHold "8a.gyTriggerOk" gyTriggerOk &&
  mustHold "8b.millVerbOk" millVerbOk &&
  mustHold "8.replay" (Game.replayEvents gMReplay.events == gMReplay && allRulesEventsClassified gMReplay)

-- 9. CR 800.4a/h leave-game continuation handling (3-player).
#guard
  let (gSacLeft, gWheelLeft, gRepLeft, gTrigTgtLeft, step9LeaveOk) :=
    let threeCfg16 : StartConfig := {
      seats := #[
        { name := "Chandra", deck := testRedDeck },
        { name := "Nissa", deck := testGreenDeck },
        { name := "Liliana", deck := testRedDeck }
      ]
      format := .constructed
      seed := 16
      startingPlayer := some 0
    }
    let g3 : Game :=
      match Start.start threeCfg16 with
      | .ok g => keepOpeningHands g 12
      | .error e => panic! e
    let p0 : PlayerId := ⟨0⟩
    let p1 : PlayerId := ⟨1⟩
    let p2 : PlayerId := ⟨2⟩
    -- 9a. APNAP `.sacrificeCreatures`: `p0` already chose `b0`, then last remaining chooser `p1` concedes ->
    --     `sacrificePermanentsLoop` runs and sacrifices `b0`!
    let gS0 := addPermanent (addPermanent g3 bear p0 p0) hero p1 p1
    let b0 := (gS0.battlefield.filter (fun o => o.name == bear.name && o.controller == some p0))[0]!.id
    let gS1 := mustApply (gS0.applyEffect p0 Effect.triggerEachPlayerSacrificesCreature #[]) p0 (.sacrifice b0)
    let gS2 := gS1.concede p1
    let sacFinishOk :=
      gS2.pending == .none &&
      !(gS2.findObject? b0).any (·.isOnBattlefield)
    -- 9b. Multi-player `ResolutionChoice` (`mayWheel 2` on `p1` with `#[p2]` remaining): `p1` conceding advances prompt to `p2`!
    let wheelChoice : ResolutionChoice :=
      .chooseBool "may discard your hand and draw 2 cards (accept), or decline" (defaultAns := .decline)
    let gW1 := (g3.chainTask (.interp {
      ctx := { controller := p0 }
      queue := #[]
      stack := #[.collectPlayersChoice (.mayWheel 2) (some p1) #[p2] #[]] })).beginResolutionChoice p1 wheelChoice
    let gW2 := gW1.concede p1
    let wheelAdvOk := gW2.pending == .resolutionChoice p2 wheelChoice
    -- 9c. `.chooseReplacement`: `p1` conceding while `Pending.chooseReplacement p1 ...` is open during `p0`'s effect
    --     resumes `pendingReplacement` (putting counters on `p0`'s Bear) instead of wiping `pendingReplacement := none`!
    let gR0 := addPermanent (addPermanent g3 bear p0 p0) samsonDef16 p1 p1
    let bR0 := (gR0.battlefield.filter (fun o => o.name == bear.name && o.controller == some p0))[0]!.id
    let docR1 := (gR0.battlefield.filter (·.name == "Phase16 Doc Samson"))[0]!.id
    let idD1 : ReplacementId := { kind := .multiplyCountersPut, object := some docR1 }
    let idD2 : ReplacementId := { kind := .extraCounterOnPermanents, object := some docR1, counterKind := some .plusOnePlusOne }
    let gR0 := (gR0.createEffect
      (.replacement { id := idD1, source := some docR1, controller := some p1, affectedPlayer := p1,
                      kind := .modifyCountersPut (some bR0) none 0 2 }) (cause := some testCause)).createEffect
      (.replacement { id := idD2, source := some docR1, controller := some p1, affectedPlayer := p1,
                      kind := .modifyCountersPut (some bR0) none 1 1 }) (cause := some testCause)
    -- Prompt `p1` on `pendingReplacement` for `addPlusOnePlusOneTo` on `bR0`:
    let gRP := gR0.promptChooseReplacement p1 #[idD1, idD2]
      (.putCounters bR0 .plusOnePlusOne 2 (some p0) (some testCause) (some .gets))
    let gRLeft := gRP.concede p1
    let repResumeOk :=
      gRLeft.pending == .none &&
      gRLeft.tasks.isEmpty &&
      -- `p1`'s replacement effects left with `docR1`, and `tasks` resumed so `bR0` got its 2 `+1/+1` counters!
      (gRLeft.object! bR0).status.plusOnePlusOne == 2
    -- 9d. `.chooseTargets p1` for a triggered ability while `p0` has an unrelated `proposalScope` does NOT pop `p0`'s checkpoint,
    --     and when `p0` concedes during `p0`'s own spell `.chooseTargets p0`, `.clearProposalScope` is emitted ONCE (not twice)!
    let gC0 := (g3.pushProposalScope p0 (.spell true)).change (.pending (.chooseTargets p1))
    let gC1 := gC0.concede p1
    let unrelatedCpKept := gC1.hasProposalScope
    let gC1Clean := gC1.clearProposalScope
    let pingDef9 : CardDef := {
      lightningBolt with
      name := "Phase16 Target Bolt"
      manaCost := ManaCost.empty
    }
    let gOwn0 := insertObject g3 pingDef9 p0 (.hand p0)
    let boltH := (gOwn0.player p0).hand.back!
    let gOwn1 := mustApply gOwn0 p0 (.cast boltH)
    let preConcedeIdx := gOwn1.events.size
    let gOwn2 := gOwn1.concede p0
    let clearCpCount :=
      (gOwn2.events.extract preConcedeIdx gOwn2.events.size).filter (fun e =>
        e.change == .engine .clearProposalScope) |>.size
    let cpLeaveOk := unrelatedCpKept && gOwn2.proposalCheckpoints.isEmpty && clearCpCount == 1
    -- 9e. Garruk `−3` (`garrukDiscardTwoEffect`): an opponent leaving the game before discarding (CR 800.4) does NOT draw a card!
    let gD0 := (insertObject (insertObject g3 bear p2 (.hand p2)) bear p2 (.hand p2)).applyEffect p0 garrukDiscardTwoEffect #[]
    let p0HandBefore := (gD0.player p0).hand.size
    let gD1 := gD0.concede p1
    let p2Bears := ((gD1.player p2).hand.filter (fun id => (gD1.object! id).name == bear.name)).extract 0 2
    let gD2 := mustApply gD1 p2 (.choosePermanents p2Bears)
    let gDLast0 := (emptyHand g3 p1).applyEffect p0 garrukDiscardTwoEffect #[]
    let gDLast1 := gDLast0.concede p2
    let discardTwoLeaveOk :=
      (match gD1.pending with
       | .resolutionChoice q (.chooseObjects { policy := .range 2 2 false _, action := .resumeInterp, acceptDiscardAlias := true, .. }) => q == p2
       | _ => false) &&
      (gD2.player p0).hand.size == p0HandBefore &&
      (gDLast1.player p0).hand.size == (g3.player p0).hand.size + 1 &&
      [gD1, gD2, gDLast1].all (fun g => Game.replayEvents g.events == g && allRulesEventsClassified g)
    (gS2, gW2, gRLeft, gC1Clean, sacFinishOk && wheelAdvOk && repResumeOk && cpLeaveOk && discardTwoLeaveOk &&
      Game.replayEvents gOwn2.events == gOwn2 && allRulesEventsClassified gOwn2)
  let step9AllOk :=
    step9LeaveOk &&
    [gSacLeft, gWheelLeft, gRepLeft, gTrigTgtLeft].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "step9AllOk" step9AllOk

-- 10. CR 702.131a/b/d `citysBlessing` / `enduringStory` batch evaluation & `Option BatchId` envelope fidelity.
#guard
  let (gAscendPerm, gAscendSpellStack, gAscendSpellRes, step10BatchAndDesigOk) :=
    -- 10a. Player controls 10 permanents without Ascend; turning a 10th face-down Ascend creature face-up
    --      (no `ZoneEvent.moved` / `ZoneEvent.created` entry!) grants `citysBlessing` in `Core.closeBatch`!
    let ascendMorphDef : CardDef := {
      bear with
      name := "Phase16 Ascend Morph"
      keywords := #[Keyword.ascend, .morph CostSpec.empty]
    }
    let gAs0 := (List.range 9).foldl (fun g _ => addPermanent g bear me me) miniAfterDraw
    let gAs0 := addPermanent gAs0 ascendMorphDef me me
    let amId := (gAs0.battlefield.filter (·.name == "Phase16 Ascend Morph"))[0]!.id
    let gAs0 := setFaceDown gAs0 amId true
    let noBlessingWhileFaceDown := !(gAs0.player me).citysBlessing && gAs0.permanentCount me == 10
    let gAs1 := mustApply gAs0 me (.activate amId 0)
    let blessingOnTurnFaceUp := (gAs1.player me).citysBlessing
    -- 10b. Instant/sorcery with `ascend` while controlling 10 permanents: does NOT grant `citysBlessing` on stack,
    --      DOES grant `citysBlessing` when `resolveTop` resolves it (CR 702.131a)!
    let ascendSpellDef : CardDef := {
      name := "Phase16 Ascend Insight"
      manaCost := ManaCost.empty
      types := #[.sorcery]
      keywords := #[Keyword.ascend]
      spellAbility := some { effect := Effect.draw 1 }
    }
    let gSp0 := (List.range 10).foldl (fun g _ => addPermanent g bear me me) miniAfterDraw
    let gSp0 := insertObject gSp0 ascendSpellDef me (.hand me)
    let spH := (gSp0.player me).hand.back!
    let gSpCast := mustApply gSp0 me (.cast spH)
    let notOnStackOk := !(gSpCast.player me).citysBlessing
    let gSpRes := gSpCast.resolveTop
    let onResOk := (gSpRes.player me).citysBlessing
    -- 10c. `Option BatchId` envelope fidelity:
    --      - Unbatched / proposed `GameEvent`s carry `batch == none`.
    --      - Unstamped `.engine` changes carry `batch == none`.
    --      - The very first committed rules batch of a fresh game (`Start.start`) carries `some ⟨0⟩` (`!= none`)!
    let unbatchedProposed : GameEvent := GameEvent.drew 1 me ⟨9⟩ 1 (cause := testCause)
    let unstampedEngine : GameEvent := GameEvent.engine 1 (.logMsg "note")
    let firstRulesBatch :=
      miniAfterDraw.events.findSome? fun e =>
        match e.change with
        | .rules _ => e.batch
        | _ => none
    let batchEnvelopeOk :=
      unbatchedProposed.batch == none &&
      unstampedEngine.batch == none &&
      firstRulesBatch == some ⟨0⟩ &&
      (unbatchedProposed.withBatch ⟨0⟩).batch == some ⟨0⟩ &&
      unbatchedProposed.batch != (unbatchedProposed.withBatch ⟨0⟩).batch
    (gAs1, gSpCast, gSpRes,
     noBlessingWhileFaceDown && blessingOnTurnFaceUp && notOnStackOk && onResOk && batchEnvelopeOk)
  let step10AllOk :=
    step10BatchAndDesigOk &&
    [gAscendPerm, gAscendSpellStack, gAscendSpellRes].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "step10AllOk" step10AllOk

end Phase16EventAlignment

end Mtg.Engine.EventTests
