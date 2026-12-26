import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.MysteryBoosterCommander
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander

-- Consolidated from Part3a.lean
section
-- Merged from Part3a.lean
namespace Mtg.Engine.EventTests.Shard1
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

end Mtg.Engine.EventTests.Shard1

-- Merged from Part3b.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/- ### Phase 18 Event Alignment Isolation Tests (CR 111.8 / 115.3 / 115.7d / 303.4f–g / 500.4 / 506.5 / 509.1g / 514.2 / 603.2d / 603.3c–d / 603.4 / 603.12 / 608.2b,h / 610.3 / 611.2a–b / 614.12 / 700.2 / 701.54 / 702.26b,d,f / 707.2 / 707.10c / 724.5 / 726.4 / 734.1 / 800.4)

1. Nested-batch `currentBatch` cause isolation, 0-event pause replay parity, and single-writer `PermanentEvent.designation _ .ringBearer false` on zone departure & `ceasedToExist`.
2. `outerPendingReplacements` / `endsWithPriorityGrant` priority deferral, `runLinkedExileBatch` Pass 2, `shuffleSourceIntoLibrary` replacement pause-safety, and reflexive-sacrifice pause-safety.
3. CR 734.1 `.crew` & `.zemoBoastExile` proposal reversal / `.costAction` batching, and `reverseToProposalCheckpoint?` scaffolding, interleaved-engine batch grouping, `.lookedAt` filtering, & `queuedLinkedExile` flush.
4. CR 603.2d / 603.3c–d sequential multi-copy modal trigger announcement, mandatory `count`-mode removal (`noLegalMode`), `tapOrUntapNonland` & `hawkeyeModes` stack-placement announcement, and `combineTriggerModes` `allowsZeroTargets` / `maxTargets`.
5. CR 506.5 `attacksAlonePlus2Indestructible` declared-attacker check, CR 603.4 / 608.2h `evalTriggerCond` LKI fallback, CR 702.26b `attachedEquipmentAtResolution` phased-out `0`, and CR 707.2 `.copySelfNonlegendary` `eo.copiable`.
6. CR 707.10c / 115.3 / 115.7d `.copyCauseSpell` & `.venserSpell` retargeting, cross-slot `[A, B] -> [B, A]` swaps (`.twoPlayers` & `.twoNonlandsSharingType` revert), and CR 608.2b multi-target per-slot legality.
7. CR 303.4f–g / 111.8 Aura entry & token-copy non-return, pre-batch host snapshots, and two-pass `createPermanentCopyTokens` simultaneous batching.
8. CR 800.4 / 726.4 / 509.1g / 724.5 multiplayer combat-damage departure safety, empty `defendingPlayers` blocker-skip, monarch succession, third-party leave prompt revalidation, blocker-retention, and `playerControl`.
9. CR 500.4 `beginTurn` turn-start expiry, CR 611.2a–b / 702.26f `durationActive` & counter/zone expiry, CR 800.4c,i,m phased-out control-expiry exile & departed-player `PlayerRule` / `.untilEndOfNextTurnOf` expiry, and CR 614.12 Arwen `preBfOk`. -/
section Phase18EventAlignment

private def opp18 : PlayerId := ⟨1⟩

private def mkThreePlayer18 (_seed : UInt64 := 0) : Game := miniThreePlayer

-- 1. Nested-batch `currentBatch` cause isolation, 0-event pause replay parity, & single-writer `.ringBearer` clear.
#guard
  -- 1a. Outer `withBatch none` wrapping inner `withBatch (some innerCause)` restores `none` after inner batch finishes!
  let g0 : Game := addPermanent (addPermanent miniAfterDraw bear me me) hero me me
  let bId := (g0.battlefield.filter (·.name == bear.name))[0]!.id
  let hId := (g0.battlefield.filter (·.name == hero.name))[0]!.id
  let innerCause : EventCause := .oneShotEffect (some ⟨77⟩) (some bId) (some me)
  let fallbackCause : EventCause := .oneShotEffect (some ⟨88⟩) (some hId) (some me)
  let preIdx := g0.events.size
  let gIso : Game :=
    g0.withBatch none fun g =>
      let g := g.withBatch (some innerCause) fun g =>
        g.becomeTapped (g.object! bId)
      g.becomeTapped (g.object! hId) (cause := some fallbackCause)
  let tappedCauses := (gIso.events.extract preIdx gIso.events.size).filterMap fun e =>
    match e.change with
    | .rules (.permanent (.tapped eo _ _)) => eo.id.map (·, e.cause?)
    | _ => none
  let nestedCauseIsoOk : Bool :=
    tappedCauses == #[(bId, some innerCause), (hId, some fallbackCause)] &&
    gIso.currentBatch.isNone

  -- 1b. 0-event pause replay parity (`withBatch` pausing on `chooseReplacement` before recording any `RulesEvent`):
  let idDrawA : ReplacementId := { kind := .drawTwoExceptFirstDrawStep, object := some bId }
  let idDrawB : ReplacementId := { kind := .replaceDraw, object := some hId }
  let gDr0 : Game :=
    (g0.createEffect
      (.replacement { id := idDrawA, source := some bId, controller := some me, affectedPlayer := me,
                      kind := .replaceDraw me 2 false }) (cause := some testCause)).createEffect
      (.replacement { id := idDrawB, source := some hId, controller := some me, affectedPlayer := me,
                      kind := .replaceDraw me 3 false }) (cause := some testCause)
  let preZeroIdx := gDr0.events.size
  let gZeroPaused : Game :=
    gDr0.withBatch (some testCause) fun g =>
      g.draw me 1 (cause := some testCause)
  let zeroRulesInSlice :=
    !(gZeroPaused.events.extract preZeroIdx gZeroPaused.events.size).any (fun e =>
      match e.change with | .rules _ => true | _ => false)
  let zeroPauseOk : Bool :=
    zeroRulesInSlice &&
    gZeroPaused.currentBatch.isSome &&
    (match gZeroPaused.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    Game.replayEvents gZeroPaused.events == gZeroPaused
  let gZeroResumed : Game :=
    let g1 := mustApply gZeroPaused me (.chooseReplacement idDrawA)
    match g1.pending with
    | .chooseReplacement _ cs => mustApply g1 me (.chooseReplacement cs[0]!)
    | _ => g1
  let zeroResumedOk : Bool :=
    gZeroResumed.pending == .none &&
    gZeroResumed.currentBatch.isNone

  -- 1c. Single-writer `PermanentEvent.designation _ .ringBearer false` on zone departure & token `ceasedToExist`:
  let gRb0 : Game := g0.setRingBearer me (some bId) (cause := some testCause)
  let rbPreMoveIdx := gRb0.events.size
  let (gRbMoved, _) := gRb0.move bId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let rbClearCountMove := (gRbMoved.events.extract rbPreMoveIdx gRbMoved.events.size).filter (fun e =>
    match e.change with
    | .rules (.permanent (.designation eo .ringBearer false)) => eo.id == some bId
    | _ => false) |>.size
  let gTok0 : Game := (g0.createToken me bear (cause := some testCause)).1
  let tokId := (gTok0.battlefield.filter (·.printed.isToken))[0]!.id
  let gTokRb : Game := gTok0.setRingBearer me (some tokId) (cause := some testCause)
  let tokPreCeaseIdx := gTokRb.events.size
  let gTokCeased : Game := gTokRb.ceaseToExist tokId (cause := some (.stateBased .tokenOutsideBattlefield))
  let rbClearCountCease := (gTokCeased.events.extract tokPreCeaseIdx gTokCeased.events.size).filter (fun e =>
    match e.change with
    | .rules (.permanent (.designation eo .ringBearer false)) => eo.id == some tokId
    | _ => false) |>.size
  let ringBearerSingleWriterOk : Bool :=
    rbClearCountMove == 1 && (gRbMoved.player me).ringBearerId.isNone &&
    rbClearCountCease == 1 && (gTokCeased.player me).ringBearerId.isNone

  mustHold "1a.nestedCauseIsoOk" nestedCauseIsoOk &&
  mustHold "1b.zeroPauseOk" zeroPauseOk &&
  mustHold "1b.zeroResumedOk" zeroResumedOk &&
  mustHold "1c.ringBearerSingleWriterOk" ringBearerSingleWriterOk &&
  mustHold "1.replay" ([gIso, gZeroPaused, gZeroResumed, gRbMoved, gTokCeased].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 2. `outerPendingReplacements` / `endsWithPriorityGrant`, `runLinkedExileBatch` Pass 2, `shuffleSourceIntoLibrary`, & reflexive-sacrifice pause-safety.
namespace Part3G21

-- 2a. Existing `.driver (.receivePriority opp18)` on `tasks`: inner `finishAndGrantPriority` defers priority grant!
private def gOut0 : Game :=
  miniAfterDrawFrame.change
    (.pushTask (.driver (.receivePriority opp18)))

private def idCnt1 : ReplacementId := { kind := .extraCounterOnPermanents, object := some ⟨500⟩, counterKind := some .plusOnePlusOne }

private def idCnt2 : ReplacementId := { kind := .multiplyCountersPut, object := some ⟨501⟩ }

private def gOutB__s3 : Game := addPermanent gOut0 bear me me

private def outBear := (gOutB__s3.battlefield.filter (·.name == bear.name))[0]!.id

private def gOutB : Game :=
  (gOutB__s3.createEffect (.replacement { id := idCnt1, affectedPlayer := me, kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1 }) (cause := some testCause)).createEffect
    (.replacement { id := idCnt2, affectedPlayer := me, kind := .modifyCountersPut none (some .plusOnePlusOne) 0 3 }) (cause := some testCause)

private def gOutPaused : Game :=
  (gOutB.addPlusOnePlusOneTo (gOutB.object! outBear) 1 (cause := some testCause)).finishAndGrantPriority me

private def gOutDone : Game :=
  let g1 := mustApply gOutPaused me (.chooseReplacement idCnt1)
  match g1.pending with
  | .chooseReplacement _ cs => mustApply g1 me (.chooseReplacement cs[0]!)
  | _ => g1

-- Non-granting work frame (`[0] = .gainLife`) + priority-granting control driver (`[1]`) or chained `.receivePriority`:
-- `finishAndGrantPriority` must still see the existing control owner and not append a duplicate `.receivePriority`.
private def gNewerOuter0 : Game :=
  (miniAfterDrawFrame.change
    (.pushTask (.work (.gainLife me 1 (some testCause))))).change
    (.pushTask (.driver (.receivePriority opp18)))

private def gNewerOuterB__s10 : Game := addPermanent gNewerOuter0 bear me me

private def newerBear := (gNewerOuterB__s10.battlefield.filter (·.name == bear.name))[0]!.id

private def gNewerOuterB : Game :=
  (gNewerOuterB__s10.createEffect (.replacement { id := idCnt1, affectedPlayer := me, kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1 }) (cause := some testCause)).createEffect
    (.replacement { id := idCnt2, affectedPlayer := me, kind := .modifyCountersPut none (some .plusOnePlusOne) 0 3 }) (cause := some testCause)

private def gNewerOuterPaused : Game :=
  (gNewerOuterB.addPlusOnePlusOneTo (gNewerOuterB.object! newerBear) 1 (cause := some testCause)).finishAndGrantPriority me

private def gNewerOuterDone : Game :=
  let g1 := mustApply gNewerOuterPaused me (.chooseReplacement idCnt1)
  match g1.pending with
  | .chooseReplacement _ cs => mustApply g1 me (.chooseReplacement cs[0]!)
  | _ => g1

private def gInnerGrants0 : Game :=
  miniAfterDrawFrame.change
    (.pushTask (.work (.gainLife me 1 (some testCause))))

private def gInnerGrantsB__s17 : Game := addPermanent gInnerGrants0 bear me me

private def innerBear := (gInnerGrantsB__s17.battlefield.filter (·.name == bear.name))[0]!.id

private def gInnerGrantsB : Game :=
  (gInnerGrantsB__s17.createEffect (.replacement { id := idCnt1, affectedPlayer := me, kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1 }) (cause := some testCause)).createEffect
    (.replacement { id := idCnt2, affectedPlayer := me, kind := .modifyCountersPut none (some .plusOnePlusOne) 0 3 }) (cause := some testCause)

private def gInnerGrantsPaused0 : Game :=
  (gInnerGrantsB.addPlusOnePlusOneTo (gInnerGrantsB.object! innerBear) 1 (cause := some testCause)).chainTask (.driver (.receivePriority opp18))

private def gInnerGrantsPaused : Game := gInnerGrantsPaused0.finishAndGrantPriority me

-- 2b. `runLinkedExileBatch` Pass 2: returning a permanent with an ETB trigger via `linkedExile` runs Pass 2!
private def etbBearDef : CardDef := { bear with name := "Phase18 Linked ETB Bear", triggeredAbilities := #[.onEnterDraw 1] }

private def gLk0 : Game := addPermanent (insertObject miniAfterDraw etbBearDef me .exile) hero me me

private def exBearId := (gLk0.objects.filter (fun o => o.name == "Phase18 Linked ETB Bear" && o.zone == .exile))[0]!.id

private def hostId := (gLk0.battlefield.filter (·.name == hero.name))[0]!.id

private def gLk1 : Game := gLk0.changeObject hostId (.linkedExile #[exBearId])

private def _h29 := gLk1.move hostId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
private def gLk2 := _h29.1

-- 2c. Unified owner-based shuffle + draw continuation:
private def gSh0 : Game := addPermanent miniAfterDraw bear opp18 me

private def shBear := (gSh0.battlefield.filter (·.name == bear.name))[0]!.id

private def gShDone : Game := gSh0.withBatch (some testCause) fun g =>
  g.applyAbilityEffect me
    { body := .seq #[
        .moveZone .this (.library .owner .shuffledIn) .shuffleIntoLibrary {},
        Instruction.drawFixed 1 (.ownerOf .this)
      ] } #[] (some shBear)

-- 2d. Reflexive-sacrifice (`TriggeredAbilities.applySacrifice` + `queueReflexive`) pauses on `chooseReplacement` BEFORE `putReflexiveTrigger`!
private def idDieA : ReplacementId := { kind := .finalityCounterExile, object := some ⟨601⟩ }

private def idDieB : ReplacementId := { kind := .exileOppDeath, object := some ⟨602⟩ }

private def planDef18 : CardDef := { name := "The Plan", types := #[.enchantment] }

private def gSac0__s39 : Game := addPermanent (addPermanent miniAfterDraw bear me me) planDef18 me me

private def sacPlanObj := (gSac0__s39.battlefield.filter (·.name == "The Plan"))[0]!

private def sacPlan := sacPlanObj.id

private def gSac0 : Game :=
  (gSac0__s39.createEffect (.replacement { id := idDieA, affectedPlayer := me, kind := .exileInsteadOfGraveyard (some sacPlan) false }) (cause := some testCause)).createEffect
    (.replacement { id := idDieB, affectedPlayer := me, kind := .exileInsteadOfGraveyard (some sacPlan) true }) (cause := some testCause)

private def gSacStacked : Game :=
  gSac0.putTriggeredAbilityOnStack me sacPlanObj .onFourthPlanIndestructible "fourth" (eventCause := some testCause)

private def gSacChosen : Game := gSacStacked.resolveTop

private def gSacAfterRep : Game := mustApply gSacChosen me (.chooseReplacement idDieA)

#guard
  let endsCheckOk : Bool :=
    TaskFrame.isControlOwner (.driver (.receivePriority opp18)) &&
    !TaskFrame.isControlOwner (.work (.gainLife me 1 none))
  let newerPausedNoDup : Bool :=
    (gNewerOuterPaused.tasks.filter TaskFrame.isControlOwner).size == 1
  let innerNoDup : Bool :=
    gInnerGrantsPaused.tasks == gInnerGrantsPaused0.tasks
  let outerDeferPriorityOk : Bool :=
    endsCheckOk && gOutDone.priority == opp18 &&
    newerPausedNoDup && gNewerOuterDone.priority == opp18 &&
    innerNoDup
  let linkedPass2Ok : Bool :=
    (gLk2.permanentsOf me).any (·.name == "Phase18 Linked ETB Bear") &&
    gLk2.waitingTriggers.any (fun wt => wt.source.name == "Phase18 Linked ETB Bear")
  mustHold "2a.outerDeferPriorityOk" outerDeferPriorityOk &&
  mustHold "2b.linkedPass2Ok" linkedPass2Ok

#guard
  let gShAfter : Game := mustApply gShDone opp18 (.supplyOrder #[])
  let shuffleOwnerDrawOk : Bool :=
    gShDone.pending == .resolveRandom (.shuffleLibrary opp18) &&
    (gShDone.player opp18).library.any (fun id => (gShDone.object! id).name == bear.name) &&
    (gShAfter.player opp18).hand.size == (gSh0.player opp18).hand.size + 1
  let preRefIdx := gSacStacked.events.size
  let sacPausedBeforeReflexive : Bool :=
    (match gSacChosen.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gSacChosen.waitingTriggers.isEmpty &&
    !(gSacChosen.events.extract preRefIdx gSacChosen.events.size).any (fun e =>
      match e.change with | .rules (.triggerQueue (.triggered ..)) => true | _ => false)
  let sacQueuedAfterRep : Bool :=
    gSacAfterRep.pending == .chooseTargets me &&
    gSacAfterRep.stack.size == 1
  mustHold "2c.shuffleOwnerDrawOk" shuffleOwnerDrawOk &&
  mustHold "2d.sacPausedBeforeReflexive" sacPausedBeforeReflexive &&
  mustHold "2d.sacQueuedAfterRep" sacQueuedAfterRep

#guard
  mustHold "2.replay" ([gOutPaused, gOutDone, gNewerOuterPaused, gNewerOuterDone, gInnerGrantsPaused, gLk2, gShDone, gSacChosen, gSacAfterRep].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G21

-- 3. CR 734.1 `.crew` / `.zemoBoastExile` & `reverseToProposalCheckpoint?` batch/linkedExile/lookedAt fidelity.
namespace Part3G22

private def boat18 : CardDef := {
  name := "Phase18 Skiff"
  types := #[.artifact]
  subtypes := #[.vehicle]
  power := some (.fixed 4)
  toughness := some (.fixed 4)
  keywords := #[.crew 2]
}

private def gCr0 : Game := addPermanent (addPermanent miniAfterDraw boat18 me me) bear me me

private def skiffId := (gCr0.battlefield.filter (·.name == "Phase18 Skiff"))[0]!.id

private def pilotId := (gCr0.battlefield.filter (·.name == bear.name))[0]!.id

-- 3a. Accepting `.crew` taps `pilotId` inside a `.costAction` `EventCause.costPayment .tap` batch; declining reverses cleanly!
private def gCrAsk : Game := mustApply gCr0 me (.activate skiffId 0)

private def gCrPaid : Game := mustApply gCrAsk me (.choosePermanents #[pilotId])

private def gCrDec : Game := mustApply (gCrAsk.becomeTapped (gCrAsk.object! pilotId)) me .decline

-- 3b. Accepting `.zemoBoastExile` across TWO graveyard cards exiles both in a single `BatchId`!
private def zemo18 : CardDef := {
  name := "Phase18 Zemo"
  types := #[.creature]
  power := some (.fixed 3)
  toughness := some (.fixed 3)
  activatedAbilities := #[ActivatedAbility.zemoBoastAbility]
}

private def blk8Def : CardDef := {
  name := "Phase18 Eight Black"
  manaCost := { symbols := Array.replicate 8 (.colored .black) }
  types := #[.creature]
  power := some (.fixed 1)
  toughness := some (.fixed 1)
}

private def gZm0 : Game :=
  let g := addPermanent miniAfterDraw zemo18 me me
  let g := insertObject (insertObject g blk8Def me (.graveyard me)) { blk8Def with name := "Phase18 Eight Black B" } me (.graveyard me)
  let z := (g.battlefield.filter (·.name == "Phase18 Zemo"))[0]!
  g.record (GameEvent.attacked g.turnNumber me (g.snapshot z) opp18)

private def zmId := (gZm0.battlefield.filter (·.name == "Phase18 Zemo"))[0]!.id

private def gy2 := (gZm0.player me).graveyard

private def gZmPaid : Game := mustApply (mustApply gZm0 me (.activate zmId 0)) me (.choosePermanents gy2)

#guard
  let crewPaidOk : Bool :=
    (gCrPaid.object! pilotId).status.tapped &&
    gCrPaid.stack.size == 1 &&
    gCrPaid.events.any (fun e =>
      match e.change, e.cause? with
      | .rules (.permanent (.tapped eo _ _)), some (.costPayment .crew p _) => eo.id == some pilotId && p == me
      | _, _ => false)
  let crewDeclineBlocked : Bool := !(gCrAsk.apply me .decline).isOk
  let crewDecOk : Bool :=
    crewDeclineBlocked &&
    gCrDec.stack.isEmpty &&
    gCrDec.proposedSpell.isNone &&
    gCrDec.nextObjectId == gCr0.nextObjectId
  let preZmIdx := gZm0.events.size
  let zmBatches := (gZmPaid.events.extract preZmIdx gZmPaid.events.size).filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.graveyard _) .exile _ _ _ _)) => e.batch
    | _ => none
  let zemoBatchOk : Bool :=
    zmBatches.size == 2 && zmBatches[0]! == zmBatches[1]! && gZmPaid.stack.size == 1
  mustHold "3a.crewPaidOk" crewPaidOk &&
  mustHold "3a.crewDecOk" crewDecOk &&
  mustHold "3b.zemoBatchOk" zemoBatchOk

#guard
  -- 3c. `reverseToProposalCheckpoint?`: kept irreversible action with consecutive `.engine` events inside one `BatchId`,
  --     `.lookedAt` filtering of non-library `cardIds`, and `queuedLinkedExile` flush!
  let gRev0__s19 : Game := addPermanent (insertObject miniAfterDraw bear me .exile) hero me me
  let linkedCard := (gRev0__s19.objects.filter (fun o => o.name == bear.name && o.zone == .exile))[0]!.id
  let hostHero := (gRev0__s19.battlefield.filter (·.name == hero.name))[0]!.id
  let gRev0 : Game := gRev0__s19.changeObject hostHero (.linkedExile #[linkedCard])
  let liveTop := (gRev0.player me).library.back!
  let gRevCkpt : Game := gRev0.pushProposalScope me (.spell true)
  let (gRevTmp, revTmpObj) := gRevCkpt.allocObject bear me .stack (some me)
  let gIrrev : Game :=
    gRevTmp.withProposalAction (.manaAbility (some hostHero)) fun g =>
      g.withBatchCore (some (.costPayment .sacrifice me (some hostHero))) fun g =>
        let (g, _) := g.move hostHero (.graveyard me) none (verb := some .sacrifice) (actor := some me)
          (cause := some (.costPayment .sacrifice me (some hostHero)))
        let g := (g.logMsg "interleaved log 1").logMsg "interleaved log 2"
        let g := g.addMana me (.colored .red) 1 (cause := some (.costPayment .sacrifice me (some hostHero)))
        g.record (GameEvent.lookedAt g.turnNumber me #[liveTop, revTmpObj.id] (cause := some (.costPayment .sacrifice me (some hostHero))))
  let gReversed : Game :=
    match gIrrev.reverseToProposalCheckpoint? with
    | .ok g' => g'
    | .error e => panic! s!"reverse failed: {e}"
  let keptMoveAndManaBatches := (gReversed.events.extract gRev0.events.size gReversed.events.size).filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ .battlefield (.graveyard _) _ _ _ _))
    | .rules (.player (.manaAdded ..)) => e.batch
    | _ => none
  let lookedFiltered := (gReversed.events.extract gRev0.events.size gReversed.events.size).any fun e =>
    match e.change with
    | .rules (.player (.lookedAt _ ids)) => ids == #[liveTop]
    | _ => false
  let revKeepOk : Bool :=
    keptMoveAndManaBatches.size == 2 &&
    keptMoveAndManaBatches[0]! == keptMoveAndManaBatches[1]! &&
    lookedFiltered &&
    gReversed.queuedLinkedExile.isEmpty &&
    (gReversed.permanentsOf me).any (·.name == bear.name)
  mustHold "3c.revKeepOk" revKeepOk &&
  mustHold "3.replay" ([gCrPaid, gCrDec, gZmPaid, gReversed].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G22

-- 4. CR 603.2d / 603.3c–d multi-copy modal triggers, mandatory `count`-mode removal, `tapOrUntapNonland`, `hawkeyeModes`, & `combineTriggerModes`.
namespace Part3G23

-- 4a. Sequential multi-copy modal trigger announcement via `extraTriggerAnotherYouControl`:
private def modalEtbDef : CardDef := {
  bear with
  name := "Phase18 Modal ETB"
  triggeredAbilities := #[
    TriggeredAbility.mkModal .thisEnters #[
      { body := Instruction.gainLifeFixed 3 },
      { body := Instruction.drawFixed 1 }
    ]
  ]
}

private def doublerDef : CardDef := {
  hero with
  name := "Phase18 Trigger Doubler"
  staticAbilities := #[.extraTriggerAnotherYouControl #[] #[.creature]]
}

private def gMod0 : Game := insertObject (addPermanent miniAfterDraw doublerDef me me) modalEtbDef me (.hand me)

private def modH := (gMod0.player me).hand.back!

private def _h4 := gMod0.putOntoBattlefield modH me (cause := some testCause)
private def gMod1 := _h4.1

private def gModP1 : Game := gMod1.receivePriority me

private def gModP2 : Game := mustApply gModP1 me (.chooseMode 0)

private def gModDone : Game := ((mustApply gModP2 me (.chooseMode 1)).resolveTop).resolveTop

-- 4b. Mandatory `"choose two —"` (`chooseTriggerModes 2`) removed (`noLegalMode`) when only 1 mode is choosable!
private def oppEnchSpec : TargetSpec :=
  .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasType .enchantment, .controlledBy .opponent]))

private def choose2Def : CardDef := {
  bear with
  name := "Phase18 Choose Two"
  triggeredAbilities := #[
    TriggeredAbility.mkModal .thisEnters #[
      { body := Instruction.gainLifeFixed 2 },
      { targets := .oppArtifact, body := Instruction.destroy (.target 0) },
      { targets := oppEnchSpec, body := Instruction.destroy (.target 0) }
    ] (minModes := .const 2) (maxModes := .const 2)
  ]
}

private def gCh2_0 : Game := addPermanent miniAfterDraw choose2Def me me

private def ch2Src := (gCh2_0.battlefield.filter (·.name == "Phase18 Choose Two"))[0]!

private def gCh2_1 : Game := gCh2_0.putTriggeredAbilityOnStack me ch2Src choose2Def.triggeredAbilities[0]! "enter" (eventCause := some testCause)

-- 4c. `TriggeredAbility.onEnterTapOrUntapNonland` announces mode + target ON STACK PLACEMENT (`CastEvent.announced`)!
private def tapUntapAb : TriggeredAbility := TriggeredAbility.onEnterTapOrUntapNonland

private def tapUntapDef : CardDef := { bear with name := "Phase18 Twiddler", triggeredAbilities := #[tapUntapAb] }

private def gTw0 : Game := addPermanent (addPermanent miniAfterDraw tapUntapDef me me) hero opp18 opp18

private def twSrc := (gTw0.battlefield.filter (·.name == "Phase18 Twiddler"))[0]!

private def oppHeroId := (gTw0.battlefield.filter (·.name == hero.name))[0]!.id

private def gTwStack : Game := gTw0.putTriggeredAbilityOnStack me twSrc tapUntapAb "enter" (eventCause := some testCause)

private def gTwMode0 : Game := mustApply gTwStack me (.chooseMode 0)

private def gTwTargeted : Game := mustApply gTwMode0 me (.target (.permanent oppHeroId))

private def gTwRes : Game := gTwTargeted.resolveTop

#guard
  let copy0PausedOk : Bool :=
    (match gModP1.pending with | .resolutionChoice p (.chooseOption (.mode (.stackTrigger _ 1 1 #[]) ..)) => p == me | _ => false) &&
    gModP1.stack.size == 1 &&
    gModP1.waitingTriggers.size == 1 &&
    gModP1.waitingTriggers[0]!.ordered
  let copy1PausedOk : Bool :=
    (match gModP2.pending with | .resolutionChoice p (.chooseOption (.mode (.stackTrigger _ 1 1 #[]) ..)) => p == me | _ => false) &&
    gModP2.stack.size == 2 &&
    gModP2.waitingTriggers.isEmpty
  let lifePreMod := (gMod0.player me).life
  let handPreMod := (gMod1.player me).hand.size
  let bothResolvedOk : Bool :=
    (gModDone.player me).life == lifePreMod + 3 &&
    (gModDone.player me).hand.size == handPreMod + 1
  let preCh2 := gCh2_0.events.size
  let ch2RemovedOk : Bool :=
    gCh2_1.stack.isEmpty &&
    gCh2_1.pending == .none &&
    (gCh2_1.events.extract preCh2 gCh2_1.events.size).any (fun e => e.cause? == some (.gameRule .noLegalMode))
  let twModePromptOnStack : Bool :=
    match gTwStack.pending with
    | .resolutionChoice p (.chooseOption (.mode (.stackTrigger _ 1 1 #[]) ..)) => p == me
    | _ => false
  let twTargetPromptOnStack : Bool := gTwMode0.pending == .chooseTargets me
  let twOk : Bool := twModePromptOnStack && twTargetPromptOnStack && (gTwRes.object! oppHeroId).status.tapped
  mustHold "4a.copy0PausedOk" copy0PausedOk &&
  mustHold "4a.copy1PausedOk" copy1PausedOk &&
  mustHold "4a.bothResolvedOk" bothResolvedOk &&
  mustHold "4b.ch2RemovedOk" ch2RemovedOk &&
  mustHold "4c.twOk" twOk

#guard
  -- 4d. Hawkeye Trick Arrows (`Effect.hawkeyeModeEffects` with `maxModes := .eventAmount`, `lastKnownPower := some 2`): prompts `.stackTrigger` (`0..2`) on stack placement; declining keeps 0-mode ability on stack!
  let gHk0 : Game := addPermanent (addPermanent miniAfterDraw bear me me) hero opp18 opp18
  let hkSrc := (gHk0.battlefield.filter (·.name == bear.name))[0]!
  let gHkStack : Game :=
    gHk0.putReflexiveTrigger me (some hkSrc.id)
      { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
      (lastKnownPower := some 2)
  let hkPromptOnStack : Bool :=
    match gHkStack.pending with
    | .resolutionChoice p (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => p == me
    | _ => false
  let gHkZero : Game := mustApply gHkStack me .decline
  let hkZeroStaysOnStack : Bool :=
    gHkZero.stack.size == 1 &&
    gHkZero.pending == .none &&
    gHkZero.events.any (fun e => match e.change with | .rules (.cast (.announced _ #[] none #[])) => true | _ => false)
  let gHkZeroRes : Game := gHkZero.resolveTop
  -- 4e. `combineTriggerModes`: preserves `allowsZeroTargets` & sums `maxTargetCount` across chosen modes!
  let mOpt1 : Effect := { targets := TargetSpec.creature.asUpTo 1, body := Instruction.tap (.target 0) }
  let mOpt2 : Effect := { targets := TargetSpec.opponent.asUpTo 2, body := Instruction.loseLifeFixed 1 (.target 0) }
  let mMand : Effect := { targets := .creature, body := Instruction.untap (.target 0) }
  let combBothOpt := Game.combineTriggerModes #[mOpt1, mOpt2] #[0, 1]
  let combMixed := Game.combineTriggerModes #[mOpt1, mMand] #[0, 1]
  let combineModesOk : Bool :=
    (match combBothOpt with | some e => e.allowsZeroTargets && e.maxTargetCount == 3 | none => false) &&
    (match combMixed with | some e => !e.allowsZeroTargets && e.maxTargetCount == 2 | none => false)
  mustHold "4d.hkPromptOnStack" hkPromptOnStack &&
  mustHold "4d.hkZeroStaysOnStack" hkZeroStaysOnStack &&
  mustHold "4e.combineModesOk" combineModesOk &&
  mustHold "4.replay" ([gModP1, gModP2, gModDone, gCh2_1, gTwStack, gTwTargeted, gTwRes, gHkStack, gHkZero, gHkZeroRes].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G23

-- 5. CR 506.5 `attacksAlonePlus2Indestructible`, CR 603.4 / 608.2h `evalTriggerCond` LKI, CR 702.26b `attachedEquipmentAtResolution`, & CR 707.2 `.copySelfNonlegendary`.
#guard
  -- 5a. CR 506.5: `attacksAlonePlus2Indestructible` checks declared attacker count (`decls.size == 1`)!
  let lonerAb : TriggeredAbility := TriggeredAbility.onThisAttack Effect.thisAttackAttacksAlonePlus2Indestructible
  let lonerDef : CardDef := { bear with name := "Phase18 Loner", triggeredAbilities := #[lonerAb] }
  let gLn0 : Game := addPermanent (addPermanent miniAfterDraw lonerDef me me) hero me me
  let lnId := (gLn0.battlefield.filter (·.name == "Phase18 Loner"))[0]!.id
  let hrId := (gLn0.battlefield.filter (·.name == hero.name))[0]!.id
  let gLnTwo : Game :=
    let g1 := gLn0.beginStep .beginningOfCombat
    let g1 := mustApply (mustApply g1 me .pass) opp18 .pass
    mustApply g1 me (.declareAttackers #[lnId, hrId] none #[] #[])
  let gLnOne : Game :=
    let g1 := gLn0.beginStep .beginningOfCombat
    let g1 := mustApply (mustApply g1 me .pass) opp18 .pass
    (mustApply g1 me (.declareAttackers #[lnId] none #[] #[])).resolveTop
  let lonerOk : Bool :=
    gLnTwo.stack.isEmpty &&
    gLnOne.power (gLnOne.object! lnId) == 4 &&
    gLnOne.hasIndestructible (gLnOne.object! lnId)

  -- 5b. CR 603.4 / 608.2h `evalTriggerCond` LKI fallback when `source` left `.battlefield`:
  let gLki0 : Game := addPermanent miniAfterDraw bear me me
  let lkiId := (gLki0.battlefield.filter (·.name == bear.name))[0]!.id
  let gLki1 : Game := gLki0.recordPutCounters lkiId .plusOnePlusOne 1 (some me) (cause := some testCause)
  let snapWithCounter := gLki1.object! lkiId
  let (gLkiGone, _) := gLki1.move lkiId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let (gLkiGoneNoCtr, _) := gLki0.move lkiId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let lkiCondOk : Bool :=
    gLkiGone.evalTriggerCond me (some snapWithCounter) none TriggeredAbility.condSourceHasCounters &&
    gLkiGone.evalTriggerCond me (some (gLki0.object! lkiId)) none TriggeredAbility.condSourceHasCounters &&
    !gLkiGone.evalTriggerCond me (some { gLki0.object! lkiId with isLkiSnapshot := true }) none TriggeredAbility.condSourceHasCounters &&
    !gLkiGoneNoCtr.evalTriggerCond me (some (gLki0.object! lkiId)) none TriggeredAbility.condSourceHasCounters

  -- 5c. CR 608.2h / 702.26b,g: `attachedEquipmentAtResolution` returns `1` via co-phased
  -- `PermanentEvent.phasedOut` LKI when the creature and its attached Equipment phase out together (not `lastKnownPower` 4)!
  let eqDef18 : CardDef := { name := "Phase18 Blade", manaCost := ManaCost.empty, types := #[.artifact], subtypes := #[.equipment] }
  let gEq0 : Game := addPermanent (addPermanent miniAfterDraw { bear with name := "Phase18 Wielder", power := some (.fixed 4) } me me) eqDef18 me me
  let wldId := (gEq0.battlefield.filter (·.name == "Phase18 Wielder"))[0]!.id
  let bldId := (gEq0.battlefield.filter (·.name == "Phase18 Blade"))[0]!.id
  let gEq1 : Game := gEq0.record (GameEvent.attached gEq0.turnNumber (gEq0.snapshot (gEq0.object! bldId)) wldId (cause := testCause))
  let gEqPhased : Game := gEq1.phaseOut (gEq1.object! wldId) (cause := some testCause)
  let eqCountExpr : ValueExpr :=
    .count (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .attachedTo .this]))
  let eqEnv : EvalEnv := { controller := me, sourceId := some wldId }
  let eqPhasedZeroOk : Bool :=
    EvalExpr.evalValue gEq1 eqEnv eqCountExpr == 1 &&
    EvalExpr.evalValue gEqPhased eqEnv eqCountExpr == 1

  -- 5d. CR 707.2 `.copySelfNonlegendary`: uses `eo.copiable.getD eo.toCardDef` when source became a copy and left `.battlefield`!
  let selfCopyAb : TriggeredAbility := TriggeredAbility.onEnterIfNotTokenCopySelf
  let templateHeroDef : CardDef := {
    hero with
    name := "Phase18 Legendary Template"
    supertypes := #[.legendary]
    power := some (.fixed 5)
    toughness := some (.fixed 6)
    triggeredAbilities := #[selfCopyAb]
  }
  let gCp0 : Game := addPermanent (addPermanent miniAfterDraw bear me me) templateHeroDef me me
  let origBear := (gCp0.battlefield.filter (·.name == bear.name))[0]!.id
  let tmplId := (gCp0.battlefield.filter (·.name == "Phase18 Legendary Template"))[0]!.id
  let gCp1 : Game := gCp0.withBatch (some testCause) fun g =>
    g.applyUnified me
      { targets := { slots := #[{ domain := .object .battlefield .anyObject }, { domain := .object .battlefield .anyObject }] }
        body := .installEffect (.applyContinuous .indefinite (.target 0) (.becomeCopyOf (.target 1) #[])) }
      #[.permanent origBear, .permanent tmplId]
  let gCpStack : Game := gCp1.putTriggeredAbilityOnStack me (gCp1.object! origBear) selfCopyAb "enter" (eventCause := some testCause)
  let (gCpGone, _) := gCpStack.move origBear (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let gCpRes : Game := gCpGone.resolveTop
  let cpTokens := (gCpRes.permanentsOf me).filter (fun o => o.printed.isToken && o.name == "Phase18 Legendary Template")
  let copyCopiableLkiOk : Bool :=
    cpTokens.size == 2 &&
    cpTokens.all (fun t => gCpRes.power t == 5 && gCpRes.toughness t == 6 && !(gCpRes.supertypes t).contains .legendary)

  mustHold "5a.lonerOk" lonerOk &&
  mustHold "5b.lkiCondOk" lkiCondOk &&
  mustHold "5c.eqPhasedZeroOk" eqPhasedZeroOk &&
  mustHold "5d.copyCopiableLkiOk" copyCopiableLkiOk &&
  mustHold "5.replay" ([gLnTwo, gLnOne, gLkiGone, gEqPhased, gCpRes].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 6. CR 707.10c / 115.3 / 115.7d `.copyCauseSpell` & `.venserSpell` retargeting, cross-slot `[A, B] -> [B, A]` swaps, & CR 608.2b multi-target legality.
#guard
  let pingDef18 : CardDef := { lightningBolt with name := "Phase18 Bolt", manaCost := ManaCost.empty }
  let gRt0 : Game := addPermanent (addPermanent miniAfterDraw bear opp18 opp18) hero opp18 opp18
  let tBear := (gRt0.battlefield.filter (·.name == bear.name))[0]!.id
  let tHero := (gRt0.battlefield.filter (·.name == hero.name))[0]!.id
  let gRt0 : Game := insertObject gRt0 pingDef18 opp18 (.hand opp18)
  let boltH := (gRt0.player opp18).hand.back!
  let gRtCast : Game := mustApply (mustApply (gRt0.change (.priority opp18)) opp18 (.cast boltH)) opp18 (.target (.permanent tBear))
  let boltStackId := gRtCast.stack.back!.objectId

  -- 6a. Venser spell-copy mode copies opponent's targeted spell twice and prompts `.newTargetsForCopies #[c1, c2]`!
  let venserEff : Effect := venserFerventForger.triggeredAbilities[0]!.modeEffects[0]!
  let gVenPrompt : Game := gRtCast.applyAbilityEffect me venserEff #[Target.card boltStackId]
  let venCopiesPromptOk : Bool :=
    match gVenPrompt.pending with
    | .resolutionChoice p (.retargetStackObjects cs ..) => p == me && cs.size == 2
    | _ => false
  let gVenRetargeted : Game :=
    let g1 := mustApply gVenPrompt me (.choosePermanents #[tHero])
    mustApply g1 me .decline

  -- Copy-cause-spell also prompts `.retargetStackObjects #[copyId]`!
  let copyCauseEff : Effect := { body := .stack (.copyStackObject .triggerSubject (.const 1) true) }
  let abId : ObjectId := ⟨gRtCast.nextObjectId⟩
  let gCauseStacked : Game :=
    gRtCast.record (GameEvent.triggerPutOnStack gRtCast.turnNumber abId (gRtCast.snapshot (gRtCast.object! tBear)) me
      (spec := { abilityEffect := some copyCauseEff, sourceId := some tBear, triggerCauseId := some boltStackId })
      (cause := testCause))
  let gCausePrompt : Game := gCauseStacked.resolveTop
  let copyCausePromptOk : Bool :=
    match gCausePrompt.pending with
    | .resolutionChoice p (.retargetStackObjects cs ..) => p == me && cs.size == 1
    | _ => false
  let gCauseDone : Game := mustApply gCausePrompt me .decline

  -- 6b. Cross-slot `[A, B] -> [B, A]` swap on `.twoNonlandsSharingType`, plus revert when slot 1 is declined on incompatible type!
  let exchSpellDef : CardDef := {
    name := "Phase18 Swap Control"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := {
      targets := .twoNonlandsSharingType
      body := .installEffect (.applyContinuous .indefinite (.target 0) (.exchangeControl (.target 1)))
    } }
  }
  let relicOnlyDef : CardDef := { name := "Phase18 Pure Relic", manaCost := ManaCost.empty, types := #[.artifact] }
  let relicTwoDef : CardDef := { name := "Phase18 Pure Relic 2", manaCost := ManaCost.empty, types := #[.artifact] }
  let gSw0 : Game :=
    insertObject (addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero opp18 opp18)
      relicOnlyDef me me) relicTwoDef opp18 opp18) exchSpellDef me (.hand me)
  let swBear := (gSw0.battlefield.filter (·.name == bear.name))[0]!.id
  let swHero := (gSw0.battlefield.filter (·.name == hero.name))[0]!.id
  let swRel1 := (gSw0.battlefield.filter (·.name == "Phase18 Pure Relic"))[0]!.id
  let swRel2 := (gSw0.battlefield.filter (·.name == "Phase18 Pure Relic 2"))[0]!.id
  let swCard := (gSw0.player me).hand.back!
  let gSwCast : Game :=
    mustApply (mustApply gSw0 me (.cast swCard)) me (.targets #[.permanent swBear, .permanent swHero])
  let swSpellId := gSwCast.stack.back!.objectId
  -- Swap `[swBear, swHero]` -> `[swHero, swBear]` via `.retargetStackObjects`:
  let gSwPrompt : Game := gSwCast.beginResolutionChoice me (.retargetStackObjects #[swSpellId]) "retarget"
  let gSwSwapped : Game :=
    mustApply (mustApply gSwPrompt me (.choosePermanents #[swHero])) me (.choosePermanents #[swBear])
  let swapTargetsOk : Bool :=
    (gSwSwapped.stackEntry? swSpellId).map (·.targets) == some #[Target.permanent swHero, Target.permanent swBear]
  -- Incomplete edit: pick `swRel1` (artifact only) for slot 0, then `.decline` slot 1 (`swBear` is creature only) => reverts to `[swHero, swBear]`!
  let gSwInc0 : Game := gSwSwapped.beginResolutionChoice me (.retargetStackObjects #[swSpellId]) "retarget incomplete"
  let gSwReverted : Game :=
    mustApply (mustApply gSwInc0 me (.choosePermanents #[swRel1])) me .decline
  let revertIncompleteOk : Bool :=
    (gSwReverted.stackEntry? swSpellId).map (·.targets) == some #[Target.permanent swHero, Target.permanent swBear]
  -- Valid switch to `[swRel1, swRel2]` works:
  let gSwValidArt : Game :=
    let g1 := gSwReverted.beginResolutionChoice me (.retargetStackObjects #[swSpellId]) "retarget artifacts"
    mustApply (mustApply g1 me (.choosePermanents #[swRel1])) me (.choosePermanents #[swRel2])
  let validArtRetargetOk : Bool :=
    (gSwValidArt.stackEntry? swSpellId).map (·.targets) == some #[Target.permanent swRel1, Target.permanent swRel2]

  -- 6c. CR 608.2b multi-target per-slot legality: destroy-all-targets skips target that gained hexproof while destroying remaining legal target!
  let destroyTwoEff : Effect := {
    targets := (.ofDomain .oppCreatureOrPlaneswalker (.exact 2))
    body := Instruction.destroy .allTargets
  }
  let gMt0 : Game := addPermanent (addPermanent miniAfterDraw bear opp18 opp18) hero opp18 opp18
  let mtBear := (gMt0.battlefield.filter (·.name == bear.name))[0]!.id
  let mtHero := (gMt0.battlefield.filter (·.name == hero.name))[0]!.id
  let gMtHex : Game := gMt0.createEffect (.keywordsUntilEot mtBear #[Keyword.hexproof]) (cause := some testCause)
  let gMtRes : Game := gMtHex.applyEffect me destroyTwoEff #[Target.permanent mtBear, Target.permanent mtHero]
  let multiTargetPerSlotOk : Bool :=
    (gMtRes.findObject? mtBear).any (·.isOnBattlefield) &&
    !(gMtRes.findObject? mtHero).any (·.isOnBattlefield)

  mustHold "6a.venCopiesPromptOk" venCopiesPromptOk &&
  mustHold "6a.copyCausePromptOk" copyCausePromptOk &&
  mustHold "6b.swapTargetsOk" swapTargetsOk &&
  mustHold "6b.revertIncompleteOk" revertIncompleteOk &&
  mustHold "6b.validArtRetargetOk" validArtRetargetOk &&
  mustHold "6c.multiTargetPerSlotOk" multiTargetPerSlotOk &&
  mustHold "6.replay" ([gVenPrompt, gVenRetargeted, gCauseDone, gSwSwapped, gSwReverted, gSwValidArt, gMtRes].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 7. CR 303.4f–g / 111.8 Aura entry & token-copy non-return, pre-batch host snapshots, & two-pass `createPermanentCopyTokens`.
#guard
  let aura18Def : CardDef := aura "Phase18 Aura" ManaCost.empty "Enchant creature"
  -- 7a1. Casting an Aura whose target leaves `.battlefield` before resolution fizzles (`removedOnResolution`), never entering unattached!
  let gAu0 : Game := insertObject (addPermanent miniAfterDraw bear me me) aura18Def me (.hand me)
  let auHost := (gAu0.battlefield.filter (·.name == bear.name))[0]!.id
  let auCard := (gAu0.player me).hand.back!
  let gAuCast : Game := mustApply (mustApply gAu0 me (.cast auCard)) me (.target (.permanent auHost))
  let (gAuHostGone, _) := gAuCast.move auHost .exile none (cause := some testCause)
  let preAuRes := gAuHostGone.events.size
  let gAuFizzled : Game := gAuHostGone.resolveTop
  let auraFizzleOk : Bool :=
    !(gAuFizzled.permanentsOf me).any (·.name == "Phase18 Aura") &&
    (gAuFizzled.player me).graveyard.any (fun id => (gAuFizzled.object! id).name == "Phase18 Aura") &&
    (gAuFizzled.events.extract preAuRes gAuFizzled.events.size).any (fun e =>
      match e.change with | .rules (.stackObject (.removedOnResolution ..)) => true | _ => false)

  -- 7a2. CR 303.4f/g: unified copy-token creation on an Aura template when NO creature is on `.battlefield` creates 0 tokens!
  let copyTwoHasteSac : Effect := {
    body := .create (.tokens .you (.const 2)
      (.copyOf (.inZones (.graveyardOf .you) .anyObject) #[])
      { grantKeywordsUntilEot := #[Keyword.haste], delayedAction? := some .sacrificeAtEndStep })
  }
  let gAuTokEmpty : Game := (insertObject miniAfterDraw aura18Def me (.graveyard me)).applyUnified me copyTwoHasteSac #[]
  let auraTokenNoHostOk : Bool :=
    !(gAuTokEmpty.permanentsOf me).any (·.name == "Phase18 Aura")

  -- 7a3. CR 111.8: token `isCopy := true` exiled by `exileThenReturnYouControl` ceases to exist and does NOT return to `.battlefield`!
  let (gTk0, tokCopyObj) := miniAfterDraw.createToken me bear (cause := some testCause)
  let gTkFlicker : Game :=
    gTk0.applyUnified me
      { targets := .creatureYouControl
        body := Effect.exileThenReturnYouControl.body }
      #[Target.permanent tokCopyObj.id]
  let gTkChecked : Game := gTkFlicker.checkSBA
  let tokenCopyNoReturnOk : Bool :=
    !(gTkChecked.permanentsOf me).any (·.name == bear.name)

  -- 7c. Unified two-copy token creation (`count == 2`): both tokens enter in the same batch before haste + delayed sacrifice,
  --     and temporary `ContinuationFrame` is popped cleanly!
  let anotherEntersWatcherDef : CardDef := {
    hero with
    name := "Phase18 Co-Enter Copy"
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .anotherCreatureYouControlEnters
        { body := Instruction.gainLifeFixed 1 }
    ]
  }
  let gTwoBase := insertObject miniAfterDraw anotherEntersWatcherDef me (.graveyard me)
  let preContSize := gTwoBase.continuations.size
  let preCpBatchIdx := gTwoBase.events.size
  let gTwoPass : Game := gTwoBase.applyUnified me copyTwoHasteSac #[]
  let createdBatches := (gTwoPass.events.extract preCpBatchIdx gTwoPass.events.size).filterMap fun e =>
    match e.change with
    | .rules (.zone (.created ..)) => e.batch
    | _ => none
  -- Both copies entered simultaneously in Pass 1, so each sees the OTHER enter (`waitingTriggers.size == 2`), both have haste, and 2 delayed triggers!
  let twoPassCopies := (gTwoPass.permanentsOf me).filter (·.name == "Phase18 Co-Enter Copy")
  let twoPassCopyOk : Bool :=
    gTwoPass.continuations.size == preContSize &&
    createdBatches.size == 2 && createdBatches[0]! == createdBatches[1]! &&
    twoPassCopies.size == 2 &&
    twoPassCopies.all (gTwoPass.hasHaste ·) &&
    gTwoPass.delayedTriggers.size == 2 &&
    gTwoPass.waitingTriggers.size == 2

  mustHold "7a1.auraFizzleOk" auraFizzleOk &&
  mustHold "7a2.auraTokenNoHostOk" auraTokenNoHostOk &&
  mustHold "7a3.tokenCopyNoReturnOk" tokenCopyNoReturnOk &&
  mustHold "7c.twoPassCopyOk" twoPassCopyOk &&
  mustHold "7.replay" ([gAuFizzled, gAuTokEmpty, gTkChecked, gTwoPass].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 8. CR 800.4 / 726.4 / 509.1g / 724.5 multiplayer combat, monarch, prompt-revalidation, blocker-retention, & `playerControl`.
namespace Part3G27

private def g3Base : Game := mkThreePlayer18 28

-- 8a. `dealAssignedCombatDamage` survives a blocker's controller conceding during `Pending.assignCombatDamage _ false`!
private def multiBlkDef18 : CardDef := { bear with name := "Phase18 Multi Blocker", power := some (.fixed 3), toughness := some (.fixed 5), staticAbilities := #[.ruleModifying none (.combat (.canBlockAdditional .self 1))] }

private def gCd0 : Game :=
  addPermanent (addPermanent (addPermanent (addPermanent g3Base bear ⟨0⟩ ⟨0⟩) hero ⟨0⟩ ⟨0⟩)
    multiBlkDef18 ⟨1⟩ ⟨1⟩) { bear with name := "Atk vs P2" } ⟨0⟩ ⟨0⟩

private def ca1 := (gCd0.battlefield.filter (·.name == bear.name))[0]!.id

private def ca2 := (gCd0.battlefield.filter (·.name == hero.name))[0]!.id

private def ca3 := (gCd0.battlefield.filter (·.name == "Atk vs P2"))[0]!.id

private def cmb := (gCd0.battlefield.filter (·.name == "Phase18 Multi Blocker"))[0]!.id

private def gCd1 : Game :=
  let g1 := gCd0.beginStep .beginningOfCombat
  let g1 := mustApply (mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  let g1 := mustApply g1 ⟨0⟩ (.declareAttackers #[ca1, ca2, ca3] none #[some ⟨1⟩, some ⟨1⟩, some ⟨2⟩] #[])
  let g1 := mustApply (mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  let g1 := mustApply g1 ⟨1⟩ (.declareBlockers #[(cmb, ca1), (cmb, ca2)])
  let g1 := mustApply g1 ⟨2⟩ (.declareBlockers #[])
  mustApply (mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass

private def gCdConcede : Game := gCd1.concede ⟨1⟩

-- 8b. `beginStep .declareBlockers` when attacked player `⟨1⟩` conceded before `.declareBlockers`: skips `Pending.declareBlockers`!
private def gDb0 : Game := addPermanent g3Base bear ⟨0⟩ ⟨0⟩

private def dbAtk := (gDb0.battlefield.filter (·.name == bear.name))[0]!.id

private def gDb1 : Game :=
  let g1 := gDb0.beginStep .beginningOfCombat
  let g1 := mustApply (mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  mustApply g1 ⟨0⟩ (.declareAttackers #[dbAtk] none #[some ⟨1⟩] #[])

private def gDbConceded : Game := gDb1.concede ⟨1⟩

private def gDbStep : Game := mustApply (mustApply gDbConceded ⟨0⟩ .pass) ⟨2⟩ .pass

-- 8c. CR 726.4 monarch succession on departure:
-- (i) `⟨0⟩` active, `⟨1⟩` monarch -> `⟨1⟩` concedes => `⟨0⟩` (`activePlayer`) becomes monarch!
private def gMonA : Game := (g3Base.becomeMonarch ⟨1⟩).concede ⟨1⟩

-- (ii) `⟨0⟩` active AND monarch -> `⟨0⟩` concedes => `⟨1⟩` (`nextLiving ⟨0⟩`) becomes monarch!
private def gMonB : Game := (g3Base.becomeMonarch ⟨0⟩).concede ⟨0⟩

-- 8d. Prompt revalidation on third-party departure (`redirectPendingAfterLeave` & `announceGift`):
private def giftSpellDef : CardDef := {
  name := "Phase18 Gift Card"
  manaCost := ManaCost.empty
  types := #[.instant]
  keywords := #[.gift .treasure]
  spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
}

private def gGf0 : Game := (insertObject g3Base giftSpellDef ⟨0⟩ (.hand ⟨0⟩)).concede ⟨1⟩

private def gfH := (gGf0.player ⟨0⟩).hand.back!

private def gGfAsk : Game := mustApply gGf0 ⟨0⟩ (.cast gfH)

-- Stacked trigger waiting on `.chooseTargets ⟨0⟩` whose only legal target belonged to `⟨1⟩` is removed when `⟨1⟩` concedes!
private def killOppCrAb : TriggeredAbility :=
  TriggeredAbility.mkTrigger .thisEnters { targets := .oppCreature, body := Instruction.destroy (.target 0) }

private def gTg0 : Game := addPermanent (addPermanent g3Base { bear with name := "Phase18 Hunter", triggeredAbilities := #[killOppCrAb] } ⟨0⟩ ⟨0⟩) bear ⟨1⟩ ⟨1⟩

private def hntObj := (gTg0.battlefield.filter (·.name == "Phase18 Hunter"))[0]!

private def gTgPrompt : Game := (gTg0.putTriggeredAbilityOnStack ⟨0⟩ hntObj killOppCrAb "enter" (eventCause := some testCause)).promptTriggerTargetsIfNeeded

private def gTgConceded : Game := gTgPrompt.concede ⟨1⟩

#guard
  -- `gCd1.pending == .assignCombatDamage ⟨1⟩ false`; now `⟨1⟩` concedes!
  let p2LifePre := (gCd1.player ⟨2⟩).life
  let combatDepartSafeOk : Bool :=
    gCd1.pending == .assignCombatDamage ⟨1⟩ false &&
    gCdConcede.pending == .none &&
    (gCdConcede.player ⟨2⟩).life == p2LifePre - 2
  let skipBlockersEmptyDefOk : Bool :=
    gDbStep.step == .declareBlockers &&
    gDbStep.pending == .none &&
    gDbStep.blockersQueue.isEmpty
  let monarchSuccessionOk : Bool :=
    (gMonA.player ⟨0⟩).isMonarch && !(gMonA.player ⟨1⟩).isMonarch &&
    (gMonB.player ⟨1⟩).isMonarch && !(gMonB.player ⟨0⟩).isMonarch
  let departedGiftRejected : Bool := !(gGfAsk.applyAction ⟨0⟩ (.announceGift (some ⟨1⟩))).isOk
  let triggerTargetLeaveClearedOk : Bool :=
    gTgPrompt.pending == .chooseTargets ⟨0⟩ &&
    gTgConceded.pending == .none &&
    gTgConceded.stack.isEmpty
  mustHold "8a.combatDepartSafeOk" combatDepartSafeOk &&
  mustHold "8b.skipBlockersEmptyDefOk" skipBlockersEmptyDefOk &&
  mustHold "8c.monarchSuccessionOk" monarchSuccessionOk &&
  mustHold "8d.departedGiftRejected" departedGiftRejected &&
  mustHold "8d.triggerTargetLeaveClearedOk" triggerTargetLeaveClearedOk

#guard
  let gGfValid : Game := mustApply gGfAsk ⟨0⟩ (.announceGift (some ⟨2⟩))
  -- 8e. CR 509.1g blocker-retention: after `blk` blocks `atk` and `atk` leaves combat, `!blk.status.blocking.isEmpty && (g.creaturesBlockedBy blk).isEmpty`!
  let gBr0 : Game := addPermanent (addPermanent miniAfterDraw bear me me) hero opp18 opp18
  let brAtk := (gBr0.battlefield.filter (·.name == bear.name))[0]!.id
  let brBlk := (gBr0.battlefield.filter (·.name == hero.name))[0]!.id
  let gBr1 : Game :=
    let g1 := gBr0.beginStep .beginningOfCombat
    let g1 := mustApply (mustApply g1 me .pass) opp18 .pass
    let g1 := mustApply g1 me (.declareAttackers #[brAtk] none #[] #[])
    let g1 := mustApply (mustApply g1 me .pass) opp18 .pass
    mustApply g1 opp18 (.declareBlockers #[(brBlk, brAtk)])
  let (gBrExiled, _) := gBr1.move brAtk .exile none (cause := some testCause)
  let blkObj := gBrExiled.object! brBlk
  let blockerRetentionOk : Bool :=
    !blkObj.status.blocking.isEmpty &&
    (gBrExiled.creaturesBlockedBy blkObj).isEmpty &&
    (gBrExiled.blockersOf brAtk).isEmpty
  -- 8f. CR 724.5 `playerControl`: `⟨0⟩` controlling `⟨1⟩` makes `⟨1⟩`'s priority/choice decisions, while only `⟨1⟩` (`rawActor`) may concede `⟨1⟩`!
  let gPc0 : Game := (g3Base.createEffect (.playerControl ⟨0⟩ ⟨1⟩ false) (cause := some testCause)).change (.priority ⟨1⟩)
  let controlledActorOk : Bool :=
    gPc0.actor == some ⟨0⟩ &&
    gPc0.rawActor == some ⟨1⟩ &&
    !(gPc0.applyAction ⟨1⟩ .pass).isOk &&
    (gPc0.applyAction ⟨0⟩ .concede).isOk
  let gPcPassedByController : Game := mustApply gPc0 ⟨0⟩ .pass
  let gPcControlledConcedes : Game := mustApply gPc0 ⟨1⟩ .concede
  let playerControlOk : Bool :=
    controlledActorOk &&
    (gPcControlledConcedes.player ⟨1⟩).leftTheGame &&
    !(gPcControlledConcedes.player ⟨0⟩).leftTheGame
  mustHold "8e.blockerRetentionOk" blockerRetentionOk &&
  mustHold "8f.playerControlOk" playerControlOk &&
  mustHold "8.replay" ([gCdConcede, gDbStep, gMonA, gMonB, gGfValid, gTgConceded, gBrExiled, gPcPassedByController, gPcControlledConcedes].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G27

-- 9. CR 500.4 `beginTurn` turn-start expiry, CR 611.2a–b / 702.26f `durationActive` & counter/zone expiry, CR 800.4c,i,m phased-out control-expiry exile, & CR 614.12 Arwen `preBfOk`.
namespace Part3G28

-- 9a. CR 500.4: `.commandEmblemUntilTurnOf` and `goaded` expire in `beginTurn` BEFORE `phaseBegan .beginning`!
private def embCard : CardDef := { name := "Phase18 Sculptor Emblem", types := #[] }

private def gBt0 : Game := addPermanent (insertObject miniAfterDraw embCard me .command) bear opp18 opp18

private def embId := (gBt0.objects.filter (fun o => o.name == "Phase18 Sculptor Emblem" && o.zone == .command))[0]!.id

private def goadBear := (gBt0.battlefield.filter (·.name == bear.name))[0]!.id

private def gBt1 : Game :=
  (gBt0.createEffect (.commandEmblemUntilTurnOf embId opp18) (cause := some testCause)).record
    (GameEvent.designation gBt0.turnNumber (gBt0.snapshot (gBt0.object! goadBear)) (.goaded opp18) true (cause := testCause))

private def gBt2 : Game := gBt1.startNextTurnAndBegin

-- 9b. CR 611.2b / 702.26f `durationActive` + `.whileSourceHasCounter` & `.whileInZone` expiration events:
private def gDu0 : Game := addPermanent (addPermanent (insertObject miniAfterDraw lightningBolt me .exile) bear me me) hero opp18 opp18

private def duSrc := (gDu0.battlefield.filter (·.name == bear.name))[0]!.id

private def duTgt := (gDu0.battlefield.filter (·.name == hero.name))[0]!.id

private def duExCard := (gDu0.objects.filter (fun o => o.name == lightningBolt.name && o.zone == .exile))[0]!.id

private def gDu1__s16 : Game := gDu0.recordPutCounters duSrc .plusOnePlusOne 1 (some me) (cause := some testCause)

private def gDu1 : Game :=
  ((gDu1__s16.createEffect (.cantUntapWhileSource duTgt duSrc) (cause := some testCause)).createEffect
    (.layered (.objects #[duTgt]) (.ptModify 2 2) (.whileSourceHasCounter duSrc .plusOnePlusOne)) (cause := some testCause)).createEffect
    (.permission (some me) (.flashback duExCard) (.whileInZone duExCard .exile)) (cause := some testCause)

private def gDuPhased : Game := gDu1.record (GameEvent.phasedOut gDu1.turnNumber (gDu1.snapshot (gDu1.object! duSrc)) false (cause := testCause))

private def gDuPhasedIn : Game := gDuPhased.record (GameEvent.phasedIn gDuPhased.turnNumber (gDuPhased.snapshot (gDuPhased.object! duSrc)) (cause := testCause))

private def gDuCounterRemoved : Game := gDuPhasedIn.recordRemoveCounters duSrc .plusOnePlusOne 1 (some me) (cause := some testCause)

private def _h23 := gDuCounterRemoved.move duExCard (.graveyard me) none (cause := some testCause)
private def gDuExMoved := _h23.1

private def _h24 := gDuExMoved.move duSrc (.graveyard me) none (verb := some .destroy) (cause := some testCause)
private def gDuSrcMoved := _h24.1

-- 9c. CR 800.4c,i,m & CR 702.26d: phased-out stolen permanent whose owner left is exiled at `clearEOT`,
--     and departed player's `.untilEndOfTurn` `PlayerRule`s + `.untilEndOfNextTurnOf` copy effects expire!
private def g3Ph : Game := mkThreePlayer18 39

private def g3Ph0 : Game := addPermanent (addPermanent g3Ph bear ⟨0⟩ ⟨2⟩) hero ⟨0⟩ ⟨0⟩

private def p2Bear := (g3Ph0.battlefield.filter (·.name == bear.name))[0]!.id

private def p0Hero := (g3Ph0.battlefield.filter (·.name == hero.name))[0]!.id

private def g3Ph1 : Game :=
  (((g3Ph0.changeControl (g3Ph0.object! p2Bear) ⟨1⟩ (untilEot := true) (cause := some testCause)).createEffect
    (.playerRule ⟨2⟩ (.additionalLands 1) .untilEndOfTurn) (cause := some testCause)).createEffect
    (.layered (.objects #[p0Hero]) (.copy bear) (.untilEndOfNextTurnOf ⟨2⟩)) (cause := some testCause))

private def g3Ph2 : Game := g3Ph1.concede ⟨2⟩

-- Phase out `p2Bear` under `⟨1⟩`'s temporary control, then run `clearEOT` AND `expireUntilNextTurnEffects ⟨2⟩`:
private def g3Ph3 : Game := g3Ph2.record (GameEvent.phasedOut g3Ph2.turnNumber (g3Ph2.snapshot (g3Ph2.object! p2Bear)) false (cause := testCause))

private def g3PhEot : Game := g3Ph3.clearEOT

private def g3PhNext : Game := g3PhEot.expireUntilNextTurnEffects ⟨2⟩

-- 9d. CR 614.12 Arwen (`othersEnterWithPlusOneEqualToughness`) simultaneous batch vs subsequent entry:
private def arwen18 : CardDef := { bear with name := "Phase18 Arwen", toughness := some (.fixed 3), staticAbilities := #[.othersEnterWithPlusOneEqualToughness] }

private def gArw0 : Game := insertObject (insertObject (insertObject miniAfterDraw arwen18 me (.hand me)) bear me (.hand me))
  { bear with name := "Phase18 Later Bear" } me (.hand me)

private def hIds := (gArw0.player me).hand

private def laterId := hIds.back!

private def simBearId := hIds[hIds.size - 2]!

private def arwId := hIds[hIds.size - 3]!

private def gArwSim : Game :=
  gArw0.withBatch (some testCause) fun g =>
    let (g, _) := g.putOntoBattlefield arwId me (cause := some testCause)
    (g.putOntoBattlefield simBearId me (cause := some testCause)).1

private def _h43 := gArwSim.putOntoBattlefield laterId me (cause := some testCause)
private def gArwSeq := _h43.1

-- 9e. CR 102.2 / 508.4c / 810.7 Two-Headed Giant with no living opponents: entering-attacking, `markAttacking`, `.leastPower`, and stamped player `AttackTarget`s never attack or damage self/teammate!
private def g2hgConceded : Game := (mkTwoHeadedGiant18.concede ⟨2⟩).concede ⟨3⟩

private def g2hgNoOpp : Game :=
  match Start.start {
    seats := #[
      { name := "Chandra", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "Nissa", deck := testGreenDeck, teammate := some ⟨0⟩ }
    ]
    format := .constructed
    seed := 180
    startingPlayer := some 0
  } with
  | .ok g => (keepOpeningHands g 20).advanceStep
  | .error e => panic! e

private def _h49 := g2hgNoOpp.createOneToken ⟨0⟩ bear (attacking := true) (cause := some testCause)
private def g2hgTokCreated := _h49.1
private def createdTok2hg := _h49.2

private def g2hgHand1 : Game := insertObject g2hgTokCreated hero ⟨1⟩ (.hand ⟨1⟩)

private def h1CardId := (g2hgHand1.player ⟨1⟩).hand.back!

private def _h52 := g2hgHand1.move h1CardId .battlefield (some ⟨1⟩) (attacking := true) (cause := some testCause)
private def g2hgPutAtk := _h52.1
private def putId2hg := _h52.2

private def g2hgMarked : Game := g2hgPutAtk.markAttacking putId2hg (cause := some testCause)

private def g2hgPrompted : Game :=
  g2hgMarked.promptEnteringAttackItems #[.token ⟨0⟩ ((Game.tokenPrinted? .spirit).getD Game.bearToken) false (g2hgMarked.legalEnteringAttackTargets ⟨0⟩)] (cause := some testCause)

private def g2hgSacStacked : Game :=
  g2hgPrompted.putTriggeredAbilityOnStack ⟨0⟩ (g2hgPrompted.object! createdTok2hg.id)
    (TriggeredAbility.mkTrigger .thisAttacks Effect.triggerDefenderSacsLeastPower) "attack" (eventCause := some testCause)

private def g2hgAfterLeastSac : Game := g2hgSacStacked.resolveTop

private def atk2hgNone : ObjectId := ⟨g2hgNoOpp.nextObjectId⟩

private def tokObjNone : GameObject := {
  id := atk2hgNone
  printed := { bear with isToken := true }
  owner := ⟨0⟩
  controller := some ⟨0⟩
  defaultController := some ⟨0⟩
  zone := .battlefield
  status := { summoningSick := true, attackingTarget := none }
  timestamp := g2hgNoOpp.timestamp + 1
}

private def g2hgUntargetedAtk : Game :=
  g2hgNoOpp.record (GameEvent.created g2hgNoOpp.turnNumber ⟨0⟩ (g2hgNoOpp.snapshot tokObjNone) (cause := testCause))

private def atk2hgSelf : ObjectId := ⟨g2hgUntargetedAtk.nextObjectId⟩

private def tokObjSelf : GameObject := {
  tokObjNone with
  id := atk2hgSelf
  status := { summoningSick := true, attackingTarget := some (.player ⟨0⟩) }
  timestamp := g2hgUntargetedAtk.timestamp + 1
}

private def g2hgStampedSelf : Game :=
  g2hgUntargetedAtk.record (GameEvent.created g2hgUntargetedAtk.turnNumber ⟨0⟩ (g2hgUntargetedAtk.snapshot tokObjSelf) (cause := testCause))

private def atk2hgMate : ObjectId := ⟨g2hgStampedSelf.nextObjectId⟩

private def tokObjMate : GameObject := {
  tokObjNone with
  id := atk2hgMate
  status := { summoningSick := true, attackingTarget := some (.player ⟨1⟩) }
  timestamp := g2hgStampedSelf.timestamp + 1
}

private def g2hgStampedBoth : Game :=
  g2hgStampedSelf.record (GameEvent.created g2hgStampedSelf.turnNumber ⟨0⟩ (g2hgStampedSelf.snapshot tokObjMate) (cause := testCause))

private def g2hgBlockStep : Game := g2hgStampedBoth.beginStep .declareBlockers

private def g2hgCombatStep : Game := g2hgBlockStep.beginStep .combatDamage

#guard
  let preBtIdx := gBt1.events.size
  let btSlice := gBt2.events.extract preBtIdx gBt2.events.size
  let ceaseIdx? := btSlice.findIdx? (fun e => match e.change with | .rules (.zone (.ceasedToExist eo)) => eo.id == some embId | _ => false)
  let goadClearIdx? := btSlice.findIdx? (fun e => match e.change with | .rules (.permanent (.designation _ (.goaded p) false)) => p == opp18 | _ => false)
  let phaseBeganIdx? := btSlice.findIdx? (fun e => match e.change with | .rules (.turn (.phaseBegan .beginning)) => true | _ => false)
  let turnStartBeforePhaseOk : Bool :=
    match ceaseIdx?, goadClearIdx?, phaseBeganIdx? with
    | some ci, some gi, some pi => ci < pi && gi < pi && (gBt2.findObject? embId).isNone
    | _, _, _ => false
  let activePrePhase := gDu1.hostCantBecomeUntapped (gDu1.object! duTgt) && gDu1.power (gDu1.object! duTgt) == 4
  let inactiveWhilePhased := !gDuPhased.hostCantBecomeUntapped (gDuPhased.object! duTgt) && gDuPhased.power (gDuPhased.object! duTgt) == 2
  let durationAndExpiryOk : Bool :=
    activePrePhase &&
    inactiveWhilePhased &&
    gDuCounterRemoved.power (gDuCounterRemoved.object! duTgt) == 2 &&
    gDuSrcMoved.activeEffects.isEmpty
  let phasedControlAndDepartedRulesOk : Bool :=
    (g3PhEot.object! (g3PhEot.followMoved p2Bear)).zone == .exile &&
    !g3PhNext.activeEffects.any (fun (_, s) =>
      match s with
      | .playerRule q _ _ => q == ⟨2⟩
      | .layered _ (.copy ..) (.untilEndOfNextTurnOf q) => q == ⟨2⟩
      | _ => false) &&
    (g3PhNext.object! p0Hero).name == hero.name
  mustHold "9a.turnStartBeforePhaseOk" turnStartBeforePhaseOk &&
  mustHold "9b.durationAndExpiryOk" durationAndExpiryOk &&
  mustHold "9c.phasedControlAndDepartedRulesOk" phasedControlAndDepartedRulesOk

#guard
  let simBearPerm := (gArwSeq.permanentsOf me).filter (·.name == bear.name)
  let laterBearPerm := (gArwSeq.permanentsOf me).filter (·.name == "Phase18 Later Bear")
  let arwenPreBfOk : Bool :=
    simBearPerm.size == 1 && simBearPerm[0]!.status.plusOnePlusOne == 0 &&
    laterBearPerm.size == 1 && laterBearPerm[0]!.status.plusOnePlusOne == 3
  mustHold "9d.arwenPreBfOk" arwenPreBfOk

#guard
  let noOppEnteringSafeOk : Bool :=
    g2hgConceded.over &&
    g2hgConceded.beginStep .declareBlockers == g2hgConceded &&
    !g2hgNoOpp.over &&
    (g2hgNoOpp.livingOpponents ⟨0⟩).isEmpty &&
    (g2hgNoOpp.livingOpponents ⟨1⟩).isEmpty &&
    (g2hgNoOpp.legalEnteringAttackTargets ⟨0⟩).isEmpty &&
    (g2hgNoOpp.legalEnteringAttackTargets ⟨1⟩).isEmpty &&
    !(g2hgTokCreated.object! createdTok2hg.id).status.attacking &&
    (g2hgTokCreated.object! createdTok2hg.id).status.attackingTarget.isNone &&
    !(g2hgPutAtk.object! putId2hg).status.attacking &&
    (g2hgPutAtk.object! putId2hg).status.attackingTarget.isNone &&
    !(g2hgMarked.object! putId2hg).status.attacking &&
    !g2hgPrompted.battlefield.any (·.status.attacking) &&
    (g2hgAfterLeastSac.permanentsOf ⟨0⟩).size == (g2hgPrompted.permanentsOf ⟨0⟩).size &&
    (g2hgAfterLeastSac.permanentsOf ⟨1⟩).size == (g2hgPrompted.permanentsOf ⟨1⟩).size
  let p0LifePre := (g2hgStampedBoth.player ⟨0⟩).life
  let p1LifePre := (g2hgStampedBoth.player ⟨1⟩).life
  let twoHeadedNoOppSafeOk : Bool :=
    noOppEnteringSafeOk &&
    g2hgNoOpp.opponent ⟨0⟩ == ⟨0⟩ &&
    g2hgNoOpp.opponent ⟨1⟩ == ⟨1⟩ &&
    !(g2hgNoOpp.resolveAttackDestination ⟨0⟩ none).isOk &&
    !(g2hgNoOpp.resolveAttackDestination ⟨1⟩ none).isOk &&
    g2hgUntargetedAtk.defendingPlayer == ⟨0⟩ &&
    !g2hgStampedBoth.hasLiveAttackDestination (g2hgStampedBoth.object! atk2hgNone) &&
    !g2hgStampedBoth.hasLiveAttackDestination (g2hgStampedBoth.object! atk2hgSelf) &&
    !g2hgStampedBoth.hasLiveAttackDestination (g2hgStampedBoth.object! atk2hgMate) &&
    g2hgBlockStep.step == .declareBlockers &&
    g2hgBlockStep.blockersQueue.isEmpty &&
    g2hgBlockStep.pending == .none &&
    g2hgBlockStep.priority == ⟨0⟩ &&
    (g2hgCombatStep.player ⟨0⟩).life == p0LifePre &&
    (g2hgCombatStep.player ⟨1⟩).life == p1LifePre
  mustHold "9e.twoHeadedNoOppSafeOk" twoHeadedNoOppSafeOk

#guard
  mustHold "9.replay" ([gBt2, gDuPhased, gDuCounterRemoved, gDuSrcMoved, g3PhEot, g3PhNext, gArwSim, gArwSeq, g2hgConceded, g2hgNoOpp, g2hgTokCreated, g2hgMarked, g2hgPrompted, g2hgAfterLeastSac, g2hgStampedBoth, g2hgBlockStep, g2hgCombatStep].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G28

end Phase18EventAlignment

end Mtg.Engine.EventTests.Shard2

-- Merged from Part3c.lean
namespace Mtg.Engine.EventTests.Shard3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase19EventAlignment

def opp19 : PlayerId := ⟨1⟩

private def mkThreePlayer19 (_seed : UInt64 := 0) : Game := miniThreePlayer

private def mkTwoHeadedGiant19 (_seed : UInt64 := 0) : Game := miniTwoHeadedGiant

-- 1. `Damage.gainLife` 3-replacement pause/resume ordering & phased-out Ring-bearer retention.
#guard
  -- 1a. CR 616.1f–g: 3 competing `.modifyLifeGain` effects (`+ 3`, `* 2`, `* 4`) on gaining 2 life:
  --     picking `* 2` first (`2 * 2 = 4`, leaving non-commuting `{+ 3, * 4}`), then `+ 3` (`4 + 3 = 7`),
  --     then auto-applying `* 4` (`7 * 4 = 28`) yields `20 + 28 = 48` life without re-applying `* 2` or restarting from `2`!
  let idAdd3 : ReplacementId := { kind := .addLifeGain, object := some ⟨901⟩ }
  let idMul2 : ReplacementId := { kind := .multiplyLifeGain, object := some ⟨902⟩ }
  let idMul4 : ReplacementId := { kind := .multiplyLifeGain, object := some ⟨903⟩ }
  let gGl0 : Game :=
    ((miniAfterDraw.createEffect
      (.replacement { id := idAdd3, affectedPlayer := me, kind := .modifyLifeGain me 3 1 })
      (cause := some testCause)).createEffect
      (.replacement { id := idMul2, affectedPlayer := me, kind := .modifyLifeGain me 0 2 })
      (cause := some testCause)).createEffect
      (.replacement { id := idMul4, affectedPlayer := me, kind := .modifyLifeGain me 0 4 })
      (cause := some testCause)
  let gGlPause1 : Game := gGl0.gainLife me 2 (cause := some testCause)
  let gGlPause2 : Game := mustApply gGlPause1 me (.chooseReplacement idMul2)
  let gGlDone : Game := mustApply gGlPause2 me (.chooseReplacement idAdd3)
  let gainLifeOrderOk : Bool :=
    (match gGlPause1.pending with | .chooseReplacement p cs => p == me && cs.size == 3 | _ => false) &&
    (match gGlPause2.pending with | .chooseReplacement p cs => p == me && cs.size == 2 && !cs.contains idMul2 | _ => false) &&
    gGlDone.pending == .none &&
    (gGlDone.player me).life == 48

  -- 1b. CR 702.26b,g / 701.54a: phasing out a Ring-bearer keeps `ringBearerId` without emitting
  --     `PermanentEvent.designation _ .ringBearer false`, treats `isRingBearer` as `false` while phased out,
  --     and restores `isRingBearer == true` once phased in!
  let gRb0 : Game := addPermanent miniAfterDraw bear me me
  let rbId := (gRb0.battlefield.filter (·.name == bear.name))[0]!.id
  let gRb1 : Game := gRb0.setRingBearer me (some rbId) (cause := some testCause)
  let prePhaseIdx := gRb1.events.size
  let gRbPhased : Game :=
    gRb1.withBatch (some testCause) fun g =>
      g.record (GameEvent.phasedOut g.turnNumber (g.snapshot (g.object! rbId)) false (cause := testCause))
  let hadClearOnPhaseOut := (gRbPhased.events.extract prePhaseIdx gRbPhased.events.size).any fun e =>
    match e.change with
    | .rules (.permanent (.designation _ .ringBearer false)) => true
    | _ => false
  let gRbPhasedIn : Game :=
    gRbPhased.withBatch (some testCause) fun g =>
      g.record (GameEvent.phasedIn g.turnNumber (g.snapshot (g.object! rbId)) (cause := testCause))
  let phasedRingBearerOk : Bool :=
    gRb1.isRingBearer me (gRb1.object! rbId) &&
    !hadClearOnPhaseOut &&
    (gRbPhased.player me).ringBearerId == some rbId &&
    !gRbPhased.isRingBearer me (gRbPhased.object! rbId) &&
    (gRbPhasedIn.player me).ringBearerId == some rbId &&
    gRbPhasedIn.isRingBearer me (gRbPhasedIn.object! rbId)

  mustHold "1a.gainLifeOrderOk" gainLifeOrderOk &&
  mustHold "1b.phasedRingBearerOk" phasedRingBearerOk &&
  mustHold "1.replay" ([gGlPause1, gGlPause2, gGlDone, gRbPhased, gRbPhasedIn].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 2. Pause-safety of `applyRiddlesPiles`, `returnLinkedExileToHand`, multiplayer idle-priority `concede`, & `.payWard` decline.
namespace Part3G30

-- 2a. `applyRiddlesPiles` pauses cleanly per card on competing graveyard->exile replacements without dropping remaining cards!
private def idExA : ReplacementId := { kind := .exileOppDeath, object := some ⟨910⟩ }

private def idExB : ReplacementId := { kind := .exileOppDeath, object := some ⟨911⟩ }

private def gRid0 : Game :=
  (miniAfterDraw.createEffect
    (.replacement { id := idExA, affectedPlayer := me, kind := .exileInsteadOfGraveyard none false })
    (cause := some testCause)).createEffect
    (.replacement { id := idExB, affectedPlayer := me, kind := .exileInsteadOfGraveyard none false })
    (cause := some testCause)

private def lib := (gRid0.player me).library

private def c1 := lib[lib.size - 1]!

private def c2 := lib[lib.size - 2]!

private def c3 := lib[lib.size - 3]!

private def gRidP1 : Game := gRid0.applyRiddlesPiles me #[c1, c2] #[c3] true

private def gRidP2 : Game := mustApply gRidP1 me (.chooseReplacement idExA)

private def gRidDone : Game := mustApply gRidP2 me (.chooseReplacement idExB)

-- 2b. `returnLinkedExileToHand` clears `linkedExile` across `Pending.chooseReplacement` only after arrival,
--     and preserves `linkedExile` when an exiled token cannot move out of exile (CR 111.8)!
private def sagaDummy : CardDef := { name := "Phase19 Link Saga", manaCost := ManaCost.empty, types := #[.enchantment] }

private def gLk0 : Game := addPermanent (insertObject miniAfterDraw bear me .exile) sagaDummy me me

private def sagaId := (gLk0.battlefield.filter (·.name == "Phase19 Link Saga"))[0]!.id

private def exCardId := (gLk0.objects.filter (fun o => o.name == bear.name && o.zone == .exile))[0]!.id

private def gLk1 : Game := gLk0.change (.object sagaId (.pushLinkedExile exCardId))

private def gLkReturned : Game := gLk1.applyEffect me Effect.chapterReturnLinkedExileToHand #[] (sourceId := some sagaId)

-- Exiled token (`CR 111.8`): `move` leaves it in exile, so `linkedExile` is not falsely cleared or logged returned!
private def _h17 := (addPermanent miniAfterDraw sagaDummy me me).createOneToken me { bear with name := "Phase19 Link Tok" }
  (cause := some testCause)
private def gTokLk0 := _h17.1
private def tokLk := _h17.2

private def sagaTokId := (gTokLk0.battlefield.filter (·.name == "Phase19 Link Saga"))[0]!.id

private def _h19 := gTokLk0.move tokLk.id .exile none (cause := some testCause)
private def gTokLk1 := _h19.1
private def exTokId := _h19.2

private def gTokLk2 : Game := gTokLk1.change (.object sagaTokId (.pushLinkedExile exTokId))

private def gTokLkBlocked : Game := gTokLk2.applyEffect me Effect.chapterReturnLinkedExileToHand #[] (sourceId := some sagaTokId)

-- 2c. Multiplayer idle-priority `concede`:
--     (i) when `⟨0⟩` & `⟨1⟩` already passed (`consecutivePasses == 2`) and `⟨2⟩` concedes, step advances cleanly;
--     (ii) when `⟨2⟩` controlled a legendary permanent owned by `⟨1⟩` and `⟨1⟩` already controls an identical legend,
--          `concede ⟨2⟩` pauses on `chooseLegend` instead of advancing the step early!
private def g3Idle0 : Game := mkThreePlayer19 42

private def g3Passed2 : Game := mustApply (mustApply g3Idle0 ⟨0⟩ .pass) ⟨1⟩ .pass

private def g3ConcedeAdv : Game := g3Passed2.concede ⟨2⟩

private def legDef19 : CardDef := { bear with name := "Phase19 Legend", supertypes := #[.legendary] }

private def g3Leg0 : Game := addPermanent (addPermanent (mkThreePlayer19 43) legDef19 ⟨1⟩ ⟨1⟩) legDef19 ⟨1⟩ ⟨1⟩

private def legIds := (g3Leg0.battlefield.filter (·.name == "Phase19 Legend")).map (·.id)

private def g3Leg1 : Game := g3Leg0.changeControl (g3Leg0.object! legIds[1]!) ⟨2⟩ (untilEot := true) (cause := some testCause)

private def g3LegPassed : Game := mustApply (mustApply g3Leg1 ⟨0⟩ .pass) ⟨1⟩ .pass

private def g3LegPaused : Game := g3LegPassed.concede ⟨2⟩

private def g3LegResolved : Game := mustApply g3LegPaused ⟨1⟩ (.keepLegend legIds[0]!)

#guard
  let riddlesPauseOk : Bool :=
    (match gRidP1.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    (gRidP1.object! c2).zone == .library me &&
    (match gRidP2.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gRidDone.pending == .none &&
    (gRidDone.followMovedToZone? c1 (· == .exile)).isSome &&
    (gRidDone.followMovedToZone? c2 (· == .exile)).isSome &&
    (gRidDone.followMovedToZone? c3 (· == .hand me)).isSome
  let linkedReturnOk : Bool :=
    (gLkReturned.object! sagaId).linkedExile.isEmpty &&
    (gLkReturned.followMovedToZone? exCardId (· == .hand me)).isSome &&
    (gTokLkBlocked.object! sagaTokId).linkedExile == #[exTokId] &&
    (gTokLkBlocked.object! exTokId).zone == .exile
  let stepBefore := g3Idle0.step
  let concedeIdleOk : Bool :=
    g3ConcedeAdv.step != stepBefore &&
    g3LegPaused.step == g3LegPassed.step &&
    g3LegPaused.legendChoicePending? &&
    g3LegResolved.pending == .none
  mustHold "2a.riddlesPauseOk" riddlesPauseOk &&
  mustHold "2b.linkedReturnOk" linkedReturnOk &&
  mustHold "2c.concedeIdleOk" concedeIdleOk

#guard
  -- 2d. `Decisions.decline` on `.payWard` clears `g.pending` and runs outer `pendingReplacement`!
  let gWd0 : Game := addPermanent (insertObject miniAfterDraw lightningBolt me (.hand me)) bear opp19 opp19
  let boltId := (gWd0.player me).hand.back!
  let wardSrcId := (gWd0.battlefield.filter (·.name == bear.name))[0]!.id
  let (gWd1, boltStackId) := gWd0.move boltId .stack (some me) (verb := some .cast) (actor := some me)
    (cause := some (.gameRule .spellCast))
  let gWd1 : Game :=
    gWd1.change (.pushStack { objectId := boltStackId, controller := me, targets := #[Target.permanent wardSrcId], targetsAnnounced := true })
  let gWd2 : Game :=
    gWd1.changes #[
      .priority opp19,
      .pending (.payWard me boltStackId (CostSpec.ofGeneric 2)),
      .pushTask (.driver (.receivePriority me))]
  let gWdDeclined : Game := mustApply gWd2 me .decline
  let wardDeclineOk : Bool :=
    gWdDeclined.pending == .none &&
    gWdDeclined.stack.isEmpty &&
    gWdDeclined.priority == me
  mustHold "2d.wardDeclineOk" wardDeclineOk &&
  mustHold "2.replay" ([gRidP1, gRidP2, gRidDone, gLkReturned, gTokLkBlocked, g3ConcedeAdv, g3LegPaused, g3LegResolved, gWdDeclined].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G30

-- 3. `Damage.markDamageOn` non-creature planeswalker damage, clamped loyalty removal, & lifelink provenance.
#guard
  -- 3a. Non-creature planeswalker dealt 2 damage loses 2 loyalty WITHOUT `DamageEvent.marked`, so animating into
  --     a 2/2 creature later in the turn does NOT destroy it via CR 704.5g!
  let pwDef19 : CardDef := {
    name := "Phase19 Walker"
    manaCost := ManaCost.empty
    supertypes := #[.legendary]
    types := #[.planeswalker]
    subtypes := #[.jace]
    loyalty := some 5
  }
  let gPw0 : Game := addPermanent miniAfterDraw pwDef19 me me
  let pwId := (gPw0.battlefield.filter (·.name == "Phase19 Walker"))[0]!.id
  let gPw0 : Game := gPw0.recordPutCounters pwId .loyalty 5 (some me) (cause := some testCause)
  let gPwDmg : Game := gPw0.markDamageOn (gPw0.object! pwId) 2 "2 dmg to walker" (cause := some testCause)
  let gPwAnim : Game :=
    (gPwDmg.setUntilEotForm (gPwDmg.object! pwId) (2, 2) (#[] : Array KeywordAbility) "becomes 2/2 creature"
      (additionalCreature := true)).checkSBA
  -- 3b. Clamped loyalty removal: 2 loyalty dealt 5 damage removes 2 (not 5); 0 loyalty dealt 3 damage emits 0 counter events!
  let gPwClamp0 : Game := addPermanent miniAfterDraw pwDef19 me me
  let pwClampId := (gPwClamp0.battlefield.filter (·.name == "Phase19 Walker"))[0]!.id
  let gPwClamp1 : Game := gPwClamp0.recordPutCounters pwClampId .loyalty 2 (some me) (cause := some testCause)
  let preClampIdx := gPwClamp1.events.size
  let gPwClamp2 : Game := gPwClamp1.markDamageOn (gPwClamp1.object! pwClampId) 5 "5 dmg to 2-loyalty walker" (cause := some testCause)
  let removedAmts := (gPwClamp2.events.extract preClampIdx gPwClamp2.events.size).filterMap fun e =>
    match e.change with
    | .rules (.permanent (.counters _ .loyalty (.removed k) _)) => some k
    | _ => none
  let preZeroLoyIdx := gPwClamp2.events.size
  let gPwZeroLoy : Game := gPwClamp2.markDamageOn (gPwClamp2.object! pwClampId) 3 "3 dmg at 0 loyalty" (cause := some testCause)
  let zeroLoyEvents := (gPwZeroLoy.events.extract preZeroLoyIdx gPwZeroLoy.events.size).filter fun e =>
    match e.change with
    | .rules (.permanent (.counters _ .loyalty (.removed _) _)) => true
    | _ => false
  let pwDamageAndLoyaltyOk : Bool :=
    (gPwDmg.object! pwId).status.counterCount .loyalty == 3 &&
    (gPwDmg.object! pwId).status.damage == 0 &&
    gPwAnim.battlefield.any (·.id == pwId) &&
    removedAmts == #[2] &&
    zeroLoyEvents.isEmpty

  -- 3c. Lifelink noncombat damage under `.multiplyDamage` passes `rep.cause` (`EventCause.replaced`) into `gainLife`!
  let llDef19 : CardDef := { bear with name := "Phase19 Lifelinker", keywords := #[Keyword.lifelink] }
  let gLl0 : Game := addPermanent miniAfterDraw llDef19 me me
  let llId := (gLl0.battlefield.filter (·.name == "Phase19 Lifelinker"))[0]!.id
  let idMulDmg : ReplacementId := { kind := .multiplyDamage, object := some llId }
  let gLl1 : Game :=
    gLl0.createEffect (.replacement { id := idMulDmg, source := some llId, controller := some me,
                                      affectedPlayer := opp19, kind := .multiplyDamage (some llId) 2 })
      (cause := some testCause)
  let preLlIdx := gLl1.events.size
  let gLlDone : Game :=
    gLl1.dealDamageToPlayer opp19 2 (source := some (gLl1.object! llId)) (cause := some testCause)
  let gainedReplaced := (gLlDone.events.extract preLlIdx gLlDone.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.life (.gained p 4)), some (.replaced r _) => p == me && r == idMulDmg
    | _, _ => false

  mustHold "3ab.pwDamageAndLoyaltyOk" pwDamageAndLoyaltyOk &&
  mustHold "3c.gainedReplaced" gainedReplaced &&
  mustHold "3.replay" ([gPwDmg, gPwAnim, gPwClamp2, gPwZeroLoy, gLlDone].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 4. CR 118.9 `payLifeEqualManaValue`, CR 119.4b/8 `canPayLife` & `payLifeCost`, `forObject`, & `.library`/`.command` `fromZone`.
namespace Part3G32

-- 4a. CR 118.9 / 601.2g: 0-MV exiled spell with `payLifeEqualManaValue` casts for 0 life;
--     2-MV exiled spell with `payLifeEqualManaValue` and 0 mana in pool proposes cleanly, opens
--     `.activateManaAbilities me`, and pays 2 life with `forObject == some spellId` on `.pay`!
private def mv2Bear : CardDef := creature "Phase19 2MV Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def gPl0 : Game := insertObject (insertObject miniAfterDraw bear me .exile) mv2Bear me .exile

private def exZeroId := (gPl0.objects.filter (fun o => o.name == bear.name && o.zone == .exile))[0]!.id

private def exTwoId := (gPl0.objects.filter (fun o => o.name == "Phase19 2MV Bear" && o.zone == .exile))[0]!.id

private def gPl1 : Game :=
  (gPl0.createEffect
    (.playPermission exZeroId { player := me, whileExiled := true, payLifeEqualManaValue := true })
    (cause := some testCause)).createEffect
    (.playPermission exTwoId { player := me, whileExiled := true, payLifeEqualManaValue := true })
    (cause := some testCause)

private def gCastZero : Game := mustApply gPl1 me (.cast exZeroId)

private def gCastTwoProp : Game := mustApply gPl1 me (.cast exTwoId)

private def gCastTwoPaid : Game := mustApply gCastTwoProp me .pay

-- 4b. CR 119.4b / 119.8: `canPayLife` & `payLifeCost` forbid `n > 0` under `lifeCantChange` / `lifeLocked` while allowing `0`!
private def gLc : Game := miniAfterDraw.createEffect (.lifeCantChange me) (cause := some testCause)

-- 4c. `offerMayPayPick` with `sourceId := none` never leaks `noSourceSentinelId` into `forObject`;
--     `activateManaAbility` on a `tapPayLifeAddOneOf` land stamps `forObject := some landId`!
private def painLand19 : CardDef := {
  name := "Phase19 Pain Land"
  manaCost := ManaCost.empty
  types := #[.land]
  activatedAbilities := #[ActivatedAbility.manaAbility
    (.oneOf (.explicit #[.colored .red, .colored .green]) (.const 1))
    (CostSpec.ofItems #[.tapSelf, .payLife (.const 1)])]
}

private def gMp0 : Game := addPermanent miniAfterDraw painLand19 me me

private def landId := (gMp0.battlefield.filter (·.name == "Phase19 Pain Land"))[0]!.id

private def gLandPaid : Game := mustApply gMp0 me (.activateManaAbility landId 0 #[.colored .red] #[])

private def discId := (miniAfterDraw.player me).hand.back!

private def gSourceless0 : Game :=
  miniAfterDrawFrame.beginResolutionChoice me (.chooseObjects {
    candidates := (miniAfterDraw.player me).hand
    prompt := "may discard a card, or decline"
    policy := .costPick .discardACard none true
    action := .payPickThen .discardACard .noop none
    acceptDiscardAlias := true
  }) "Discard a card?"

private def gSourcelessPaid : Game := mustApply gSourceless0 me (.choosePermanents #[discId])

#guard
  let twoStackId := gCastTwoProp.stack.back!.objectId
  let preAcceptIdx := gCastTwoProp.events.size
  let paidForSpell := (gCastTwoPaid.events.extract preAcceptIdx gCastTwoPaid.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.life (.lost p 2 false)), some (.costPayment .life payer (some oid)) =>
      p == me && payer == me && oid == twoStackId
    | _, _ => false
  let payLifeMvOk : Bool :=
    gCastZero.pending == .none &&
    (gCastZero.player me).life == 20 &&
    gCastZero.stack.size == 1 &&
    gCastTwoProp.pending == .activateManaAbilities me &&
    (gCastTwoPaid.player me).life == 18 &&
    paidForSpell
  let lifeLockCostOk : Bool :=
    gLc.canPayLife me 0 &&
    !gLc.canPayLife me 1 &&
    (gLc.payLifeCost me 0).isOk &&
    !(gLc.payLifeCost me 1).isOk
  let preLandIdx := gMp0.events.size
  let landForObjOk := (gLandPaid.events.extract preLandIdx gLandPaid.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.life (.lost _ 1 false)), some (.costPayment .life _ (some oid)) => oid == landId
    | _, _ => false
  let preSlIdx := gSourceless0.events.size
  let sourcelessForObjOk := (gSourcelessPaid.events.extract preSlIdx gSourcelessPaid.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.zone (.moved _ _ (.hand _) (.graveyard _) ..)), some (.costPayment .discard _ forObj) => forObj == none
    | _, _ => false
  mustHold "4a.payLifeMvOk" payLifeMvOk &&
  mustHold "4b.lifeLockCostOk" lifeLockCostOk &&
  mustHold "4c.forObjOk" landForObjOk &&
  mustHold "4c.forObjOk" sourcelessForObjOk

#guard
  -- 4d. `CastEvent.spellCast` records actual `.library` `fromZone` when casting from top of library!
  let topCasterDef : CardDef := { bear with name := "Phase19 Top Caster", staticAbilities := #[.mayCastCreaturesFromTop] }
  let gLib0 : Game := insertObject (addPermanent miniAfterDraw topCasterDef me me) bear me (.library me)
  let topBearId := (gLib0.player me).library.back!
  let preLibCastIdx := gLib0.events.size
  let gLibCast : Game := mustApply gLib0 me (.cast topBearId)
  let libFromZoneOk := (gLibCast.events.extract preLibCastIdx gLibCast.events.size).any fun e =>
    match e.change with
    | .rules (.cast (.spellCast _ p z)) => p == me && z == .library me
    | _ => false
  mustHold "4d.libFromZoneOk" libFromZoneOk &&
  mustHold "4.replay" ([gCastZero, gCastTwoProp, gCastTwoPaid, gLc, gLandPaid, gSourcelessPaid, gLibCast].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G32

-- 5. CR 603.3b–d per-trigger target prompting, departed-token `.stackTriggerUnusedMode`, 0-mode `announced`,
--    `stepHydeChoose` Mode 1 on non-`+1/+1` counters, departed-opponent noncombat damage, & `.gainLifePlusOnes` protection.
namespace Part3G33

-- 5a. Ordered `putTriggerBatch` where trigger 1 requires a target and trigger 2 is untargeted:
--     trigger 1 is placed on `g.stack` and prompts `chooseTargets me` BEFORE trigger 2 enters `g.stack`,
--     and answering the target places trigger 2 without re-prompting `chooseTriggerToStack`!
private def tgtPingTrig : TriggeredAbility :=
  TriggeredAbility.mkTrigger .thisEnters {
    targets := .opponent
    body := Instruction.dealDamageFixed (.targetSlot 0) 1
  }

private def drawTrig : TriggeredAbility := .onEnterDraw 1

private def dualEnterDef : CardDef := {
  bear with
  name := "Phase19 Dual Enter"
  triggeredAbilities := #[tgtPingTrig, drawTrig]
}

private def gTb0 : Game := insertObject miniAfterDraw dualEnterDef me (.hand me)

private def deHandId := (gTb0.player me).hand.back!

private def gTbCast : Game := mustApply gTb0 me (.cast deHandId)

private def gTbOrderPrompt : Game := mustApply (mustApply gTbCast me .pass) opp19 .pass

private def gTbAfterOrder : Game := mustApply gTbOrderPrompt me (.stackTriggers #[0, 1])

private def gTbAfterTarget : Game := mustApply gTbAfterOrder me (.target (Target.player opp19))

-- 5b. Departed-token `.stackTriggerUnusedMode` records `TriggerQueueEvent.modeChosen` even after `ceaseToExist`,
--     and 0-mode `.chooseUpToXModes` (`chosenX := 0`) + `.upToTriggerModes` `.decline` emit `CastEvent.announced #[]`!
private def unusedAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) Effect.triggerGollumMode

private def _h11 := miniAfterDraw.createOneToken me { bear with name := "Phase19 Mode Token", triggeredAbilities := #[unusedAb] }
  (cause := some testCause)
private def gTokU0 := _h11.1
private def tokU := _h11.2

private def gTokU1 : Game := gTokU0.ceaseToExist tokU.id (cause := some testCause)

private def gTokU2 : Game := gTokU1.putTriggeredAbilityOnStack me tokU unusedAb "triggers" (eventCause := some testCause)

private def gTokUModeChosen : Game := mustApply gTokU2 me (.chooseMode 0)

private def upToAb : TriggeredAbility := TriggeredAbility.mkTrigger .thisEnters Effect.enterChooseUpToXModes

private def xZeroSrc : GameObject := { (miniAfterDraw.object! (miniAfterDraw.player me).library[0]!) with chosenX := some 0 }

private def gX0 : Game := miniAfterDraw.putTriggeredAbilityOnStack me xZeroSrc upToAb "enters" (eventCause := some testCause)

private def xOneSrc : GameObject := { xZeroSrc with chosenX := some 1 }

private def gX1 : Game := miniAfterDraw.putTriggeredAbilityOnStack me xOneSrc upToAb "enters" (eventCause := some testCause)

private def gX1Declined : Game := mustApply gX1 me .decline

-- 5c. `stepHydeChoose` Mode 1 removes a non-`+1/+1` counter (`.shield`) from a creature and draws 1 card!
private def gHy0 : Game := addPermanent miniAfterDraw bear me me

private def hyBear := (gHy0.battlefield.filter (·.name == bear.name))[0]!.id

private def gHy1 : Game := gHy0.recordPutCounters hyBear .shield 1 (some me) (cause := some testCause)

private def gHyPrompt : Game :=
  gHy1.applyTriggeredAbility me (.onStep Effect.stepHydeChoose) (some hyBear) #[Target.permanent hyBear]

private def gHyDone : Game := mustApply gHyPrompt me (.chooseMode 1)

-- 5d. CR 800.4i departed-opponent `condOpponentDealtNoncombatDamageLastTurn` & `.gainLifePlusOnes` `sourceId` protection!
private def g3Nc0 : Game := mkThreePlayer19 44

private def g3Nc1 : Game := g3Nc0.dealDamageToPlayer ⟨1⟩ 2 (cause := some testCause)

private def g3Nc2 : Game := (g3Nc1.concede ⟨1⟩).startNextTurnAndBegin

#guard
  let perTriggerBatchOk : Bool :=
    gTbOrderPrompt.pending == .chooseTriggerToStack me &&
    gTbAfterOrder.pending == .chooseTargets me &&
    gTbAfterOrder.stack.size == 1 &&
    gTbAfterOrder.waitingTriggers.size == 1 &&
    gTbAfterOrder.waitingTriggers[0]!.ordered &&
    gTbAfterTarget.pending == .none &&
    gTbAfterTarget.stack.size == 2 &&
    gTbAfterTarget.waitingTriggers.isEmpty
  let preUnusedIdx := gTokU2.events.size
  let unusedModeRecorded := (gTokUModeChosen.events.extract preUnusedIdx gTokUModeChosen.events.size).any fun e =>
    match e.change with
    | .rules (.triggerQueue (.modeChosen sid 0 true)) => sid == tokU.id
    | _ => false
  let preX0Idx := miniAfterDraw.events.size
  let x0Announced := (gX0.events.extract preX0Idx gX0.events.size).any fun e =>
    match e.change with
    | .rules (.cast (.announced _ #[] _ _)) => true
    | _ => false
  let preDeclineIdx := gX1.events.size
  let x1DeclineAnnounced := (gX1Declined.events.extract preDeclineIdx gX1Declined.events.size).any fun e =>
    match e.change with
    | .rules (.cast (.announced _ #[] _ _)) => true
    | _ => false
  let handBeforeHy := (gHy1.player me).hand.size
  let hydeShieldOk : Bool :=
    (gHyDone.object! hyBear).status.shield == 0 &&
    (gHyDone.player me).hand.size == handBeforeHy + 1
  let depOppHeld := g3Nc2.evalTriggerCond ⟨0⟩ none none TriggeredAbility.condOpponentDealtNoncombatDamageLastTurn
  mustHold "5a.perTriggerBatchOk" perTriggerBatchOk &&
  mustHold "5b.modesAndAnnouncedOk" unusedModeRecorded &&
  mustHold "5b.modesAndAnnouncedOk" x0Announced &&
  mustHold "5b.modesAndAnnouncedOk" x1DeclineAnnounced &&
  mustHold "5c.hydeShieldOk" hydeShieldOk &&
  mustHold "5d.depOppAndProtOk" depOppHeld

#guard
  let proWhiteBear : CardDef := { bear with name := "Phase19 ProWhite Bear", keywords := #[.protection (.color (.literal .white))] }
  let whiteWatcher : CardDef := {
    bear with
    name := "Phase19 White Watcher"
    manaCost := ManaCost.ofColor .white
    triggeredAbilities := #[TriggeredAbility.mkTrigger (.gainLife .you) Effect.resourceGainLifePlusOnes]
  }
  let gPwProt0 : Game := addPermanent (addPermanent miniAfterDraw proWhiteBear me me) whiteWatcher me me
  let pwBearId := (gPwProt0.battlefield.filter (·.name == "Phase19 ProWhite Bear"))[0]!.id
  let wSrc := gPwProt0.battlefield.filter (·.name == "Phase19 White Watcher") |>.getD 0 default
  let protTargetingOk : Bool :=
    !(gPwProt0.legalTriggerTargets me wSrc.printed.triggeredAbilities[0]! (some wSrc.id)).contains (Target.permanent pwBearId)
  mustHold "5d.depOppAndProtOk" protTargetingOk &&
  mustHold "5.replay" ([gTbOrderPrompt, gTbAfterOrder, gTbAfterTarget, gTokUModeChosen, gX0, gX1Declined, gHyDone, g3Nc2].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G33

-- 6. CR 707.10c / 800.4d copy-retarget guards & CR 608.2b multi-target / shared-constraint legality.
#guard
  -- 6a. `execStack` `.copyStackObject`: untargeted spell skips `.retargetStackObjects`; `lost` controller skips `.retargetStackObjects`;
  --     and a copy whose original target became hexproof may `.decline` to keep its illegal target (CR 707.10c)!
  let copyCastEff : Effect := { body := .stack (.copyStackObject .triggerSubject (.const 1) true) }
  let untargetedSorcery : CardDef := {
    name := "Phase19 Untargeted Draw"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let gCp0 : Game := addPermanent (insertObject miniAfterDraw untargetedSorcery me (.hand me)) bear me me
  let cpSrc := (gCp0.battlefield.filter (·.name == bear.name))[0]!
  let uId := (gCp0.player me).hand.back!
  let (gCp1, uStackId) := gCp0.move uId .stack (some me) (verb := some .cast) (actor := some me) (cause := some testCause)
  let gCp1 : Game := gCp1.putStackEntry me uStackId
  let gCp1 : Game := gCp1.putTriggeredAbilityOnStack me cpSrc (.onEnterDraw 1) "cast"
    (cause := some (gCp1.object! uStackId)) (eventCause := some testCause)
  let gCp1 : Game := gCp1.changes #[.pushContinuationFrame {}, .resolvingAbility (some gCp1.stack.back!.objectId)]
  let gCpUntargeted : Game := gCp1.applyUnifiedAbility me copyCastEff #[]
  -- Targeted spell copied while original target gained hexproof: `.decline` keeps unchanged target!
  let gCpT0 : Game := addPermanent (addPermanent (insertObject miniAfterDraw lightningBolt me (.hand me)) bear opp19 opp19) hero me me
  let cpTSrc := (gCpT0.battlefield.filter (·.name == hero.name))[0]!
  let bHand := (gCpT0.player me).hand.back!
  let oppBear := (gCpT0.battlefield.filter (·.name == bear.name))[0]!.id
  let (gCpT1, bStackId) := gCpT0.move bHand .stack (some me) (verb := some .cast) (actor := some me) (cause := some testCause)
  let gCpT1 : Game :=
    gCpT1.change (.pushStack { objectId := bStackId, controller := me, targets := #[Target.permanent oppBear], targetsAnnounced := true })
  let gCpT1 : Game := gCpT1.createEffect (.keywordsUntilEot oppBear #[Keyword.hexproof]) (cause := some testCause)
  let gCpT2 : Game := gCpT1.putTriggeredAbilityOnStack me cpTSrc (.onEnterDraw 1) "cast"
    (cause := some (gCpT1.object! bStackId)) (eventCause := some testCause)
  let gCpT2 : Game := gCpT2.changes #[.pushContinuationFrame {}, .resolvingAbility (some gCpT2.stack.back!.objectId)]
  let gCpTPrompt : Game := gCpT2.applyUnifiedAbility me copyCastEff #[]
  let gCpTDeclined : Game := mustApply gCpTPrompt me .decline
  -- `lost` controller skips `.retargetStackObjects` (CR 800.4d):
  let gCpLost : Game :=
    (gCpT2.record (GameEvent.playerLost gCpT2.turnNumber me .conceded (cause := some testCause))).applyUnifiedAbility me copyCastEff #[]
  let copyGuardsOk : Bool :=
    gCpUntargeted.pending == Pending.none &&
    gCpUntargeted.stack.size == 3 &&
    (match gCpTPrompt.pending with | .resolutionChoice p (.retargetStackObjects ..) => p == me | _ => false) &&
    gCpTDeclined.pending == Pending.none &&
    gCpLost.pending == Pending.none

  -- 6b. CR 608.2b shared-constraint legality (`targetsAllIllegalForSpec` on `.twoNonlandsSharingType` &
  --     `.upToTwoCreaturesTotalMvAtMost 3`) + `putPalantirInfluence` player legality!
  let enchDef19 : CardDef := { name := "Phase19 Enchantment", manaCost := ManaCost.empty, types := #[.enchantment] }
  let gSh0 : Game := addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero me me) enchDef19 me me
  let shBear := (gSh0.battlefield.filter (·.name == bear.name))[0]!.id
  let shHero := (gSh0.battlefield.filter (·.name == hero.name))[0]!.id
  let shEnch := (gSh0.battlefield.filter (·.name == "Phase19 Enchantment"))[0]!.id
  let (gShOneLeft, _) := gSh0.move shHero (.graveyard me) none (cause := some testCause)
  let twoMvA : CardDef := creature "Phase19 2MV A" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let twoMvB : CardDef := creature "Phase19 2MV B" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let gMv0 : Game := addPermanent (addPermanent miniAfterDraw twoMvA opp19 opp19) twoMvB opp19 opp19
  let mvAId := (gMv0.battlefield.filter (·.name == "Phase19 2MV A"))[0]!.id
  let mvBId := (gMv0.battlefield.filter (·.name == "Phase19 2MV B"))[0]!.id
  let gPal0 : Game := (addPermanent miniAfterDraw { enchDef19 with name := "Phase19 Palantir" } me me).createEffect
    (.protectionFromEverything opp19) (cause := some testCause)
  let palId := (gPal0.battlefield.filter (·.name == "Phase19 Palantir"))[0]!.id
  let (gPalRefused, palRes) := gPal0.putPalantirInfluence palId (some opp19)
  let sharedLegalityOk : Bool :=
    !gSh0.targetsAllIllegalForSpec me .twoNonlandsSharingType #[Target.permanent shBear, Target.permanent shHero] &&
    gSh0.targetsAllIllegalForSpec me .twoNonlandsSharingType #[Target.permanent shBear, Target.permanent shEnch] &&
    !gShOneLeft.targetsAllIllegalForSpec me .twoNonlandsSharingType #[Target.permanent shBear, Target.permanent shHero] &&
    gMv0.targetsAllIllegalForSpec me (.upToTwoCreaturesTotalMvAtMost 3) #[Target.permanent mvAId, Target.permanent mvBId] &&
    !gMv0.targetsAllIllegalForSpec me (.upToTwoCreaturesTotalMvAtMost 4) #[Target.permanent mvAId, Target.permanent mvBId] &&
    palRes.isNone

  mustHold "6a.copyGuardsOk" copyGuardsOk &&
  mustHold "6b.sharedLegalityOk" sharedLegalityOk &&
  mustHold "6.replay" ([gCpUntargeted, gCpTPrompt, gCpTDeclined, gCpLost, gShOneLeft, gPalRefused].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 7. CR 704.5e off-stack copy zone moves, CR 303.4f–g non-cast Aura `putOntoBattlefield`, & batched `Pumps`.
#guard
  -- 7a. CR 704.5e / 707.10f / 707.12:
  --     (i) permanent spell copy resolving onto `.battlefield` becomes a token (`isToken == true`) and survives `checkSBA`;
  --     (ii) countered spell copy moved again (`.graveyard` -> `.hand`) before `checkSBA` keeps `isCopy == true` and ceases to exist in `checkSBA`!
  let gSc0 : Game := insertObject miniAfterDraw bear me (.hand me)
  let bCardId := (gSc0.player me).hand.back!
  let gScCast : Game := mustApply gSc0 me (.cast bCardId)
  let origSpellObj := gScCast.object! gScCast.stack.back!.objectId
  let (gScCopied, _) := gScCast.copyStackSpellWithId origSpellObj me
  let gScPermResolved : Game := (gScCopied.resolveTop).checkSBA
  -- Countered copy moved `.stack` -> `.graveyard` -> `.hand` before SBAs:
  let (gScCopied2, gyCopyOpt) := gScCast.copyStackSpellWithId origSpellObj me
  let gyCopyId := gyCopyOpt.getD ⟨0⟩
  let (gCopyGy, gyArrId) := gScCopied2.move gyCopyId (.graveyard me) none (cause := some testCause)
  let (gCopyHand, handArrId) := gCopyGy.move gyArrId (.hand me) none (cause := some testCause)
  let gCopySba : Game := gCopyHand.checkSBA
  let offStackCopyOk : Bool :=
    gyCopyOpt.isSome &&
    (gScPermResolved.permanentsOf me).any (fun o => o.name == bear.name && o.printed.isToken) &&
    (gCopyGy.object! gyArrId).isCopy &&
    (gCopyHand.object! handArrId).isCopy &&
    (gCopySba.findObject? handArrId).isNone &&
    !(gCopySba.player me).hand.contains handArrId

  -- 7b. CR 303.4f–g single-card non-cast Aura `putOntoBattlefield`:
  --     0 hosts -> stays in graveyard; 1 hexproof opponent host -> attaches without targeting; 2 hosts -> prompts `.asEntersAttachAura`!
  let testAura19 : CardDef := aura "Phase19 Aura" (ManaCost.ofColor .green) "Enchant creature"
  let hexBear19 : CardDef := { bear with name := "Phase19 Hex Host", keywords := #[Keyword.hexproof] }
  let gAuZero0 : Game := insertObject miniAfterDraw testAura19 me (.graveyard me)
  let auZeroId := (gAuZero0.player me).graveyard.back!
  let (gAuZeroDone, _) := gAuZero0.putOntoBattlefield auZeroId me (cause := some testCause)
  let gAuOne0 : Game := addPermanent (insertObject miniAfterDraw testAura19 me (.graveyard me)) hexBear19 opp19 opp19
  let auOneId := (gAuOne0.player me).graveyard.back!
  let hexHostId := (gAuOne0.battlefield.filter (·.name == "Phase19 Hex Host"))[0]!.id
  let (gAuOneDone, auEnteredId) := gAuOne0.putOntoBattlefield auOneId me (cause := some testCause)
  let gAuTwo0 : Game := addPermanent (insertObject gAuOne0 testAura19 me (.graveyard me)) bear me me
  let myHostId := (gAuTwo0.battlefield.filter (·.name == bear.name))[0]!.id
  let auTwoCardId := (gAuTwo0.player me).graveyard.back!
  let (gAuTwoPrompt, _) := gAuTwo0.putOntoBattlefield auTwoCardId me (cause := some testCause)
  let gAuTwoDone : Game :=
    match gAuTwoPrompt.pending with
    | .chooseReplacement _ cs =>
      let pick := cs.find? (fun r => r.kind == .asEntersAttachAura myHostId) |>.getD cs[0]!
      mustApply gAuTwoPrompt me (.chooseReplacement pick)
    | _ => gAuTwoPrompt
  let singleAuraPutOk : Bool :=
    (gAuZeroDone.object! auZeroId).zone == .graveyard me &&
    (gAuOneDone.object! auEnteredId).isOnBattlefield &&
    (gAuOneDone.object! auEnteredId).attachedTo == some hexHostId &&
    (match gAuTwoPrompt.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gAuTwoDone.pending == .none &&
    gAuTwoDone.battlefield.any (fun o => o.name == "Phase19 Aura" && o.attachedTo == some myHostId)

  -- 7c. Batched `Pumps.pumpPermanent` (`trample := true`) & `Pumps.grantUntilEotKeywords` share one `BatchId`!
  let gPm0 : Game := addPermanent miniAfterDraw bear me me
  let pmBear := (gPm0.battlefield.filter (·.name == bear.name))[0]!.id
  let prePmIdx := gPm0.events.size
  let gPm1 : Game := gPm0.pumpPermanent (gPm0.object! pmBear) 2 2 (trample := true)
  let pmBatches := (gPm1.events.extract prePmIdx gPm1.events.size).filterMap fun e =>
    match e.change with
    | .rules (.continuousEffect (.created ..)) => some e.batch
    | _ => none
  let preKwIdx := gPm1.events.size
  let gPm2 : Game := gPm1.grantUntilEotKeywords (gPm1.object! pmBear) [Keyword.flying, Keyword.vigilance]
  let kwBatches := (gPm2.events.extract preKwIdx gPm2.events.size).filterMap fun e =>
    match e.change with
    | .rules (.continuousEffect (.created ..)) => some e.batch
    | _ => none
  let batchedPumpsOk : Bool :=
    pmBatches.size == 2 && pmBatches[0]!.isSome && pmBatches[0]! == pmBatches[1]! &&
    kwBatches.size == 2 && kwBatches[0]!.isSome && kwBatches[0]! == kwBatches[1]!

  mustHold "7a.offStackCopyOk" offStackCopyOk &&
  mustHold "7b.singleAuraPutOk" singleAuraPutOk &&
  mustHold "7c.batchedPumpsOk" batchedPumpsOk &&
  mustHold "7.replay" ([gScPermResolved, gCopyGy, gCopyHand, gCopySba, gAuZeroDone, gAuOneDone, gAuTwoPrompt, gAuTwoDone, gPm1, gPm2].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 8. CR 701.15b goad & `leftoverFlyingRestriction`, CR 508.8 combat step-skip fidelity,
--    CR 810 Two-Headed Giant Hexproof/Ward, CR 724.1 `playerControl` window/expiry, & `hasActiveEffect` `durationActive`.
namespace Part3G36

-- 8a. CR 701.15b goad non-goader player attacks & `leftoverFlyingRestriction`:
--     in a 3-player game (`⟨0⟩` active, `⟨1⟩` goader with planeswalker `pw1`, `⟨2⟩` other opponent),
--     a creature goaded by `⟨1⟩` MUST attack `⟨2⟩` (attacking `pw1` or `⟨1⟩` is illegal while attacking `⟨2⟩` is legal)!
private def pwGoadDef : CardDef := {
  name := "Phase19 Goader PW"
  manaCost := ManaCost.empty
  supertypes := #[.legendary]
  types := #[.planeswalker]
  subtypes := #[.jace]
  loyalty := some 3
}

private def gGd0__s1 : Game := addPermanent (addPermanent (mkThreePlayer19 45) { bear with keywords := #[Keyword.haste] } ⟨0⟩ ⟨0⟩) pwGoadDef ⟨1⟩ ⟨1⟩

private def gdAtk := (gGd0__s1.battlefield.filter (·.name == bear.name))[0]!.id

private def gdPw := (gGd0__s1.battlefield.filter (·.name == "Phase19 Goader PW"))[0]!.id

private def gGd0 : Game :=
  (gGd0__s1.recordPutCounters gdPw .loyalty 3 (some ⟨1⟩) (cause := some testCause)).record
    (GameEvent.designation gGd0__s1.turnNumber (gGd0__s1.snapshot (gGd0__s1.object! gdAtk)) (.goaded ⟨1⟩ true) true (cause := testCause))

private def gGd1__s5 : Game := gGd0.beginStep .beginningOfCombat

private def gGd1 : Game := mustApply (mustApply (mustApply gGd1__s5 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass

private def gGdAttackP2 : Game := mustApply gGd1 ⟨0⟩ (.declareAttackers #[gdAtk] (some ⟨2⟩) #[] #[none])

-- `leftoverFlyingRestriction`: flying `.attacksEachCombatIfAble` creature is NOT forced to attack `opp` who has `.flyingCantAttackYouOrBlockYours`,
-- unless `opp` controls a planeswalker (or when `opp` controls no planeswalker, `declareAttackers #[]` succeeds)!
private def moatLikeDef : CardDef := {
  name := "Phase19 AntiFlyer"
  manaCost := ManaCost.empty
  types := #[.enchantment]
  staticAbilities := #[.flyingCantAttackYouOrBlockYours]
}

private def mustFlyerDef : CardDef := {
  bear with
  name := "Phase19 Must Flyer"
  keywords := #[Keyword.flying, Keyword.haste]
  staticAbilities := #[.attacksEachCombatIfAble]
}

private def gFl0 : Game := addPermanent (addPermanent miniAfterDraw mustFlyerDef me me) moatLikeDef opp19 opp19

private def gFl1 : Game := mustApply (mustApply (gFl0.beginStep .beginningOfCombat) me .pass) opp19 .pass

private def gFlNoAtk : Game := mustApply gFl1 me (.declareAttackers #[] none #[] #[])

-- 8b. CR 508.8 / 509.1 / 510.1 combat step-skip fidelity:
--     0 attackers declared skips to `.endOfCombat`, whereas 1 attacker declared then exiled during `.declareAttackers`
--     priority still enters `.declareBlockers` and `.combatDamage` (with NO empty `CombatEvent.damageAssigned`)!
private def gSkZero : Game := mustApply (mustApply gFlNoAtk me .pass) opp19 .pass

private def gSk0 : Game := addPermanent miniAfterDraw { bear with keywords := #[Keyword.haste] } me me

private def skAtk := (gSk0.battlefield.filter (·.name == bear.name))[0]!.id

private def gSk1 : Game := mustApply (mustApply (gSk0.beginStep .beginningOfCombat) me .pass) opp19 .pass

private def gSk2 : Game := mustApply gSk1 me (.declareAttackers #[skAtk] none #[] #[])

private def _h21 := gSk2.move skAtk .exile none (cause := some testCause)
private def gSk3 := _h21.1

private def gSkBlk : Game := mustApply (mustApply gSk3 me .pass) opp19 .pass

private def gSkDmg : Game := mustApply (mustApply gSkBlk me .pass) opp19 .pass

-- 8c. CR 810 Two-Headed Giant Hexproof / Ward teammate vs opponent checks!
private def wardBear19 : CardDef := { bear with name := "Phase19 Ward Bear", keywords := #[.ward (CostSpec.ofGeneric 2)] }

private def hexBear2hg : CardDef := { bear with name := "Phase19 2HG Hex", keywords := #[Keyword.hexproof] }

private def freePing19 : CardDef := { lightningBolt with name := "Phase19 Free Ping", manaCost := ManaCost.empty }

private def g2h0 : Game := addPermanent (addPermanent mkTwoHeadedGiant19 wardBear19 ⟨1⟩ ⟨1⟩) hexBear2hg ⟨2⟩ ⟨2⟩

private def wbId := (g2h0.battlefield.filter (·.name == "Phase19 Ward Bear"))[0]!.id

private def g2hBoltMate0 : Game := insertObject g2h0 freePing19 ⟨0⟩ (.hand ⟨0⟩)

private def bMateCard := (g2hBoltMate0.player ⟨0⟩).hand.back!

private def g2hMateCast : Game := mustApply (mustApply g2hBoltMate0 ⟨0⟩ (.cast bMateCard)) ⟨0⟩ (.target (Target.permanent wbId))

private def g2hBoltOpp0 : Game := (insertObject g2h0 freePing19 ⟨2⟩ (.hand ⟨2⟩)).change (.priority ⟨2⟩)

private def bOppCard := (g2hBoltOpp0.player ⟨2⟩).hand.back!

private def g2hOppCast : Game := mustApply (mustApply g2hBoltOpp0 ⟨2⟩ (.cast bOppCard)) ⟨2⟩ (.target (Target.permanent wbId))

#guard
  let attackPwRejected := !(gGd1.apply ⟨0⟩ (.declareAttackers #[gdAtk] (some ⟨1⟩) #[] #[some gdPw])).isOk
  let attackGoaderRejected := !(gGd1.apply ⟨0⟩ (.declareAttackers #[gdAtk] (some ⟨1⟩) #[] #[none])).isOk
  let goadAndFlyerOk : Bool :=
    attackPwRejected && attackGoaderRejected &&
    (gGdAttackP2.object! gdAtk).status.attackingTarget == some (.player ⟨2⟩) &&
    gFlNoAtk.pending == .none
  let preDmgStepIdx := gSkBlk.events.size
  let hadEmptyDmgAssigned := (gSkDmg.events.extract preDmgStepIdx gSkDmg.events.size).any fun e =>
    match e.change with
    | .rules (.combat (.damageAssigned ..)) => true
    | _ => false
  let combatSkipFidelityOk : Bool :=
    gSkZero.step == .endOfCombat &&
    gSkBlk.step == .declareBlockers &&
    gSkBlk.pending == .none &&
    gSkDmg.step == .combatDamage &&
    gSkDmg.pending == .none &&
    !hadEmptyDmgAssigned
  let hbId := (g2h0.battlefield.filter (·.name == "Phase19 2HG Hex"))[0]!.id
  let twoHeadedHexWardOk : Bool :=
    !g2h0.canBeTargetedBy ⟨0⟩ (g2h0.object! hbId) &&
    !g2h0.canBeTargetedBy ⟨1⟩ (g2h0.object! hbId) &&
    g2h0.canBeTargetedBy ⟨3⟩ (g2h0.object! hbId) &&
    g2hMateCast.pending == .none &&
    g2hMateCast.stack.size == 1 &&
    g2hOppCast.pending == .none &&
    g2hOppCast.stack.size == 2
  mustHold "8a.goadAndFlyerOk" goadAndFlyerOk &&
  mustHold "8b.combatSkipFidelityOk" combatSkipFidelityOk &&
  mustHold "8c.twoHeadedHexWardOk" twoHeadedHexWardOk

#guard
  -- 8d. CR 724.1 `playerControl` (`onNextTurn == true` vs `false`) & `Core.hasActiveEffect` `durationActive`!
  let gPcNext0 : Game := miniAfterDraw.createEffect (.playerControl me opp19 true) (cause := some testCause)
  let gPcNextOpp : Game := gPcNext0.startNextTurnAndBegin
  let gPcNextAfter : Game := gPcNextOpp.startNextTurnAndBegin
  let gPcNow0 : Game := miniAfterDraw.createEffect (.playerControl me opp19 false) (cause := some testCause)
  let gPcNowEot : Game := gPcNow0.clearEOT
  let gHa0 : Game := addPermanent miniAfterDraw bear me me
  let haSrc := (gHa0.battlefield.filter (·.name == bear.name))[0]!.id
  let addLandSpec : ContinuousEffectSpec := .playerRule me (.additionalLands 1) (.whileSourceOnBattlefield haSrc)
  let gHa1 : Game := gHa0.createEffect addLandSpec (cause := some testCause)
  let gHaPhased : Game := gHa1.record (GameEvent.phasedOut gHa1.turnNumber (gHa1.snapshot (gHa1.object! haSrc)) false (cause := testCause))
  let gHaPhasedIn : Game := gHaPhased.record (GameEvent.phasedIn gHaPhased.turnNumber (gHaPhased.snapshot (gHaPhased.object! haSrc)) (cause := testCause))
  let ctrlAndDurationActiveOk : Bool :=
    !gPcNext0.controlsPlayer me opp19 &&
    !gPcNext0.controlOnNextTakenTurn.isEmpty &&
    gPcNextOpp.controlsPlayer me opp19 &&
    !gPcNextAfter.controlsPlayer me opp19 &&
    gPcNextAfter.controlOnNextTakenTurn.isEmpty &&
    gPcNow0.controlsPlayer me opp19 &&
    !gPcNowEot.controlsPlayer me opp19 &&
    gHa1.hasActiveEffect addLandSpec &&
    !gHaPhased.hasActiveEffect addLandSpec &&
    gHaPhasedIn.hasActiveEffect addLandSpec
  mustHold "8d.ctrlAndDurationActiveOk" ctrlAndDurationActiveOk &&
  mustHold "8.replay" ([gGdAttackP2, gFlNoAtk, gSkZero, gSkBlk, gSkDmg, g2hMateCast, g2hOppCast, gPcNext0, gPcNextOpp, gPcNextAfter, gPcNow0, gPcNowEot, gHa1, gHaPhased, gHaPhasedIn].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G36

end Phase19EventAlignment

end Mtg.Engine.EventTests.Shard3
end

-- Consolidated from Part28c.lean
section
-- Merged from Part28g.lean
namespace Mtg.Engine.EventTests.Shard1_1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 14 Regressions (Defects #15 & #16): Guarded Hand-Move Fast Paths, APNAP Multi-Player Filtered/Range Discards, Unified `(minTotal, maxTotal)` Trigger Bounds (`altCountIf?` & Constant Ranges), Continuation-Preserving CR 119.4 `.optional` `[.payLife]` & Hero Top-Exile, Scoped `.unlessPays`, & Source-Attributed Intervening-If Logs -/
section Phase14Regressions

namespace Part28bG3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g0 := emptyHand (emptyHand miniAfterDraw p0) p1

private def crA : CardDef := { bear with name := "P14 Bear A" }

private def crB : CardDef := { bear with name := "P14 Bear B" }

private def crC : CardDef := { bear with name := "P14 Bear C" }

private def landA : CardDef := { forest with name := "P14 Forest A" }

private def heroCard : CardDef := creature "P14 Hero Card" (ManaCost.ofGeneric 2) #[.hero] 2 2

private def gBot0 :=
  insertObject (insertObject (insertObject g0 landA p0 (.hand p0)) crA p0 (.hand p0)) crB p0 (.hand p0)

private def bLand := (gBot0.player p0).hand[0]!

private def bCrA := (gBot0.player p0).hand[1]!

private def bCrB := (gBot0.player p0).hand[2]!

-- 3. Multi-player APNAP filtered and range discards (simultaneous batch discard).
private def g3Base := (emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2).startNextTurnAndBegin

private def g3Ap1 := emptyHand (emptyHand (emptyHand g3Base p0) p1) p2

-- 5. Interactive CR 119.4 exact-life `.optional` `[.payLife]` (Niv-Mizzet, `onNo` + trailing `.seq`,
--    Kingpin with trailing `.seq`) & continuation-preserving Daredevil / custom Hero / Villain top-exile.
private def gExactLife2 := g0.loseLife p0 18 (cause := some testCause)

#guard
  let artA : CardDef := { name := "P14 Relic A", types := #[.artifact], manaCost := ManaCost.ofGeneric 2 }
  -- 1. Filtered, empty, range, and shuffle hand-to-bottom moves (no vacuous `Pending.putOnBottom`).
  let gEmptyBot0 := insertObject (insertObject g0 landA p0 (.hand p0)) artA p0 (.hand p0)
  let filtBotEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) (.library .owner .bottom) .put
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let gEmptyBot := gEmptyBot0.applyEffect p0 filtBotEff #[]
  let emptyBotOk :=
    gEmptyBot.pending == .none && (gEmptyBot.player p0).hand.size == 2
  let gFiltBotP := gBot0.applyEffect p0 filtBotEff #[]
  let filtBotRejectLand := !(gFiltBotP.apply p0 (.choosePermanents #[bLand])).isOk
  let gFiltBotDone := mustApply gFiltBotP p0 (.choosePermanents #[bCrB])
  let filtBotOk :=
    (match gFiltBotP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[bCrA, bCrB] && spec.policy == .range 1 1 false
     | _ => false) &&
    filtBotRejectLand &&
    gFiltBotDone.pending == .none &&
    (gFiltBotDone.player p0).library[0]?.any (fun lid => (gFiltBotDone.object! lid).name == crB.name) &&
    (gFiltBotDone.findObject? bLand).any (·.zone == .hand p0)
  mustHold "p14_handToBottom" emptyBotOk &&
  mustHold "p14.replay" (replayOk #[gEmptyBot]) &&
  mustHold "p14_handToBottom" filtBotOk &&
  mustHold "p14.replay" (replayOk #[gFiltBotDone])

#guard
  let rangeBotEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) (.library .owner .bottom) .put
      { choice? := some { chooser := .controller, count := .upTo (.const 2) } }
  }
  let gRangeBotP := gBot0.applyEffect p0 rangeBotEff #[]
  let gRangeBotDecl := mustApply gRangeBotP p0 .decline
  let gRangeBotTwo := mustApply gRangeBotP p0 (.choosePermanents #[bLand, bCrA])
  let rangeBotOk :=
    (match gRangeBotP.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.policy == .range 0 2 true
     | _ => false) &&
    gRangeBotDecl.pending == .none && (gRangeBotDecl.player p0).hand.size == 3 &&
    gRangeBotTwo.pending == .none && (gRangeBotTwo.player p0).hand.size == 1 &&
    (gRangeBotTwo.player p0).library.size == (gBot0.player p0).library.size + 2
  let shufBotEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) (.library .owner .bottom) .put
      { choice? := some { chooser := .controller, count := .exact (.const 1) }, shuffleAfter := true }
  }
  let gShufBotP := gBot0.applyEffect p0 shufBotEff #[]
  let gShufBotDone := mustApply gShufBotP p0 (.choosePermanents #[bCrA])
  let shufBotOk :=
    (match gShufBotP.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.policy == .range 1 1 false
     | _ => false) &&
    gShufBotDone.pending == .none && (gShufBotDone.player p0).hand.size == 2 &&
    (gShufBotDone.player p0).library.size == (gBot0.player p0).library.size + 1
  let stdBotEff : Effect := {
    body := .moveZone (.inZones .yourHand .anyObject) (.library .owner .bottom) .put
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let gStdBotP := gBot0.applyEffect p0 stdBotEff #[]
  let stdBotOk := gStdBotP.pending == .putOnBottom p0 1
  mustHold "p14_handToBottom" rangeBotOk &&
  mustHold "p14.replay" (replayOk #[gRangeBotDecl]) &&
  mustHold "p14.replay" (replayOk #[gRangeBotTwo]) &&
  mustHold "p14_handToBottom" shufBotOk &&
  mustHold "p14.replay" (replayOk #[gShufBotDone]) &&
  mustHold "p14_handToBottom" stdBotOk &&
  mustHold "p14.replay" (replayOk #[gStdBotP])

#guard
  -- 2. Mandatory, non-controller, and tapped hand-creature-to-battlefield moves (plus standard optional parity).
  let mandHandCrEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) (.battlefield .controller) .put
      { choice? := some { chooser := .controller, count := .exact (.const 1) } }
  }
  let gMandCrP := gBot0.applyEffect p0 mandHandCrEff #[]
  let mandCrRejectDecl := !(gMandCrP.apply p0 .decline).isOk
  let gMandCrDone := mustApply gMandCrP p0 (.choosePermanents #[bCrA])
  let mandCrOk :=
    (match gMandCrP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[bCrA, bCrB] && spec.policy == .range 1 1 false
     | _ => false) &&
    mandCrRejectDecl &&
    gMandCrDone.pending == .none &&
    (gMandCrDone.permanentsOf p0).any (·.name == crA.name)
  let gOppCrHand0 :=
    insertObject (insertObject g0 crA p1 (.hand p1)) crB p1 (.hand p1)
  let ohCrA := (gOppCrHand0.player p1).hand[0]!
  let ohCrB := (gOppCrHand0.player p1).hand[1]!
  let nonCtrlCrEff : Effect := {
    targets := .opponent
    body := .moveZone (.inZones (.handOf (.target 0)) (.hasType .creature)) (.battlefield .controller) .put
      { choice? := some { chooser := .player (.target 0), count := .upTo (.const 1) } }
  }
  let gNonCtrlP := gOppCrHand0.applyEffect p0 nonCtrlCrEff #[.player p1]
  let gNonCtrlDone := mustApply gNonCtrlP p1 (.choosePermanents #[ohCrB])
  let nonCtrlCrOk :=
    (match gNonCtrlP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p1 && spec.candidates == #[ohCrA, ohCrB] && spec.policy == .range 0 1 true
     | _ => false) &&
    gNonCtrlDone.pending == .none &&
    (gNonCtrlDone.permanentsOf p0).any (·.name == crB.name) &&
    !(gNonCtrlDone.permanentsOf p1).any (·.name == crB.name)
  mustHold "p14_handCrToBf" mandCrOk &&
  mustHold "p14.replay" (replayOk #[gMandCrDone]) &&
  mustHold "p14_handCrToBf" nonCtrlCrOk &&
  mustHold "p14.replay" (replayOk #[gNonCtrlDone])

#guard
  let tappedHandCrEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) (.battlefield .controller) .put
      { choice? := some { chooser := .controller, count := .upTo (.const 1) }, tapped := true }
  }
  let gTappedCrP := gBot0.applyEffect p0 tappedHandCrEff #[]
  let gTappedCrDone := mustApply gTappedCrP p0 (.choosePermanents #[bCrA])
  let tappedCrOk :=
    (match gTappedCrP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[bCrA, bCrB] && spec.policy == .range 0 1 true
     | _ => false) &&
    gTappedCrDone.pending == .none &&
    (gTappedCrDone.permanentsOf p0).any (fun o => o.name == crA.name && o.status.tapped)
  let optHandCrEff : Effect := {
    body := .moveZone (.inZones .yourHand (.hasType .creature)) (.battlefield .controller) .put
      { choice? := some { chooser := .controller, count := .upTo (.const 1) } }
  }
  let gOptCrP := gBot0.applyEffect p0 optHandCrEff #[]
  let gOptCrDecl := mustApply gOptCrP p0 .decline
  let gOptCrDone := mustApply gOptCrP p0 (.choosePermanents #[bCrB])
  let optCrOk :=
    gOptCrDecl.pending == .none && (gOptCrDecl.player p0).hand.size == 3 &&
    gOptCrDone.pending == .none &&
    (gOptCrDone.permanentsOf p0).any (fun o => o.name == crB.name && !o.status.tapped)
  mustHold "p14_handCrToBf" tappedCrOk &&
  mustHold "p14.replay" (replayOk #[gTappedCrDone]) &&
  mustHold "p14_handCrToBf" optCrOk &&
  mustHold "p14.replay" (replayOk #[gOptCrDecl]) &&
  mustHold "p14.replay" (replayOk #[gOptCrDone])

#guard
  let crD : CardDef := { bear with name := "P14 Bear D" }
  -- Verify active player is `p1`, so APNAP order is `[p1, p2, p0]`.
  let gMpFilt0 :=
    insertObject (insertObject (insertObject
      (insertObject
        (insertObject (insertObject (insertObject g3Ap1 landA p1 (.hand p1)) crA p1 (.hand p1)) crB p1 (.hand p1))
        landA p2 (.hand p2))
      landA p0 (.hand p0)) crC p0 (.hand p0)) crD p0 (.hand p0)
  let mpP1Land := (gMpFilt0.player p1).hand[0]!
  let mpP1CrA := (gMpFilt0.player p1).hand[1]!
  let mpP1CrB := (gMpFilt0.player p1).hand[2]!
  let mpP0Land := (gMpFilt0.player p0).hand[0]!
  let mpP0CrC := (gMpFilt0.player p0).hand[1]!
  let mpP0CrD := (gMpFilt0.player p0).hand[2]!
  let mpFiltDiscEff : Effect := {
    body := .moveZone (.inZones (.handOf .eachPlayer) (.hasType .creature)) .graveyard .discard
      { choice? := some { chooser := .player .eachPlayer, count := .exact (.const 1) } }
  }
  let gMpFiltP1 := gMpFilt0.applyEffect p0 mpFiltDiscEff #[]
  let mpFiltP1RejectLand := !(gMpFiltP1.apply p1 (.discard mpP1Land)).isOk
  let gMpFiltP0 := mustApply gMpFiltP1 p1 (.discard mpP1CrB)
  let mpFiltP0RejectLand := !(gMpFiltP0.apply p0 (.discard mpP0Land)).isOk
  let gMpFiltDone := mustApply gMpFiltP0 p0 (.discard mpP0CrD)
  let mpFiltDiscOk :=
    g3Ap1.activePlayer == p1 &&
    (match gMpFiltP1.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p1 && spec.candidates == #[mpP1CrA, mpP1CrB] &&
       spec.policy == .range 1 1 false && spec.acceptDiscardAlias && spec.liveZone? == some .hand
     | _ => false) &&
    mpFiltP1RejectLand &&
    -- Simultaneous: `mpP1CrB` stays in `p1`'s hand while `p0` is prompted (`p2` skipped with 0 matching creatures).
    (match gMpFiltP0.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[mpP0CrC, mpP0CrD] &&
       spec.policy == .range 1 1 false && spec.acceptDiscardAlias
     | _ => false) &&
    (gMpFiltP0.findObject? mpP1CrB).any (·.zone == .hand p1) &&
    mpFiltP0RejectLand &&
    gMpFiltDone.pending == .none &&
    (gMpFiltDone.followMovedToZone? mpP1CrB (· == .graveyard p1)).isSome &&
    (gMpFiltDone.followMovedToZone? mpP0CrD (· == .graveyard p0)).isSome &&
    (gMpFiltDone.player p2).hand.size == 1
  mustHold "p14_multiPlayerDiscard" mpFiltDiscOk &&
  mustHold "p14.replay" (replayOk #[gMpFiltDone])

#guard
  let gMpRng0 :=
    insertObject (insertObject
      (insertObject (insertObject
        (insertObject (insertObject g3Ap1 landA p1 (.hand p1)) crA p1 (.hand p1))
        landA p2 (.hand p2)) crB p2 (.hand p2))
      landA p0 (.hand p0)) crC p0 (.hand p0)
  let mrP2CrB := (gMpRng0.player p2).hand[1]!
  let mrP0Land := (gMpRng0.player p0).hand[0]!
  let mrP0CrC := (gMpRng0.player p0).hand[1]!
  let mpRngDiscEff : Effect := {
    body := .moveZone (.inZones (.handOf .eachPlayer) .anyObject) .graveyard .discard
      { choice? := some { chooser := .player .eachPlayer, count := .upTo (.const 2) } }
  }
  let gMpRngP1 := gMpRng0.applyEffect p0 mpRngDiscEff #[]
  let gMpRngP2 := mustApply gMpRngP1 p1 .decline
  let gMpRngP0 := mustApply gMpRngP2 p2 (.discard mrP2CrB)
  let gMpRngDone := mustApply gMpRngP0 p0 (.choosePermanents #[mrP0Land, mrP0CrC])
  let mpRngDiscOk :=
    (match gMpRngP1.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p1 && spec.policy == .range 0 2 true
     | _ => false) &&
    (match gMpRngP2.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p2 && spec.policy == .range 0 2 true
     | _ => false) &&
    (match gMpRngP0.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p0 && spec.policy == .range 0 2 true
     | _ => false) &&
    (gMpRngP0.findObject? mrP2CrB).any (·.zone == .hand p2) &&
    gMpRngDone.pending == .none &&
    (gMpRngDone.player p1).hand.size == 2 &&
    (gMpRngDone.player p2).hand.size == 1 &&
    (gMpRngDone.followMovedToZone? mrP2CrB (· == .graveyard p2)).isSome &&
    (gMpRngDone.player p0).hand.isEmpty &&
    (gMpRngDone.followMovedToZone? mrP0Land (· == .graveyard p0)).isSome &&
    (gMpRngDone.followMovedToZone? mrP0CrC (· == .graveyard p0)).isSome
  mustHold "p14_multiPlayerDiscard" mpRngDiscOk &&
  mustHold "p14.replay" (replayOk #[gMpRngDone])

#guard
  -- 4a. Live `altCountIf?` trigger bounds (*Captain James T. Kirk*).
  let kirkAb := captainJamesTKirk.triggeredAbilities[0]!
  let gKirkFull0 := insertObject (addPermanent g0 captainJamesTKirk p0 p0) landA p0 (.hand p0)
  let kirkFullSrc := (gKirkFull0.permanentsOf p0).find? (·.name == captainJamesTKirk.name) |>.get!
  let gKirkFullP := gKirkFull0.putTriggeredAbilityOnStack p0 kirkFullSrc kirkAb "enters" (eventCause := some testCause)
  let gKirkFullM1 := mustApply gKirkFullP p0 (.chooseMode 1)
  let gKirkFullRes := gKirkFullM1.resolveTop
  let kirkFullOk :=
    (match gKirkFullP.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 1 1 #[]) ..)) => who == p0
     | _ => false) &&
    gKirkFullM1.pending == .none &&
    (gKirkFullRes.permanentsOf p0).any (fun o => o.printed.isToken && o.name == "Officer")
  let gKirkEmpty0 := addPermanent g0 captainJamesTKirk p0 p0
  let kirkEmptySrc := (gKirkEmpty0.permanentsOf p0).find? (·.name == captainJamesTKirk.name) |>.get!
  let gKirkEmptyP := gKirkEmpty0.putTriggeredAbilityOnStack p0 kirkEmptySrc kirkAb "enters" (eventCause := some testCause)
  let kirkEmptyRejectDecl0 := !(gKirkEmptyP.apply p0 .decline).isOk
  let gKirkEmptyM2 := mustApply gKirkEmptyP p0 (.chooseMode 2)
  let gKirkEmptyDecl1 := mustApply gKirkEmptyM2 p0 .decline
  let gKirkEmptyAll3 := mustApply (mustApply gKirkEmptyM2 p0 (.chooseMode 1)) p0 (.chooseMode 0)
  let gKirkEmptyRes := gKirkEmptyAll3.resolveTop
  let kirkEmptyOk :=
    (match gKirkEmptyP.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 1 3 #[]) ..)) => who == p0
     | _ => false) &&
    kirkEmptyRejectDecl0 &&
    (match gKirkEmptyM2.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 1 3 #[2]) ..)) => who == p0
     | _ => false) &&
    gKirkEmptyDecl1.pending == .none &&
    gKirkEmptyAll3.pending == .none &&
    (gKirkEmptyRes.player p0).hand.size == 1 &&
    (gKirkEmptyRes.permanentsOf p0).any (fun o =>
      o.printed.isToken && o.name == "Officer" && gKirkEmptyRes.power o == 2 && gKirkEmptyRes.toughness o == 1) &&
    (gKirkEmptyRes.permanentsOf p0).any (fun o =>
      o.name == captainJamesTKirk.name && gKirkEmptyRes.power o == 3 && gKirkEmptyRes.toughness o == 2)
  mustHold "p14_modalTriggersKirk" (kirkFullOk && kirkEmptyOk) &&
  mustHold "p14.replay" (replayOk #[gKirkFullRes, gKirkEmptyDecl1, gKirkEmptyRes])

#guard
  -- 4b. Constant-range `0..2` trigger & up-to `.chosenX` / `.eventAmount` parity under unified `(0, cap)`.
  let upTo2Ab : TriggeredAbility := TriggeredAbility.mkModal .thisEnters #[
    { body := Instruction.gainLifeFixed 2 },
    { body := Instruction.drawFixed 1 }
  ] (minModes := .const 0) (maxModes := .const 2)
  let gRng02Src0 := addPermanent g0 crA p0 p0
  let rng02Src := (gRng02Src0.permanentsOf p0).find? (·.name == crA.name) |>.get!
  let gRng02P := gRng02Src0.putTriggeredAbilityOnStack p0 rng02Src upTo2Ab "enters" (eventCause := some testCause)
  let gRng02Decl0 := mustApply gRng02P p0 .decline
  let gRng02M0 := mustApply gRng02P p0 (.chooseMode 0)
  let gRng02Decl1 := mustApply gRng02M0 p0 .decline
  let gRng02Both := mustApply gRng02M0 p0 (.chooseMode 1)
  let gRng02Res := gRng02Both.resolveTop
  let rng02Ok :=
    (match gRng02P.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => who == p0
     | _ => false) &&
    gRng02Decl0.pending == .none &&
    (gRng02Decl0.stack.back?.any fun se => se.targetsAnnounced && (gRng02Decl0.chosenModesOf (gRng02Decl0.object! se.objectId)).isEmpty) &&
    (match gRng02M0.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[0]) ..)) => who == p0
     | _ => false) &&
    gRng02Decl1.pending == .none &&
    gRng02Both.pending == .none &&
    (gRng02Res.player p0).life == (gRng02Src0.player p0).life + 2 &&
    (gRng02Res.player p0).hand.size == 1
  let upToXAb := TriggeredAbility.mkTrigger .thisEnters Effect.enterChooseUpToXModes
  let x2Src := { rng02Src with chosenX := some 2 }
  let gUpToXP := gRng02Src0.putTriggeredAbilityOnStack p0 x2Src upToXAb "enters" (eventCause := some testCause)
  let gUpToXDecl := mustApply gUpToXP p0 .decline
  let gEvtAmtP := gRng02Src0.putReflexiveTrigger p0 (some rng02Src.id)
    { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
    (lastKnownPower := some 2)
  let gEvtAmtDecl := mustApply gEvtAmtP p0 .decline
  let ok :=
    rng02Ok &&
    (match gUpToXP.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => who == p0
     | _ => false) &&
    gUpToXDecl.pending == .none &&
    (match gEvtAmtP.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger _ 0 2 #[]) ..)) => who == p0
     | _ => false) &&
    gEvtAmtDecl.pending == .none
  mustHold "p14_modalTriggersRange02" ok &&
  mustHold "p14.replay" (replayOk #[gRng02Decl0, gRng02Decl1, gRng02Res, gUpToXDecl, gEvtAmtDecl])

#guard
  -- 4c. Constant-range `1..2` trigger + leave-revalidation.
  let oneOrBothAb : TriggeredAbility := TriggeredAbility.mkModal .thisEnters #[
    { body := Instruction.gainLifeFixed 2 },
    { targets := .ofDomain (.object .battlefield (.isToken true))
      body := Instruction.destroy (.target 0) }
  ] (minModes := .const 1) (maxModes := .const 2)
  let oneOrBothDef : CardDef := { crA with name := "P14 OneOrBoth", triggeredAbilities := #[oneOrBothAb] }
  let (g12Base, _) := (addPermanent miniThreePlayer oneOrBothDef p0 p0).createOneToken p1
    { bear with name := "P14 P1 Token", isToken := true } (cause := some testCause)
  let src12 := (g12Base.permanentsOf p0).find? (·.name == "P14 OneOrBoth") |>.get!
  let g12P := g12Base.putTriggeredAbilityOnStack p0 src12 oneOrBothAb "enters" (eventCause := some testCause)
  let obj12Id := g12P.stack.back!.objectId
  let rng12RejectDecl0 := !(g12P.apply p0 .decline).isOk
  let g12Picked0 := mustApply g12P p0 (.chooseMode 0)
  let g12FinAfterLeave := g12Picked0.concede p1
  let g12Picked1 := mustApply g12P p0 (.chooseMode 1)
  let g12ReopenAfterLeave := g12Picked1.concede p1
  let rng12ReopenRejectDecl := !(g12ReopenAfterLeave.apply p0 .decline).isOk
  let g12ReopenDone := mustApply g12ReopenAfterLeave p0 (.chooseMode 0)
  let rng12LeaveOk :=
    (match g12P.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger oid 1 2 #[]) ..)) => who == p0 && oid == obj12Id
     | _ => false) &&
    rng12RejectDecl0 &&
    g12FinAfterLeave.pending == .none &&
    (g12FinAfterLeave.stack.find? (·.objectId == obj12Id)).any (·.targetsAnnounced) &&
    g12FinAfterLeave.chosenModesOf (g12FinAfterLeave.object! obj12Id) == #[0] &&
    (match g12ReopenAfterLeave.pending with
     | .resolutionChoice who (.chooseOption (.mode (.stackTrigger oid 1 2 #[]) ..)) => who == p0 && oid == obj12Id
     | _ => false) &&
    rng12ReopenRejectDecl &&
    g12ReopenDone.pending == .none &&
    g12ReopenDone.chosenModesOf (g12ReopenDone.object! obj12Id) == #[0]
  mustHold "p14_modalTriggersRange12Leave" rng12LeaveOk &&
  mustHold "p14.replay" (replayOk #[g12FinAfterLeave, g12ReopenDone])

#guard
  let gNiv0 := addPermanent gExactLife2 nivMizzetGhostCounsel p0 p0
  let nivId := (gNiv0.permanentsOf p0).find? (·.name == nivMizzetGhostCounsel.name) |>.get!.id
  let nivAb := nivMizzetGhostCounsel.triggeredAbilities[0]!
  let gNivP := gNiv0.applyTriggeredAbility p0 nivAb (some nivId) #[] #[] (some 2)
  let gNivDecl := mustApply gNivP p0 .decline
  let gNivAcc := mustApply gNivP p0 .accept
  let gNivCantChange := (gNiv0.createEffect (.lifeCantChange p0) (cause := some testCause)).applyTriggeredAbility
    p0 nivAb (some nivId) #[] #[] (some 2)
  let nivExactLifeOk :=
    (match gNivP.pending with
     | .resolutionChoice who (.chooseBool _ (some { items := #[.payLife (.const 2)], .. }) ..) => who == p0
     | _ => false) &&
    gNivDecl.pending == .none && (gNivDecl.player p0).life == 2 && (gNivDecl.player p0).hand.isEmpty &&
    gNivAcc.pending == .none && (gNivAcc.player p0).life == 0 && (gNivAcc.player p0).hand.size == 2 &&
    gNivCantChange.pending == .none && (gNivCantChange.player p0).life == 2 && (gNivCantChange.player p0).hand.isEmpty
  mustHold "p14_nivExactLife" nivExactLifeOk &&
  mustHold "p14.replay" (replayOk #[gNivDecl]) &&
  mustHold "p14.replay" (replayOk #[gNivAcc]) &&
  mustHold "p14.replay" (replayOk #[gNivCantChange])

#guard
  let payLifeSeqEff : Effect := {
    body := .seq #[
      .optional .you (some { items := #[.payLife (.const 2)] }) (Instruction.drawFixed 1) (Instruction.gainLifeFixed 4),
      Instruction.gainLifeFixed 1
    ]
  }
  let gPlSeqP := gExactLife2.applyEffect p0 payLifeSeqEff #[]
  let gPlSeqAcc := mustApply gPlSeqP p0 .accept
  let gPlSeqDecl := mustApply gPlSeqP p0 .decline
  let gPlSeqUnpay := (g0.loseLife p0 19 (cause := some testCause)).applyEffect p0 payLifeSeqEff #[]
  let payLifeOnNoSeqOk :=
    gPlSeqAcc.pending == .none && (gPlSeqAcc.player p0).life == 1 && (gPlSeqAcc.player p0).hand.size == 1 &&
    gPlSeqDecl.pending == .none && (gPlSeqDecl.player p0).life == 7 && (gPlSeqDecl.player p0).hand.isEmpty &&
    gPlSeqUnpay.pending == .none && (gPlSeqUnpay.player p0).life == 6 && (gPlSeqUnpay.player p0).hand.isEmpty
  mustHold "p14_payLifeOnNoSeq" payLifeOnNoSeqOk &&
  mustHold "p14.replay" (replayOk #[gPlSeqAcc]) &&
  mustHold "p14.replay" (replayOk #[gPlSeqDecl]) &&
  mustHold "p14.replay" (replayOk #[gPlSeqUnpay])

#guard
  -- Continuation-preserving *The Kingpin of Crime* at exact 2 life with trailing `.seq` `gainLifeFixed 3`.
  let gKp0 := addPermanent gExactLife2 theKingpinOfCrime p0 p0
  let kpId := (gKp0.permanentsOf p0).find? (·.name == theKingpinOfCrime.name) |>.get!.id
  let kpSeqEff : Effect := {
    body := .seq #[theKingpinOfCrime.triggeredAbilities[0]!.effect.body, Instruction.gainLifeFixed 3]
  }
  let gKpP := gKp0.applyUnifiedAbility p0 kpSeqEff #[] (some kpId)
  let gKpAcc := mustApply gKpP p0 .accept
  let gKpDecl := mustApply gKpP p0 .decline
  let kingpinSeqOk :=
    (match gKpP.pending with | .resolutionChoice who (.chooseBool ..) => who == p0 | _ => false) &&
    gKpAcc.pending == .none && (gKpAcc.player p0).life == 3 &&
    gKpAcc.assignCombatDamageEqualToughness == some p0 &&
    gKpDecl.pending == .none && (gKpDecl.player p0).life == 5 &&
    gKpDecl.assignCombatDamageEqualToughness == none &&
    gKpDecl.log.any (fun s => mentions s "wasn't paid")
  mustHold "p14_kingpinSeq" kingpinSeqOk &&
  mustHold "p14.replay" (replayOk #[gKpAcc]) &&
  mustHold "p14.replay" (replayOk #[gKpDecl])

#guard
  -- Continuation-preserving *Daredevil* (both live parsed trigger and builder `youAttackingExileTopHeroPump`),
  -- custom non-Daredevil Hero top-exile, and non-Hero Villain top-exile.
  let gDd0 := insertObject (addPermanent g0 daredevilManWithoutFear p0 p0) heroCard p0 (.library p0)
  let ddId := (gDd0.permanentsOf p0).find? (·.name == daredevilManWithoutFear.name) |>.get!.id
  let ddParsedSeqEff : Effect := {
    body := .seq #[daredevilManWithoutFear.triggeredAbilities[0]!.effect.body, Instruction.gainLifeFixed 3]
  }
  let gDdParsedP := gDd0.applyUnifiedAbility p0 ddParsedSeqEff #[] (some ddId)
  let gDdParsedAcc := mustApply gDdParsedP p0 .accept
  let gDdParsedDecl := mustApply gDdParsedP p0 .decline
  let ddSeqEff : Effect := {
    body := .seq #[Effect.youAttackingExileTopHeroPump.body, Instruction.gainLifeFixed 3]
  }
  let gDdP := gDd0.applyUnifiedAbility p0 ddSeqEff #[] (some ddId)
  let gDdAcc := mustApply gDdP p0 .accept
  let gDdDecl := mustApply gDdP p0 .decline
  let daredevilSeqOk :=
    (match gDdParsedP.pending with | .resolutionChoice who (.chooseBool _ none 1 ..) => who == p0 | _ => false) &&
    gDdParsedAcc.pending == .none &&
    (gDdParsedAcc.player p0).life == (gDd0.player p0).life + 3 &&
    gDdParsedAcc.pumpOf (gDdParsedAcc.object! ddId) == (2, 1) &&
    (gDdParsedAcc.objects.find? (fun o => o.zone == .exile && o.name == heroCard.name)).any (gDdParsedAcc.mayPlayFromExile p0) &&
    gDdParsedDecl.pending == .none &&
    (gDdParsedDecl.player p0).life == (gDd0.player p0).life + 3 &&
    gDdParsedDecl.pumpOf (gDdParsedDecl.object! ddId) == (0, 0) &&
    (match gDdP.pending with | .resolutionChoice who (.chooseBool _ none 1 .accept ..) => who == p0 | _ => false) &&
    gDdAcc.pending == .none &&
    (gDdAcc.player p0).life == (gDd0.player p0).life + 3 &&
    gDdAcc.pumpOf (gDdAcc.object! ddId) == (2, 1) &&
    (gDdAcc.objects.find? (fun o => o.zone == .exile && o.name == heroCard.name)).any (gDdAcc.mayPlayFromExile p0) &&
    gDdDecl.pending == .none &&
    (gDdDecl.player p0).life == (gDd0.player p0).life + 3 &&
    gDdDecl.pumpOf (gDdDecl.object! ddId) == (0, 0) &&
    gDdDecl.log.any (fun s => mentions s "doesn't exile the top card")
  mustHold "p14_daredevilSeq" daredevilSeqOk &&
  mustHold "p14.replay" (replayOk #[gDdParsedAcc]) &&
  mustHold "p14.replay" (replayOk #[gDdParsedDecl]) &&
  mustHold "p14.replay" (replayOk #[gDdAcc]) &&
  mustHold "p14.replay" (replayOk #[gDdDecl])

#guard
  let villainCard : CardDef := creature "P14 Villain Card" (ManaCost.ofGeneric 2) #[.villain] 2 2
  let customHeroExileEff : Effect := {
    body := .seq #[
      .optional .you none
        (.bind ⟨0⟩
          (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile
            { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } })
          (.ifCond (.exists (.filter (.stepObjects ⟨0⟩) (.hasSubtype (.literal .hero))))
            (Instruction.pumpFixed .this 3 3)
            .noop))
        (Instruction.gainLifeFixed 2),
      Instruction.gainLifeFixed 1
    ]
  }
  let gCustHero0 := insertObject (addPermanent g0 crA p0 p0) heroCard p0 (.library p0)
  let custHeroSrc := (gCustHero0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let gCustHeroP := gCustHero0.applyUnifiedAbility p0 customHeroExileEff #[] (some custHeroSrc)
  let gCustHeroAcc := mustApply gCustHeroP p0 .accept
  let gCustHeroDecl := mustApply gCustHeroP p0 .decline
  let customHeroOk :=
    gCustHeroAcc.pending == .none &&
    gCustHeroAcc.pumpOf (gCustHeroAcc.object! custHeroSrc) == (3, 3) &&
    (gCustHeroAcc.player p0).life == (gCustHero0.player p0).life + 1 &&
    gCustHeroDecl.pending == .none &&
    (gCustHeroDecl.player p0).life == (gCustHero0.player p0).life + 3
  let villainExileEff : Effect := {
    body := .seq #[
      .optional .you none
        (.bind ⟨0⟩
          (.moveZone (.topOfLibrary .you (.const 1)) .exile .exile
            { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } })
          (.ifCond (.exists (.filter (.stepObjects ⟨0⟩) (.hasSubtype (.literal .villain))))
            (Instruction.pumpFixed .this 3 3)
            .noop))
        .noop,
      Instruction.gainLifeFixed 1
    ]
  }
  let gVil0 := insertObject (addPermanent g0 crA p0 p0) villainCard p0 (.library p0)
  let vilSrc := (gVil0.permanentsOf p0).find? (·.name == crA.name) |>.get!.id
  let gVilP := gVil0.applyUnifiedAbility p0 villainExileEff #[] (some vilSrc)
  let gVilAcc := mustApply gVilP p0 .accept
  let villainExileOk :=
    (match gVilP.pending with
     | .resolutionChoice who (.chooseBool _ none 1 _ _ _ guard) => who == p0 && guard.declineLog?.isNone
     | _ => false) &&
    gVilAcc.pending == .none &&
    gVilAcc.pumpOf (gVilAcc.object! vilSrc) == (3, 3) &&
    (gVilAcc.player p0).life == (gVil0.player p0).life + 1
  mustHold "p14_customHero" customHeroOk &&
  mustHold "p14.replay" (replayOk #[gCustHeroAcc]) &&
  mustHold "p14.replay" (replayOk #[gCustHeroDecl]) &&
  mustHold "p14_villainExile" villainExileOk &&
  mustHold "p14.replay" (replayOk #[gVilAcc])

#guard
  -- 6. Non-Jace `.unlessPays .activePlayer` (runs on active team, preserves `ctx.targets`, formats `{R}`),
  --    colored-cost `.unlessPays` (`{1}{U}`), and Jace parity without clobbering `ctx.targets`.
  let redCost : CostSpec := { items := #[.mana (ManaCost.ofColor .red)] }
  let nonJaceUnlessEff : Effect := {
    targets := .opponent
    body := .seq #[
      .unlessPays .activePlayer redCost (Instruction.drawFixed 1),
      Instruction.loseLifeFixed 2 (.target 0)
    ]
  }
  let gNj0 := g0.addMana p0 (.colored .red) 1 (cause := some testCause)
  let gNjP := gNj0.applyEffect p0 nonJaceUnlessEff #[.player p1]
  let gNjDecl := mustApply gNjP p0 .decline
  let gNjPay := mustApply gNjP p0 .accept
  let nonJaceUnlessOk :=
    gNj0.activePlayer == p0 &&
    (match gNjP.pending with
     | .resolutionChoice who (.chooseBool prompt ..) =>
       who == p0 && mentions prompt "{R}" && !mentions prompt "Jace" && !mentions prompt "{0}"
     | _ => false) &&
    gNjDecl.pending == .none && (gNjDecl.player p0).hand.size == 1 &&
    (gNjDecl.player p1).life == (gNj0.player p1).life - 2 &&
    gNjPay.pending == .none && (gNjPay.player p0).hand.isEmpty &&
    (gNjPay.player p1).life == (gNj0.player p1).life - 2
  let oneBlueCost : CostSpec := { items := #[.mana { symbols := #[.generic 1, .colored .blue] }] }
  let coloredUnlessEff : Effect := {
    targets := .opponent
    body := .unlessPays (.target 0) oneBlueCost (Instruction.drawFixed 1)
  }
  let gCol0 := (g0.addMana p1 .colorless 1 (cause := some testCause)).addMana p1 (.colored .blue) 1 (cause := some testCause)
  let gColP := gCol0.applyEffect p0 coloredUnlessEff #[.player p1]
  let gColPay := mustApply gColP p1 .accept
  let coloredUnlessOk :=
    (match gColP.pending with
     | .resolutionChoice who (.chooseBool prompt ..) =>
       who == p1 && mentions prompt "{1}{U}" && !mentions prompt "{0}"
     | _ => false) &&
    gColPay.pending == .none && (gColPay.player p0).hand.isEmpty
  mustHold "p14_unlessPays" nonJaceUnlessOk &&
  mustHold "p14.replay" (replayOk #[gNjDecl]) &&
  mustHold "p14.replay" (replayOk #[gNjPay]) &&
  mustHold "p14_unlessPays" coloredUnlessOk &&
  mustHold "p14.replay" (replayOk #[gColPay])

#guard
  let jaceAb := jaceMultiverseArchitect.triggeredAbilities[0]!
  let gJaceSame0 := addPermanent g0 jaceMultiverseArchitect p0 p0
  let jaceSameId := (gJaceSame0.permanentsOf p0).find? (·.name == jaceMultiverseArchitect.name) |>.get!.id
  let gJaceSameTurn := gJaceSame0.recordPutCounters jaceSameId .loyalty 4 (some p0) (cause := some testCause)
  let gJaceSkipped := gJaceSameTurn.applyTriggeredAbility p0 jaceAb (some jaceSameId)
  let gJaceOpp0 := addPermanent g0.startNextTurnAndBegin jaceMultiverseArchitect p0 p0
  let jaceOppId := (gJaceOpp0.permanentsOf p0).find? (·.name == jaceMultiverseArchitect.name) |>.get!.id
  let gJaceOppTurn0 := gJaceOpp0.recordPutCounters jaceOppId .loyalty 4 (some p0) (cause := some testCause)
  let jaceSeqEff : Effect := {
    targets := .opponent
    body := .seq #[jaceAb.effect.body, Instruction.loseLifeFixed 2 (.target 0)]
  }
  let gJaceP := gJaceOppTurn0.applyUnifiedAbility p0 jaceSeqEff #[.player p1] (some jaceOppId)
  let gJaceDecl := mustApply gJaceP p1 .decline
  let jaceParityOk :=
    gJaceSkipped.pending == .none &&
    !gJaceSkipped.cantAttackJace p0 (gJaceSkipped.object! jaceSameId) &&
    (match gJaceP.pending with
     | .resolutionChoice who (.chooseBool prompt ..) =>
       who == p1 && mentions prompt "{2}" && mentions prompt "Jace"
     | _ => false) &&
    gJaceDecl.pending == .none &&
    gJaceDecl.cantAttackJace p1 (gJaceDecl.object! jaceOppId) &&
    (gJaceDecl.player p1).life == (gJaceOppTurn0.player p1).life - 2
  mustHold "p14_unlessPays" jaceParityOk &&
  mustHold "p14.replay" (replayOk #[gJaceSkipped]) &&
  mustHold "p14.replay" (replayOk #[gJaceDecl])

#guard
  -- 7. Non-misattributed intervening-if failure logs.
  let falseCond : Condition := .cmp .ge (.playerMetric .life .you) (.const 100)
  let gIfBear0 := addPermanent g0 bear p0 p0
  let ifBearId := (gIfBear0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gIfIron0 := addPermanent g0 ironManMasterOfMachines p0 p0
  let ifIronId := (gIfIron0.permanentsOf p0).find? (·.name == ironManMasterOfMachines.name) |>.get!.id
  let gIfTorch0 := addPermanent g0 humanTorchJohnnyStorm p0 p0
  let ifTorchId := (gIfTorch0.permanentsOf p0).find? (·.name == humanTorchJohnnyStorm.name) |>.get!.id
  let gIfWhip0 := addPermanent g0 whiplashVengefulEngineer p0 p0
  let ifWhipId := (gIfWhip0.permanentsOf p0).find? (·.name == whiplashVengefulEngineer.name) |>.get!.id
  let unrelatedDrawAb : TriggeredAbility :=
    { TriggeredAbility.mkTrigger .thisEnters (Effect.draw 1) with interveningIf? := some falseCond }
  let unrelatedDmgAb : TriggeredAbility :=
    { TriggeredAbility.mkTrigger .thisEnters { targets := .player, body := Instruction.dealDamageFixed (.players (.target 0)) 1 } with
      interveningIf? := some falseCond }
  let gIfUnrelDraw := gIfBear0.applyTriggeredAbility p0 unrelatedDrawAb (some ifBearId)
  let gIfUnrelDmg := gIfBear0.applyTriggeredAbility p0 unrelatedDmgAb (some ifBearId) #[.player p1]
  let gIfIron := gIfIron0.applyTriggeredAbility p0 ironManMasterOfMachines.triggeredAbilities[0]! (some ifIronId)
  let gIfTorch := gIfTorch0.applyTriggeredAbility p0 humanTorchJohnnyStorm.triggeredAbilities[0]! (some ifTorchId) #[.player p1]
  let gIfWhip := gIfWhip0.applyTriggeredAbility p0 whiplashVengefulEngineer.triggeredAbilities[0]! (some ifWhipId)
  let interveningIfLogsOk :=
    gIfUnrelDraw.log.any (fun s => mentions s "Event Bear's ability has no effect") &&
    !gIfUnrelDraw.log.any (fun s => mentions s "Iron Man") &&
    gIfUnrelDmg.log.any (fun s => mentions s "Event Bear's ability has no effect") &&
    !gIfUnrelDmg.log.any (fun s => mentions s "Human Torch") &&
    gIfIron.log.any (fun s => mentions s "No artifact entered under your control this turn" && mentions s "Iron Man, Master of Machines") &&
    gIfTorch.log.any (fun s => mentions s "Human Torch, Johnny Storm's ability has no effect") &&
    gIfWhip.log.any (fun s => mentions s "Whiplash, Vengeful Engineer isn't equipped")
  mustHold "p14_interveningIfLogs" interveningIfLogsOk &&
  mustHold "p14.replay" (replayOk #[gIfUnrelDraw]) &&
  mustHold "p14.replay" (replayOk #[gIfUnrelDmg]) &&
  mustHold "p14.replay" (replayOk #[gIfIron]) &&
  mustHold "p14.replay" (replayOk #[gIfTorch]) &&
  mustHold "p14.replay" (replayOk #[gIfWhip])

end Part28bG3


end Phase14Regressions

/-!
## Phase 15 — Interactive Library Inspection / Hand Reveal & Residual Interpreter Shortcut Regressions

Verifies Defect #17 (interactive *Pattern Buffer Preservation*, *Satyr Wayfinder*, *Herald's Horn*,
mandatory *Hoshi Sato, Exolinguist*, *Hit It!*, *Branching Timeline* take-all parity, multiplayer
*Gift of Perfection*, interactive 2-player & 3-player *Fact or Fiction*, interactive `.reveal`
selection + bound discard on *Klaw, Sonic Subjugator* and filtered `.reveal`) and Defect #18
(`ctx`/`.bind`-preserving `isSacEachCreature` / `isNontokenSacEach` & multi-count/filtered
`.forEach` sacrifice, guarded `isSingleDiscardDraw`, `ctx`-preserving villain connive, and
source-attributed `.ifCond` logs), plus `replayOk` determinism.
-/
section Phase15Regressions

namespace Part28bG4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g0 := emptyHand miniAfterDraw p0

private def g3 := emptyHand miniThreePlayer p0

private def landA : CardDef := { name := "P15 Land A", types := #[.land], subtypes := #[.forest] }

private def landB : CardDef := { name := "P15 Land B", types := #[.land], subtypes := #[.island] }

private def crGreen : CardDef := {
  name := "P15 Green Bear", manaCost := ManaCost.ofColor .green,
  types := #[.creature], subtypes := #[.bear], power := some (.fixed 2), toughness := some (.fixed 2)
}

private def crRed : CardDef := {
  name := "P15 Red Ogre", manaCost := ManaCost.ofColor .red,
  types := #[.creature], subtypes := #[.ogre], power := some (.fixed 3), toughness := some (.fixed 3)
}

private def crVillain : CardDef := {
  name := "P15 Villain", manaCost := ManaCost.ofColor .black,
  types := #[.creature], subtypes := #[.villain], power := some (.fixed 2), toughness := some (.fixed 2)
}

private def instA : CardDef := { name := "P15 Instant A", manaCost := ManaCost.ofColor .red, types := #[.instant] }

private def instB : CardDef := { name := "P15 Instant B", manaCost := ManaCost.ofColor .blue, types := #[.instant] }

private def revealedIdsSince (g : Game) (startIdx : Nat) : Array ObjectId :=
  (g.events.extract startIdx g.events.size).foldl (fun acc e =>
    match e.change with
    | .rules (.player (.revealed _ ids)) => acc ++ ids
    | _ => acc) #[]

private def hasRevealEventSince (g : Game) (startIdx : Nat) : Bool :=
  !(revealedIdsSince g startIdx).isEmpty

#guard
  -- 1. Interactive *Pattern Buffer Preservation*: mandatory 1-of-2 pick, rejects decline,
  --    emits no `GameEvent.revealed`, sends the unchosen card to graveyard.
  let gPbp0 := insertObject (insertObject g0 landA p0 (.library p0)) landB p0 (.library p0)
  let pbpIdx := gPbp0.events.size
  let pbpTop1 := (gPbp0.player p0).library.back!
  let pbpTop2 := (gPbp0.player p0).library[(gPbp0.player p0).library.size - 2]!
  let gPbpP := gPbp0.applyEffect p0 patternBufferPreservation.spellEffect.get! #[]
  let pbpRejectsDecline := !(gPbpP.applyAction p0 .decline).isOk
  let gPbpDone := mustApply gPbpP p0 (.choosePermanents #[pbpTop2])
  let patternBufferOk :=
    (match gPbpP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 2 && spec.policy == .range 1 1 false
     | _ => false) &&
    pbpRejectsDecline &&
    !hasRevealEventSince gPbpP pbpIdx &&
    gPbpDone.pending == .none &&
    !hasRevealEventSince gPbpDone pbpIdx &&
    (gPbpDone.followMovedToZone? pbpTop2 (· == .hand p0)).isSome &&
    (gPbpDone.followMovedToZone? pbpTop1 (· == .graveyard p0)).isSome
  mustHold "p15_patternBuffer" patternBufferOk &&
  mustHold "p15.replay" (replayOk #[gPbpP]) &&
  mustHold "p15.replay" (replayOk #[gPbpDone])

#guard
  -- 2. Interactive *Satyr Wayfinder*: reveals top 4, prompts optional land pick,
  --    choosing land puts it to hand + rest to graveyard; declining puts all 4 to graveyard.
  let gSw0 :=
    insertObject (insertObject (insertObject (insertObject g0 instA p0 (.library p0)) landA p0 (.library p0))
      instB p0 (.library p0)) landB p0 (.library p0)
  let swIdx := gSw0.events.size
  let swGy0 := (gSw0.player p0).graveyard.size
  let gSwP := gSw0.applyTriggeredAbility p0 satyrWayfinder.triggeredAbilities[0]! none
  let swLands :=
    match gSwP.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let gSwTake := mustApply gSwP p0 (.choosePermanents #[swLands[0]!])
  let gSwDecl := mustApply gSwP p0 .decline
  let satyrWayfinderOk :=
    (match gSwP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 2 && spec.policy == .range 0 1 true
     | _ => false) &&
    hasRevealEventSince gSwP swIdx &&
    gSwTake.pending == .none &&
    (gSwTake.player p0).hand.size == 1 &&
    (gSwTake.followMovedToZone? swLands[0]! (· == .hand p0)).isSome &&
    (gSwTake.player p0).graveyard.size == swGy0 + 3 &&
    gSwDecl.pending == .none &&
    (gSwDecl.player p0).hand.isEmpty &&
    (gSwDecl.player p0).graveyard.size == swGy0 + 4
  mustHold "p15_satyrWayfinder" satyrWayfinderOk &&
  mustHold "p15.replay" (replayOk #[gSwTake]) &&
  mustHold "p15.replay" (replayOk #[gSwDecl])

#guard
  -- 3. Interactive *Herald's Horn*: matching top card prompts reveal+take vs decline;
  --    non-matching top card does not prompt.
  let gHhBase := insertObject g0 heraldsHorn p0 .battlefield (some p0) { chosenCreatureType := some .bear }
  let hhId := (gHhBase.permanentsOf p0).find? (·.name == heraldsHorn.name) |>.get!.id
  let hhAb := heraldsHorn.triggeredAbilities[0]!
  let gHhMatch0 := insertObject gHhBase crGreen p0 (.library p0)
  let hhMatchTop := (gHhMatch0.player p0).library.back!
  let hhMatchIdx := gHhMatch0.events.size
  let gHhMatchP := gHhMatch0.applyTriggeredAbility p0 hhAb (some hhId)
  let gHhMatchTake := mustApply gHhMatchP p0 (.choosePermanents #[hhMatchTop])
  let gHhMatchDecl := mustApply gHhMatchP p0 .decline
  let gHhMiss0 := insertObject gHhBase crRed p0 (.library p0)
  let hhMissTop := (gHhMiss0.player p0).library.back!
  let gHhMiss := gHhMiss0.applyTriggeredAbility p0 hhAb (some hhId)
  let heraldsHornOk :=
    (match gHhMatchP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[hhMatchTop] && spec.policy == .range 0 1 true
     | _ => false) &&
    !hasRevealEventSince gHhMatchP hhMatchIdx &&
    gHhMatchTake.pending == .none &&
    hasRevealEventSince gHhMatchTake hhMatchIdx &&
    (gHhMatchTake.followMovedToZone? hhMatchTop (· == .hand p0)).isSome &&
    gHhMatchDecl.pending == .none &&
    !hasRevealEventSince gHhMatchDecl hhMatchIdx &&
    (gHhMatchDecl.player p0).library.back? == some hhMatchTop &&
    gHhMiss.pending == .none &&
    (gHhMiss.player p0).library.back? == some hhMissTop
  mustHold "p15_heraldsHorn" heraldsHornOk &&
  mustHold "p15.replay" (replayOk #[gHhMatchTake]) &&
  mustHold "p15.replay" (replayOk #[gHhMatchDecl]) &&
  mustHold "p15.replay" (replayOk #[gHhMiss])

#guard
  -- 4. Mandatory *Hoshi Sato, Exolinguist*: rejects decline, emits no `GameEvent.revealed`.
  let gHoshi0 :=
    insertObject (insertObject (addPermanent g0 hoshiSatoExolinguist p0 p0) landA p0 (.library p0)) landB p0 (.library p0)
  let hoshiId := (gHoshi0.permanentsOf p0).find? (·.name == hoshiSatoExolinguist.name) |>.get!.id
  let hoshiIdx := gHoshi0.events.size
  let hoshiTop1 := (gHoshi0.player p0).library.back!
  let hoshiTop2 := (gHoshi0.player p0).library[(gHoshi0.player p0).library.size - 2]!
  let gHoshiP := gHoshi0.applyTriggeredAbility p0 hoshiSatoExolinguist.triggeredAbilities[0]! (some hoshiId)
  let hoshiRejectsDecline := !(gHoshiP.applyAction p0 .decline).isOk
  let gHoshiDone := mustApply gHoshiP p0 (.choosePermanents #[hoshiTop2])
  let hoshiOk :=
    (match gHoshiP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 2 && spec.policy == .range 1 1 false
     | _ => false) &&
    hoshiRejectsDecline &&
    !hasRevealEventSince gHoshiP hoshiIdx &&
    gHoshiDone.pending == .none &&
    !hasRevealEventSince gHoshiDone hoshiIdx &&
    (gHoshiDone.followMovedToZone? hoshiTop2 (· == .hand p0)).isSome &&
    (gHoshiDone.followMovedToZone? hoshiTop1 (· == .library p0)).isSome
  -- 5. Interactive *Hit It!*: rejects decline, puts chosen land onto battlefield TAPPED
  --    (not graveyard), and puts the other 4 cards into graveyard.
  let gHit0 :=
    insertObject (insertObject (insertObject (insertObject (insertObject
      (addPermanent g0 hitIt p0 p0) instA p0 (.library p0)) landA p0 (.library p0))
      instB p0 (.library p0)) landB p0 (.library p0)) instA p0 (.library p0)
  let hitId := (gHit0.permanentsOf p0).find? (·.name == hitIt.name) |>.get!.id
  let hitGy0 := (gHit0.player p0).graveyard.size
  let gHitP := gHit0.applyTriggeredAbility p0 hitIt.triggeredAbilities[0]! (some hitId)
  let hitLands :=
    match gHitP.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let hitRejectsDecline := !(gHitP.applyAction p0 .decline).isOk
  let gHitDone := mustApply gHitP p0 (.choosePermanents #[hitLands[0]!])
  let hitLandOnBf? := gHitDone.followMovedToZone? hitLands[0]! (· == .battlefield)
  let hitItOk :=
    (match gHitP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 2 && spec.policy == .range 1 1 false
     | _ => false) &&
    hitRejectsDecline &&
    gHitDone.pending == .none &&
    hitLandOnBf?.any (fun o => o.status.tapped && gHitDone.isLand o) &&
    (gHitDone.player p0).graveyard.size == hitGy0 + 4
  mustHold "p15_hoshiSato" hoshiOk &&
  mustHold "p15.replay" (replayOk #[gHoshiDone]) &&
  mustHold "p15_hitIt" hitItOk &&
  mustHold "p15.replay" (replayOk #[gHitDone])

#guard
  let landC : CardDef := { name := "P15 Land C", types := #[.land], subtypes := #[.mountain] }
  -- 6. *Branching Timeline* mandatory take-all parity: puts all revealed permanent cards
  --    onto the battlefield tapped without prompting, rest on bottom.
  let gBt0 :=
    insertObject (insertObject (insertObject
      (addPermanent (addPermanent (addPermanent g0 landA p0 p0) landB p0 p0) landC p0 p0)
      instA p0 (.library p0)) crGreen p0 (.library p0)) crRed p0 (.library p0)
  let btInstId := (gBt0.player p0).library[(gBt0.player p0).library.size - 3]!
  let gBtDone := gBt0.applyEffect p0 branchingTimeline.spellEffect.get! #[]
  let btGreen? := (gBtDone.permanentsOf p0).find? (·.name == crGreen.name)
  let btRed? := (gBtDone.permanentsOf p0).find? (·.name == crRed.name)
  let branchingTimelineOk :=
    gBtDone.pending == .none &&
    btGreen?.any (·.status.tapped) &&
    btRed?.any (·.status.tapped) &&
    (gBtDone.followMovedToZone? btInstId (· == .library p0)).isSome
  mustHold "p15_branchingTimeline" branchingTimelineOk &&
  mustHold "p15.replay" (replayOk #[gBtDone])

#guard
  -- 7. Multiplayer *Gift of Perfection*: reveals across both opponents in APNAP order,
  --    prompts on multiple revealed creatures, assimilates chosen creature under controller,
  --    and puts each opponent's remaining revealed cards on bottom of their library.
  let gGop0 :=
    insertObject (insertObject (insertObject (insertObject g3
      crGreen p1 (.library p1)) instA p1 (.library p1))
      crRed p2 (.library p2)) instB p2 (.library p2)
  let p1CrId := (gGop0.player p1).library[(gGop0.player p1).library.size - 2]!
  let p1InstId := (gGop0.player p1).library.back!
  let p2CrId := (gGop0.player p2).library[(gGop0.player p2).library.size - 2]!
  let p2InstId := (gGop0.player p2).library.back!
  let p1Lib0 := (gGop0.player p1).library.size
  let p2Lib0 := (gGop0.player p2).library.size
  let gGopP := gGop0.applyEffect p0 giftOfPerfection.spellEffect.get! #[]
  let gopRejectsDecline := !(gGopP.applyAction p0 .decline).isOk
  let gGopMid := mustApply gGopP p0 (.choosePermanents #[p2CrId])
  let gGopDone := (gGopMid.resolvePendingRandom (Rng.ofSeed 15) (Rng.ofSeed_ne_zero 15)).2
  let gopAssim? := gGopDone.followMovedToZone? p2CrId (· == .battlefield)
  let giftOfPerfectionOk :=
    (match gGopP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == #[p1CrId, p2CrId] && spec.policy == .range 1 1 false
     | _ => false) &&
    gopRejectsDecline &&
    gGopDone.pending == .none &&
    gopAssim?.any (fun o =>
      gGopDone.controlledBy o p0 &&
      o.status.plusOnePlusOne == 1 &&
      gGopDone.isArtifact o && gGopDone.isCreature o &&
      gGopDone.hasSubtype o .borg && !gGopDone.hasSubtype o .ogre) &&
    (gGopDone.player p1).library.size == p1Lib0 &&
    (gGopDone.followMovedToZone? p1CrId (· == .library p1)).isSome &&
    (gGopDone.followMovedToZone? p1InstId (· == .library p1)).isSome &&
    (gGopDone.player p2).library.size == p2Lib0 - 1 &&
    (gGopDone.followMovedToZone? p2InstId (· == .library p2)).isSome
  mustHold "p15_giftOfPerfection" giftOfPerfectionOk &&
  mustHold "p15.replay" (replayOk #[gGopDone])

#guard
  -- 8. Interactive *Fact or Fiction* (2-player direct opponent split + controller pick;
  --    3-player opponent selection + opponent split + controller pick).
  let gFof2Split := g0.applyEffect p0 factOrFiction.spellEffect.get! #[]
  let fof2Cands :=
    match gFof2Split.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let gFof2Pick := mustApply gFof2Split p1 (.choosePermanents (fof2Cands.extract 0 2))
  let gFof2Acc := mustApply gFof2Pick p0 .accept
  let gFof2Decl := mustApply gFof2Pick p0 .decline
  let gFof3Opp := g3.applyEffect p0 factOrFiction.spellEffect.get! #[]
  let gFof3Split := mustApply gFof3Opp p0 (.chooseMode 1) -- pick p2
  let fof3Cands :=
    match gFof3Split.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let gFof3Pick := mustApply gFof3Split p2 (.choosePermanents (fof3Cands.extract 0 1))
  let gFof3Done := mustApply gFof3Pick p0 .decline -- pick Pile 2 (4 cards)
  let factOrFictionOk :=
    (match gFof2Split.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p1 && spec.candidates.size == 5 && spec.policy == .range 0 5 true
     | _ => false) &&
    (match gFof2Pick.pending with
     | .resolutionChoice who (.chooseBool ..) => who == p0
     | _ => false) &&
    gFof2Acc.pending == .none && (gFof2Acc.player p0).hand.size == 2 && (gFof2Acc.player p0).graveyard.size == 3 &&
    gFof2Decl.pending == .none && (gFof2Decl.player p0).hand.size == 3 && (gFof2Decl.player p0).graveyard.size == 2 &&
    (match gFof3Opp.pending with
     | .resolutionChoice who (.chooseOption (.player ps ..)) => who == p0 && ps == #[p1, p2]
     | _ => false) &&
    (match gFof3Split.pending with
     | .resolutionChoice who (.chooseObjects spec) => who == p2 && spec.candidates.size == 5
     | _ => false) &&
    gFof3Done.pending == .none && (gFof3Done.player p0).hand.size == 4 && (gFof3Done.player p0).graveyard.size == 1
  mustHold "p15_factOrFiction" factOrFictionOk &&
  mustHold "p15.replay" (replayOk #[gFof2Acc]) &&
  mustHold "p15.replay" (replayOk #[gFof2Decl]) &&
  mustHold "p15.replay" (replayOk #[gFof3Done])

#guard
  -- 9. Interactive `.reveal` selection + bound discard:
  --    (a) Live *Klaw, Sonic Subjugator* with `hand.size > n`: opponent picks `n` cards without
  --        revealing unchosen hand cards, then controller picks 1 of the revealed cards to discard.
  --    (b) General filtered `.reveal` with `.bind`.
  let gKlaw0 :=
    insertObject (insertObject (insertObject (insertObject
      (insertObject (emptyHand g0 p1) crGreen p0 (.graveyard p0))
      landA p1 (.hand p1)) landB p1 (.hand p1)) instA p1 (.hand p1)) instB p1 (.hand p1)
  let klawHand := (gKlaw0.player p1).hand
  let klawIdx := gKlaw0.events.size
  let gKlawRevP := gKlaw0.applyTriggeredAbility p0 klawSonicSubjugator.triggeredAbilities[0]! none #[.player p1]
  let klawChosenRev := #[klawHand[0]!, klawHand[2]!]
  let gKlawDiscP := mustApply gKlawRevP p1 (.choosePermanents klawChosenRev)
  let klawRevIds := revealedIdsSince gKlawDiscP klawIdx
  let gKlawDone := mustApply gKlawDiscP p0 (.choosePermanents #[klawHand[2]!])
  let klawOk :=
    (match gKlawRevP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p1 && spec.candidates.size == 4 && spec.policy == .range 2 2 false
     | _ => false) &&
    !hasRevealEventSince gKlawRevP klawIdx &&
    klawRevIds == klawChosenRev &&
    !klawRevIds.contains klawHand[1]! && !klawRevIds.contains klawHand[3]! &&
    (match gKlawDiscP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == klawChosenRev && spec.policy == .range 1 1 false
     | _ => false) &&
    gKlawDone.pending == .none &&
    (gKlawDone.player p1).hand.size == 3 &&
    (gKlawDone.followMovedToZone? klawHand[2]! (· == .graveyard p1)).isSome &&
    (gKlawDone.player p1).hand.contains klawHand[0]! &&
    (gKlawDone.player p1).hand.contains klawHand[1]! &&
    (gKlawDone.player p1).hand.contains klawHand[3]!
  mustHold "p15_klaw" klawOk &&
  mustHold "p15.replay" (replayOk #[gKlawDiscP]) &&
  mustHold "p15.replay" (replayOk #[gKlawDone])

#guard
  let filtRevealEff : Effect := {
    body := .bind ⟨0⟩
      (.player (.reveal .you (.inZones .yourHand (.hasType .creature)) (some (.upTo (.const 1)))))
      (.ifCond (.stepSucceeded ⟨0⟩) (Instruction.gainLifeFixed 3) .noop)
  }
  let gFrev0 := insertObject (insertObject (insertObject g0 landA p0 (.hand p0)) crGreen p0 (.hand p0)) crRed p0 (.hand p0)
  let frevCands := ((gFrev0.player p0).hand).filter fun id => (gFrev0.findObject? id).any gFrev0.isCreature
  let frevIdx := gFrev0.events.size
  let gFrevP := gFrev0.applyEffect p0 filtRevealEff #[]
  let gFrevTake := mustApply gFrevP p0 (.choosePermanents #[frevCands[0]!])
  let gFrevDecl := mustApply gFrevP p0 .decline
  let filteredRevealOk :=
    (match gFrevP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates == frevCands && spec.policy == .range 0 1 true
     | _ => false) &&
    gFrevTake.pending == .none &&
    revealedIdsSince gFrevTake frevIdx == #[frevCands[0]!] &&
    (gFrevTake.player p0).life == (gFrev0.player p0).life + 3 &&
    gFrevDecl.pending == .none &&
    !hasRevealEventSince gFrevDecl frevIdx &&
    (gFrevDecl.player p0).life == (gFrev0.player p0).life
  mustHold "p15_filteredReveal" filteredRevealOk &&
  mustHold "p15.replay" (replayOk #[gFrevTake]) &&
  mustHold "p15.replay" (replayOk #[gFrevDecl])

#guard
  -- 10. `ctx`/`.bind`-preserving `isSacEachCreature` / `isNontokenSacEach` &
  --     multi-count / filtered `.forEach` sacrifice fallthrough.
  let boundEachSacEff : Effect := {
    body := .bind ⟨0⟩ Effect.triggerEachPlayerSacrificesCreature.body
      (.ifCond (.stepSucceeded ⟨0⟩) (Instruction.gainLifeFixed 4) .noop)
  }
  let gBsac0 := addPermanent (addPermanent g0 crGreen p0 p0) crRed p1 p1
  let bsac0 := (gBsac0.permanentsOf p0).find? (·.name == crGreen.name) |>.get!.id
  let bsac1 := (gBsac0.permanentsOf p1).find? (·.name == crRed.name) |>.get!.id
  let gBsacP0 := gBsac0.applyEffect p0 boundEachSacEff #[]
  let gBsacP1 := mustApply gBsacP0 p0 (.sacrifice bsac0)
  let gBsacDone := mustApply gBsacP1 p1 (.sacrifice bsac1)
  let boundNontokenSacEff : Effect := {
    body := .bind ⟨0⟩ Effect.deathDeathtouchOppSac.body
      (.ifCond (.stepSucceeded ⟨0⟩) (Instruction.gainLifeFixed 5) .noop)
  }
  let gBntP := gBsac0.applyEffect p0 boundNontokenSacEff #[]
  let gBntDone := mustApply gBntP p1 (.sacrifice bsac1)
  let twoSacEachEff : Effect := {
    body := .forEach (.eachPlayer .any) ⟨0⟩
      (.moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers ⟨0⟩))]))
        .graveyard .sacrifice
        { choice? := some { chooser := .player (.stepPlayers ⟨0⟩), count := .exact (.const 2) } })
  }
  let gTwoSac0 := addPermanent (addPermanent (addPermanent g0 crGreen p0 p0) crRed p0 p0) crVillain p0 p0
  let tsIds := (gTwoSac0.creaturesControlledBy p0).map (·.id)
  let gTwoSacP := gTwoSac0.applyEffect p0 twoSacEachEff #[]
  let gTwoSacDone := mustApply gTwoSacP p0 (.choosePermanents #[tsIds[0]!, tsIds[1]!])
  let filtSacEachEff : Effect := {
    body := .forEach (.eachPlayer .any) ⟨0⟩
      (.moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers ⟨0⟩))]))
        .graveyard .sacrifice
        { choice? := some ({
            chooser := .player (.stepPlayers ⟨0⟩)
            count := .exact (.const 1)
            filter? := some (.hasColor (.literal .green))
          }) })
  }
  let crGreen2 : CardDef := { crGreen with name := "P15 Green Elf" }
  let gFiltSac0 := addPermanent (addPermanent (addPermanent g0 crGreen p0 p0) crGreen2 p0 p0) crRed p0 p0
  let gFiltSacP := gFiltSac0.applyEffect p0 filtSacEachEff #[]
  let greenId := (gFiltSac0.permanentsOf p0).find? (·.name == crGreen.name) |>.get!.id
  let redId := (gFiltSac0.permanentsOf p0).find? (·.name == crRed.name) |>.get!.id
  let gFiltSacDone := mustApply gFiltSacP p0 (.choosePermanents #[greenId])
  let forEachSacOk :=
    gBsacDone.pending == .none &&
    (gBsacDone.player p0).life == (gBsac0.player p0).life + 4 &&
    gBntDone.pending == .none &&
    (gBntDone.player p0).life == (gBsac0.player p0).life + 5 &&
    (match gTwoSacP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 3 && spec.policy == .range 2 2 false
     | _ => false) &&
    gTwoSacDone.pending == .none && (gTwoSacDone.creaturesControlledBy p0).size == 1 &&
    (match gFiltSacP.pending with
     | .resolutionChoice who (.chooseObjects spec) =>
       who == p0 && spec.candidates.size == 2 && spec.candidates.contains greenId &&
         !spec.candidates.contains redId && spec.policy == .range 1 1 false
     | _ => false) &&
    gFiltSacDone.pending == .none &&
    (gFiltSacDone.findObject? greenId).isNone &&
    (gFiltSacDone.findObject? redId).isSome
  mustHold "p15_forEachSac" forEachSacOk &&
  mustHold "p15.replay" (replayOk #[gBsacDone]) &&
  mustHold "p15.replay" (replayOk #[gBntDone]) &&
  mustHold "p15.replay" (replayOk #[gTwoSacDone]) &&
  mustHold "p15.replay" (replayOk #[gFiltSacDone])

#guard
  -- 11. Guarded `isSingleDiscardDraw` (`onNo`, `drawWho != .you`, `cost.bindVar?`) &
  --     `ctx`-preserving villain connive (with `onNo` and trailing `.seq`).
  let discCost : CostSpec := { items := #[.discard (.count (.const 1)) .hand] }
  let discOnNoEff : Effect := {
    body := .optional .you (some discCost) (Instruction.drawFixed 1) (Instruction.loseLifeFixed 2) 1
  }
  let gDno0 := insertObject g0 landA p0 (.hand p0)
  let gDnoP := gDno0.applyEffect p0 discOnNoEff #[]
  let gDnoDecl := mustApply gDnoP p0 .decline
  let discDrawOppEff : Effect := {
    targets := .opponent
    body := .optional .you (some discCost) (Instruction.drawFixed 1 (.target 0)) .noop 1
  }
  let gDopp0 := insertObject (emptyHand g0 p1) landA p0 (.hand p0)
  let doppCard := (gDopp0.player p0).hand.back!
  let gDoppP := gDopp0.applyEffect p0 discDrawOppEff #[.player p1]
  let gDoppPay := mustApply gDoppP p0 (.choosePermanents #[doppCard])
  let discBindCost : CostSpec := { items := #[.discard (.count (.const 1)) .hand], bindVar? := some ⟨0⟩ }
  let discBindEff : Effect := {
    body := .seq #[
      .optional .you (some discBindCost) (Instruction.drawFixed 1) .noop 1,
      .ifCond (.exists (.filter (.stepObjects ⟨0⟩) (.hasType .land))) (Instruction.gainLifeFixed 6) .noop
    ]
  }
  let gDbind0 := insertObject g0 landA p0 (.hand p0)
  let dbindCard := (gDbind0.player p0).hand.back!
  let gDbindP := gDbind0.applyEffect p0 discBindEff #[]
  let gDbindPay := mustApply gDbindP p0 (.choosePermanents #[dbindCard])
  let villainSeqEff : Effect := {
    body := .seq #[
      .optional .you none (.player (.connive .triggerSubject)) (Instruction.gainLifeFixed 5) 1,
      Instruction.gainLifeFixed 2
    ]
  }
  let gVcon0 := insertObject (addPermanent (addPermanent g0 bear p0 p0) crVillain p0 p0) instA p0 (.hand p0)
  let vSrcId := (gVcon0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let vVilId := (gVcon0.permanentsOf p0).find? (·.name == crVillain.name) |>.get!.id
  let gVconP := gVcon0.applyUnifiedAbility p0 villainSeqEff #[.permanent vVilId] (some vSrcId)
  let gVconDecl := mustApply gVconP p0 .decline
  let gVconAcc0 := mustApply gVconP p0 .accept
  let gVconAcc := mustApply gVconAcc0 p0 (.discard ((gVconAcc0.player p0).hand.back!))
  let discardAndVillainOk :=
    gDnoDecl.pending == .none && (gDnoDecl.player p0).life == (gDno0.player p0).life - 2 &&
    gDoppPay.pending == .none && (gDoppPay.player p0).hand.isEmpty && (gDoppPay.player p1).hand.size == 1 &&
    gDbindPay.pending == .none && (gDbindPay.player p0).life == (gDbind0.player p0).life + 6 &&
    gVconDecl.pending == .none && (gVconDecl.player p0).life == (gVcon0.player p0).life + 7 &&
    gVconAcc.pending == .none && (gVconAcc.player p0).life == (gVcon0.player p0).life + 2 &&
    (gVconAcc.object! vVilId).status.plusOnePlusOne == 1
  mustHold "p15_discardAndVillain" discardAndVillainOk &&
  mustHold "p15.replay" (replayOk #[gDnoDecl]) &&
  mustHold "p15.replay" (replayOk #[gDoppPay]) &&
  mustHold "p15.replay" (replayOk #[gDbindPay]) &&
  mustHold "p15.replay" (replayOk #[gVconDecl]) &&
  mustHold "p15.replay" (replayOk #[gVconAcc])

#guard
  let relicDef : CardDef := { name := "P15 Test Relic", types := #[.artifact] }
  -- 12. Source-attributed `.ifCond` failure logs (non-Viv-Vision power ≥ 4 and non-Mind-Stone harnessed).
  let gIf0 := addPermanent (addPermanent g0 bear p0 p0) relicDef p0 p0
  let ifBearId := (gIf0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let ifRelicId := (gIf0.permanentsOf p0).find? (·.name == relicDef.name) |>.get!.id
  let pow4Eff : Effect := {
    body := .ifCond (.cmp .ge (.objectStat .power .this) (.const 4)) (Instruction.drawFixed 1) .noop
  }
  let harnessEff : Effect := {
    body := .ifCond TriggeredAbility.condSourceHarnessed (Instruction.drawFixed 1) .noop
  }
  let gIfPow := gIf0.applyUnifiedAbility p0 pow4Eff #[] (some ifBearId)
  let gIfHar := gIf0.applyUnifiedAbility p0 harnessEff #[] (some ifRelicId)
  let ifCondLogsOk :=
    gIfPow.log.any (fun s => mentions s "Event Bear's power is not 4 or greater") &&
    !gIfPow.log.any (fun s => mentions s "Viv Vision") &&
    gIfHar.log.any (fun s => mentions s "P15 Test Relic is not harnessed") &&
    !gIfHar.log.any (fun s => mentions s "The Mind Stone")
  -- 13. PR #760 review regressions: *Proteus Staff* vs. *Jhoira, Weatherlight Corsair*
  --     (a) *Proteus Staff* targeting opponent's creature enters the revealed creature under
  --         the opponent's control and prompts `.orderObjects` (`.bottomAnyOrder`) for the rest.
  --     (b) *Jhoira, Weatherlight Corsair* targeting opponent enters the historic permanent
  --         under your control, leaves `.bottomRandom` (`Pending.resolveRandom`), and loses MV life.
  let gPs0 :=
    insertObject (insertObject (insertObject
      (addPermanent (addPermanent g0 proteusStaff p0 p0) crRed p1 p1)
      crGreen p1 (.library p1)) instA p1 (.library p1)) instB p1 (.library p1)
  let psId := (gPs0.permanentsOf p0).find? (·.name == proteusStaff.name) |>.get!.id
  let psTargetId := (gPs0.permanentsOf p1).find? (·.name == crRed.name) |>.get!.id
  let psLib := (gPs0.player p1).library
  let psTop1 := psLib.back!
  let psTop2 := psLib[psLib.size - 2]!
  let psHitCr := psLib[psLib.size - 3]!
  let gPsAsk := gPs0.applyUnifiedAbility p0 proteusStaff.activatedAbilities[0]!.effect #[.permanent psTargetId] (some psId)
  let gPsDone := mustApply gPsAsk p1 (.choosePermanents #[psTop2, psTop1])
  let psHitBf? := gPsDone.followMovedToZone? psHitCr (· == .battlefield)
  let psBot0? := (gPsDone.player p1).library[0]?
  let psBot1? := (gPsDone.player p1).library[1]?
  let proteusStaffOk :=
    (match gPsAsk.pending with
     | .resolutionChoice who (.orderObjects ids dest _ false) =>
       who == p1 && dest == .library p1 && ids == #[psTop1, psTop2]
     | _ => false) &&
    gPsDone.pending == .none &&
    psHitBf?.any (fun o => gPsDone.controlledBy o p1 && !gPsDone.controlledBy o p0) &&
    psBot0? == (gPsDone.followMovedToZone? psTop2 (· == .library p1)).map (·.id) &&
    psBot1? == (gPsDone.followMovedToZone? psTop1 (· == .library p1)).map (·.id)
  mustHold "p15_ifCondLogs" ifCondLogsOk &&
  mustHold "p15.replay" (replayOk #[gIfPow]) &&
  mustHold "p15.replay" (replayOk #[gIfHar]) &&
  mustHold "p15_proteusStaff" proteusStaffOk &&
  mustHold "p15.replay" (replayOk #[gPsAsk]) &&
  mustHold "p15.replay" (replayOk #[gPsDone])

#guard
  let historicArt3 : CardDef := { name := "P15 Historic Relic", manaCost := ManaCost.ofGeneric 3, types := #[.artifact] }
  let gJh0 :=
    insertObject (insertObject (insertObject
      (addPermanent g0 jhoiraWeatherlightCorsair p0 p0)
      historicArt3 p1 (.library p1)) instA p1 (.library p1)) instB p1 (.library p1)
  let jhId := (gJh0.permanentsOf p0).find? (·.name == jhoiraWeatherlightCorsair.name) |>.get!.id
  let jhLib := (gJh0.player p1).library
  let jhHit := jhLib[jhLib.size - 3]!
  let gJhAsk := gJh0.applyTriggeredAbility p0 jhoiraWeatherlightCorsair.triggeredAbilities[0]! (some jhId) #[.player p1]
  let gJhDone := (gJhAsk.resolvePendingRandom (Rng.ofSeed 15) (Rng.ofSeed_ne_zero 15)).2
  let jhHitBf? := gJhDone.followMovedToZone? jhHit (· == .battlefield)
  let jhoiraOppOk :=
    (match gJhAsk.pending with
     | .resolveRandom (.orderInto ids (.library q) _) => q == p1 && ids.size == 2
     | _ => false) &&
    gJhDone.pending == .none &&
    jhHitBf?.any (fun o => gJhDone.controlledBy o p0 && !gJhDone.controlledBy o p1) &&
    (gJhDone.player p0).life == (gJh0.player p0).life - 3
  mustHold "p15_jhoiraOpp" jhoiraOppOk &&
  mustHold "p15.replay" (replayOk #[gJhAsk]) &&
  mustHold "p15.replay" (replayOk #[gJhDone])

end Part28bG4


end Phase15Regressions

end Mtg.Engine.EventTests.Shard1_1

-- Merged from Part28h.lean
namespace Mtg.Engine.EventTests.Shard1_2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

section Phase22Regressions

-- Block 2 (Tests 6–10): Forsaken Monument reachability, `ProposalReversal` `linkedObjects` remapping,
-- Countersculpt interactive behold, non-indestructible `.loseKeywords`, and `orderObjects` `onTop` library owner.
namespace Part28dG6

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand (emptyHand miniAfterDraw p0) p1

-- 9. Non-indestructible `.loseKeywords` (`InstallEffect.lean` / `Layer56.lean`):
--    (a) Losing flying removes flying while preserving vigilance (does not fall back to `.all`).
--    (b) Losing keyword abilities with expanded triggers/activated abilities or specific ward costs
--        drops only the removed keywords' derived triggers, activated abilities, and matching ward costs
--        (preserving unrelated triggers, other ward costs like ward {1}, prowess, and cycling/equip).
private def angelDef : CardDef := {
  creature "P22 Angel" ManaCost.empty #[.angel] 3 3 with
  keywords := #[Keyword.flying, Keyword.vigilance]
}

private def gKw0 := addPermanent g0 angelDef p0 p0

private def angelId := (gKw0.permanentsOf p0).find? (·.name == "P22 Angel") |>.get!.id

-- (d) Shared-trigger distinct-parameter keywords (`suspend`, `impending`):
--     - Printed `suspend 3—{U}` + granted `suspend 3—{U}` + granted `suspend 5—{1}{U}` -> 2 keywords, 2 triggers;
--       losing `suspend 3—{U}` leaves `suspend 5—{1}{U}` and 1 trigger; losing `suspend 5—{1}{U}` leaves 0 triggers.
--     - Printed `impending 4—{2}` + granted `impending 2—{1}` -> 1 `impendingEndStep`;
--       losing `impending 2—{1}` keeps `impending 4—{2}` and 1 `impendingEndStep`;
--       losing `impending 4—{2}` leaves 0 `impendingEndStep`.
private def susp3 := KeywordAbility.suspend 3 (CostSpec.ofMana (ManaCost.ofColor .blue))

private def susp5 := KeywordAbility.suspend 5 (CostSpec.ofMana (ManaCost.ofGenericAndColor 1 .blue))

private def suspDef : CardDef := {
  creature "P22 Suspended" ManaCost.empty #[.illusion] 2 2 with
  keywords := #[susp3]
}

private def gSusp0 := insertObject g0 suspDef p0 .exile

private def suspId := (gSusp0.zoneObjects .exile).find? (·.name == "P22 Suspended") |>.get!.id

private def gSuspDup :=
  (gSusp0.createEffect
    (.layered (.objects #[suspId]) (.abilities { keywords := #[susp3] } .none) .untilEndOfTurn)
    (cause := some testCause)).createEffect
    (.layered (.objects #[suspId]) (.abilities { keywords := #[susp5] } .none) .untilEndOfTurn)
    (cause := some testCause)

private def gSuspLost3 :=
  gSuspDup.createEffect
    (.layered (.objects #[suspId]) (.abilities {} (.loseKeywords #[susp3])) .untilEndOfTurn)
    (cause := some testCause)

#guard
  -- 6. Live `Catalog.forsakenMonument` reachability (`hasUsableNonPlainManaAbility`):
  --    A non-plain `{T}, Pay 1 life: Add {G}` source does NOT falsely gain `{C}` from Forsaken Monument
  --    for a proposed `{C}` spell, whereas `{T}, Pay 1 life: Add {C}` does satisfy it.
  let painGreenArt : CardDef := {
    name := "P22 PainGreen"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := { items := #[.tapSelf, .payLife (.const 1)] }
      effect := { body := .player (.addMana .you { spec := .fixed #[.colored .green] }) }
    }]
  }
  let painColorlessArt : CardDef := {
    name := "P22 PainColorless"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := { items := #[.tapSelf, .payLife (.const 1)] }
      effect := { body := .player (.addMana .you { spec := .fixed #[.colorless] }) }
    }]
  }
  let colorlessSpell : CardDef := {
    name := "P22 ColorlessSpell"
    manaCost := { symbols := #[.colorless] }
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gFmGreen0 :=
    insertObject
      (addPermanent (addPermanent g0 Catalog.forsakenMonument p0 p0) painGreenArt p0 p0)
      colorlessSpell p0 (.hand p0)
  let gFmGreenProp := mustApply gFmGreen0 p0 (.cast (gFmGreen0.player p0).hand.back!)
  let gFmColorless0 :=
    insertObject
      (addPermanent (addPermanent g0 Catalog.forsakenMonument p0 p0) painColorlessArt p0 p0)
      colorlessSpell p0 (.hand p0)
  let gFmColorlessProp := mustApply gFmColorless0 p0 (.cast (gFmColorless0.player p0).hand.back!)
  let forsakenOk :=
    !gFmGreenProp.hasUsableNonPlainManaAbility p0 gFmGreenProp.proposedSpell &&
    gFmColorlessProp.hasUsableNonPlainManaAbility p0 gFmColorlessProp.proposedSpell
  mustHold "p22_forsaken" forsakenOk

#guard
  -- 7. `ProposalReversal` `GameObject.linkedObjects` & `ObjectChange.{linkedObjects, pushLinkedObject}` remapping:
  --    A reversible mana-ability sacrifice moves `sacBfId -> sacGyId` (`revMap` maps `sacGyId -> sacBfId`);
  --    an irreversible mana-ability action draws a card and records `sacGyId` on `GameObject.linkedObjects`,
  --    `.pushLinkedObject`, and `.linkedObjects`; reversing the proposal remaps all three back to `sacBfId`.
  let holderDef : CardDef := { name := "P22 Holder", types := #[.artifact] }
  let holderBDef : CardDef := { name := "P22 HolderB", types := #[.artifact] }
  let sacArtDef : CardDef := {
    name := "P22 SacArt"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := { items := #[.sacrifice (.exact 1) .self] }
      effect := { body := .player (.addMana .you { spec := .fixed #[.colored .blue] }) }
    }]
  }
  let dummySpell : CardDef := {
    name := "P22 DummySpell"
    manaCost := ManaCost.ofColors [.blue, .blue]
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gLk0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent g0 holderDef p0 p0) holderBDef p0 p0) sacArtDef p0 p0)
      dummySpell p0 (.hand p0)
  let h1Id := (gLk0.permanentsOf p0).find? (·.name == "P22 Holder") |>.get!.id
  let h2Id := (gLk0.permanentsOf p0).find? (·.name == "P22 HolderB") |>.get!.id
  let sacBfId := (gLk0.permanentsOf p0).find? (·.name == "P22 SacArt") |>.get!.id
  let gLkProp := mustApply gLk0 p0 (.cast (gLk0.player p0).hand.back!)
  let gLkSac := mustApply gLkProp p0 (.activate sacBfId 0)
  let sacGyId := (gLkSac.player p0).graveyard.back!
  let gLkWithKept :=
    gLkSac.withProposalAction (.manaAbility none) fun g =>
      let g := g.draw p0 1
      let keptMatId : ObjectId := ⟨g.nextObjectId⟩
      let keptMatObj : GameObject := {
        id := keptMatId, printed := mountain, owner := p0, controller := some p0, zone := .exile,
        linkedObjects := #[sacGyId]
      }
      g.changes #[
        .materializeObject keptMatObj (isInitial := false),
        .object h1Id (.pushLinkedObject sacGyId),
        .object h2Id (.linkedObjects #[sacGyId])
      ]
  let gLkRev := gLkWithKept.reverseProposedSpell (resumeContinuation := false)
  let remappedMat? := gLkRev.objects.find? (fun o => o.zone == .exile && o.name == mountain.name)
  let linkedRemapOk :=
    sacGyId != sacBfId &&
    (gLkRev.object! h1Id).linkedObjects == #[sacBfId] &&
    (gLkRev.object! h2Id).linkedObjects == #[sacBfId] &&
    remappedMat?.any (fun o => o.linkedObjects == #[sacBfId])
  mustHold "p22_linkedRemap" linkedRemapOk &&
  mustHold "p22.block2.replay" (replayOk #[gLkRev])

#guard
  -- 8. Live `Catalog.countersculpt` interactive behold (CR 701.4b):
  --    (a) 2 Jace candidates (1 on battlefield + 1 in hand): `.pay` opens `ProposalCostKind.beholdQuality .jace _`,
  --        rejects `.decline`; choosing hand Jace records `.revealed` + `.beheld` and casts Countersculpt;
  --        choosing battlefield Jace records `.beheld` WITHOUT `.revealed` and casts Countersculpt.
  --    (b) 1 Jace candidate: `.pay` auto-commits directly without prompting.
  let mkCountersculptReady (withHandJace : Bool) : Game × ObjectId × Option ObjectId :=
    let g1 :=
      (insertObject
        (insertObject g0 Catalog.jaceRealitySculptor p0 .battlefield (some p0) { counters := #[(.loyalty, 4)] })
        shock p1 (.hand p1)).record
        (GameEvent.manaAdded g0.turnNumber p1 #[{ mana := .colored .red }])
    let g1 := g1.record (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .blue }, { mana := .colored .blue }])
    let g1 := insertObject g1 Catalog.countersculpt p0 (.hand p0)
    let g1 := if withHandJace then insertObject g1 Catalog.jaceMultiverseArchitect p0 (.hand p0) else g1
    let bfJaceId := (g1.permanentsOf p0).find? (·.name == Catalog.jaceRealitySculptor.name) |>.get!.id
    let handJaceId? :=
      if withHandJace then some (g1.player p0).hand.back! else none
    let csHandId :=
      (g1.player p0).hand.find? (fun id => (g1.object! id).name == Catalog.countersculpt.name) |>.get!
    let shockHandId := (g1.player p1).hand.back!
    let gP1 := mustApply g1 p0 .pass
    let gShock0 := mustApply gP1 p1 (.cast shockHandId)
    let gShock1 := mustApply gShock0 p1 (.target (.player p0))
    let gShockCast := mustApply gShock1 p1 .pay
    let shockStackId := gShockCast.stack.back!.objectId
    let gP0Resp := mustApply gShockCast p1 .pass
    let gCs0 := mustApply gP0Resp p0 (.cast csHandId)
    let gCs1 := mustApply gCs0 p0 (.chooseAdditionalCost false)
    let gCs2 := mustApply gCs1 p0 (.target (.card shockStackId))
    let gCsPaid := mustApply gCs2 p0 .pay
    (gCsPaid, bfJaceId, handJaceId?)
  let (gCsTwoPrompt, csBfJaceId, csHandJaceId?) := mkCountersculptReady true
  let csHandJaceId := csHandJaceId?.get!
  let csDeclineErr :=
    match gCsTwoPrompt.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let evBeforeBehold := gCsTwoPrompt.events.size
  let gCsHandChosen := mustApply gCsTwoPrompt p0 (.choosePermanents #[csHandJaceId])
  let gCsBfChosen := mustApply gCsTwoPrompt p0 (.choosePermanents #[csBfJaceId])
  let hasRevealSince (g : Game) (idx : Nat) (id : ObjectId) : Bool :=
    (g.events.extract idx g.events.size).any fun ev =>
      match ev.change with
      | .rules (.player (.revealed _ ids)) => ids.contains id
      | _ => false
  let hasBeheldSince (g : Game) (idx : Nat) : Bool :=
    (g.events.extract idx g.events.size).any fun ev =>
      match ev.change with
      | .rules (.player (.beheld q sub)) => q == p0 && sub == CardSubtype.jace
      | _ => false
  let (gCsOneAuto, _, _) := mkCountersculptReady false
  let countersculptOk :=
    (match gCsTwoPrompt.pending with
     | .resolutionChoice q (.payProposalCost _ (.beholdQuality sub _)) => q == p0 && sub == CardSubtype.jace
     | _ => false) &&
    csDeclineErr &&
    gCsHandChosen.pending == .none &&
    gCsHandChosen.proposedSpell.isNone &&
    gCsHandChosen.stack.any (fun e => (gCsHandChosen.object! e.objectId).name == Catalog.countersculpt.name) &&
    hasRevealSince gCsHandChosen evBeforeBehold csHandJaceId &&
    hasBeheldSince gCsHandChosen evBeforeBehold &&
    gCsBfChosen.pending == .none &&
    gCsBfChosen.proposedSpell.isNone &&
    gCsBfChosen.stack.any (fun e => (gCsBfChosen.object! e.objectId).name == Catalog.countersculpt.name) &&
    !hasRevealSince gCsBfChosen evBeforeBehold csBfJaceId &&
    hasBeheldSince gCsBfChosen evBeforeBehold &&
    gCsOneAuto.pending == .none &&
    gCsOneAuto.proposedSpell.isNone &&
    gCsOneAuto.stack.any (fun e => (gCsOneAuto.object! e.objectId).name == Catalog.countersculpt.name)
  mustHold "p22_countersculpt" countersculptOk &&
  mustHold "p22.block2.replay" (replayOk #[gCsHandChosen]) &&
  mustHold "p22.block2.replay" (replayOk #[gCsBfChosen]) &&
  mustHold "p22.block2.replay" (replayOk #[gCsOneAuto]) &&
  mustHold "p22_loseKeywords" (gKw0.hasKeyword (gKw0.object! angelId) (· == Keyword.flying)) &&
  mustHold "p22_loseKeywords" (gKw0.hasKeyword (gKw0.object! angelId) (· == Keyword.vigilance))

#guard
  let gKwLost := gKw0.applyEffect p0
    (Effect.mkSpell .anyTarget (Instruction.loseKeywords (.target 0) #[Keyword.flying]))
    #[Target.permanent angelId]
  let ward1 := CostSpec.ofGeneric 1
  let ward2 := CostSpec.ofGeneric 2
  let cyc2 := KeywordAbility.cycling none (CostSpec.ofGeneric 2)
  let kwRichDef : CardDef := {
    creature "P22 KwRich" ManaCost.empty #[.knight] 2 2 with
    keywords := #[Keyword.exalted, Keyword.undying, .ward ward1, .ward ward2, Keyword.prowess, cyc2]
  }
  let eqKw := KeywordAbility.equip (.hasType .creature) (CostSpec.ofGeneric 1)
  let eqDef : CardDef := {
    name := "P22 Sword"
    types := #[.artifact]
    subtypes := #[.equipment]
    keywords := #[eqKw]
  }
  let gRich0 := addPermanent (addPermanent g0 kwRichDef p0 p0) eqDef p0 p0
  let richId := (gRich0.permanentsOf p0).find? (·.name == "P22 KwRich") |>.get!.id
  let eqId := (gRich0.permanentsOf p0).find? (·.name == "P22 Sword") |>.get!.id
  let gRichLostExW2 := gRich0.applyEffect p0
    (Effect.mkSpell .anyTarget (Instruction.loseKeywords (.target 0) #[Keyword.exalted, .ward ward2]))
    #[Target.permanent richId]
  let gRichLostCyc := gRichLostExW2.applyEffect p0
    (Effect.mkSpell .anyTarget (Instruction.loseKeywords (.target 0) #[cyc2]))
    #[Target.permanent richId]
  let gEqLost := gRich0.applyEffect p0
    (Effect.mkSpell .permanent (Instruction.loseKeywords (.target 0) #[eqKw]))
    #[Target.permanent eqId]
  -- (c) Multi-source non-cumulative keywords (printed + earlier Layer-6 grant):
  --     losing `undying`, `cycling {2}`, or `equip {1}` drops EVERY expanded trigger/activated copy,
  --     while a later-timestamp grant after removal still re-adds one copy.
  let gRichDup0 :=
    (gRich0.createEffect
      (.layered (.objects #[richId]) (.abilities { keywords := #[Keyword.undying, cyc2] } .none) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[eqId]) (.abilities { keywords := #[eqKw] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let gRichDupLost :=
    (gRichDup0.applyEffect p0
      (Effect.mkSpell .anyTarget (Instruction.loseKeywords (.target 0) #[Keyword.undying, cyc2]))
      #[Target.permanent richId]).applyEffect p0
      (Effect.mkSpell .permanent (Instruction.loseKeywords (.target 0) #[eqKw]))
      #[Target.permanent eqId]
  let gRichDupRegranted :=
    gRichDupLost.createEffect
      (.layered (.objects #[richId]) (.abilities { keywords := #[Keyword.undying] } .none) .untilEndOfTurn)
      (cause := some testCause)
  mustHold "p22_loseKeywords" (!gKwLost.hasKeyword (gKwLost.object! angelId) (· == Keyword.flying)) &&
  mustHold "p22_loseKeywords" (gKwLost.hasKeyword (gKwLost.object! angelId) (· == Keyword.vigilance)) &&
  mustHold "p22.block2.replay" (replayOk #[gKwLost]) &&
  mustHold "p22_loseKeywords" ((gRich0.triggeredAbilities (gRich0.object! richId)).size == 2) &&
  mustHold "p22_loseKeywords" ((gRich0.wardCostsOn (gRich0.object! richId)) == #[ward1, ward2]) &&
  mustHold "p22_loseKeywords" ((gRich0.activatedAbilitiesOf (gRich0.object! richId)).size == 1) &&
  mustHold "p22_loseKeywords" ((gRich0.prowessTriggers (gRich0.object! richId)).size == 1) &&
  mustHold "p22_loseKeywords" (!gRichLostExW2.hasKeyword (gRichLostExW2.object! richId) (· == Keyword.exalted)) &&
  mustHold "p22_loseKeywords" (gRichLostExW2.hasKeyword (gRichLostExW2.object! richId) (· == Keyword.undying)) &&
  mustHold "p22_loseKeywords" ((gRichLostExW2.triggeredAbilities (gRichLostExW2.object! richId)).size == 1) &&
  mustHold "p22_loseKeywords" ((gRichLostExW2.wardCostsOn (gRichLostExW2.object! richId)) == #[ward1]) &&
  mustHold "p22_loseKeywords" ((gRichLostExW2.activatedAbilitiesOf (gRichLostExW2.object! richId)).size == 1) &&
  mustHold "p22_loseKeywords" ((gRichLostExW2.prowessTriggers (gRichLostExW2.object! richId)).size == 1) &&
  mustHold "p22_loseKeywords" ((gRichLostCyc.activatedAbilitiesOf (gRichLostCyc.object! richId)).isEmpty) &&
  mustHold "p22.block2.replay" (replayOk #[gRichLostExW2]) &&
  mustHold "p22.block2.replay" (replayOk #[gRichLostCyc]) &&
  mustHold "p22_loseKeywords" ((gRich0.activatedAbilitiesOf (gRich0.object! eqId)).size == 1) &&
  mustHold "p22_loseKeywords" (gRich0.liveObjectHasExtraKeyword (gRich0.object! eqId) (.param .equip)) &&
  mustHold "p22_loseKeywords" (!gEqLost.hasKeyword (gEqLost.object! eqId) (· == eqKw)) &&
  mustHold "p22_loseKeywords" ((gEqLost.activatedAbilitiesOf (gEqLost.object! eqId)).isEmpty) &&
  mustHold "p22_loseKeywords" (!gEqLost.liveObjectHasExtraKeyword (gEqLost.object! eqId) (.param .equip)) &&
  mustHold "p22.block2.replay" (replayOk #[gEqLost]) &&
  mustHold "p22_loseKeywords" (!gRichDupLost.hasKeyword (gRichDupLost.object! richId) (· == Keyword.undying)) &&
  mustHold "p22_loseKeywords" ((gRichDupLost.triggeredAbilities (gRichDupLost.object! richId)).size == 1) &&
  mustHold "p22_loseKeywords" ((gRichDupLost.activatedAbilitiesOf (gRichDupLost.object! richId)).isEmpty) &&
  mustHold "p22_loseKeywords" (!gRichDupLost.hasKeyword (gRichDupLost.object! eqId) (· == eqKw)) &&
  mustHold "p22_loseKeywords" ((gRichDupLost.activatedAbilitiesOf (gRichDupLost.object! eqId)).isEmpty) &&
  mustHold "p22_loseKeywords" (gRichDupRegranted.hasKeyword (gRichDupRegranted.object! richId) (· == Keyword.undying)) &&
  mustHold "p22_loseKeywords" ((gRichDupRegranted.triggeredAbilities (gRichDupRegranted.object! richId)).size == 2) &&
  mustHold "p22_loseKeywords" ((gSuspDup.currentKeywords (gSuspDup.object! suspId)) == #[susp3, susp5]) &&
  mustHold "p22_loseKeywords" ((gSuspDup.triggeredAbilities (gSuspDup.object! suspId)).size == 2) &&
  mustHold "p22_loseKeywords" ((gSuspLost3.currentKeywords (gSuspLost3.object! suspId)) == #[susp5]) &&
  mustHold "p22_loseKeywords" ((gSuspLost3.triggeredAbilities (gSuspLost3.object! suspId)).size == 1)

#guard
  let imp4 := KeywordAbility.impending 4 (CostSpec.ofGeneric 2)
  let imp2 := KeywordAbility.impending 2 (CostSpec.ofGeneric 1)
  let impDef : CardDef := {
    creature "P22 Impending" ManaCost.empty #[.avatar] 5 5 with
    types := #[.enchantment, .creature]
    keywords := #[imp4]
  }
  let gSuspLostBoth :=
    gSuspLost3.createEffect
      (.layered (.objects #[suspId]) (.abilities {} (.loseKeywords #[susp5])) .untilEndOfTurn)
      (cause := some testCause)
  let gImp0 := addPermanent g0 impDef p0 p0
  let impId := (gImp0.permanentsOf p0).find? (·.name == "P22 Impending") |>.get!.id
  let gImpGranted :=
    gImp0.createEffect
      (.layered (.objects #[impId]) (.abilities { keywords := #[imp2] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let gImpLost2 :=
    gImpGranted.applyEffect p0
      (Effect.mkSpell .permanent (Instruction.loseKeywords (.target 0) #[imp2]))
      #[Target.permanent impId]
  let gImpLostBoth :=
    gImpLost2.applyEffect p0
      (Effect.mkSpell .permanent (Instruction.loseKeywords (.target 0) #[imp4]))
      #[Target.permanent impId]
  mustHold "p22_loseKeywords" ((gSuspLostBoth.currentKeywords (gSuspLostBoth.object! suspId)).isEmpty) &&
  mustHold "p22_loseKeywords" ((gSuspLostBoth.triggeredAbilities (gSuspLostBoth.object! suspId)).isEmpty) &&
  mustHold "p22_loseKeywords" ((gImpGranted.triggeredAbilities (gImpGranted.object! impId)) == #[TriggeredAbility.impendingEndStep]) &&
  mustHold "p22_loseKeywords" (gImpLost2.hasKeyword (gImpLost2.object! impId) (· == imp4)) &&
  mustHold "p22_loseKeywords" (!gImpLost2.hasKeyword (gImpLost2.object! impId) (· == imp2)) &&
  mustHold "p22_loseKeywords" ((gImpLost2.triggeredAbilities (gImpLost2.object! impId)) == #[TriggeredAbility.impendingEndStep]) &&
  mustHold "p22_loseKeywords" (!gImpLostBoth.hasKeyword (gImpLostBoth.object! impId) (· == imp4)) &&
  mustHold "p22_loseKeywords" ((gImpLostBoth.triggeredAbilities (gImpLostBoth.object! impId)).isEmpty)

#guard
  -- 10. `orderObjects` (`onTop := true`) library owner when `chooser != p`:
  --     Inspecting opponent's top 2 cards with `chooser := .you`, `action := .none`, `rest := .topAnyOrder`
  --     targets `.library p1` and reorders `p1`'s library (leaving `p0`'s untouched) on both reorder and decline.
  let gOrd0 :=
    insertObject
      (insertObject
        (insertObject g0 mountain p0 (.library p0))
        forest p1 (.library p1))
      plains p1 (.library p1)
  let p0LibBefore := (gOrd0.player p0).library
  let p1LibBefore := (gOrd0.player p1).library
  let p1Top := p1LibBefore[p1LibBefore.size - 1]!
  let p1Second := p1LibBefore[p1LibBefore.size - 2]!
  let gOrdPrompt := gOrd0.applyEffect p0
    { body := .player (.inspectLibrary {
        source := .topCards (.matching .opponent .any) (.const 2)
        action := .none
        rest := .topAnyOrder
        chooser := .you
      }) }
    #[]
  let gOrdReordered := mustApply gOrdPrompt p0 (.choosePermanents #[p1Top, p1Second])
  let gOrdDeclined := mustApply gOrdPrompt p0 .decline
  let p1LibReordered := (gOrdReordered.player p1).library
  let p1LibDeclined := (gOrdDeclined.player p1).library
  let orderTopOwnerOk :=
    (match gOrdPrompt.pending with
     | .resolutionChoice q (.orderObjects ids (.library owner) _ true) =>
       q == p0 && owner == p1 && ids.size == 2
     | _ => false) &&
    (gOrdReordered.player p0).library == p0LibBefore &&
    p1LibReordered[p1LibReordered.size - 1]! == p1Second &&
    p1LibReordered[p1LibReordered.size - 2]! == p1Top &&
    (gOrdDeclined.player p0).library == p0LibBefore &&
    p1LibDeclined == p1LibBefore
  -- 11. CR 101.4 / 121.2c / 805.6–7: Multi-player `.drawCards` uses `apnapOrder` (shared-turn team order).
  --     With interleaved 2HG seats `(p0, p2)` active team vs `(p1, p3)` opposing team, targeting `(p1, p2)`
  --     with `gleamingSplendor` draws active teammate `p2` BEFORE opponent `p1`.
  let p2 : PlayerId := ⟨2⟩
  let p3 : PlayerId := ⟨3⟩
  let g2hg0 : Game :=
    match Start.start {
      seats := #[
        { name := "P0", deck := testRedDeck, teammate := some p2 },
        { name := "P1", deck := testGreenDeck, teammate := some p3 },
        { name := "P2", deck := testRedDeck, teammate := some p0 },
        { name := "P3", deck := testGreenDeck, teammate := some p1 }
      ]
      format := .constructed
      seed := 222
      startingPlayer := some 0
    } with
    | .ok g => keepOpeningHands g 30
    | .error e => panic! e
  let pre2hgDrawIdx := g2hg0.events.size
  let g2hgDrawn :=
    g2hg0.applyAbilityEffect p0 Catalog.gleamingSplendor.activatedAbilities[0]!.effect
      #[.player p1, .player p2] none
  let drawOrder2hg := (g2hgDrawn.events.extract pre2hgDrawIdx g2hgDrawn.events.size).filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.library _) (.hand pl) (.draw _) ..)) => some pl
    | _ => none
  let apnapDraw2hgOk := drawOrder2hg == #[p2, p1]
  mustHold "p22_orderTopOwner" orderTopOwnerOk &&
  mustHold "p22.block2.replay" (replayOk #[gOrdReordered]) &&
  mustHold "p22.block2.replay" (replayOk #[gOrdDeclined]) &&
  mustHold "p22_apnapDraw2hg" apnapDraw2hgOk &&
  mustHold "p22.block2.replay" (replayOk #[g2hgDrawn])

end Part28dG6

end Phase22Regressions

/- ### Acyclic Refactor Regressions: CR 725.2c/d Scoped SBA Yielding & Multi-Object `.turnFaceUp` Pauses -/
section AcyclicRefactorRegressions

namespace Part28dG7

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def g0 := emptyHand miniAfterDraw p0
private def bearA : CardDef := creature "Acyclic Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "Acyclic Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def leyDef : CardDef := { name := "Acyclic Repl", types := #[.enchantment] }

#guard
  -- 1. CR 725.2c/d: `resumeInterpreter` and `runSpellModesAndEmpower` yield whenever
  --    `endCombatPhaseContinue` queues `.sbaFixpoint` anywhere above `taskInsertBase`
  --    (even when earlier work sits on top of `g.tasks`), keeping later instructions
  --    and later spell modes below both `.sbaFixpoint` and `finishEndCombatPhase (sbaDone := true)`
  --    so 725.2c still sees attacking creatures and `.untilEndOfCombat` effects.
  let gC0 := readyControlledForTurn (addPermanent g0 bearA p0 p0) p0
  let doomedId := (gC0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let gC2 := mustApply (gC0.beginStep .declareAttackers) p0 (.declareAttackers #[doomedId] (some p1))
  let gCReady := gC2.createEffect
    (.layered (.objects #[doomedId]) (.ptModify 0 (-2)) .untilEndOfCombat)
  let lifeBefore := (gCReady.player p0).life
  let (gSeqYielded, _) := gCReady.withFreshTaskScope fun g =>
    let g := g.chainWork (.logMessage "PRE_END_COMBAT")
    (g.runInstruction { controller := p0 }
      (.seq #[.turn (.endPhase .combat), .life (.gain .you (.const 5))]), ())
  let gSeqDone := gSeqYielded.runUntilIdleOrPrompt 0
  let seqStepIdx? := gSeqDone.events.findIdx? fun e =>
    match e.change with
    | .rules (.turn (.stepBegan .postcombatMain _)) => true
    | _ => false
  let seqLifeIdx? := gSeqDone.events.findIdx? fun e =>
    match e.change with
    | .rules (.life (.gained q 5)) => q == p0
    | _ => false
  let seqDiedAttacking := gSeqDone.events.any fun e =>
    match e.change with
    | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _)) =>
      before.id == doomedId && before.attacking
    | _ => false
  let seqOk :=
    gSeqYielded.step == .declareAttackers &&
    (gSeqYielded.player p0).life == lifeBefore &&
    gSeqDone.step == .postcombatMain &&
    !gSeqDone.battlefield.any (·.id == doomedId) &&
    seqDiedAttacking &&
    (gSeqDone.player p0).life == lifeBefore + 5 &&
    (match seqStepIdx?, seqLifeIdx? with
     | some si, some li => si < li
     | _, _ => false)
  let modeEnd : Effect := { body := .turn (.endPhase .combat) }
  let modeGain : Effect := { body := .life (.gain .you (.const 4)) }
  let (gModeYielded, _) := gCReady.withFreshTaskScope fun g =>
    let g := g.chainWork (.logMessage "PRE_END_MODE")
    (g.runSpellModesAndEmpower p0 #[modeEnd, modeGain] #[] false false false none none, ())
  let gModeDone := gModeYielded.runUntilIdleOrPrompt 0
  let modeStepIdx? := gModeDone.events.findIdx? fun e =>
    match e.change with
    | .rules (.turn (.stepBegan .postcombatMain _)) => true
    | _ => false
  let modeLifeIdx? := gModeDone.events.findIdx? fun e =>
    match e.change with
    | .rules (.life (.gained q 4)) => q == p0
    | _ => false
  let modeDiedAttacking := gModeDone.events.any fun e =>
    match e.change with
    | .rules (.zone (.moved before _ .battlefield (.graveyard _) _ _)) =>
      before.id == doomedId && before.attacking
    | _ => false
  let modeOk :=
    gModeYielded.step == .declareAttackers &&
    (gModeYielded.player p0).life == lifeBefore &&
    gModeDone.step == .postcombatMain &&
    !gModeDone.battlefield.any (·.id == doomedId) &&
    modeDiedAttacking &&
    (gModeDone.player p0).life == lifeBefore + 4 &&
    (match modeStepIdx?, modeLifeIdx? with
     | some si, some li => si < li
     | _, _ => false)
  mustHold "acyclic_cr725_seq" seqOk &&
  mustHold "acyclic_cr725_modes" modeOk &&
  mustHold "acyclic.replay" (replayOk #[gSeqDone, gModeDone])

#guard
  -- 2. Multi-object `.turnFaceUp` runs in a single atomic batch (CR 603.2c / 704.5k / 708.10)
  --    and pauses mid-batch when turning the first permanent face up opens
  --    `Pending.chooseReplacement` (leaving the second permanent face down and later
  --    instructions suspended until the replacement resolves, then turning the second
  --    permanent face up in the same batch).
  let bearAWithCtr : CardDef :=
    { bearA with
      staticAbilities := #[.replacement none (.asTurnedFaceUpWithCounters .plusOnePlusOne (.const 1) false)] }
  let gTfu0 := addPermanent (addPermanent (addPermanent (addPermanent g0 bearAWithCtr p0 p0) bearB p0 p0) leyDef p0 p0) leyDef p0 p0
  let fd1Id := (gTfu0.permanentsOf p0).find? (·.name == bearAWithCtr.name) |>.get!.id
  let fd2Id := (gTfu0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let leys := (gTfu0.permanentsOf p0).filter (·.name == leyDef.name)
  let leyAId := leys[0]!.id
  let leyBId := leys[1]!.id
  let ridA : ReplacementId := { kind := .extraPlusOneCounter, object := some leyAId, counterKind := some .plusOnePlusOne }
  let ridB : ReplacementId := { kind := .multiplyCountersPut, object := some leyBId, counterKind := some .plusOnePlusOne }
  let gTfuReady :=
    (((setFaceDown (setFaceDown gTfu0 fd1Id true) fd2Id true).createEffect
      (.replacement {
        id := ridA, source := some leyAId, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridB, source := some leyBId, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 0 2 }) (cause := some testCause))
  let tfuLifeBefore := (gTfuReady.player p0).life
  let tfuInstr : Instruction := .seq #[
    .permanent (.turnFaceUp (.inZones .battlefield (.controlledBy .you))),
    .life (.gain .you (.const 3))
  ]
  let gTfuPaused :=
    (gTfuReady.runInstruction { controller := p0 } tfuInstr).runUntilIdleOrPrompt 0
  let gTfuDone := mustApply gTfuPaused p0 (.chooseReplacement ridA)
  let fd1Batch? := gTfuDone.events.findSome? fun
    | .rules _ (.permanent (.turnedFaceUp eo _)) _ b => if eo.id == some fd1Id then b else none
    | _ => none
  let fd2Batch? := gTfuDone.events.findSome? fun
    | .rules _ (.permanent (.turnedFaceUp eo _)) _ b => if eo.id == some fd2Id then b else none
    | _ => none
  let multiTurnFaceUpOk :=
    (match gTfuPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    !(gTfuPaused.object! fd1Id).status.faceDown &&
    (gTfuPaused.object! fd2Id).status.faceDown &&
    (gTfuPaused.player p0).life == tfuLifeBefore &&
    gTfuDone.pending == .none &&
    !(gTfuDone.object! fd1Id).status.faceDown &&
    !(gTfuDone.object! fd2Id).status.faceDown &&
    (gTfuDone.object! fd1Id).status.counterCount .plusOnePlusOne == 4 &&
    fd1Batch?.isSome && fd1Batch? == fd2Batch? &&
    (gTfuDone.player p0).life == tfuLifeBefore + 3
  mustHold "acyclic_multiTurnFaceUp" multiTurnFaceUpOk &&
  mustHold "acyclic.replay" (replayOk #[gTfuPaused, gTfuDone])

end Part28dG7

end AcyclicRefactorRegressions

/-! ### Phase 28 Regressions: pause-safe multi-object `.transform`, 4-stage CR 725.2b–d
`endCombatPhaseContinue`, simultaneous `.whileTapped` expiry, and pause-safe
`untapStepPermanents` + `exertCleared` -/
section Phase28Regressions

namespace Part28dG8

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩
private def g0 := emptyHand miniAfterDraw p0
private def g3Base := emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2
private def bearA : CardDef := creature "P28 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P28 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def wolfBack : CardDef := creature "P28 Wolf Back" (ManaCost.ofGeneric 0) #[.wolf] 3 3
private def dfcA : CardDef := { bearA with name := "P28 DFC A", otherFace := some wolfBack }
private def dfcB : CardDef := { bearB with name := "P28 DFC B", otherFace := some wolfBack }
private def copyBear1 : CardDef := creature "P28 Copy Alpha" (ManaCost.ofGeneric 2) #[.bear] 4 4
private def copyBear2 : CardDef := creature "P28 Copy Beta" (ManaCost.ofGeneric 2) #[.bear] 5 5
private def leyDef : CardDef := { name := "P28 Repl", types := #[.enchantment] }
private def hostDef : CardDef := creature "P28 Host" (ManaCost.ofGeneric 2) #[.bear] 2 2

/-- Add two competing `.entersWithExtraCounters` replacements on `p0`'s battlefield
plus an exiled creature card, returning `(g, ridA, ridB, exiledRetId)`. -/
private def setupCompetingEtbRepls (g : Game) : Game × ReplacementId × ReplacementId × ObjectId :=
  let g1 := addPermanent (addPermanent g leyDef p0 p0) leyDef p0 p0
  let leys := (g1.permanentsOf p0).filter (·.name == leyDef.name)
  let leyAId := leys[0]!.id
  let leyBId := leys[1]!.id
  let g2 := insertObject g1 bearA p0 .exile
  let exiledRetId := (g2.zoneObjects .exile).back!.id
  let ridA : ReplacementId := { kind := .entersWithExtraCounters, object := some leyAId, counterKind := some .plusOnePlusOne }
  let ridB : ReplacementId := { kind := .entersWithExtraCounters, object := some leyBId, counterKind := some .plusOnePlusOne }
  let g3 :=
    (g2.createEffect
      (.replacement {
        id := ridA, source := some leyAId, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridB, source := some leyBId, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)
  (g3, ridA, ridB, exiledRetId)

/-- Set up a 3-player board where `p2` has left the game, leaving behind a permanent
`hostId` owned by `p1` (default controller `p2`) that is controlled by `p0` via a
continuous `.control p0` effect of duration `dur` and carries `linkedExile := #[exiledRetId]`
plus two competing `.entersWithExtraCounters` replacements so expiring `dur` exiles
`hostId` under CR 800.4c and opens `Pending.chooseReplacement`. -/
private def setupDepartedControlLinkedExile (gBase : Game) (dur : EffectDuration) :
    Game × ObjectId × ReplacementId × ReplacementId × ObjectId :=
  let (g1, ridA, ridB, exiledRetId) := setupCompetingEtbRepls gBase
  let g2 := addPermanent g1 hostDef p1 p2
  let hostId := (g2.permanentsOf p2).find? (·.name == hostDef.name) |>.get!.id
  let g3 := (g2.changeObject hostId (.linkedExile #[exiledRetId])).createEffect
    (.layered (.objects #[hostId]) (.control p0) dur) (cause := some testCause)
  let g4 := g3.playerLeavesGame p2
  (g4, hostId, ridA, ridB, exiledRetId)

#guard
  -- 1. Pause-safe multi-object `.transform`: runs in a single atomic batch (CR 603.2c / 701.27 / 704.5k)
  --    and pauses mid-batch after transforming the first permanent when `.asTransformsChoose .opponent`
  --    opens `Pending.resolutionChoice`, keeping the second permanent untransformed and later `.seq`
  --    instructions suspended until the choice resolves; post-batch CR 610.3 linked-exile return still
  --    flushes cleanly after the shared batch closes and before later `.seq` instructions run.
  let wolfChooseOpp : CardDef :=
    { wolfBack with staticAbilities := #[.replacement none (.asTransformsChoose .opponent)] }
  let dfcAChoose : CardDef := { bearA with name := "P28 DFC A", otherFace := some wolfChooseOpp }
  let g1 := addPermanent (addPermanent g3Base dfcAChoose p0 p0) dfcB p0 p0
  let dfcAId := (g1.permanentsOf p0).find? (·.name == dfcAChoose.name) |>.get!.id
  let dfcBId := (g1.permanentsOf p0).find? (·.name == dfcB.name) |>.get!.id
  let (g2, ridA, _, exiledRetId) := setupCompetingEtbRepls g1
  let gReady := g2.change (.queueLinkedExile #[exiledRetId])
  let lifeBefore := (gReady.player p0).life
  let instr : Instruction := .seq #[
    .permanent (.transform (.inZones .battlefield (.controlledBy .you))),
    .life (.gain .you (.const 3))
  ]
  let gPaused := (gReady.runInstruction { controller := p0 } instr).runUntilIdleOrPrompt 0
  let gAfterOpp := mustApply gPaused p0 (.chooseMode 0)
  let gDone := mustApply gAfterOpp p0 (.chooseReplacement ridA)
  let tfABatch? := gDone.events.findSome? fun
    | .rules _ (.permanent (.transformed eo _)) _ b => if eo.id == some dfcAId then b else none
    | _ => none
  let tfBBatch? := gDone.events.findSome? fun
    | .rules _ (.permanent (.transformed eo _)) _ b => if eo.id == some dfcBId then b else none
    | _ => none
  let ok :=
    (match gPaused.pending with
     | .resolutionChoice q (.chooseOption (.chooseTransformOpponent oid opps)) =>
       q == p0 && oid == dfcAId && opps.size == 2
     | _ => false) &&
    (gPaused.object! dfcAId).status.transformed &&
    !(gPaused.object! dfcBId).status.transformed &&
    (gPaused.player p0).life == lifeBefore &&
    (match gAfterOpp.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    (gAfterOpp.object! dfcAId).status.transformed &&
    (gAfterOpp.object! dfcBId).status.transformed &&
    (gAfterOpp.object! dfcAId).status.chosenPlayer == some p1 &&
    (gAfterOpp.player p0).life == lifeBefore &&
    gDone.pending == .none &&
    (gDone.object! dfcAId).status.transformed &&
    (gDone.object! dfcBId).status.transformed &&
    tfABatch?.isSome && tfABatch? == tfBBatch? &&
    (gDone.followMovedToZone? exiledRetId (· == .battlefield)).isSome &&
    (gDone.player p0).life == lifeBefore + 3
  mustHold "p28_multiTransformPause" ok &&
  mustHold "p28_multiTransformPause.replay" (replayOk #[gPaused, gAfterOpp, gDone])

#guard
  -- 2. CR 725.2b pause-safe stack `ceaseToExist`: pausing during `ceaseToExist` of a
  --    non-card stack object suspends exiling the remaining stack card and `.sbaFixpoint`
  --    until the replacement resolves.
  let g1 := (g3Base.beginStep .declareAttackers).change (.pending .none)
  let (g2, spellObj) := g1.allocObject bearA p0 .stack (some p0)
  let g3 := g2.change (.pushStack { objectId := spellObj.id, controller := p0, targets := #[] })
  let (g4, copyObj) := g3.allocObject bearB p0 .stack (some p0) (abilityEffect := some { body := .noop })
  let g5 := g4.change (.pushStack { objectId := copyObj.id, controller := p0, targets := #[] })
  let (g6, _, ridA, _, exiledRetId) := setupDepartedControlLinkedExile g5 (.whileInZone copyObj.id .stack)
  let lifeBefore := (g6.player p0).life
  let instr : Instruction := .seq #[
    .turn (.endPhase .combat),
    .life (.gain .you (.const 2))
  ]
  let gPaused := (g6.runInstruction { controller := p0 } instr).runUntilIdleOrPrompt 0
  let gDone := mustApply gPaused p0 (.chooseReplacement ridA)
  let ok :=
    g6.pending == .none &&
    (match gPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    (gPaused.findObject? copyObj.id).isNone &&
    (gPaused.findObject? spellObj.id).any (·.zone == .stack) &&
    gPaused.step == .declareAttackers &&
    (gPaused.player p0).life == lifeBefore &&
    gDone.pending == .none &&
    (gDone.followMovedToZone? spellObj.id (· == .exile)).isSome &&
    (gDone.followMovedToZone? exiledRetId (· == .battlefield)).isSome &&
    gDone.step == .postcombatMain &&
    (gDone.player p0).life == lifeBefore + 2
  mustHold "p28_cr725_ceaseToExistPause" ok &&
  mustHold "p28_cr725_ceaseToExistPause.replay" (replayOk #[gPaused, gDone])

#guard
  -- 3. CR 725.2d simultaneous combat-end expiry: `.untilEndOfCombat`,
  --    `.untilEndOfStepOrPhase (.phase .combat)`, and `.untilEndOfStepOrPhase (.step g.step)`
  --    all expire simultaneously (collapsing stacked copy logs and including phased-out
  --    permanents), preserving adventure/whileExiled play-from-exile permissions, and pausing
  --    before `emptyManaPools` / phase-step transition when expiry opens `g.sbaPaused`.
  let g1 := ((g3Base.beginStep .declareAttackers).change (.pending .none)).addMana p0 .colorless 2
  let g2 := addPermanent (addPermanent g1 bearA p0 p0) bearB p0 p0
  let copyTargetId := (g2.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let phasedId := (g2.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let g3 := g2.phaseOut (g2.object! phasedId) (cause := some testCause)
  let (g4, exNorm) := g3.allocObject bearA p0 .exile
  let (g5, exAdv) := g4.allocObject bearA p0 .exile
  let (g6, exWhile) := g5.allocObject bearA p0 .exile
  let (g7, _, ridA, _, exiledRetId) := setupDepartedControlLinkedExile g6 .untilEndOfCombat
  let gReady :=
    ((((((g7.createEffect (.layered (.objects #[copyTargetId]) (.copy copyBear1) .untilEndOfCombat) (cause := some testCause))
      |>.createEffect (.layered (.objects #[copyTargetId]) (.copy copyBear2) (.untilEndOfStepOrPhase (.phase .combat))) (cause := some testCause))
      |>.createEffect (.layered (.objects #[phasedId]) (.ptModify 3 0) (.untilEndOfStepOrPhase (.step .declareAttackers))) (cause := some testCause))
      |>.createEffect (.permission (some p0) (.playFromExile exNorm.id { player := p0 }) .untilEndOfCombat) (cause := some testCause))
      |>.createEffect (.permission (some p0) (.playFromExile exAdv.id { player := p0, fromAdventure := true }) .untilEndOfCombat) (cause := some testCause))
      |>.createEffect (.permission (some p0) (.playFromExile exWhile.id { player := p0, whileExiled := true }) .untilEndOfCombat) (cause := some testCause))
  let logBefore := gReady.log.size
  let gPaused := (gReady.runInstruction { controller := p0 } (.turn (.endPhase .combat))).runUntilIdleOrPrompt 0
  let gDone := mustApply gPaused p0 (.chooseReplacement ridA)
  let copyEndLogs := (gDone.log.extract logBefore gDone.log.size).filter (fun s => s.contains "is no longer a copy")
  let ok :=
    gReady.pending == .none &&
    (match gPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    !(gPaused.player p0).manaPool.units.isEmpty &&
    gPaused.step == .declareAttackers &&
    !gPaused.hasActiveCopy (gPaused.object! copyTargetId) &&
    !gPaused.activeEffects.any (fun (_, e) => e.duration == .untilEndOfStepOrPhase (.step .declareAttackers)) &&
    (gPaused.playPermissionOf? (gPaused.object! exNorm.id)).isNone &&
    (gPaused.playPermissionOf? (gPaused.object! exAdv.id)).isSome &&
    (gPaused.playPermissionOf? (gPaused.object! exWhile.id)).isSome &&
    gDone.pending == .none &&
    (gDone.player p0).manaPool.units.isEmpty &&
    gDone.step == .postcombatMain &&
    copyEndLogs.size == 1 &&
    (gDone.followMovedToZone? exiledRetId (· == .battlefield)).isSome &&
    (gDone.playPermissionOf? (gDone.object! exAdv.id)).isSome &&
    (gDone.playPermissionOf? (gDone.object! exWhile.id)).isSome
  mustHold "p28_cr725_simultaneousCombatExpiry" ok &&
  mustHold "p28_cr725_simultaneousCombatExpiry.replay" (replayOk #[gPaused, gDone])

#guard
  -- 4. CR 725.2d phase-begin expiry yielding before `stepped` (preserving `nextStep`
  --    across `phaseBegan` decrementing `additionalCombatPhases`) and step-begin expiry
  --    on `nextStep`.
  let g1a := (g3Base.beginStep .declareAttackers).change (.pending .none)
  let g1 := g1a.record (GameEvent.extraPhaseAdded g1a.turnNumber .combat .current (cause := testCause))
  let g2 := addPermanent g1 bearA p0 p0
  let buffId := (g2.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let (g3, _, ridA, _, exiledRetId) := setupDepartedControlLinkedExile g2 (.untilStepOrPhase (.phase .combat))
  let gReady := g3.createEffect
    (.layered (.objects #[buffId]) (.ptModify 4 0) (.untilStepOrPhase (.step .beginningOfCombat)))
    (cause := some testCause)
  let gPaused := (gReady.runInstruction { controller := p0 } (.turn (.endPhase .combat))).runUntilIdleOrPrompt 0
  let gDone := mustApply gPaused p0 (.chooseReplacement ridA)
  let ok :=
    gReady.pending == .none &&
    (match gPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    gPaused.additionalCombatPhases == 0 &&
    gPaused.step == .declareAttackers &&
    !gPaused.activeEffects.any (fun (_, e) => e.duration == .untilStepOrPhase (.phase .combat)) &&
    gPaused.activeEffects.any (fun (_, e) => e.duration == .untilStepOrPhase (.step .beginningOfCombat)) &&
    gDone.pending == .none &&
    gDone.step == .beginningOfCombat &&
    !gDone.activeEffects.any (fun (_, e) => e.duration == .untilStepOrPhase (.step .beginningOfCombat)) &&
    (gDone.followMovedToZone? exiledRetId (· == .battlefield)).isSome
  mustHold "p28_cr725_phaseAndStepBeginExpiry" ok &&
  mustHold "p28_cr725_phaseAndStepBeginExpiry.replay" (replayOk #[gPaused, gDone])

private def mkUntapBoard28 : Game × ObjectId × ObjectId × ObjectId :=
  let g1 := addPermanent (addPermanent (addPermanent g3Base bearA p0 p0) bearB p0 p0)
    (creature "P28 Exerted" (ManaCost.ofGeneric 2) #[.bear] 2 2) p0 p0
  let srcId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let otherId := (g1.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let exertId := (g1.permanentsOf p0).find? (·.name == "P28 Exerted") |>.get!.id
  let g2a := g1.becomeTapped (g1.object! srcId) (cause := some testCause)
  let g2b := g2a.becomeTapped (g2a.object! otherId) (cause := some testCause)
  let g2 := g2b.record (GameEvent.exerted g2b.turnNumber (g2b.snapshot (g2b.object! exertId)) p0 (cause := testCause))
  (g2, srcId, otherId, exertId)

#guard
  -- 5a. Simultaneous stacked `.whileTapped` copy collapse + mid-list untap-expiry pause.
  let (gA0, srcA, otherA, exertA) := mkUntapBoard28
  let (gA1, _, ridA, _, exRetA) := setupDepartedControlLinkedExile gA0 (.whileTapped srcA)
  let gAReady :=
    (gA1.createEffect (.layered (.objects #[otherA]) (.copy copyBear1) (.whileTapped srcA)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[otherA]) (.copy copyBear2) (.whileTapped srcA)) (cause := some testCause)
  let logA0 := gAReady.log.size
  let gAPaused := (gAReady.untapStepPermanents #[srcA, otherA]).runUntilIdleOrPrompt 0
  let gADone := mustApply gAPaused p0 (.chooseReplacement ridA)
  let copyLogsA := (gADone.log.extract logA0 gADone.log.size).filter (fun s => s.contains "is no longer a copy")
  let okA :=
    (match gAPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    !(gAPaused.object! srcA).status.tapped &&
    (gAPaused.object! otherA).status.tapped &&
    (gAPaused.object! exertA).status.exertedUntilNextUntapOf.contains p0 &&
    gADone.pending == .none &&
    !(gADone.object! otherA).status.tapped &&
    !(gADone.object! exertA).status.exertedUntilNextUntapOf.contains p0 &&
    copyLogsA.size == 1 &&
    (gADone.followMovedToZone? exRetA (· == .battlefield)).isSome
  mustHold "p28_whileTappedAndUntapMidPause" okA &&
  mustHold "p28_untapA.replay" (replayOk #[gAPaused, gADone])

#guard
  -- 5b. Last-permanent untap-expiry pause still clears exert on resume (`rest = #[]`).
  let (gB0, srcB, _, exertB) := mkUntapBoard28
  let (gB1, _, ridB, _, _) := setupDepartedControlLinkedExile gB0 (.whileTapped srcB)
  let gBPaused := (gB1.untapStepPermanents #[srcB]).runUntilIdleOrPrompt 0
  let gBDone := mustApply gBPaused p0 (.chooseReplacement ridB)
  let okB :=
    (match gBPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    (gBPaused.object! exertB).status.exertedUntilNextUntapOf.contains p0 &&
    gBDone.pending == .none &&
    !(gBDone.object! exertB).status.exertedUntilNextUntapOf.contains p0
  mustHold "p28_untapLastExpiryClearsExert" okB &&
  mustHold "p28_untapB.replay" (replayOk #[gBPaused, gBDone])

#guard
  -- 5c. Last-permanent stun-counter post-removal pause still clears exert on resume (`rest = #[]`).
  let (gC0, srcC, _, exertC) := mkUntapBoard28
  let gC1 := gC0.recordPutCounters srcC .stun 1 (byPlayer := some p0) (cause := some testCause)
  let (gC2, _, ridC, _, _) := setupDepartedControlLinkedExile gC1 (.whileSourceHasCounter srcC .stun)
  let gCPaused := (gC2.untapStepPermanents #[srcC]).runUntilIdleOrPrompt 0
  let gCDone := mustApply gCPaused p0 (.chooseReplacement ridC)
  let okC :=
    (match gCPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    (gCPaused.object! srcC).status.stun == 0 &&
    (gCPaused.object! exertC).status.exertedUntilNextUntapOf.contains p0 &&
    gCDone.pending == .none &&
    !(gCDone.object! exertC).status.exertedUntilNextUntapOf.contains p0
  mustHold "p28_untapLastStunClearsExert" okC &&
  mustHold "p28_untapC.replay" (replayOk #[gCPaused, gCDone])

end Part28dG8

end Phase28Regressions

/-! ### Phase 29 Regressions (Defect #36): `.whileTapped` `coDepartingIds`, `playerLeavesTheGame`,
and historical `objectTappedAt`/`durationActiveAt`, plus `Game.drawPaused` `replaceDraw`
pause-safety across multi-player `.drawCards`, `beginRecruit`, and `applyConnive`/`finishConniveDraws` -/
section Phase29Regressions

namespace Part29G1

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩
private def g3Base := emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2
private def bearA : CardDef := creature "P29 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P29 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearC : CardDef := creature "P29 Bear C" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def copyBear : CardDef := creature "P29 Copy Wolf" (ManaCost.ofGeneric 3) #[.wolf] 4 4
private def abundanceDef : CardDef := {
  name := "P29 Abundance"
  types := #[.enchantment]
  staticAbilities := #[.replacement none (.replaceDrawWithRevealUntil .you true)]
}
private def extraConniveDef : CardDef := {
  name := "P29 Extra Connive"
  types := #[.enchantment]
  staticAbilities := #[.replacement none (.extraDrawOnConnive .you { zones := .battlefield, pred := .anyObject } 1)]
}

#guard
  -- 1. `.whileTapped` in `Expiry.Core.coDepartingIds`: departing tapped anchor includes
  --    co-departing `.control`, `.copy`, and `.commandEmblem` dependents (plus emblem-anchored
  --    dependents via `expandEmblemSources`) and suppresses spurious copy/control-reversion logs.
  let g1 := addPermanent (addPermanent (addPermanent g3Base bearA p0 p0) bearB p2 p1) bearC p2 p1
  let srcId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let dep1Id := (g1.permanentsOf p1).find? (·.name == bearB.name) |>.get!.id
  let dep2Id := (g1.permanentsOf p1).find? (·.name == bearC.name) |>.get!.id
  let g2 := g1.becomeTapped (g1.object! srcId) (cause := some testCause)
  let g3 := g2.createCommandObject p0 { name := "P29 Tap Emblem", types := #[] }
  let embId := (g3.objects.find? (·.name == "P29 Tap Emblem")).get!.id
  let g4 :=
    ((((g3.createEffect (.gameRule (.commandEmblem embId) (.whileTapped srcId)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[dep1Id]) (.control p0) (.whileTapped srcId)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[dep1Id]) (.copy copyBear) (.whileTapped srcId)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[dep2Id]) (.control p0) (.whileInZone embId .command)) (cause := some testCause))
  let gP1Left := g4.playerLeavesGame p1
  let coDeps := gP1Left.coDepartingIds #[srcId]
  let logBefore := gP1Left.log.size
  let (gAfter, _) := gP1Left.move srcId (.graveyard p0) none (cause := some testCause)
  let newLogs := gAfter.log.extract logBefore gAfter.log.size
  let ok :=
    (gP1Left.findObject? dep1Id).any (·.isOnBattlefield) &&
    (gP1Left.findObject? dep2Id).any (·.isOnBattlefield) &&
    coDeps.contains srcId &&
    coDeps.contains embId &&
    coDeps.contains dep1Id &&
    coDeps.contains dep2Id &&
    (gAfter.findObject? embId).isNone &&
    (gAfter.followMovedToZone? dep1Id (· == .exile)).isSome &&
    (gAfter.followMovedToZone? dep2Id (· == .exile)).isSome &&
    !newLogs.any (fun s => s.contains "is no longer a copy") &&
    !newLogs.any (fun s => s.contains "returns to")
  mustHold "p29_whileTappedCoDeparting" ok &&
  mustHold "p29_whileTappedCoDeparting.replay" (replayOk #[gP1Left, gAfter])

#guard
  -- 2. `.whileTapped` in `Leaving.PlayerLeave.playerLeavesTheGame` (`seedEmbs` and `preExpireLeave`):
  --    a departing player's tapped battlefield permanent expires `.whileTapped` command emblems
  --    (even when owned by another player) and `.whileTapped` copy effects on surviving permanents.
  let g1 := addPermanent (addPermanent g3Base bearA p1 p1) bearB p0 p0
  let srcId := (g1.permanentsOf p1).find? (·.name == bearA.name) |>.get!.id
  let p0BearId := (g1.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let g2 := g1.becomeTapped (g1.object! srcId) (cause := some testCause)
  let g3 := g2.createCommandObject p0 { name := "P29 P1-Anchored Emblem", types := #[] }
  let embId := (g3.objects.find? (·.name == "P29 P1-Anchored Emblem")).get!.id
  let gReady :=
    (g3.createEffect (.gameRule (.commandEmblem embId) (.whileTapped srcId)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[p0BearId]) (.copy copyBear) (.whileTapped srcId)) (cause := some testCause)
  let gAfter := gReady.concede p1
  let ok :=
    gReady.hasActiveCopy (gReady.object! p0BearId) &&
    gReady.name (gReady.object! p0BearId) == copyBear.name &&
    (gAfter.findObject? embId).isNone &&
    !gAfter.hasActiveCopy (gAfter.object! p0BearId) &&
    gAfter.name (gAfter.object! p0BearId) == bearB.name &&
    !gAfter.activeEffects.any (fun (_, e) => e.duration == .whileTapped srcId)
  mustHold "p29_whileTappedPlayerLeaves" ok &&
  mustHold "p29_whileTappedPlayerLeaves.replay" (replayOk #[gReady, gAfter])

#guard
  -- 3. Historical `objectTappedAt` / `durationActiveAt` / `durationActiveContinuouslySince`
  --    for `.whileTapped src` across untap, departure, retap, and continuous stay-tapped windows.
  let g1 := addPermanent g3Base bearA p0 p0
  let srcId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let idxUntapped := g1.events.size
  let gTapped := g1.becomeTapped (g1.object! srcId) (cause := some testCause)
  let idxTapped := gTapped.events.size
  let gUntapped := gTapped.untapPermanent (gTapped.object! srcId) (cause := some testCause)
  let (gLeft, _) := gTapped.move srcId (.graveyard p0) none (cause := some testCause)
  let gRetapped := gUntapped.becomeTapped (gUntapped.object! srcId) (cause := some testCause)
  let idxRetapped := gRetapped.events.size
  let gStayTapped := gRetapped.gainLife p0 1 (cause := some testCause)
  let ok :=
    -- After untap: historical at `idxTapped` was true, live & continuous false; at `idxUntapped` false.
    gUntapped.objectTappedAt srcId idxTapped &&
    gUntapped.durationActiveAt (.whileTapped srcId) idxTapped &&
    !gUntapped.durationActive (.whileTapped srcId) &&
    !gUntapped.durationActiveContinuouslySince (.whileTapped srcId) idxTapped &&
    !gUntapped.objectTappedAt srcId idxUntapped &&
    !gUntapped.durationActiveAt (.whileTapped srcId) idxUntapped &&
    -- After departure: historical at `idxTapped` was true, live & continuous false.
    gLeft.objectTappedAt srcId idxTapped &&
    gLeft.durationActiveAt (.whileTapped srcId) idxTapped &&
    !gLeft.durationActive (.whileTapped srcId) &&
    !gLeft.durationActiveContinuouslySince (.whileTapped srcId) idxTapped &&
    -- After retap: live true, historical at `idxUntapped` false, continuous from `idxTapped` false.
    gRetapped.durationActive (.whileTapped srcId) &&
    !gRetapped.durationActiveAt (.whileTapped srcId) idxUntapped &&
    !gRetapped.durationActiveContinuouslySince (.whileTapped srcId) idxUntapped &&
    gRetapped.durationActiveAt (.whileTapped srcId) idxTapped &&
    !gRetapped.durationActiveContinuouslySince (.whileTapped srcId) idxTapped &&
    -- Stays tapped continuously after `idxRetapped`: both true.
    gStayTapped.durationActiveAt (.whileTapped srcId) idxRetapped &&
    gStayTapped.durationActiveContinuouslySince (.whileTapped srcId) idxRetapped
  mustHold "p29_whileTappedHistory" ok &&
  mustHold "p29_whileTappedHistory.replay" (replayOk #[gUntapped, gLeft, gStayTapped])

#guard
  -- 4. `Game.drawPaused` across multi-player `.drawCards` (`Interpreter.Player`) under
  --    `.replaceDrawWithRevealUntil` (preserving APNAP order without clobbering `g.pending`),
  --    plus direct `g.draw` under an unrelated proposal prompt (no false pause).
  let g1 := addPermanent (g3Base.change (.pending .none)) abundanceDef p0 p0
  let g2 := insertObject (insertObject (insertObject (insertObject g1 forest p0 (.library p0))
    bearA p0 (.library p0)) bearB p1 (.library p1)) bearC p2 (.library p2)
  let h0Before := (g2.player p0).hand.size
  let h1Before := (g2.player p1).hand.size
  let h2Before := (g2.player p2).hand.size
  let gPaused := (g2.runInstruction { controller := p0 } (.player (.drawCards .eachPlayer (.const 1)))).runUntilIdleOrPrompt 0
  let isReplaceDrawP0 : Bool :=
    match gPaused.pending with
    | .resolutionChoice q (.chooseOption (.mode (.replaceDraw ..) _ _)) => q == p0
    | _ => false
  let gDone := mustApply gPaused p0 (.chooseMode 0)
  -- Direct `g.draw` under unrelated `.activateManaAbilities p0` prompt draws all cards without pausing:
  let gProp0 := (insertObject (insertObject g3Base bearA p0 (.library p0)) bearB p0 (.library p0)).change (.pending (.activateManaAbilities p0))
  let gPropDrew := gProp0.draw p0 2
  let ok :=
    gPaused.drawPaused &&
    !gPaused.sbaPaused &&
    isReplaceDrawP0 &&
    (gPaused.player p0).hand.size == h0Before &&
    (gPaused.player p1).hand.size == h1Before &&
    (gPaused.player p2).hand.size == h2Before &&
    gDone.pending == .none &&
    (gDone.player p0).hand.size == h0Before + 1 &&
    (gDone.player p1).hand.size == h1Before + 1 &&
    (gDone.player p2).hand.size == h2Before + 1 &&
    !gProp0.drawPaused &&
    gPropDrew.pending == .activateManaAbilities p0 &&
    gPropDrew.tasks.isEmpty &&
    (gPropDrew.player p0).hand.size == 2
  mustHold "p29_replaceDrawMultiPlayerAndDirect" ok &&
  mustHold "p29_replaceDrawMultiPlayerAndDirect.replay" (replayOk #[gPaused, gDone, gPropDrew])

#guard
  -- 5. `Library.beginRecruit` under `.replaceDrawWithRevealUntil`: pauses on `replaceDraw`
  --    without clobbering `g.pending` with recruit discard, then opens recruit discard on resume
  --    and creates a 1/1 Human Soldier token when a nonland card is discarded.
  let g1 := addPermanent (g3Base.change (.pending .none)) abundanceDef p0 p0
  let g2 := insertObject (insertObject g1 bearA p0 (.library p0)) forest p0 (.library p0)
  let gPaused := (g2.beginRecruit p0).runUntilIdleOrPrompt 0
  let isReplaceDraw : Bool :=
    match gPaused.pending with
    | .resolutionChoice q (.chooseOption (.mode (.replaceDraw ..) _ _)) => q == p0
    | _ => false
  let gDiscard := mustApply gPaused p0 (.chooseMode 1)
  let isRecruitDiscard : Bool :=
    match gDiscard.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 && spec.action == .discardChain #[] true
    | _ => false
  let drawnId := (gDiscard.player p0).hand.back!
  let gDone := mustApply gDiscard p0 (.choosePermanents #[drawnId])
  let ok :=
    gPaused.drawPaused &&
    isReplaceDraw &&
    (gPaused.player p0).hand.isEmpty &&
    isRecruitDiscard &&
    (gDiscard.player p0).hand.size == 1 &&
    gDone.pending == .none &&
    (gDone.player p0).hand.isEmpty &&
    (gDone.permanentsOf p0).any (fun o => o.printed.isToken && gDone.hasSubtype o .soldier)
  mustHold "p29_replaceDrawRecruit" ok &&
  mustHold "p29_replaceDrawRecruit.replay" (replayOk #[gPaused, gDiscard, gDone])

#guard
  -- 6. `SacrificeDiscard.applyConnive` / `finishConniveDraws` under `.replaceDrawWithRevealUntil`
  --    plus `.extraDrawOnConnive`: pauses cleanly on both the primary and extra connive draws
  --    without clobbering `g.pending`, then opens connive discard and puts a +1/+1 counter.
  let g1 := addPermanent (addPermanent (addPermanent (g3Base.change (.pending .none))
    bearC p0 p0) abundanceDef p0 p0) extraConniveDef p0 p0
  let conniverId := (g1.permanentsOf p0).find? (·.name == bearC.name) |>.get!.id
  let g2 := insertObject (insertObject (insertObject g1 bearA p0 (.library p0))
    bearB p0 (.library p0)) forest p0 (.library p0)
  let gP1 := (g2.applyConnive p0 (some conniverId)).runUntilIdleOrPrompt 0
  let isReplaceDraw (g : Game) : Bool :=
    match g.pending with
    | .resolutionChoice q (.chooseOption (.mode (.replaceDraw ..) _ _)) => q == p0
    | _ => false
  let gP2 := mustApply gP1 p0 (.chooseMode 1)
  let gDisc := mustApply gP2 p0 (.chooseMode 1)
  let isConniveDiscard : Bool :=
    match gDisc.pending with
    | .resolutionChoice q (.chooseObjects spec) => q == p0 && spec.candidates.size == 2
    | _ => false
  let discId := (gDisc.player p0).hand[0]!
  let gDone := mustApply gDisc p0 (.choosePermanents #[discId])
  let ok :=
    gP1.drawPaused &&
    isReplaceDraw gP1 &&
    (gP1.player p0).hand.isEmpty &&
    gP2.drawPaused &&
    isReplaceDraw gP2 &&
    (gP2.player p0).hand.size == 1 &&
    isConniveDiscard &&
    (gDisc.player p0).hand.size == 2 &&
    gDone.pending == .none &&
    (gDone.player p0).hand.size == 1 &&
    (gDone.object! conniverId).status.counters.count .plusOnePlusOne == 1
  mustHold "p29_replaceDrawConnive" ok &&
  mustHold "p29_replaceDrawConnive.replay" (replayOk #[gP1, gP2, gDisc, gDone])

end Part29G1

end Phase29Regressions

end Mtg.Engine.EventTests.Shard1_2

-- Merged from Part28i.lean
namespace Mtg.Engine.EventTests.Shard1_3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 30 Regressions (Defect #37): `.whileControlledBy` & `.whilePlayerHasCounter`
expiry/co-departure/player-leave/historical/protection/installation/proposal-reversal parity,
`.attachAuraToPlayer` departure continuation, and pause-safe APNAP multi-creature `.connive`
& multi-player `.amass` execution -/
section Phase30Regressions

namespace Part30G1

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩
private def g3Base := emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2
private def g2Base := emptyHand (emptyHand miniAfterDraw p0) p1

private def bearA : CardDef := creature "P30 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P30 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearC : CardDef := creature "P30 Bear C" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearD : CardDef := creature "P30 Bear D" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearE : CardDef := creature "P30 Bear E" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def copyWolf1 : CardDef := creature "P30 Wolf One" (ManaCost.ofGeneric 3) #[.wolf] 3 3
private def copyWolf2 : CardDef := creature "P30 Wolf Two" (ManaCost.ofGeneric 4) #[.wolf] 4 4

#guard
  -- 1. Simultaneous `.whileControlledBy` expiry via `reconcileControlWithSnapshotWith`
  --    (including `restoreCopiesWhereWith` preserving `preRef` control state so stacked
  --    copies collapse into 1 copy-end log, command emblem cessation, CR 800.4c exile of
  --    departed-default-controller permanent, and chained `.whileControlledBy` control loss).
  let g1 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g3Base
    bearA p0 p0) bearB p0 p0) bearC p0 p2) bearD p1 p1) bearE p1 p1
  let aId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let bId := (g1.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let cId := (g1.permanentsOf p2).find? (·.name == bearC.name) |>.get!.id
  let dId := (g1.permanentsOf p1).find? (·.name == bearD.name) |>.get!.id
  let eId := (g1.permanentsOf p1).find? (·.name == bearE.name) |>.get!.id
  let g2 := g1.createCommandObject p0 { name := "P30 Ctrl Emblem", types := #[] }
  let embId := (g2.objects.find? (·.name == "P30 Ctrl Emblem")).get!.id
  let g3 :=
    ((((((g2.createEffect (.layered (.objects #[bId]) (.copy copyWolf1) (.whileControlledBy aId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[bId]) (.copy copyWolf2) (.whileControlledBy aId p0)) (cause := some testCause))
      |>.createEffect (.gameRule (.commandEmblem embId) (.whileControlledBy aId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[cId]) (.control p0) (.whileControlledBy aId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[dId]) (.control p0) (.whileControlledBy aId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[eId]) (.control p0) (.whileControlledBy dId p0)) (cause := some testCause))
  let gP2Left := g3.playerLeavesGame p2
  let logBefore := gP2Left.log.size
  -- p1 steals bearA -> p0 loses control of bearA -> all `.whileControlledBy aId p0` AND chained
  -- `.whileControlledBy dId p0` expire simultaneously in one reconciliation pass.
  let gAfter := gP2Left.createEffect
    (.layered (.objects #[aId]) (.control p1) .indefinite)
    (cause := some testCause)
  let newLogs := gAfter.log.extract logBefore gAfter.log.size
  let copyLogs := newLogs.filter (fun s => s.contains "is no longer a copy")
  let ok :=
    (gP2Left.findObject? cId).any (·.isOnBattlefield) &&
    gP2Left.name (gP2Left.object! bId) == copyWolf2.name &&
    gP2Left.controllerOf (gP2Left.object! dId) == some p0 &&
    gP2Left.controllerOf (gP2Left.object! eId) == some p0 &&
    gAfter.controllerOf (gAfter.object! aId) == some p1 &&
    gAfter.name (gAfter.object! bId) == bearB.name &&
    copyLogs.size == 1 &&
    newLogs.any (fun s => s.contains "P30 Ctrl Emblem ends") &&
    (gAfter.findObject? embId).isNone &&
    (gAfter.followMovedToZone? cId (· == .exile)).isSome &&
    !newLogs.any (fun s => s.contains s!"{bearC.name} returns to") &&
    gAfter.controllerOf (gAfter.object! dId) == some p1 &&
    gAfter.controllerOf (gAfter.object! eId) == some p1 &&
    !gAfter.activeEffects.any (fun (_, e) =>
      e.duration == .whileControlledBy aId p0 || e.duration == .whileControlledBy dId p0)
  mustHold "p30_whileControlledBySimultaneousReconcile" ok &&
  mustHold "p30_whileControlledBySimultaneousReconcile.replay" (replayOk #[gP2Left, gAfter])

#guard
  -- 2. `.whileControlledBy` in `coDepartingIds`, `effectExpiresWithLeavingObj` / leaving move,
  --    `EffectQueries.{controlUntilSourceLeaves,copyUntilSourceLeaves}`,
  --    `Layer6.resolveGrantedProtectionKw`, and `Leaving.PlayerLeave` (departing controller `ctrl == p`).
  let g1 := insertObject (addPermanent (addPermanent g3Base bearB p2 p1) bearC p0 p0)
    bearA p0 .battlefield (some p0) { chosenColor := some .red }
  let srcId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let depId := (g1.permanentsOf p1).find? (·.name == bearB.name) |>.get!.id
  let protId := (g1.permanentsOf p0).find? (·.name == bearC.name) |>.get!.id
  let g2 := g1.createCommandObject p0 { name := "P30 WCB Emb", types := #[] }
  let embId := (g2.objects.find? (·.name == "P30 WCB Emb")).get!.id
  let g3 :=
    ((((g2.createEffect (.gameRule (.commandEmblem embId) (.whileControlledBy srcId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[depId]) (.control p0) (.whileControlledBy srcId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[depId]) (.copy copyWolf1) (.whileControlledBy srcId p0)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[protId])
        (.abilities { keywords := #[.protection (.color .chosenOnSource)] } .none)
        (.whileControlledBy srcId p0)) (cause := some (.gameRule .continuousEffect)))
  let gP1Left := g3.playerLeavesGame p1
  let coDeps := gP1Left.coDepartingIds #[srcId]
  let hasRedProt := gP1Left.hasKeyword (gP1Left.object! protId) (· == .protection (.color (.literal .red)))
  let ctrlSrc := gP1Left.controlUntilSourceLeaves (gP1Left.object! depId)
  let copySrc := gP1Left.copyUntilSourceLeaves (gP1Left.object! depId)
  let logBefore := gP1Left.log.size
  let (gMoved, _) := gP1Left.move srcId (.graveyard p0) none (cause := some testCause)
  let moveLogs := gMoved.log.extract logBefore gMoved.log.size
  -- Departing controller `ctrl == p1` (anchor owned by surviving p0, emblem owned by p0):
  let gL0 := addPermanent (addPermanent g3Base bearA p0 p0) bearB p0 p0
  let lSrc := (gL0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let lTarget := (gL0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let gL1 := gL0.createCommandObject p0 { name := "P30 P1Ctrl Emb", types := #[] }
  let lEmb := (gL1.objects.find? (·.name == "P30 P1Ctrl Emb")).get!.id
  let gL2 :=
    ((((gL1.createEffect (.layered (.objects #[lSrc]) (.control p1) .indefinite) (cause := some testCause))
      |>.createEffect (.gameRule (.commandEmblem lEmb) (.whileControlledBy lSrc p1)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[lTarget]) (.copy copyWolf1) (.whileControlledBy lSrc p1)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[lTarget]) (.abilities { keywords := #[Keyword.flying] } .none) (.whileControlledBy lSrc p1)) (cause := some testCause))
  let gLAfter := gL2.concede p1
  let ok :=
    hasRedProt &&
    ctrlSrc == some srcId &&
    copySrc == some srcId &&
    coDeps.contains srcId &&
    coDeps.contains embId &&
    coDeps.contains depId &&
    (gMoved.findObject? embId).isNone &&
    (gMoved.followMovedToZone? depId (· == .exile)).isSome &&
    !moveLogs.any (fun s => s.contains "is no longer a copy") &&
    !moveLogs.any (fun s => s.contains "returns to") &&
    !gMoved.hasKeyword (gMoved.object! protId) (· == .protection (.color (.literal .red))) &&
    gL2.hasActiveCopy (gL2.object! lTarget) &&
    gL2.hasKeyword (gL2.object! lTarget) (· == Keyword.flying) &&
    (gLAfter.findObject? lEmb).isNone &&
    !gLAfter.hasActiveCopy (gLAfter.object! lTarget) &&
    !gLAfter.hasKeyword (gLAfter.object! lTarget) (· == Keyword.flying) &&
    !gLAfter.activeEffects.any (fun (_, e) => e.duration == .whileControlledBy lSrc p1)
  mustHold "p30_whileControlledByCoDepartingAndLeaving" ok &&
  mustHold "p30_whileControlledByCoDepartingAndLeaving.replay" (replayOk #[gP1Left, gMoved, gLAfter])

#guard
  -- 3. Historical `objectControllerAt?` / `playerStillInGameAt` / `durationActiveAt` /
  --    `durationActiveContinuouslySince` for `.whileControlledBy` and `.whilePlayerHasCounter`.
  let g1 := addPermanent g3Base bearA p0 p0
  let srcId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let idxP0 := g1.events.size
  let gStolen := g1.createEffect (.layered (.objects #[srcId]) (.control p1) .indefinite) (cause := some testCause)
  let idxP1 := gStolen.events.size
  let stealEid := gStolen.activeEffects.back!.1
  let gReverted := gStolen.expireEffectById stealEid (cause := some testCause)
  let idxReverted := gReverted.events.size
  let gStayP0 := gReverted.gainLife p0 1 (cause := some testCause)
  -- Phase out and phase back in interrupts `durationActiveContinuouslySince`:
  let gPhOut := gReverted.phaseOut (gReverted.object! srcId) (cause := some testCause)
  let gPhIn := gPhOut.phaseIn (gPhOut.object! srcId) (cause := some testCause)
  -- `.whilePlayerHasCounter` across counter put and player loss/leave:
  let gCnt := g3Base.record (GameEvent.playerCounters g3Base.turnNumber p1 .contract (.put 1) (cause := testCause))
  let idxHasCnt := gCnt.events.size
  let gLost := gCnt.record (GameEvent.playerLost gCnt.turnNumber p1 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))
  let idxLost := gLost.events.size
  let gLeft := gLost.playerLeavesGame p1
  let ok :=
    gStolen.objectControllerAt? srcId idxP0 == some p0 &&
    gStolen.durationActiveAt (.whileControlledBy srcId p0) idxP0 &&
    !gStolen.durationActiveAt (.whileControlledBy srcId p1) idxP0 &&
    gStolen.objectControllerAt? srcId idxP1 == some p1 &&
    gStolen.durationActiveAt (.whileControlledBy srcId p1) idxP1 &&
    !gStolen.durationActive (.whileControlledBy srcId p0) &&
    -- After reverting back to p0: live is true, historical at `idxP1` was p1 (false for p0),
    -- continuous since `idxP0` is false (interrupted by steal!), continuous since `idxReverted` is true.
    gStayP0.durationActive (.whileControlledBy srcId p0) &&
    !gStayP0.durationActiveAt (.whileControlledBy srcId p0) idxP1 &&
    !gStayP0.durationActiveContinuouslySince (.whileControlledBy srcId p0) idxP0 &&
    gStayP0.durationActiveContinuouslySince (.whileControlledBy srcId p0) idxReverted &&
    -- Phase out + phase in interrupts continuous control window:
    gPhIn.durationActive (.whileControlledBy srcId p0) &&
    !gPhIn.durationActiveContinuouslySince (.whileControlledBy srcId p0) idxReverted &&
    -- `.whilePlayerHasCounter` respects `PlayerEvent.lost` and `PlayerEvent.leftGame`:
    gCnt.durationActive (.whilePlayerHasCounter p1 .contract) &&
    !gLost.durationActive (.whilePlayerHasCounter p1 .contract) &&
    gLeft.durationActiveAt (.whilePlayerHasCounter p1 .contract) idxHasCnt &&
    !gLeft.durationActiveAt (.whilePlayerHasCounter p1 .contract) idxLost &&
    !gLeft.durationActiveContinuouslySince (.whilePlayerHasCounter p1 .contract) idxHasCnt &&
    !gLeft.durationActive (.whilePlayerHasCounter p1 .contract)
  mustHold "p30_whileControlledByAndCounterHistory" ok &&
  mustHold "p30_whileControlledByAndCounterHistory.replay" (replayOk #[gStayP0, gPhIn, gLeft])

#guard
  -- 4. `InstallEffect` unified `effectDurationStillValid` (`.applyRule`, `.applyContinuous`,
  --    and `registerGenericDelayed` checking `stillInGame` / `.whileControlledBy` / `.whileSourceHasCounter`)
  --    and `ProposalReversal` `cleanupRemappedLeavingId` expiring `.whileControlledBy`.
  let g1 := addPermanent (addPermanent g3Base bearA p0 p0) bearB p1 p1
  let aId := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let bId := (g1.permanentsOf p1).find? (·.name == bearB.name) |>.get!.id
  -- `.applyRule` refuses `.whileControlledBy bId p0` (p1 controls bId) and `.whileHasCounter aId .oil` (0 counters):
  let ruleOpCtrl : Instruction :=
    .installEffect (.applyRule (.whileControlledBy (.target 0) .you) (.player (.cantGainLife .you)))
  let ruleOpCnt : Instruction :=
    .installEffect (.applyRule (.whileHasCounter (.target 0) .stun) (.player (.cantGainLife .you)))
  let gNoRule1 := g1.runInstruction { controller := p0, sourceId := some aId, targets := #[.permanent bId] } ruleOpCtrl
  let gNoRule2 := g1.runInstruction { controller := p0, sourceId := some aId, targets := #[.permanent aId] } ruleOpCnt
  -- Departed player `p1` with a contract counter: `.applyRule`, `.applyContinuous`, and `registerGenericDelayed` all refuse.
  let gP1Cnt := g1.record (GameEvent.playerCounters g1.turnNumber p1 .contract (.put 1) (cause := testCause))
  let gP1Lost := gP1Cnt.record (GameEvent.playerLost gP1Cnt.turnNumber p1 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))
  let durP1Cnt : DurationExpr := .whilePlayerHasCounter (.matching .anyPlayer (.isSeat 1)) .contract
  let gNoRule3 := gP1Lost.runInstruction { controller := p0, sourceId := some aId }
    (.installEffect (.applyRule durP1Cnt (.player (.cantGainLife .you))))
  let gNoCont := gP1Lost.runInstruction { controller := p0, sourceId := some aId }
    (.installEffect (.applyContinuous durP1Cnt .this (.grantKeywords #[Keyword.flying])))
  let gNoDelay := gP1Lost.runInstruction { controller := p0, sourceId := some aId }
    (.installEffect (.createDelayedTrigger {
      pattern := .playerAction (.seat 1) .losesGame
      effect := Effect.gainLife 1
      duration := durP1Cnt
      oneShot := false
    }))
  -- ProposalReversal `cleanupRemappedLeavingId` expires `.whileControlledBy` anchored to remapped leaving object:
  let sacArtDef : CardDef := {
    name := "P30 SacArt"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := { items := #[.sacrifice (.exact 1) .self] }
      effect := { body := .player (.addMana .you { spec := .fixed #[.colored .blue] }) }
    }]
  }
  let dummySpell : CardDef := {
    name := "P30 DummySpell"
    manaCost := ManaCost.ofColors [.blue, .blue]
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gPr0 := insertObject (addPermanent (addPermanent g2Base bearA p0 p0) sacArtDef p0 p0) dummySpell p0 (.hand p0)
  let hostId := (gPr0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let sacId := (gPr0.permanentsOf p0).find? (·.name == "P30 SacArt") |>.get!.id
  let gPr1 := gPr0.createEffect
    (.layered (.objects #[hostId]) (.abilities { keywords := #[Keyword.flying] } .none) (.whileControlledBy sacId p0))
    (cause := some testCause)
  let gPrProp := mustApply gPr1 p0 (.cast (gPr1.player p0).hand.back!)
  let gPrSac := mustApply gPrProp p0 (.activate sacId 0)
  let gPrDraw := gPrSac.withProposalAction (.manaAbility none) fun g => g.draw p0 1
  let gPrRev := gPrDraw.reverseProposedSpell (resumeContinuation := false)
  let ok :=
    gNoRule1.activeEffects.size == g1.activeEffects.size &&
    gNoRule2.activeEffects.size == g1.activeEffects.size &&
    gNoRule3.activeEffects.size == gP1Lost.activeEffects.size &&
    gNoCont.activeEffects.size == gP1Lost.activeEffects.size &&
    gNoDelay.delayedTriggers.size == gP1Lost.delayedTriggers.size &&
    gPr1.hasKeyword (gPr1.object! hostId) (· == Keyword.flying) &&
    !gPrSac.hasKeyword (gPrSac.object! hostId) (· == Keyword.flying) &&
    gPrRev.hasKeyword (gPrRev.object! hostId) (· == Keyword.flying)
  mustHold "p30_installAndProposalReversal" ok &&
  mustHold "p30_installAndProposalReversal.replay" (replayOk #[gPrRev])

#guard
  -- 5. `.whilePlayerHasCounter` player loss/leave:
  --    (a) With p2 surviving (game continues): p1 loses at 0 life -> Miss Highwater-style
  --        `DelayedTriggerExpiry.whilePlayerHasCounter` STILL fires on `pre`, while all
  --        `.whilePlayerHasCounter p1 .contract` continuous effects expire cleanly (copy log,
  --        non-p1-owned emblem ceases, granted flying gone, control returns to p2); after p1
  --        is gone, `TriggerMatch` suppresses post-leave triggers and `clearTurnActivations`
  --        expires the delayed triggers.
  --    (b) CR 800.4c exile when p2 already left and p0 controlled p2's permanent under
  --        `.whilePlayerHasCounter p1 .contract`, then p1 leaves.
  let g1 := addPermanent (addPermanent (addPermanent (addPermanent g3Base
    bearA p0 p0) bearB p1 p1) bearC p0 p2) missHighwater p0 p0
  let p0Bear := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let p2Bear := (g1.permanentsOf p2).find? (·.name == bearC.name) |>.get!.id
  let mhId := (g1.permanentsOf p0).find? (·.name == missHighwater.name) |>.get!.id
  let g2 := g1.record (GameEvent.playerCounters g1.turnNumber p1 .contract (.put 1) (cause := testCause))
  let g3 := g2.createCommandObject p0 { name := "P30 Contract Emb", types := #[] }
  let embId := (g3.objects.find? (·.name == "P30 Contract Emb")).get!.id
  let g4 :=
    ((((g3.createEffect (.layered (.objects #[p0Bear]) (.copy copyWolf1) (.whilePlayerHasCounter p1 .contract)) (cause := some testCause))
      |>.createEffect (.gameRule (.commandEmblem embId) (.whilePlayerHasCounter p1 .contract)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[p2Bear]) (.control p0) (.whilePlayerHasCounter p1 .contract)) (cause := some testCause))
      |>.createEffect (.layered (.objects #[p0Bear]) (.abilities { keywords := #[Keyword.flying] } .none) (.whilePlayerHasCounter p1 .contract)) (cause := some testCause))
  let g5 := g4.registerDelayedTrigger {
    controller := p0
    source := g4.findObject? mhId
    kind := .generic (.playerAction (.seat 1) .losesGame) .perOccurrence none (Effect.gainLife 3) false
      (.whilePlayerHasCounter p1 .contract) #[] #[]
    cause := testCause
  }
  let g6 := g5.registerDelayedTrigger {
    controller := p0
    source := g5.findObject? mhId
    kind := .generic (.gainLife (.seat 0)) .perOccurrence none (Effect.gainLife 1) false
      (.whilePlayerHasCounter p1 .contract) #[] #[]
    cause := testCause
  }
  -- (a) p1 drops to 0 life while p2 is still alive -> game continues:
  let logBefore := g6.log.size
  let gP1Zero := g6.loseLife p1 20 (cause := some testCause)
  let gAfterSba := gP1Zero.checkSBA
  let sbaLogs := gAfterSba.log.extract logBefore gAfterSba.log.size
  let mhQueued := gAfterSba.waitingTriggers.any (fun t => t.controller == p0) ||
    gAfterSba.stack.any (fun e => e.controller == p0)
  let trigCountBefore := gAfterSba.waitingTriggers.size
  let gGainAfter := gAfterSba.withBatch (some testCause) fun g => g.gainLife p0 2 (cause := some testCause)
  let noPostLeaveTrig := gGainAfter.waitingTriggers.size == trigCountBefore
  let gCleaned := gGainAfter.clearTurnActivations
  -- (b) CR 800.4c exile when p2 already left and p1 loses/leaves (4-player board so game stays active):
  let g4P0 := g3Base.change (.addPlayer { id := ⟨3⟩, name := "Dana", life := 20 })
  let g4P1 := addPermanent g4P0 bearC p0 p2
  let p2Bear4 := (g4P1.permanentsOf p2).find? (·.name == bearC.name) |>.get!.id
  let g4P2 := g4P1.record (GameEvent.playerCounters g4P1.turnNumber p1 .contract (.put 1) (cause := testCause))
  let g4P3 := g4P2.createEffect (.layered (.objects #[p2Bear4]) (.control p0) (.whilePlayerHasCounter p1 .contract)) (cause := some testCause)
  let gP2Left := g4P3.playerLeavesGame p2
  let gExileAfter := (gP2Left.loseLife p1 20 (cause := some testCause)).checkSBA
  let ok :=
    !gAfterSba.over &&
    mhQueued &&
    (gAfterSba.player p1).leftTheGame &&
    sbaLogs.any (fun s => s.contains "is no longer a copy") &&
    sbaLogs.any (fun s => s.contains "P30 Contract Emb ends") &&
    (gAfterSba.findObject? embId).isNone &&
    gAfterSba.controllerOf (gAfterSba.object! p2Bear) == some p2 &&
    !gAfterSba.hasActiveCopy (gAfterSba.object! p0Bear) &&
    !gAfterSba.hasKeyword (gAfterSba.object! p0Bear) (· == Keyword.flying) &&
    !gAfterSba.activeEffects.any (fun (_, e) => e.duration == .whilePlayerHasCounter p1 .contract) &&
    noPostLeaveTrig &&
    !gCleaned.delayedTriggers.any (fun dt =>
      match dt.kind with
      | .generic _ _ _ _ _ (.whilePlayerHasCounter q _) _ _ => q == p1
      | _ => false) &&
    (gP2Left.findObject? p2Bear4).any (·.isOnBattlefield) &&
    (gExileAfter.followMovedToZone? p2Bear4 (· == .exile)).isSome
  mustHold "p30_whilePlayerHasCounterLeaveAndMissHighwater" ok &&
  mustHold "p30_whilePlayerHasCounterLeaveAndMissHighwater.replay" (replayOk #[gAfterSba, gCleaned, gExileAfter])

#guard
  -- 6. `Leaving.Redirect` `.attachAuraToPlayer`: when `q != p` and `opps'.isEmpty` with
  --    non-empty `remainingAuras`, advance through `remainingAuras` and attach to remaining
  --    legal opponent instead of silently dropping `remainingAuras`.
  let curseDef (nm : String) : CardDef := {
    name := nm
    types := #[.enchantment]
    subtypes := #[.aura, .curse]
    staticAbilities := #[.enchantRestriction { domain := .player .any }]
  }
  let g1 := addPermanent (addPermanent g3Base (curseDef "P30 Curse One") p0 p0) (curseDef "P30 Curse Two") p0 p0
  let aura1 := (g1.permanentsOf p0).find? (·.name == "P30 Curse One") |>.get!.id
  let aura2 := (g1.permanentsOf p0).find? (·.name == "P30 Curse Two") |>.get!.id
  let gPrompt := g1.change (.pending (.resolutionChoice p0 (.chooseOption (.attachAuraToPlayer aura1 #[p1] #[aura2] #[p1, p2]))))
  let gAfter := gPrompt.concede p1
  let ok :=
    gAfter.pending == .none &&
    (gAfter.followMovedToZone? aura1 (· == .graveyard p0)).isSome &&
    (gAfter.object! aura2).attachedToPlayer == some p2
  mustHold "p30_attachAuraToPlayerDeparture" ok &&
  mustHold "p30_attachAuraToPlayerDeparture.replay" (replayOk #[gPrompt, gAfter])

#guard
  -- 7. Pause-safe multi-creature `.connive`:
  --    (a) Same controller with 2 creatures: pauses on creature 1 discard without clobbering
  --        `g.conniveSource` or drawing for creature 2, then resumes for creature 2.
  --    (b) Multi-controller APNAP ordering: active player `p0`'s creature connives BEFORE
  --        non-active `p1`'s creature even when `p1`'s creature entered first.
  let g1 := addPermanent (addPermanent (g2Base.change (.pending .none)) bearA p0 p0) bearB p0 p0
  let c1 := (g1.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let c2 := (g1.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let g2 := insertObject (insertObject g1 bearC p0 (.library p0)) bearD p0 (.library p0)
  let gSameP1 := (g2.runInstruction { controller := p0 }
    (.player (.connive (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))))).runUntilIdleOrPrompt 0
  let h1 := (gSameP1.player p0).hand
  let gSameP2 := mustApply gSameP1 p0 (.choosePermanents #[h1[0]!])
  let h2 := (gSameP2.player p0).hand
  let gSameDone := mustApply gSameP2 p0 (.choosePermanents #[h2[0]!])
  -- (b) Multi-controller APNAP: p1's bear added first, p0's bear added second; p0 is activePlayer.
  let gM1 := addPermanent (addPermanent (g2Base.change (.pending .none)) bearA p1 p1) bearB p0 p0
  let mP1 := (gM1.permanentsOf p1).find? (·.name == bearA.name) |>.get!.id
  let mP0 := (gM1.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let gM2 := insertObject (insertObject gM1 bearC p0 (.library p0)) bearD p1 (.library p1)
  let gApnap1 := (gM2.runInstruction { controller := p0 }
    (.player (.connive (.inZones .battlefield (.hasType .creature))))).runUntilIdleOrPrompt 0
  let gApnap2 := mustApply gApnap1 p0 (.choosePermanents #[(gApnap1.player p0).hand[0]!])
  let gApnapDone := mustApply gApnap2 p1 (.choosePermanents #[(gApnap2.player p1).hand[0]!])
  let ok :=
    -- Same-controller checks:
    gSameP1.conniveSource == some c1 &&
    h1.size == 1 &&
    gSameP2.conniveSource == some c2 &&
    h2.size == 1 &&
    (gSameP2.object! c1).status.counters.count .plusOnePlusOne == 1 &&
    gSameDone.pending == .none &&
    (gSameDone.object! c1).status.counters.count .plusOnePlusOne == 1 &&
    (gSameDone.object! c2).status.counters.count .plusOnePlusOne == 1 &&
    -- APNAP multi-controller checks (p0 prompted first, then p1):
    gApnap1.conniveSource == some mP0 &&
    (match gApnap1.pending with | .resolutionChoice q _ => q == p0 | _ => false) &&
    (gApnap1.player p1).hand.isEmpty &&
    gApnap2.conniveSource == some mP1 &&
    (match gApnap2.pending with | .resolutionChoice q _ => q == p1 | _ => false) &&
    (gApnap2.object! mP0).status.counters.count .plusOnePlusOne == 1 &&
    gApnapDone.pending == .none &&
    (gApnapDone.object! mP0).status.counters.count .plusOnePlusOne == 1 &&
    (gApnapDone.object! mP1).status.counters.count .plusOnePlusOne == 1
  mustHold "p30_multiCreatureConnive" ok &&
  mustHold "p30_multiCreatureConnive.replay" (replayOk #[gSameP1, gSameP2, gSameDone, gApnap1, gApnap2, gApnapDone])

#guard
  -- 8. Pause-safe multi-player `.amass` when player 1 controls multiple Armies (`armies.size > 1`):
  --    pauses on `ObjectChoiceAction.amassArmy` without amassing for player 2 yet, then finishes
  --    player 1's chosen Army and runs player 2's amass cleanly on resume.
  let armyDef (nm : String) : CardDef := creature nm (ManaCost.ofGeneric 2) #[.orc, .army] 1 1
  let g1 := addPermanent (addPermanent (g2Base.change (.pending .none)) (armyDef "P30 Army 1") p0 p0) (armyDef "P30 Army 2") p0 p0
  let army1 := (g1.permanentsOf p0).find? (·.name == "P30 Army 1") |>.get!.id
  let gPaused := (g1.runInstruction { controller := p0 }
    (.player (.amass .eachPlayer .orc (.const 2)))).runUntilIdleOrPrompt 0
  let isAmassPrompt : Bool :=
    match gPaused.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 &&
      match spec.action with
      | .amassArmy sub n _ => sub == .orc && n == 2
      | _ => false
    | _ => false
  let gDone := mustApply gPaused p0 (.choosePermanents #[army1])
  let p1Armies := (gDone.permanentsOf p1).filter (fun o => gDone.hasSubtype o .army)
  let ok :=
    isAmassPrompt &&
    (gPaused.permanentsOf p1).isEmpty &&
    gDone.pending == .none &&
    (gDone.object! army1).status.counters.count .plusOnePlusOne == 2 &&
    p1Armies.size == 1 &&
    p1Armies[0]!.status.counters.count .plusOnePlusOne == 2
  mustHold "p30_multiPlayerAmass" ok &&
  mustHold "p30_multiPlayerAmass.replay" (replayOk #[gPaused, gDone])

#guard
  -- 9. Scoped Layer 2 control parity across `objectControllerAt?`, `durationActive`,
  --    `durationActiveAt`, and `durationActiveContinuouslySince` (CR 613.1a–b / 613.7–8):
  --    (a) CR 613.8 dependency: `.creaturesControlledBy p0 -> .control p1` created BEFORE
  --        `.objects #[id] -> .control p2` yields `p2` (matching live `controllerOf`).
  --    (b) `.creaturesWithout #[Keyword.flying] -> .control p1` with Layer 1a copy and
  --        Layer 1b face-down masking (turning face up or copying a flyer breaks continuous
  --        `.whileControlledBy` control).
  --    (c) `.permanentsOfSubtype p0 .bear -> .control p1` matching a Changeling creature.
  --    (d) Stack object stays on its base controller even while scoped battlefield control
  --        effects are active.
  let flyerDef : CardDef :=
    { creature "P30 Flyer" (ManaCost.ofGeneric 2) #[.bird] 2 2 with keywords := #[Keyword.flying] }
  let changelingDef : CardDef :=
    { creature "P30 Shapeshifter" (ManaCost.ofGeneric 2) #[.shapeshifter] 2 2 with
        keywords := #[.simple .changeling] }
  -- (a) CR 613.8 dependency: scoped `.creaturesControlledBy p0 -> .control p1` waits on `.objects -> .control p2`
  let gDep0 := addPermanent g3Base bearA p0 p0
  let depId := (gDep0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let gDep1 := gDep0.createEffect (.layered (.creaturesControlledBy p0) (.control p1) .indefinite) (cause := some testCause)
  let idxDep1 := gDep1.events.size
  let gDep2 := gDep1.createEffect (.layered (.objects #[depId]) (.control p2) .indefinite) (cause := some testCause)
  let idxDep2 := gDep2.events.size
  -- (b) `.creaturesWithout #[Keyword.flying]` + Layer 1a copy + Layer 1b face-down
  let gCw0 := addPermanent g3Base bearB p0 p0
  let cwId := (gCw0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let gCw1 := gCw0.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite) (cause := some testCause)
  let idxCwP1 := gCw1.events.size
  let gCwCopy := gCw1.createEffect (.layered (.objects #[cwId]) (.copy flyerDef) .indefinite) (cause := some testCause)
  let idxCwCopy := gCwCopy.events.size
  let copyEid := gCwCopy.activeEffects.back!.1
  let gCwRestored := gCwCopy.expireEffectById copyEid (cause := some testCause)
  let gFd0 := addPermanent g3Base flyerDef p0 p0
  let fdId := (gFd0.permanentsOf p0).find? (·.name == flyerDef.name) |>.get!.id
  let gFdDown := gFd0.record (GameEvent.turnedFaceDown gFd0.turnNumber (gFd0.snapshot (gFd0.object! fdId)) (cause := testCause))
  let gFdCtrl := gFdDown.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite) (cause := some testCause)
  let idxFdDown := gFdCtrl.events.size
  let gFdUp := gFdCtrl.record (GameEvent.turnedFaceUp gFdCtrl.turnNumber (gFdCtrl.snapshot (gFdCtrl.object! fdId)) (cause := testCause))
  let idxFdUp := gFdUp.events.size
  -- (c) `.permanentsOfSubtype p0 .bear` matching Changeling creature
  let gSub0 := addPermanent g3Base changelingDef p0 p0
  let chId := (gSub0.permanentsOf p0).find? (·.name == changelingDef.name) |>.get!.id
  let gSub1 := gSub0.createEffect (.layered (.permanentsOfSubtype p0 .bear) (.control p1) .indefinite) (cause := some testCause)
  -- (d) Stack object stays on base controller despite scoped battlefield control effect
  let gStk0 := insertObject g3Base bearC p0 .stack (some p0)
  let stkId := (gStk0.zoneObjects .stack).find? (·.name == bearC.name) |>.get!.id
  let gStk1 := gStk0.createEffect (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite) (cause := some testCause)
  let ok :=
    -- (a) dependency checks
    gDep2.controllerOf (gDep2.object! depId) == some p2 &&
    gDep2.objectControllerAt? depId idxDep1 == some p1 &&
    gDep2.objectControllerAt? depId idxDep2 == some p2 &&
    gDep2.durationActive (.whileControlledBy depId p2) &&
    !gDep2.durationActive (.whileControlledBy depId p1) &&
    gDep2.durationActiveAt (.whileControlledBy depId p1) idxDep1 &&
    gDep2.durationActiveAt (.whileControlledBy depId p2) idxDep2 &&
    !gDep2.durationActiveContinuouslySince (.whileControlledBy depId p1) idxDep1 &&
    -- (b) `.creaturesWithout` + Layer 1a copy + Layer 1b face-down
    gCw1.controllerOf (gCw1.object! cwId) == some p1 &&
    gCw1.durationActive (.whileControlledBy cwId p1) &&
    gCwRestored.objectControllerAt? cwId idxCwP1 == some p1 &&
    gCwRestored.objectControllerAt? cwId idxCwCopy == some p0 &&
    gCwRestored.objectControllerAt? cwId gCwRestored.events.size == some p1 &&
    gCwRestored.durationActive (.whileControlledBy cwId p1) &&
    !gCwRestored.durationActiveContinuouslySince (.whileControlledBy cwId p1) idxCwP1 &&
    gFdCtrl.controllerOf (gFdCtrl.object! fdId) == some p1 &&
    gFdCtrl.durationActive (.whileControlledBy fdId p1) &&
    gFdUp.controllerOf (gFdUp.object! fdId) == some p0 &&
    gFdUp.objectControllerAt? fdId idxFdDown == some p1 &&
    gFdUp.objectControllerAt? fdId idxFdUp == some p0 &&
    !gFdUp.durationActiveContinuouslySince (.whileControlledBy fdId p1) idxFdDown &&
    -- (c) `.permanentsOfSubtype` + Changeling
    gSub1.controllerOf (gSub1.object! chId) == some p1 &&
    gSub1.objectControllerAt? chId gSub1.events.size == some p1 &&
    gSub1.durationActive (.whileControlledBy chId p1) &&
    -- (d) Stack object stays on base controller
    gStk1.controllerOf (gStk1.object! stkId) == some p0 &&
    gStk1.objectControllerAt? stkId gStk1.events.size == some p0 &&
    gStk1.durationActive (.whileControlledBy stkId p0)
  mustHold "p30_scopedLayer2ControlHistory" ok &&
  mustHold "p30_scopedLayer2ControlHistory.replay" (replayOk #[gDep2, gCwRestored, gFdUp, gSub1, gStk1])

#guard
  -- 10. Paused phasing reconciliation preserves pre-batch `Game` via `preStateSnap` so
  --     `.phaseOutPermanentsLoop #[]` / `.phaseInControlledLoop #[]` resuming after a
  --     `.chooseReplacement` / `.chooseLegend` pause still emits pre-batch copy-end logs,
  --     control-return logs, and CR 800.4c co-departure cleanup for `.whileControlledBy`.
  let g0 := addPermanent (addPermanent (addPermanent g3Base bearA p0 p0) bearB p0 p0) bearC p1 p1
  let srcId := (g0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let copyHostId := (g0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let stolenId := (g0.permanentsOf p1).find? (·.name == bearC.name) |>.get!.id
  let g1 :=
    (g0.createEffect (.layered (.objects #[copyHostId]) (.copy copyWolf1) (.whileControlledBy srcId p0))
      (cause := some testCause)).createEffect
      (.layered (.objects #[stolenId]) (.control p0) (.whileControlledBy srcId p0))
      (cause := some testCause)
  -- Capture pre-batch snapshot & pre-control snapshot, phase out `srcId` without reconciling,
  -- simulate an interactive pause, then resume via `.phaseOutPermanentsLoop #[] ... (some preSnap)`.
  let preCtrls := g1.capturePreControlSnapshot
  let preSnap := g1.captureOpenBatchSnapshot
  let logBefore := g1.log.size
  let gPhasedOnly := g1.phaseOut (g1.object! srcId) (cause := some testCause) (reconcile := false)
  let gResumed :=
    (gPhasedOnly.pushTask (.work (.phaseOutPermanentsLoop #[] (some testCause) #[] (some preCtrls) true (some preSnap))))
      |>.runUntilIdleOrPrompt 0
  let resumedLogs := gResumed.log.extract logBefore gResumed.log.size
  -- Also verify `phaseInControlled` pausing on `.chooseReplacement` threads `preStateSnap`
  -- through `.phaseInControlledLoop` when a `.whileControlledBy` effect loses control during phase-in:
  let leyADef : CardDef := { name := "P30 LeyA", types := #[.enchantment] }
  let leyBDef : CardDef := { name := "P30 LeyB", types := #[.enchantment] }
  let flyerDef : CardDef :=
    { creature "P30 InFlyer" (ManaCost.ofGeneric 2) #[.bird] 2 2 with keywords := #[Keyword.flying] }
  let g4 := g3Base.change (.addPlayer { id := ⟨3⟩, name := "Dana", life := 20 })
  let gIn0 :=
    addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g4
      bearA p0 p0) bearB p0 p0) bearC ⟨3⟩ p1) bearD p0 p0) leyADef p0 p0) leyBDef p0 p0
  let phSrcId := (gIn0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let inCopyHostId := (gIn0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let inJailId := (gIn0.permanentsOf p1).find? (·.name == bearC.name) |>.get!.id
  let inVicId := (gIn0.permanentsOf p0).find? (·.name == bearD.name) |>.get!.id
  let leyAId := (gIn0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id
  let leyBId := (gIn0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id
  let ridA : ReplacementId := { kind := .entersWithExtraCounters, object := some leyAId, counterKind := some .plusOnePlusOne }
  let ridB : ReplacementId := { kind := .entersWithExtraCounters, object := some leyBId, counterKind := some .plusOnePlusOne }
  let gIn1 :=
    ((((((((gIn0.exileUntilSourceLeaves (some inJailId) (gIn0.object! inVicId) (cause := some testCause)).createEffect
      (.layered (.creaturesWithout #[Keyword.flying]) (.control p0) .indefinite) (cause := some testCause)).concede p1).createEffect
      (.layered (.objects #[inCopyHostId]) (.copy copyWolf1) (.whileControlledBy inJailId p0)) (cause := some testCause)).phaseOut
      (gIn0.object! phSrcId) (cause := some testCause)).createEffect
      (.layered (.objects #[inJailId]) (.copy flyerDef) (.whileSourceOnBattlefield phSrcId)) (cause := some testCause)).createEffect
      (.replacement {
        id := ridA, source := some leyAId, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridB, source := some leyBId, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause))
  let inLogBefore := gIn1.log.size
  let gInPaused := gIn1.phaseInControlled p0
  let gInDone := (mustApply gInPaused p0 (.chooseReplacement ridA)).drainPendingContinuations
  let inLogs := gInDone.log.extract inLogBefore gInDone.log.size
  let ok :=
    -- Resumed `.phaseOutPermanentsLoop #[]` with `preStateSnap` emits both pre-batch copy-end & control-return logs:
    !gResumed.hasActiveCopy (gResumed.object! copyHostId) &&
    gResumed.controllerOf (gResumed.object! stolenId) == some p1 &&
    resumedLogs.any (fun s => s.contains "P30 Bear B is no longer a copy of P30 Wolf One") &&
    resumedLogs.any (fun s => s.contains "P30 Bear C returns to") &&
    -- Paused `phaseInControlled` preserves pre-batch copy-end log & completes linked-exile return:
    gInPaused.sbaPaused &&
    !gInDone.hasActiveCopy (gInDone.object! inCopyHostId) &&
    inLogs.any (fun s => s.contains "P30 Bear B is no longer a copy of P30 Wolf One")
  mustHold "p30_pausedPhasingPreStateSnap" ok &&
  mustHold "p30_pausedPhasingPreStateSnap.replay" (replayOk #[gResumed, gInPaused, gInDone])

#guard
  -- 11. CR 611.2c creation-time phasing lock parity across `controllerOf`, live `durationActive`,
  --     `objectControllerAt?`, and `durationActiveAt` for phased-in permanents:
  --     (a) A timed/one-shot scoped `.control` effect created while `src` was phased out does NOT
  --         apply to `src` once `src` phases in (`durationActive (.whileControlledBy src p0)` stays true).
  --     (b) A timed/one-shot scoped `.copy flyerDef` effect created while `src` was phased out does NOT
  --         mask `src` from a static `.creaturesWithout #[Keyword.flying] (.control p1)` once `src`
  --         phases in (`controllerOf`, `durationActive`, and `objectControllerAt?` all report `p1`).
  let flyerDef : CardDef :=
    { creature "P30 LockFlyer" (ManaCost.ofGeneric 2) #[.bird] 2 2 with keywords := #[Keyword.flying] }
  let gA0 := addPermanent (addPermanent g3Base bearA p0 p0) bearB p0 p0
  let srcA := (gA0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let hostA := (gA0.permanentsOf p0).find? (·.name == bearB.name) |>.get!.id
  let gAOut := gA0.phaseOut (gA0.object! srcA) (cause := some testCause)
  -- Create a one-shot `.creaturesControlledBy p0 -> .control p1` effect while `srcA` is phased out:
  let gALocked := gAOut.createEffect
    (.layered (.creaturesControlledBy p0) (.control p1) .indefinite)
    (cause := some testCause)
  -- Phase `srcA` back in and anchor a `.whileControlledBy srcA p0` flying effect on `hostA`:
  let gAIn := (gALocked.phaseIn (gALocked.object! srcA) (cause := some testCause)).createEffect
    (.layered (.objects #[hostA]) (.abilities { keywords := #[Keyword.flying] } .none) (.whileControlledBy srcA p0))
    (cause := some testCause)
  -- (b) Scoped timed `.copy flyerDef` created while `srcB` is phased out, plus static `.creaturesWithout`:
  let gB0 := addPermanent (addPermanent g3Base bearC p0 p0) bearD p0 p0
  let srcB := (gB0.permanentsOf p0).find? (·.name == bearC.name) |>.get!.id
  let hostB := (gB0.permanentsOf p0).find? (·.name == bearD.name) |>.get!.id
  let gBOut := gB0.phaseOut (gB0.object! srcB) (cause := some testCause)
  let gBLocked :=
    (gBOut.createEffect (.layered (.creaturesControlledBy p0) (.copy flyerDef) .untilEndOfTurn)
      (cause := some (.gameRule .staticAbility))).createEffect
      (.layered (.creaturesWithout #[Keyword.flying]) (.control p1) .indefinite)
      (cause := some (.gameRule .staticAbility))
  let gBIn := (gBLocked.phaseIn (gBLocked.object! srcB) (cause := some testCause)).createEffect
    (.layered (.objects #[hostB]) (.abilities { keywords := #[Keyword.flying] } .none) (.whileControlledBy srcB p1))
    (cause := some testCause)
  let ok :=
    -- (a) Locked-out scoped `.control p1` does not affect `srcA` after phase-in:
    gAIn.controllerOf (gAIn.object! srcA) == some p0 &&
    gAIn.durationActive (.whileControlledBy srcA p0) &&
    !gAIn.durationActive (.whileControlledBy srcA p1) &&
    gAIn.objectControllerAt? srcA gAIn.events.size == some p0 &&
    gAIn.durationActiveAt (.whileControlledBy srcA p0) gAIn.events.size &&
    gAIn.hasKeyword (gAIn.object! hostA) (· == Keyword.flying) &&
    -- (b) Locked-out scoped `.copy flyerDef` does not block static `.creaturesWithout #[flying] -> .control p1`:
    !gBIn.hasActiveCopy (gBIn.object! srcB) &&
    gBIn.controllerOf (gBIn.object! srcB) == some p1 &&
    gBIn.durationActive (.whileControlledBy srcB p1) &&
    !gBIn.durationActive (.whileControlledBy srcB p0) &&
    gBIn.objectControllerAt? srcB gBIn.events.size == some p1 &&
    gBIn.durationActiveAt (.whileControlledBy srcB p1) gBIn.events.size &&
    gBIn.hasKeyword (gBIn.object! hostB) (· == Keyword.flying)
  mustHold "p30_liveDurationPhasingLock" ok &&
  mustHold "p30_liveDurationPhasingLock.replay" (replayOk #[gAIn, gBIn])

end Part30G1

end Phase30Regressions

end Mtg.Engine.EventTests.Shard1_3
end
