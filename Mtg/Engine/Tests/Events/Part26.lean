import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 60 Item 1: `continuationSettlesControlFlow` `.seq` `alreadyOrderedCycle` +
`afterRandom`, `hasNestedManaAbilityPostStep` `.endProposalAction true` + `.restorePending` &
`advanceProbeOnResumeCore` nested-checkpoint reversal, `stepCanReverseProposal` stacked
`.restorePending .none true` / multi-frame `outerDepth` & reversing-leaf priority-flag
propagation, `followedByFinishChoice` non-active caster priority stash, semantic post-prompt
priority check replacing syntactic `endsWithPriorityGrant` & `!g.sbaPaused` stash parity,
`afterFlushed` `outerPendingReplacements`/`currentInterpWait?`, and paused `crewIds`
`isCreature`/power revalidation -/
section Phase60Item1EventAlignment

namespace Part26G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def leyADef : CardDef := { name := "P60i1 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P60i1 LeyB", types := #[.enchantment] }

private def gRep0 := addPermanent (addPermanent g3 leyADef p0 p0) leyBDef p0 p0

private def qLeyA := (gRep0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id

private def qLeyB := (gRep0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id

private def dRidA : ReplacementId := { kind := .addNoncombatDamage, object := some qLeyA }

private def dRidB : ReplacementId := { kind := .multiplyDamage, object := some qLeyB }

private def gRep :=
  (gRep0.createEffect
    (.replacement {
      id := dRidA, source := some qLeyA, controller := some p0, affectedPlayer := p0,
      kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
    (.replacement {
      id := dRidB, source := some qLeyB, controller := some p0, affectedPlayer := p0,
      kind := .multiplyDamage none 2 }) (cause := some testCause)

-- 1b. Nested mana-ability `.proposalScope` closes cleanly via `.endProposalAction true`,
--     reversing an unpayable outer spell proposal unwinds the outer `.proposalScope` and drops
--     trailing speculative work, while preserving an outer `.driver (.receivePriority p2)`!
private def nonActSpell : CardDef := {
  name := "P60i1 NonActInstant"
  manaCost := ManaCost.ofColor .blue
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 2 }
}

private def gNonAct0 :=
  (insertObject (emptyHand g3 p0) nonActSpell p1 (.hand p1)).change (.priority p1)

private def naHandId := (gNonAct0.player p1).hand.back!

private def gOuterProp := mustApply gNonAct0 p1 (.cast naHandId)

private def outerSpellId := gOuterProp.proposedSpell.get!.spellId

private def gOuterPropP2 :=
  mustApply (gNonAct0.pushTask (.driver (.receivePriority p2))) p1 (.cast naHandId)

#guard
  -- 1a. `runUntilIdleOrPrompt` stops immediately when `afterRandom != .none`, leaving queued
  --     tasks untouched until the random decision resolves.
  let gCycleRand :=
    (gRep.changes #[
      .replacementOrder #[dRidA],
      .pushContinuationFrame { afterRandom := .gainLife p0 1 }
    ]).pushTasks #[
      .work (.restorePending (.chooseReplacement p0 #[dRidA, dRidB])),
      .work (.logMessage "after-cycle-rand")
    ]
  let gCycleRandRun := gCycleRand.runUntilIdleOrPrompt 0
  let cycleAfterRandSettlesOk :=
    gCycleRandRun.afterRandom != .none &&
    gCycleRandRun.pending == .none &&
    !gCycleRandRun.log.contains "after-cycle-rand" &&
    gCycleRandRun.tasks.size == 2
  let gNestedCkpt :=
    (gOuterProp.pushProposalScope p1 (.manaAbility (.activateManaAbilities p1))).change
      (.beginProposalAction .manaAbility)
  let gNestedUnpayable :=
    ((gNestedCkpt.change (.pending .none)).move outerSpellId (.graveyard p1) none (cause := some testCause)).1
  let gNestedRev :=
    (gNestedUnpayable.pushTasks #[
      .work (.endProposalAction true),
      .work (.restorePending (.activateManaAbilities p1) none #[p1]),
      .work (.logMessage "p60-must-drop-nested-tail")
    ]).runUntilIdleOrPrompt 0
  let outerSpellIdP2 := gOuterPropP2.proposedSpell.get!.spellId
  let gNestedUnpayableP2 :=
    (((gOuterPropP2.pushProposalScope p1 (.manaAbility (.activateManaAbilities p1))).change (.pending .none)).move
      outerSpellIdP2 (.graveyard p1) none (cause := some testCause)).1
  let gNestedP2Run :=
    (gNestedUnpayableP2.pushTask
      (.work (.restorePending (.activateManaAbilities p1) none #[p1]))).runUntilIdleOrPrompt 0
  let nestedManaRevOk :=
    gNestedCkpt.hasActiveManaProposalScope &&
    gNestedCkpt.isNestedManaProposalScope &&
    gNestedRev.proposedSpell.isNone &&
    !gNestedRev.hasProposalScope &&
    !gNestedRev.log.contains "p60-must-drop-nested-tail" &&
    gNestedP2Run.proposedSpell.isNone &&
    !gNestedP2Run.hasProposalScope &&
    gNestedP2Run.priority == p2
  mustHold "1a_cycleAfterRandSettles" cycleAfterRandSettlesOk &&
  mustHold "1.replay" (replayOk #[gCycleRandRun]) &&
  mustHold "1b_nestedManaRev" nestedManaRevOk &&
  mustHold "1.replay" (replayOk #[gNestedRev]) &&
  mustHold "1.replay" (replayOk #[gNestedP2Run])

#guard
  -- 1c. Stacked `.restorePending .none` frames across multi-frame `continuations` still reverse
  --     the delimited `.proposalScope` and drop trailing work; AND reversing a departed caster's
  --     proposal across `.resumeTriggerModesAfterLeave` or `.finishActivateManaAbilityPicks`
  --     preserves an enclosing `.driver (.receivePriority p2)`!
  let gOuterLeft :=
    ((gOuterProp.change (.pending .none)).move outerSpellId (.graveyard p1) none (cause := some testCause)).1
  let gMultiFrame :=
    ((gOuterLeft.changes #[
      .pushContinuationFrame {},
      .pushContinuationFrame {}
    ]).pushTasks #[
      .work (.restorePending .none),
      .work (.restorePending .none),
      .work (.restorePending (.activateManaAbilities p1) none #[p1]),
      .work (.logMessage "p60-must-drop-stacked-restore")
    ]).runUntilIdleOrPrompt 0
  let gRevTrigPrioBase :=
    (gOuterPropP2.change (.pending .none)).record
      (.rules gOuterPropP2.turnNumber (.player (.leftGame p1)) (.gameRule .playerLeftGame))
  let gRevTrigPrio :=
    (gRevTrigPrioBase.pushTask
      (.work (.finishPostStep (.resumeTriggerModesAfterLeave p1 ⟨99992⟩ 1 1 #[])))).runUntilIdleOrPrompt 0
  let manaRevStep : WorkStep :=
    .finishActivateManaAbilityPicks p1 ⟨99993⟩ "GoneRock" #[.colored .blue] #[] #[]
      false false (some 0) none 0 false (.activateManaAbilities p1)
  let gRevManaPrio :=
    (gRevTrigPrioBase.pushTask (.work manaRevStep)).runUntilIdleOrPrompt 0
  let stackedAndFlagsOk :=
    gMultiFrame.proposedSpell.isNone &&
    !gMultiFrame.hasProposalScope &&
    !gMultiFrame.log.contains "p60-must-drop-stacked-restore" &&
    gRevTrigPrioBase.queuedPriorityRecipient? == some p2 &&
    gRevTrigPrio.proposedSpell.isNone &&
    !gRevTrigPrio.hasProposalScope &&
    gRevTrigPrio.priority == p2 &&
    gRevManaPrio.proposedSpell.isNone &&
    !gRevManaPrio.hasProposalScope &&
    gRevManaPrio.priority == p2
  -- 1d. CR 117.3c non-active caster priority preservation across `.driver .finishResolution`
  --     reversals (both idle and via `.restorePending` / `reverseProposedSpell`).
  let gOuterPropFc :=
    mustApply (gNonAct0.pushTask (.driver .finishResolution)) p1 (.cast naHandId)
  let outerSpellIdFc := gOuterPropFc.proposedSpell.get!.spellId
  let gOuterLeftFc :=
    ((gOuterPropFc.change (.pending .none)).move outerSpellIdFc (.graveyard p1) none (cause := some testCause)).1
  let gFcIdleRev :=
    (gOuterLeftFc.pushTask
      (.work (.restorePending (.activateManaAbilities p1) none #[p1]))).runUntilIdleOrPrompt 0
  let gFcAliveRev :=
    ((gOuterPropFc.change (.pending .none)).pushTask
      (.work (.restorePending (.resolutionChoice p1 (.payProposalCost naHandId .sacrificeArtifactOrCreature))))).runUntilIdleOrPrompt 0
  let gFcSbaBase :=
    ((gOuterProp.change (.pending .none)).change (.pushContinuationFrame {})).changes #[
      .pending (.chooseReplacement p0 #[dRidA, dRidB])
    ]
  let gFcDirectRev :=
    gOuterPropFc.reverseProposedSpell (resumeContinuation := true)
  let nonActFcStashOk :=
    gFcAliveRev.proposedSpell.isNone &&
    gFcAliveRev.playersReceivePriority &&
    gFcAliveRev.priority == p1 &&
    gFcDirectRev.proposedSpell.isNone &&
    gFcDirectRev.priority == p1 &&
    gFcIdleRev.proposedSpell.isNone &&
    gFcIdleRev.priority == p1 &&
    gFcSbaBase.sbaPaused
  mustHold "1c_stackedAndFlags" stackedAndFlagsOk &&
  mustHold "1.replay" (replayOk #[gMultiFrame]) &&
  mustHold "1.replay" (replayOk #[gRevTrigPrio]) &&
  mustHold "1.replay" (replayOk #[gRevManaPrio]) &&
  mustHold "1d_nonActFcStash" nonActFcStashOk &&
  mustHold "1.replay" (replayOk #[gFcIdleRev]) &&
  mustHold "1.replay" (replayOk #[gFcAliveRev]) &&
  mustHold "1.replay" (replayOk #[gFcDirectRev])

#guard
  -- 1e. `hasControlOwner` sees `.driver (.receivePriority p2)` beneath `.work (.restorePending .none)`
  --     without duplicating `.receivePriority` when `sbaPaused`; AND reversing a proposal over an
  --     enclosing non-`sbaPaused` prompt (`chooseBool`) leaves the prompt open while keeping
  --     `.driver (.receivePriority p2)` queued at bottom!
  let gSemBase0 :=
    gRep.pushTasks #[.work (.restorePending .none), .driver (.receivePriority p2)]
  let gSemSba := gSemBase0.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))
  let gSemSbaEnsured := gSemSba.ensureControlOwner p1
  let gSemSbaDone := mustApply gSemSbaEnsured p0 (.chooseReplacement dRidA)
  let semGrants :=
    gSemSba.hasControlOwner &&
    gSemSba.queuedPriorityRecipient? == some p2 &&
    gSemSbaEnsured.tasks == #[.driver (.receivePriority p2), .work (.restorePending .none)] &&
    gSemSbaDone.pending == .none &&
    gSemSbaDone.priority == p2
  let mayBoolP0 : Pending := .resolutionChoice p0 (.chooseBool "may resolve")
  let gNonSbaRandBase :=
    (((insertObject (emptyHand g3 p0) nonActSpell p1 (.hand p1)).change (.priority p1)).change
      (.pending mayBoolP0)).pushTask (.driver (.receivePriority p2))
  let naRandId := (gNonSbaRandBase.player p1).hand.back!
  let gNonSbaRandProp :=
    (gNonSbaRandBase.pushProposalScope p1 (.spell true)).changes #[
      .proposedSpell (some {
        caster := p1, cost := ManaCost.ofColor .blue, spellId := naRandId,
        original := gNonSbaRandBase.object! naRandId,
        originalSnapshot := gNonSbaRandBase.snapshot (gNonSbaRandBase.object! naRandId) }),
      .pending .none
    ]
  let gNonSbaRandRev :=
    (gNonSbaRandProp.pushTask
      (.work (.restorePending (.resolutionChoice p1 (.payProposalCost naRandId .sacrificeArtifactOrCreature))))).runUntilIdleOrPrompt 0
  let semanticAndStashOk :=
    semGrants &&
    gNonSbaRandRev.proposedSpell.isNone &&
    !gNonSbaRandRev.hasProposalScope &&
    !gNonSbaRandRev.sbaPaused &&
    gNonSbaRandRev.pending == mayBoolP0 &&
    gNonSbaRandRev.queuedPriorityRecipient? == some p2
  mustHold "1e_semanticAndStash" semanticAndStashOk &&
  mustHold "1.replay" (replayOk #[gSemSbaDone]) &&
  mustHold "1.replay" (replayOk #[gNonSbaRandRev])

#guard
  -- 1f. `.work (.restorePending .none)` drains cleanly into outer `.work` and `.driver (.receivePriority p2)`
  --     both when idle and after answering `.chooseReplacement`.
  let gAfterFlushedOuter :=
    g3.pushTasks #[.work (.restorePending .none), .driver (.receivePriority p2)]
  let gAfterFlushedOuterRun := gAfterFlushedOuter.runUntilIdleOrPrompt 0
  let gAfterFlushedBehindInner :=
    g3.pushTasks #[
      .work (.restorePending .none),
      .work (.logMessage "after-flushed-inner"),
      .driver (.receivePriority p2)
    ]
  let gAfterFlushedBehindInnerRun := gAfterFlushedBehindInner.runUntilIdleOrPrompt 0
  let gAfterFlushedRepl :=
    (gRep.change (.pending (.chooseReplacement p0 #[dRidA, dRidB]))).pushTasks #[
      .work (.restorePending .none),
      .driver (.receivePriority p2)
    ]
  let gAfterFlushedReplDone := mustApply gAfterFlushedRepl p0 (.chooseReplacement dRidA)
  let afterFlushedOk :=
    gAfterFlushedOuter.hasControlOwner &&
    gAfterFlushedOuter.queuedPriorityRecipient? == some p2 &&
    gAfterFlushedOuterRun.pending == .none &&
    gAfterFlushedOuterRun.priority == p2 &&
    gAfterFlushedBehindInnerRun.pending == .none &&
    gAfterFlushedBehindInnerRun.log.contains "after-flushed-inner" &&
    gAfterFlushedBehindInnerRun.priority == p2 &&
    gAfterFlushedRepl.hasControlOwner &&
    gAfterFlushedReplDone.pending == .none &&
    gAfterFlushedReplDone.priority == p2
  -- 1g. Paused `crewIds` revalidation checks `g.isCreature` and total power (`crewPower?`):
  let crewManaDef : CardDef := {
    name := "P60i1 CrewManaRock"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
      effect := Effect.addMana #[.colored .green]
    }]
  }
  let gCrew0 := addPermanent (addPermanent g3 crewManaDef p0 p0) bear p0 p0
  let rockId := (gCrew0.permanentsOf p0).find? (·.name == crewManaDef.name) |>.get!.id
  let crewBearId := (gCrew0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gCrewNonCreature := gCrew0.createEffect (ContinuousEffectSpec.onlyFoodArtifact crewBearId) (cause := some testCause)
  let gCrewWeak := gCrew0.createEffect (.layered (.objects #[crewBearId]) (.ptModify (-1) 0) .untilEndOfTurn) (cause := some testCause)
  let gCrewNonCreDone :=
    gCrewNonCreature.finishActivateManaAbilityPicks p0 rockId crewManaDef.name #[.colored .green]
      #[] #[] false false (some 0) none 0 false .none (crewIds := #[crewBearId]) (crewPower? := some 2)
  let gCrewWeakDone :=
    gCrewWeak.finishActivateManaAbilityPicks p0 rockId crewManaDef.name #[.colored .green]
      #[] #[] false false (some 0) none 0 false .none (crewIds := #[crewBearId]) (crewPower? := some 2)
  let gCrewValidDone :=
    gCrew0.finishActivateManaAbilityPicks p0 rockId crewManaDef.name #[.colored .green]
      #[] #[] false false (some 0) none 0 false .none (crewIds := #[crewBearId]) (crewPower? := some 2)
  let pausedCrewRevalOk :=
    (gCrewNonCreDone.player p0).manaPool.units.isEmpty &&
    !(gCrewNonCreDone.object! crewBearId).status.tapped &&
    (gCrewWeakDone.player p0).manaPool.units.isEmpty &&
    !(gCrewWeakDone.object! crewBearId).status.tapped &&
    (gCrewValidDone.player p0).manaPool.units.size == 1 &&
    (gCrewValidDone.object! crewBearId).status.tapped
  mustHold "1f_afterFlushed" afterFlushedOk &&
  mustHold "1.replay" (replayOk #[gAfterFlushedOuterRun]) &&
  mustHold "1.replay" (replayOk #[gAfterFlushedBehindInnerRun]) &&
  mustHold "1.replay" (replayOk #[gAfterFlushedReplDone]) &&
  mustHold "1g_pausedCrewReval" pausedCrewRevalOk &&
  mustHold "1.replay" (replayOk #[gCrewNonCreDone]) &&
  mustHold "1.replay" (replayOk #[gCrewWeakDone]) &&
  mustHold "1.replay" (replayOk #[gCrewValidDone])

end Part26G1

end Phase60Item1EventAlignment

/-! ### Phase 60 Item 2: `applyRiddlesToHandLoop` / `execInspectLibrary` batch closing &
`.sphinxsApproach` paused log, `markDamageOn` `healsOther` premature/duplicate
`damageMarkedCleared` & standalone unpreventable `.shield`+`.loyalty` deferral,
`fightCreatures` & mixed/`trackExcess` `execDamage` pause-safety/deferral, 6 missing
`isPlayFromExileDeferBoundaryLeaf` leaves & lower-frame `afterRandom` order,
`interpContAnyObjId` `.afterMoveLoop` 6th arg & `.afterMoveCountersPut` remapping,
`expireMatching` `some pre` / `payCostPick` `.custom (.tapObjects ..)` / `untapPermanent`
`sbaPaused` & lazy `emitExpiredPlayFromExileLogsLazy` loops -/
section Phase60Item2EventAlignment

namespace Part26G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def sphReplA : ReplacementId := { kind := .addNoncombatDamage, object := some ⟨701⟩ }

private def sphReplB : ReplacementId := { kind := .multiplyDamage, object := some ⟨702⟩ }

-- 2c. `fightCreatures` & mixed/`trackExcess` `execDamage` pause-safety & deferral:
private def bigBear : CardDef := creature "P60i2 BigBear" ManaCost.zero #[.bear] 4 4

private def gFight0 := addPermanent (addPermanent g0 bigBear p0 p0) hero p1 p1

private def fSrcId := (gFight0.permanentsOf p0).find? (·.name == bigBear.name) |>.get!.id

#guard
  -- 2a. `applyRiddlesToHandLoop` closes batch `B1` before moving `toGy` in a fresh batch `B2`,
  --     `execInspectLibrary` chains `.finishInspectLibraryRest` cleanly, and `.sphinxsApproach`
  --     handles exile log properly!
  let gRid0 := insertObject (insertObject g0 bear p0 .exile) hero p0 .exile
  let ridIds := gRid0.objects.filter (fun o => o.zone == .exile) |>.map (·.id)
  let ridHandId := ridIds[0]!
  let ridGyId := ridIds[1]!
  let gRidResumed :=
    gRid0.applyRiddlesToHandLoop p0 #[ridHandId] #[ridGyId]
  let ridBatchIds : Array BatchId :=
    gRidResumed.events.filterMap fun ev =>
      match ev.change with
      | .rules (.zone (.moved _ _ .exile (.hand _) ..))
      | .rules (.zone (.moved _ _ .exile (.graveyard _) ..)) => ev.batch
      | _ => none
  let gInsp0 := insertObject (insertObject (insertObject g0 bear p0 (.library p0)) hero p0 (.library p0)) forest p0 (.library p0)
  let gInspDone :=
    gInsp0.applyUnified p0
      { body := .player (.inspectLibrary {
          source := .topCards .you (.const 3) false
          action := .takeMatching (.hasType .creature) (.upTo (.const 1)) (.hand .controller)
          rest := .graveyard }) } #[]
  let gInspAns :=
    match gInspDone.pending with
    | .resolutionChoice q ch => mustApply gInspDone q (defaultChoiceAction gInspDone q ch)
    | _ => gInspDone
  let sphinxDef : CardDef := {
    name := "Sphinx's Approach", manaCost := ManaCost.ofGeneric 2, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gSph0 :=
    insertObject (insertObject (insertObject (insertObject (insertObject g0
      sphinxDef p0 (.graveyard p0)) sphinxDef p0 (.graveyard p0)) sphinxDef p0 (.graveyard p0))
      sphinxDef p0 (.graveyard p0)) sphinxDef p0 (.graveyard p0)
  let gSphPausedBase :=
    (gSph0.change (.pending (.resolutionChoice p0 (.chooseBool
      "may exile Sphinx's Approach and four cards named Sphinx's Approach from your graveyard (accept), or decline"
      (cost? := some (CostSpec.ofItems #[.exile (.exact 1) .stack .self]))
      (defaultAns := .accept)
      (sourceId := some ⟨99995⟩))))).pushTask
      (.work (.logMessage "after-sphinx"))
  let gSphDone := mustApply gSphPausedBase p0 .accept
  let sphExpectedLog := s!"{(g0.player p0).name} exiles five cards named Sphinx's Approach"
  let gSphRestCheck :=
    gInsp0.stepPostStep (.finishInspectLibraryRest p0 .graveyard ((gInsp0.player p0).library.extract 0 2) testCause)
  let batchAndSphinxOk :=
    ridBatchIds.size == 2 &&
    ridBatchIds[0]! != ridBatchIds[1]! &&
    (gRidResumed.player p0).hand.size == 1 &&
    (gRidResumed.player p0).graveyard.size == 1 &&
    (gInspAns.player p0).hand.size == 1 &&
    (gInspAns.player p0).graveyard.size == 2 &&
    gSphDone.log.contains sphExpectedLog &&
    (gSphRestCheck.player p0).graveyard.size == 2
  mustHold "2a_batchAndSphinx" batchAndSphinxOk &&
  mustHold "2.replay" (replayOk #[gRidResumed]) &&
  mustHold "2.replay" (replayOk #[gInspAns]) &&
  mustHold "2.replay" (replayOk #[gSphDone]) &&
  mustHold "2.replay" (replayOk #[gSphRestCheck])

#guard
  -- 2b. `Damage.markDamageOn`: `healsOther` emits `damageMarkedCleared` exactly once on
  --     unpreventable hit and 0 times when target already departed; standalone unpreventable
  --     damage removes both `.shield` and `.loyalty` cleanly!
  let healPwDef : CardDef := {
    creature "P60i2 HealShieldPW" ManaCost.zero #[.bear] 4 4 with
    types := #[.creature, .planeswalker]
    loyalty := some 3
    staticAbilities := #[
      .replacement none (.healOtherDamageWhenDealt .self)
    ]
  }
  let gDmg0 := addPermanent g0 healPwDef p0 p0
  let hpwId := (gDmg0.permanentsOf p0).find? (·.name == healPwDef.name) |>.get!.id
  let gDmg1 :=
    (gDmg0.recordPutCounters hpwId .shield 1 (byPlayer := some p0) (cause := some testCause)).recordPutCounters
      hpwId .loyalty 3 (byPlayer := some p0) (cause := some testCause)
  let gDmgHit :=
    gDmg1.markDamageOn (gDmg1.object! hpwId) 2 "takes 2 unpreventable"
      (unpreventable := true) (cause := some testCause)
  let healClearedCount :=
    (gDmgHit.events.filter fun ev =>
      match ev.change with | .rules (.damage (.markedCleared _)) => true | _ => false).size
  let (gDmgGone0, _) := gDmg1.move hpwId (.graveyard p0) none (cause := some testCause)
  let gDmgGoneHit :=
    (gDmgGone0.pushTask
      (.work (.markDamageOn hpwId 2 "gone" false none false true (some testCause) false))).runUntilIdleOrPrompt 0
  let goneClearedCount :=
    (gDmgGoneHit.events.filter fun ev =>
      match ev.change with | .rules (.damage (.markedCleared _)) => true | _ => false).size
  let markDamageOk :=
    healClearedCount == 1 &&
    (gDmgHit.object! hpwId).status.shield == 0 &&
    (gDmgHit.object! hpwId).status.damage == 2 &&
    (gDmgHit.object! hpwId).status.counterCount .loyalty == 1 &&
    goneClearedCount == 0
  let fDstId := (gFight0.permanentsOf p1).find? (·.name == hero.name) |>.get!.id
  let gFightSba :=
    (gFight0.change (.pending (.chooseReplacement p0 #[sphReplA, sphReplB]))).fightCreatures
      (gFight0.object! fSrcId) (gFight0.object! fDstId) (cause := some testCause)
  let gFightDone := gFight0.fightCreatures (gFight0.object! fSrcId) (gFight0.object! fDstId) (cause := some testCause)
  let dmgRepA : ReplacementId := { kind := .addNoncombatDamage, object := some fSrcId }
  let dmgRepB : ReplacementId := { kind := .multiplyDamage, object := some fDstId }
  let gMix0 :=
    (gFight0.createEffect
      (.replacement {
        id := dmgRepA, source := some fSrcId, controller := some p0, affectedPlayer := p1,
        kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := dmgRepB, source := some fDstId, controller := some p0, affectedPlayer := p1,
        kind := .multiplyDamage none 2 }) (cause := some testCause)
  let excessVar : VarId := ⟨7⟩
  let gMixPaused :=
    gMix0.applyUnifiedAbility p0
      { body := .bind excessVar
          (.damage (.deal .this (.objects (.inZones .battlefield (.controlledBy .opponent))) (.const 5) { trackExcess := true }))
          (.life (.gain .you (.stepMetric .excessDamage excessVar))) } #[] (some fSrcId)
  let gMixDone :=
    match gMixPaused.pending with
    | .chooseReplacement q choices =>
      (mustApply gMixPaused q (.chooseReplacement choices[0]!)).drainPendingContinuations
    | _ => gMixPaused
  let fightAndMixedOk :=
    (gFightSba.tasks.any fun | .work (.finishPostStep (.fightCreatures ..)) => true | _ => false) &&
    (gFightDone.object! fSrcId).status.damage == 2 &&
    (gFightDone.object! fDstId).status.damage == 4 &&
    (match gMixPaused.pending with | .chooseReplacement .. => true | _ => false) &&
    gMixDone.pending == .none &&
    (gMixDone.player p0).life > (20 : Int)
  mustHold "2b_markDamage" markDamageOk &&
  mustHold "2.replay" (replayOk #[gDmgHit]) &&
  mustHold "2.replay" (replayOk #[gDmgGoneHit]) &&
  mustHold "2c_fightAndMixed" fightAndMixedOk &&
  mustHold "2.replay" (replayOk #[gFightSba]) &&
  mustHold "2.replay" (replayOk #[gFightDone]) &&
  mustHold "2.replay" (replayOk #[gMixDone])

#guard
  -- 2d. `pendingPfeCheck` queues and retains expired `.playFromExile` under lower-frame `afterRandom` pause
  --     and flushes cleanly once unpaused:
  let gEx0 := insertObject g0 bear p0 .exile
  let exId := (gEx0.objects.find? (fun o => o.zone == .exile && o.name == bear.name)).get!.id
  let gLowerRand :=
    (gEx0.createEffect (.permission (some p0) (.playFromExile exId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).changes #[
      .pushContinuationFrame { afterRandom := .gainLife p0 1 },
      .pushContinuationFrame {},
      .pushTask (.work (.logMessage "after-lower-rand")),
      .pending (.chooseReplacement p0 #[])
    ]
  let lowerEffId := (gLowerRand.activeEffects.find? (fun (_, s) =>
    match s with | .permission _ (.playFromExile oid _) _ => oid == exId | _ => false)).get!.1
  let gLowerMid := gLowerRand.expireEffectById lowerEffId
  let gLowerEmit := (gLowerMid.change (.pending .none)).flushPendingPfeCheck
  let pfeBoundariesOk :=
    gLowerMid.pendingPfeCheck.contains exId &&
    !(gLowerMid.log.any (·.endsWith "can no longer be played from exile")) &&
    gLowerEmit.pendingPfeCheck.isEmpty &&
    gLowerEmit.log.any (·.endsWith "can no longer be played from exile") &&
    gLowerEmit.tasks == #[.work (.logMessage "after-lower-rand")]
  -- 2e. `interpContAnyObjId` `.afterMoveLoop` and `.afterMoveCountersPut`
  --     remapping verified end-to-end via proposal-reversal checkpoint replay!
  let moveLoopCont : InterpCont :=
    .afterMoveLoop #[fSrcId] .graveyard .put {} testCause
  let moveCtrsCont : InterpCont :=
    .afterMoveCountersPut fSrcId #[(.plusOnePlusOne, 2)] testCause
  let contWaitState : InterpState :=
    { ctx := { controller := p0 }, queue := #[], stack := #[moveLoopCont, moveCtrsCont] }
  let gRemap0 :=
    ((gFight0.pushProposalScope p0 (.spell true)).change
      (.proposedSpell (some {
        caster := p0, cost := ManaCost.ofColor .green, spellId := fSrcId,
        original := gFight0.object! fSrcId,
        originalSnapshot := gFight0.snapshot (gFight0.object! fSrcId) }))).pushTask
      (.interp contWaitState)
  let gRemapRev := gRemap0.reverseProposedSpell (resumeContinuation := false)
  let contObjIdOk :=
    gRemapRev.tasks.isEmpty &&
    gRemapRev.topInterp?.isNone &&
    gRemap0.topInterp?.any (fun st => st.stack.size == 2)
  -- 2f. `expireMatching` passes `some pre`, `ActivationCosts.payCostPick` handles
  --     `.custom (.tapObjects ..)` as non-bf-sacrifice, and `Pumps.untapPermanent` chains on `sbaPaused`!
  let gExTwo0 := insertObject (insertObject g0 bear p0 .exile) hero p0 .exile
  let exTwoIds := gExTwo0.objects.filter (fun o => o.zone == .exile) |>.map (·.id)
  let gExTwo :=
    (gExTwo0.createEffect (.permission (some p0) (.playFromExile exTwoIds[0]! { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile exTwoIds[1]! { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let gExTwoDone := gExTwo.expireMatching fun s =>
    match s with | .permission _ (.playFromExile _ _) _ => true | _ => false
  let gUntSbaBase :=
    (gFight0.record (GameEvent.tapped gFight0.turnNumber (gFight0.snapshot (gFight0.object! fSrcId)) true (cause := testCause))).change
      (.pending (.chooseReplacement p0 #[sphReplA, sphReplB]))
  let gUntSba := gUntSbaBase.untapPermanent (gUntSbaBase.object! fSrcId) (cause := some testCause)
  let tapPickRes :=
    gFight0.payCostPick p0 none none (.custom (.tapObjects (.exact 1) (.hasType .creature))) #[fSrcId]
  let minorFixesOk :=
    (gExTwoDone.log.filter (·.endsWith "can no longer be played from exile")).size == 2 &&
    (gUntSba.object! fSrcId).status.tapped &&
    (gUntSba.tasks.any fun | .work (.untapPermanent ..) => true | _ => false) &&
    (match tapPickRes with
     | .ok gTap => (gTap.object! fSrcId).isOnBattlefield && (gTap.object! fSrcId).status.tapped
     | .error _ => false)
  mustHold "2d_pfeBoundaries" pfeBoundariesOk &&
  mustHold "2.replay" (replayOk #[gLowerEmit]) &&
  mustHold "2e_contObjId" contObjIdOk &&
  mustHold "2.replay" (replayOk #[gRemapRev]) &&
  mustHold "2f_minorFixes" minorFixesOk &&
  mustHold "2.replay" (replayOk #[gExTwoDone]) &&
  mustHold "2.replay" (replayOk #[gUntSba])

end Part26G2

end Phase60Item2EventAlignment

/-! ### Phase 60 Item 3: static-granted `.grantStatic` self-execution, expanded `Decayed`
end-of-combat sacrifice & `Myriad` non-defending-opponent end-of-combat exile, `PerObjHistState`
`.stack` `fd` / multi-player `.goaded` / Ring-bearer re-choice & control-change & `.ringTempted` /
`.command` emblem `rc?`, `wardCostsOn` face-down `.stack` Ward / `activatedAbilitiesOf` `.stack`
Morph / `coreSorceryTimingOk` Layer-6 statics / `.lki` face-down zone gate / `specAnyObjId`
`.playerRule`, and Layer-6 Flashback/Morph/Sneak + `applyKickerToProposed` `noSourceSentinelId` &
single-pass Layer-3 -/
section Phase60Item3EventAlignment

namespace Part26G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g0 := emptyHand miniAfterDraw p0

private def g3 := g0.change (.addPlayer { id := p2, name := "Liliana" })

-- 3a. Static-granted `.grantStatic` self-execution on recipient `o` (both `currentKeywords`
--     fast path `kwOnly == true` AND full `evalLayer6`).
private def selfFlyStatic : StaticAbility :=
  .continuous none { zones := .battlefield, pred := .sameAs .this } (.grantKeywords #[Keyword.flying])

private def grantStaticLord : CardDef := {
  name := "P60i3 GrantStaticLord"
  types := #[.enchantment]
  staticAbilities := #[
    .continuous none { zones := .battlefield, pred := .all #[.controlledBy .you, .hasType .creature] }
      (.grantStatic #[selfFlyStatic])
  ]
}

private def gGs := addPermanent (addPermanent g0 grantStaticLord p0 p0) bear p0 p0

private def gsBearId := (gGs.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

-- 3c. Authoritative state checks for face-down stack Morph, multi-player goad, Ring-bearer,
--     and `.command` emblem creation (replaces retired `mkHistoricalGameAt` checks):
private def morphDef : CardDef := {
  creature "P60i3 MorphCard" (ManaCost.ofGenericAndColor 3 .green) #[.beast] 4 4 with
  keywords := #[.morph (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])]
}

private def gStackFd0 := insertObject g0 morphDef p0 .stack

private def stFdId := (gStackFd0.objects.find? (fun o => o.zone == .stack)).get!.id

private def gStackFd1 := gStackFd0.record (GameEvent.turnedFaceDown gStackFd0.turnNumber (gStackFd0.snapshot (gStackFd0.object! stFdId)) (cause := testCause))

#guard
  let grantStaticSelfExecOk :=
    (gGs.currentKeywords (gGs.object! gsBearId)).contains Keyword.flying &&
    !(gGs.staticAbilities (gGs.object! gsBearId)).isEmpty
  -- 3b. Expanded `Decayed` creates `.endOfCombatSacrifice` (no leaked command emblem) and
  --     sacrifices at `.endOfCombat`; expanded `Myriad` excludes defending player and creates
  --     `.endOfCombatExile` delayed trigger that exiles at `.endOfCombat`!
  let decayedDef : CardDef := {
    creature "P60i3 DecayedZombie" ManaCost.zero #[.zombie] 2 2 with
    keywords := #[.simple .decayed]
  }
  let gDec0 := addPermanent g0 decayedDef p0 p0
  let decId := (gDec0.permanentsOf p0).find? (·.name == decayedDef.name) |>.get!.id
  let decTrig := (gDec0.triggeredAbilities (gDec0.object! decId))[0]!
  let gDecResolved := gDec0.applyUnifiedAbility p0 decTrig.effect #[] (some decId)
  let gDecEoc := gDecResolved.beginStep .endOfCombat
  let gDecAfter := if !gDecEoc.stack.isEmpty then gDecEoc.resolveTop else gDecEoc
  let myriadDef : CardDef := {
    creature "P60i3 MyriadKnight" ManaCost.zero #[.knight] 3 3 with
    keywords := #[.simple .myriad]
  }
  -- 2-player game: defending player is `p1`, so NO other opponent exists -> Myriad creates 0 tokens!
  let gMyr2p0 := addPermanent g0 myriadDef p0 p0
  let myr2Id := (gMyr2p0.permanentsOf p0).find? (·.name == myriadDef.name) |>.get!.id
  let gMyr2Atk := gMyr2p0.record (GameEvent.attacked gMyr2p0.turnNumber p0 (gMyr2p0.snapshot (gMyr2p0.object! myr2Id)) p1)
  let myr2Trig := (gMyr2Atk.triggeredAbilities (gMyr2Atk.object! myr2Id))[0]!
  let gMyr2Res := gMyr2Atk.applyUnifiedAbility p0 myr2Trig.effect #[] (some myr2Id)
  -- 3-player game: attacking `p1` creates 1 token for `p2` and registers `.endOfCombatExile`!
  let gMyr3p0 := (addPermanent g3 myriadDef p0 p0).record (GameEvent.stepBegan g3.turnNumber .declareAttackers)
  let myr3Id := (gMyr3p0.permanentsOf p0).find? (·.name == myriadDef.name) |>.get!.id
  let gMyr3Atk := gMyr3p0.record (GameEvent.attacked gMyr3p0.turnNumber p0 (gMyr3p0.snapshot (gMyr3p0.object! myr3Id)) p1)
  let myr3Trig := (gMyr3Atk.triggeredAbilities (gMyr3Atk.object! myr3Id))[0]!
  let gMyr3Res := gMyr3Atk.applyUnifiedAbility p0 myr3Trig.effect #[] (some myr3Id)
  let gMyr3Accept :=
    match gMyr3Res.pending with
    | .resolutionChoice q _ => mustApply gMyr3Res q .accept
    | _ => gMyr3Res
  let gMyr3Tok :=
    match gMyr3Accept.pending with
    | .resolutionChoice q ch => mustApply gMyr3Accept q (defaultChoiceAction gMyr3Accept q ch)
    | _ => gMyr3Accept
  let gMyr3Eoc := gMyr3Tok.beginStep .endOfCombat
  let gMyr3After := if !gMyr3Eoc.stack.isEmpty then gMyr3Eoc.resolveTop else gMyr3Eoc
  let decayedAndMyriadOk :=
    gDecResolved.delayedTriggers.any (fun dt => dt.kind == .endOfCombatSacrifice decId) &&
    !(gDecResolved.objects.any (·.zone == .command)) &&
    !(gDecAfter.findObject? decId).any (·.isOnBattlefield) &&
    gMyr2Res.pending == .none &&
    (gMyr2Res.permanentsOf p0).size == 1 &&
    gMyr3Tok.delayedTriggers.any (fun dt => match dt.kind with | .endOfCombatExile _ => true | _ => false) &&
    (gMyr3Tok.permanentsOf p0).size == 2 &&
    (gMyr3After.permanentsOf p0).size == 1
  mustHold "3a_grantStaticSelfExec" grantStaticSelfExecOk &&
  mustHold "3b_decayedAndMyriad" decayedAndMyriadOk &&
  mustHold "3.replay" (replayOk #[gDecAfter]) &&
  mustHold "3.replay" (replayOk #[gMyr2Res]) &&
  mustHold "3.replay" (replayOk #[gMyr3After])

#guard
  let gStackFd2 := gStackFd1.record (GameEvent.turnedFaceUp gStackFd1.turnNumber (gStackFd1.snapshot (gStackFd1.object! stFdId)) (cause := testCause))
  let gGoad0 := addPermanent g3 bear p0 p0
  let goadId := (gGoad0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gGoad1 := gGoad0.record (GameEvent.designation gGoad0.turnNumber (gGoad0.snapshot (gGoad0.object! goadId)) (.goaded p1 true) true testCause)
  let gGoad1Dup := gGoad1.record (GameEvent.designation gGoad1.turnNumber (gGoad1.snapshot (gGoad1.object! goadId)) (.goaded p1 true) true testCause)
  let gGoad1Perm := gGoad1Dup.record (GameEvent.designation gGoad1Dup.turnNumber (gGoad1Dup.snapshot (gGoad1Dup.object! goadId)) (.goaded p1 false) true testCause)
  let gGoad2 := gGoad1Perm.record (GameEvent.designation gGoad1Perm.turnNumber (gGoad1Perm.snapshot (gGoad1Perm.object! goadId)) (.goaded p2 true) true testCause)
  let gRing0 := addPermanent g0 bear p0 p0
  let ringId := (gRing0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gRing1 := gRing0.setRingBearer p0 ringId
  let gRing2 := (gRing1.setRingBearer p0 ringId).record
    (GameEvent.ringTempted gRing1.turnNumber p0 (some ringId) 2 (cause := some testCause))
  let gRingCtrl :=
    (gRing2.createEffect (.control ringId p1) (cause := some testCause)).checkSBA
  let embDef : CardDef := { name := "P60i3 Emblem", types := #[] }
  let embId : ObjectId := ⟨g0.nextObjectId⟩
  let embObj : GameObject := {
    id := embId, printed := embDef, owner := p0, controller := some p0, zone := .command,
    timestamp := g0.timestamp + 1
  }
  let gEmb1 := g0.record (GameEvent.created g0.turnNumber p0 (g0.snapshot embObj) (cause := testCause))
  let gEmb2 := gEmb1.gainLife p0 1 (cause := some testCause)
  let histLkiOk :=
    (gStackFd1.object! stFdId).status.faceDown &&
    gStackFd1.name (gStackFd1.object! stFdId) == "" &&
    !(gStackFd2.object! stFdId).status.faceDown &&
    (gGoad1.object! goadId).status.goaded &&
    (gGoad1.object! goadId).status.goadedBy == #[p1] &&
    (gGoad1.object! goadId).status.goadedUntilNextTurnOf == #[p1] &&
    (gGoad1Dup.object! goadId).status.goaded &&
    (gGoad1Dup.object! goadId).status.goadedBy == #[p1] &&
    (gGoad1Dup.object! goadId).status.goadedUntilNextTurnOf == #[p1] &&
    (gGoad1Perm.object! goadId).status.goaded &&
    (gGoad1Perm.object! goadId).status.goadedBy == #[p1] &&
    (gGoad1Perm.object! goadId).status.goadedUntilNextTurnOf == #[] &&
    (gGoad2.object! goadId).status.goadedBy == #[p1, p2] &&
    (gRing1.player p0).ringBearerId == some ringId &&
    (gRing2.player p0).ringBearerId == some ringId &&
    (gRingCtrl.player p0).ringBearerId == none &&
    (gEmb2.object! embId).controller == some p0
  mustHold "3c_histLki" histLkiOk &&
  mustHold "3.replay" (replayOk #[gStackFd2]) &&
  mustHold "3.replay" (replayOk #[gGoad2]) &&
  mustHold "3.replay" (replayOk #[gRingCtrl]) &&
  mustHold "3.replay" (replayOk #[gEmb2])

#guard
  -- 3d. `wardCostsOn` face-down `.stack` Ward, `activatedAbilitiesOf` `.stack` Morph exclusion,
  --     `coreSorceryTimingOk` Layer-6 static, `.lki` face-down zone gate, and `.playerRule`
  --     `srcId?` proposal-reversal tracking (`specAnyObjId`)!
  let gStackWard :=
    gStackFd1.createEffect
      (.layered (.objects #[stFdId]) (.abilities { keywords := #[.ward (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let wardOnStackFd := gStackWard.wardCostsOn (gStackWard.object! stFdId)
  let actOnStackFd := gStackFd1.activatedAbilitiesOf (gStackFd1.object! stFdId)
  let sorcDef : CardDef := {
    name := "P60i3 SlowSorc", manaCost := ManaCost.ofGeneric 1, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let selfFlashStatic : StaticAbility :=
    .ruleModifying none (.play (.castAsThoughFlash .you .anyObject true none))
  let gSorc0 :=
    ((insertObject g0 sorcDef p0 (.hand p0)).record (GameEvent.stepBegan g0.turnNumber .combatDamage)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }])
  let sorcHandId := (gSorc0.player p0).hand.back!
  let gSorcFlash :=
    gSorc0.createEffect
      (.layered (.objects #[sorcHandId]) (.abilities { staticAbilities := #[selfFlashStatic] } .none) .untilEndOfTurn)
      (cause := some testCause)
  let fdExileEo : EventObject := {
    id := some ⟨888⟩, owner := p0, zone := .exile, name := "VisibleExile",
    printed := some { bear with name := "VisibleExile", manaCost := ManaCost.ofGeneric 4 },
    manaValue := 4, keywords := #[Keyword.flying], faceDown := true
  }
  let fdLkiObj := lkiEventObjectAsGameObject fdExileEo
  let protRuleSpec : ContinuousEffectSpec :=
    .playerRule p0 (.protectionFrom (.color (.literal .red)) (some gsBearId) (some p0)) .untilEndOfTurn
  let gProtRuleProp :=
    ((gGs.pushProposalScope p0 (.spell true)).change
      (.proposedSpell (some {
        caster := p0, cost := ManaCost.ofColor .red, spellId := gsBearId,
        original := gGs.object! gsBearId,
        originalSnapshot := gGs.snapshot (gGs.object! gsBearId) }))).createEffect
      protRuleSpec (cause := some testCause)
  let gProtRuleRev := gProtRuleProp.reverseProposedSpell (resumeContinuation := false)
  let faceDownAndFastPathOk :=
    wardOnStackFd.size == 1 &&
    actOnStackFd.isEmpty &&
    !gSorc0.timingAllowsCast p0 sorcDef (card? := some (gSorc0.object! sorcHandId)) &&
    gSorcFlash.timingAllowsCast p0 sorcDef (card? := some (gSorcFlash.object! sorcHandId)) &&
    fdLkiObj.printed.name == "VisibleExile" &&
    EvalExpr.viewManaCost g0 (.lki fdExileEo) == ManaCost.ofGeneric 4 &&
    EvalExpr.viewHasKeyword g0 (.lki fdExileEo) (.simple .flying) &&
    gProtRuleRev.activeEffects.size == gGs.activeEffects.size
  mustHold "3d_faceDownAndFastPath" faceDownAndFastPathOk &&
  mustHold "3.replay" (replayOk #[gGs]) &&
  mustHold "3.replay" (replayOk #[gStackWard]) &&
  mustHold "3.replay" (replayOk #[gSorcFlash])

#guard
  -- 3e. Layer-6 Flashback (`Costs` + `Timing`), Layer-6 Morph (`mayPlayFromLibraryTop`),
  --     Layer-6 Sneak (`CastSpell.announceX`), and `applyKickerToProposed` `noSourceSentinelId`!
  let gySpellDef : CardDef := {
    name := "P60i3 GyBolt", manaCost := ManaCost.ofGenericAndColor 4 .red, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gyFlashbackLord : CardDef := {
    name := "P60i3 GyFlashbackLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.graveyard], owner := .ofPlayer .you }, pred := .hasType .sorcery }
        (.grantKeywords #[.flashback (CostSpec.ofItems #[.mana (ManaCost.ofColor .red)])])
    ]
  }
  let gFb := insertObject (addPermanent g0 gyFlashbackLord p0 p0) gySpellDef p0 (.graveyard p0)
  let fbId := (gFb.player p0).graveyard.back!
  let fbObj := gFb.object! fbId
  let fbMana := gFb.playManaCost { fbObj with controller := some p0 } (gFb.baseCard fbObj)
  let libMorphLord : CardDef := {
    name := "P60i3 LibMorphLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.library], owner := .ofPlayer .you }, pred := .hasType .sorcery }
        (.grantKeywords #[.morph (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])]),
      .ruleModifying none (.play (.mayPlayFrom .you .library (.hasType .creature) false))
    ]
  }
  let gLibMorph := insertObject (addPermanent g0 libMorphLord p0 p0) gySpellDef p0 (.library p0)
  let libTopObj := gLibMorph.object! (gLibMorph.player p0).library.back!
  let redTaxDef : CardDef := {
    name := "P60i3 RedTax", types := #[.enchantment]
    staticAbilities := #[
      .costModifier none (.spells .any (.hasColor (.literal .red))) (.increaseGeneric (.const 4))
    ]
  }
  let gMorphKick0 :=
    (insertObject (addPermanent g0 redTaxDef p0 p0) morphDef p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }])
  let mkHandId := (gMorphKick0.player p0).hand.back!
  let gMorphKickCol :=
    gMorphKick0.createEffect
      (.layered (.objects #[mkHandId]) (.colors .set (ColorSet.ofList [.red])) .indefinite)
      (cause := some testCause)
  let gMorphProposed := mustApply gMorphKickCol p0 (.cast mkHandId)
  let gMorphAnnounced := mustApply gMorphProposed p0 (.announceAlternativeCast true)
  let sneakXDef : CardDef := {
    creature "P60i3 SneakX" { symbols := #[.x, .colored .blue] } #[.ninja] 2 2 with
    types := #[.creature]
  }
  let sneakLordDef : CardDef := {
    name := "P60i3 SneakLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.hand], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.grantKeywords #[.sneak (CostSpec.ofItems #[.mana { symbols := #[.x, .colored .black] }])])
    ]
  }
  let gSneak0 :=
    (addPermanent (insertObject (addPermanent g0 sneakLordDef p0 p0) sneakXDef p0 (.hand p0)) bear p0 p0).record
      (GameEvent.stepBegan g0.turnNumber .declareBlockers)
  let snHandId := (gSneak0.player p0).hand.back!
  let snBearId := (gSneak0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gSneakAtk :=
    gSneak0.record (GameEvent.attacked gSneak0.turnNumber p0 (gSneak0.snapshot (gSneak0.object! snBearId)) p1)
  let (gSneakStack, snStackId) := gSneakAtk.move snHandId .stack (some p0) (cause := some testCause)
  let gSneakProp :=
    (gSneakStack.pushProposalScope p0 (.spell true)).changes #[
      .proposedSpell (some {
        caster := p0, cost := { symbols := #[.x, .colored .black] },
        spellId := snStackId, original := gSneakAtk.object! snHandId,
        originalSnapshot := gSneakAtk.snapshot (gSneakAtk.object! snHandId),
        sneakAttacker := some snBearId }),
      .pending (.chooseX p0)
    ]
  let gSneakX := mustApply gSneakProp p0 (.chooseX 2)
  let layer6CastingOk :=
    gFb.mayPlayFromGraveyard p0 fbObj &&
    fbMana == ManaCost.ofColor .red &&
    gLibMorph.mayPlayFromLibraryTop p0 libTopObj &&
    gMorphAnnounced.proposedSpell.any (fun pr => pr.cost == ManaCost.ofGeneric 3) &&
    gSneakX.proposedSpell.any (fun pr => pr.cost == { symbols := #[.generic 2, .colored .black] })
  mustHold "3e_layer6Casting" layer6CastingOk &&
  mustHold "3.replay" (replayOk #[gFb]) &&
  mustHold "3.replay" (replayOk #[gLibMorph]) &&
  mustHold "3.replay" (replayOk #[gMorphAnnounced]) &&
  mustHold "3.replay" (replayOk #[gSneakX])

end Part26G3

end Phase60Item3EventAlignment

/-! ### Phase 60 Item 4: no-mana-cost `flashbackUntilEot` / taxed-without-alt `playManaCost`,
origin-zone Layer-6 Morph/Impending across `Part25.lean:917–938` & Layer-6
`beginResolutionCastTargets`, `solveHybridsPay` global multi-hybrid tier optimization, non-mana
`crewExcludesSelf`, `removeAnyNumberPlusOne` at `X = 0` & Layer-6 hand/gy mana abilities,
`PlayPermission.landsAllowed` `anyManaColor` & `mayCastStyle`, empty-option `defaultChoiceAction` /
`maxTimes == 0` / `.mayCastCards` `forcedPerm`, and `copyAndCast` `freeCast := false` /
`grantPlayPermToMoved` / `mayCastExiledElseDamage` / hand-graveyard `isDiscardableCard` -/
section Phase60Item4EventAlignment

namespace Part26G4

private def p0 : PlayerId := ⟨0⟩

private def g0 := emptyHand miniAfterDraw p0

#guard
  -- 4a. No-mana-cost `flashbackUntilEot` and taxed-without-alt `playManaCost` both return
  --     unpayable `ManaCost.empty` (CR 118.6 / 702.34a / 601.2f).
  let noCostSpell : CardDef := {
    name := "P60i4 NoCostSorc", manaCost := ManaCost.empty, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let taxAllDef : CardDef := {
    name := "P60i4 TaxAll", types := #[.enchantment]
    staticAbilities := #[
      .costModifier none (.spells .any .anyObject) (.increaseGeneric (.const 1))
    ]
  }
  let gNc0 := insertObject (addPermanent g0 taxAllDef p0 p0) noCostSpell p0 (.graveyard p0)
  let ncId := (gNc0.player p0).graveyard.back!
  let gNcFb := gNc0.createEffect (ContinuousEffectSpec.flashbackUntilEot ncId) (cause := some testCause)
  let ncObj := gNcFb.object! ncId
  let noCostHolesOk :=
    gNcFb.playManaCost { ncObj with controller := some p0 } noCostSpell == ManaCost.empty &&
    gNc0.playManaCost { ncObj with controller := some p0 } noCostSpell == ManaCost.empty
  -- 4b. Origin-zone Layer-6 Morph/Impending stays visible after moving to `.stack` (opening
  --     `.chooseKicker p0` and casting face-down cleanly), AND `beginResolutionCastTargets`
  --     reads Layer-6 granted `kicker`!
  let morphGrantExDef : CardDef := {
    name := "P60i4 MorphGrantEx", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.exile], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.grantKeywords #[.morph (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])])
    ]
  }
  let bigBearDef : CardDef := creature "P60i4 BigBear" (ManaCost.ofGeneric 7) #[.bear] 5 5
  let gOrigMorph0 :=
    (insertObject (addPermanent g0 morphGrantExDef p0 p0) bigBearDef p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let bigExId := (gOrigMorph0.objects.find? (fun o => o.zone == .exile && o.name == bigBearDef.name)).get!.id
  let origMorphChoice : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[bigExId]
      withoutPaying := false
      exileInstantSorceryInstead := false
      defaultTryCast := true
      agentTryCast := true
    }
  let gOrigMorphPrompt :=
    gOrigMorph0.change (.pending (.resolutionChoice p0 origMorphChoice))
  let gOrigMorphCast :=
    mustApply gOrigMorphPrompt p0 (defaultChoiceAction gOrigMorphPrompt p0 origMorphChoice)
  let gOrigMorphFaceDown := mustApply gOrigMorphCast p0 (.announceAlternativeCast true)
  let kickerLordDef : CardDef := {
    name := "P60i4 KickerLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.stack], owner := .ofPlayer .you }, pred := .hasType .instant }
        (.grantKeywords #[.kicker (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1)])])
    ]
  }
  let plainInst : CardDef := {
    name := "P60i4 PlainInst", manaCost := ManaCost.zero, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gResKick0 := insertObject (addPermanent g0 kickerLordDef p0 p0) plainInst p0 .exile
  let resKickId := (gResKick0.objects.find? (fun o => o.zone == .exile && o.name == plainInst.name)).get!.id
  let gResKickPrompt := gResKick0.castAsPartOfResolution p0 resKickId (withoutManaCost := true)
  let originMorphAndResKickOk :=
    gOrigMorphCast.pending == .chooseAlternativeCast p0 .morph &&
    gOrigMorphFaceDown.proposedSpell.any (fun pr => (gOrigMorphFaceDown.object! pr.spellId).status.faceDown) &&
    gResKickPrompt.pending == .chooseKicker p0
  mustHold "4a_noCostHoles" noCostHolesOk &&
  mustHold "4.replay" (replayOk #[gNcFb]) &&
  mustHold "4b_originMorphAndResKick" originMorphAndResKickOk &&
  mustHold "4.replay" (replayOk #[gOrigMorphFaceDown]) &&
  mustHold "4.replay" (replayOk #[gResKickPrompt])

#guard
  -- 4c. `solveHybridsPay` global multi-hybrid tier optimization:
  --     cost `{U/W}{U/B}`, pool `{W}(restricted), {U}(restricted), {B}(unrestricted)` spends
  --     BOTH restricted `{W}` (for `{U/W}`) and restricted `{U}` (for `{U/B}`), leaving `{B}`!
  let hybridCost : ManaCost := { symbols := #[.hybrid .blue .white, .hybrid .blue .black] }
  let restr : ManaSpendRestriction := .onlyForSpells (.hasType .instant)
  let pool : ManaPool := {
    units := #[
      { mana := .colored .white, restriction := some restr },
      { mana := .colored .blue, restriction := some restr },
      { mana := .colored .black }
    ]
  }
  let spendCtx : ManaSpend := { spell := true, types := #[.instant] }
  let globalHybridOk :=
    match pool.payUnits? hybridCost spendCtx with
    | some (remPool, _) => remPool.units == #[{ mana := .colored .black }]
    | none => false
  -- 4d. Non-mana `crewExcludesSelf`: custom `.tapObjects (.totalPowerAtLeast 2)` WITHOUT
  --     `.otherThan .this` allows a 2/2 creature to tap itself when `!ab.cost.tap`!
  let selfCrewDef : CardDef := {
    creature "P60i4 SelfCrew" ManaCost.zero #[.bear] 2 2 with
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapObjects (.totalPowerAtLeast (.const 2)) (.all #[.hasType .creature, .tapped false, .controlledBy .you])]
      effect := Effect.gainLife 2
    }]
  }
  let gSelfCrew0 := addPermanent g0 selfCrewDef p0 p0
  let selfCrewId := (gSelfCrew0.permanentsOf p0).find? (·.name == selfCrewDef.name) |>.get!.id
  let gSelfCrewPrompt := mustApply gSelfCrew0 p0 (.activate selfCrewId 0)
  let gSelfCrewDone :=
    match gSelfCrewPrompt.pending with
    | .resolutionChoice q ch => mustApply gSelfCrewPrompt q (defaultChoiceAction gSelfCrewPrompt q ch)
    | _ => gSelfCrewPrompt
  let selfCrewOk :=
    (match gSelfCrewPrompt.pending with | .resolutionChoice _ (.payProposalCost _ (.crew ..)) => true | _ => false) &&
    gSelfCrewDone.pending == .none &&
    (gSelfCrewDone.object! selfCrewId).status.tapped &&
    !gSelfCrewDone.stack.isEmpty
  -- 4e. `removeAnyNumberPlusOne` usable at `X = 0` (`LandsAndMana.hasUsableNonPlainManaAbility`) &
  --     Layer-6 hand/graveyard mana abilities (`LandsAndMana.hasUsableNonPlainManaAbility`)!
  let zeroPlusOneManaDef : CardDef := {
    name := "P60i4 ZeroPlusOneMana", types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.tapSelf, .removeCounters .anyNumber (some .plusOnePlusOne) .self]
      effect := Effect.addMana #[.colored .green]
    }]
  }
  let gZpo0 := addPermanent g0 zeroPlusOneManaDef p0 p0
  let zpoId := (gZpo0.permanentsOf p0).find? (·.name == zeroPlusOneManaDef.name) |>.get!.id
  let zpoProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.ofColor .green
    spellId := zpoId
    original := gZpo0.object! zpoId
    originalSnapshot := gZpo0.snapshot (gZpo0.object! zpoId)
    sourceId := some zpoId
    removePlusOneX := true
  }
  let handManaGrantDef : CardDef := {
    name := "P60i4 HandManaGrant", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.hand], owner := .ofPlayer .you }, pred := .hasType .creature }
        (.grantActivated #[{
          cost := CostSpec.ofItems #[.exile (.exact 1) .yourHand .self]
          effect := Effect.addMana #[.colored .red]
        }])
    ]
  }
  let gHandMana0 := insertObject (addPermanent g0 handManaGrantDef p0 p0) bear p0 (.hand p0)
  let zeroPlusAndHandManaOk :=
    gZpo0.hasUsableNonPlainManaAbility p0 &&
    gZpo0.hasUsableNonPlainManaAbility p0 (prop? := some zpoProp) &&
    gHandMana0.hasUsableNonPlainManaAbility p0
  mustHold "4c_globalHybrid" globalHybridOk &&
  mustHold "4d_selfCrew" selfCrewOk &&
  mustHold "4.replay" (replayOk #[gSelfCrewDone]) &&
  mustHold "4e_zeroPlusAndHandMana" zeroPlusAndHandManaOk &&
  mustHold "4.replay" (replayOk #[gZpo0]) &&
  mustHold "4.replay" (replayOk #[gHandMana0])

#guard
  -- 4f. `PlayPermission.landsAllowed` preserved with `anyManaColor := true` AND set to
  --     `!mayCastStyle` in `exileTopForPlayLoop`!
  let gExLandPlay0 := insertObject (insertObject g0 forest p0 .exile) mountain p0 .exile
  let gExLandAnyMana :=
    gExLandPlay0.applyUnified p0
      { body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
          { duration := .untilEndOfTurn, anyManaColor := true, landsAllowed := true, freeCast := false }) } #[]
  let exLandPermCount :=
    (gExLandAnyMana.activeEffects.filter fun (_, s) =>
      match s with | .permission _ (.playFromExile _ pm) _ => pm.landsAllowed && pm.anyMana | _ => false).size
  let gExTopCast0 := insertObject g0 bear p0 (.library p0)
  let gExTopCast := gExTopCast0.applyUnified p0
    { body := .moveZone (.topOfLibrary .you (.const 1)) .exile .exile
        { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false } } } #[]
  let exTopCastPerm :=
    gExTopCast.activeEffects.findSome? fun (_, s) =>
      match s with | .permission _ (.playFromExile _ pm) _ => some pm | _ => none
  let gExTopLandCast0 := insertObject g0 forest p0 (.library p0)
  let gExTopLandCast := gExTopLandCast0.applyUnified p0
    { body := .moveZone (.topOfLibrary .you (.const 1)) .exile .exile
        { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false } } } #[]
  let landsAllowedFixOk :=
    exLandPermCount == 2 &&
    exTopCastPerm.any (!·.landsAllowed) &&
    !gExTopLandCast.activeEffects.any fun (_, s) =>
      match s with | .permission _ (.playFromExile ..) _ => true | _ => false
  mustHold "4f_landsAllowedFix" landsAllowedFixOk &&
  mustHold "4.replay" (replayOk #[gExLandAnyMana]) &&
  mustHold "4.replay" (replayOk #[gExTopCast])

#guard
  -- 4g. Empty-option `defaultChoiceAction` vs `answerResolutionChoice` (all 6 arms),
  --     `chooseBool` with `maxTimes == 0`, and `castDuringResolution` `forcedPerm`!
  let emptyChoices : Array ResolutionChoice := #[
    .chooseOption (.mode (.interp false "top" none true 0 none) #[] "choose an alliance mode"),
    .chooseOption (.mode (.interp false "top" none false 0 none) #[] "choose a mode"),
    .chooseOption (.mode (.stackTriggerUnused ⟨99996⟩ none false) #[] "choose an unused mode"),
    .chooseOption (.mode (.stackTrigger ⟨99996⟩ 0 1 #[]) #[] "choose up to 1 mode"),
    .chooseObjects {
      candidates := #[]
      prompt := "choose an Army to amass Orcs 1"
      policy := .range 0 1 true
      defaultPick := .newest
      action := .amassArmy .orc 1 none
      liveZone? := some .battlefield
    },
    .chooseObjects {
      candidates := #[]
      prompt := "choose an object to copy"
      policy := .range 1 1 false
      defaultPick := .first 1
      action := .createTokenCopy #[] 1 false false none #[] none none #[]
      autoResolveOnSingle := true
    }
  ]
  let emptyDeclineAllOk :=
    emptyChoices.all fun ch =>
      let gP := g0.change (.pending (.resolutionChoice p0 ch))
      let act := defaultChoiceAction gP p0 ch
      match gP.apply p0 act with
      | .ok gDone => gDone.pending == .none
      | .error _ => false
  let gRefZero :=
    g0.record (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }])
  let refZeroCh : ResolutionChoice :=
    .chooseBool "may pay {1} up to 0 times"
      (cost? := some (CostSpec.ofMana (ManaCost.ofGeneric 1)))
      (maxTimes := 0)
      (defaultAns := .acceptIfPayable)
  let refZeroAct := defaultChoiceAction gRefZero p0 refZeroCh
  let morphLandDef : CardDef := {
    name := "P60i4 ForcedMorphLand", manaCost := ManaCost.empty, types := #[.land]
    keywords := #[.morph (CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)])]
  }
  let gForced0 :=
    (insertObject g0 morphLandDef p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let forcedExId := (gForced0.objects.find? (fun o => o.zone == .exile && o.name == morphLandDef.name)).get!.id
  let gForced1 :=
    gForced0.createEffect
      (.permission (some p0) (.playFromExile forcedExId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
  let forcedChoice : ResolutionChoice :=
    .castDuringResolution {
      eligible := #[forcedExId]
      withoutPaying := false
      exileInstantSorceryInstead := false
      defaultTryCast := true
      agentTryCast := true
    }
  let gForcedPrompt := gForced1.change (.pending (.resolutionChoice p0 forcedChoice))
  let forcedDefAct := defaultChoiceAction gForcedPrompt p0 forcedChoice
  let gForcedCast := mustApply gForcedPrompt p0 forcedDefAct
  let forcedManualErr :=
    match gForcedPrompt.apply p0 (.cast forcedExId) with
    | .error _ => true
    | .ok _ => false
  let choiceSoundnessOk :=
    emptyDeclineAllOk &&
    (match refZeroAct with | .decline => true | _ => false) &&
    (match forcedDefAct with | .decline => true | _ => false) &&
    forcedManualErr &&
    gForcedCast.pending == .none
  mustHold "4g_choiceSoundness" choiceSoundnessOk &&
  mustHold "4.replay" (replayOk #[gForcedCast])

#guard
  -- 4h. `copyAndCast` `freeCast := false` (both single-copy & multi-copy `castDuringResolution`
  --     require paying mana!) and hand/graveyard `isDiscardableCard`!
  let paidCopySpell : CardDef := {
    name := "P60i4 PaidCopySpell", manaCost := ManaCost.ofGenericAndColor 1 .blue, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gCopySingle0 := insertObject g0 paidCopySpell p0 .exile
  let gCopySinglePrompt :=
    gCopySingle0.applyUnified p0
      { body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
          { duration := .untilEndOfTurn, copyAndCast := true, freeCast := false, maxCasts? := some 1 }) } #[]
  let gCopySingleAccept :=
    match gCopySinglePrompt.pending with
    | .resolutionChoice q (.castDuringResolution { cleanup := .ceaseCopy, .. }) => mustApply gCopySinglePrompt q .accept
    | _ => gCopySinglePrompt
  let gCopyMulti0 := insertObject (insertObject g0 paidCopySpell p0 .exile) paidCopySpell p0 .exile
  let gCopyMultiPrompt :=
    gCopyMulti0.applyUnified p0
      { body := .stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
          { duration := .untilEndOfTurn, copyAndCast := true, freeCast := false }) } #[]
  let gCopyMultiCast :=
    match gCopyMultiPrompt.pending with
    | .resolutionChoice q (.castDuringResolution { eligible := ids, cleanup := .multiFreeCopies .., .. }) =>
      mustApply gCopyMultiPrompt q (.cast ids[0]!)
    | _ => gCopyMultiPrompt
  let nonCardTok : CardDef := {
    creature "P60i4 NonCardTok" ManaCost.empty #[.goblin] 1 1 with
    isToken := true
  }
  let (gTokZone0, tokObj) := g0.createOneToken p0 nonCardTok (cause := some testCause)
  let (gTokGy, tokGyId) := gTokZone0.move tokObj.id (.graveyard p0) none (cause := some testCause)
  let (gTokHand0, tokObj2) := g0.createOneToken p0 nonCardTok (cause := some testCause)
  let (gTokHand, _) := gTokHand0.move tokObj2.id (.hand p0) none (cause := some testCause)
  -- `grantPlayPermToMoved` skips non-castable tokens moved to exile:
  let gTokExGrant :=
    gTokZone0.applyUnified p0
      { body := .moveZone (.inZones .battlefield (.isToken true)) .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := true } } } #[]
  -- `putToBattlefieldLoop` (`onlyFoodArtifact := true`) skips non-card tokens in graveyard (CR 111.8):
  let gTokFoodPut := gTokGy.putToBattlefieldLoop p0 #[tokGyId] (onlyFoodArtifact := true)
  -- `mayCastOrPlay` (`castNow := true`) respects `perm.filter?` and `perm.maxTotalManaValue?`:
  let gElseDmg0 := insertObject g0 paidCopySpell p0 .exile
  let gElseDmgFiltered :=
    gElseDmg0.applyUnified p0
      { body := .bind ⟨3⟩
          (.stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
            { duration := .untilEndOfTurn, castNow := true, filter? := some (.hasType .creature),
              maxTotalManaValue? := some (.const 1) }))
          (.ifCond (.not (.stepSucceeded ⟨3⟩))
            (.damage (.deal .this (.players (.matching .opponent .any)) (.const 2) {}))
            .noop) } #[]
  let copyAndDiscardableOk :=
    gCopySingleAccept.pending == .activateManaAbilities p0 &&
    gCopySingleAccept.proposedSpell.any (fun pr => pr.cost == ManaCost.ofGenericAndColor 1 .blue) &&
    gCopyMultiCast.pending == .activateManaAbilities p0 &&
    gCopyMultiCast.proposedSpell.any (fun pr => pr.cost == ManaCost.ofGenericAndColor 1 .blue) &&
    gTokGy.gyCreatureCards p0 == 0 &&
    EvalExpr.evalValue gTokGy { controller := p0 } (.playerMetric .graveyardSize .you) == 0 &&
    EvalExpr.evalValue gTokHand { controller := p0 } (.playerMetric .handSize .you) == 0 &&
    (EvalExpr.evalObjects gTokGy { controller := p0 } (.inZones { zones := #[.graveyard], owner := .ofPlayer .you } .anyObject)).isEmpty &&
    (EvalExpr.evalObjects gTokHand { controller := p0 } (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject)).isEmpty &&
    !(gTokExGrant.activeEffects.any fun (_, s) => match s with | .permission _ (.playFromExile _ _) _ => true | _ => false) &&
    (gTokFoodPut.permanentsOf p0).isEmpty &&
    gElseDmgFiltered.pending == .none &&
    (gElseDmgFiltered.player ⟨1⟩).life == (18 : Int)
  mustHold "4h_copyAndDiscardable" copyAndDiscardableOk &&
  mustHold "4.replay" (replayOk #[gCopySingleAccept]) &&
  mustHold "4.replay" (replayOk #[gCopyMultiCast]) &&
  mustHold "4.replay" (replayOk #[gTokGy]) &&
  mustHold "4.replay" (replayOk #[gTokHand]) &&
  mustHold "4.replay" (replayOk #[gTokExGrant]) &&
  mustHold "4.replay" (replayOk #[gTokFoodPut]) &&
  mustHold "4.replay" (replayOk #[gElseDmgFiltered])

end Part26G4

end Phase60Item4EventAlignment

end Mtg.Engine.EventTests
