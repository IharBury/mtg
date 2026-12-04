import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests


/- Phase 15 isolation & replay tests:
   1. Pause-safe `.sequence` resolution across interactive `Pending` + multi-object
      CR 616.1 `chooseReplacement` loops, plus `mayThen` replacement pause safety.
   2. CR 117.3c standalone mana-ability SBAs & non-active `pendingPriority`
      retention across SBA/trigger prompts.
   3. CR 601.2b/f/h teamwork tap ordering (untapped until 601.2h, CR 734.1
      reversal if tapped for mana during 601.2g) & paid `.mayCastCards` /
      `.mayCastFromGraveyard` CR 601.2g mana-ability unlock.
   4. CR 603.3b shared-source distinct trigger ordering (index-based
      `Action.stackTriggers`) vs. truly identical trigger auto-stacking.
   5. `openBatchStack` Ward `newlyTargeted` across batch close & nested
      `ProposalCheckpoint` (`outerProposalCheckpoints`) deterministic replay.
   6. Simultaneous-batch `moved.before` LKI + pre-batch `hasIndestructible` &
      multi-pass CR 704.3 / 704.8 SBAs.
   7. CR 510.4 / 122.1c / 702.19b–f / 802.5 / 506.4 combat alignment
      (first-strike/double-strike eligibility, simultaneous shield-counter
      prevention vs. lifelink/deathtouch, `.creatureYouControlDealtDamage`
      batch deduplication, tramplers vs. departed planeswalkers, APNAP
      multi-defender blocker combat damage assignment, CR 506.4 control change).
   8. CR 514.2 cleanup expiry (`"until end of turn"` ability grants & phased-out
      marked damage clearing).
   9. CR 800.4f/j leave-game combat/ward transitions (skip `.declareAttackers`
      when active player left, `.declareBlockers` `remainedUnblocked` when
      defender leaves, `.payOrLetCounter` / `.payWard` when caster leaves).
   10. Layer-7c `chosenCreatureType` scoping & `lastKnownBefore?` single-life LKI.
   11. `ObjectId ⟨0⟩` parity & `EngineChange.stackEntry` deterministic replay. -/
namespace Part2dG1

private def opp : PlayerId := ⟨1⟩

private def wDrawDef : CardDef := {
  name := "Phase15 Paid Draw"
  manaCost := ⟨#[.colored .white]⟩
  types := #[.instant]
  spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
}

-- 5. `openBatchStack` Ward `newlyTargeted` across batch close & nested `ProposalCheckpoint` replay.
private def wardBearDef : CardDef := {
  bear with
  name := "Phase15 Ward Bear"
  keywords := #[.ward (CostSpec.ofGeneric 2)]
}

private def pingAnyDef : CardDef := {
  lightningBolt with
  name := "Phase15 Ping"
  manaCost := ManaCost.empty
}

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 15 guard failed: {label}"

#guard
  let headHuntDef : CardDef :=
    { bear with name := "Phase15 Head Hunt", staticAbilities := #[.exileOppDeathCreateWolf] }
  -- 1. Pause-safe `.sequence` (scry -> multi-creature `destroyAllCreatures` with 2 CR 616.1 pauses -> draw 1)
  --    and `mayThen` replacement pause safety.
  let seqWipeSpellDef : CardDef := {
    name := "Phase15 Scry Wipe Draw"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := {
      body := .seq #[Instruction.scryFixed 1, Instruction.destroy (.inZones .battlefield (.hasType .creature)), Instruction.drawFixed 1]
    } }
  }
  let (gSeqP1, gSeqP2, gSeqP3, gSeqDone, seqPauseOk) :=
    let g0 := addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero me me) headHuntDef opp opp
    let b1 := (g0.battlefield.filter (fun o => o.name == bear.name && o.controller == some me))[0]!.id
    let b2 := (g0.battlefield.filter (fun o => o.name == hero.name && o.controller == some me))[0]!.id
    let hOpp := (g0.battlefield.filter (·.name == "Phase15 Head Hunt"))[0]!.id
    let g0 := (g0.recordPutCounters b1 .finality 1 (some me) (cause := some testCause)).recordPutCounters
      b2 .finality 1 (some me) (cause := some testCause)
    let g0 := g0.recordPutCounters hOpp .indestructible 1 (some opp) (cause := some testCause)
    let g0 := insertObject g0 seqWipeSpellDef me (.hand me)
    let spId := (g0.player me).hand.back!
    let gCast := mustApply g0 me (.cast spId)
    let handBeforeResolve := (gCast.player me).hand.size
    let g1 := gCast.resolveTop
    let topLib := (g1.player me).library.back!
    let g2 := mustApply g1 me (.scry #[topLib] #[])
    let pickFin1 : ReplacementId := { kind := .finalityCounterExile, object := some b1 }
    let pickFin2 : ReplacementId := { kind := .finalityCounterExile, object := some b2 }
    let g3 := mustApply g2 me (.chooseReplacement pickFin1)
    let g4 := mustApply g3 me (.chooseReplacement pickFin2)
    let ok :=
      (match g1.pending with | .scry p _ _ => p == me | _ => false) &&
      (g1.player me).hand.size == handBeforeResolve &&
      (match g2.pending with | .chooseReplacement p cs => p == me && cs.contains pickFin1 | _ => false) &&
      (g2.player me).hand.size == handBeforeResolve &&
      (match g3.pending with | .chooseReplacement p cs => p == me && cs.contains pickFin2 | _ => false) &&
      (g3.player me).hand.size == handBeforeResolve &&
      g4.pending == .none &&
      g4.stack.isEmpty &&
      (g4.player me).hand.size == handBeforeResolve + 1 &&
      !(g4.battlefield.any (fun o => o.id == b1 || o.id == b2))
    (g1, g2, g3, g4, ok)
  let (gMayP1, gMayP2, gMayDone, mayThenPauseOk) :=
    let g0 := addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero me me) headHuntDef opp opp
    let srcId := (g0.battlefield.filter (fun o => o.name == hero.name && o.controller == some me))[0]!.id
    let vicId := (g0.battlefield.filter (fun o => o.name == bear.name && o.controller == some me))[0]!.id
    let g0 := g0.recordPutCounters vicId .finality 1 (some me) (cause := some testCause)
    let handPre := (g0.player me).hand.size
    let abObjId : ObjectId := ⟨g0.nextObjectId⟩
    let g0 := g0.record (GameEvent.triggerPutOnStack g0.turnNumber abObjId (g0.snapshot (g0.object! srcId)) me
      (spec := { sourceId := some srcId }))
    let g0 := g0.change (.pushContinuationFrame { resolvingAbility := some abObjId })
    let gP1 := g0.applyTriggeredAbility me
      (TriggeredAbility.mkTrigger .thisEnters {
        body := Instruction.may .you (some CostSpec.sacrificeAnotherCreature) (Instruction.drawFixed 1)
      }) (some srcId)
    let gP2 := mustApply gP1 me (.choosePermanents #[vicId])
    let pickFinV : ReplacementId := { kind := .finalityCounterExile, object := some vicId }
    let gDone := mustApply gP2 me (.chooseReplacement pickFinV)
    let ok :=
      (match gP1.pending with | .resolutionChoice p (.chooseObjects { action := .payPickThen pick .., .. }) => p == me && pick == .custom CostSpec.sacrificeAnotherCreature.items[0]! | _ => false) &&
      (gP1.player me).hand.size == handPre &&
      (match gP2.pending with | .chooseReplacement p cs => p == me && cs.contains pickFinV | _ => false) &&
      (gP2.player me).hand.size == handPre &&
      gDone.pending == .none &&
      (gDone.player me).hand.size == handPre + 1
    (gP1, gP2, gDone, ok)
  let seqAndMayThenOk :=
    seqPauseOk && mayThenPauseOk &&
    [gSeqP1, gSeqP2, gSeqP3, gSeqDone, gMayP1, gMayP2, gMayDone].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "seqAndMayThenOk" seqAndMayThenOk

#guard
  -- 2. CR 117.3c standalone mana-ability SBAs & non-active `pendingPriority` retention across trigger prompts.
  let targetedDiesDef : CardDef := {
    bear with
    name := "Phase15 Targeted Dies"
    triggeredAbilities := #[.onDiesDealDamageEqualToPowerToOppCreature]
  }
  let (gStandaloneMana, gNonActivePrompt, gNonActiveRetained, manaAndPrioOk) :=
    let gBase := mustApply (addPermanent (addPermanent (addPermanent miniAfterDraw forest opp opp) bear opp opp) targetedDiesDef me me) me .pass
    let fIdB := (gBase.battlefield.filter (fun o => o.name == "Forest" && o.controller == some opp))[0]!.id
    let oppTgtB := (gBase.battlefield.filter (fun o => o.name == bear.name && o.controller == some opp))[0]!.id
    let dIdB := (gBase.battlefield.filter (·.name == "Phase15 Targeted Dies"))[0]!.id
    let gDamaged := gBase.markDamageOn (gBase.object! dIdB) 2 "lethal while opp has priority" (cause := some testCause)
    -- Standalone `tapForMana` by `opp` runs `receivePriority opp`: SBA destroys `dIdB`, `me` is prompted to target
    -- the dies trigger, and once `me` chooses target `oppTgtB`, `pendingPriority` returns priority to `opp`!
    let gPrompt := mustApply gDamaged opp (.tapForMana fIdB (.colored .green))
    let gAfterTarget := mustApply gPrompt me (.target (.permanent oppTgtB))
    -- Pure standalone untargeted check: lethal Bear dies immediately on standalone `tapForMana` and `opp` keeps priority.
    let gBase2 := mustApply (addPermanent (addPermanent miniAfterDraw forest opp opp) bear me me) me .pass
    let fId2 := (gBase2.battlefield.filter (fun o => o.name == "Forest" && o.controller == some opp))[0]!.id
    let bId2 := (gBase2.battlefield.filter (·.name == bear.name))[0]!.id
    let gDam2 := gBase2.markDamageOn (gBase2.object! bId2) 2 "lethal" (cause := some testCause)
    let gManaSba := mustApply gDam2 opp (.tapForMana fId2 (.colored .green))
    let ok :=
      !(gManaSba.battlefield.any (·.id == bId2)) &&
      gManaSba.priority == opp &&
      (gManaSba.player opp).manaPool.green == 1 &&
      !(gPrompt.battlefield.any (·.id == dIdB)) &&
      gPrompt.pending == .chooseTargets me &&
      gPrompt.queuedPriorityRecipient? == some opp &&
      gAfterTarget.pending == .none &&
      gAfterTarget.stack.size == 1 &&
      gAfterTarget.priority == opp &&
      gAfterTarget.queuedPriorityRecipient?.isNone
    (gManaSba, gPrompt, gAfterTarget, ok)
  let standaloneManaAndPrioOk :=
    manaAndPrioOk &&
    [gStandaloneMana, gNonActivePrompt, gNonActiveRetained].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "standaloneManaAndPrioOk" standaloneManaAndPrioOk

#guard
  -- 3. CR 601.2b/f/h teamwork tap ordering & paid `castDuringResolution` CR 601.2g mana unlock.
  let whiteDorkDef : CardDef := {
    name := "Phase15 White Dork"
    manaCost := ManaCost.empty
    types := #[.creature]
    subtypes := #[.human, .druid]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .white, .const 1)])]
  }
  let teamworkStrikeDef : CardDef := {
    lightningBolt with
    name := "Phase15 Teamwork Strike"
    manaCost := ⟨#[.colored .white]⟩
    keywords := #[.teamwork 2]
  }
  let (gTwTarget, gTwReverted, gPaidCardsDone, gPaidGyDone, teamworkAndPaidCastOk) :=
    let g0 := addPermanent miniAfterDraw whiteDorkDef me me
    let dorkId := (g0.battlefield.filter (·.name == "Phase15 White Dork"))[0]!.id
    let g0 := insertObject g0 bear opp .battlefield (some opp) { attackingTarget := some (.player me), summoningSick := false }
    let ogreId := (g0.battlefield.filter (fun o => o.name == bear.name && o.controller == some opp))[0]!.id
    let g0 := insertObject g0 teamworkStrikeDef me (.hand me)
    let hsId := (g0.player me).hand.back!
    let gPreCast := g0
    let g1 := mustApply g0 me (.cast hsId)
    let g2 := mustApply g1 me (.announceTeamwork true)
    let g3 := mustApply g2 me (.choosePermanents #[dorkId])
    let g4 := mustApply g3 me (.target (.permanent ogreId))
    -- At CR 601.2b (`g3`) and CR 601.2c (`g4`), `dorkId` is STILL untapped on the battlefield,
    -- yet `tapForMana` rejects tapping `dorkId` because it is already chosen for teamwork!
    -- With 0 `{W}`, `.pay` reverses the proposal via CR 734.1 (`hsId` back in hand, `dorkId` untapped);
    -- with `{W}` in pool, `.pay` taps `dorkId` at CR 601.2h!
    let tapDorkRejected :=
      match g4.applyAction me (.tapForMana dorkId (.colored .white)) with
      | .error _ => true
      | .ok _ => false
    let gRev := mustApply g4 me .pay
    let gTwPaid := mustApply (g4.addMana me (.colored .white) 1) me .pay
    -- Paid `castDuringResolution` (`withoutPaying := false`) unlocks `tapForMana` during CR 601.2g:
    let gMc0 := addPermanent (insertObject miniAfterDraw wDrawDef me .exile) plains me me
    let pId1 := (gMc0.battlefield.filter (·.name == "Plains"))[0]!.id
    let exCardId := (gMc0.objects.filter (fun o => o.name == "Phase15 Paid Draw" && o.zone == .exile))[0]!.id
    let gMc1 := (gMc0.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice me (.castDuringResolution { eligible := #[exCardId], withoutPaying := false })))
    let gMc2 := mustApply gMc1 me (.cast exCardId)
    let gMc3 := mustApply gMc2 me (.tapForMana pId1 (.colored .white))
    let gMc4 := mustApply gMc3 me .pay
    -- Paid graveyard `castDuringResolution` unlocks `tapForMana` during CR 601.2g:
    let gGy0 := addPermanent (insertObject miniAfterDraw wDrawDef me (.graveyard me)) plains me me
    let pId2 := (gGy0.battlefield.filter (·.name == "Plains"))[0]!.id
    let gyCardId := ((gGy0.player me).graveyard.filter (fun id => (gGy0.object! id).name == "Phase15 Paid Draw"))[0]!
    let gGy1 := (gGy0.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice me (.castDuringResolution {
        eligible := #[gyCardId]
        withoutPaying := false
        exileInstantSorceryInstead := true
        defaultTryCast := false
        agentTryCast := true
        filter := .fromGraveyardArtifactInstantOrSorcery
      })))
    let gGy2 := mustApply gGy1 me (.cast gyCardId)
    let gGy3 := mustApply gGy2 me (.tapForMana pId2 (.colored .white))
    let gGy4 := mustApply gGy3 me .pay
    let ok :=
      !(g3.object! dorkId).status.tapped &&
      !(g4.object! dorkId).status.tapped &&
      tapDorkRejected &&
      !(gRev.object! dorkId).status.tapped &&
      (gRev.player me).manaPool.white == (gPreCast.player me).manaPool.white &&
      (gRev.player me).hand.contains hsId &&
      (gTwPaid.object! dorkId).status.tapped &&
      gTwPaid.stack.size == 1 &&
      gMc4.pending == .none &&
      gMc4.stack.size == 1 &&
      (gMc4.object! pId1).status.tapped &&
      gGy4.pending == .none &&
      gGy4.stack.size == 1 &&
      (gGy4.object! pId2).status.tapped
    (gTwPaid, gRev, gMc4, gGy4, ok)
  let twAndPaidAllOk :=
    teamworkAndPaidCastOk &&
    [gTwTarget, gTwReverted, gPaidCardsDone, gPaidGyDone].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "twAndPaidAllOk" twAndPaidAllOk

#guard
  -- 4. CR 603.3b shared-source distinct trigger ordering vs. truly identical auto-stacking.
  let dualEtbDef : CardDef := {
    bear with
    name := "Phase15 Dual ETB"
    triggeredAbilities := #[.onEnterDraw 1, .onEnterGainLife 3]
  }
  let identEtbDef : CardDef := {
    bear with
    name := "Phase15 Identical ETB"
    triggeredAbilities := #[.onEnterDraw 1, .onEnterDraw 1]
  }
  let (gDualPrompt, gDualOrdered, gDualFirstRes, gIdentAuto, cr6033bOk) :=
    let g0 := insertObject miniAfterDraw dualEtbDef me (.hand me)
    let cId := (g0.player me).hand.back!
    let gCast := mustApply g0 me (.cast cId)
    let gRes := mustApply (mustApply gCast me .pass) opp .pass
    -- `[0]` is `.onEnterDraw 1`, `[1]` is `.onEnterGainLife 3`.
    -- `stackTriggers #[1, 0]` puts `[1]` on bottom and `[0]` on top, so resolving top draws first before life gain!
    let lifePre := (gRes.player me).life
    let handPre := (gRes.player me).hand.size
    let gOrd := mustApply gRes me (.stackTriggers #[1, 0])
    let gTop := mustApply (mustApply gOrd me .pass) opp .pass
    -- Identical triggers on the same source auto-stack without prompting `chooseTriggerToStack`:
    let gI0 := insertObject miniAfterDraw identEtbDef me (.hand me)
    let icId := (gI0.player me).hand.back!
    let gICast := mustApply gI0 me (.cast icId)
    let gIRes := mustApply (mustApply gICast me .pass) opp .pass
    let ok :=
      gRes.pending == .chooseTriggerToStack me &&
      gRes.waitingTriggers.size == 2 &&
      gOrd.pending == .none &&
      gOrd.stack.size == 2 &&
      (gTop.player me).hand.size == handPre + 1 &&
      (gTop.player me).life == lifePre &&
      gIRes.pending == .none &&
      gIRes.waitingTriggers.isEmpty &&
      gIRes.stack.size == 2
    (gRes, gOrd, gTop, gIRes, ok)
  let triggerOrderingAllOk :=
    cr6033bOk &&
    [gDualPrompt, gDualOrdered, gDualFirstRes, gIdentAuto].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "triggerOrderingAllOk" triggerOrderingAllOk

#guard
  let painManaLandDef : CardDef := {
    name := "Phase15 Pain Land"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .white, .const 1)]) (damageYou := 1)]
  }
  let (gWardRetarget, gNestedInnerRev, gNestedOuterRev, batchStackAndNestedCpOk) :=
    -- Retarget a stack spell onto a Ward permanent inside an enclosing `withBatch`:
    -- `openBatchStack` preserves the pre-batch stack so `newlyTargeted` queues Ward when the batch closes!
    let g0 := addPermanent (addPermanent miniAfterDraw bear opp opp) wardBearDef opp opp
    let plainOpp := (g0.battlefield.filter (·.name == bear.name))[0]!.id
    let wardOpp := (g0.battlefield.filter (·.name == "Phase15 Ward Bear"))[0]!.id
    let g0 := insertObject g0 pingAnyDef me (.hand me)
    let pingH := (g0.player me).hand.back!
    let gCast := mustApply (mustApply g0 me (.cast pingH)) me (.target (.permanent plainOpp))
    let spStackId := gCast.stack.back!.objectId
    let gRet := gCast.withBatch (some testCause) (fun g =>
      g.setStackEntryTargets spStackId #[.permanent wardOpp] #[])
    let gRetPrio := gRet.receivePriority me
    let gRetWardPrompt := mustApply (mustApply gRetPrio me .pass) opp .pass
    -- Nested `ProposalCheckpoint`: outer `saveProposalCheckpoint` (#1) + inner `castAsPartOfResolution`
    -- `saveProposalCheckpoint` (#2 -> `outerProposalCheckpoints.size == 1`); reversing inner `{W}` cast via `.pay`
    -- restores `exId` to `.exile` while popping checkpoint #1 back into `proposalCheckpoint`!
    let _ := painManaLandDef
    let gN0 := insertObject miniAfterDraw wDrawDef me .exile
    let exId := (gN0.objects.filter (fun o => o.name == "Phase15 Paid Draw" && o.zone == .exile))[0]!.id
    let gN1 := (gN0.pushProposalScope me (.spell true)).change (.pushContinuationFrame {})
    let gNPaused := gN1.castAsPartOfResolution me exId (withoutManaCost := false)
    let gNInnerRev := mustApply gNPaused me .pay
    let gNOuterCleared := gNInnerRev.clearProposalScope.change .popContinuationFrame
    let ok :=
      gRetPrio.stack.size == 2 &&
      (match gRetWardPrompt.pending with | .payWard p _ cost _ => (p == me) && cost.soleGenericMana? == some 2 | _ => false) &&
      gNPaused.pending == .activateManaAbilities me &&
      gNPaused.proposalCheckpoints.size == 2 &&
      gNInnerRev.proposalCheckpoints.size == 1 &&
      gNInnerRev.hasProposalScope &&
      (gNInnerRev.objects.any (fun o => o.id == exId && o.zone == .exile)) &&
      gNOuterCleared.proposalCheckpoints.isEmpty
    (gRetWardPrompt, gNPaused, gNOuterCleared, ok)
  let wardAndNestedAllOk :=
    batchStackAndNestedCpOk &&
    [gWardRetarget, gNestedInnerRev, gNestedOuterRev].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "wardAndNestedAllOk" wardAndNestedAllOk

#guard
  -- 6. Simultaneous-batch `moved.before` LKI + pre-batch `hasIndestructible` & multi-pass CR 704.3 / 704.8 SBAs.
  let bearLordDef : CardDef := {
    bear with
    name := "Phase15 Bear Lord"
    staticAbilities := #[.otherCreaturesGet #[.bear] 1 1]
  }
  let planGrantorDef : CardDef := {
    name := "Phase15 Artifact Creature"
    manaCost := ManaCost.empty
    types := #[.artifact, .creature]
    subtypes := #[.construct]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  let condIndestDef : CardDef := {
    bear with
    name := "Phase15 Conditional Indestructible"
    staticAbilities := #[.indestructibleIfArtifactCreatureOrPlan]
  }
  let (gSimBatch, gMultiSba, batchLkiAndMultiSbaOk) :=
    -- Simultaneous `destroyAllCreatures`:
    -- (a) `Bear Lord` (2/2) + `Event Bear` (2/2, boosted to 3/3 by Lord) both die; `Event Bear`'s `moved.before`
    --     snapshot and `lastKnownPowerOf?` see pre-batch power 3 even though `Bear Lord` was destroyed first!
    -- (b) `Phase15 Artifact Creature` + `Phase15 Conditional Indestructible` face `destroyAllCreatures`;
    --     pre-batch `hasIndestructible` keeps `Phase15 Conditional Indestructible` alive even though the artifact
    --     creature is destroyed earlier in the same loop!
    let g0 := addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw bearLordDef me me) bear me me)
      planGrantorDef me me) condIndestDef me me
    let lordId := (g0.battlefield.filter (·.name == "Phase15 Bear Lord"))[0]!.id
    let subBearId := (g0.battlefield.filter (·.name == bear.name))[0]!.id
    let artCrId := (g0.battlefield.filter (·.name == "Phase15 Artifact Creature"))[0]!.id
    let indCrId := (g0.battlefield.filter (·.name == "Phase15 Conditional Indestructible"))[0]!.id
    let gWiped := g0.applyUnified me { body := Instruction.destroy (.inZones .battlefield (.hasType .creature)) } #[]
    let lkiPowerOk := gWiped.lastKnownPowerOf? subBearId == some 3
    let indSurvived :=
      !(gWiped.battlefield.any (fun o => o.id == lordId || o.id == subBearId || o.id == artCrId)) &&
      gWiped.battlefield.any (·.id == indCrId)
    -- Multi-pass CR 704.3 SBA:
    -- Pass 1 destroys `Bear Lord` (2/2 with 2 damage) while a 1/1 Bear (`tinyBear`) has 1 damage (currently 2/2).
    -- Pass 2 sees `tinyBear` is now 1/1 with 1 marked damage and destroys it in the same `checkSBA` call!
    let tinyBearDef : CardDef := { bear with name := "Phase15 Tiny Bear", power := some (.fixed 1), toughness := some (.fixed 1) }
    let gS0 := addPermanent (addPermanent miniAfterDraw bearLordDef me me) tinyBearDef me me
    let sLordId := (gS0.battlefield.filter (·.name == "Phase15 Bear Lord"))[0]!.id
    let sTinyId := (gS0.battlefield.filter (·.name == "Phase15 Tiny Bear"))[0]!.id
    let gS1 := (gS0.markDamageOn (gS0.object! sLordId) 2 "lethal lord" (cause := some testCause)).markDamageOn
      (gS0.object! sTinyId) 1 "1 dmg tiny" (cause := some testCause)
    let gS2 := gS1.checkSBA
    let multiSbaOk :=
      !(gS2.battlefield.any (fun o => o.id == sLordId || o.id == sTinyId))
    (gWiped, gS2, lkiPowerOk && indSurvived && multiSbaOk)
  let lkiAndMultiSbaAllOk :=
    batchLkiAndMultiSbaOk &&
    [gSimBatch, gMultiSba].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "lkiAndMultiSbaAllOk" lkiAndMultiSbaAllOk

#guard
  -- 7. CR 510.4 / 122.1c / 702.19b–f / 802.5 / 506.4 combat alignment.
  let fsBearDef : CardDef := { bear with name := "Phase15 FS Bear", keywords := #[Keyword.firstStrike] }
  let dtLifeDef : CardDef := {
    bear with
    name := "Phase15 DT Lifelinker"
    keywords := #[Keyword.deathtouch, Keyword.lifelink]
  }
  let trampler4Def : CardDef := {
    bear with
    name := "Phase15 Trampler"
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    keywords := #[Keyword.trample]
  }
  let pwVictimDef : CardDef := {
    name := "Phase15 Target PW"
    supertypes := #[.legendary]
    types := #[.planeswalker]
    subtypes := #[.jace]
    loyalty := some 3
  }
  let dmgOnceWatcherDef : CardDef := {
    name := "Phase15 Batch Damage Watcher"
    manaCost := ManaCost.empty
    types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.watchSheHulkRedirectOnce]
  }
  -- 7a. CR 510.4: first-strike attacker deals 2 in FS step; granting `Event Bear` first strike AFTER FS step does NOT
  --     exclude `Event Bear` from regular combat damage, while granting `FS Bear` double strike AFTER FS step lets `FS Bear`
  --     deal regular combat damage too!
  let (gCbt5104, cbt5104Ok) :=
    let g0 := addPermanent (addPermanent miniAfterDraw fsBearDef me me) bear me me
    let fsId := (g0.battlefield.filter (·.name == "Phase15 FS Bear"))[0]!.id
    let brId := (g0.battlefield.filter (·.name == bear.name))[0]!.id
    let g1 := g0.beginStep .beginningOfCombat
    let g1 := mustApply (mustApply g1 me .pass) opp .pass
    let g1 := mustApply g1 me (.declareAttackers #[fsId, brId] none #[] #[])
    let g1 := mustApply (mustApply g1 me .pass) opp .pass
    let g1 := mustApply g1 opp (.declareBlockers #[])
    let gFs := mustApply (mustApply g1 me .pass) opp .pass
    -- After FS step (`opp` at 18): grant `fsId` double strike and `brId` first strike, then advance to regular combat damage:
    -- `fsId` (now double strike) deals 2 AND `brId` (didn't have FS at FS step) deals 2 => `opp` at 14!
    let gGrant := (gFs.createEffect (.keywordsUntilEot fsId #[Keyword.doubleStrike]) (cause := some testCause)).createEffect
      (.keywordsUntilEot brId #[Keyword.firstStrike]) (cause := some testCause)
    let gReg := mustApply (mustApply gGrant me .pass) opp .pass
    (gReg, (gFs.player opp).life == 18 && (gReg.player opp).life == 14)
  -- 7b. CR 122.1c simultaneous shield counter in combat vs. TWO deathtouch+lifelink blockers +
  --     `.creatureYouControlDealtDamage` single trigger on simultaneous combat damage to two creatures.
  let (gShieldSim, gBatchDmgTrig, shieldAndBatchTrigOk) :=
    let g0 := addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) dtLifeDef opp opp)
      { dtLifeDef with name := "Phase15 DT Lifelinker 2" } opp opp
    let atkId := (g0.battlefield.filter (·.name == bear.name))[0]!.id
    let blk1 := (g0.battlefield.filter (·.name == "Phase15 DT Lifelinker"))[0]!.id
    let blk2 := (g0.battlefield.filter (·.name == "Phase15 DT Lifelinker 2"))[0]!.id
    let g0 := g0.recordPutCounters atkId .shield 1 (some me) (cause := some testCause)
    let oppLifePre := (g0.player opp).life
    let g1 := g0.beginStep .beginningOfCombat
    let g1 := mustApply (mustApply g1 me .pass) opp .pass
    let g1 := mustApply g1 me (.declareAttackers #[atkId] none #[] #[])
    let g1 := mustApply (mustApply g1 me .pass) opp .pass
    let g1 := mustApply g1 opp (.declareBlockers #[(blk1, atkId), (blk2, atkId)])
    let g1 := mustApply (mustApply g1 me .pass) opp .pass
    let gDmg := mustApply g1 me (.assignCombatDamage #[{ source := atkId, toCreatures := #[(blk1, 2)], toPlayer := 0 }])
    let shieldOk :=
      gDmg.battlefield.any (·.id == atkId) &&
      (gDmg.object! atkId).status.shield == 0 &&
      (gDmg.object! atkId).status.damage == 0 &&
      (gDmg.player opp).life == oppLifePre
    -- Simultaneous combat damage to TWO creatures controlled by `opp` under `dmgOnceWatcherDef`:
    let gW0 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero me me)
      { bear with name := "Opp Wall 1", toughness := some (.fixed 4) } opp opp)
      { bear with name := "Opp Wall 2", toughness := some (.fixed 4) } opp opp) dmgOnceWatcherDef opp opp
    let a1 := (gW0.battlefield.filter (fun o => o.name == bear.name && o.controller == some me))[0]!.id
    let a2 := (gW0.battlefield.filter (fun o => o.name == hero.name && o.controller == some me))[0]!.id
    let w1 := (gW0.battlefield.filter (·.name == "Opp Wall 1"))[0]!.id
    let w2 := (gW0.battlefield.filter (·.name == "Opp Wall 2"))[0]!.id
    let gW1 := gW0.beginStep .beginningOfCombat
    let gW1 := mustApply (mustApply gW1 me .pass) opp .pass
    let gW1 := mustApply gW1 me (.declareAttackers #[a1, a2] none #[] #[])
    let gW1 := mustApply (mustApply gW1 me .pass) opp .pass
    let gW1 := mustApply gW1 opp (.declareBlockers #[(w1, a1), (w2, a2)])
    let gWDmg := mustApply (mustApply gW1 me .pass) opp .pass
    -- Two creatures dealt damage triggers `watchSheHulkRedirectOnce` twice; under CR 603.3b–d,
    -- the first copy is placed on `g.stack` and prompts `opp` for targets while the second stays
    -- in `waitingTriggers` (`ordered := true`) until `opp` announces the first copy's target.
    let gWDmg2 := mustApply gWDmg opp (.target (Target.player me))
    -- Single creature dealt simultaneous combat damage by two blockers triggers ONCE with summed `batchTotal == 4` (MSH 512):
    let gS0 := addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw
      { bear with name := "Phase15 Big Attacker", toughness := some (.fixed 5) } me me)
      dmgOnceWatcherDef me me) bear opp opp) hero opp opp
    let sAtk := (gS0.battlefield.filter (·.name == "Phase15 Big Attacker"))[0]!.id
    let sb1 := (gS0.battlefield.filter (fun o => o.name == bear.name && o.controller == some opp))[0]!.id
    let sb2 := (gS0.battlefield.filter (fun o => o.name == hero.name && o.controller == some opp))[0]!.id
    let gS1 := gS0.beginStep .beginningOfCombat
    let gS1 := mustApply (mustApply gS1 me .pass) opp .pass
    let gS1 := mustApply gS1 me (.declareAttackers #[sAtk] none #[] #[])
    let gS1 := mustApply (mustApply gS1 me .pass) opp .pass
    let gS1 := mustApply gS1 opp (.declareBlockers #[(sb1, sAtk), (sb2, sAtk)])
    let gS1 := mustApply (mustApply gS1 me .pass) opp .pass
    let gSDmg := mustApply gS1 me (.assignCombatDamage #[{ source := sAtk, toCreatures := #[(sb1, 2)], toPlayer := 0 }])
    let batchTrigOk :=
      gWDmg.pending == .chooseTargets opp &&
      gWDmg.stack.size == 1 &&
      gWDmg.waitingTriggers.size == 1 &&
      gWDmg.waitingTriggers[0]!.ordered &&
      gWDmg2.pending == .chooseTargets opp &&
      gWDmg2.stack.size == 2 &&
      gWDmg2.waitingTriggers.isEmpty &&
      gSDmg.pending == .chooseTargets me &&
      gSDmg.stack.size == 1 &&
      gSDmg.waitingTriggers.isEmpty &&
      gSDmg.stack[0]!.lastKnownPower == some 4 &&
      Game.replayEvents gWDmg2.events == gWDmg2 && allRulesEventsClassified gWDmg2 &&
      Game.replayEvents gSDmg.events == gSDmg && allRulesEventsClassified gSDmg
    (gDmg, gWDmg, shieldOk && batchTrigOk)
  -- 7c. CR 702.19b / 702.19f: unblocked & blocked tramplers attacking a planeswalker that left combat deal 0 to defending player;
  --     plus CR 506.4 control change removes creature from combat, and CR 802.5 APNAP multi-defender blocker assignment.
  let (gTrUnblk, gTrBlk, gCtrlRem, gMultiBlkDone, trampleCtrlAndApnapBlkOk) :=
    let mkPwCombat (blocked : Bool) : Game :=
      let g0 := addPermanent (addPermanent miniAfterDraw trampler4Def me me) pwVictimDef opp opp
      let g0 := if blocked then addPermanent g0 bear opp opp else g0
      let trId := (g0.battlefield.filter (·.name == "Phase15 Trampler"))[0]!.id
      let pwId := (g0.battlefield.filter (·.name == "Phase15 Target PW"))[0]!.id
      let g0 := g0.recordPutCounters pwId .loyalty 3 (some opp) (cause := some testCause)
      let g1 := g0.beginStep .beginningOfCombat
      let g1 := mustApply (mustApply g1 me .pass) opp .pass
      let g1 := mustApply g1 me (.declareAttackers #[trId] none #[] #[some pwId])
      let g1 := mustApply (mustApply g1 me .pass) opp .pass
      let g1 :=
        if blocked then
          let blkId := (g1.battlefield.filter (fun o => o.name == bear.name && o.controller == some opp))[0]!.id
          let gB := mustApply g1 opp (.declareBlockers #[(blkId, trId)])
          let (gB, _) := gB.move blkId .exile none (cause := some testCause)
          gB
        else
          mustApply g1 opp (.declareBlockers #[])
      let (g2, _) := g1.move pwId .exile none (cause := some testCause)
      mustApply (mustApply g2 me .pass) opp .pass
    let gU := mkPwCombat false
    let gB := mkPwCombat true
    -- CR 506.4: gaining control of an attacking creature removes it from combat.
    let gC0 := addPermanent miniAfterDraw bear me me
    let cAtk := (gC0.battlefield.filter (·.name == bear.name))[0]!.id
    let gC1 := gC0.beginStep .beginningOfCombat
    let gC1 := mustApply (mustApply gC1 me .pass) opp .pass
    let gC1 := mustApply gC1 me (.declareAttackers #[cAtk] none #[] #[])
    let gC2 := gC1.createEffect (.layered (.objects #[cAtk]) (.control opp) .untilEndOfTurn) (cause := some testCause)
    -- CR 802.5: 3-player game where defenders `⟨1⟩` and `⟨2⟩` each control a 3/3 blocker blocking 2 attackers;
    -- combat damage prompts `⟨1⟩` then `⟨2⟩` in APNAP order!
    let threeCfg15 : StartConfig := {
      seats := #[
        { name := "Chandra", deck := testRedDeck },
        { name := "Nissa", deck := testGreenDeck },
        { name := "Liliana", deck := testRedDeck }
      ]
      format := .constructed
      seed := 15
      startingPlayer := some 0
    }
    let g3Base :=
      match Start.start threeCfg15 with
      | .ok g => keepOpeningHands g 12
      | .error e => panic! e
    let bigBlkDef : CardDef := { bear with name := "Phase15 Multi Blocker", power := some (.fixed 3), toughness := some (.fixed 5) }
    let gM0 :=
      addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g3Base
        bear ⟨0⟩ ⟨0⟩) { bear with name := "Atk1B" } ⟨0⟩ ⟨0⟩)
        { bear with name := "Atk2A" } ⟨0⟩ ⟨0⟩) { bear with name := "Atk2B" } ⟨0⟩ ⟨0⟩)
        bigBlkDef ⟨1⟩ ⟨1⟩) { bigBlkDef with name := "Phase15 Multi Blocker 2" } ⟨2⟩ ⟨2⟩
    let a1a := (gM0.battlefield.filter (fun o => o.name == bear.name && o.controller == some ⟨0⟩))[0]!.id
    let a1b := (gM0.battlefield.filter (·.name == "Atk1B"))[0]!.id
    let a2a := (gM0.battlefield.filter (·.name == "Atk2A"))[0]!.id
    let a2b := (gM0.battlefield.filter (·.name == "Atk2B"))[0]!.id
    let mb1 := (gM0.battlefield.filter (·.name == "Phase15 Multi Blocker"))[0]!.id
    let mb2 := (gM0.battlefield.filter (·.name == "Phase15 Multi Blocker 2"))[0]!.id
    let gM1 :=
      (((gM0.record (GameEvent.attackersDeclared gM0.turnNumber ⟨0⟩
        #[(gM0.snapshot (gM0.object! a1a), .player ⟨1⟩),
          (gM0.snapshot (gM0.object! a1b), .player ⟨1⟩),
          (gM0.snapshot (gM0.object! a2a), .player ⟨2⟩),
          (gM0.snapshot (gM0.object! a2b), .player ⟨2⟩)]
        (cause := some (.turnBased .declareAttackers)))).record
        (GameEvent.blockersDeclared gM0.turnNumber ⟨1⟩
          #[(gM0.snapshot (gM0.object! mb1), a1a), (gM0.snapshot (gM0.object! mb1), a1b)]
          (cause := some (.turnBased .declareBlockers)))).record
        (GameEvent.becameBlocked gM0.turnNumber (gM0.snapshot (gM0.object! a1a)) #[mb1]
          (cause := some (.turnBased .declareBlockers)))).record
        (GameEvent.becameBlocked gM0.turnNumber (gM0.snapshot (gM0.object! a1b)) #[mb1]
          (cause := some (.turnBased .declareBlockers)))
    let gM1 :=
      ((gM1.record
        (GameEvent.blockersDeclared gM1.turnNumber ⟨2⟩
          #[(gM1.snapshot (gM1.object! mb2), a2a), (gM1.snapshot (gM1.object! mb2), a2b)]
          (cause := some (.turnBased .declareBlockers)))).record
        (GameEvent.becameBlocked gM1.turnNumber (gM1.snapshot (gM1.object! a2a)) #[mb2]
          (cause := some (.turnBased .declareBlockers)))).record
        (GameEvent.becameBlocked gM1.turnNumber (gM1.snapshot (gM1.object! a2b)) #[mb2]
          (cause := some (.turnBased .declareBlockers)))
    let gMStart := gM1.combatDamage
    let gMAfter1 := mustApply gMStart ⟨1⟩ (.assignCombatDamage #[{ source := mb1, toCreatures := #[(a1a, 2), (a1b, 1)], toPlayer := 0 }])
    let gMAfter2 := mustApply gMAfter1 ⟨2⟩ (.assignCombatDamage #[{ source := mb2, toCreatures := #[(a2a, 1), (a2b, 2)], toPlayer := 0 }])
    let ok :=
      (gU.player opp).life == 20 &&
      (gB.player opp).life == 20 &&
      !(gC2.object! cAtk).status.attacking &&
      gC2.events.any (fun e => match e.change with | .rules (.combat (.removedFromCombat eo)) => eo.id == some cAtk | _ => false) &&
      gMStart.pending == .assignCombatDamage ⟨1⟩ false &&
      gMAfter1.pending == .assignCombatDamage ⟨2⟩ false &&
      gMAfter2.pending == .none &&
      !(gMAfter2.battlefield.any (·.id == a1a)) &&
      gMAfter2.battlefield.any (·.id == a1b) &&
      gMAfter2.battlefield.any (·.id == a2a) &&
      !(gMAfter2.battlefield.any (·.id == a2b))
    (gU, gB, gC2, gMAfter2, ok)
  let combatAlignmentAllOk :=
    cbt5104Ok && shieldAndBatchTrigOk && trampleCtrlAndApnapBlkOk &&
    [gCbt5104, gShieldSim, gBatchDmgTrig, gTrUnblk, gTrBlk, gCtrlRem, gMultiBlkDone].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "combatAlignmentAllOk" combatAlignmentAllOk

#guard
  -- 8. CR 514.2 cleanup expiry (`"until end of turn"` ability grants & phased-out marked damage clearing).
  let (gCleanEot, cleanupPhasedAndAbOk) :=
    let g0 := addPermanent (addPermanent miniAfterDraw bear me me) hero me me
    let phId := (g0.battlefield.filter (·.name == bear.name))[0]!.id
    let abId := (g0.battlefield.filter (·.name == hero.name))[0]!.id
    let g1 := g0.markDamageOn (g0.object! phId) 1 "1 dmg before phase out" (cause := some testCause)
    let g1 := g1.record (GameEvent.phasedOut g1.turnNumber (g1.snapshot (g1.object! phId)) false (cause := testCause))
    let g1 := (g1.createEffect
      (.layered (.objects #[abId]) (.abilities { triggeredAbilities := #[.onEnterDraw 1] } .none) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.layered (.objects #[abId]) (.abilities { keywords := #[Keyword.flying] } .all) .untilEndOfTurn)
      (cause := some testCause)
    let hadFlyPre := g1.hasFlying (g1.object! abId)
    let g2 := g1.clearEOT
    let ok :=
      hadFlyPre &&
      (g2.object! phId).status.phasedOut &&
      (g2.object! phId).status.damage == 0 &&
      !g2.hasFlying (g2.object! abId) &&
      (g2.triggeredAbilities (g2.object! abId)).isEmpty
    (g2, ok)
  let cleanupAllOk :=
    cleanupPhasedAndAbOk &&
    Game.replayEvents gCleanEot.events == gCleanEot &&
    allRulesEventsClassified gCleanEot
  mustHold "cleanupAllOk" cleanupAllOk

#guard
  -- 9. CR 800.4f/j leave-game combat/ward transitions (3-player).
  let (gSkipDeclAtk, gBlkLeftUnblocked, gWardCasterLeft, leaveGameTransitionsOk) :=
    let threeCfg9 : StartConfig := {
      seats := #[
        { name := "Chandra", deck := testRedDeck },
        { name := "Nissa", deck := testGreenDeck },
        { name := "Liliana", deck := testRedDeck }
      ]
      format := .constructed
      seed := 9
      startingPlayer := some 0
    }
    let g3 :=
      match Start.start threeCfg9 with
      | .ok g => keepOpeningHands g 12
      | .error e => panic! e
    -- 9a. Active player `⟨0⟩` concedes during `.beginningOfCombat`: `.declareAttackers` skips `Pending.declareAttackers`
    --     (`gA1.pending == .none`), and passing priority skips `.declareBlockers` / `.combatDamage` to `.endOfCombat`!
    let gA0 := (g3.beginStep .beginningOfCombat).concede ⟨0⟩
    let gA1 := mustApply (mustApply gA0 ⟨1⟩ .pass) ⟨2⟩ .pass
    let gA2 := mustApply (mustApply gA1 ⟨1⟩ .pass) ⟨2⟩ .pass
    -- 9b. `⟨0⟩` attacks `⟨1⟩` and `⟨2⟩`; during `Pending.declareBlockers` for `⟨1⟩`, `⟨1⟩` concedes and `⟨2⟩` declares `#[]`:
    --     attacker against `⟨2⟩` still receives `CombatEvent.remainedUnblocked`!
    let gB0 := addPermanent (addPermanent g3 bear ⟨0⟩ ⟨0⟩) hero ⟨0⟩ ⟨0⟩
    let atk1 := (gB0.battlefield.filter (·.name == bear.name))[0]!.id
    let atk2 := (gB0.battlefield.filter (·.name == hero.name))[0]!.id
    let gB1 := gB0.beginStep .beginningOfCombat
    let gB1 := mustApply (mustApply (mustApply gB1 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
    let gB1 := mustApply gB1 ⟨0⟩ (.declareAttackers #[atk1, atk2] none #[some ⟨1⟩, some ⟨2⟩] #[])
    let gB1 := mustApply (mustApply (mustApply gB1 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
    let gBLeft := gB1.concede ⟨1⟩
    let gBBlk2 := mustApply gBLeft ⟨2⟩ (.declareBlockers #[])
    -- 9c. `⟨1⟩` casts a spell targeting `⟨2⟩`'s Ward creature; once Ward resolves into `Pending.payWard`,
    --     `⟨1⟩` conceding counters/cleans up the spell and clears `Pending.payWard`!
    let gW0 := addPermanent (mustApply g3 ⟨0⟩ .pass) wardBearDef ⟨2⟩ ⟨2⟩
    let wId := (gW0.battlefield.filter (·.name == "Phase15 Ward Bear"))[0]!.id
    let gW0 := insertObject gW0 pingAnyDef ⟨1⟩ (.hand ⟨1⟩)
    let pH := (gW0.player ⟨1⟩).hand.back!
    let gWCast := mustApply (mustApply gW0 ⟨1⟩ (.cast pH)) ⟨1⟩ (.target (.permanent wId))
    let gWPrompt := mustApply (mustApply (mustApply gWCast ⟨1⟩ .pass) ⟨2⟩ .pass) ⟨0⟩ .pass
    let gWConcede := gWPrompt.concede ⟨1⟩
    let ok :=
      gA1.step == .declareAttackers &&
      gA1.pending == .none &&
      gA2.step == .endOfCombat &&
      gBLeft.pending == .declareBlockers &&
      gBLeft.currentBlockersPlayer == ⟨2⟩ &&
      gBBlk2.pending == .none &&
      gBBlk2.events.any (fun e =>
        match e.change with
        | .rules (.combat (.remainedUnblocked eo)) => eo.id == some atk2
        | _ => false) &&
      (match gWPrompt.pending with | .payWard p _ cost _ => (p == ⟨1⟩) && cost.soleGenericMana? == some 2 | _ => false) &&
      gWConcede.pending == .none &&
      gWConcede.stack.isEmpty
    (gA2, gBBlk2, gWConcede, ok)
  let leaveTransitionsAllOk :=
    leaveGameTransitionsOk &&
    [gSkipDeclAtk, gBlkLeftUnblocked, gWardCasterLeft].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "leaveTransitionsAllOk" leaveTransitionsAllOk

#guard
  -- 10. Layer-7c `chosenCreatureType` scoping (`lordPump?`) & `lastKnownBefore?` single-life LKI.
  let bannerDef15 : CardDef := {
    name := "Phase15 Banner"
    manaCost := ManaCost.empty
    types := #[.artifact]
    staticAbilities := #[.asEntersChooseCreatureType, .chosenTypeCreaturesGet 1 1]
  }
  let elfDef15 : CardDef := creature "Phase15 Elf" ManaCost.empty #[.elf] 1 1
  let gobDef15 : CardDef := creature "Phase15 Goblin" ManaCost.empty #[.goblin] 2 2
  let (gBanners, gSingleLifeLki, bannerAndLkiOk) :=
    let g0 := addPermanent (addPermanent miniAfterDraw elfDef15 me me) gobDef15 me me
    let elfId := (g0.battlefield.filter (·.name == "Phase15 Elf"))[0]!.id
    let gobId := (g0.battlefield.filter (·.name == "Phase15 Goblin"))[0]!.id
    let g0 := insertObject (insertObject g0 bannerDef15 me (.hand me))
      { bannerDef15 with name := "Phase15 Banner 2" } opp (.hand opp)
    let b1H := ((g0.player me).hand.filter (fun id => (g0.object! id).name == "Phase15 Banner"))[0]!
    let b2H := ((g0.player opp).hand.filter (fun id => (g0.object! id).name == "Phase15 Banner 2"))[0]!
    let (g1, _) := g0.putOntoBattlefield b1H me (cause := some testCause)
    let g1 := mustApply g1 me (.chooseName "Elf")
    let (g2, _) := g1.putOntoBattlefield b2H me (cause := some testCause)
    let g2 := mustApply g2 me (.chooseName "Goblin")
    -- Also place a 3rd banner on `me` choosing Elf so Elf gets +2/+2 (3/3) while Goblin only gets +1/+1 (3/3, not +3/+3)!
    let g2 := insertObject g2 { bannerDef15 with name := "Phase15 Banner 3" } me (.hand me)
    let b3H := (g2.player me).hand.back!
    let (g3, _) := g2.putOntoBattlefield b3H me (cause := some testCause)
    let g3 := mustApply g3 me (.chooseName "Elf")
    let bannerOk :=
      g3.power (g3.object! elfId) == 3 &&
      g3.toughness (g3.object! elfId) == 3 &&
      g3.power (g3.object! gobId) == 3 &&
      g3.toughness (g3.object! gobId) == 3
    -- Single-life `lastKnownBefore?`: battlefield (`elfId` at 3/3) -> graveyard (`gyId` at 1/1) -> hand (`hId`).
    let (g4, gyId) := g3.move elfId (.graveyard me) none (cause := some testCause)
    let (g5, hId) := g4.move gyId (.hand me) none (cause := some testCause)
    let lkiOk :=
      g5.lastKnownPowerOf? elfId == some 3 &&
      (g4.lastKnownPowerOf? gyId).isNone &&
      g5.lastKnownPowerOf? gyId == some 1 &&
      (g5.lastKnownPowerOf? hId).isNone
    (g3, g5, bannerOk && lkiOk)
  let chosenTypeAndLkiAllOk :=
    bannerAndLkiOk &&
    [gBanners, gSingleLifeLki].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "chosenTypeAndLkiAllOk" chosenTypeAndLkiAllOk

#guard
  -- 11. `ObjectId ⟨0⟩` parity & `EngineChange.stackEntry` deterministic replay.
  let (gZeroIdAndStack, zeroIdParityOk) :=
    let g0 := miniAfterDraw
    let zeroId : ObjectId := ⟨0⟩
    let obj0Present := (g0.findObject? zeroId).isSome
    -- Verify `ObjectId ⟨0⟩` is never matched by `none` source triggers and IS matched only by `some ⟨0⟩`!
    let zeroMoveEv := GameEvent.moved 1
      { id := some zeroId, controller := some me, owner := me, types := #[.creature] } .battlefield (.graveyard me)
      (cause := testCause)
    let otherMoveEv := GameEvent.moved 1
      { id := some ⟨7⟩, controller := some me, owner := me, types := #[.creature] } .battlefield (.graveyard me)
      (cause := testCause)
    let triggerZeroOk :=
      eventMatchesViaCore g0 zeroMoveEv me (some zeroId) .thisDies &&
      !eventMatchesViaCore g0 zeroMoveEv me none .thisDies &&
      !eventMatchesViaCore g0 otherMoveEv me (some zeroId) .thisDies &&
      !eventMatchesViaCore g0 otherMoveEv me none .thisDies
    let c0 := g0.object! zeroId
    let otherLibId := ((g0.player me).library.filter (· != zeroId))[0]!
    let gZ1 := g0.createEffect
      (.replacement { id := { kind := .finalityCounterExile, object := some zeroId },
                      affectedPlayer := c0.owner, kind := .exileInsteadOfGraveyard (some zeroId) false } .untilEndOfTurn)
      (cause := some testCause)
    let (gZ2, movedOther) := gZ1.move otherLibId (.graveyard me) none (verb := some .mill) (cause := some testCause)
    let (gZ3, movedZero) := gZ2.move zeroId (.graveyard c0.owner) none (verb := some .mill) (cause := some testCause)
    -- `EngineChange.stackEntry` mutation & deterministic replay:
    let gSt0 := addPermanent (addPermanent gZ3 bear opp opp) hero opp opp
    let t1 := (gSt0.battlefield.filter (fun (o : GameObject) => o.name == bear.name))[0]!.id
    let t2 := (gSt0.battlefield.filter (fun (o : GameObject) => o.name == hero.name))[0]!.id
    let gSt0 := insertObject gSt0 pingAnyDef me (.hand me)
    let pId := (gSt0.player me).hand.back!
    let gSt1 := mustApply (mustApply gSt0 me (.cast pId)) me (.target (.permanent t1))
    let stObjId := gSt1.stack.back!.objectId
    let gSt2 := (gSt1.setStackEntryTargets stObjId #[Target.permanent t2] #[]).markTargetsAnnounced stObjId true
    let ok :=
      obj0Present &&
      triggerZeroOk &&
      (gZ3.object! movedOther).zone == Zone.graveyard me &&
      (gZ3.object! movedZero).zone == Zone.exile &&
      (gSt2.stackEntry? stObjId).map (fun (se : StackEntry) => se.targets) == some #[Target.permanent t2]
    (gSt2, ok)
  let zeroParityAndStackAllOk :=
    zeroIdParityOk &&
    Game.replayEvents gZeroIdAndStack.events == gZeroIdAndStack &&
    allRulesEventsClassified gZeroIdAndStack
  mustHold "zeroParityAndStackAllOk" zeroParityAndStackAllOk

#guard
  -- ==========================================================================
  -- 12. `wasPermanentDestroyed` / `destroyPermanentsLoop` tally (CR 701.8a-c,
  --     CR 800.4c non-destroy exile exclusion, WotC Ruling 80 `ZoneVerb.destroy`
  --     preservation across graveyard-redirect replacements)
  -- ==========================================================================
  let destroyedTallyAllOk : Bool := Id.run do
    let threeCfg12 : StartConfig := {
      seats := #[
        { name := "Chandra", deck := testRedDeck },
        { name := "Nissa", deck := testGreenDeck },
        { name := "Liliana", deck := testRedDeck }
      ]
      format := .constructed
      seed := 12
      startingPlayer := some 0
    }
    let g0 :=
      match Start.start threeCfg12 with
      | .ok g => keepOpeningHands g 12
      | .error e => panic! e
    let indRelicDef : CardDef :=
      { name := "Phase15 Indestructible Relic", manaCost := ManaCost.empty,
        types := #[.artifact], keywords := #[Keyword.indestructible] }
    let shdRelicDef : CardDef :=
      { name := "Phase15 Shield Relic", manaCost := ManaCost.empty, types := #[.artifact] }
    let finRelicDef : CardDef :=
      { name := "Phase15 Finality Relic", manaCost := ManaCost.empty, types := #[.artifact] }
    let g0 := addPermanent g0 bear ⟨1⟩ ⟨1⟩
    let ctrlSrcId := (g0.battlefield.filter (·.name == bear.name))[0]!.id
    let g0 := addPermanent g0 hero ⟨2⟩ ⟨2⟩
    let stolenId := (g0.battlefield.filter (·.name == hero.name))[0]!.id
    let g0 := g0.changeControl (g0.object! stolenId) ⟨1⟩ (untilSourceLeaves := some ctrlSrcId) (cause := some testCause)
    let g0 := g0.concede ⟨2⟩
    let g0 := addPermanent g0 indRelicDef ⟨1⟩ ⟨1⟩
    let indId := (g0.battlefield.filter (·.name == "Phase15 Indestructible Relic"))[0]!.id
    let g0 := addPermanent g0 shdRelicDef ⟨1⟩ ⟨1⟩
    let shdId := (g0.battlefield.filter (·.name == "Phase15 Shield Relic"))[0]!.id
    let g0 := g0.recordPutCounters shdId .shield 1 (some ⟨1⟩) (cause := some testCause)
    let g0 := addPermanent g0 finRelicDef ⟨1⟩ ⟨1⟩
    let finId := (g0.battlefield.filter (·.name == "Phase15 Finality Relic"))[0]!.id
    let g0 := g0.recordPutCounters finId .finality 1 (some ⟨1⟩) (cause := some testCause)
    let cands := #[ctrlSrcId, stolenId, indId, shdId, finId]
    let gOut :=
      g0.withContinuationFrame fun g =>
        g.withBatch (some testCause) fun g =>
          g.destroyPermanentsLoop cands (preBattlefield := some g.battlefield) (cause := some testCause)
    gOut.wasPermanentDestroyed ctrlSrcId &&
    !gOut.wasPermanentDestroyed stolenId &&
    !gOut.wasPermanentDestroyed indId &&
    !gOut.wasPermanentDestroyed shdId &&
    gOut.wasPermanentDestroyed finId &&
    (cands.filter gOut.wasPermanentDestroyed).size == 2 &&
    !(gOut.findObject? stolenId).any (·.isOnBattlefield) &&
    (gOut.findObject? indId).any (·.isOnBattlefield) &&
    (gOut.findObject? shdId).any (fun o => o.isOnBattlefield && o.status.shield == 0) &&
    gOut.objects.any (fun o => o.name == "Phase15 Finality Relic" && o.zone == .exile) &&
    Game.replayEvents gOut.events == gOut &&
    allRulesEventsClassified gOut
  mustHold "destroyedTallyAllOk" destroyedTallyAllOk

end Part2dG1


end Mtg.Engine.EventTests
