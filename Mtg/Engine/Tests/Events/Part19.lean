import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

-- Merged from Part19.lean
namespace Mtg.Engine.EventTests.Shard1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

private def clearLibrary (g : Game) (p : PlayerId) : Game :=
  (g.player p).library.foldl (fun acc id => (acc.move id .exile none (cause := some testCause)).1) g

section Phase53Item1EventAlignment

namespace Part19G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def zeroInstDef : CardDef := {
  name := "P53i1 ZeroInst"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def gEx0 := insertObject g4 zeroInstDef p0 .exile

private def exCardId := (gEx0.objects.filter (·.zone == .exile)).back!.id

private def gPromptSettleRep :=
  gEx0.changes #[
    .pushContinuationFrame {},
    .pendingMayCastFromExile (some (p0, #[exCardId], 1)),
    .pushTask (.driver .finishResolution),
    .pending (.chooseReplacement p0 #[])
  ]

#guard
  let gAfterRecvPrompt := gPromptSettleRep.receivePriority p2
  let gAfterRecvPromptRun := (gAfterRecvPrompt.change (.pending .none)).runUntilIdleOrPrompt 0
  let gAfterFinishGrantPrompt := gPromptSettleRep.finishAndGrantPriority p2
  let gAfterFinishGrantPromptRun := (gAfterFinishGrantPrompt.change (.pending .none)).runUntilIdleOrPrompt 0
  -- 1a(ii). `Casting.finishPostCast` `.chooseReplacement` ordering:
  --         (a) With `grantPriority := false` (or an existing control owner), `finishPostCast` does NOT
  --             prepend `.finishResolution` or duplicate `.receivePriority` ahead of caller-owned outer tasks;
  --         (b) With `grantPriority := true` and `.driver .finishResolution` + `pendingMayCastFromExile`,
  --             `finishPostCast p2` inserts `.driver (.receivePriority p2 .full)` beneath `.finishResolution`
  --             so resolving `.chooseReplacement` opens the exile-cast prompt while preserving `some p2`.
  let outerTailWork : WorkStep := .finishPostStep (.logExiledIfInExile ⟨9999⟩ "tail")
  let gPostCastOuter0 :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.work outerTailWork),
      .pending (.chooseReplacement p0 #[])
    ]
  let gPostCastOuter1 := gPostCastOuter0.finishPostCast p0 (grantPriority := false)
  let gPostCastOuterOwner0 :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.turnStep (.beginStepCont .declareAttackers))),
      .pushTask (.work outerTailWork),
      .pending (.chooseReplacement p0 #[])
    ]
  let gPostCastOuterOwner1 := gPostCastOuterOwner0.finishPostCast p0 (grantPriority := true)
  mustHold "1a" (mustHold "1a_receivePriorityPreservesPriorityOnPromptSettle"
      (gAfterRecvPrompt.queuedPriorityRecipient? == some p2 &&
       gAfterRecvPrompt.tasks == #[.driver (.receivePriority p2 .full), .driver .finishResolution] &&
       gAfterRecvPromptRun.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
       gAfterRecvPromptRun.queuedPriorityRecipient? == some p2)) &&
  mustHold "1.replay"
    (replayOk #[gAfterRecvPrompt]) &&
  mustHold "1.replay"
    (replayOk #[gAfterRecvPromptRun]) &&
  mustHold "1a" (mustHold "1a_finishAndGrantPriorityPreservesPriorityOnPromptSettle"
      (gAfterFinishGrantPrompt.queuedPriorityRecipient? == some p2 &&
       gAfterFinishGrantPrompt.tasks == #[.driver (.receivePriority p2 .full), .driver .finishResolution] &&
       gAfterFinishGrantPromptRun.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
       gAfterFinishGrantPromptRun.queuedPriorityRecipient? == some p2)) &&
  mustHold "1.replay"
    (replayOk #[gAfterFinishGrantPrompt]) &&
  mustHold "1.replay"
    (replayOk #[gAfterFinishGrantPromptRun]) &&
  mustHold "1a" (mustHold "1a_finishPostCastOuterDoesNotPrependFrc"
      (gPostCastOuter1.tasks == gPostCastOuter0.tasks &&
       gPostCastOuterOwner1.tasks == gPostCastOuterOwner0.tasks)) &&
  mustHold "1.replay"
    (replayOk #[gPostCastOuter1]) &&
  mustHold "1.replay"
    (replayOk #[gPostCastOuterOwner1])

#guard
  let gPostCastSettling1 := gPromptSettleRep.finishPostCast p2 (grantPriority := true)
  let gPostCastSettlingRun := (gPostCastSettling1.change (.pending .none)).runUntilIdleOrPrompt 0
  -- 1a(iii). `[.driver .finishResolution, .work (.finishPostCast p0 true)]` settling to `p0` priority
  --          even with a stale `proposedSpell`, and `.work (.finishProposedSpellCosts .finalize true)`
  --          opening `.sacrificePermanent` rather than falling through to `.driver .finishResolution`:
  let gWithProp0 := insertObject g4 zeroInstDef p0 (.hand p0)
  let spellId0 := (gWithProp0.player p0).hand.back!
  let fakeProp0 : ProposedSpell := {
    caster := p0
    cost := ManaCost.zero
    spellId := spellId0
    original := gWithProp0.object! spellId0
  }
  let gStalePropSeq :=
    (gWithProp0.change (.priority p1)).changes #[
      .proposedSpell (some fakeProp0),
      .pushContinuationFrame {},
      .pushTask (.driver .finishResolution),
      .pushTask (.work (.finishPostCast p0 true)),
      .pending (.chooseReplacement p0 #[])
    ]
  let gStalePropSeqRun := (gStalePropSeq.change (.pending .none)).runUntilIdleOrPrompt 0
  let gWithPropStack0 := addPermanent gWithProp0 bear p0 p0
  let gWithPropStack1 := gWithPropStack0.pushProposalScope p0 (.spell true)
  let (gWithPropStack2, stackSpellId0) :=
    gWithPropStack1.move spellId0 .stack (some p0) (verb := some .cast) (actor := some p0)
  let stackProp0 : ProposedSpell := {
    caster := p0
    cost := ManaCost.zero
    spellId := stackSpellId0
    original := gWithProp0.object! spellId0
    originalSnapshot := gWithProp0.snapshot (gWithProp0.object! spellId0)
    needsSacrificeOther := true
  }
  let gFinalizeSacPrompt :=
    gWithPropStack2.changes #[
      .proposedSpell (some stackProp0),
      .pushContinuationFrame {},
      .insertTask 0 (.driver .finishResolution),
      .pushTask (.work (.finishProposedSpellCosts .finalize true)),
      .pending (.chooseReplacement p0 #[])
    ]
  let gFinalizeSacPromptRun := (gFinalizeSacPrompt.change (.pending .none)).runUntilIdleOrPrompt 0
  mustHold "1a" (mustHold "1a_finishPostCastSettlingPreservesQueuedPriority"
      (gPostCastSettling1.queuedPriorityRecipient? == some p2 &&
       gPostCastSettling1.tasks == #[.driver (.receivePriority p2 .full), .driver .finishResolution] &&
       gPostCastSettlingRun.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
       gPostCastSettlingRun.queuedPriorityRecipient? == some p2)) &&
  mustHold "1.replay"
    (replayOk #[gPostCastSettling1]) &&
  mustHold "1.replay"
    (replayOk #[gPostCastSettlingRun]) &&
  mustHold "1a" (mustHold "1a_postCastAndFinalizeSacPromptRuntime"
      (gStalePropSeqRun.pending == .none &&
       gStalePropSeqRun.priority == p0 &&
       gStalePropSeqRun.tasks.isEmpty &&
       gFinalizeSacPromptRun.pending == .resolutionChoice p0 (.payProposalCost stackSpellId0 .sacrificeArtifactOrCreature) &&
       gFinalizeSacPromptRun.proposedSpell.isSome &&
       gFinalizeSacPromptRun.hasProposalScope)) &&
  mustHold "1.replay"
    (replayOk #[gStalePropSeqRun]) &&
  mustHold "1.replay"
    (replayOk #[gFinalizeSacPromptRun])

#guard
  let legBearDef : CardDef := { bear with name := "P53i1 LegBear", supertypes := #[.legendary] }
  -- 1a(iv). `finishResolutionChoice` / `.driver .finishResolution` runtime alignment:
  --         (a) `afterRandom != .none` -> trampoline stops without popping `.finishResolution` or granting priority;
  --         (b) outer task is `.driver (.turnStep (.beginStepCont .declareAttackers))` -> opens `.declareAttackers`;
  --         (c) outer task is `.driver (.receivePriority p2 .full)` -> grants priority to `p2`;
  --         (d) duplicate legends on battlefield -> `.sbaFixpoint` opens `.chooseLegend` before granting priority.
  let gFrcRand :=
    g4.changes #[
      .pushContinuationFrame {},
      .afterRandom (.gainLife p0 1),
      .pushTask (.driver .finishResolution),
      .pending (.chooseReplacement p0 #[])
    ]
  let gFrcRandRun := (gFrcRand.change (.pending .none)).runUntilIdleOrPrompt 0
  let gFrcOuterPrompt :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.turnStep (.beginStepCont .declareAttackers))),
      .pushTask (.driver .finishResolution),
      .pending (.chooseReplacement p0 #[])
    ]
  let gFrcOuterPromptRun := (gFrcOuterPrompt.change (.pending .none)).runUntilIdleOrPrompt 0
  let gFrcOuterExplicit :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.driver .finishResolution),
      .pending (.chooseReplacement p0 #[])
    ]
  let gFrcOuterExplicitRun := (gFrcOuterExplicit.change (.pending .none)).runUntilIdleOrPrompt 0
  let gFrcLegend :=
    (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0).changes #[
      .pushContinuationFrame {},
      .pushTask (.driver .finishResolution),
      .pending (.chooseReplacement p0 #[])
    ]
  let gFrcLegendRun := (gFrcLegend.change (.pending .none)).finishResolutionChoice
  mustHold "1a" (mustHold "1a_finishResolutionChoiceRuntimeAlignment"
      (gFrcRandRun.afterRandom == .gainLife p0 1 &&
       gFrcRandRun.tasks == #[.driver .finishResolution] &&
       gFrcRandRun.queuedPriorityRecipient?.isNone &&
       gFrcOuterPromptRun.pending == .declareAttackers &&
       gFrcOuterPromptRun.queuedPriorityRecipient?.isNone &&
       gFrcOuterExplicit.queuedPriorityRecipient? == some p2 &&
       gFrcOuterExplicitRun.pending == .none &&
       gFrcOuterExplicitRun.priority == p2 &&
       gFrcOuterExplicitRun.tasks.isEmpty &&
       (match gFrcLegendRun.pending with | .chooseLegend q nm ids => q == p0 && nm == legBearDef.name && ids.size == 2 | _ => false) &&
       gFrcLegendRun.queuedPriorityRecipient? == some p0)) &&
  mustHold "1.replay"
    (replayOk #[gFrcRandRun]) &&
  mustHold "1.replay"
    (replayOk #[gFrcOuterPromptRun]) &&
  mustHold "1.replay"
    (replayOk #[gFrcOuterExplicitRun]) &&
  mustHold "1.replay"
    (replayOk #[gFrcLegendRun])

#guard
  -- 1b(i). `.draw` step (`TurnMachineState.beginStepBody .draw`):
  --        Empty library in 2-player game (turn 2) -> CR 704.5b loss -> game over;
  --        Empty library in 4-player game (turn 2) -> `p0` loses, next living `p1` gets priority;
  --        `g.skipsFirstDraw` preserved (turn 1, starting player `p0`) -> skips draw, enters `.precombatMain` (`p0`).
  let gDrawEmpty2 := (clearLibrary miniAfterDraw p0).record (GameEvent.turnBegan 2 p0)
  let gDrawEmpty2Run := gDrawEmpty2.runTurnStep (.beginStepBody .draw)
  let gDrawEmpty4 := (clearLibrary g4 p0).record (GameEvent.turnBegan 2 p0)
  let gDrawEmpty4Run := gDrawEmpty4.runTurnStep (.beginStepBody .draw)
  let gDrawSkip := (clearLibrary miniAfterDraw p0).change (.startingPlayer p0)
  let gDrawSkipRun := gDrawSkip.runTurnStep (.beginStepBody .draw)
  mustHold "1b" (mustHold "1b_drawStepProbes"
      (gDrawEmpty2Run.over &&
       (gDrawEmpty2Run.player p0).lost &&
       !gDrawEmpty4Run.over &&
       (gDrawEmpty4Run.player p0).leftTheGame &&
       gDrawEmpty4Run.pending == .none &&
       gDrawEmpty4Run.priority == p1 &&
       !gDrawSkipRun.over &&
       !(gDrawSkipRun.player p0).lost &&
       gDrawSkipRun.step == .precombatMain &&
       gDrawSkipRun.pending == .none &&
       gDrawSkipRun.priority == p0)) &&
  mustHold "1.replay"
    (replayOk #[gDrawEmpty2Run]) &&
  mustHold "1.replay"
    (replayOk #[gDrawEmpty4Run]) &&
  mustHold "1.replay"
    (replayOk #[gDrawSkipRun])

#guard
  let twoDmgTrigDef : CardDef := {
    creature "P53i1 CombatTrig" ManaCost.empty #[.warrior] 2 2 with
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger (.damageDealt (.sameAs .this) .any (combatOnly := true)) (Effect.gainLife 1),
      TriggeredAbility.mkTrigger (.damageDealt (.sameAs .this) .any (combatOnly := true)) (Effect.gainLife 2)
    ]
  }
  let lethalAtkDef : CardDef := creature "P53i1 Lethal" ManaCost.empty #[.giant] 25 25
  -- 1b(ii). `.combatDamage` step (`TurnMachineState.beginStepBody .combatDamage`):
  --         Lethal unblocked attacker in 2-player game -> game over;
  --         Unblocked attacker with 2 simultaneous combat-damage triggers -> `.chooseTriggerToStack p0`.
  let gCbtLethal0 := addPermanent miniAfterDraw lethalAtkDef p0 p0
  let lethalId := (gCbtLethal0.permanentsOf p0)[0]!.id
  let gCbtLethal :=
    mustApply (mustApply (gCbtLethal0.beginStep .declareAttackers) p0 (.declareAttackers #[lethalId] none #[] #[]) |>.advanceStep)
      p1 (.declareBlockers #[])
  let gCbtLethalRun := gCbtLethal.runTurnStep (.beginStepBody .combatDamage)
  let gCbtTrig0 := addPermanent miniAfterDraw twoDmgTrigDef p0 p0
  let trigAtkId := (gCbtTrig0.permanentsOf p0)[0]!.id
  let gCbtTrig :=
    mustApply (mustApply (gCbtTrig0.beginStep .declareAttackers) p0 (.declareAttackers #[trigAtkId] none #[] #[]) |>.advanceStep)
      p1 (.declareBlockers #[])
  let gCbtTrigRun := gCbtTrig.runTurnStep (.beginStepBody .combatDamage)
  -- 1b(iii). Atomic `.work (.dealDamageToPlayer ...)` is NOT dropped and does NOT invent priority on its own:
  let unhandledDmgWork : WorkStep := .dealDamageToPlayer p1 3 none false none false
  let gUnhandledRep :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.work unhandledDmgWork),
      .pending (.chooseReplacement p0 #[])
    ]
  let gUnhandledRecv := gUnhandledRep.receivePriority p2
  let gUnhandledRun := (gUnhandledRecv.change (.pending .none)).runUntilIdleOrPrompt 0
  -- 1b(iv). `wasAssigningCombatDamage = some false` in `ConcedeTailState`:
  --         p0 attacks with a bear, p1 blocks it cleanly (no multi-attacker ambiguity),
  --         so `continueBlockerCombatAssignment` finishes without prompt and grants priority to `p0`!
  let gBlk0 := addPermanent (addPermanent g4 bear p0 p0) bear p1 p1
  let atkAId := (gBlk0.permanentsOf p0)[0]!.id
  let blkId := (gBlk0.permanentsOf p1)[0]!.id
  let gBlkAtk :=
    mustApply (gBlk0.beginStep .declareAttackers) p0 (.declareAttackers #[atkAId] (some p1) #[] #[])
  let gBlkDone :=
    mustApply gBlkAtk.advanceStep p1 (.declareBlockers #[(blkId, atkAId)])
  let gBlkCombatRun :=
    (gBlkDone.change (.priority p2)).runConcedeTail { wasAssigningCombatDamage := some false }
  mustHold "1b" (mustHold "1b_combatDamageStepProbes"
      (gCbtLethalRun.over &&
       (gCbtLethalRun.player p1).lost &&
       !gCbtTrigRun.over &&
       gCbtTrigRun.pending == .chooseTriggerToStack p0 &&
       gCbtTrigRun.queuedPriorityRecipient? == some p0)) &&
  mustHold "1.replay"
    (replayOk #[gCbtLethalRun]) &&
  mustHold "1.replay"
    (replayOk #[gCbtTrigRun]) &&
  mustHold "1b" (mustHold "1b_atomicWorkLeafNotDropped"
      (!gUnhandledRep.hasControlOwner &&
       gUnhandledRep.queuedPriorityRecipient?.isNone &&
       gUnhandledRecv.tasks == #[.driver (.receivePriority p2 .full), .work unhandledDmgWork] &&
       gUnhandledRun.pending == .none &&
       gUnhandledRun.priority == p2 &&
       (gUnhandledRun.player p1).life == (g4.player p1).life - 3)) &&
  mustHold "1.replay"
    (replayOk #[gUnhandledRun]) &&
  mustHold "1b" (mustHold "1b_wasAssigningCombatDamageGrantsWhenUnambiguous"
      (gBlkCombatRun.pending == .none &&
       gBlkCombatRun.priority == p0 &&
       gBlkCombatRun.tasks.isEmpty)) &&
  mustHold "1.replay"
    (replayOk #[gBlkCombatRun])

#guard
  -- 1b(v). Sneak discard/sacrifice with opponent-owned attacker + `linkedExile` & caster-owned attacker:
  let sneakDiscDef : CardDef := {
    bear with
    name := "P53i1 SneakDisc"
    manaCost := ManaCost.ofGeneric 3
    spellAbility := some { additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.discardCard] }
    keywords := #[.sneak CostSpec.empty]
  }
  let gSnkOpp0 :=
    let g := emptyHand (emptyHand miniAfterDraw p0) p1
    -- Spell already moved to `.stack` (CR 601.2a) so `p0`'s hand is empty!
    let g := insertObject g sneakDiscDef p0 .stack
    -- Opponent-owned bear stolen by p0, with a linked-exile card owned by p0!
    let g := addPermanent g bear p1 p0
    let g := insertObject g bear p0 .exile
    let atkId := (g.permanentsOf p0)[0]!.id
    let linkedId := (g.objects.filter (·.zone == .exile)).back!.id
    let g := g.change (.object atkId (.linkedExile #[linkedId]))
    let g := mustApply (g.beginStep .declareAttackers) p0 (.declareAttackers #[atkId] none #[] #[])
    mustApply g.advanceStep p1 (.declareBlockers #[])
  let snkOppAtkId := (gSnkOpp0.permanentsOf p0)[0]!.id
  let snkDiscId := (gSnkOpp0.objects.filter (·.zone == .stack)).back!.id
  let snkOppProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.zero
    spellId := snkDiscId
    original := gSnkOpp0.object! snkDiscId
    needsDiscardCard := true
    sneakAttacker := some snkOppAtkId
  }
  let gSnkOppWithProp := gSnkOpp0.change (.proposedSpell (some snkOppProp))
  let gSnkOppWithScope :=
    gSnkOpp0.changes #[.pushProposalScope p0 (.spell true), .proposedSpell (some snkOppProp)]
  let gSnkOppScopeRun :=
    (gSnkOppWithScope.pushTask (.work (.finishProposedSpellCosts .sneak true))).runUntilIdleOrPrompt 0
  -- Also test `probeAfterUnpaidSneak` returns `linkedExile` bear to p0's battlefield, making sacrifice available:
  let gSnkAfterOppProbe := gSnkOpp0.probeAfterUnpaidSneak snkOppProp
  -- And caster-owned attacker returns to p0's hand, making discard available from an empty hand:
  let gSnkOwn0 :=
    let g := emptyHand miniAfterDraw p0
    let g := insertObject (addPermanent g bear p0 p0) sneakDiscDef p0 .stack
    let atkId := (g.permanentsOf p0)[0]!.id
    let g := mustApply (g.beginStep .declareAttackers) p0 (.declareAttackers #[atkId] none #[] #[])
    mustApply g.advanceStep p1 (.declareBlockers #[])
  let snkOwnAtkId := (gSnkOwn0.permanentsOf p0)[0]!.id
  let snkOwnDiscId := (gSnkOwn0.objects.filter (·.zone == .stack)).back!.id
  let snkOwnProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.zero
    spellId := snkOwnDiscId
    original := gSnkOwn0.object! snkOwnDiscId
    needsDiscardCard := true
    sneakAttacker := some snkOwnAtkId
  }
  let gSnkOwnAfterProbe := gSnkOwn0.probeAfterUnpaidSneak snkOwnProp
  let gSnkOwnWithScope :=
    gSnkOwn0.changes #[.pushProposalScope p0 (.spell true), .proposedSpell (some snkOwnProp)]
  let gSnkOwnScopeRun :=
    (gSnkOwnWithScope.pushTask (.work (.finishProposedSpellCosts .sneak true))).runUntilIdleOrPrompt 0
  mustHold "1b" (mustHold "1b_sneakLinkedExileAndOwnerDiscardProbes"
      ((gSnkAfterOppProbe.player p0).hand.isEmpty && -- opp's attacker went to opp's hand, NOT p0's!
       !(gSnkAfterOppProbe.permanentsOf p0).isEmpty && -- linkedExile bear returned to p0!
       (gSnkOwnAfterProbe.player p0).hand.size == 1 && -- caster-owned attacker returned to p0's hand!
       !(gSnkOppWithProp.finishProposedSpellCosts .sneak true).isOk &&
       gSnkOppScopeRun.pending == .none &&
       gSnkOppScopeRun.proposedSpell.isNone &&
       gSnkOppScopeRun.priority == p0 &&
       gSnkOwnScopeRun.pending == .resolutionChoice p0 (.payProposalCost snkOwnDiscId .discardCard) &&
       gSnkOwnScopeRun.proposedSpell.isSome)) &&
  mustHold "1.replay"
    (replayOk #[gSnkOppScopeRun]) &&
  mustHold "1.replay"
    (replayOk #[gSnkOwnScopeRun])

private def morphCleanDef : CardDef := {
  creature "P53i1 MorphClean" ManaCost.empty #[.human] 3 3 with
  keywords := #[.morph CostSpec.empty]
}

private def morphLegDef : CardDef := {
  creature "P53i1 MorphLeg" ManaCost.empty #[.human] 3 3 with
  supertypes := #[.legendary]
  keywords := #[.morph CostSpec.empty]
}

private def gMorphClean0 := addPermanent g4 morphCleanDef p1 p1

private def morphCleanId := (gMorphClean0.permanentsOf p1)[0]!.id

private def gMorphClean := setFaceDown gMorphClean0 morphCleanId true

private def morphCleanProp : ProposedSpell := {
  caster := p1
  cost := ManaCost.empty
  spellId := morphCleanId
  sourceId := some morphCleanId
  original := gMorphClean.object! morphCleanId
  originalSnapshot := gMorphClean.snapshot (gMorphClean.object! morphCleanId)
  kind := .turnFaceUp
}

private def gMorphCleanProp :=
  gMorphClean.changes #[.pushProposalScope p1 .turnFaceUp, .proposedSpell (some morphCleanProp)]

private def gMorphLeg0 := addPermanent (addPermanent g4 morphLegDef p1 p1) morphLegDef p1 p1

private def morphLegId := (gMorphLeg0.permanentsOf p1)[1]!.id

private def gMorphLeg := setFaceDown gMorphLeg0 morphLegId true

private def leyADef : CardDef := { name := "P53i1 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P53i1 LeyB", types := #[.enchantment] }

private def gMorphFlush0 :=
  insertObject
    (addPermanent (addPermanent (addPermanent g4 morphCleanDef p1 p1) leyADef p0 p0) leyBDef p0 p0)
    bear p0 .exile

private def morphFlushId := (gMorphFlush0.permanentsOf p1)[0]!.id

private def leyAId := (gMorphFlush0.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id

private def leyBId := (gMorphFlush0.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id

private def exiledRetId := (gMorphFlush0.objects.filter (·.zone == .exile)).back!.id

private def ridA : ReplacementId :=
  { kind := .entersWithExtraCounters, object := some leyAId, counterKind := some .plusOnePlusOne }

private def ridB : ReplacementId :=
  { kind := .entersWithExtraCounters, object := some leyBId, counterKind := some .plusOnePlusOne }

-- 1b(vi). Turn-face-up (`completeTurnFaceUp` / `.finishTurnFaceUp` / `.finishProposedSpellCosts`)
--         runtime parity (explicit `caster` grant, legend-rule SBA prompt, `flushQueuedLinkedExile`
--         `.chooseReplacement` pause with standalone `receivePriority caster` vs enclosing outer driver,
--         deferral under an already-open `.chooseReplacement`, and outer-driver preservation):
#guard
  let gMorphCleanRun := (gMorphClean.pushTask (.work (.finishTurnFaceUp p1 morphCleanId))).runUntilIdleOrPrompt 0
  let gMorphCleanPropRun :=
    (gMorphCleanProp.pushTask (.work (.finishProposedSpellCosts .finalize true))).runUntilIdleOrPrompt 0
  let gMorphCleanPropNoGrantRun :=
    (gMorphCleanProp.pushTask (.work (.finishProposedSpellCosts .finalize false))).runUntilIdleOrPrompt 0
  let gMorphLegRun := (gMorphLeg.pushTask (.work (.finishTurnFaceUp p1 morphLegId))).runUntilIdleOrPrompt 0
  let gMorphLegSeqRun :=
    (gMorphLeg.changes #[
      .pushTask (.driver .finishResolution),
      .pushTask (.work (.finishTurnFaceUp p1 morphLegId))
    ]).runUntilIdleOrPrompt 0
  mustHold "1b" (mustHold "1b_turnFaceUpCleanAndLegend"
      (gMorphCleanRun.pending == .none &&
       gMorphCleanRun.priority == p1 &&
       gMorphCleanRun.tasks.isEmpty &&
       !(gMorphCleanRun.object! morphCleanId).status.faceDown &&
       gMorphCleanPropRun.pending == .none &&
       gMorphCleanPropRun.priority == p1 &&
       gMorphCleanPropRun.proposedSpell.isNone &&
       !gMorphCleanPropRun.hasProposalScope &&
       !(gMorphCleanPropRun.object! morphCleanId).status.faceDown &&
       gMorphCleanPropNoGrantRun.pending == .none &&
       gMorphCleanPropNoGrantRun.priority == p1 &&
       !(gMorphCleanPropNoGrantRun.object! morphCleanId).status.faceDown &&
       (match gMorphLegRun.pending with | .chooseLegend q _ _ => q == p1 | _ => false) &&
       gMorphLegRun.queuedPriorityRecipient? == some p1 &&
       (match gMorphLegSeqRun.pending with | .chooseLegend q _ _ => q == p1 | _ => false) &&
       gMorphLegSeqRun.queuedPriorityRecipient? == some p1)) &&
  mustHold "1.replay" (replayOk #[gMorphCleanRun]) &&
  mustHold "1.replay" (replayOk #[gMorphCleanPropRun]) &&
  mustHold "1.replay" (replayOk #[gMorphCleanPropNoGrantRun]) &&
  mustHold "1.replay" (replayOk #[gMorphLegRun]) &&
  mustHold "1.replay" (replayOk #[gMorphLegSeqRun])

#guard
  let gMorphFlush :=
    ((((setFaceDown gMorphFlush0 morphFlushId true).createEffect
      (.replacement {
        id := ridA, source := some leyAId, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridB, source := some leyBId, controller := some p0, affectedPlayer := p0,
        kind := .entersWithExtraCounters none .plusOnePlusOne 2 }) (cause := some testCause)).change
      (.queueLinkedExile #[exiledRetId]))
  let gMorphFlushRun := (gMorphFlush.pushTask (.work (.finishTurnFaceUp p1 morphFlushId))).runUntilIdleOrPrompt 0
  let gMorphFlushDone := mustApply gMorphFlushRun p0 (.chooseReplacement ridA)
  let gMorphFlushOuterRun :=
    (gMorphFlush.changes #[
      .pushTask (.driver (.turnStep (.beginStepCont .declareAttackers))),
      .pushTask (.work (.finishTurnFaceUp p1 morphFlushId))
    ]).runUntilIdleOrPrompt 0
  let gMorphFlushOuterDone := mustApply gMorphFlushOuterRun p0 (.chooseReplacement ridA)
  mustHold "1b" (mustHold "1b_turnFaceUpFlushLinkedExile"
      ((match gMorphFlushRun.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
       gMorphFlushRun.queuedPriorityRecipient? == some p1 &&
       gMorphFlushDone.pending == .none &&
       gMorphFlushDone.priority == p1 &&
       (match gMorphFlushOuterRun.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
       gMorphFlushOuterRun.queuedPriorityRecipient?.isNone &&
       gMorphFlushOuterDone.pending == .declareAttackers)) &&
  mustHold "1.replay" (replayOk #[gMorphFlushRun]) &&
  mustHold "1.replay" (replayOk #[gMorphFlushDone]) &&
  mustHold "1.replay" (replayOk #[gMorphFlushOuterRun]) &&
  mustHold "1.replay" (replayOk #[gMorphFlushOuterDone])

#guard
  -- Face-up waiting under an already-open `.chooseReplacement` (real sacrifice deferral):
  let gMorphSac0 := addPermanent (addPermanent g4 morphCleanDef p1 p1) bear p1 p1
  let morphSacId := (gMorphSac0.permanentsOf p1).find? (·.name == morphCleanDef.name) |>.get!.id
  let morphFodId := (gMorphSac0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let idExMorphFod : ReplacementId := { kind := .untilEotExileIfDies, object := some morphFodId }
  let gMorphSac1 :=
    ((setFaceDown gMorphSac0 morphSacId true).createEffect
      (.replacement { id := idExMorphFod, affectedPlayer := p1, kind := .exileInsteadOfGraveyard (some morphFodId) false })
      (cause := some testCause)).recordPutCounters morphFodId .finality 1 (some p1) (cause := some testCause)
  let morphSacProp : ProposedSpell := {
    caster := p1
    cost := ManaCost.empty
    spellId := morphSacId
    sourceId := some morphSacId
    original := gMorphSac1.object! morphSacId
    originalSnapshot := gMorphSac1.snapshot (gMorphSac1.object! morphSacId)
    kind := .turnFaceUp
    needsSacrificeOther := true
  }
  let gMorphSacPrompt :=
    gMorphSac1.changes #[.pushProposalScope p1 .turnFaceUp, .proposedSpell (some morphSacProp), .pending (.resolutionChoice p1 (.payProposalCost morphSacId .sacrificeArtifactOrCreature))]
  let gMorphSacPaused := mustApply gMorphSacPrompt p1 (.sacrifice morphFodId)
  let gMorphSacDone := mustApply gMorphSacPaused p1 (.chooseReplacement idExMorphFod)
  mustHold "1b_turnFaceUpSacDeferral"
    ((match gMorphSacPaused.pending with | .chooseReplacement q cs => q == p1 && cs.size == 2 | _ => false) &&
     (gMorphSacPaused.object! morphSacId).status.faceDown &&
     gMorphSacPaused.tasks.contains (.work (.finishTurnFaceUp p1 morphSacId)) &&
     gMorphSacDone.pending == .none &&
     gMorphSacDone.priority == p1 &&
     gMorphSacDone.proposedSpell.isNone &&
     !gMorphSacDone.hasProposalScope &&
     !(gMorphSacDone.object! morphSacId).status.faceDown) &&
  mustHold "1.replay" (replayOk #[gMorphSacPaused]) &&
  mustHold "1.replay" (replayOk #[gMorphSacDone])

#guard
  -- Face-up waiting under direct `.chooseReplacement` and post-resume priority with outer drivers:
  let gMorphOpenSolo :=
    gMorphClean.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishTurnFaceUp p1 morphCleanId)),
      .pending (.chooseReplacement p0 #[])
    ]
  let gMorphOpenSoloStillPaused := gMorphOpenSolo.runUntilIdleOrPrompt 0
  let gMorphOpenSoloResumed := (gMorphOpenSolo.change (.pending .none)).runUntilIdleOrPrompt 0
  let gMorphOpenOuter :=
    gMorphClean.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.finishTurnFaceUp p1 morphCleanId)),
      .pending (.chooseReplacement p0 #[])
    ]
  let gMorphOpenOuterResumed := (gMorphOpenOuter.change (.pending .none)).runUntilIdleOrPrompt 0
  -- Queued `[.driver ..., .work (.finishTurnFaceUp ..)]` under an already-open `.chooseReplacement`:
  let gMorphLegOpenSeqRun :=
    (gMorphLeg.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver .finishResolution),
      .pushTask (.work (.finishTurnFaceUp p1 morphLegId)),
      .pending (.chooseReplacement p0 #[])
    ]).change (.pending .none) |>.runUntilIdleOrPrompt 0
  -- Post-resume `priority` with enclosing `.driver (.receivePriority p2 .full)` and/or intermediate work:
  let gMorphPreRecvRun :=
    (gMorphClean.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.finishTurnFaceUp p1 morphCleanId))
    ]).runUntilIdleOrPrompt 0
  let gMorphPreOuterRun :=
    (gMorphClean.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.gainLife p0 1 (some testCause))),
      .pushTask (.work (.finishTurnFaceUp p1 morphCleanId))
    ]).runUntilIdleOrPrompt 0
  mustHold "1b_turnFaceUpOpenReplacementAndPreRecv"
    (gMorphOpenSoloStillPaused.pending == .chooseReplacement p0 #[] &&
     (gMorphOpenSoloStillPaused.object! morphCleanId).status.faceDown &&
     gMorphOpenSoloResumed.pending == .none &&
     gMorphOpenSoloResumed.priority == p1 &&
     !(gMorphOpenSoloResumed.object! morphCleanId).status.faceDown &&
     gMorphOpenOuterResumed.pending == .none &&
     gMorphOpenOuterResumed.priority == p2 &&
     !(gMorphOpenOuterResumed.object! morphCleanId).status.faceDown &&
     (match gMorphLegOpenSeqRun.pending with | .chooseLegend q _ _ => q == p1 | _ => false) &&
     gMorphLegOpenSeqRun.queuedPriorityRecipient? == some p1 &&
     gMorphPreRecvRun.pending == .none &&
     gMorphPreRecvRun.priority == p2 &&
     gMorphPreOuterRun.pending == .none &&
     gMorphPreOuterRun.priority == p2 &&
     (gMorphPreOuterRun.player p0).life == (g4.player p0).life + 1) &&
  mustHold "1.replay" (replayOk #[gMorphOpenSoloStillPaused]) &&
  mustHold "1.replay" (replayOk #[gMorphOpenSoloResumed]) &&
  mustHold "1.replay" (replayOk #[gMorphOpenOuterResumed]) &&
  mustHold "1.replay" (replayOk #[gMorphLegOpenSeqRun]) &&
  mustHold "1.replay" (replayOk #[gMorphPreRecvRun]) &&
  mustHold "1.replay" (replayOk #[gMorphPreOuterRun])

#guard
  -- `.finishProposedSpellCosts`:
  -- (a) while `.chooseReplacement` is open, stepping defers immediately; once resolved, flips cleanly:
  let morphLegProp : ProposedSpell := {
    caster := p1
    cost := ManaCost.empty
    spellId := morphLegId
    sourceId := some morphLegId
    original := gMorphLeg.object! morphLegId
    originalSnapshot := gMorphLeg.snapshot (gMorphLeg.object! morphLegId)
    kind := .turnFaceUp
  }
  let gMorphLegProp :=
    gMorphLeg.changes #[.pushProposalScope p1 .turnFaceUp, .proposedSpell (some morphLegProp)]
  let gMorphLegPropOpen :=
    gMorphLegProp.change (.pending (.chooseReplacement p0 #[ridA, ridB]))
  let gMorphLegPropOpenRun :=
    gMorphLegPropOpen.stepWorkStep (.finishProposedSpellCosts .finalize true)
  let gMorphLegPropQueued :=
    gMorphLegPropOpen.changes #[
      .pushContinuationFrame {},
      .insertTask 0 (.driver .finishResolution),
      .pushTask (.work (.finishProposedSpellCosts .finalize true))
    ]
  let gMorphLegPropResolved := mustApply gMorphLegPropQueued p0 (.chooseReplacement ridA)
  let gMorphCleanPropOpen :=
    gMorphCleanProp.change (.pending (.chooseReplacement p0 #[ridA, ridB]))
  let gMorphCleanPropOpenRun :=
    gMorphCleanPropOpen.stepWorkStep (.finishProposedSpellCosts .finalize true)
  let gMorphCleanPropQueued :=
    gMorphCleanPropOpen.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishProposedSpellCosts .finalize true))
    ]
  let gMorphCleanPropResolved := mustApply gMorphCleanPropQueued p0 (.chooseReplacement ridA)
  mustHold "1b_finishProposedSpellCostsOpenReplacement"
    (gMorphLegPropOpenRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
     (gMorphLegPropOpenRun.object! morphLegId).status.faceDown &&
     gMorphLegPropOpenRun.tasks.back? == some (.work (.finishProposedSpellCosts .finalize true)) &&
     gMorphCleanPropOpenRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
     (gMorphCleanPropOpenRun.object! morphCleanId).status.faceDown &&
     gMorphCleanPropOpenRun.tasks.back? == some (.work (.finishProposedSpellCosts .finalize true)) &&
     !(gMorphLegPropResolved.object! morphLegId).status.faceDown &&
     gMorphLegPropResolved.proposedSpell.isNone &&
     !gMorphLegPropResolved.hasProposalScope &&
     (match gMorphLegPropResolved.pending with | .chooseLegend q _ _ => q == p1 | _ => false) &&
     gMorphLegPropResolved.queuedPriorityRecipient? == some p1 &&
     !(gMorphCleanPropResolved.object! morphCleanId).status.faceDown &&
     gMorphCleanPropResolved.proposedSpell.isNone &&
     !gMorphCleanPropResolved.hasProposalScope &&
     gMorphCleanPropResolved.pending == .none &&
     gMorphCleanPropResolved.priority == p1) &&
  mustHold "1.replay" (replayOk #[gMorphLegPropOpenRun]) &&
  mustHold "1.replay" (replayOk #[gMorphLegPropResolved]) &&
  mustHold "1.replay" (replayOk #[gMorphCleanPropOpenRun]) &&
  mustHold "1.replay" (replayOk #[gMorphCleanPropResolved])

#guard
  -- (b) on non-replacement `.activateManaAbilities` and with enclosing outer drivers below `.proposalScope`:
  let gMorphCleanPropPayMana :=
    gMorphCleanProp.change (.pending (.activateManaAbilities p1))
  let gMorphCleanPropPayManaRun :=
    match gMorphCleanPropPayMana.finishProposedSpellCosts .finalize true with
    | .ok g => g.runUntilIdleOrPrompt 0
    | .error e => panic! s!"gMorphCleanPropPayManaRun failed: {e}"
  let gMorphCleanPropPayManaOuterRun :=
    match (gMorphCleanPropPayMana.change (.insertTask 0 (.driver (.receivePriority p2 .full)))).finishProposedSpellCosts .finalize true with
    | .ok g => g.runUntilIdleOrPrompt 0
    | .error e => panic! s!"gMorphCleanPropPayManaOuterRun failed: {e}"
  let gMorphPropPrefixSelf :=
    gMorphCleanProp.changes #[
      .pushContinuationFrame {},
      .insertTask 0 (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.finishProposedSpellCosts .finalize true))
    ]
  let gMorphPropPrefixSelfRun := gMorphPropPrefixSelf.runUntilIdleOrPrompt 0
  let gMorphPropPrefixOtherWork :=
    gMorphCleanProp.changes #[
      .pushContinuationFrame {},
      .insertTask 0 (.driver (.receivePriority p2 .full)),
      .insertTask 1 (.work (.gainLife p0 1 (some testCause))),
      .pushTask (.work (.finishProposedSpellCosts .finalize true))
    ]
  let gMorphPropPrefixOtherWorkRun := gMorphPropPrefixOtherWork.runUntilIdleOrPrompt 0
  let gMorphPropOtherFaceUpThenRecv :=
    gMorphCleanProp.changes #[
      .pushContinuationFrame {},
      .insertTask 0 (.driver (.receivePriority p2 .full)),
      .insertTask 1 (.work (.finishTurnFaceUp p1 morphCleanId)),
      .pushTask (.work (.finishProposedSpellCosts .finalize true))
    ]
  let gMorphPropOtherFaceUpThenRecvRun := gMorphPropOtherFaceUpThenRecv.runUntilIdleOrPrompt 0
  mustHold "1b_finishProposedSpellCostsPayManaAndPrefix"
    (gMorphCleanPropPayManaRun.pending == .none &&
     gMorphCleanPropPayManaRun.priority == p1 &&
     !(gMorphCleanPropPayManaRun.object! morphCleanId).status.faceDown &&
     gMorphCleanPropPayManaOuterRun.pending == .none &&
     gMorphCleanPropPayManaOuterRun.priority == p2 &&
     !(gMorphCleanPropPayManaOuterRun.object! morphCleanId).status.faceDown &&
     gMorphPropPrefixSelfRun.pending == .none &&
     gMorphPropPrefixSelfRun.priority == p2 &&
     gMorphPropPrefixOtherWorkRun.pending == .none &&
     gMorphPropPrefixOtherWorkRun.priority == p2 &&
     (gMorphPropPrefixOtherWorkRun.player p0).life == (g4.player p0).life + 1 &&
     gMorphPropOtherFaceUpThenRecvRun.pending == .none &&
     gMorphPropOtherFaceUpThenRecvRun.priority == p2) &&
  mustHold "1.replay" (replayOk #[gMorphCleanPropPayManaRun]) &&
  mustHold "1.replay" (replayOk #[gMorphCleanPropPayManaOuterRun]) &&
  mustHold "1.replay" (replayOk #[gMorphPropPrefixSelfRun]) &&
  mustHold "1.replay" (replayOk #[gMorphPropPrefixOtherWorkRun]) &&
  mustHold "1.replay" (replayOk #[gMorphPropOtherFaceUpThenRecvRun])

#guard
  -- (c) departed morph defers while `.chooseReplacement` is open and reverses once cleared/resolved.
  let gMorphGoneNoRep :=
    (gMorphCleanProp.move morphCleanId (.graveyard p1) none (verb := some .destroy) (cause := some testCause)).1
  let gMorphGoneNoRepNoCkpt := gMorphGoneNoRep.clearProposalScope
  let gMorphGoneNoRepRun :=
    (gMorphGoneNoRep.pushTask (.work (.finishProposedSpellCosts .finalize true))).runUntilIdleOrPrompt 0
  let gMorphGoneNoRepNoGrantRun :=
    (gMorphGoneNoRep.pushTask (.work (.finishProposedSpellCosts .finalize false))).runUntilIdleOrPrompt 0
  let gMorphGoneOpenRep := gMorphGoneNoRep.change (.pending (.chooseReplacement p0 #[ridA, ridB]))
  let gMorphGoneOpenRepNoCkpt := gMorphGoneOpenRep.clearProposalScope
  let gMorphGoneOpenRepRun :=
    gMorphGoneOpenRep.stepWorkStep (.finishProposedSpellCosts .finalize true)
  let gMorphGoneOpenRepNoCkptRun :=
    gMorphGoneOpenRepNoCkpt.stepWorkStep (.finishProposedSpellCosts .finalize true)
  let gMorphGoneQueued :=
    gMorphGoneOpenRep.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishProposedSpellCosts .finalize true))
    ]
  let gMorphGoneResolved := mustApply gMorphGoneQueued p0 (.chooseReplacement ridA)
  mustHold "1b" (mustHold "1b_departedMorphUnderOpenReplacement"
      (gMorphGoneOpenRepRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
       gMorphGoneOpenRepRun.proposedSpell.isSome &&
       gMorphGoneOpenRepNoCkptRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
       gMorphGoneOpenRepNoCkptRun.proposedSpell.isSome &&
       gMorphGoneNoRepRun.proposedSpell.isNone &&
       !gMorphGoneNoRepRun.hasProposalScope &&
       gMorphGoneNoRepRun.pending == .none &&
       gMorphGoneNoRepRun.priority == p1 &&
       gMorphGoneNoRepNoGrantRun.proposedSpell.isNone &&
       gMorphGoneNoRepNoGrantRun.pending == .none &&
       gMorphGoneNoRepNoGrantRun.priority == p1 &&
       !(gMorphGoneNoRepNoCkpt.finishProposedSpellCosts .finalize true).isOk &&
       gMorphGoneResolved.proposedSpell.isNone &&
       !gMorphGoneResolved.hasProposalScope &&
       gMorphGoneResolved.pending == .none &&
       gMorphGoneResolved.priority == p1)) &&
  mustHold "1.replay" (replayOk #[gMorphGoneNoRepRun]) &&
  mustHold "1.replay" (replayOk #[gMorphGoneNoRepNoGrantRun]) &&
  mustHold "1.replay" (replayOk #[gMorphGoneOpenRepRun]) &&
  mustHold "1.replay" (replayOk #[gMorphGoneOpenRepNoCkptRun]) &&
  mustHold "1.replay" (replayOk #[gMorphGoneResolved])

#guard
  -- Early stages / unpayable sacrifice also defer immediately under open `.chooseReplacement`
  -- and reverse cleanly once no `.chooseReplacement` is open:
  let morphSacOpenProp : ProposedSpell := { morphCleanProp with needsSacrificeOther := true }
  let gMorphSacNoRep :=
    gMorphClean.changes #[.pushProposalScope p1 .turnFaceUp, .proposedSpell (some morphSacOpenProp)]
  let gMorphSacNoRepRun :=
    (gMorphSacNoRep.pushTask (.work (.finishProposedSpellCosts .teamwork true))).runUntilIdleOrPrompt 0
  let gMorphSacOpenRep :=
    gMorphSacNoRep.change (.pending (.chooseReplacement p0 #[ridA, ridB]))
  let gMorphSacOpenRepTeamRun :=
    gMorphSacOpenRep.stepWorkStep (.finishProposedSpellCosts .teamwork true)
  let gMorphSacOpenRepBeholdRun :=
    gMorphSacOpenRep.stepWorkStep (.finishProposedSpellCosts .behold true)
  let gMorphSacOpenRepSneakRun :=
    gMorphSacOpenRep.stepWorkStep (.finishProposedSpellCosts .sneak true)
  let gMorphSacOpenRepFinRun :=
    gMorphSacOpenRep.stepWorkStep (.finishProposedSpellCosts .finalize true)
  mustHold "1b" (mustHold "1b_earlyStagesDeferUnderOpenReplacement"
      (gMorphSacOpenRepTeamRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
       gMorphSacOpenRepTeamRun.proposedSpell.isSome &&
       gMorphSacOpenRepBeholdRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
       gMorphSacOpenRepBeholdRun.proposedSpell.isSome &&
       gMorphSacOpenRepSneakRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
       gMorphSacOpenRepSneakRun.proposedSpell.isSome &&
       gMorphSacOpenRepFinRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
       gMorphSacOpenRepFinRun.proposedSpell.isSome &&
       gMorphSacNoRepRun.proposedSpell.isNone &&
       !gMorphSacNoRepRun.hasProposalScope &&
       gMorphSacNoRepRun.pending == .none &&
       gMorphSacNoRepRun.priority == p1)) &&
  mustHold "1.replay" (replayOk #[gMorphSacNoRepRun]) &&
  mustHold "1.replay" (replayOk #[gMorphSacOpenRepTeamRun]) &&
  mustHold "1.replay" (replayOk #[gMorphSacOpenRepBeholdRun]) &&
  mustHold "1.replay" (replayOk #[gMorphSacOpenRepSneakRun]) &&
  mustHold "1.replay" (replayOk #[gMorphSacOpenRepFinRun])

end Part19G1


end Phase53Item1EventAlignment

section Phase53Item2EventAlignment

namespace Part19G2

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩
private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def copy1Def : CardDef := { bear with name := "P53i2 CopyOne" }
private def copy2Def : CardDef := { bear with name := "P53i2 CopyTwo" }
private def embDef : CardDef := { name := "P53i2 Emb", types := #[.enchantment] }
private def relicDef : CardDef := { name := "P53i2 Relic", types := #[.artifact] }
private def exCardDef : CardDef := {
  name := "P53i2 ExiledSpell", manaCost := ManaCost.ofGeneric 1,
  types := #[.instant], spellAbility := some { effect := Effect.gainLife 1 }
}

#guard
  -- 2a(i)-(ii). Deduplicated deferred `.playFromExile` logs & outer leave-game deferral:
  let gPfe0 := insertObject (addPermanent g4 relicDef p0 p0) exCardDef p0 .exile
  let pfeRelicId := (gPfe0.permanentsOf p0)[0]!.id
  let pfeCardId := (gPfe0.objects.filter (·.zone == .exile)).back!.id
  let gPfe1 :=
    (gPfe0.createEffect (.permission (some p0) (.playFromExile pfeCardId { player := p0 }) (.whileSourceOnBattlefield pfeRelicId))
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile pfeCardId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let pfePreLogs := gPfe1.log.size
  let (gPfe2, _) := gPfe1.move pfeRelicId .exile none (cause := some testCause)
  let gPfe3 := gPfe2.expireEffectsByDuration (fun _ d => d == .untilEndOfTurn) (some testCause)
  let gPfe4 := gPfe3.flushPendingPfeCheck
  let pfeLogCount :=
    (gPfe4.log.extract pfePreLogs gPfe4.log.size).filter
      (·.endsWith "can no longer be played from exile") |>.size
  let gLeavePfe0 :=
    insertObject (addPermanent (addPermanent g4 relicDef p1 p1) relicDef p1 p1) exCardDef p0 .exile
  let lpRelic1 := (gLeavePfe0.permanentsOf p1)[0]!.id
  let lpRelic2 := (gLeavePfe0.permanentsOf p1)[1]!.id
  let lpCardId := (gLeavePfe0.objects.filter (·.zone == .exile)).back!.id
  let gLeavePfe1 :=
    (gLeavePfe0.createEffect (.permission (some p0) (.playFromExile lpCardId { player := p0 }) (.whileSourceOnBattlefield lpRelic1))
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile lpCardId { player := p0 }) (.whileSourceOnBattlefield lpRelic2))
      (cause := some testCause)
  let lpPreLogs := gLeavePfe1.log.size
  let gLeavePfeAfter := mustApply gLeavePfe1 p1 .concede
  let lpLogCount :=
    (gLeavePfeAfter.log.extract lpPreLogs gLeavePfeAfter.log.size).filter
      (·.endsWith "can no longer be played from exile") |>.size
  mustHold "2a_dedupPlayFromExileLog" (pfeLogCount == 1 && gPfe4.pendingPfeCheck.isEmpty) &&
  mustHold "2a_outerLeaveGamePlayFromExileSingleLog" (lpLogCount == 1) &&
  mustHold "2.replay" (replayOk #[gPfe4, gLeavePfeAfter])

#guard
  -- 2a(iii)-(iv). `.whileInZone` command emblem control reversion + stacked & sibling emblem copy-log collapsing:
  let gWiz0 :=
    insertObject
      (addPermanent (addPermanent (addPermanent g4 relicDef p0 p0) bear p1 p1) bear p2 p2)
      embDef p0 .command (some p0)
  let wizAncId := (gWiz0.permanentsOf p0)[0]!.id
  let wizCtrlId := (gWiz0.permanentsOf p1)[0]!.id
  let wizCopyId := (gWiz0.permanentsOf p2)[0]!.id
  let wizEmbId := (gWiz0.objects.filter (·.zone == .command)).back!.id
  let gWiz1 :=
    ((((gWiz0.createEffect (.gameRule (.commandEmblem wizEmbId) (.whileInZone wizAncId .battlefield))
        (cause := some testCause)).createEffect
      (.layered (.objects #[wizCtrlId]) (.control p0) (.whileInZone wizEmbId .command))
        (cause := some testCause)).createEffect
      (.layered (.objects #[wizCopyId]) (.copy copy1Def) (.whileInZone wizEmbId .command))
        (cause := some testCause)).createEffect
      (.layered (.objects #[wizCopyId]) (.copy copy2Def) (.whileInZone wizAncId .battlefield))
        (cause := some testCause))
  let wizPreLogs := gWiz1.log.size
  let (gWizAfter, _) := gWiz1.move wizAncId .exile none (cause := some testCause)
  let wizCopyEndLogs :=
    (gWizAfter.log.extract wizPreLogs gWizAfter.log.size).filter
      (fun s => mentions s "is no longer a copy of")
  let gSib0 :=
    insertObject (insertObject (addPermanent g4 bear p0 p0) embDef p1 .command (some p1))
      embDef p1 .command (some p1)
  let sibTgtId := (gSib0.permanentsOf p0)[0]!.id
  let sibCmds := gSib0.objects.filter (·.zone == .command)
  let sibE1 := sibCmds[0]!.id
  let sibE2 := sibCmds[1]!.id
  let gSib1 :=
    ((((gSib0.createEffect (.gameRule (.commandEmblem sibE1) (.untilNextTurnOf p0)) (cause := some testCause)).createEffect
      (.gameRule (.commandEmblem sibE2) (.untilNextTurnOf p0)) (cause := some testCause)).createEffect
      (.layered (.objects #[sibTgtId]) (.copy copy1Def) (.whileInZone sibE1 .command)) (cause := some testCause)).createEffect
      (.layered (.objects #[sibTgtId]) (.copy copy2Def) (.whileInZone sibE2 .command)) (cause := some testCause))
  let sibPreLogs := gSib1.log.size
  let gSibAfter := gSib1.beginTurn
  let sibCopyEndLogs :=
    (gSibAfter.log.extract sibPreLogs gSibAfter.log.size).filter
      (fun s => mentions s "is no longer a copy of")
  mustHold "2a_whileInZoneEmblemControlRevertsAndCopyCollapses"
    ((gWizAfter.findObject? wizEmbId).isNone &&
     gWizAfter.controllerOf (gWizAfter.object! wizCtrlId) == some p1 &&
     wizCopyEndLogs.size == 1 &&
     mentions wizCopyEndLogs[0]! copy2Def.name) &&
  mustHold "2a_siblingEmblemsCollapseCopyLogs"
    (sibCopyEndLogs.size == 1 && mentions sibCopyEndLogs[0]! copy2Def.name) &&
  mustHold "2.replay" (replayOk #[gWizAfter, gSibAfter])

#guard
  -- 2a(v) & 2b(i)-(ii). Scoped `.copy` logs, non-bf `cmdInitSeeds`, and CR 702.26h orphaned indirect attachment phasing:
  let gScoped0 := addPermanent (addPermanent g4 bear p0 p0) hero p0 p0
  let gScoped1 :=
    gScoped0.createEffect
      (.layered (.creaturesControlledBy p0) (.copy copy1Def) .untilEndOfTurn)
      (cause := some testCause)
  let scopedPreLogs := gScoped1.log.size
  let gScopedAfter := gScoped1.expireEffectsByDuration (fun _ d => d == .untilEndOfTurn) (some testCause)
  let scopedCopyEndLogs :=
    (gScopedAfter.log.extract scopedPreLogs gScopedAfter.log.size).filter
      (fun s => mentions s "is no longer a copy of")
  let gNonBfSeed0 := insertObject (insertObject g4 exCardDef p0 .exile) embDef p0 .command (some p0)
  let nbExId := (gNonBfSeed0.objects.filter (·.zone == .exile)).back!.id
  let nbEmbId := (gNonBfSeed0.objects.filter (·.zone == .command)).back!.id
  let gNonBfSeed1 :=
    gNonBfSeed0.createEffect (.gameRule (.commandEmblem nbEmbId) (.whileInZone nbExId .exile))
      (cause := some testCause)
  let nbCoDeps := gNonBfSeed1.coDepartingIds #[nbExId]
  let bladeDef : CardDef := { name := "P53i2 Blade", types := #[.artifact], subtypes := #[.equipment] }
  let gOrph0 := addPermanent (addPermanent g4 bear p1 p1) bladeDef p0 p0
  let orphHostId := (gOrph0.permanentsOf p1)[0]!.id
  let orphBladeId := (gOrph0.permanentsOf p0)[0]!.id
  let gOrph1 := gOrph0.attachSourceTo (gOrph0.object! orphBladeId) (gOrph0.object! orphHostId) (cause := some testCause)
  let gOrph2 := gOrph1.phaseOut (gOrph1.object! orphHostId) (cause := some testCause)
  let gOrph3 := mustApply gOrph2 p1 .concede
  let gOrph4 := gOrph3.phaseInControlled p0
  mustHold "2a_scopedCopyExpireLogsBothCreatures" (scopedCopyEndLogs.size == 2) &&
  mustHold "2b_nonBfCmdInitSeedsInCoDeparting" (nbCoDeps.contains nbEmbId) &&
  mustHold "2b_orphanedIndirectAttachmentPhasesIn"
    ((gOrph4.findObject? orphBladeId).any (!·.status.phasedOut)) &&
  mustHold "2.replay" (replayOk #[gScopedAfter, gNonBfSeed1, gOrph4])

end Part19G2

end Phase53Item2EventAlignment

section Phase53Item3EventAlignment

namespace Part19G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g2 := miniAfterDraw

private def gBlkPh0 := addPermanent (addPermanent g2 bear p0 p0) bear p1 p1

private def atkId := (gBlkPh0.permanentsOf p0)[0]!.id

#guard
  -- 3a(i). Phased-out blocked attacker LKI combat-window check:
  let blkId := (gBlkPh0.permanentsOf p1)[0]!.id
  let gBlkPh1 := mustApply (gBlkPh0.beginStep .declareAttackers) p0 (.declareAttackers #[atkId] none #[] #[])
  let gBlkPh2 := mustApply gBlkPh1.advanceStep p1 (.declareBlockers #[(blkId, atkId)])
  let gBlkPhOut := gBlkPh2.phaseOut (gBlkPh2.object! atkId) (cause := some testCause)
  let atkEnv : EvalEnv := { controller := p0, sourceId := some atkId }
  let evalBlockedOk :=
    EvalExpr.evalCondition gBlkPhOut atkEnv (.exists (.filter .this (.combatRole .blocked))) &&
    !EvalExpr.evalCondition gBlkPhOut atkEnv (.exists (.filter .this (.combatRole .unblocked)))
  let coreBlockedOk :=
    gBlkPhOut.evalTriggerCond p0 (some (gBlkPhOut.object! atkId)) none
      (.exists (.filter .this (.combatRole .blocked))) &&
    !gBlkPhOut.evalTriggerCond p0 (some (gBlkPhOut.object! atkId)) none
      (.exists (.filter .this (.combatRole .unblocked)))
  mustHold "3a_lkiCombatWindowBlockedPhasedOut" (evalBlockedOk && coreBlockedOk) &&
  mustHold "3.replay" (replayOk #[gBlkPhOut])

#guard
  -- 3a(ii)-(v). `Phasing.phaseOut` pre-host indirect attachment snapshots (CR 702.26g),
  --             `isAncestrySourceId`, `tokenBatchProbe`, and `lkiEventObjectAsGameObject`:
  let eqHostDef : CardDef := {
    bear with
    name := "P53i3 EqHost"
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .attachedTo .this }
        (.grantKeywords #[Keyword.indestructible])
    ]
  }
  let plainEquipDef : CardDef := {
    name := "P53i3 PlainSword", types := #[.artifact], subtypes := #[.equipment]
    activatedAbilities := #[Catalog.equipAbility (ManaCost.ofGeneric 1)]
  }
  let gInd0 := addPermanent (addPermanent g2 eqHostDef p0 p0) plainEquipDef p0 p0
  let indHostId := (gInd0.permanentsOf p0).find? (·.name == eqHostDef.name) |>.get!.id
  let indEqId := (gInd0.permanentsOf p0).find? (·.name == plainEquipDef.name) |>.get!.id
  let gInd1 := gInd0.attachSourceTo (gInd0.object! indEqId) (gInd0.object! indHostId) (cause := some testCause)
  let gIndPhOut := gInd1.phaseOut (gInd1.object! indHostId) (cause := some testCause)
  let indEqSnap? := GameEvent.lastKnownBefore? gIndPhOut.events indEqId
  let indEqLki := indEqSnap?.map Game.lkiEventObjectAsGameObject
  let coreCoPhasedEqOk :=
    gIndPhOut.evalTriggerCond p0 (some (gIndPhOut.object! indHostId)) none
      (.exists (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .attachedTo .this])))
  let coreEquipKwLkiOk :=
    indEqLki.any fun lki =>
      gIndPhOut.evalTriggerCond p0 (some lki) none (.exists (.filter .this (.hasKeyword (.param .equip))))
  let (gDepSrc, _) := gInd1.move indEqId (.graveyard p0) none (cause := some testCause)
  let depEqObj := gInd1.object! indEqId
  let corePreDepFallbackOk :=
    gDepSrc.evalTriggerCond p0 (some depEqObj) none
      (.exists (.filter .this (.hasKeyword (.simple .indestructible))))
  let poaDef : CardDef := {
    name := "P53i3 PoA", types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.fixedOne (.colored .green))]
    triggeredAbilities := #[TriggeredAbility.onManaSpentCastCommanderTypeScry]
  }
  let gPoa0 := addPermanent g2 poaDef p0 p0
  let poaId := (gPoa0.permanentsOf p0)[0]!.id
  let gPoaStripped :=
    gPoa0.createEffect (.layered (.objects #[poaId]) (.abilities {} .all) .indefinite) (cause := some testCause)
  let gPoaPhOut := gPoaStripped.phaseOut (gPoaStripped.object! poaId) (cause := some testCause)
  let probeTok := g2.tokenBatchProbe p0 bear
  let redLkiSnap : EventObject := {
    id := some ⟨9991⟩, name := "P53i3 RedLki", owner := p0, controller := some p0,
    zone := .battlefield, types := #[.creature], colors := ColorSet.ofList [.red],
    power := some 3, toughness := some 3
  }
  let redLkiObj := Game.lkiEventObjectAsGameObject redLkiSnap
  mustHold "3a_phaseOutPreHostIndirectAttachmentSnap"
    (indEqSnap?.any (fun s => s.keywords.contains Keyword.indestructible) &&
     coreCoPhasedEqOk && coreEquipKwLkiOk && corePreDepFallbackOk) &&
  mustHold "3a_ancestrySourceIdLkiNotPrinted" (!gPoaPhOut.isAncestrySourceId poaId) &&
  mustHold "3a_tokenBatchProbeSentinel" (probeTok.id == noSourceSentinelId) &&
  mustHold "3a_lkiSnapshotFlagSet" redLkiObj.isLkiSnapshot &&
  mustHold "3.replay" (replayOk #[gIndPhOut, gDepSrc, gPoaPhOut])

#guard
  -- 3b(i). `{X}{X}` & synthetic stack-LKI mana value:
  let xxSpellDef : CardDef := {
    name := "P53i3 XXFireball"
    manaCost := ⟨#[.x, .x, .colored .red]⟩
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let noXSpellDef : CardDef := {
    name := "P53i3 NoXSpell"
    manaCost := ⟨#[.generic 1, .colored .red]⟩
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gXx0 :=
    (insertObject (emptyHand g2 p0) xxSpellDef p0 (.hand p0)).addMana p0 (.colored .red) 1
      |>.addMana p0 .colorless 6
  let gXxCast :=
    mustApply (mustApply (mustApply gXx0 p0 (.cast (gXx0.player p0).hand.back!)) p0 (.chooseX 3)) p0 .pay
  let xxId := gXxCast.stack.back!.objectId
  let gXx1 := insertObject gXxCast noXSpellDef p0 .stack
  let noXId := (gXx1.objects.filter (·.name == noXSpellDef.name))[0]!.id
  let gXx1 := gXx1.record (GameEvent.rules gXx1.turnNumber
    (.cast (.announced noXId #[] (some 3) #[])) testCause)
  let xxObj := gXx1.object! xxId
  let noXObj := gXx1.object! noXId
  let staticXxMvOk :=
    gXx1.evalTriggerCond p0 (some xxObj) none (.exists (.filter .this (.stat .manaValue .eq (.const 7)))) &&
    gXx1.evalTriggerCond p0 (some noXObj) none (.exists (.filter .this (.stat .manaValue .eq (.const 2))))
  let synthStackLki := Game.lkiEventObjectAsGameObject {
    id := some xxId, name := xxSpellDef.name, owner := p0, controller := some p0,
    zone := .stack, types := #[.sorcery], manaValue := 5, chosenX := none
  }
  mustHold "3b_xxAndSyntheticStackManaValue"
    (gXx1.objectManaValue xxObj == 7 &&
     gXx1.objectManaValue noXObj == 2 &&
     staticXxMvOk &&
     gXx1.objectManaValue synthStackLki == 5) &&
  mustHold "3.replay" (replayOk #[gXx1])

#guard
  -- 3b(ii)-(iv). Non-re-expanded changeling LKI, DFC no double-swap, and public Layer-6/7 `isLkiSnapshot` guards:
  let changelingNonCreatureLki : EventObject := {
    id := some ⟨9992⟩, name := "P53i3 NonCreatureChangeling", owner := p0, controller := some p0,
    zone := .battlefield, types := #[.artifact], subtypes := #[.food],
    keywords := #[Keyword.changeling]
  }
  let changelingLkiObj := Game.lkiEventObjectAsGameObject changelingNonCreatureLki
  let evalL4NoExpand := !(g2.hasSubtype changelingLkiObj .elf) && g2.hasSubtype changelingLkiObj .food
  let viewNoExpand :=
    !EvalExpr.evalObjectPred g2 { controller := p0 } (.lki changelingNonCreatureLki) (.hasSubtype (.literal .elf)) &&
    EvalExpr.evalObjectPred g2 { controller := p0 } (.lki changelingNonCreatureLki) (.hasSubtype (.literal .food))
  let backFaceDef : CardDef := {
    creature "P53i3 BackFace" ManaCost.empty #[.wolf] 4 4 with
    activatedAbilities := #[Catalog.equipAbility (ManaCost.ofGeneric 1)]
  }
  let frontDfcDef : CardDef := {
    creature "P53i3 FrontFace" (ManaCost.ofGeneric 2) #[.human] 2 2 with
    otherFace := some backFaceDef
  }
  let swappedBack : CardDef := { backFaceDef with otherFace := some frontDfcDef }
  let dfcSnap : EventObject := {
    id := some ⟨9993⟩, name := backFaceDef.name, owner := p0, controller := some p0,
    zone := .battlefield, types := #[.creature], subtypes := #[.wolf],
    power := some 4, toughness := some 4, transformed := true,
    printed := some swappedBack,
    retainsPrintedAbilities := some false
  }
  let dfcLkiObj := Game.lkiEventObjectAsGameObject dfcSnap
  let pumpBearSnap : EventObject := {
    id := some atkId, name := bear.name, owner := p0, controller := some p0,
    zone := .battlefield, types := #[.creature], subtypes := #[.bear],
    power := some 2, toughness := some 2
  }
  let pumpBearLki := Game.lkiEventObjectAsGameObject pumpBearSnap
  let gWithLiveBuffs :=
    ((g2.createEffect (.layered (.objects #[atkId]) (.ptModify 5 5) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.layered (.objects #[atkId]) (.ptSet 9 9) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.cantBeBlockedUntilEot atkId) (cause := some testCause)
  mustHold "3b_changelingLkiNoReExpansion" (evalL4NoExpand && viewNoExpand) &&
  mustHold "3b_lkiDfcNoDoubleSwapAndRetainsFalse"
    (dfcLkiObj.printed.name == backFaceDef.name &&
     dfcLkiObj.printed.activatedAbilities.isEmpty) &&
  mustHold "3b_publicLayer67LkiGuards"
    (gWithLiveBuffs.pumpOf pumpBearLki == (0, 0) &&
     gWithLiveBuffs.setBasePT pumpBearLki == none &&
     !gWithLiveBuffs.hasCantBeBlocked pumpBearLki &&
     (gWithLiveBuffs.evalLayer6 pumpBearLki).kw.isEmpty) &&
  mustHold "3.replay" (replayOk #[gWithLiveBuffs])

end Part19G3


end Phase53Item3EventAlignment

section Phase53Item4EventAlignment

namespace Part19G4

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def gBase := emptyHand miniAfterDraw p0

private def manaEnchDef : CardDef := {
  name := "P53i4 ManaEnch", types := #[.enchantment]
  activatedAbilities := #[ActivatedAbility.manaAbility (.fixedOne .colorless)]
}

#guard
  -- 4a(v). `LandsAndMana.hasUsableNonPlainManaAbility` `.tapObjects` & Crew coupling:
  let tapEnchManaArtDef : CardDef := {
    name := "P53i4 TapEnchFilter", types := #[.artifact]
    activatedAbilities := #[{
      cost := {
        items := #[
          .mana (ManaCost.ofGeneric 1),
          .tapObjects (.exact 1) (.all #[.hasType .enchantment, .tapped false, .controlledBy .you])
        ]
      }
      effect := { body := .player (.addMana .you { spec := .fixedOne (.colored .red) }) }
    }]
  }
  let gTapObj1 := addPermanent (addPermanent gBase tapEnchManaArtDef p0 p0) manaEnchDef p0 p0
  let gTapObj2 := addPermanent gTapObj1 manaEnchDef p0 p0
  let manaDorkDef : CardDef := {
    creature "P53i4 Dork" ManaCost.empty #[.elf] 2 2 with
    activatedAbilities := #[ActivatedAbility.manaAbility (.fixedOne (.colored .green))]
  }
  let crewManaVehDef : CardDef := {
    name := "P53i4 CrewFilter", types := #[.artifact], subtypes := #[.vehicle]
    activatedAbilities := #[{
      cost := {
        items := #[
          .mana (ManaCost.ofGeneric 1),
          .tapObjects (.totalPowerAtLeast (.const 2))
            (.all #[.hasType .creature, .tapped false, .controlledBy .you])
        ]
      }
      effect := { body := .player (.addMana .you { spec := .fixedOne (.colored .red) }) }
    }]
  }
  let gCrew1 := addPermanent (addPermanent gBase crewManaVehDef p0 p0) manaDorkDef p0 p0
  let gCrew2 := addPermanent gCrew1 forest p0 p0
  mustHold "4a_nonPlainTapObjectsCoupling"
    (!gTapObj1.hasUsableNonPlainManaAbility p0 && gTapObj2.hasUsableNonPlainManaAbility p0) &&
  mustHold "4a_nonPlainCrewCoupling"
    (!gCrew1.hasUsableNonPlainManaAbility p0 && gCrew2.hasUsableNonPlainManaAbility p0) &&
  mustHold "4.replay" (replayOk #[gTapObj1, gTapObj2, gCrew1, gCrew2])

#guard
  -- 4b(i)-(ii). Sneak-to-hand discard parity & `timingAllowsCast` Layer-3 text-changed self-flash:
  let sneakChoiceDiscDef : CardDef := {
    bear with
    name := "P53i4 SneakChoiceDisc"
    manaCost := ManaCost.ofGeneric 3
    spellAbility := some {
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)]
    }
    keywords := #[.sneak CostSpec.empty]
  }
  let gSnkOwn :=
    let g := insertObject (addPermanent gBase bear p0 p0) sneakChoiceDiscDef p0 (.hand p0)
    let atkId := (g.permanentsOf p0)[0]!.id
    let g := mustApply (g.beginStep .declareAttackers) p0 (.declareAttackers #[atkId] none #[] #[])
    mustApply g.advanceStep p1 (.declareBlockers #[])
  let snkOwnAtkId := (gSnkOwn.permanentsOf p0)[0]!.id
  let snkChoiceCardId := (gSnkOwn.player p0).hand[0]!
  let gSnkChoicePrompt := mustApply gSnkOwn p0 (.castWithSneak snkChoiceCardId snkOwnAtkId)
  let snkChoiceProp := gSnkChoicePrompt.proposedSpell.get!
  let gSnkChoiceMana := mustApply gSnkChoicePrompt p0 (.chooseAdditionalCost false)
  let snkTapPreserves := gSnkChoiceMana.tapPreservesPostManaCosts p0 gSnkChoiceMana.proposedSpell.get! #[]
  let gSnkChoiceDisc := mustApply gSnkChoiceMana p0 .pay
  let selfFlashSwampDef : CardDef := {
    creature "P53i4 SwampFlash" ManaCost.zero #[.beast] 2 2 with
    staticAbilities := #[
      .ruleModifying (some (.exists (.inZones { zones := #[.battlefield], owner := .ofPlayer .you } (.hasSubtype (.literal .swamp)))))
        (.play (.castAsThoughFlash .you .anyObject true none))
    ]
  }
  let gFlash0 :=
    ((insertObject (addPermanent gBase forest p0 p0) selfFlashSwampDef p0 (.hand p0)).record
      (GameEvent.turnBegan 2 p1)).change (.priority p0)
  let flashCardId := (gFlash0.player p0).hand[0]!
  let canFlashBefore := gFlash0.canCastFrontFace p0 (gFlash0.object! flashCardId)
  let gFlashTextChanged :=
    gFlash0.createEffect
      (.layered (.objects #[flashCardId]) (.text (.replaceCreatureType .swamp .forest)) .untilEndOfTurn)
      (cause := some testCause)
  let canFlashAfter := gFlashTextChanged.canCastFrontFace p0 (gFlashTextChanged.object! flashCardId)
  mustHold "4b_sneakToHandDiscardParity"
    (!gSnkChoicePrompt.additionalCostChoosesGeneric p0 snkChoiceProp &&
     snkTapPreserves &&
     gSnkChoiceDisc.pending == .resolutionChoice p0 (.payProposalCost snkChoiceProp.spellId .discardCard)) &&
  mustHold "4b_timingAllowsCastLayer3SelfFlash"
    (!canFlashBefore && canFlashAfter) &&
  mustHold "4.replay"
    (replayOk #[gSnkChoicePrompt, gSnkChoiceMana, gSnkChoiceDisc, gFlashTextChanged])

#guard
  -- 4b(iii)-(iv). `.behold` self-exclusion & `Agent` `.tapObjects` exclusion in `Agent.choose`:
  let beholdDragonSpellDef : CardDef := {
    creature "P53i4 BeholdDragon" ManaCost.zero #[.dragon] 3 3 with
    spellAbility := some {
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.beholdOrPayGeneric .dragon 2)]
    }
  }
  let gBehold1 := insertObject gBase beholdDragonSpellDef p0 (.hand p0)
  let bhId1 := (gBehold1.player p0).hand[0]!
  let gBehold2 := insertObject gBehold1 beholdDragonSpellDef p0 (.hand p0)
  let bhId2 := (gBehold2.player p0).hand[0]!
  let tapEnchActDef : CardDef := {
    name := "P53i4 TapEnchAct", types := #[.artifact]
    activatedAbilities := #[{
      cost := {
        items := #[
          .mana (ManaCost.ofGeneric 1),
          .tapObjects (.exact 1) (.all #[.hasType .enchantment, .tapped false, .controlledBy .you])
        ]
      }
      effect := Effect.gainLife 2
    }]
  }
  let gAgTap1 := addPermanent (addPermanent gBase tapEnchActDef p0 p0) manaEnchDef p0 p0
  let agArt1Id := (gAgTap1.permanentsOf p0).find? (·.name == tapEnchActDef.name) |>.get!.id
  let gAgTap2 := addPermanent gAgTap1 manaEnchDef p0 p0
  let agArt2Id := (gAgTap2.permanentsOf p0).find? (·.name == tapEnchActDef.name) |>.get!.id
  let isActivateArt (act : Option Action) (artId : ObjectId) : Bool :=
    match act with
    | some (.activate oid _) => oid == artId
    | _ => false
  mustHold "4b_beholdSelfExclusion"
    (!gBehold1.canPayAnnouncedAdditional p0 (gBehold1.object! bhId1) ManaPool.empty &&
     !gBehold1.canPayAnnouncedAdditionalFromSources p0 (gBehold1.object! bhId1) &&
     gBehold2.canPayAnnouncedAdditional p0 (gBehold2.object! bhId2) ManaPool.empty &&
     gBehold2.canPayAnnouncedAdditionalFromSources p0 (gBehold2.object! bhId2)) &&
  mustHold "4b_agentTapObjectsExclusion"
    (!isActivateArt (Agent.choose gAgTap1 p0) agArt1Id &&
     isActivateArt (Agent.choose gAgTap2 p0) agArt2Id) &&
  mustHold "4.replay" (replayOk #[gBehold1, gBehold2, gAgTap1, gAgTap2])

end Part19G4

end Phase53Item4EventAlignment

end Mtg.Engine.EventTests.Shard1

-- Merged from Part20.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

section Phase54Item1EventAlignment

namespace Part20G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def zeroInstDef : CardDef := {
  name := "P54i1 ZeroInst"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some { effect := Effect.gainLife 1 }
}

private def ridA : ReplacementId := { kind := .replaceDraw, player := some p0 }

private def ridB : ReplacementId := { kind := .replaceDraw, player := some p1 }

-- 1a(iii). Resolution-cast reversal, orphaned proposal unwind, and stale priority-owner re-validation:
private def gResRev0 :=
  (insertObject (emptyHand g4 p0) zeroInstDef p0 (.hand p0)).changes #[
    .priority p2,
    .pushContinuationFrame {},
    .pushProposalScope p0 (.spell false)
  ]

private def resSpellId := (gResRev0.player p0).hand[0]!

private def resOrig := gResRev0.object! resSpellId

private def _sharedTuple39 := gResRev0.move resSpellId .stack (some p0) (verb := some .cast) (actor := some p0)
private def gResRev1 := _sharedTuple39.1
private def resStackId := _sharedTuple39.2

private def resProp : ProposedSpell := {
  caster := p0
  spellId := resStackId
  original := resOrig
  originalSnapshot := gResRev0.snapshot resOrig
  cost := ManaCost.empty
  resolutionCast := true
  needsDiscardCard := true
}

private def gResRev2 := gResRev1.change (.proposedSpell (some resProp))

#guard
  -- 1a(i). `.finishPostCast` with `grantPriority == false`:
  --        (a) Idle `.work (.finishPostCast p1 false)` does not invent priority on its own, so
  --            `finishAndGrantPriority p2` inserts `.driver (.receivePriority p2 .full)` + `.driver .finishResolution`
  --            and grants priority to `p2` once (and under `.chooseReplacement`, `receivePriority p2` queues `some p2`);
  --        (b) When `pendingMayCastFromExile` opens a prompt on `.chooseReplacement`, `receivePriority p2` and
  --            `finishAndGrantPriority p2` preserve `queuedPriorityRecipient? == some p2` across opening the exile prompt.
  let gPcIdle0 :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishPostCast p1 false))
    ]
  let gPcIdleRun := gPcIdle0.finishAndGrantPriority p2
  let gPcIdleRecv :=
    (gPcIdle0.change (.pending (.chooseReplacement p0 #[ridA, ridB]))).receivePriority p2
  let gEx0 := insertObject g4 zeroInstDef p0 .exile
  let exCardId := (gEx0.objects.filter (·.zone == .exile)).back!.id
  let gPcPromptRep :=
    gEx0.changes #[
      .pushContinuationFrame {},
      .pendingMayCastFromExile (some (p0, #[exCardId], 1)),
      .pushTask (.work (.finishPostCast p0 false)),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gPcPromptRecv := gPcPromptRep.receivePriority p2
  let gPcPromptRecvRun := (gPcPromptRecv.change (.pending .none)).runUntilIdleOrPrompt 0
  let gPcPromptFinish := gPcPromptRep.finishAndGrantPriority p2
  let gPcPromptFinishRun := (gPcPromptFinish.change (.pending .none)).runUntilIdleOrPrompt 0
  mustHold "1a" (mustHold "1a_finishPostCastNoGrantDelegates"
      (!gPcIdle0.hasControlOwner &&
       gPcIdleRun.pending == .none &&
       gPcIdleRun.priority == p2 &&
       gPcIdleRun.tasks.isEmpty &&
       gPcIdleRecv.queuedPriorityRecipient? == some p2 &&
       gPcIdleRecv.tasks == #[.driver (.receivePriority p2 .full), .work (.finishPostCast p1 false)] &&
       gPcPromptRecv.queuedPriorityRecipient? == some p2 &&
       gPcPromptRecvRun.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
       gPcPromptRecvRun.queuedPriorityRecipient? == some p2 &&
       gPcPromptFinish.queuedPriorityRecipient? == some p2 &&
       gPcPromptFinishRun.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
       gPcPromptFinishRun.queuedPriorityRecipient? == some p2)) &&
  mustHold "1.replay"
    (replayOk #[gPcIdleRun]) &&
  mustHold "1.replay"
    (replayOk #[gPcIdleRecv]) &&
  mustHold "1.replay"
    (replayOk #[gPcPromptRecv]) &&
  mustHold "1.replay"
    (replayOk #[gPcPromptRecvRun]) &&
  mustHold "1.replay"
    (replayOk #[gPcPromptFinish]) &&
  mustHold "1.replay"
    (replayOk #[gPcPromptFinishRun])

#guard
  -- 1a(ii). `finishAndGrantPriority` post-drain prompt priority preservation & prompt-opening work/driver frames:
  let gDiscPrompt0 :=
    (insertObject g4 zeroInstDef p0 (.hand p0)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishPostStep (.beginDiscardCardsStep #[p0])))
    ]
  let gDiscPromptRun := gDiscPrompt0.finishAndGrantPriority p2
  let gRecruitPrompt0 :=
    (insertObject g4 zeroInstDef p0 (.hand p0)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishBeginRecruit p0))
    ]
  let gRecruitPromptRun := gRecruitPrompt0.finishAndGrantPriority p2
  let gInfl0 := addPermanent (insertObject g4 bear p0 (.library p0)) bear p0 p0
  let inflSrcId := (gInfl0.permanentsOf p0)[0]!.id
  let gInflPrompt :=
    gInfl0.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishPostStep (.logInfluenceThenScryTwo inflSrcId 0))),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gInflPromptRun :=
    (gInflPrompt.change (.pending .none)).finishAndGrantPriority p2
  let gShuf0 := insertObject g4 bear p0 (.library p0)
  let gShufPrompt :=
    gShuf0.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.shuffleThen p0 (.gainLife p0 1))),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gShufPromptRecv := gShufPrompt.receivePriority p2
  let gShufPromptRun := (gShufPrompt.change (.pending .none)).finishAndGrantPriority p2
  let gRestorePromptRep :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.restorePending (.chooseTargets p0))),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gRestorePromptRecv := gRestorePromptRep.receivePriority p2
  let gRestorePromptRun := (gRestorePromptRep.change (.pending .none)).finishAndGrantPriority p2
  let gFcPromptImplicit :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.concedeTail { savedPending := some (.chooseTargets p0) })),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gFcPromptRun := (gFcPromptImplicit.change (.pending .none)).runUntilIdleOrPrompt 0
  mustHold "1a" (mustHold "1a_finishAndGrantPostDrainPromptAndQueuedPriority"
      ((match gDiscPromptRun.pending with
        | .resolutionChoice q (.chooseObjects { action := .discardChain #[] false 0 "", .. }) => q == p0
        | _ => false) &&
       gDiscPromptRun.queuedPriorityRecipient? == some p2 &&
       (match gRecruitPromptRun.pending with
        | .resolutionChoice q (.chooseObjects { action := .discardChain #[] true 0 "", .. }) => q == p0
        | _ => false) &&
       gRecruitPromptRun.queuedPriorityRecipient? == some p2 &&
       gInflPromptRun.pending == .scry p0 2 &&
       gInflPromptRun.queuedPriorityRecipient? == some p2 &&
       gShufPromptRecv.queuedPriorityRecipient? == some p2 &&
       gShufPromptRun.pending == .resolveRandom (.shuffleLibrary p0) &&
       gShufPromptRun.queuedPriorityRecipient? == some p2 &&
       gRestorePromptRecv.queuedPriorityRecipient? == some p2 &&
       gRestorePromptRun.pending == .chooseTargets p0 &&
       gRestorePromptRun.queuedPriorityRecipient? == some p2 &&
       gFcPromptRun.pending == .chooseTargets p0)) &&
  mustHold "1.replay"
    (replayOk #[gDiscPromptRun]) &&
  mustHold "1.replay"
    (replayOk #[gRecruitPromptRun]) &&
  mustHold "1.replay"
    (replayOk #[gInflPromptRun]) &&
  mustHold "1.replay"
    (replayOk #[gShufPromptRecv]) &&
  mustHold "1.replay"
    (replayOk #[gShufPromptRun]) &&
  mustHold "1.replay"
    (replayOk #[gRestorePromptRecv]) &&
  mustHold "1.replay"
    (replayOk #[gRestorePromptRun]) &&
  mustHold "1.replay"
    (replayOk #[gFcPromptRun])

#guard
  let gResRev2Run :=
    (gResRev2.pushTask (.work (.finishProposedSpellCosts .finalize true))).runUntilIdleOrPrompt 0
  let gResRev2OuterRun :=
    ((gResRev2.change (.insertTask 0 (.driver (.receivePriority p2 .full)))).pushTask
      (.work (.finishProposedSpellCosts .finalize true))).runUntilIdleOrPrompt 0
  -- Orphaned proposal (spell exiled) inside `finishResolutionChoice` reverses to checkpoint and grants enclosing priority:
  let (gResOrphan, _) := gResRev2.move resStackId .exile none (cause := some testCause)
  let gResOrphanRun := gResOrphan.finishResolutionChoice
  let gResOrphanOuterRun :=
    (gResOrphan.change (.insertTask 0 (.driver (.receivePriority p2 .full)))).finishResolutionChoice
  -- Stale queued priority recipient: outer has `.driver (.receivePriority p1 .full)`, while `.sbaFixpoint` kills `p1`;
  -- `stepReceivePriority` re-validates `p1` -> living next player `p2`!
  let gStaleExp0 :=
    (g4.loseLife p1 20 (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p1 .full)),
      .pushTask (.driver .finishResolution),
      .pushTask (.sbaFixpoint {})
    ]
  let gStaleExpRun := gStaleExp0.runUntilIdleOrPrompt 0
  mustHold "1a" (mustHold "1a_resCastReversalAndStaleExplicitGrant"
      (gResRev2Run.pending == .none &&
       gResRev2Run.proposedSpell.isNone &&
       !gResRev2Run.hasProposalScope &&
       gResRev2Run.priority == p0 &&
       gResRev2OuterRun.pending == .none &&
       gResRev2OuterRun.proposedSpell.isNone &&
       !gResRev2OuterRun.hasProposalScope &&
       gResRev2OuterRun.priority == p2 &&
       gResOrphanRun.pending == .none &&
       gResOrphanRun.proposedSpell.isNone &&
       !gResOrphanRun.hasProposalScope &&
       gResOrphanRun.priority == p0 &&
       gResOrphanOuterRun.pending == .none &&
       gResOrphanOuterRun.proposedSpell.isNone &&
       !gResOrphanOuterRun.hasProposalScope &&
       gResOrphanOuterRun.priority == p2 &&
       (gStaleExpRun.player p1).leftTheGame &&
       gStaleExpRun.pending == .none &&
       gStaleExpRun.priority == p2 &&
       gStaleExpRun.tasks.isEmpty)) &&
  mustHold "1.replay"
    (replayOk #[gResRev2Run]) &&
  mustHold "1.replay"
    (replayOk #[gResRev2OuterRun]) &&
  mustHold "1.replay"
    (replayOk #[gResOrphanRun]) &&
  mustHold "1.replay"
    (replayOk #[gResOrphanOuterRun]) &&
  mustHold "1.replay"
    (replayOk #[gStaleExpRun])

#guard
  let legBearDef : CardDef := { bear with name := "P54i1 LegBear", supertypes := #[.legendary] }
  -- 1a(iv). `finishPostLoyaltyActivated` outer-task ordering & `noSourceSentinelId`:
  let loyGainWork : WorkStep := .gainLife p0 3 (some testCause)
  let gLoyOuter0 :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work loyGainWork),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gLoyOuter1 :=
    gLoyOuter0.finishPostLoyaltyActivated p0 "P54i1 PW" none none none none none
  let gLoyOuterNoOwner0 :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.work loyGainWork),
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gLoyOuterNoOwner1 :=
    gLoyOuterNoOwner0.finishPostLoyaltyActivated p0 "P54i1 PW" none none none none none
  -- Verify `finishPostLoyaltyActivated` with `abilityId := none` & `sourceId := none` does NOT leak `g.nextObjectId`:
  let gLoyNoSrc0 := addPermanent g4 bear p0 p0
  let preNextObjId := gLoyNoSrc0.nextObjectId
  let gLoyNoSrc1 :=
    gLoyNoSrc0.finishPostLoyaltyActivated p0 "P54i1 PW" none none none none none
  let noNextObjLeak :=
    !(gLoyNoSrc1.events.extract gLoyNoSrc0.events.size gLoyNoSrc1.events.size).any fun ev =>
      match ev.change with
      | .rules (.cast (.abilityActivated abId _ _ _)) => abId == ⟨preNextObjId⟩
      | _ => false
  -- 1b(i). `.finishProposedSpellCosts` pre-`.finalize` Sneak `linkedExile` legendary -> `.chooseLegend`
  --        and proposal reversal aborting trailing in-proposal `.gainLife`:
  let gSnkLeg0 :=
    let g := addPermanent (addPermanent (insertObject (emptyHand g4 p0) zeroInstDef p0 (.hand p0)) bear p0 p0) legBearDef p0 p0
    let atkId := (g.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
    let g := insertObject g legBearDef p0 .exile
    let exLegId := (g.objects.filter (·.zone == .exile)).back!.id
    let g := g.changeObject atkId (.linkedExile #[exLegId])
    let g := mustApply (g.beginStep .declareAttackers) p0 (.declareAttackers #[atkId] none #[] #[])
    let g := mustApply g.advanceStep p1 (.declareBlockers #[])
    let spId := (g.player p0).hand.back!
    let orig := g.object! spId
    let g := g.pushProposalScope p0 (.spell true)
    let (g, stId) := g.move spId .stack (some p0) (verb := some .cast) (actor := some p0)
    g.change (.proposedSpell (some {
      caster := p0, spellId := stId, original := orig, originalSnapshot := g.snapshot orig,
      cost := ManaCost.empty, sneakAttacker := some atkId
    }))
  let gSnkLegRun :=
    match gSnkLeg0.finishProposedSpellCosts .sneak true with
    | .ok g => g
    | .error e => panic! s!"gSnkLegRun failed: {e}"
  -- Reversal unwinds `.proposalScope`, discarding trailing in-proposal `.gainLife p0 5` and granting `p0` priority:
  let gHadOuterRev0 :=
    let g := (insertObject (emptyHand g4 p0) zeroInstDef p0 (.hand p0)).pushProposalScope p0 (.spell true)
    let spId := (g.player p0).hand[0]!
    let orig := g.object! spId
    let (g, stId) := g.move spId .stack (some p0) (verb := some .cast) (actor := some p0)
    g.change (.proposedSpell (some {
      caster := p0, spellId := stId, original := orig, originalSnapshot := g.snapshot orig,
      cost := ManaCost.empty, needsDiscardCard := true
    }))
  let gHadOuterRevRun :=
    (gHadOuterRev0.changes #[
      .pushTask (.work (.gainLife p0 5 (some testCause))),
      .pushTask (.work (.finishProposedSpellCosts .finalize true))
    ]).runUntilIdleOrPrompt 0
  mustHold "1a" (mustHold "1a_loyaltyOuterOrderingAndSentinel"
      (gLoyOuter1.tasks == gLoyOuter0.tasks &&
       gLoyOuterNoOwner1.tasks == #[.driver (.receivePriority p0 .full), .work loyGainWork] &&
       noNextObjLeak)) &&
  mustHold "1.replay"
    (replayOk #[gLoyOuter1]) &&
  mustHold "1.replay"
    (replayOk #[gLoyOuterNoOwner1]) &&
  mustHold "1.replay"
    (replayOk #[gLoyNoSrc1]) &&
  mustHold "1b" (mustHold "1b_finishProposedSpellCostsSneakAndProposalUnwind"
      ((match gSnkLegRun.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
       gSnkLegRun.proposedSpell.isNone &&
       !gSnkLegRun.hasProposalScope &&
       gSnkLegRun.queuedPriorityRecipient? == some p0 &&
       gHadOuterRevRun.pending == .none &&
       gHadOuterRevRun.proposedSpell.isNone &&
       !gHadOuterRevRun.hasProposalScope &&
       gHadOuterRevRun.priority == p0 &&
       (gHadOuterRevRun.player p0).life == (g4.player p0).life)) &&
  mustHold "1.replay"
    (replayOk #[gSnkLegRun]) &&
  mustHold "1.replay"
    (replayOk #[gHadOuterRevRun])

#guard
  -- 1b(ii). `WorkStep.restorePending` on valid/stale `.chooseReplacement` & opened live prompt blocking lower frames:
  let gRestRepRun :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.restorePending (.chooseReplacement p0 #[ridA, ridB])))
    ]).runUntilIdleOrPrompt 0
  let staleRid : ReplacementId := { kind := .replaceDraw, object := some ⟨999999⟩ }
  let gRestRepStaleRun :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.restorePending (.chooseReplacement p0 #[staleRid])))
    ]).runUntilIdleOrPrompt 0
  let gSeqLivePromptRun :=
    (g4.changes #[
      .pushTask (.driver (.receivePriority p3 .full)),
      .pushTask (.work (.restorePending (.chooseTargets p0)))
    ]).runUntilIdleOrPrompt 0
  mustHold "1b" (mustHold "1b_restorePendingPoppedAndOpenedPending"
      (gRestRepRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
       gRestRepRun.queuedPriorityRecipient? == some p2 &&
       gRestRepStaleRun.pending == .none &&
       gRestRepStaleRun.priority == p2 &&
       gSeqLivePromptRun.pending == .chooseTargets p0 &&
       gSeqLivePromptRun.queuedPriorityRecipient? == some p3 &&
       gSeqLivePromptRun.priority != p3)) &&
  mustHold "1.replay"
    (replayOk #[gRestRepRun]) &&
  mustHold "1.replay"
    (replayOk #[gRestRepStaleRun]) &&
  mustHold "1.replay"
    (replayOk #[gSeqLivePromptRun])

#guard
  -- 1b(iii). `.sbaFixpoint`, pure post-log leaf, and `.gainLife` preserving lower `.driver (.receivePriority ...)`:
  let gDrainLethal0 := g4.loseLife p0 20 (cause := some testCause)
  let gDrainLeaveRun :=
    (gDrainLethal0.changes #[
      .pushTask (.driver (.receivePriority p0 .full)),
      .pushTask (.sbaFixpoint { departed := #[p0] })
    ]).runUntilIdleOrPrompt 0
  let gDrainLogPfeRun :=
    (g4.changes #[
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.finishPostStep (.logCreatedTokensSummary p0 0)))
    ]).runUntilIdleOrPrompt 0
  let gDrainGainRun :=
    (g4.changes #[
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.gainLife p0 3 (some testCause)))
    ]).runUntilIdleOrPrompt 0
  mustHold "1b" (mustHold "1b_sbaAndWorkLeavesPreservePriorityDriver"
      ((gDrainLeaveRun.player p0).leftTheGame &&
       gDrainLeaveRun.pending == .none &&
       gDrainLeaveRun.priority == p1 &&
       gDrainLogPfeRun.pending == .none &&
       gDrainLogPfeRun.priority == p2 &&
       gDrainGainRun.pending == .none &&
       gDrainGainRun.priority == p2 &&
       (gDrainGainRun.player p0).life == (g4.player p0).life + 3)) &&
  mustHold "1.replay"
    (replayOk #[gDrainLeaveRun]) &&
  mustHold "1.replay"
    (replayOk #[gDrainLogPfeRun]) &&
  mustHold "1.replay"
    (replayOk #[gDrainGainRun])

#guard
  -- 1b(iv). `ConcedeTailState` `midResolutionOrBatch := true` and `savedPriority := none` (ambient priority):
  let gCplMidRun :=
    g4.runConcedeTail { remaining := #[p1], midResolutionOrBatch := true, savedPriority := some p2 }
  let gFcImplicitP2Run := (g4.change (.priority p2)).runConcedeTail {}
  let gFcImplicitP3Run := (g4.change (.priority p3)).runConcedeTail {}
  mustHold "1b" (mustHold "1b_concedeTailMidAndAmbientPriority"
      ((gCplMidRun.player p1).leftTheGame &&
       gCplMidRun.pending == .none &&
       gCplMidRun.priority == p2 &&
       gFcImplicitP2Run.pending == .none &&
       gFcImplicitP2Run.priority == p2 &&
       gFcImplicitP3Run.pending == .none &&
       gFcImplicitP3Run.priority == p3)) &&
  mustHold "1.replay"
    (replayOk #[gCplMidRun]) &&
  mustHold "1.replay"
    (replayOk #[gFcImplicitP2Run]) &&
  mustHold "1.replay"
    (replayOk #[gFcImplicitP3Run])

#guard
  -- 1b(v). `.finishBecomeCast`, `.driver .afterWard`, and `.finishActivateManaAbilityPostSac`:
  let gBcOpenRep :=
    gResRev2.change (.pending (.chooseReplacement p0 #[ridA, ridB]))
  let gBcOpenRun := gBcOpenRep.stepWorkStep (.finishBecomeCast p0 resStackId true)
  let gWardWithPropRun := (gResRev2.pushTask (.driver .afterWard)).runUntilIdleOrPrompt 0
  let gWardWithOuterRun :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.driver .afterWard)
    ]).runUntilIdleOrPrompt 0
  let gManaStep0 := addPermanent g4 forest p0 p0
  let mForestId := (gManaStep0.permanentsOf p0)[0]!.id
  let mForestSnap := gManaStep0.snapshot (gManaStep0.object! mForestId)
  let wsManaIdle : WorkStep :=
    .finishActivateManaAbilityPostSac p0 mForestId "Forest" mForestSnap #[.colored .green] false none none 0 false .none
  let wsManaInPrompt : WorkStep :=
    .finishActivateManaAbilityPostSac p0 mForestId "Forest" mForestSnap #[.colored .green] false none none 0 false (.activateManaAbilities p0)
  let gManaIdleRun :=
    ((gManaStep0.change (.priority p1)).pushTask (.work wsManaIdle)).runUntilIdleOrPrompt 0
  let gManaInPromptNoPropRun :=
    ((gManaStep0.change (.priority p1)).pushTask (.work wsManaInPrompt)).runUntilIdleOrPrompt 0
  let gManaPropStep0 := addPermanent gResRev2 forest p0 p0
  let mPropForestId := (gManaPropStep0.permanentsOf p0)[0]!.id
  let mPropForestSnap := gManaPropStep0.snapshot (gManaPropStep0.object! mPropForestId)
  let wsManaInPromptProp : WorkStep :=
    .finishActivateManaAbilityPostSac p0 mPropForestId "Forest" mPropForestSnap #[.colored .green] false none none 0 false (.activateManaAbilities p0)
  let gManaInPromptPropRun :=
    (gManaPropStep0.pushTask (.work wsManaInPromptProp)).runUntilIdleOrPrompt 0
  let gManaSeqRun :=
    (gManaStep0.changes #[
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work wsManaIdle)
    ]).runUntilIdleOrPrompt 0
  mustHold "1b" (mustHold "1b_becomeCastWardAndManaAbilityRuntime"
      (gBcOpenRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
       gBcOpenRun.proposedSpell.isSome &&
       gBcOpenRun.tasks.back? == some (.work (.finishBecomeCast p0 resStackId true)) &&
       gWardWithPropRun.proposedSpell.isSome &&
       gWardWithPropRun.hasProposalScope &&
       gWardWithPropRun.queuedPriorityRecipient?.isNone &&
       gWardWithOuterRun.pending == .none &&
       gWardWithOuterRun.priority == p2 &&
       gWardWithOuterRun.tasks.isEmpty &&
       gManaIdleRun.pending == .none &&
       gManaIdleRun.priority == p0 &&
       (gManaIdleRun.player p0).manaPool.green == 1 &&
       gManaInPromptNoPropRun.priority == p1 &&
       gManaInPromptNoPropRun.queuedPriorityRecipient?.isNone &&
       (gManaInPromptNoPropRun.player p0).manaPool.green == 1 &&
       gManaInPromptPropRun.pending == .activateManaAbilities p0 &&
       (gManaInPromptPropRun.player p0).manaPool.green == 1 &&
       gManaSeqRun.pending == .none &&
       gManaSeqRun.priority == p2 &&
       (gManaSeqRun.player p0).manaPool.green == 1)) &&
  mustHold "1.replay"
    (replayOk #[gBcOpenRun]) &&
  mustHold "1.replay"
    (replayOk #[gWardWithPropRun]) &&
  mustHold "1.replay"
    (replayOk #[gWardWithOuterRun]) &&
  mustHold "1.replay"
    (replayOk #[gManaIdleRun]) &&
  mustHold "1.replay"
    (replayOk #[gManaInPromptNoPropRun]) &&
  mustHold "1.replay"
    (replayOk #[gManaInPromptPropRun]) &&
  mustHold "1.replay"
    (replayOk #[gManaSeqRun])

end Part20G1


end Phase54Item1EventAlignment

section Phase54Item2EventAlignment

namespace Part20G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def relicDef : CardDef := { name := "P54i2 Relic", types := #[.artifact] }

#guard
  let exCardDef : CardDef := {
    name := "P54i2 TwinSpell", manaCost := ManaCost.ofGeneric 1,
    types := #[.instant], spellAbility := some { effect := Effect.gainLife 1 }
  }
  let nullCastExDef : CardDef := {
    relicDef with
    name := "P54i2 NullCastRelic"
    staticAbilities := #[.castExiledWithSevenInGraveyard]
  }
  -- 2a(i). Same-name distinct-`ObjectId` `.playFromExile` expiry logs (synchronous & deferred):
  let gTwin0 := insertObject (insertObject g4 exCardDef p0 .exile) exCardDef p0 .exile
  let twinIds := (gTwin0.objects.filter (fun o => o.zone == .exile && o.name == exCardDef.name)).map (·.id)
  let twinId1 := twinIds[0]!
  let twinId2 := twinIds[1]!
  let gTwin1 :=
    (gTwin0.createEffect (.permission (some p0) (.playFromExile twinId1 { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile twinId2 { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let twinPreLogs := gTwin1.log.size
  let gTwinExp := gTwin1.expireEffectsByDuration (fun _ d => d == .untilEndOfTurn) (some testCause)
  let twinLogs1 :=
    (gTwinExp.log.extract twinPreLogs gTwinExp.log.size).filter (·.endsWith "can no longer be played from exile")
  -- Calling `flushPendingPfeCheck` again must NOT emit duplicates:
  let gTwinExp2 := gTwinExp.flushPendingPfeCheck
  let twinLogs2 :=
    (gTwinExp2.log.extract twinPreLogs gTwinExp2.log.size).filter (·.endsWith "can no longer be played from exile")
  -- 2a(ii). `runEndControlExileLoop` outer `.playFromExile` pass:
  --         `p0` has 7 cards in graveyard and controls two permanents (`pfeRelic`, `nullRelic`) both exiled in one
  --         `runEndControlExileLoop` (`pfeRelic` first, `nullRelic` second); `exCard` is exiled by `nullRelic` AND
  --         has `.playFromExile` while `pfeRelic` is on battlefield -> single outer pass logs expiry once both leave!
  let gLoopBase :=
    Id.run do
      let mut g := insertObject (addPermanent (addPermanent g4 relicDef p0 p0) nullCastExDef p0 p0) exCardDef p0 .exile
      for _ in [0:7] do
        g := insertObject g bear p0 (.graveyard p0)
      return g
  let loopRelicId := (gLoopBase.permanentsOf p0).find? (·.name == relicDef.name) |>.get!.id
  let loopNullId := (gLoopBase.permanentsOf p0).find? (·.name == nullCastExDef.name) |>.get!.id
  let loopExId := (gLoopBase.objects.filter (fun o => o.zone == .exile && o.name == exCardDef.name)).back!.id
  let gLoop1 :=
    (gLoopBase.changeObject loopExId (.exiledBy (some loopNullId))).createEffect
      (.permission (some p0) (.playFromExile loopExId { player := p0 }) (.whileSourceOnBattlefield loopRelicId))
      (cause := some testCause)
  let loopPreLogs := gLoop1.log.size
  let gLoopAfter :=
    gLoop1.runEndControlExileLoop
      #[(loopRelicId, relicDef.name, some p0), (loopNullId, nullCastExDef.name, some p0)] (some testCause)
  let loopPfeLogs :=
    (gLoopAfter.log.extract loopPreLogs gLoopAfter.log.size).filter (·.endsWith "can no longer be played from exile")
  -- 2a(iii). Simultaneous multi-player `leavePlayersWhoLostCore` `.playFromExile` deferral:
  --          `p1` owns `pfeRelic`, `p2` owns `nullRelic`; BOTH lose simultaneously (`leavePlayersWhoLostCore`);
  --          single outer `.playFromExile` pass logs expiry of `exCard` even though `p1` left first while `p2`'s `nullRelic` was still live!
  let gMultiBase :=
    Id.run do
      let mut g := insertObject (addPermanent (addPermanent g4 relicDef p1 p1) nullCastExDef p2 p2) exCardDef p0 .exile
      for _ in [0:7] do
        g := insertObject g bear p0 (.graveyard p0)
      return g
  let mpRelicId := (gMultiBase.permanentsOf p1)[0]!.id
  let mpNullId := (gMultiBase.permanentsOf p2)[0]!.id
  let mpExId := (gMultiBase.objects.filter (fun o => o.zone == .exile && o.name == exCardDef.name)).back!.id
  let gMulti1 :=
    (((gMultiBase.changeObject mpExId (.exiledBy (some mpNullId))).createEffect
        (.permission (some p0) (.playFromExile mpExId { player := p0 }) (.whileSourceOnBattlefield mpRelicId))
        (cause := some testCause)).loseLife p1 20 (cause := some testCause)).loseLife p2 20 (cause := some testCause)
  let mpPreLogs := gMulti1.log.size
  let gMultiAfter := gMulti1.checkSBA
  let mpPfeLogs :=
    (gMultiAfter.log.extract mpPreLogs gMultiAfter.log.size).filter (·.endsWith "can no longer be played from exile")
  let item2aOk :=
    mustHold "2a_sameNameDistinctIdPlayFromExile"
      (twinLogs1.size == 2 && twinLogs2.size == 2) &&
    mustHold "2a_runEndControlExileLoopOuterPlayFromExile"
      (loopPfeLogs.size == 1 && (gLoopAfter.followMovedToZone? loopRelicId (· == .exile)).isSome &&
       (gLoopAfter.followMovedToZone? loopNullId (· == .exile)).isSome) &&
    mustHold "2a_multiPlayerLeaveGamePlayFromExileDeferral"
      (mpPfeLogs.size == 1 && (gMultiAfter.player p1).leftTheGame && (gMultiAfter.player p2).leftTheGame)
  mustHold "2a" item2aOk &&
  mustHold "2.replay"
    (replayOk #[gTwinExp2]) &&
  mustHold "2.replay"
    (replayOk #[gLoopAfter]) &&
  mustHold "2.replay"
    (replayOk #[gMultiAfter])

#guard
  let copy1Def : CardDef := { bear with name := "P54i2 CopyOne" }
  let copy2Def : CardDef := { bear with name := "P54i2 CopyTwo" }
  let embDef : CardDef := { name := "P54i2 Emb", types := #[.enchantment] }
  -- 2b(i). Simultaneous direct + emblem `.copy` collapse (`Turns.expireEffectsByDuration`) AND
  --        `.whileInZone` + `.whileSourceOnBattlefield` `.copy` & `.control` collapse (`Movement.move`):
  let gDirEmb0 := insertObject (addPermanent g4 bear p0 p0) embDef p1 .command (some p1)
  let deTgtId := (gDirEmb0.permanentsOf p0)[0]!.id
  let deEmbId := (gDirEmb0.objects.filter (·.zone == .command)).back!.id
  let gDirEmb1 :=
    (((gDirEmb0.createEffect (.gameRule (.commandEmblem deEmbId) .untilEndOfTurn) (cause := some testCause)).createEffect
        (.layered (.objects #[deTgtId]) (.copy copy1Def) (.whileInZone deEmbId .command)) (cause := some testCause)).createEffect
        (.layered (.objects #[deTgtId]) (.copy copy2Def) .untilEndOfTurn) (cause := some testCause))
  let dePreLogs := gDirEmb1.log.size
  let gDirEmbAfter := gDirEmb1.expireEffectsByDuration (fun _ d => d == .untilEndOfTurn) (some testCause)
  let deCopyLogs :=
    (gDirEmbAfter.log.extract dePreLogs gDirEmbAfter.log.size).filter (fun s => mentions s "is no longer a copy of")
  let gWws0 := addPermanent (addPermanent (addPermanent g4 relicDef p0 p0) bear p1 p1) bear p2 p2
  let wwsAncId := (gWws0.permanentsOf p0)[0]!.id
  let wwsCtrlId := (gWws0.permanentsOf p1)[0]!.id
  let wwsCopyId := (gWws0.permanentsOf p2)[0]!.id
  let gWws1 :=
    ((((gWws0.createEffect (.layered (.objects #[wwsCtrlId]) (.control p0) (.whileInZone wwsAncId .battlefield)) (cause := some testCause)).createEffect
        (.layered (.objects #[wwsCtrlId]) (.control p0) (.whileSourceOnBattlefield wwsAncId)) (cause := some testCause)).createEffect
        (.layered (.objects #[wwsCopyId]) (.copy copy1Def) (.whileInZone wwsAncId .battlefield)) (cause := some testCause)).createEffect
        (.layered (.objects #[wwsCopyId]) (.copy copy2Def) (.whileSourceOnBattlefield wwsAncId)) (cause := some testCause))
  let wwsPreLogs := gWws1.log.size
  let (gWwsAfter, _) := gWws1.move wwsAncId .exile none (cause := some testCause)
  let wwsCopyLogs :=
    (gWwsAfter.log.extract wwsPreLogs gWwsAfter.log.size).filter (fun s => mentions s "is no longer a copy of")
  let wwsCtrlLogs :=
    (gWwsAfter.log.extract wwsPreLogs gWwsAfter.log.size).filter (fun s => mentions s "returns to")
  -- 2b(ii). `Core.restoreCopiesWhere` inactive-copy guard:
  --         `.whileSourceHasCounter srcId .charge` copy effect whose source has 0 charge counters is ALREADY inactive;
  --         expiring it must emit ZERO `"is no longer a copy of"` logs!
  let gInact0 := addPermanent (addPermanent g4 relicDef p0 p0) bear p1 p1
  let inactSrcId := (gInact0.permanentsOf p0)[0]!.id
  let inactTgtId := (gInact0.permanentsOf p1)[0]!.id
  let gInact1 :=
    gInact0.createEffect
      (.layered (.objects #[inactTgtId]) (.copy copy1Def) (.whileSourceHasCounter inactSrcId .charge))
      (cause := some testCause)
  let inactPreLogs := gInact1.log.size
  let gInactAfter := gInact1.restoreCopiesWhere (fun _ _ _ _ => true) (some testCause)
  let inactCopyLogs :=
    (gInactAfter.log.extract inactPreLogs gInactAfter.log.size).filter (fun s => mentions s "is no longer a copy of")
  -- 2b(iii). Multi-target `.control` return logs (`restoreControlUntilSourceLeaves`, `expireWhileSourceEffects`)
  --          AND direct `reconcileControl := true` `.control`-only CR 800.4c exile:
  let gMultiCtrl0 := addPermanent (addPermanent (addPermanent g4 relicDef p0 p0) bear p1 p1) hero p2 p2
  let mcSrcId := (gMultiCtrl0.permanentsOf p0)[0]!.id
  let mcB1 := (gMultiCtrl0.permanentsOf p1)[0]!.id
  let mcB2 := (gMultiCtrl0.permanentsOf p2)[0]!.id
  let gMultiCtrl1 :=
    gMultiCtrl0.createEffect
      (.layered (.objects #[mcB1, mcB2]) (.control p0) (.whileSourceOnBattlefield mcSrcId))
      (cause := some testCause)
  let mcPreLogs := gMultiCtrl1.log.size
  let gMultiCtrlAfter := gMultiCtrl1.restoreControlUntilSourceLeaves mcSrcId (some testCause)
  let mcCtrlLogs :=
    (gMultiCtrlAfter.log.extract mcPreLogs gMultiCtrlAfter.log.size).filter (fun s => mentions s "returns to")
  -- Direct `reconcileControl := true` CR 800.4c exile: `p2` owns a bear that entered under `p1`'s control
  -- (`defaultController := some p1`), stolen by `p0` via `.whileSourceOnBattlefield`;
  -- `p1` concedes (`p2` is still alive so the bear stays on battlefield under `p0`'s control);
  -- then `expireWhileSourceEffects c8SrcId (reconcileControl := true)` expires `p0`'s control effect,
  -- leaving `controllerOf == none`, so CR 800.4c exiles the bear!
  let g800c0 := addPermanent (addPermanent g4 relicDef p0 p0) bear p2 p1
  let c8SrcId := (g800c0.permanentsOf p0)[0]!.id
  let c8BearId := (g800c0.permanentsOf p1)[0]!.id
  let g800c1 :=
    g800c0.createEffect
      (.layered (.objects #[c8BearId]) (.control p0) (.whileSourceOnBattlefield c8SrcId))
      (cause := some testCause)
  let g800c2 := mustApply g800c1 p1 .concede
  let g800c3 := g800c2.expireWhileSourceEffects c8SrcId (some testCause) (reconcileControl := true)
  let item2bOk :=
    mustHold "2b_directPlusEmblemCopyCollapse"
      (deCopyLogs.size == 1 && deCopyLogs.any (fun s => mentions s copy2Def.name) &&
       !deCopyLogs.any (fun s => mentions s copy1Def.name)) &&
    mustHold "2b_whileInZonePlusWhileSourceCollapse"
      (wwsCopyLogs.size == 1 && wwsCopyLogs.any (fun s => mentions s copy2Def.name) &&
       !wwsCopyLogs.any (fun s => mentions s copy1Def.name) &&
       wwsCtrlLogs.size == 1) &&
    mustHold "2b_restoreCopiesWhereInactiveGuard"
      (inactCopyLogs.isEmpty) &&
    mustHold "2b_multiTargetControlAndDirect8004cReconcile"
      (mcCtrlLogs.size == 2 &&
       (g800c2.findObject? c8BearId).any (·.zone == .battlefield) &&
       (g800c3.followMovedToZone? c8BearId (· == .exile)).isSome)
  mustHold "2b" item2bOk &&
  mustHold "2.replay"
    (replayOk #[gDirEmbAfter]) &&
  mustHold "2.replay"
    (replayOk #[gWwsAfter]) &&
  mustHold "2.replay"
    (replayOk #[gInactAfter]) &&
  mustHold "2.replay"
    (replayOk #[gMultiCtrlAfter]) &&
  mustHold "2.replay"
    (replayOk #[g800c3])

end Part20G2


end Phase54Item2EventAlignment

section Phase54Item3EventAlignment

namespace Part20G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

-- 3a(ii). `hasProtChosenStatic` / `Core.protectedFrom` Layer-6 scope & ability-removal parity:
private def protGrantDef : CardDef := {
  name := "P54i3 ProtGrant"
  types := #[.enchantment]
  staticAbilities := #[
    .continuous none
      { zones := { zones := #[.battlefield], owner := .ofPlayer .you }, pred := .hasType .creature }
      (.grantKeywords #[.protection .chosenCardType])
  ]
}

private def artNonCreatDef : CardDef := { name := "P54i3 Cog", types := #[.artifact] }

private def protWatchDef : CardDef := {
  name := "P54i3 ProtWatch", types := #[.enchantment]
  triggeredAbilities := #[
    TriggeredAbility.mkTrigger
      (.zoneChange (.hasKeyword (.param .protection))
        (.inZones { zones := #[.battlefield], owner := .any })
        (.inZones { zones := #[.graveyard], owner := .any }))
      (Effect.gainLife 1)
  ]
}

-- Chosen `chosenCardType := some .instant`: now `protBear` HAS protection, `protCog` (noncreature!) STILL does NOT!
private def _sharedTuple21 := g3.allocObject protGrantDef p0 .battlefield (some p0) { chosenCardType := some .instant }
private def gProtChosen0 := _sharedTuple21.1

private def gProtChosen :=
  addPermanent
    (addPermanent
      (addPermanent
        (addPermanent gProtChosen0 protWatchDef p0 p0)
        bear p0 p0)
      artNonCreatDef p0 p0)
    shock p1 p1

private def protBearId := (gProtChosen.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

#guard
  -- 3a(i). `Core.hasActiveCopy` (and sibling `copy*`) `isLkiSnapshot` guard:
  let gCopy0 := addPermanent g3 bear p0 p0
  let cpBearId := (gCopy0.permanentsOf p0)[0]!.id
  let preCopySnap := gCopy0.snapshot (gCopy0.object! cpBearId)
  let preCopyLki := Game.lkiEventObjectAsGameObject preCopySnap
  let gCopyLive :=
    gCopy0.createEffect (.layered (.objects #[cpBearId]) (.copy hero) .untilEndOfTurn) (cause := some testCause)
  let liveObj := gCopyLive.object! cpBearId
  let lkiResnap := gCopyLive.snapshot preCopyLki
  -- Unchosen `protGrantDef` (`chosenCardType == none`):
  let gProtUnchosen :=
    addPermanent (addPermanent (addPermanent (addPermanent g3 protGrantDef p0 p0) bear p0 p0) artNonCreatDef p0 p0)
      shock p1 p1
  let protBear0 := (gProtUnchosen.permanentsOf p0).find? (·.name == bear.name) |>.get!
  let protCog0 := (gProtUnchosen.permanentsOf p0).find? (·.name == artNonCreatDef.name) |>.get!
  let shockSrc0 := (gProtUnchosen.permanentsOf p1)[0]!
  let protUnchosenBear := gProtUnchosen.protectedFrom protBear0 shockSrc0
  let protUnchosenBearKw :=
    EvalExpr.evalObjectPred gProtUnchosen { controller := p0 } (.live protBear0) (.hasKeyword (.param .protection))
  let protCogKw :=
    EvalExpr.evalObjectPred gProtUnchosen { controller := p0 } (.live protCog0) (.hasKeyword (.param .protection))
  let protCogId := (gProtChosen.permanentsOf p0).find? (·.name == artNonCreatDef.name) |>.get!.id
  let shockSrc := (gProtChosen.permanentsOf p1)[0]!
  let protBearHas := gProtChosen.protectedFrom (gProtChosen.object! protBearId) shockSrc
  let protBearKw :=
    EvalExpr.evalObjectPred gProtChosen { controller := p0 } (.live (gProtChosen.object! protBearId)) (.hasKeyword (.param .protection))
  let protCogHas := gProtChosen.protectedFrom (gProtChosen.object! protCogId) shockSrc
  let protCogChosenKw :=
    EvalExpr.evalObjectPred gProtChosen { controller := p0 } (.live (gProtChosen.object! protCogId)) (.hasKeyword (.param .protection))
  -- Strip abilities from `protBear` at Layer 6 (Humility): `protectedFrom` & `.hasKeyword (.param .protection)` BOTH become FALSE!
  let gProtStripped :=
    gProtChosen.createEffect (.layered (.objects #[protBearId]) (.abilities {} .all) .indefinite)
      (cause := some testCause)
  let protBearStripped := gProtStripped.protectedFrom (gProtStripped.object! protBearId) shockSrc
  let protBearStrippedKw :=
    EvalExpr.evalObjectPred gProtStripped { controller := p0 } (.live (gProtStripped.object! protBearId)) (.hasKeyword (.param .protection))
  -- 3a(iii). Authoritative `EventObject.attackingAlone` on `ceasedToExist`:
  --          `p0` attacks with TWO creatures (`hasteBear`, `hero`); `hasteBear` is owned by `p1` (stolen by `p0`)
  --          so when `p1` concedes, `hasteBear` `ceasedToExist` (`hero` is still attacking) -> `eo.attackingAlone` is FALSE!
  let hasteBearDef : CardDef := { bear with name := "P54i3 HasteBear", keywords := #[Keyword.haste] }
  let gCbt0 := addPermanent (addPermanent g3 hasteBearDef p1 p1) hero p0 p0
  let cbtBearId := (gCbt0.permanentsOf p1)[0]!.id
  let cbtHeroId := (gCbt0.permanentsOf p0)[0]!.id
  let gCbt1 :=
    gCbt0.createEffect (.layered (.objects #[cbtBearId]) (.control p0) .indefinite) (cause := some testCause)
  let gCbtAtk :=
    mustApply (gCbt1.beginStep .declareAttackers) p0 (.declareAttackers #[cbtBearId, cbtHeroId] (some p2) #[] #[])
  let gCbtLeave := mustApply gCbtAtk p1 .concede
  let bearCeasedLki := GameEvent.lastKnownBefore? gCbtLeave.events cbtBearId
  let ceasedNotAlone :=
    bearCeasedLki.any fun eo => !eo.attackingAlone
  -- 3a(iv). Departed-host `.attachedTo` LKI vs live unattached Equipment & `attFilter.zones.owner`:
  let eqDef : CardDef := { name := "P54i3 Sword", types := #[.artifact], subtypes := #[.equipment] }
  let gEq0 := addPermanent (addPermanent g3 bear p0 p0) eqDef p1 p1
  let eqHostId := (gEq0.permanentsOf p0)[0]!.id
  let eqBladeId := (gEq0.permanentsOf p1)[0]!.id
  -- Give the Sword `indestructible` ONLY while host is on battlefield, then destroy host:
  let gEq1 :=
    (gEq0.attachSourceTo (gEq0.object! eqBladeId) (gEq0.object! eqHostId) (cause := some testCause)).createEffect
      (.layered (.objects #[eqBladeId]) (.abilities { keywords := #[Keyword.indestructible] } .none) (.whileSourceOnBattlefield eqHostId))
      (cause := some testCause)
  let (gEqDied, _) := gEq1.move eqHostId (.graveyard p0) none (verb := some .destroy) (cause := some testCause)
  let deadHostSnap := GameEvent.lastKnownBefore? gEqDied.events eqHostId |>.get!
  let deadHostLki := Game.lkiEventObjectAsGameObject deadHostSnap
  -- Sword is now live & unattached (and lost indestructible when host died!), yet pre-unattach LKI HAD indestructible!
  -- Also Sword is controlled by `p1` (NOT `p0`), so `attFilter.zones.owner := .ofPlayer .you` (for `p0`) must NOT match!
  let evalEqPreUnattachInd :=
    EvalExpr.evalCondition gEqDied { controller := p0, sourceId := some eqHostId, sourceSnapshot := some deadHostSnap }
      (.exists (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .hasKeyword (.simple .indestructible), .attachedTo .this])))
  let evalEqOwnerMismatch :=
    EvalExpr.evalCondition gEqDied { controller := p0, sourceId := some eqHostId, sourceSnapshot := some deadHostSnap }
      (.exists (.filter .this (.hasAttachment { zones := { zones := #[.battlefield], owner := .ofPlayer .you }, pred := .hasSubtype (.literal .equipment) })))
  let coreEqOwnerMismatch :=
    gEqDied.evalTriggerCond p0 (some deadHostLki) none
      (.exists (.filter .this (.hasAttachment { zones := { zones := #[.battlefield], owner := .ofPlayer .you }, pred := .hasSubtype (.literal .equipment) })))
  let item3aOk :=
    mustHold "3a_hasActiveCopyLkiGuard"
      (gCopyLive.hasActiveCopy liveObj &&
       !gCopyLive.hasActiveCopy preCopyLki &&
       !lkiResnap.isCopy &&
       !gCopyLive.evalTriggerCond p0 none (some preCopyLki) (.exists (.filter .triggerSubject .isCopy))) &&
    mustHold "3a_protChosenStaticLayer6Parity"
      (!protUnchosenBear && !protUnchosenBearKw && !protCogKw &&
       protBearHas && protBearKw && !protCogHas && !protCogChosenKw &&
       !protBearStripped && !protBearStrippedKw) &&
    mustHold "3a_lkiCombatWindowCeasedToExist" ceasedNotAlone &&
    mustHold "3a_departedHostAttachedToLkiAndOwner"
      (evalEqPreUnattachInd && !evalEqOwnerMismatch && !coreEqOwnerMismatch)
  mustHold "3a" item3aOk &&
  mustHold "3.replay"
    (replayOk #[gCopyLive]) &&
  mustHold "3.replay"
    (replayOk #[gProtStripped]) &&
  mustHold "3.replay"
    (replayOk #[gCbtLeave]) &&
  mustHold "3.replay"
    (replayOk #[gEqDied])

#guard
  -- `zoneEndpointMatches` `liveObjectHasExtraKeyword` on Layer-6 granted `.protection .chosenCardType`:
  -- destroying `protBear` inside a batch triggers `protWatchDef` (`zoneChange (.hasKeyword (.param .protection))`)!
  let gProtDied :=
    gProtChosen.withBatch (some testCause) fun g =>
      (g.move protBearId (.graveyard p0) none (verb := some .destroy) (cause := some testCause)).1
  let epMatchesProt := !gProtDied.waitingTriggers.isEmpty
  -- 3b(i). Off-battlefield Layer-4 CDAs (`.allCreatureTypes` & `.setTypes`) in `evalLayer4Full`, `types`, `supertypes`, `hasSubtype`:
  let cdaAllTypesDef : CardDef := {
    creature "P54i3 ChangelingCda" ManaCost.zero #[.shapeshifter] 2 2 with
    staticAbilities := #[.characteristicDefining .allCreatureTypes]
  }
  let cdaSetTypesDef : CardDef := {
    creature "P54i3 SetTypeCda" ManaCost.zero #[] 1 1 with
    staticAbilities := #[.characteristicDefining (.setTypes { mode := .add, types := #[.artifact], supertypes := #[.legendary], subtypes := #[.elf] })]
  }
  let gCda0 := insertObject (insertObject g3 cdaAllTypesDef p0 (.hand p0)) cdaSetTypesDef p0 (.graveyard p0)
  let cdaAllObj := gCda0.object! (gCda0.player p0).hand.back!
  let cdaSetObj := gCda0.object! (gCda0.player p0).graveyard.back!
  let offBfCdaOk :=
    gCda0.hasSubtype cdaAllObj .dragon &&
    gCda0.hasSubtype cdaAllObj .elf &&
    (gCda0.types cdaSetObj).contains .artifact &&
    (gCda0.supertypes cdaSetObj).contains .legendary &&
    gCda0.hasSubtype cdaSetObj .elf
  -- 3b(ii). `.otherSpellsManaValueThisTurn` self-exclusion when stack ObjectId != battlefield ObjectId:
  let mv3BearDef : CardDef := creature "P54i3 ThreeDrop" (ManaCost.ofGeneric 3) #[.bear] 3 3
  let mv2InstDef : CardDef := {
    name := "P54i3 TwoInst", manaCost := ManaCost.ofGeneric 2, types := #[.instant],
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gOther0 :=
    (insertObject (insertObject (emptyHand g3 p0) mv3BearDef p0 (.hand p0)) mv2InstDef p0 (.hand p0)).addMana p0 .colorless 5
  let id3 := (gOther0.player p0).hand[0]!
  let id2 := (gOther0.player p0).hand[1]!
  let gOther1 := mustApply (mustApply gOther0 p0 (.cast id3)) p0 .pay
  let gOther2 := mustApply (mustApply (mustApply gOther1 p0 .pass) p1 .pass) p2 .pass
  let gOther3 := mustApply (mustApply gOther2 p0 (.cast id2)) p0 .pay
  let gOther4 := mustApply (mustApply (mustApply gOther3 p0 .pass) p1 .pass) p2 .pass
  let bf3 := (gOther4.permanentsOf p0).find? (·.name == mv3BearDef.name) |>.get!
  -- `bf3` is on battlefield (different `ObjectId` from its stack cast!); `otherSpellsManaValueThisTurn` must be 2 (NOT 5!):
  let evalOtherMv :=
    EvalExpr.evalValue gOther4 { controller := p0, sourceId := some bf3.id } (.playerMetric .otherSpellsManaValueThisTurn .you)
  let coreOtherMvOk :=
    gOther4.evalTriggerCond p0 (some bf3) none
      (.cmp .eq (.playerMetric .otherSpellsManaValueThisTurn .you) (.const 2))
  -- 3b(iii). `Casting.timingAllowsCast` Impending printed MV & `Core.coreSorceryTimingOk` opponent `.anyPlayer` flash:
  let flashMv6Def : CardDef := {
    name := "P54i3 Flash6", types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none
        (.play (.castAsThoughFlash { relation := .anyPlayer, pred := .any } (.stat .manaValue .ge (.const 5)) false none))
    ]
  }
  let impMv6Def : CardDef := {
    creature "P54i3 ImpOverlord" (ManaCost.ofGeneric 6) #[.avatar] 5 5 with
    types := #[.enchantment, .creature]
    keywords := #[.impending 4 (CostSpec.ofGeneric 2)]
  }
  -- Opponent `p1` controls `flashMv6Def` (`.anyPlayer` flash for spells with MV >= 5); it is `p1`'s turn with priority on `p0`:
  -- `impMv6Def` is exiled with TWO permissions: one plain (`ignoreTiming := false`, `withoutManaCost := true`, higher score)
  -- and one with `ignoreTiming := true` (`withoutManaCost := false`, lower score); `coreSorceryTimingOk` MUST succeed so
  -- `playPermissionFor?` picks the higher-scoring `withoutManaCost := true` permission!
  let gFlashImp0 :=
    ((insertObject (addPermanent g3 flashMv6Def p1 p1) impMv6Def p0 .exile).record
      (GameEvent.turnBegan 2 p1)).change (.priority p0)
  let impExId := (gFlashImp0.objects.filter (·.zone == .exile)).back!.id
  let gFlashImp :=
    (gFlashImp0.createEffect
      (.permission (some p0) (.playFromExile impExId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile impExId { player := p0, ignoreTiming := true }) .untilEndOfTurn)
      (cause := some testCause)
  let impCardObj := gFlashImp.object! impExId
  let impAltFace : CardDef := { impMv6Def with manaCost := ManaCost.ofGeneric 2 }
  -- Printed MV is 6 (>= 5), so BOTH `timingAllowsCast` (even passed `impAltFace`!) AND `coreSorceryTimingOk` allow flash!
  let timingImpOk :=
    gFlashImp.timingAllowsCast p0 impAltFace (card? := some impCardObj) &&
    (gFlashImp.playPermissionFor? p0 impCardObj).any (·.withoutManaCost)
  -- 3b(iv). `.targetsOf` / `.targets` LKI & `evalStaticValL5` `.chosenX` `isLkiSnapshot`:
  let gTgt0 := insertObject (addPermanent (emptyHand g3 p0) bear p1 p1) shock p0 (.hand p0)
  let tgtBearId := (gTgt0.permanentsOf p1)[0]!.id
  let gTgtProp := mustApply (gTgt0.addMana p0 (.colored .red) 1) p0 (.cast (gTgt0.player p0).hand[0]!)
  let gTgtPaid := mustApply (mustApply gTgtProp p0 (.targets #[.permanent tgtBearId])) p0 .pay
  let tgtSpellId := gTgtPaid.stack.back!.objectId
  -- Move the spell off the stack and the bear to graveyard; LKI `CastEvent.targeted` & `damageSourceById?` still recognize the target!
  let (gTgt2, _) := gTgtPaid.move tgtSpellId (.graveyard p0) none (cause := some testCause)
  let (gTgt3, _) := gTgt2.move tgtBearId (.graveyard p1) none (cause := some testCause)
  let tgtSpellLki := Game.lkiEventObjectAsGameObject (GameEvent.lastKnownBefore? gTgt3.events tgtSpellId |>.get!)
  let coreTargetsLkiOk :=
    gTgt3.evalTriggerCond p0 (some tgtSpellLki) none (.exists (.targetsOf .this))
  -- `evalStaticValL5` `.chosenX` `isLkiSnapshot` guard (synthetic LKI with `chosenX := none` reusing an ID with historical `chosenXOf? == some 4`):
  let xCardDef : CardDef := {
    name := "P54i3 XSpell", manaCost := ⟨#[.x]⟩, types := #[.sorcery],
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gX0 := (insertObject (emptyHand g3 p0) xCardDef p0 (.hand p0)).addMana p0 .colorless 4
  let gX1 := mustApply (mustApply (mustApply gX0 p0 (.cast (gX0.player p0).hand[0]!)) p0 (.chooseX 4)) p0 .pay
  let xStackId := gX1.stack.back!.objectId
  let (gX2, _) := gX1.move xStackId (.graveyard p0) none (cause := some testCause)
  let xLkiNone := Game.lkiEventObjectAsGameObject {
    id := some xStackId, name := xCardDef.name, owner := p0, controller := some p0,
    zone := .stack, types := #[.sorcery], chosenX := none
  }
  let xLkiGuardOk :=
    gX2.evalTriggerCond p0 (some xLkiNone) none (.cmp .eq .chosenX (.const 0))
  let item3bOk :=
    mustHold "3b_offBattlefieldLayer4Cdas" offBfCdaOk &&
    mustHold "3b_otherSpellsManaValueSelfExclusion" (evalOtherMv == 2 && coreOtherMvOk) &&
    mustHold "3b_timingAllowsCastImpendingAndCoreSorceryAnyPlayer" timingImpOk &&
    mustHold "3b_targetsLkiChosenXLkiAndZoneEndpoint"
      (coreTargetsLkiOk && xLkiGuardOk && epMatchesProt)
  mustHold "3b" item3bOk &&
  mustHold "3.replay"
    (replayOk #[gProtDied]) &&
  mustHold "3.replay"
    (replayOk #[gOther4]) &&
  mustHold "3.replay"
    (replayOk #[gTgt3]) &&
  mustHold "3.replay"
    (replayOk #[gX2])

end Part20G3


end Phase54Item3EventAlignment

section Phase54Item4EventAlignment

namespace Part20G4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def gBase := emptyHand miniAfterDraw p0

-- 4a(i). Bounced-token `sneakAttacker` non-card discard bug (CR 108.2b / 111.8):
--        A bounced creature token in `.hand p0` is NOT a card and cannot be discarded:
--        - `discardableHandIds` excludes it;
--        - `discardPendingCard` rejects it with `.error`;
--        - `hasUsableNonPlainManaAbility` excludes it;
--        - Casting a Sneak + discard-or-pay-{2} spell with only a token attacker and no mana reverses (no free cast!).
private def tokBearDef : CardDef := { bear with name := "P54i4 TokBear", isToken := true, keywords := #[Keyword.haste] }

private def discSpellDef : CardDef := {
  name := "P54i4 DiscSpell"
  manaCost := ManaCost.zero
  types := #[.instant]
  spellAbility := some {
    effect := Effect.gainLife 3
    additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)]
  }
  keywords := #[.sneak CostSpec.empty]
}

private def discManaArtDef : CardDef := {
  name := "P54i4 DiscManaArt", types := #[.artifact]
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.discard (.exact 1) .hand]
    effect := Effect.addMana #[.colored .red]
  }]
}

private def gTokInHand0 := insertObject (addPermanent gBase discManaArtDef p0 p0) tokBearDef p0 (.hand p0)

-- Sneak + discard-or-pay-{2} spell with ONLY a token attacker -> choosing discard reverses under CR 734.1 (no free cast!):
private def gSnkTok0 :=
  let g := addPermanent (insertObject gBase discSpellDef p0 (.hand p0)) tokBearDef p0 p0
  let atkId := (g.permanentsOf p0)[0]!.id
  let g := mustApply (g.beginStep .declareAttackers) p0 (.declareAttackers #[atkId] none #[] #[])
  mustApply g.advanceStep p1 (.declareBlockers #[])

private def snkTokAtkId := (gSnkTok0.permanentsOf p0)[0]!.id

private def snkTokCardId := (gSnkTok0.player p0).hand[0]!

private def gSnkTokPrompt := mustApply gSnkTok0 p0 (.castWithSneak snkTokCardId snkTokAtkId)

-- Even if `needsDiscardCard` is already set on a Sneak proposal, `.finishProposedSpellCosts .sneak`
-- bounces the token and reverses under CR 734.1 (no `.discardForAdditionalCost` prompt, no free cast!):
private def gSnkTokRev :=
  let prop := gSnkTokPrompt.proposedSpell.get!
  let gForced := gSnkTokPrompt.changes #[.pending .none, .proposedSpell (some { prop with needsDiscardCard := true })]
  match gForced.finishProposedSpellCosts .sneak true with
  | .ok g => g
  | .error e => panic! s!"gSnkTokRev failed: {e}"

#guard
  let tokInHandId := (gTokInHand0.player p0).hand[0]!
  let gTokDiscPrompt := gTokInHand0.change (.pending (.resolutionChoice p0 (.payProposalCost ⟨0⟩ .discardCard)))
  let tokDiscRejected :=
    match gTokDiscPrompt.apply p0 (.discard tokInHandId) with
    | .error _ => true
    | .ok _ => false
  let tokNonPlainManaOk := !gTokInHand0.hasUsableNonPlainManaAbility p0
  let tokDiscardIdsEmpty := (gTokInHand0.discardableHandIds p0).isEmpty
  let snkTokDiscardChoiceRejected :=
    match gSnkTokPrompt.apply p0 (.chooseAdditionalCost false) with
    | .error _ => true
    | .ok _ => false
  let snkTokNoFreeCast :=
    snkTokDiscardChoiceRejected &&
    gSnkTokRev.stack.isEmpty && gSnkTokRev.proposedSpell.isNone && gSnkTokRev.pending == .none &&
      (gSnkTokRev.player p0).life == 20 && Game.replayEvents gSnkTokRev.events == gSnkTokRev
  mustHold "4.all" (mustHold "4a_tokDiscardIdsEmpty" tokDiscardIdsEmpty) &&
  mustHold "4.all" (mustHold "4a_tokDiscRejected" tokDiscRejected) &&
  mustHold "4.all" (mustHold "4a_tokNonPlainManaOk" tokNonPlainManaOk) &&
  mustHold "4.all" (mustHold "4a_snkTokNoFreeCast" snkTokNoFreeCast)

#guard
  -- 4a(ii). `Casting.validateFrontFaceCast` Sneak `linkedExile` sacrifice parity:
  --         (a) `p0` attacks with sole creature `atkId` which has a `linkedExile` bear;
  --             casting a Sneak + mandatory-sacrifice-creature spell SUCCEEDS upfront because returning `atkId`
  --             returns the linked exiled bear to battlefield as a legal sacrifice!
  --         (b) `p0` attacks with `atkId` which anchors a `.whileSourceOnBattlefield` control effect on `p1`'s hero
  --             (sole other creature `p0` controls); casting Sneak + mandatory-sacrifice is REJECTED upfront
  --             because bouncing `atkId` returns `p1`'s hero to `p1`!
  let sneakSacSpellDef : CardDef := {
    name := "P54i4 SneakSac"
    manaCost := ManaCost.zero
    types := #[.instant]
    spellAbility := some {
      effect := Effect.gainLife 2
      additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeArtifactOrCreature]
    }
    keywords := #[.sneak CostSpec.empty]
  }
  let gSnkLink0 :=
    let g := insertObject (addPermanent (insertObject gBase sneakSacSpellDef p0 (.hand p0)) bear p0 p0) bear p0 .exile
    let atkId := (g.permanentsOf p0)[0]!.id
    let exBearId := (g.objects.filter (·.zone == .exile)).back!.id
    let g := g.changeObject atkId (.linkedExile #[exBearId])
    let g := mustApply (g.beginStep .declareAttackers) p0 (.declareAttackers #[atkId] none #[] #[])
    mustApply g.advanceStep p1 (.declareBlockers #[])
  let snkLinkAtkId := (gSnkLink0.permanentsOf p0)[0]!.id
  let snkLinkSpellId := (gSnkLink0.player p0).hand[0]!
  let gSnkLinkApplied :=
    match gSnkLink0.apply p0 (.castWithSneak snkLinkSpellId snkLinkAtkId) with
    | .ok g1 =>
      some (if g1.pending == .activateManaAbilities p0 then mustApply g1 p0 .pay else g1)
    | .error _ => none
  let gSnkCtrl0 :=
    let g := addPermanent (addPermanent (insertObject gBase sneakSacSpellDef p0 (.hand p0)) bear p0 p0) hero p1 p1
    let atkId := (g.permanentsOf p0)[0]!.id
    let oppHeroId := (g.permanentsOf p1)[0]!.id
    let g := g.createEffect (.layered (.objects #[oppHeroId]) (.control p0) (.whileSourceOnBattlefield atkId)) (cause := some testCause)
    let g := mustApply (g.beginStep .declareAttackers) p0 (.declareAttackers #[atkId] none #[] #[])
    mustApply g.advanceStep p1 (.declareBlockers #[])
  let snkCtrlAtkId := (gSnkCtrl0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let snkCtrlSpellId := (gSnkCtrl0.player p0).hand[0]!
  let snkCtrlRejected :=
    match gSnkCtrl0.apply p0 (.castWithSneak snkCtrlSpellId snkCtrlAtkId) with
    | .error _ => true
    | .ok _ => false
  mustHold "4.all" (mustHold "4a_validateFrontFaceCastSneakLinkedExileAndControlParity"
      (gSnkLinkApplied.any (fun g => g.pending == .resolutionChoice p0 (.payProposalCost (g.proposedSpell.get!.spellId) .sacrificeArtifactOrCreature)) &&
       snkCtrlRejected)) &&
  mustHold "4.replay"
    (replayOk (#[gTokInHand0, gSnkTok0, gSnkTokPrompt, gSnkTokRev, gSnkLink0, gSnkCtrl0] ++
      (match gSnkLinkApplied with | some g => #[g] | none => #[])))

end Part20G4


end Phase54Item4EventAlignment

end Mtg.Engine.EventTests.Shard2

-- Merged from Part21.lean
namespace Mtg.Engine.EventTests.Shard3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 55 Item 1: Task-stack priority & deferral-tail parity, `finishAndGrantPriority`
post-drain priority preservation, `afterWard`, runtime continuation ordering (`becomeCast`,
`completeTurnFaceUp`, `Decisions.putCardsOnBottom`), SBA `.chooseLegend` preservation,
`.receivePriority`, mana-ability / `restorePending` leaves, and concede SBA handling -/
section Phase55Item1EventAlignment

namespace Part21G1

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def legBearDef : CardDef := { bear with name := "P55i1 LegBear", supertypes := #[.legendary] }

#guard
  -- 1a(i). Pure post-log work frames alongside `.driver (.receivePriority p2 .full)` / `.driver .finishResolution`,
  --        plus newly opened `.chooseReplacement` pausing cleanly above `.driver (.receivePriority p2 .full)`:
  let logTail1 : WorkStep := .logMessage "tail"
  let logTail2 : WorkStep := .finishPostStep (.logCreatedTokensSummary p0 0)
  let gSeqRecvLogRun :=
    (g4.changes #[
      .pushTask (.work logTail1),
      .pushTask (.driver (.receivePriority p2 .full))
    ]).runUntilIdleOrPrompt 0
  let gSeqFrcLogRun :=
    (g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.work logTail2),
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.driver .finishResolution)
    ]).runUntilIdleOrPrompt 0
  let seqEventHelpersOk :=
    gSeqRecvLogRun.pending == .none &&
    gSeqRecvLogRun.priority == p2 &&
    gSeqRecvLogRun.tasks.isEmpty &&
    gSeqRecvLogRun.log.back? == some "tail" &&
    gSeqFrcLogRun.pending == .none &&
    gSeqFrcLogRun.priority == p2 &&
    gSeqFrcLogRun.tasks.isEmpty
  -- Newly opened `.chooseReplacement` inside `[.driver (.receivePriority p2 .full), .work moveDieWork]`
  -- pauses cleanly on `.chooseReplacement p0` and grants priority to `p2` once resolved:
  let headWolfDef : CardDef := {
    bear with name := "P55i1 HeadWolf", staticAbilities := #[.exileOppDeathCreateWolf]
  }
  let gRepSeq0 := addPermanent (addPermanent g4 bear p0 p0) headWolfDef p1 p1
  let repBearId := (gRepSeq0.permanentsOf p0)[0]!.id
  let gRepSeq1 := gRepSeq0.recordPutCounters repBearId .finality 1 (some p0) (cause := some testCause)
  let moveDieWork : WorkStep :=
    .move repBearId (.graveyard p0) none (some .destroy) none false false false none false false false #[] (some .bottom) 0 true none none none none true none #[] (some testCause)
  let gRepSeqPaused :=
    (gRepSeq1.changes #[
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work moveDieWork)
    ]).runUntilIdleOrPrompt 0
  let repChoice0? :=
    match gRepSeqPaused.pending with
    | .chooseReplacement _ cs => cs[0]?
    | _ => none
  let gRepSeqDone :=
    match repChoice0? with
    | some c0 => mustApply gRepSeqPaused p0 (.chooseReplacement c0)
    | none => gRepSeqPaused
  let seqOpenRepOk :=
    (match gRepSeqPaused.pending with | .chooseReplacement q cs => q == p0 && cs.size == 2 | _ => false) &&
    gRepSeqPaused.queuedPriorityRecipient? == some p2 &&
    gRepSeqDone.pending == .none &&
    gRepSeqDone.priority == p2 &&
    gRepSeqDone.tasks.isEmpty
  mustHold "1a_seqEventHelpers" seqEventHelpersOk &&
  mustHold "1.replay" (replayOk #[gSeqRecvLogRun]) &&
  mustHold "1.replay" (replayOk #[gSeqFrcLogRun]) &&
  mustHold "1a_seqOpenRep" seqOpenRepOk &&
  mustHold "1.replay" (replayOk #[gRepSeqPaused]) &&
  mustHold "1.replay" (replayOk #[gRepSeqDone])

#guard
  -- 1a(ii). Proposal reversal via `.resumeProposalCostAfterLeave` unwinds `.proposalScope`
  --         and restores outer `.driver (.receivePriority p3 .full)` vs `[.driver (.receivePriority p2 .full), .driver .finishResolution]`:
  let sorc1Def : CardDef := {
    name := "P55i1 Sorc1"
    manaCost := ManaCost.ofGeneric 1
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let revCostWork : WorkStep :=
    .finishPostStep (.resumeProposalCostAfterLeave p0 (.resolutionChoice p0 (.payProposalCost ⟨0⟩ .discardCard)))
  let gRevBaseP3 :=
    (insertObject (addPermanent (emptyHand g4 p0) forest p0 p0) sorc1Def p0 (.hand p0)).pushTask
      (.driver (.receivePriority p3 .full))
  let tmpForestP3Id := (gRevBaseP3.permanentsOf p0)[0]!.id
  let gRevCastP3 := mustApply gRevBaseP3 p0 (.cast (gRevBaseP3.player p0).hand.back!)
  let (gRevNoLandP3, _) := gRevCastP3.move tmpForestP3Id .exile none (cause := some testCause)
  let gSeqRevP3Run :=
    ((gRevNoLandP3.change (.pending .none)).pushTask (.work revCostWork)).runUntilIdleOrPrompt 0
  let gRevBaseFc :=
    (insertObject (addPermanent (emptyHand g4 p0) forest p0 p0) sorc1Def p0 (.hand p0)).changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.driver .finishResolution)
    ]
  let tmpForestFcId := (gRevBaseFc.permanentsOf p0)[0]!.id
  let gRevCastFc := mustApply gRevBaseFc p0 (.cast (gRevBaseFc.player p0).hand.back!)
  let (gRevNoLandFc, _) := gRevCastFc.move tmpForestFcId .exile none (cause := some testCause)
  let gSeqRevFcRun :=
    ((gRevNoLandFc.change (.pending .none)).pushTask (.work revCostWork)).runUntilIdleOrPrompt 0
  let seqReversalThreadingOk :=
    gSeqRevP3Run.pending == .none &&
    gSeqRevP3Run.proposedSpell.isNone &&
    !gSeqRevP3Run.hasProposalScope &&
    gSeqRevP3Run.priority == p3 &&
    gSeqRevFcRun.pending == .none &&
    gSeqRevFcRun.proposedSpell.isNone &&
    !gSeqRevFcRun.hasProposalScope &&
    gSeqRevFcRun.priority == p2
  -- 1a(iii). `finishAndGrantPriority` post-drain priority preservation:
  -- Draining `.work (.finishPostCast p1 true)` opens `.chooseLegend p0` while queueing `.driver (.receivePriority p1 .afterSba)`;
  -- calling `finishAndGrantPriority p2` afterwards must NOT overwrite `p1` with `p2`!
  let gPostDrainPrio0 :=
    (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishPostCast p1 true))
    ]
  let gPostDrainPrioPaused := gPostDrainPrio0.runUntilIdleOrPrompt 0
  let gPostDrainPrio1 := gPostDrainPrioPaused.finishAndGrantPriority p2
  let postDrainPrioOk :=
    (match gPostDrainPrio1.pending with | .chooseLegend q _ _ => q == p0 | _ => false) &&
    gPostDrainPrio1.queuedPriorityRecipient? == some p1
  -- 1a(iv). `Decisions.putCardsOnBottom` drains outer `.driver (.receivePriority p3 .full)`
  --         when `mulliganToBottom` is empty:
  let gBot0 :=
    (insertObject (emptyHand g4 p0) bear p0 (.hand p0)).changes #[
      .pending (.putOnBottom p0 1),
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p3 .full))
    ]
  let botCardId := (gBot0.player p0).hand[0]!
  let gBot1 := mustApply gBot0 p0 (.putOnBottom #[botCardId])
  let putBottomOk :=
    gBot1.pending == .none &&
    gBot1.priority == p3 &&
    gBot1.tasks.isEmpty
  -- 1b(i). `.sbaFixpoint` processes pending player loss and preserves fresh `.chooseLegend` prompt:
  let gLegSba0 :=
    (addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0).record
      (GameEvent.playerLost g4.turnNumber p2 .lifeZeroOrLess)
  let gLegSbaRun := (gLegSba0.pushTask (.sbaFixpoint {})).runUntilIdleOrPrompt 0
  let freshLegendPreservedOk :=
    (gLegSbaRun.player p2).leftTheGame &&
    (match gLegSbaRun.pending with | .chooseLegend q nm ids => q == p0 && nm == legBearDef.name && ids.size == 2 | _ => false)
  mustHold "1a_seqReversalThreading" seqReversalThreadingOk &&
  mustHold "1.replay" (replayOk #[gSeqRevP3Run]) &&
  mustHold "1.replay" (replayOk #[gSeqRevFcRun]) &&
  mustHold "1a_postDrainPrio" postDrainPrioOk &&
  mustHold "1.replay" (replayOk #[gPostDrainPrio1]) &&
  mustHold "1a_putBottom" putBottomOk &&
  mustHold "1.replay" (replayOk #[gBot1]) &&
  mustHold "1b_freshLegendPreserved" freshLegendPreservedOk &&
  mustHold "1.replay" (replayOk #[gLegSbaRun])

#guard
  let zeroInstDef : CardDef := {
    name := "P55i1 ZeroInst"
    manaCost := ManaCost.zero
    types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  -- 1b(ii). Outer `.driver (.receivePriority p2 .full)` wins after inner `.receivePriority p1`,
  --         and `receivePriority p1` reopens deferred `pendingMayCastFromExile` before granting priority:
  let gRecvOuter0 :=
    g4.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.driver (.receivePriority p1 .full))
    ]
  let gRecvOuterRun := gRecvOuter0.runUntilIdleOrPrompt 0
  let gRecvNoEntryEx0 := insertObject g4 zeroInstDef p0 .exile
  let exCardId := (gRecvNoEntryEx0.objects.filter (·.zone == .exile)).back!.id
  let gRecvImplicitNoEntry :=
    gRecvNoEntryEx0.changes #[
      .pushContinuationFrame {},
      .pendingMayCastFromExile (some (p0, #[exCardId], 1))
    ]
  let gRecvImplicitRun := gRecvImplicitNoEntry.receivePriority p1
  let receivePriorityParityOk :=
    gRecvOuterRun.pending == .none &&
    gRecvOuterRun.priority == p2 &&
    gRecvOuterRun.tasks.isEmpty &&
    gRecvImplicitRun.pending == .resolutionChoice p0 (.castDuringResolution (.exileCasts #[exCardId] 1)) &&
    gRecvImplicitRun.queuedPriorityRecipient? == some p1
  -- 1b(iii). Mana-ability `.runModalManaEffect` (opens prompt), `.dealDamageToPlayer`, and `.endProposalAction`:
  let gModalMana0 := addPermanent g4 bear p0 p0
  let modalSrcId := (gModalMana0.permanentsOf p0)[0]!.id
  let modalPromptEff : Effect := {
    body := .optional .you none (Effect.gainLife 1).body .noop
  }
  let gModalManaRun :=
    (gModalMana0.changes #[
      .pushTask (.driver (.receivePriority p2 .full)),
      .pushTask (.work (.runModalManaEffect p0 modalSrcId modalPromptEff))
    ]).runUntilIdleOrPrompt 0
  let gPainDmgRun :=
    ((g4.change (.priority p3)).pushTask (.work (.dealDamageToPlayer p1 2 none false (some testCause)))).runUntilIdleOrPrompt 0
  let gEndPropActRun :=
    ((g4.change (.priority p3)).pushTask (.work (.endProposalAction false))).runUntilIdleOrPrompt 0
  let manaProbesOk :=
    (match gModalManaRun.pending with | .resolutionChoice q (.chooseBool ..) => q == p0 | _ => false) &&
    gModalManaRun.queuedPriorityRecipient? == some p2 &&
    gPainDmgRun.pending == .none &&
    gPainDmgRun.tasks.isEmpty &&
    gPainDmgRun.priority == p3 &&
    (gPainDmgRun.player p1).life == (g4.player p1).life - 2 &&
    gEndPropActRun.pending == .none &&
    gEndPropActRun.tasks.isEmpty &&
    gEndPropActRun.priority == p3
  mustHold "1b_receivePriorityParity" receivePriorityParityOk &&
  mustHold "1.replay" (replayOk #[gRecvOuterRun]) &&
  mustHold "1.replay" (replayOk #[gRecvImplicitRun]) &&
  mustHold "1b_manaProbes" manaProbesOk &&
  mustHold "1.replay" (replayOk #[gModalManaRun]) &&
  mustHold "1.replay" (replayOk #[gPainDmgRun]) &&
  mustHold "1.replay" (replayOk #[gEndPropActRun])

#guard
  let ridA : ReplacementId := { kind := .replaceDraw, player := some p0 }
  let ridB : ReplacementId := { kind := .replaceDraw, player := some p1 }
  -- 1b(iv). `WorkStep.restorePending` library-placement choice runs connive on the interp frame (opens discard prompt):
  let gTrick0 := mustApply (addPermanent (insertObject g4 bear p0 (.library p0)) bear p0 p0) p2 .concede
  let trickBearId := (gTrick0.permanentsOf p0)[0]!.id
  let trickRestoreWork : WorkStep :=
    .restorePending (.resolutionChoice p2
      (.chooseOption (.mode (.interp true "second from the top" (some trickBearId) false 0 (some p0))
        #[0, 1] "choose second from the top (mode 1) or bottom (mode 2)")))
  let gTrickRun :=
    (gTrick0.changes #[
      .pushTask (.driver (.receivePriority p1 .full)),
      .pushTask (.interp {
        ctx := { controller := p0, targets := #[Target.permanent trickBearId] }
        queue := #[]
        stack := #[.seqRest #[.player (.connive (.target 0))] 0, .chooseBranch #[.noop, .noop] true]
      }),
      .pushTask (.work trickRestoreWork)
    ]).runUntilIdleOrPrompt 0
  let trickProbeOk :=
    gTrickRun.pending != .none &&
    gTrickRun.queuedPriorityRecipient? == some p1
  -- 1b(v). Concede tail pauses on `.chooseLegend` and grants `savedPriority` once resolved:
  let gConcedeLeg0 := addPermanent (addPermanent g4 legBearDef p0 p0) legBearDef p0 p0
  let gConcedeLegRun := gConcedeLeg0.runConcedeTail { savedPriority := some p1 }
  let legKeepId := (gConcedeLeg0.permanentsOf p0)[0]!.id
  let gConcedeLegDone := mustApply gConcedeLegRun p0 (.keepLegend legKeepId)
  let concedeLegendStopsOk :=
    (match gConcedeLegRun.pending with | .chooseLegend q nm ids => q == p0 && nm == legBearDef.name && ids.size == 2 | _ => false) &&
    gConcedeLegRun.hasControlOwner &&
    gConcedeLegDone.pending == .none &&
    gConcedeLegDone.priority == p1
  -- 1b(vi). `finishPostCast` with `grantPriority := false` on `.chooseReplacement` does not queue a priority grant:
  let gRepNonSettle :=
    g4.changes #[
      .pushContinuationFrame {},
      .pending (.chooseReplacement p0 #[ridA, ridB])
    ]
  let gRepNonSettleRun := gRepNonSettle.finishPostCast p0 (grantPriority := false)
  let postCastNonSettleOk :=
    gRepNonSettleRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
    !gRepNonSettleRun.hasControlOwner &&
    gRepNonSettleRun.tasks.isEmpty
  mustHold "1b_trickProbe" trickProbeOk &&
  mustHold "1.replay" (replayOk #[gTrickRun]) &&
  mustHold "1b_concedeLegendStops" concedeLegendStopsOk &&
  mustHold "1.replay" (replayOk #[gConcedeLegRun]) &&
  mustHold "1.replay" (replayOk #[gConcedeLegDone]) &&
  mustHold "1b_postCastNonSettle" postCastNonSettleOk &&
  mustHold "1.replay" (replayOk #[gRepNonSettleRun])

end Part21G1

end Phase55Item1EventAlignment

/-! ### Phase 55 Item 2: `hasPlayFromExileLoggedInSlice` multi-group & `startIdx`-scoped
`loggedInSlice`, `Concede.stepConcedeTail` SBA-loser `.playFromExile` logs,
`emitExpiredPlayFromExileLogs` pre-priority-grant ordering, `runEndControlExileLoop` `priorCont?`
ordering, multi-move / SBA / turn `deferPlayFromExileLogs` threading, and `.control`-expiry
reconciliation in `restoreControlUntilSourceLeaves` / `expireWhileSourceEffects` / `expireEffectById` -/
section Phase55Item2EventAlignment

namespace Part21G2

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

#guard
  -- 2a(i). Authoritative `pendingPfeCheck` deduplication & reactivation:
  --        (a) Expiring two same-named exiled cards emits two expiry logs and flushes `pendingPfeCheck`,
  --            so a subsequent `flushPendingPfeCheck` adds 0 duplicates and a 3rd same-named card logs cleanly;
  --        (b) Re-granting and re-expiring a permission on `idA` logs again without false suppression.
  let gEx3 := insertObject (insertObject (insertObject g4 bear p0 .exile) bear p0 .exile) bear p0 .exile
  let exIds := (gEx3.objects.filter (·.zone == .exile)).map (·.id)
  let idA := exIds[0]!
  let idB := exIds[1]!
  let idC := exIds[2]!
  let bearExpMsg := s!"{bear.name} can no longer be played from exile"
  let countBearExpLogs (g : Game) := (g.log.filter (· == bearExpMsg)).size
  let gExGrp1 :=
    (gEx3.createEffect (.permission (some p0) (.playFromExile idA { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile idB { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let eidA := gExGrp1.activeEffects[gExGrp1.activeEffects.size - 2]!.1
  let eidB := gExGrp1.activeEffects[gExGrp1.activeEffects.size - 1]!.1
  let gExGrp2 :=
    (gExGrp1.expireEffectById eidA (cause := some testCause)).expireEffectById eidB (cause := some testCause)
  let gExGrp2Check := gExGrp2.flushPendingPfeCheck
  let gExGrp3 :=
    gExGrp2.createEffect (.permission (some p0) (.playFromExile idC { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let eidC := gExGrp3.activeEffects.back!.1
  let gExGrp4 := gExGrp3.expireEffectById eidC (cause := some testCause)
  -- Second expiry of `idA` must NOT be suppressed by its earlier expiry log:
  let gExReact1 :=
    gExGrp4.createEffect (.permission (some p0) (.playFromExile idA { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let eidA2 := gExReact1.activeEffects.back!.1
  let gExReact2 := gExReact1.expireEffectById eidA2 (cause := some testCause)
  let hasLoggedDedupOk :=
    countBearExpLogs gExGrp2 == 2 &&
    countBearExpLogs gExGrp2Check == 2 &&
    countBearExpLogs gExGrp4 == 3 &&
    countBearExpLogs gExReact2 == 4
  -- 2a(ii). Overlapping `.playFromExile` permissions: expiring one while another remains keeps `emitExId`
  --         playable (0 logs), and while paused on `.chooseReplacement`, `pendingPfeCheck` retains `emitExId`
  --         across `flushPendingPfeCheck (keepStillPlayable := true)` until resumed and no longer playable:
  let gEmit0 := insertObject g4 bear p0 .exile
  let emitExId := (gEmit0.objects.filter (·.zone == .exile)).back!.id
  let gEmitPerm :=
    (gEmit0.createEffect (.permission (some p0) (.playFromExile emitExId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile emitExId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let emitEid1 := gEmitPerm.activeEffects[gEmitPerm.activeEffects.size - 2]!.1
  let emitEid2 := gEmitPerm.activeEffects.back!.1
  let gEmitPaused :=
    (gEmitPerm.changes #[
      .pushContinuationFrame {},
      .pushTask (.driver (.receivePriority p1 .full)),
      .pending (.chooseReplacement p0 #[])
    ]).expireEffectById emitEid2 (cause := some testCause)
  let gEmitDeferred := gEmitPaused.flushPendingPfeCheck (keepStillPlayable := true)
  let gEmitCleared :=
    ((gEmitDeferred.change (.pending .none)).expireEffectById emitEid1 (cause := some testCause)).flushPendingPfeCheck
  let emitPrePrioOk :=
    countBearExpLogs gEmitDeferred == 0 &&
    gEmitDeferred.pendingPfeCheck.contains emitExId &&
    countBearExpLogs gEmitCleared == 1 &&
    gEmitCleared.pendingPfeCheck.isEmpty
  -- 2a(iii). `Concede.stepConcedeTail` emits `.playFromExile` expiry log for SBA-losing player:
  let gConSba0 := insertObject (addPermanent g4 bear p2 p2) bear p0 .exile
  let conSbaSrcId := (gConSba0.permanentsOf p2)[0]!.id
  let conSbaExId := (gConSba0.objects.filter (·.zone == .exile)).back!.id
  let gConSba1 :=
    (gConSba0.createEffect
      (.permission (some p0) (.playFromExile conSbaExId { player := p0 }) (.whileSourceOnBattlefield conSbaSrcId))
      (cause := some testCause)).loseLife p2 20
  let gConSbaDone := mustApply gConSba1 p1 .concede
  let conSbaLogOk :=
    (gConSbaDone.player p1).leftTheGame &&
    (gConSbaDone.player p2).leftTheGame &&
    gConSbaDone.log.contains bearExpMsg
  mustHold "2a_hasPlayFromExileLoggedDedup" hasLoggedDedupOk &&
  mustHold "2.replay" (replayOk #[gExGrp4]) &&
  mustHold "2.replay" (replayOk #[gExReact2]) &&
  mustHold "2a_emitPrePrioPlacement" emitPrePrioOk &&
  mustHold "2.replay" (replayOk #[gEmitDeferred]) &&
  mustHold "2a_finishConcedeSbaLoserLog" conSbaLogOk &&
  mustHold "2.replay" (replayOk #[gConSbaDone])

#guard
  -- 2b(i). `Core.restoreControlUntilSourceLeaves` emits `"returns to <player>'s control"` BEFORE CR 800.4c
  --        exile reconciliation without duplicating return logs:
  let gCtrlOrd0 := addPermanent (addPermanent (addPermanent g4 bear p0 p0) bear p1 p1) bear p2 p2
  let srcP0Id := (gCtrlOrd0.permanentsOf p0)[0]!.id
  let tgtP1Id := (gCtrlOrd0.permanentsOf p1)[0]!.id
  let tgtP2Id := (gCtrlOrd0.permanentsOf p2)[0]!.id
  let gCtrlOrd1 :=
    ((gCtrlOrd0.createEffect
      (.layered (.objects #[tgtP1Id]) (.control p2) (.whileSourceOnBattlefield srcP0Id))
      (cause := some testCause)).createEffect
      (.layered (.objects #[tgtP2Id]) (.control p0) (.whileSourceOnBattlefield tgtP1Id))
      (cause := some testCause))
  let logBefore := gCtrlOrd1.log.size
  let (gCtrlOrd2, _) := gCtrlOrd1.move srcP0Id (.graveyard p0) none (cause := some testCause)
  let newLogs := gCtrlOrd2.log.extract logBefore gCtrlOrd2.log.size
  let returnLogCount :=
    (newLogs.filter (fun s => s.endsWith s!"returns to {(gCtrlOrd2.player p1).name}'s control")).size
  let restoreControlOrderOk :=
    gCtrlOrd2.controlledBy (gCtrlOrd2.object! tgtP1Id) p1 &&
    returnLogCount == 1
  -- 2b(ii). `Core.expireEffectById` on a `.control` effect with `reconcileControl := true` reconciles CR 701.54a
  --         `.ringBearer` loss (not only combat removal):
  let gRing0 := addPermanent g4 bear p0 p0
  let ringBearId := (gRing0.permanentsOf p0)[0]!.id
  let gRing1a := gRing0.createEffect (.control ringBearId p1) (cause := some testCause)
  let ctrlEid := gRing1a.activeEffects.back!.1
  let gRing1 :=
    gRing1a.record
      (GameEvent.designation gRing1a.turnNumber (gRing1a.snapshot (gRing1a.object! ringBearId))
        .ringBearer true (cause := testCause))
  let gRing2 := gRing1.expireEffectById ctrlEid (cause := some testCause) (reconcileControl := true)
  let expireControlRingOk :=
    (gRing1.player p1).ringBearerId == some ringBearId &&
    gRing2.controlledBy (gRing2.object! ringBearId) p0 &&
    (gRing2.player p1).ringBearerId == none
  mustHold "2b_restoreControlReturnLogOrder" restoreControlOrderOk &&
  mustHold "2.replay" (replayOk #[gCtrlOrd2]) &&
  mustHold "2b_expireEffectByIdControlReconcile" expireControlRingOk &&
  mustHold "2.replay" (replayOk #[gRing2])

end Part21G2

end Phase55Item2EventAlignment

/-! ### Phase 55 Item 3: `evalTriggerCond` & `viewHasDesignation` LKI, protection blocking &
player damage & concrete Layer-6 resolution, Layer-7 `liveObjectHasExtraKeyword` parity,
`lkiCombatWindow` & `.permanentLeftBattlefield` `ceasedToExist`, Layer-5 color CDAs &
`spellFaceView` CDAs, `.otherSpellsManaValueThisTurn` `ownFallback` parity, `actualPrintedManaCost?`
MDFC/prepare & `coreSorceryTimingOk`, and copied-spell target LKI -/
section Phase55Item3EventAlignment

namespace Part21G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := miniAfterDraw

-- 3a(ii). `Core.canBlock` CR 702.16f protection & `Damage.replaceDamage` CR 702.16e player protection:
private def redGoblinDef : CardDef := {
  creature "P55i3 RedGoblin" { symbols := #[.colored .red] } #[.goblin] 2 2 with
  types := #[.creature]
}

#guard
  -- 3a(i). `Core.evalTriggerCond` checks `o.isLkiSnapshot` first & preserves `wasPreparedAtDeparture`,
  --        and `EvalExpr.viewHasDesignation` handles `.lki _ / .prepared`:
  let gPrep0 := addPermanent g0 bear p0 p0
  let prepId := (gPrep0.permanentsOf p0)[0]!.id
  let gPrepLive :=
    gPrep0.record
      (GameEvent.designation gPrep0.turnNumber (gPrep0.snapshot (gPrep0.object! prepId))
        .prepared true (cause := testCause))
  let lkiNotPrep : GameObject :=
    { gPrepLive.object! prepId with
      status := { (gPrepLive.object! prepId).status with prepared := false }
      isLkiSnapshot := true }
  let (gPrepLeft, _) := gPrepLive.move prepId (.graveyard p0) none (cause := some testCause)
  let isPrepCond : Condition := .forAll .this (.hasDesignation .prepared)
  let lkiView : ObjectView := .lki (gPrepLive.snapshot (gPrepLive.object! prepId))
  let evalTrigAndDesigOk :=
    -- Explicit `isLkiSnapshot` is NOT overridden by live prepared permanent:
    !gPrepLive.evalTriggerCond p0 (some lkiNotPrep) none isPrepCond &&
    -- Departed prepared permanent's live-miss LKI fallback preserves `.prepared`:
    gPrepLeft.evalTriggerCond p0 (some { gPrepLive.object! prepId with status := {} }) none isPrepCond &&
    -- `viewHasDesignation` checks `wasPreparedAtDeparture` for `.lki`:
    EvalExpr.evalObjectPred gPrepLeft { controller := p0 } lkiView (.hasDesignation .prepared)
  let protRedBearDef : CardDef := {
    bear with
    name := "P55i3 ProtRedBear"
    keywords := #[.protection (.color (.literal .red))]
  }
  let protPlayerRedDef : CardDef := {
    name := "P55i3 RedWard"
    types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.player (.protectionFrom .you (.color (.literal .red))))]
  }
  let gProt0 := addPermanent (addPermanent g0 protRedBearDef p0 p0) redGoblinDef p1 p1
  let atkProt := (gProt0.permanentsOf p0)[0]!
  let blkRed := (gProt0.permanentsOf p1)[0]!
  let gPlayerProt0 := addPermanent (addPermanent g0 protPlayerRedDef p0 p0) redGoblinDef p1 p1
  let redSrc := (gPlayerProt0.permanentsOf p1)[0]!
  let gPlayerProtDmg := gPlayerProt0.dealDamageToPlayer p0 3 (source := some redSrc) (cause := some testCause)
  let protBlockAndPlayerDmgOk :=
    !gProt0.canBlock blkRed atkProt &&
    (gPlayerProtDmg.player p0).life == (gPlayerProt0.player p0).life
  mustHold "3a_evalTriggerCondAndViewHasDesignation" evalTrigAndDesigOk &&
  mustHold "3.replay" (replayOk #[gPrepLeft]) &&
  mustHold "3a_protBlockAndPlayerDmg" protBlockAndPlayerDmgOk &&
  mustHold "3.replay" (replayOk #[gPlayerProtDmg])

#guard
  -- 3a(iii). Concrete Layer-6 `.protection .chosenCardType` & `.protection (.color .chosenOnSource)`:
  --          `em1` (instant) stripped by Layer-6 ability removal, then `em2` (sorcery) grants
  --          `.protection .chosenCardType` -> permanent has protection from sorcery ONLY (not leaked instant)!
  let grantProtChosenTypeDef : CardDef := {
    name := "P55i3 ProtTypeGrant"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] }
        (.grantKeywords #[.protection .chosenCardType])
    ]
  }
  let grantProtChosenColorDef : CardDef := {
    name := "P55i3 ProtColorGrant"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] }
        (.grantKeywords #[.protection (.color .chosenOnSource)])
    ]
  }
  let instCardDef : CardDef := { name := "P55i3 Inst", types := #[.instant] }
  let sorcCardDef : CardDef := { name := "P55i3 Sorc", types := #[.sorcery] }
  let (gL6Prot0a, em1) := g0.allocObject grantProtChosenTypeDef p0 .battlefield (some p0) { chosenCardType := some .instant }
  let (gL6Prot0b, _) := gL6Prot0a.allocObject grantProtChosenTypeDef p0 .battlefield (some p0) { chosenCardType := some .sorcery }
  let gL6Prot1 := addPermanent gL6Prot0b bear p0 p0
  let targetBearId := (gL6Prot1.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  -- Strip `em1`'s abilities via Layer-6 continuous effect:
  let gL6Prot2 :=
    gL6Prot1.createEffect
      (.layered (.objects #[em1.id]) (.abilities {} .all) .indefinite)
      (cause := some testCause)
  let gL6ProtInst := insertObject gL6Prot2 instCardDef p1 .stack
  let gL6ProtSorc := insertObject gL6Prot2 sorcCardDef p1 .stack
  let instObj := (gL6ProtInst.objects.filter (·.zone == .stack)).back!
  let sorcObj := (gL6ProtSorc.objects.filter (·.zone == .stack)).back!
  -- Granting source's `chosenColor` (not target's `chosenColor`):
  let (gL6Col0a, _) := g0.allocObject grantProtChosenColorDef p0 .battlefield (some p0) { chosenColor := some .red }
  let (gL6Col0b, colBear) := gL6Col0a.allocObject bear p0 .battlefield (some p0) { chosenColor := some .blue }
  let gL6Col1 := addPermanent gL6Col0b redGoblinDef p1 p1
  let concreteL6ProtOk :=
    !gL6ProtInst.protectedFrom (gL6ProtInst.object! targetBearId) instObj &&
    gL6ProtSorc.protectedFrom (gL6ProtSorc.object! targetBearId) sorcObj &&
    gL6Col1.protectedFrom (gL6Col1.object! colBear.id) (gL6Col1.permanentsOf p1)[0]! &&
    grantProtChosenTypeDef.hasProtectionFromChosenCardType
  -- 3a(iv). Layer-7 `liveObjectHasExtraKeyword` parity for `.hasKeyword (.param .equip)`:
  let grantEquipAndBuffDef : CardDef := {
    name := "P55i3 EquipL6L7"
    types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .battlefield, pred := .all #[.hasType .artifact, .controlledBy .you] }
        (.grantKeywords #[.equip (.hasType .creature) (CostSpec.ofGeneric 2)]),
      .continuous none { zones := .battlefield, pred := .all #[.hasType .creature, .hasKeyword (.param .equip)] }
        (.modifyPT (.const 2) (.const 2))
    ]
  }
  let artCrDef : CardDef := {
    bear with name := "P55i3 ArtBear", types := #[.artifact, .creature]
  }
  let gL7Kw0 := addPermanent (addPermanent g0 artCrDef p0 p0) grantEquipAndBuffDef p0 p0
  let artBear := (gL7Kw0.permanentsOf p0)[0]!
  let layer7KwOk := gL7Kw0.power artBear == 4 && gL7Kw0.toughness artBear == 4
  -- 3a(v). `.turnHistory (.permanentLeftBattlefield pred)` matches `ZoneEvent.ceasedToExist`:
  let gCease0 := addPermanent g0 bear p1 p1
  let ceaseBearId := (gCease0.permanentsOf p1)[0]!.id
  let gCease1 := gCease0.ceaseToExist ceaseBearId (cause := some (.gameRule .playerLeftGame))
  let leftBfCond : Condition :=
    .turnHistory (.eventOccurredThisTurn { relation := .anyPlayer, pred := .any }
      (.permanentLeftBattlefield (.hasType .creature)))
  let ceasedToExistLeftBfOk :=
    EvalExpr.evalCondition gCease1 { controller := p0 } leftBfCond
  mustHold "3a_concreteL6Prot" concreteL6ProtOk &&
  mustHold "3.replay" (replayOk #[gL6Prot2]) &&
  mustHold "3a_layer7KwParity" layer7KwOk &&
  mustHold "3a_ceasedToExistLeftBf" ceasedToExistLeftBfOk &&
  mustHold "3.replay" (replayOk #[gCease1])

#guard
  -- 3b(i). Layer-5 `.characteristicDefining (.setColors cs)` across all zones & `EvalExpr.spellFaceView` CDAs:
  let blueCdaDef : CardDef := {
    name := "P55i3 BlueCda"
    manaCost := ManaCost.zero
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    staticAbilities := #[.characteristicDefining (.setColors { blue := true })]
  }
  let gCdaHand := insertObject g0 blueCdaDef p0 (.hand p0)
  let cdaHandObj := gCdaHand.object! (gCdaHand.player p0).hand.back!
  let cdaColorOk :=
    (gCdaHand.colors cdaHandObj).contains .blue &&
    (EvalExpr.viewColors gCdaHand (EvalExpr.spellFaceView gCdaHand cdaHandObj blueCdaDef p0 0)).contains .blue
  -- 3b(ii). `.otherSpellsManaValueThisTurn` opponent `ownFallback` (`st.controllerOf spell == some p`):
  let mv5Def : CardDef := {
    name := "P55i3 Mv5", manaCost := ManaCost.ofGeneric 5, types := #[.instant],
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gOppMv0 :=
    (insertObject g0 mv5Def p0 .stack).record
      (GameEvent.spellCast g0.turnNumber p1 { name := "Opp3", manaValue := 3 } (.hand p1))
  let stackMv5Id := (gOppMv0.objects.filter (·.zone == .stack)).back!.id
  let envMv5 : EvalEnv := { controller := p0, sourceId := some stackMv5Id }
  let oppOtherMv :=
    EvalExpr.evalValue gOppMv0 envMv5
      (.playerMetric .otherSpellsManaValueThisTurn (.matching .opponent .any))
  let oppOwnFallbackOk := oppOtherMv == 3
  -- 3b(iii). `Costs.actualPrintedManaCost?` matches MDFC `otherFace`:
  let backFaceDef : CardDef := {
    name := "P55i3 MdfcBack"
    manaCost := ManaCost.ofGenericAndColor 2 .green
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let mdfcDef : CardDef := {
    name := "P55i3 MdfcFront"
    manaCost := ManaCost.ofGeneric 5
    types := #[.creature]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    otherFace := some backFaceDef
  }
  let gMdfc0 := insertObject g0 mdfcDef p0 .exile
  let mdfcObj := (gMdfc0.objects.filter (·.zone == .exile)).back!
  let mdfcPrintedOk :=
    gMdfc0.actualPrintedManaCost? mdfcObj backFaceDef == some backFaceDef.manaCost
  -- 3b(iv). Copied stack spell `.targets` / `.targetsOf` LKI via `StackObjectEvent.copied` ancestry:
  let tgtBoltDef : CardDef := {
    name := "P55i3 TgtBolt"
    manaCost := { symbols := #[.colored .red] }
    types := #[.instant]
    spellAbility := some {
      effect := {
        targets := TargetSpec.creature
        body := .damage (.deal .this (.targetSlot 0) (.const 2))
      }
    }
  }
  let gCopy0 := addPermanent (insertObject (emptyHand g0 p0) tgtBoltDef p0 (.hand p0)) bear p1 p1
  let tgtBearId := (gCopy0.permanentsOf p1)[0]!.id
  let gCopy1 := gCopy0.addMana p0 (.colored .red) 1
  let gCopyProposed := mustApply gCopy1 p0 (.cast (gCopy1.player p0).hand.back!)
  let gCopyTargeted := mustApply gCopyProposed p0 (.target (.permanent tgtBearId))
  let gCopyCast := mustApply gCopyTargeted p0 .pay
  let origStackId := gCopyCast.stack.back!.objectId
  let (gCopy2, copyId?) := gCopyCast.copyStackSpellWithId (gCopyCast.object! origStackId) p0 (cause := some testCause)
  let copyId := copyId?.get!
  -- Move the copy off the stack so `.targets` / `.targetsOf` must use LKI:
  let gCopyGone := gCopy2.ceaseToExist copyId (cause := some (.gameRule .instantOrSorceryFinishedResolving))
  let copyTargetsLkiOk :=
    ((EvalExpr.evalObjects gCopyGone { controller := p0, sourceId := some copyId } (.targetsOf .this)).map (·.id?)) ==
      #[some tgtBearId]
  mustHold "3b_cdaColorAndSpellFaceView" cdaColorOk &&
  mustHold "3b_oppOwnFallback" oppOwnFallbackOk &&
  mustHold "3b_mdfcActualPrintedManaCost" mdfcPrintedOk &&
  mustHold "3b_copyTargetsLki" copyTargetsLkiOk &&
  mustHold "3.replay" (replayOk #[gCopyGone])

end Part21G3

end Phase55Item3EventAlignment

/-! ### Phase 55 Item 4a: Remaining non-card / bounced-token hand & graveyard guards
(discard deadlocks, CR 111.8 bypasses, infinite hand/graveyard mana, hand Behold, put-from-hand) -/
section Phase55Item4EventAlignment

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let g0 := emptyHand (emptyHand miniAfterDraw p0) p1

  -- Create a bounced token in `p0`'s hand (awaiting CR 704.5d SBA) and a dead token in `p0`'s graveyard:
  let tokDef : CardDef := {
    creature "P55i4 BouncedGoblin" ManaCost.empty #[.goblin] 1 1 with
    isToken := true
    activatedAbilities := #[
      -- Hand-discard mana ability (`Discard this card: Add {R}`):
      { ActivatedAbility.manaAbility (.fixedOne (.colored .red))
          (CostSpec.ofItems #[.discard (.exact 1) .self]) with activeZones := #[.hand] },
      -- Graveyard-exile mana ability (`Exile this card from your graveyard: Add {R}`):
      { ActivatedAbility.manaAbility (.fixedOne (.colored .red))
          (CostSpec.ofItems #[.exile (.exact 1) { zones := #[.graveyard], owner := .ofPlayer .you } .self]) with
        activeZones := #[.graveyard] }
    ]
  }
  let (gWithHandTok0, tokHandObj) := g0.createOneToken p0 tokDef (cause := some testCause)
  let (gWithHandTok, tokInHandId) := gWithHandTok0.move tokHandObj.id (.hand p0) none (cause := some testCause)
  let (gWithGyTok0, tokGyObj) := g0.createOneToken p0 tokDef (cause := some testCause)
  let (gWithGyTok, tokInGyId) := gWithGyTok0.move tokGyObj.id (.graveyard p0) none (cause := some testCause)

  -- 4a(i). Discard deadlock & CR 111.8 bypass guards:
  -- With ONLY a bounced token in hand, `beginDiscardCards`, `finishBeginRecruit`, `beginMayDiscardDraw`,
  -- `discardEntireHand`, and `discardFromHand` must NOT open a deadlocked prompt or discard the token!
  let gBeginDisc := gWithHandTok.beginDiscardCards #[p0] 1
  let gRecruit := gWithHandTok.finishBeginRecruit p0
  let gMayDiscDraw := gWithHandTok.beginMayDiscardDraw p0 1
  let gDiscAll := gWithHandTok.applyEffect p0 { body := .moveZone (.inZones (.handOf .you) .anyObject) .graveyard .discard } #[]
  let gDiscFromHand := gWithHandTok.discardFromHand p0 tokInHandId (cause := some testCause)
  let discardTokenGuardsOk :=
    gWithHandTok.discardableHandIds p0 == #[] &&
    gBeginDisc.pending == .none &&
    gRecruit.pending == .none &&
    gMayDiscDraw.pending == .none &&
    (gDiscAll.player p0).hand == #[tokInHandId] &&
    gDiscAll.pending == .none &&
    (gDiscFromHand.player p0).hand == #[tokInHandId] &&
    gDiscFromHand.pending == .none

  -- 4a(ii). Infinite free mana & illegal hand/graveyard self-removal activation guards:
  let handManaBlocked :=
    !(gWithHandTok.activateManaAbility p0 tokInHandId 0 #[.colored .red]).isOk
  let gyManaBlocked :=
    !(gWithGyTok.activateManaAbility p0 tokInGyId 1 #[.colored .red]).isOk
  let manaAbilityTokenGuardsOk := handManaBlocked && gyManaBlocked

  -- 4a(iii). Non-card hand Behold (CR 701.4) guard:
  -- With ONLY a Goblin token in hand (none on battlefield) and 0 mana, beholding a Goblin or paying {2} must NOT succeed!
  let beholdGobSpellDef : CardDef := {
    name := "P55i4 BeholdGoblin"
    manaCost := ManaCost.zero
    types := #[.sorcery]
    spellAbility := some {
      effect := Effect.gainLife 2
      additionalCosts := #[
        AdditionalCostSpec.mandatory (CostSpec.ofItems #[
          .or #[CostSpec.ofItems #[.behold .goblin], CostSpec.ofGeneric 2]
        ])
      ]
    }
  }
  let realGobCardDef : CardDef := creature "P55i4 RealGoblin" ManaCost.empty #[.goblin] 1 1
  let gBeholdTok0 := insertObject gWithHandTok beholdGobSpellDef p0 (.hand p0)
  let beholdSpellId := (gBeholdTok0.player p0).hand.back!
  let gBeholdReal := insertObject gBeholdTok0 realGobCardDef p0 (.hand p0)
  let beholdTokenGuardOk :=
    !gBeholdTok0.canPayAnnouncedAdditional p0 (gBeholdTok0.object! beholdSpellId) (gBeholdTok0.player p0).manaPool &&
    !gBeholdTok0.canPayAnnouncedAdditionalFromSources p0 (gBeholdTok0.object! beholdSpellId) &&
    gBeholdReal.canPayAnnouncedAdditional p0 (gBeholdReal.object! beholdSpellId) (gBeholdReal.player p0).manaPool &&
    gBeholdReal.canPayAnnouncedAdditionalFromSources p0 (gBeholdReal.object! beholdSpellId)

  mustHold "4a_discardTokenGuards" discardTokenGuardsOk &&
  mustHold "4a_manaAbilityTokenGuards" manaAbilityTokenGuardsOk &&
  mustHold "4a_beholdTokenGuard" beholdTokenGuardOk &&
  mustHold "4.replay"
    (replayOk #[gBeginDisc, gRecruit, gMayDiscDraw, gDiscAll, gDiscFromHand])

end Phase55Item4EventAlignment

end Mtg.Engine.EventTests.Shard3
