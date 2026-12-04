import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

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
  -- Face-up waiting under an already-open `.chooseReplacement` (both real sacrifice deferral and direct `.chooseReplacement`):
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
  mustHold "1b" (mustHold "1b_turnFaceUpOpenReplacementAndPreRecv"
      ((match gMorphSacPaused.pending with | .chooseReplacement q cs => q == p1 && cs.size == 2 | _ => false) &&
       (gMorphSacPaused.object! morphSacId).status.faceDown &&
       gMorphSacPaused.tasks.contains (.work (.finishTurnFaceUp p1 morphSacId)) &&
       gMorphSacDone.pending == .none &&
       gMorphSacDone.priority == p1 &&
       gMorphSacDone.proposedSpell.isNone &&
       !gMorphSacDone.hasProposalScope &&
       !(gMorphSacDone.object! morphSacId).status.faceDown &&
       gMorphOpenSoloStillPaused.pending == .chooseReplacement p0 #[] &&
       (gMorphOpenSoloStillPaused.object! morphCleanId).status.faceDown &&
       gMorphOpenSoloResumed.pending == .none &&
       gMorphOpenSoloResumed.priority == p1 &&
       !(gMorphOpenSoloResumed.object! morphCleanId).status.faceDown &&
       gMorphOpenOuterResumed.pending == .none &&
       gMorphOpenOuterResumed.priority == p2 &&
       !(gMorphOpenOuterResumed.object! morphCleanId).status.faceDown &&
       -- Queued legend morph under open `.chooseReplacement` opens `.chooseLegend p1` on resume:
       (match gMorphLegOpenSeqRun.pending with | .chooseLegend q _ _ => q == p1 | _ => false) &&
       gMorphLegOpenSeqRun.queuedPriorityRecipient? == some p1 &&
       -- Post-resume `priority` with enclosing `.driver (.receivePriority p2 .full)` and intermediate work:
       gMorphPreRecvRun.pending == .none &&
       gMorphPreRecvRun.priority == p2 &&
       gMorphPreOuterRun.pending == .none &&
       gMorphPreOuterRun.priority == p2 &&
       (gMorphPreOuterRun.player p0).life == (g4.player p0).life + 1)) &&
  mustHold "1.replay" (replayOk #[gMorphSacPaused]) &&
  mustHold "1.replay" (replayOk #[gMorphSacDone]) &&
  mustHold "1.replay" (replayOk #[gMorphOpenSoloStillPaused]) &&
  mustHold "1.replay" (replayOk #[gMorphOpenSoloResumed]) &&
  mustHold "1.replay" (replayOk #[gMorphOpenOuterResumed]) &&
  mustHold "1.replay" (replayOk #[gMorphLegOpenSeqRun]) &&
  mustHold "1.replay" (replayOk #[gMorphPreRecvRun]) &&
  mustHold "1.replay" (replayOk #[gMorphPreOuterRun])

#guard
  -- `.finishProposedSpellCosts`:
  -- (a) while `.chooseReplacement` is open, stepping ANY stage defers immediately
  --     without inspecting stage failures, sacrifice/discard costs, or morph status;
  -- (b) once `.chooseReplacement` is resolved (via `mustApply (.chooseReplacement ridA)`)
  --     or on non-replacement `.activateManaAbilities`, it clears `pending`, flips, and honors outer drivers;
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
  mustHold "1b" (mustHold "1b_finishProposedSpellCostsDeferAndPrefix"
      (-- `.finishProposedSpellCosts` deferred immediately while `.chooseReplacement` is open:
       gMorphLegPropOpenRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
       (gMorphLegPropOpenRun.object! morphLegId).status.faceDown &&
       gMorphLegPropOpenRun.tasks.back? == some (.work (.finishProposedSpellCosts .finalize true)) &&
       gMorphCleanPropOpenRun.pending == .chooseReplacement p0 #[ridA, ridB] &&
       (gMorphCleanPropOpenRun.object! morphCleanId).status.faceDown &&
       gMorphCleanPropOpenRun.tasks.back? == some (.work (.finishProposedSpellCosts .finalize true)) &&
       -- Once `.chooseReplacement` is resolved or on non-replacement `.activateManaAbilities`:
       !(gMorphLegPropResolved.object! morphLegId).status.faceDown &&
       gMorphLegPropResolved.proposedSpell.isNone &&
       !gMorphLegPropResolved.hasProposalScope &&
       (match gMorphLegPropResolved.pending with | .chooseLegend q _ _ => q == p1 | _ => false) &&
       gMorphLegPropResolved.queuedPriorityRecipient? == some p1 &&
       !(gMorphCleanPropResolved.object! morphCleanId).status.faceDown &&
       gMorphCleanPropResolved.proposedSpell.isNone &&
       !gMorphCleanPropResolved.hasProposalScope &&
       gMorphCleanPropResolved.pending == .none &&
       gMorphCleanPropResolved.priority == p1 &&
       gMorphCleanPropPayManaRun.pending == .none &&
       gMorphCleanPropPayManaRun.priority == p1 &&
       !(gMorphCleanPropPayManaRun.object! morphCleanId).status.faceDown &&
       gMorphCleanPropPayManaOuterRun.pending == .none &&
       gMorphCleanPropPayManaOuterRun.priority == p2 &&
       !(gMorphCleanPropPayManaOuterRun.object! morphCleanId).status.faceDown &&
       -- Enclosing driver and intermediate work preservation below `.proposalScope`:
       gMorphPropPrefixSelfRun.pending == .none &&
       gMorphPropPrefixSelfRun.priority == p2 &&
       gMorphPropPrefixOtherWorkRun.pending == .none &&
       gMorphPropPrefixOtherWorkRun.priority == p2 &&
       (gMorphPropPrefixOtherWorkRun.player p0).life == (g4.player p0).life + 1 &&
       gMorphPropOtherFaceUpThenRecvRun.pending == .none &&
       gMorphPropOtherFaceUpThenRecvRun.priority == p2)) &&
  mustHold "1.replay" (replayOk #[gMorphLegPropOpenRun]) &&
  mustHold "1.replay" (replayOk #[gMorphLegPropResolved]) &&
  mustHold "1.replay" (replayOk #[gMorphCleanPropOpenRun]) &&
  mustHold "1.replay" (replayOk #[gMorphCleanPropResolved]) &&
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

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let p3 : PlayerId := ⟨3⟩
  let g4 :=
    (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
      (.addPlayer { id := p3, name := "Jace" })
  let copy1Def : CardDef := { bear with name := "P53i2 CopyOne" }
  let copy2Def : CardDef := { bear with name := "P53i2 CopyTwo" }
  let embDef : CardDef := { name := "P53i2 Emb", types := #[.enchantment] }
  let relicDef : CardDef := { name := "P53i2 Relic", types := #[.artifact] }
  let exCardDef : CardDef := {
    name := "P53i2 ExiledSpell", manaCost := ManaCost.ofGeneric 1,
    types := #[.instant], spellAbility := some { effect := Effect.gainLife 1 }
  }

  -- 2a(i). Deduplicated deferred `.playFromExile` logs (`PostStep.logExpiredPlayFromExile`
  --        with `startEventIdx`, `containsDeferredPlayFromExile`, and `hasPlayFromExileLoggedInSlice`
  --        across intervening `.expired` events):
  let gPfe0 := insertObject (addPermanent g4 relicDef p0 p0) exCardDef p0 .exile
  let pfeRelicId := (gPfe0.permanentsOf p0)[0]!.id
  let pfeCardId := (gPfe0.objects.filter (·.zone == .exile)).back!.id
  let gPfe1 :=
    (gPfe0.createEffect (.permission (some p0) (.playFromExile pfeCardId { player := p0 }) (.whileSourceOnBattlefield pfeRelicId))
      (cause := some testCause)).createEffect
      (.permission (some p0) (.playFromExile pfeCardId { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let pfePreLogs := gPfe1.log.size
  -- Move relic away AND expire EOT so both playFromExile effects expire; flushing twice must not duplicate:
  let (gPfe2, _) := gPfe1.move pfeRelicId .exile none (cause := some testCause)
  let gPfe3 := gPfe2.expireEffectsByDuration (fun _ d => d == .untilEndOfTurn) (some testCause)
  let gPfe4 := gPfe3.flushPendingPfeCheck
  let pfeLogCount :=
    (gPfe4.log.extract pfePreLogs gPfe4.log.size).filter
      (·.endsWith "can no longer be played from exile") |>.size

  -- 2a(ii). Outer leave-game `.playFromExile` deferral: p1 owns TWO relics each granting `.playFromExile`
  --         on the same exiled card; when p1 leaves the game, only ONE expiry log is emitted!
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

  -- 2a(iii). `Core.expireLeavingObjectEffectsWithLogs` `.whileInZone` command emblem regression:
  --          Anchor permanent `ancId` has a `.whileInZone ancId .battlefield` command emblem `embId`
  --          granting BOTH control of opponent's bear (`tgtCtrlId`) to `p0` AND `.copy copy1Def` on
  --          `tgtCopyId` (stacked with `.copy copy2Def` `.whileInZone ancId .battlefield`).
  --          When `ancId` leaves battlefield, `embId` ceases, control reverts to `p1`, and stacked copy logs collapse!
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

  -- 2a(iv). Sibling emblems ending together in `ceaseEndingCommandEmblemsWhere` collapse stacked copy logs:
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

  -- 2a(v). Scoped `.copy` logs (`Core.restoreCopiesWhere` & `Turns.expireEffectsByDuration`):
  --        A scoped `.layered (.creaturesControlledBy p0) (.copy copy1Def) .untilEndOfTurn` expiring logs restoration!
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

  -- 2b(i). Non-bf/non-command `cmdInitSeeds` in `coDepartingIds`:
  --        An exiled card with a `.whileInZone exiledId .exile` command emblem includes the emblem!
  let gNonBfSeed0 := insertObject (insertObject g4 exCardDef p0 .exile) embDef p0 .command (some p0)
  let nbExId := (gNonBfSeed0.objects.filter (·.zone == .exile)).back!.id
  let nbEmbId := (gNonBfSeed0.objects.filter (·.zone == .command)).back!.id
  let gNonBfSeed1 :=
    gNonBfSeed0.createEffect (.gameRule (.commandEmblem nbEmbId) (.whileInZone nbExId .exile))
      (cause := some testCause)
  let nbCoDeps := gNonBfSeed1.coDepartingIds #[nbExId]

  -- 2b(ii). `Phasing.phaseInControlled` CR 702.26h orphaned indirect attachment timing:
  --         Host (controlled by p1) + Equipment (controlled by p0) phase out together;
  --         p1 concedes (host leaves game, orphaning the phased-out Equipment — sinceIdx advances
  --         to the host-departure event so it phases in on p0's untap)!
  let bladeDef : CardDef := { name := "P53i2 Blade", types := #[.artifact], subtypes := #[.equipment] }
  let gOrph0 := addPermanent (addPermanent g4 bear p1 p1) bladeDef p0 p0
  let orphHostId := (gOrph0.permanentsOf p1)[0]!.id
  let orphBladeId := (gOrph0.permanentsOf p0)[0]!.id
  let gOrph1 := gOrph0.attachSourceTo (gOrph0.object! orphBladeId) (gOrph0.object! orphHostId) (cause := some testCause)
  let gOrph2 := gOrph1.phaseOut (gOrph1.object! orphHostId) (cause := some testCause)
  let gOrph3 := mustApply gOrph2 p1 .concede
  let gOrph4 := gOrph3.phaseInControlled p0

  let item2Ok :=
    mustHold "2a_dedupPlayFromExileLog" (pfeLogCount == 1 && gPfe4.pendingPfeCheck.isEmpty) &&
    mustHold "2a_outerLeaveGamePlayFromExileSingleLog" (lpLogCount == 1) &&
    mustHold "2a_whileInZoneEmblemControlRevertsAndCopyCollapses"
      ((gWizAfter.findObject? wizEmbId).isNone &&
       gWizAfter.controllerOf (gWizAfter.object! wizCtrlId) == some p1 &&
       wizCopyEndLogs.size == 1 &&
       mentions wizCopyEndLogs[0]! copy2Def.name) &&
    mustHold "2a_siblingEmblemsCollapseCopyLogs"
      (sibCopyEndLogs.size == 1 && mentions sibCopyEndLogs[0]! copy2Def.name) &&
    mustHold "2a_scopedCopyExpireLogsBothCreatures"
      (scopedCopyEndLogs.size == 2) &&
    mustHold "2b_nonBfCmdInitSeedsInCoDeparting"
      (nbCoDeps.contains nbEmbId) &&
    mustHold "2b_orphanedIndirectAttachmentPhasesIn"
      ((gOrph4.findObject? orphBladeId).any (!·.status.phasedOut))

  mustHold "2.all" item2Ok &&
  mustHold "2.replay"
    (replayOk #[gPfe4, gLeavePfeAfter, gWizAfter, gSibAfter, gScopedAfter, gNonBfSeed1, gOrph4])

end Phase53Item2EventAlignment

section Phase53Item3EventAlignment

namespace Part19G3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g2 := miniAfterDraw

private def gBlkPh0 := addPermanent (addPermanent g2 bear p0 p0) bear p1 p1

private def atkId := (gBlkPh0.permanentsOf p0)[0]!.id

#guard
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
  -- 3a(ii). `Phasing.phaseOut` pre-host indirect attachment snapshots (CR 702.26g):
  --         Host has a static ability giving attached Equipment `Keyword.indestructible`,
  --         and phases out: indirect Equipment snapshot MUST retain host's static ability!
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
  -- Also test `Core.evalTriggerCond` co-phased `.attachedTo` + `.inZones .battlefield`,
  -- pre-departure `wt.source`, and Equip `.hasKeyword` on `isLkiSnapshot`:
  let coreCoPhasedEqOk :=
    gIndPhOut.evalTriggerCond p0 (some (gIndPhOut.object! indHostId)) none
      (.exists (.inZones .battlefield (.all #[.hasSubtype (.literal .equipment), .attachedTo .this])))
  let coreEquipKwLkiOk :=
    indEqLki.any fun lki =>
      gIndPhOut.evalTriggerCond p0 (some lki) none (.exists (.filter .this (.hasKeyword (.param .equip))))
  -- Pre-departure `wt.source` (non-phased-out object that already moved to graveyard):
  let (gDepSrc, _) := gInd1.move indEqId (.graveyard p0) none (cause := some testCause)
  let depEqObj := gInd1.object! indEqId
  let corePreDepFallbackOk :=
    gDepSrc.evalTriggerCond p0 (some depEqObj) none
      (.exists (.filter .this (.hasKeyword (.simple .indestructible))))
  -- 3a(iii). `Core.isAncestrySourceId` / `ancestryManaSpentOn` on phased-out Humility-stripped *Path of Ancestry*:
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
  -- 3a(iv). `Tokens.tokenBatchProbe` uses `noSourceSentinelId` (never `g.nextObjectId`):
  let probeTok := g2.tokenBatchProbe p0 bear
  -- 3a(v). `Damage.replaceDamage` LKI snapshot view:
  let redLkiSnap : EventObject := {
    id := some ⟨9991⟩, name := "P53i3 RedLki", owner := p0, controller := some p0,
    zone := .battlefield, types := #[.creature], colors := ColorSet.ofList [.red],
    power := some 3, toughness := some 3
  }
  let redLkiObj := Game.lkiEventObjectAsGameObject redLkiSnap
  let item3aOk :=
    mustHold "3a_lkiCombatWindowBlockedPhasedOut" (evalBlockedOk && coreBlockedOk) &&
    mustHold "3a_phaseOutPreHostIndirectAttachmentSnap"
      (indEqSnap?.any (fun s => s.keywords.contains Keyword.indestructible) &&
       coreCoPhasedEqOk && coreEquipKwLkiOk && corePreDepFallbackOk) &&
    mustHold "3a_ancestrySourceIdLkiNotPrinted" (!gPoaPhOut.isAncestrySourceId poaId) &&
    mustHold "3a_tokenBatchProbeSentinel" (probeTok.id == noSourceSentinelId) &&
    mustHold "3a_lkiSnapshotFlagSet" redLkiObj.isLkiSnapshot
  mustHold "3a" item3aOk &&
  mustHold "3.replay"
    (replayOk #[gBlkPhOut]) &&
  mustHold "3.replay"
    (replayOk #[gIndPhOut]) &&
  mustHold "3.replay"
    (replayOk #[gDepSrc]) &&
  mustHold "3.replay"
    (replayOk #[gPoaPhOut])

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
  -- Synthetic stack LKI with `eo.manaValue := 5`, `eo.chosenX := none`, reusing `xxId` (which has `chosenXOf? == some 3`):
  let synthStackLki := Game.lkiEventObjectAsGameObject {
    id := some xxId, name := xxSpellDef.name, owner := p0, controller := some p0,
    zone := .stack, types := #[.sorcery], manaValue := 5, chosenX := none
  }
  -- 3b(ii). Non-re-expanded `changeling` LKI in `Core.evalLayer4Full` & `EvalExpr.viewHasSubtype`:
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
  -- 3b(iii). `lkiEventObjectAsGameObject` DFC no double-swap & `retainsPrintedAbilities == some false`:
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
  -- 3b(iv). Public Layer-6/7 `isLkiSnapshot` guards (`evalLayer6`, `pumpOf`, `setBasePT`, `hasCantBeBlocked`):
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
  let item3bOk :=
    mustHold "3b_xxAndSyntheticStackManaValue"
      (gXx1.objectManaValue xxObj == 7 &&
       gXx1.objectManaValue noXObj == 2 &&
       staticXxMvOk &&
       gXx1.objectManaValue synthStackLki == 5) &&
    mustHold "3b_changelingLkiNoReExpansion" (evalL4NoExpand && viewNoExpand) &&
    mustHold "3b_lkiDfcNoDoubleSwapAndRetainsFalse"
      (dfcLkiObj.printed.name == backFaceDef.name &&
       dfcLkiObj.printed.activatedAbilities.isEmpty) &&
    mustHold "3b_publicLayer67LkiGuards"
      (gWithLiveBuffs.pumpOf pumpBearLki == (0, 0) &&
       gWithLiveBuffs.setBasePT pumpBearLki == none &&
       !gWithLiveBuffs.hasCantBeBlocked pumpBearLki &&
       (gWithLiveBuffs.evalLayer6 pumpBearLki).kw.isEmpty)
  mustHold "3b" item3bOk &&
  mustHold "3.replay"
    (replayOk #[gXx1]) &&
  mustHold "3.replay"
    (replayOk #[gWithLiveBuffs])

end Part19G3


end Phase53Item3EventAlignment

section Phase53Item4EventAlignment

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gBase := emptyHand miniAfterDraw p0

  -- 4a(v). `LandsAndMana.hasUsableNonPlainManaAbility` `.tapObjects` & Crew coupling:
  -- (a) Sole non-creature enchantment producing `{C}` AND required for `.custom (.tapObjects ..)`
  --     on a non-plain mana ability costing `{1}` + tap an untapped enchantment -> FALSE with 1, TRUE with 2!
  let manaEnchDef : CardDef := {
    name := "P53i4 ManaEnch", types := #[.enchantment]
    activatedAbilities := #[ActivatedAbility.manaAbility (.fixedOne .colorless)]
  }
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

  -- (b) Crew-coupled non-plain mana ability (`crewPower? := some 2` + `{1}` mana cost):
  --     Sole 2/2 mana dork CANNOT pay both `{1}` and Crew 2 -> FALSE with 1 dork, TRUE with 1 dork + Forest!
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

  -- 4b(i). Sneak-to-hand discard parity across `PriorityActions`, `Casting`, `LandsAndMana`, `Agent`:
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

  -- 4b(ii). `timingAllowsCast (card? := some o)` with Layer-3 text-changed self-flash:
  --         Card has "You may cast this spell as though it had flash if you control a Swamp";
  --         Layer-3 text change swaps Swamp -> Forest; p0 controls a Forest on opponent's turn -> canCastFrontFace == true!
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

  -- 4b(iii). `.behold` self-exclusion:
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

  -- 4b(iv). `Agent` `.tapObjects` exclusion in `Agent.choose`:
  --         Sole mana enchantment cannot pay BOTH `{1}` and `.tapObjects 1 (enchantment)` -> does NOT activate!
  --         With two mana enchantments -> DOES activate!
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

  let item4Ok :=
    mustHold "4a_nonPlainTapObjectsCoupling"
      (!gTapObj1.hasUsableNonPlainManaAbility p0 && gTapObj2.hasUsableNonPlainManaAbility p0) &&
    mustHold "4a_nonPlainCrewCoupling"
      (!gCrew1.hasUsableNonPlainManaAbility p0 && gCrew2.hasUsableNonPlainManaAbility p0) &&
    mustHold "4b_sneakToHandDiscardParity"
      (!gSnkChoicePrompt.additionalCostChoosesGeneric p0 snkChoiceProp &&
       snkTapPreserves &&
       gSnkChoiceDisc.pending == .resolutionChoice p0 (.payProposalCost snkChoiceProp.spellId .discardCard)) &&
    mustHold "4b_timingAllowsCastLayer3SelfFlash"
      (!canFlashBefore && canFlashAfter) &&
    mustHold "4b_beholdSelfExclusion"
      (!gBehold1.canPayAnnouncedAdditional p0 (gBehold1.object! bhId1) ManaPool.empty &&
       !gBehold1.canPayAnnouncedAdditionalFromSources p0 (gBehold1.object! bhId1) &&
       gBehold2.canPayAnnouncedAdditional p0 (gBehold2.object! bhId2) ManaPool.empty &&
       gBehold2.canPayAnnouncedAdditionalFromSources p0 (gBehold2.object! bhId2)) &&
    mustHold "4b_agentTapObjectsExclusion"
      (!isActivateArt (Agent.choose gAgTap1 p0) agArt1Id &&
       isActivateArt (Agent.choose gAgTap2 p0) agArt2Id)

  mustHold "4.all" item4Ok &&
  mustHold "4.replay"
    (replayOk #[
      gTapObj1, gTapObj2, gCrew1, gCrew2, gSnkChoicePrompt, gSnkChoiceMana, gSnkChoiceDisc,
      gFlashTextChanged, gBehold1, gBehold2, gAgTap1, gAgTap2 ])

end Phase53Item4EventAlignment

end Mtg.Engine.EventTests
