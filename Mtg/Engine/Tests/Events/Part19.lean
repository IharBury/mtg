import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander

-- Consolidated from Part19.lean
section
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
end

-- Consolidated from Part28b.lean
section
-- Merged from Part28e.lean
namespace Mtg.Engine.EventTests.Shard1_1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 62 Item 4: no-mana-cost `flashbackUntilEot` without `freeSelf`/`freeRG` stacking,
kicking Sneak/Beam-Me-Up & `announceAdditionalCost` Beam Me Up, `castSpell` stack-granted
Kicker/Gift/Teamwork/Impending, `proposedSpellKeywords` face-down Morph masking, `announceKicker`
precedence, `prop.origPerm` update on Morph/Impending, `isForcedWithoutManaCostProposal` on
`.alternative "pay life"`, Layer-6 `effectiveBeamMeUpCost?` & `canCastFrontFace`, `castFreeCopy`/
`castAsPartOfResolution` unpayable `payLifeEqualManaValue` & `extraGenericCost`/`anyMana`/`budget`,
tightened Widow/Moonstone/`mayCastExiledElseDamage`/`execStack .mayCastOrPlay`/`grantPlayPermToMoved`,
`maxCastManaValue?` across `applyKickerToProposed false`/`finishProposedSpellCosts`/`discardForDraw`
(`findObject?` safety)/`.mayCastCards` `impendingOk`/`Agent.choose` `.chooseX`, and
`.moonstoneMayExile`/`discardToMaxHandSize`/`.endStepGraveReturn` `isDiscardableCard` -/
section Phase62Item4EventAlignment

namespace Part28aG4

private def p0 : PlayerId := ⟨0⟩

private def g0 := emptyHand miniAfterDraw p0

-- 4b. `castSpell` stack-granted Kicker, `proposedSpellKeywords` face-down Morph masking,
--     `announceKicker` Kicker+Morph log precedence, `prop.origPerm` update on Morph/Impending,
--     and `isForcedWithoutManaCostProposal` on `.alternative "pay life"`!
private def plainSorcDef : CardDef := {
  name := "P62i4 PlainSorc", manaCost := ManaCost.ofGeneric 1, types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 1 }
}

-- Choosing Morph from exile updates `prop.origPerm` to `morphPerm` (preserving `anyMana`)!
private def morphOnlyDef : CardDef := {
  creature "P62i4 MorphOnly" (ManaCost.ofGeneric 5) #[.bear] 4 4 with
  keywords := #[.morph (CostSpec.ofGeneric 2)]
}

-- Free copy with `anyMana := true, extraGenericCost := 2` and `budget := 3` on `{X}{G}` spell:
private def xGreenDef : CardDef := {
  name := "P62i4 XGreen", manaCost := { symbols := #[.x, .colored .green] }, types := #[.sorcery]
  spellAbility := some { effect := Effect.gainLife 1 }
}

#guard
  -- 4a. No-mana-cost `flashbackUntilEot` without `freeSelf` stacking, kicking Beam Me Up,
  --     and `announceAdditionalCost` Beam Me Up!
  let noMcFreeDef : CardDef := {
    name := "P62i4 NoMcFree", manaCost := ManaCost.empty, types := #[.sorcery]
    staticAbilities := #[.costModifier none .thisSpell .alternativeFree]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let gNoMc0 := insertObject g0 noMcFreeDef p0 (.graveyard p0)
  let noMcId := (gNoMc0.player p0).graveyard.back!
  let gNoMcFb := gNoMc0.createEffect (ContinuousEffectSpec.flashbackUntilEot noMcId) (cause := some testCause)
  let thaliaTaxDef : CardDef := {
    name := "P62i4 ThaliaTax", types := #[.enchantment]
    staticAbilities := #[
      .costModifier none (.spells .any .anyObject) (.increaseGeneric (.const 1))
    ]
  }
  let gyStaticPlayDef : CardDef := {
    name := "P62i4 GyPlayLord", types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.play (.mayPlayFrom .you .graveyard (.hasType .sorcery) false))
    ]
  }
  let gNoMcFbTax := addPermanent gNoMcFb thaliaTaxDef p0 p0
  let noMcCastErr :=
    match gNoMcFb.apply p0 (.cast noMcId) with
    | .error _ => true
    | .ok _ => false
  let noMcTaxCastErr :=
    match gNoMcFbTax.apply p0 (.cast noMcId) with
    | .error _ => true
    | .ok _ => false
  let gNoMcStaticGyTax := addPermanent gNoMcFbTax gyStaticPlayDef p0 p0
  let gNoMcStaticGyProp := mustApply gNoMcStaticGyTax p0 (.cast noMcId)
  -- Kicking a Beam Me Up spell preserves Beam Me Up mana cost `{1}` + kicker `{2}` = `{3}` (NOT raw face `{5}` + `{2}`)!
  let kickBmuDef : CardDef := {
    name := "P62i4 KickBmu", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    keywords := #[.beamMeUp (CostSpec.ofGeneric 1), .kicker (CostSpec.ofGeneric 2)]
    spellAbility := some { effect := Effect.gainLife 2 }
  }
  let addCostBmuDef : CardDef := {
    name := "P62i4 AddCostBmu", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    keywords := #[.beamMeUp (CostSpec.ofGeneric 1)]
    spellAbility := some {
      effect := Effect.gainLife 2
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)]
    }
  }
  let gKBmu0 := addPermanent (insertObject g0 kickBmuDef p0 (.graveyard p0)) bear p0 p0
  let kbBearId := (gKBmu0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gKBmuProp := mustApply gKBmu0 p0 (.castWithBeamMeUp (gKBmu0.player p0).graveyard.back! kbBearId)
  let gKBmuKicked := mustApply gKBmuProp p0 (.announceKicker true)
  let gABmu0 :=
    insertObject (addPermanent (insertObject g0 addCostBmuDef p0 (.graveyard p0)) bear p0 p0)
      forest p0 (.hand p0)
  let abBearId := (gABmu0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let gABmuProp := mustApply gABmu0 p0 (.castWithBeamMeUp (gABmu0.player p0).graveyard.back! abBearId)
  let gABmuGen := mustApply gABmuProp p0 (.chooseAdditionalCost true)
  let fbAndBmuCostOk :=
    mustHold "4a_noMcEmpty" (gNoMcFb.playManaCost (gNoMcFb.object! noMcId) noMcFreeDef == ManaCost.empty) &&
    mustHold "4a_noMcFbBlocked"
      (!gNoMcFb.mayPlayFromGraveyard p0 (gNoMcFb.object! noMcId) &&
        !gNoMcFb.canCastFrontFace p0 (gNoMcFb.object! noMcId) &&
        noMcCastErr && noMcTaxCastErr) &&
    mustHold "4a_noMcStaticGyTax"
      (gNoMcStaticGyProp.proposedSpell.any (fun pr => pr.cost == ManaCost.ofGeneric 1)) &&
    mustHold "4a_kickBmu" (gKBmuKicked.proposedSpell.any (fun pr => pr.cost.manaValue == 3)) &&
    mustHold "4a_addCostBmu" (gABmuGen.proposedSpell.any (fun pr => pr.cost.manaValue == 3))
  mustHold "4a_fbAndBmuCost" fbAndBmuCostOk &&
  mustHold "4.replay"
    (replayOk #[gNoMcFb]) &&
  mustHold "4.replay"
    (replayOk #[gNoMcStaticGyProp]) &&
  mustHold "4.replay"
    (replayOk #[gKBmuKicked]) &&
  mustHold "4.replay"
    (replayOk #[gABmuGen])

#guard
  let stackKickLord : CardDef := {
    name := "P62i4 StackKickLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := .stack, pred := .hasType .sorcery }
        (.grantKeywords #[.kicker (CostSpec.ofGeneric 1)])
    ]
  }
  let gStKick0 := insertObject (addPermanent g0 stackKickLord p0 p0) plainSorcDef p0 (.hand p0)
  let gStKickProp := mustApply gStKick0 p0 (.cast (gStKick0.player p0).hand.back!)
  -- Face-down Morph spell whose front face has `.teamwork 2`: `proposedSpellKeywords` masks it!
  let morphTwDef : CardDef := {
    creature "P62i4 MorphTw" (ManaCost.ofGeneric 5) #[.bear] 4 4 with
    keywords := #[.morph (CostSpec.ofGeneric 2), .teamwork 2]
  }
  let gMTw0 := addPermanent (insertObject g0 morphTwDef p0 (.hand p0)) bear p0 p0
  let gMTwProp := mustApply gMTw0 p0 (.cast (gMTw0.player p0).hand.back!)
  let gMTwFaceDown := mustApply gMTwProp p0 (.announceAlternativeCast true)
  -- Spell with BOTH `.kicker` and `.morph`: Morph prompts first via `.chooseAlternativeCast`,
  -- declining Morph advances to `.chooseKicker`, and `announceKicker true` logs `"kicks the spell"`!
  let kickMorphDef : CardDef := {
    creature "P62i4 KickMorph" (ManaCost.ofGeneric 2) #[.bear] 2 2 with
    keywords := #[.kicker (CostSpec.ofGeneric 1), .morph (CostSpec.ofGeneric 2)]
  }
  let gKM0 := insertObject g0 kickMorphDef p0 (.hand p0)
  let gKMProp := mustApply gKM0 p0 (.cast (gKM0.player p0).hand.back!)
  let gKMDeclMorph := mustApply gKMProp p0 (.announceAlternativeCast false)
  let gKMAccept := mustApply gKMDeclMorph p0 (.announceKicker true)
  let gExM0 := insertObject g0 morphOnlyDef p0 .exile
  let exMId := (gExM0.objects.filter (·.zone == .exile)).back!.id
  let gExMPerm :=
    gExM0.createEffect (.permission (some p0) (.playFromExile exMId { player := p0, anyMana := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gExMProp := mustApply gExMPerm p0 (.cast exMId)
  let gExMMorph := mustApply gExMProp p0 (.announceAlternativeCast true)
  -- `.alternative "pay life"` (`castFreeCopy`) and forced resolution `.alternative "permission"`
  -- both set `isForcedWithoutManaCostProposal == true`:
  let gPayLifeM :=
    gExM0.createEffect
      (.permission (some p0) (.playFromExile exMId { player := p0, payLifeEqualManaValue := true, ignoreTiming := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gPayLifeMProp :=
    mustApply (gPayLifeM.change (.pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies #[exMId] 10 1))))) p0 (.cast exMId)
  let gPayLifeResProp := gPayLifeM.castAsPartOfResolution p0 exMId (withoutManaCost := false)
  let stackKwAndPermOk :=
    mustHold "4b_stKick" (gStKickProp.pending == .chooseKicker p0) &&
    mustHold "4b_mTwPending" (gMTwFaceDown.pending == .activateManaAbilities p0) &&
    mustHold "4b_mTwMasked" (!(gMTwFaceDown.proposedSpellKeywords gMTwFaceDown.proposedSpell.get!
        (gMTwFaceDown.object! gMTwFaceDown.proposedSpell.get!.spellId)).any (fun | .teamwork _ => true | _ => false)) &&
    mustHold "4b_kmMorphFirst" (gKMProp.pending == .chooseAlternativeCast p0 .morph && gKMDeclMorph.pending == .chooseKicker p0) &&
    mustHold "4b_kmLogKick" (gKMAccept.log.any (fun s => (s.splitOn "kicks the spell").length > 1)) &&
    mustHold "4b_kmNoFd" (!gKMAccept.log.any (fun s => (s.splitOn "casts the spell face down").length > 1) &&
      !(gKMAccept.object! gKMAccept.proposedSpell.get!.spellId).status.faceDown) &&
    mustHold "4b_exMMorphPerm" (gExMMorph.proposedSpell.any (fun pr => pr.origPerm.any (·.anyMana))) &&
    mustHold "4b_payLifeForced" (gPayLifeMProp.proposedSpell.any (gPayLifeMProp.isForcedWithoutManaCostProposal)) &&
    mustHold "4b_resPermForced" (gPayLifeResProp.proposedSpell.any (gPayLifeResProp.isForcedWithoutManaCostProposal))
  mustHold "4b_stackKwAndPerm" stackKwAndPermOk &&
  mustHold "4.replay"
    (replayOk #[gStKickProp]) &&
  mustHold "4.replay"
    (replayOk #[gMTwFaceDown]) &&
  mustHold "4.replay"
    (replayOk #[gKMAccept]) &&
  mustHold "4.replay"
    (replayOk #[gExMMorph]) &&
  mustHold "4.replay"
    (replayOk #[gPayLifeMProp])

#guard
  -- 4c. Layer-6 `effectiveBeamMeUpCost?` & `canCastFrontFace` Beam-Me-Up-only graveyard rejection!
  let bmuGrantorDef : CardDef := {
    name := "P62i4 BmuLord", types := #[.enchantment]
    staticAbilities := #[
      .continuous none { zones := { zones := #[.graveyard], owner := .ofPlayer .you }, pred := .hasType .sorcery }
        (.grantKeywords #[.beamMeUp (CostSpec.ofGeneric 2)])
    ]
  }
  let gBmuL6 := insertObject (addPermanent g0 bmuGrantorDef p0 p0) plainSorcDef p0 (.graveyard p0)
  let bmuL6Id := (gBmuL6.player p0).graveyard.back!
  let bmuL6Obj := gBmuL6.object! bmuL6Id
  -- PR #726 review (Comment 4): an active `.playFromExile` permission must NOT make
  -- `canCastFrontFace` authorize a printed front-face cast from the graveyard!
  let gBmuL6ExPerm :=
    gBmuL6.createEffect
      (.permission (some p0) (.playFromExile bmuL6Id { player := p0 }) .untilEndOfTurn)
      (cause := some testCause)
  let bmuL6ExPermCastErr :=
    match gBmuL6ExPerm.apply p0 (.cast bmuL6Id) with
    | .error _ => true
    | .ok _ => false
  let beamMeUpL6Ok :=
    (gBmuL6.effectiveBeamMeUpCost? p0 bmuL6Obj).any (fun c => c.mana == ManaCost.ofGeneric 2) &&
    gBmuL6.mayPlayFromGraveyard p0 bmuL6Obj &&
    !gBmuL6.canCastFrontFace p0 bmuL6Obj &&
    gBmuL6ExPerm.mayPlayFromGraveyard p0 (gBmuL6ExPerm.object! bmuL6Id) &&
    !gBmuL6ExPerm.canCastFrontFace p0 (gBmuL6ExPerm.object! bmuL6Id) &&
    bmuL6ExPermCastErr
  mustHold "4c_beamMeUpL6" beamMeUpL6Ok &&
  mustHold "4.replay"
    (replayOk #[gBmuL6]) &&
  mustHold "4.replay"
    (replayOk #[gBmuL6ExPerm])

#guard
  -- 4d. `castDuringResolution` / `castAsPartOfResolution` unpayable `payLifeEqualManaValue`
  --     rejection + `extraGenericCost`/`anyMana`/`budget`, plus tightened Widow / Moonstone /
  --     `mayCastOrPlay` (`castNow := true`) / `grantPlayPermToMoved`!
  let mv5SorcDef : CardDef := {
    name := "P62i4 MvFive", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gLowLifePre := (insertObject g0 mv5SorcDef p0 (.hand p0)).loseLife p0 18
  let (gLowLife0, lowExId) :=
    gLowLifePre.move (gLowLifePre.player p0).hand.back! .exile none (isCopy := some true) (cause := some testCause)
  let gLowLifePerm :=
    gLowLife0.createEffect
      (.permission (some p0) (.playFromExile lowExId { player := p0, payLifeEqualManaValue := true, ignoreTiming := true })
        .untilEndOfTurn) (cause := some testCause)
  let gLowResCast := gLowLifePerm.castAsPartOfResolution p0 lowExId (withoutManaCost := false)
  let gLowCopyPrompt := gLowLifePerm.change (.pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies #[lowExId] 10 1))))
  let lowCopyErr :=
    match gLowCopyPrompt.apply p0 (.cast lowExId) with | .error _ => true | .ok _ => false
  let gLowMayCards :=
    gLowLifePerm.change (.pending (.resolutionChoice p0 (.castDuringResolution {
      eligible := #[lowExId]
      withoutPaying := false
      exileInstantSorceryInstead := false
    })))
  let lowMayCardsErr :=
    match gLowMayCards.apply p0 (.cast lowExId) with | .error _ => true | .ok _ => false
  let gFreeTax0 := insertObject g0 xGreenDef p0 .exile
  let ftExId := (gFreeTax0.objects.filter (·.zone == .exile)).back!.id
  let gFreeTaxPerm :=
    gFreeTax0.createEffect
      (.permission (some p0) (.playFromExile ftExId
        { player := p0, withoutManaCost := true, anyMana := true, extraGenericCost := 2, ignoreTiming := true })
        .untilEndOfTurn) (cause := some testCause)
  let gFreeTaxCast :=
    mustApply (gFreeTaxPerm.change (.pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies #[ftExId] 3 1))))) p0 (.cast ftExId)
  -- `grantPlayPermToMoved` with `maxCasts? == some 0` skips grant; Morph-land gets cast perm!
  let morphLandDef : CardDef := {
    name := "P62i4 MorphLand", manaCost := ManaCost.empty, types := #[.land]
    keywords := #[.morph (CostSpec.ofGeneric 2)]
  }
  let gZeroGrant :=
    (insertObject g0 plainSorcDef p0 (.hand p0)).applyUnified p0
      { body := .moveZone (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject) .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfTurn, maxCasts? := some 0 } } } #[]
  let gMorphLandGrant :=
    (insertObject g0 morphLandDef p0 (.hand p0)).applyUnified p0
      { body := .moveZone (.inZones { zones := #[.hand], owner := .ofPlayer .you } .anyObject) .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfTurn, landsAllowed := false } } } #[]
  -- `mayCastOrPlay` (`castNow := true`) threads `maxMv?`:
  let gElseMaxMv :=
    (insertObject g0 xGreenDef p0 .exile).applyUnified p0
      { body := .bind ⟨3⟩
          (.stack (.mayCastOrPlay (.inZones { zones := #[.exile], owner := .any } .anyObject)
            { duration := .untilEndOfTurn, landsAllowed := false, freeCast := false,
              castNow := true,
              maxTotalManaValue? := some (.const 3) }))
          (.ifCond (.not (.stepSucceeded ⟨3⟩))
            (.damage (.deal .this (.players (.matching .opponent .any)) (.const 2) {}))
            .noop) } #[]
  let copyAndGrantSpecsOk :=
    gLowResCast.pending == .none && gLowResCast.stack.isEmpty &&
    lowCopyErr && lowMayCardsErr &&
    gFreeTaxCast.proposedSpell.any (fun pr =>
      pr.cost == ManaCost.ofGeneric 2 &&
      pr.origPerm.any (fun pm => pm.anyMana && pm.extraGenericCost == 2) &&
      pr.maxCastManaValue? == some 3) &&
    !(gZeroGrant.activeEffects.any fun (_, s) => match s with | .permission _ (.playFromExile _ _) _ => true | _ => false) &&
    (gMorphLandGrant.activeEffects.any fun (_, s) => match s with | .permission _ (.playFromExile _ _) _ => true | _ => false) &&
    (match gElseMaxMv.pending with | .resolutionChoice _ (.castDuringResolution { maxManaValue? := some 3, .. }) => true | _ => false)
  mustHold "4d_copyAndGrantSpecs" copyAndGrantSpecsOk &&
  mustHold "4.replay"
    (replayOk #[gFreeTaxCast]) &&
  mustHold "4.replay"
    (replayOk #[gZeroGrant]) &&
  mustHold "4.replay"
    (replayOk #[gMorphLandGrant])

#guard
  -- 4e. `maxCastManaValue?` across `applyKickerToProposed false`, `finishProposedSpellCosts`,
  --     `discardForDraw` (`findObject?` safety), `castDuringResolution` `impendingOk`, and `Agent.choose` `.chooseX`!
  let gMorphMax3 :=
    (insertObject g0 morphOnlyDef p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let mm3Id := (gMorphMax3.objects.filter (·.zone == .exile)).back!.id
  let gMorphMax3Prompt :=
    gMorphMax3.change (.pending (.resolutionChoice p0 (.castDuringResolution {
      eligible := #[mm3Id]
      withoutPaying := false
      maxManaValue? := some 3
      acceptSingle := true
    })))
  let gMorphMax3Prop :=
    match gMorphMax3Prompt.apply p0 (.cast mm3Id) with
    | .ok g => g
    | .error e => panic! s!"gMorphMax3Prop failed: {e}"
  let declineFrontOverMaxErr :=
    match gMorphMax3Prop.apply p0 (.announceAlternativeCast false) with | .error _ => true | .ok _ => false
  -- `discardForDraw` missing `prop.spellId` reverses cleanly without panicking on `g.object!`!
  let discSpellDef : CardDef := {
    name := "P62i4 DiscSpell", manaCost := ManaCost.zero, types := #[.sorcery]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.discardCardOrPayGeneric 2)]
    }
  }
  let gDiscSafe0 := insertObject (insertObject g0 forest p0 (.hand p0)) discSpellDef p0 (.hand p0)
  let discForestId := (gDiscSafe0.player p0).hand[0]!
  let gDiscProp := mustApply (mustApply gDiscSafe0 p0 (.cast (gDiscSafe0.player p0).hand.back!)) p0 (.chooseAdditionalCost false)
  let gDiscPay := mustApply gDiscProp p0 .pay
  let discSpellId := gDiscPay.proposedSpell.get!.spellId
  let discSpellSnap := gDiscPay.snapshot (gDiscPay.object! discSpellId)
  let gDiscMissingSpell := gDiscPay.record (GameEvent.ceasedToExist gDiscPay.turnNumber discSpellSnap (cause := testCause))
  let gDiscReversed := mustApply gDiscMissingSpell p0 (.discard discForestId)
  -- `castDuringResolution` `defaultChoiceAction` rejects Impending whose front-face MV exceeds `maxMv?`:
  let impMv5Def : CardDef := {
    creature "P62i4 ImpMv5" (ManaCost.ofGeneric 5) #[.avatar] 5 5 with
    types := #[.enchantment, .creature]
    keywords := #[.impending 4 (CostSpec.ofGeneric 1)]
  }
  let gImpMax3 :=
    (insertObject g0 impMv5Def p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }, { mana := .colorless }])
  let impMax3Id := (gImpMax3.objects.filter (·.zone == .exile)).back!.id
  let impMax3Default :=
    defaultChoiceAction gImpMax3 p0 (.castDuringResolution {
      eligible := #[impMax3Id]
      withoutPaying := false
      exileInstantSorceryInstead := false
      maxManaValue? := some 3
      defaultTryCast := true
      agentTryCast := true
    })
  -- `Agent.choose` `.chooseX` clamps `X` to `maxCastManaValue?`!
  let gAgentX0 :=
    (insertObject g0 xGreenDef p0 .exile).record
      (GameEvent.manaAdded g0.turnNumber p0
        #[{ mana := .colored .green }, { mana := .colorless }, { mana := .colorless },
          { mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let axId := (gAgentX0.objects.filter (·.zone == .exile)).back!.id
  let gAgentXProp :=
    match (gAgentX0.change (.pending (.resolutionChoice p0 (.castDuringResolution {
      eligible := #[axId]
      withoutPaying := false
      maxManaValue? := some 3
      acceptSingle := true
    })))).apply p0 (.cast axId) with
    | .ok g => g
    | .error e => panic! s!"gAgentXProp failed: {e}"
  let agentXPick? := Agent.choose gAgentXProp p0
  let maxMvSafetyOk :=
    declineFrontOverMaxErr &&
    gDiscReversed.proposedSpell.isNone && gDiscReversed.pending == .none &&
    (match impMax3Default with | .decline => true | _ => false) &&
    (match agentXPick? with
     | some (.chooseX x) => x ≤ 2 && (gAgentXProp.apply p0 (.chooseX x)).isOk
     | _ => false)
  mustHold "4e_maxMvSafety" maxMvSafetyOk &&
  mustHold "4.replay"
    (replayOk #[gDiscReversed])

#guard
  -- 4f. Moonstone optional exile, `discardToMaxHandSize`/`discardCleanupIds`, and `.endStepGraveReturn`
  --     all enforce `isDiscardableCard`!
  let (gTokGy0, gyTokObj) := g0.createOneToken p0 bear (cause := some testCause)
  let (gTokGy, gyTokId) := gTokGy0.move gyTokObj.id (.graveyard p0) none (cause := some testCause)
  let gMoonstoneTok :=
    gTokGy.runInstruction { controller := p0, triggerSubjectId := some gyTokId }
      (.optional .you none
        (.moveZone .triggerSubject .exile .exile
          { grantPlayPerm? := some { duration := .untilEndOfNextTurnOf .you, landsAllowed := true } })
        .noop)
  let moonstoneTokErr :=
    gMoonstoneTok.pending == .none &&
    !gMoonstoneTok.objects.any (·.zone == .exile) &&
    gMoonstoneTok.log.any (·.contains "no longer in your graveyard")
  let gEndStepTokRet := gTokGy.resolveDelayedTrigger p0 (.endStepGraveReturn gyTokId p0) testCause
  -- 7 real cards + 1 token in hand (hand size limit 7): `discardToMaxHandSize` discards 0 cards!
  let gHand7Real := Id.run do
    let mut g := g0
    for _ in [0:7] do
      g := insertObject g forest p0 (.hand p0)
    return g
  let (gHand7PlusTok0, hTokObj) := gHand7Real.createOneToken p0 bear (cause := some testCause)
  let (gHand7PlusTok, _) := gHand7PlusTok0.move hTokObj.id (.hand p0) none (cause := some testCause)
  let gAfterCleanup := gHand7PlusTok.discardToMaxHandSize
  let discardableCardOk :=
    moonstoneTokErr &&
    !(gEndStepTokRet.permanentsOf p0).any (·.printed.isToken) &&
    (gHand7PlusTok.player p0).hand.size == 8 &&
    (gAfterCleanup.player p0).hand.size == 8 &&
    (gAfterCleanup.player p0).graveyard.isEmpty
  mustHold "4f_discardableCard" discardableCardOk &&
  mustHold "4.replay"
    (replayOk #[gEndStepTokRet]) &&
  mustHold "4.replay"
    (replayOk #[gAfterCleanup])

end Part28aG4


end Phase62Item4EventAlignment

/-! ### Phase 5 Review Regression: `stopDepth` tracking across bottom-driver insertions & prefix edits -/
section Phase5StopDepthRegression

namespace Part28aG5

private def p0 : PlayerId := ⟨0⟩

private def g0 := miniAfterDraw

private def fA : TaskFrame := .work (.logMessage "outer-A")

private def fB : TaskFrame := .work (.logMessage "outer-B")

private def gAB := g0.changes #[.pushTask fA, .pushTask fB]

private def expectedAB := #[.driver (.receivePriority p0), fA, fB]

#guard
  -- 1. `finishPostCast`, `finishPostLoyaltyActivated`, and `completeTurnFaceUp` with
  --    pre-existing `[A, B]` (no control owner) insert `.driver (.receivePriority p0)`
  --    at index 0 without popping `B`!
  let gPostCast := gAB.finishPostCast p0 (grantPriority := true)
  let gPostLoy := gAB.finishPostLoyaltyActivated p0 "TestSrc"
  let gFaceDown0 := insertObject gAB bear p0 (.hand p0)
  let fdHandId := (gFaceDown0.player p0).hand.back!
  let (gFaceDown1, fdId) :=
    gFaceDown0.move fdHandId .battlefield (some p0) (faceDown? := some true) (cause := some testCause)
  let gFaceUp := gFaceDown1.completeTurnFaceUp p0 fdId
  let postCastNoPopOk :=
    gPostCast.tasks == expectedAB &&
    !gPostCast.log.contains "outer-B" &&
    !gPostCast.log.contains "outer-A" &&
    gPostLoy.tasks == expectedAB &&
    !gPostLoy.log.contains "outer-B" &&
    gFaceUp.tasks == expectedAB &&
    !gFaceUp.log.contains "outer-B"
  -- 2. Nested `runUntilIdleOrPrompt` (`stopDepth = 2`) where a popped frame above `stopDepth`
  --    calls `ensureControlOwner` (`.insertTask 0 (.driver (.receivePriority p0))`):
  --    `stop` must shift `2 -> 3` so `B` (now at index 2) is NOT popped!
  let gMidInsert0 := gAB.pushTask (.work (.finishBecomeCast p0 ⟨99999⟩ true))
  let gMidInsert := gMidInsert0.runUntilIdleOrPrompt 2
  let midInsertNoPopOk :=
    gMidInsert.tasks == expectedAB &&
    !gMidInsert.log.contains "outer-B" &&
    !gMidInsert.log.contains "outer-A"
  -- 3. `runTurnStep` on `[A, .proposalScope .., B]` where `.beginStep .upkeep` clears
  --    the proposal scope below `base` without popping `B` or `A`:
  let gTurn0 := ((g0.pushTask fA).pushProposalScope p0 (.spell false)).pushTask fB
  let gTurn1 := gTurn0.runTurnStep (.beginStep .upkeep)
  let turnStopOk :=
    gTurn1.tasks == #[fA, fB] &&
    !gTurn1.log.contains "outer-B" &&
    !gTurn1.log.contains "outer-A"
  mustHold "p5_postCastNoPop" postCastNoPopOk &&
  mustHold "p5.replay"
    (replayOk #[gPostCast]) &&
  mustHold "p5.replay"
    (replayOk #[gPostLoy]) &&
  mustHold "p5.replay"
    (replayOk #[gFaceUp]) &&
  mustHold "p5_midInsertNoPop" midInsertNoPopOk &&
  mustHold "p5.replay"
    (replayOk #[gMidInsert]) &&
  mustHold "p5_turnStop" turnStopOk &&
  mustHold "p5.replay"
    (replayOk #[gTurn1])

#guard
  -- 4. Direct live `Game.taskStopDepths` / `withProtectedTaskPrefix` / `pushStopDepth`
  --    semantics across `.insertTask`, `.clearProposalScope`, and nested clamping:
  let (gShiftIns, stopIns, _) := gAB.withProtectedTaskPrefix fun g =>
    (g.change (.insertTask 0 (.driver .finishResolution)), ())
  let (gShiftAt, stopAt, _) := gAB.withProtectedTaskPrefix fun g =>
    (g.change (.insertTask 2 (.work (.logMessage "above-stop"))), ())
  let gShiftScope0 := (gAB.pushProposalScope p0 (.spell false)).pushTask (.work (.logMessage "top"))
  let (gShiftScope1, stopScopeBelow, _) :=
    let g1 := (gShiftScope0.pushStopDepth 3).change .clearProposalScope
    (g1.popStopDepth, g1.activeStopDepth, ())
  let (gShiftScope2, stopScopeAt, _) :=
    let g1 := (gShiftScope0.pushStopDepth 2).change .clearProposalScope
    (g1.popStopDepth, g1.activeStopDepth, ())
  let clampStop := ((gAB.pushStopDepth 2).pushStopDepth 0).activeStopDepth
  let liveStopDepthOk :=
    stopIns == 3 && gShiftIns.taskStopDepths.isEmpty &&
    stopAt == 2 && gShiftAt.taskStopDepths.isEmpty &&
    stopScopeBelow == 2 && gShiftScope1.taskStopDepths.isEmpty &&
    stopScopeAt == 2 && gShiftScope2.taskStopDepths.isEmpty &&
    clampStop == 2
  mustHold "p5_liveStopDepth" liveStopDepthOk

#guard
  -- 5. Proposal reversal inside nested `runUntilIdleOrPrompt 2` across checkpoint event
  --    truncation (`g.events.size < preStepEvIdx`):
  --    (a) `shouldDrain == true` via `.finishBecomeCast` whose spell left the stack:
  --        `reverseProposedSpell?` must drain only to `activeStopDepth` (shifted `2 -> 3`
  --        by `ensureControlOwner`) and leave `[receivePriority, A, B]` intact;
  --    (b) `shouldDrain == false` with a pre-proposal open prompt (`Pending.chooseX`):
  --        checkpoint truncation + `ensureControlOwner` still shifts `activeStopDepth`
  --        from `2` to `3` so clearing the prompt and resuming never pops `B`.
  let gPropBase := insertObject gAB bear p0 (.hand p0)
  let propBearObj := gPropBase.object! (gPropBase.player p0).hand.back!
  let missingProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.ofGeneric 2
    spellId := ⟨99999⟩
    original := propBearObj
  }
  let gRevDrain0 :=
    ((((gPropBase.pushProposalScope p0 (.spell false)).change (.proposedSpell (some missingProp))).logMsg
      "speculative-1").logMsg "speculative-2").pushTask (.work (.finishBecomeCast p0 ⟨99999⟩ true))
  let gRevDrain := gRevDrain0.runUntilIdleOrPrompt 2
  let gRevOpenBase := gPropBase.change (.pending (.chooseX p0))
  let gRevOpen0 :=
    ((((gRevOpenBase.pushProposalScope p0 (.spell false)).changes
      #[.pending .none, .proposedSpell (some missingProp)]).logMsg
      "speculative-open-1").logMsg "speculative-open-2")
  let gRevOpenMid := (gRevOpen0.pushStopDepth 2).reverseProposedSpell (resumeContinuation := true)
  let revOpenMidStop := gRevOpenMid.activeStopDepth
  let gRevOpenResumed :=
    ((gRevOpenMid.change (.pending .none)).runUntilIdleOrPrompt gRevOpenMid.activeStopDepth).popStopDepth
  let gRevOpenViaLoop :=
    (gRevOpen0.pushTask (.work (.finishBecomeCast p0 ⟨99999⟩ true))).runUntilIdleOrPrompt 2
  let revTruncAndNestedDrainOk :=
    gRevDrain.events.size < gRevDrain0.events.size &&
    gRevDrain.proposedSpell.isNone &&
    gRevDrain.pending == .none &&
    gRevDrain.tasks == expectedAB &&
    gRevDrain.taskStopDepths.isEmpty &&
    !gRevDrain.log.contains "outer-B" &&
    !gRevDrain.log.contains "outer-A" &&
    gRevOpenMid.events.size < gRevOpen0.events.size &&
    gRevOpenMid.pending == .chooseX p0 &&
    revOpenMidStop == 3 &&
    gRevOpenResumed.tasks == expectedAB &&
    gRevOpenResumed.taskStopDepths.isEmpty &&
    !gRevOpenResumed.log.contains "outer-B" &&
    !gRevOpenResumed.log.contains "outer-A" &&
    gRevOpenViaLoop.pending == .chooseX p0 &&
    gRevOpenViaLoop.tasks == expectedAB &&
    gRevOpenViaLoop.taskStopDepths.isEmpty &&
    !gRevOpenViaLoop.log.contains "outer-B"
  mustHold "p5_revTruncAndNestedDrain" revTruncAndNestedDrainOk &&
  mustHold "p5.replay"
    (replayOk #[gRevDrain]) &&
  mustHold "p5.replay"
    (replayOk #[gRevOpenResumed]) &&
  mustHold "p5.replay"
    (replayOk #[gRevOpenViaLoop])

end Part28aG5


end Phase5StopDepthRegression

/-!
## Phase 6 — CR 800.4 `collectPlayersChoice` leave-the-game regressions

Verify that `Core.deliverInterpDecline` preserves a lone `collectPlayersChoice`
frame when `ctx.controller` (who is currently being prompted) leaves the game:
later living players are still prompted and previously chosen creatures / wheel
accepts are still carried out (CR 800.4 only skips the player who left).
-/
section Phase6CollectPlayersLeaveRegression

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g3 := miniThreePlayer

  -- 1. `Effect.triggerEachPlayerSacrificesCreature` across `#[p0, p1, p2]` where `p0` (`ctx.controller` & `cur`) concedes:
  --    `p0` is skipped, `p1` is prompted next, then `p2`, and both `p1`'s and `p2`'s creatures are sacrificed.
  let gSac0 :=
    addPermanent (addPermanent (addPermanent g3 bear p0 p0) bear p1 p1) bear p2 p2
  let b1 := (gSac0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let b2 := (gSac0.permanentsOf p2).find? (·.name == bear.name) |>.get!.id
  let gSacAsk := gSac0.applyEffect p0 Effect.triggerEachPlayerSacrificesCreature #[]
  let gSacP0Left := mustApply gSacAsk p0 .concede
  let gSacP1Chose := mustApply gSacP0Left p1 (.sacrifice b1)
  let gSacDone := mustApply gSacP1Chose p2 (.sacrifice b2)
  let beginSacAdvanceOk :=
    (match gSacP0Left.pending with | .resolutionChoice q (.chooseObjects ..) => q == p1 | _ => false) &&
    (match gSacP1Chose.pending with | .resolutionChoice q (.chooseObjects ..) => q == p2 | _ => false) &&
    gSacDone.pending == .none &&
    (gSacDone.findObject? b1).isNone &&
    (gSacDone.findObject? b2).isNone

  -- 2. Lone `collectPlayersChoice (.sacrificeCreatures ..)` where `p2` already chose `b2`
  --    and `p0` (`ctx.controller` & `cur`, `rest = #[]`) concedes: `b2` must still be sacrificed!
  let gSacPaid0 :=
    addPermanent (addPermanent g3 bear p0 p0) bear p2 p2
  let spB0 := (gSacPaid0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let spB2 := (gSacPaid0.permanentsOf p2).find? (·.name == bear.name) |>.get!.id
  let gSacPaidAsk :=
    (gSacPaid0.pushTask (.interp {
      ctx := { controller := p0 }
      queue := #[]
      stack := #[.collectPlayersChoice (.sacrificeCreatures (.hasType .creature)) (some p0) #[] #[(p2, #[spB2])]]
    })).beginResolutionChoice p0
      (.chooseObjects {
        candidates := #[spB0]
        prompt := "sacrifice a creature"
        policy := .range 1 1 false
        defaultPick := .first 1
        action := .resumeInterp
        acceptSacrificeAlias := true
        liveZone? := some .battlefield
      })
      "must sacrifice a creature"
  let gSacPaidDone := mustApply gSacPaidAsk p0 .concede
  let storedSacPaidOk :=
    gSacPaidDone.pending == .none &&
    (gSacPaidDone.findObject? spB2).isNone &&
    (gSacPaidDone.player p2).graveyard.any (fun id => (gSacPaidDone.object! id).name == bear.name)

  -- 3. Lone `collectPlayersChoice (.mayWheel 2)` where `p2` already accepted, `p0` (`ctx.controller` & `cur`)
  --    concedes, and `p1` is in `rest`: `p1` is prompted next, and after `p1` declines `p2` still wheels!
  let gWh0 := insertObject g3 bear p2 (.hand p2)
  let p2HandBefore := (gWh0.player p2).hand.size
  let p1HandBefore := (gWh0.player p1).hand.size
  let gWhAsk :=
    (gWh0.pushTask (.interp {
      ctx := { controller := p0 }
      queue := #[]
      stack := #[.collectPlayersChoice (.mayWheel 2) (some p0) #[p1] #[(p2, #[])]]
    })).beginResolutionChoice p0
      (.chooseBool "may discard your hand and draw 2 cards (accept), or decline" (defaultAns := .decline))
      "may wheel"
  let gWhP0Left := mustApply gWhAsk p0 .concede
  let gWhDone := mustApply gWhP0Left p1 .decline
  let wheelResumeOk :=
    (match gWhP0Left.pending with | .resolutionChoice q (.chooseBool ..) => q == p1 | _ => false) &&
    gWhDone.pending == .none &&
    (gWhDone.player p1).hand.size == p1HandBefore &&
    (gWhDone.player p2).hand.size == 2 &&
    (gWhDone.player p2).graveyard.size == p2HandBefore

  -- 4. `Effect.deathDeathtouchOppSac` across opponents `#[p0, p1]` where `p0` concedes:
  --    `p1` is prompted for their nontoken creature and sacrifices it.
  let gNt0 := addPermanent (addPermanent g3 bear p0 p0) bear p1 p1
  let ntB1 := (gNt0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let gNtAsk := gNt0.applyEffect p2 Effect.deathDeathtouchOppSac #[]
  let gNtP0Left := mustApply gNtAsk p0 .concede
  let gNtDone := mustApply gNtP0Left p1 (.sacrifice ntB1)
  let nontokenAdvanceOk :=
    (match gNtP0Left.pending with | .resolutionChoice q (.chooseObjects ..) => q == p1 | _ => false) &&
    gNtDone.pending == .none &&
    (gNtDone.findObject? ntB1).isNone

  mustHold "p6_beginSacAdvance" beginSacAdvanceOk &&
  mustHold "p6_storedSacPaid" storedSacPaidOk &&
  mustHold "p6_wheelResume" wheelResumeOk &&
  mustHold "p6_nontokenAdvance" nontokenAdvanceOk &&
  mustHold "p6.replay" (replayOk #[gSacP0Left, gSacDone, gSacPaidDone, gWhP0Left, gWhDone, gNtP0Left, gNtDone])

end Phase6CollectPlayersLeaveRegression

/-!
## Phase 6 — PR #742 review regressions

1. `afterDiscoverCast` lifted above `bindClose` in both `.player` dispatch
   (`pushAboveBind`) and `.afterDiscoverLoop` resume (`pushAbove`), so a `.bind`
   body always sees the declined discovered card in hand and missed cards on the
   library bottom (not still in exile).
2. `Core.deliverStepOutcomeToInterp?` merges overrides via
   `mergeStepOutcomeOverride` and walks past non-`bindClose` frames (e.g.
   `.seqRest`) to the enclosing `.bindClose`, preserving tracked `excessDamage`
   alongside a later color/subtype/parity/player choice in the same bound step.
3. `shiftInstrTargetSlots` shifts all remaining target-bearing subfields on later
   chosen modes (`TriggeredAbility.pattern`, `DelayedTriggerSpec.pattern`,
   `MoveChoiceSpec.groupConstraint?`, `SearchLibrarySpec.groupConstraint?`,
   `PlayerOp.addMana`, `MoveMods.enterKeywords`, `EnterMods.grantKeywordsUntilEot`,
   `ContinuousModification.grant*`, `CustomTokenSpec`, `EmblemSpec`,
   `ResolutionChoiceKind.keyword`) while keeping a granted/reflexive/delayed
   ability's own target slots unshifted.
-/
section Phase6ReviewRegressions

namespace Part28aG7

private def p0 : PlayerId := ⟨0⟩

private def gBase := emptyHand miniAfterDraw p0

-- 3. `shiftInstrTargetSlots` completeness + own-target preservation (direct AST + end-to-end 2-mode spell).
private def diePat0 : TriggerPattern := .zoneChange (.sameAs (.target 0)) .battlefield .graveyard none none

private def diePat1 : TriggerPattern := .zoneChange (.sameAs (.target 1)) .battlefield .graveyard none none

private def creTargetSlot : TargetSlot := { domain := .object .battlefield (.hasType .creature) }

private def targetedPingAb : ActivatedAbility := {
  cost := CostSpec.tapOnly
  effect := {
    targets := TargetSpec.single creTargetSlot
    body := .damage (.deal .this (.targetSlot 0) (.const 1))
  }
  costReductions := #[{ amount := .const 1, condition? := some (.forAll (.target 0) (.hasType .creature)) }]
}

#guard
  -- 1. `.afterDiscoverCast` runs BEFORE `.bindClose` on both direct hit and `.afterDiscoverLoop` resume.
  let highMvDef : CardDef := creature "P6Big" (ManaCost.ofGeneric 5) #[.beast] 5 5
  let lowHitDef : CardDef := creature "P6Small" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let discoverBindBody : Instruction :=
    .seq #[
      .life (.gain .you (.playerMetric .handSize .you)),
      .ifCond (.not (.exists (.inZones .exile .anyObject)))
        (.life (.gain .you (.const 10)))
        .noop
    ]
  -- 1a. Direct `.player (.discover ..)` hit path (`pushAboveBind`):
  --     clear library, push hit then miss (so miss is on top, hit is second).
  let clearLib (g : Game) (p : PlayerId) : Game :=
    (g.player p).library.foldl (fun acc id => (acc.move id (.graveyard p) none (cause := some testCause)).1) g
  let gDisc0 :=
    insertObject (insertObject (clearLib gBase p0) lowHitDef p0 (.library p0)) highMvDef p0 (.library p0)
  let lifeBeforeDirect := (gDisc0.player p0).life
  let gDiscAsk :=
    gDisc0.runInstruction { controller := p0 }
      (.bind ⟨0⟩ (.player (.discover .you (.const 3))) discoverBindBody)
  let exiledObjs (g : Game) : Array GameObject := g.objects.filter (·.zone == .exile)
  let gDiscDone := mustApply gDiscAsk p0 .decline
  let discoverDirectOk :=
    (match gDiscAsk.pending with | .resolutionChoice q (.castDuringResolution ..) => q == p0 | _ => false) &&
    gDiscDone.pending == .none &&
    (gDiscDone.player p0).hand.size == 1 &&
    (exiledObjs gDiscDone).isEmpty &&
    (gDiscDone.player p0).library.size == 1 &&
    (gDiscDone.player p0).life == lifeBeforeDirect + 11
  -- 1b. Paused `.afterDiscoverLoop` resume path (`pushAbove`):
  --     miss already in exile, hit on top of library, `.afterDiscoverLoop` sitting directly above `.bindClose`.
  let gDiscLoop0 :=
    insertObject (insertObject (clearLib gBase p0) highMvDef p0 .exile) lowHitDef p0 (.library p0)
  let missExileId := (exiledObjs gDiscLoop0).back!.id
  let lifeBeforeLoop := (gDiscLoop0.player p0).life
  let gDiscLoopAsk :=
    (gDiscLoop0.pushTask (.interp {
      ctx := { controller := p0, oneShotEffectId := ⟨1⟩ }
      queue := #[]
      stack := #[
        .bindClose ⟨0⟩ gDiscLoop0.events.size ⟨1⟩ discoverBindBody none,
        .afterDiscoverLoop p0 3 #[missExileId] testCause none
      ]
    })).runUntilIdleOrPrompt 0
  let gDiscLoopDone := mustApply gDiscLoopAsk p0 .decline
  let discoverLoopResumeOk :=
    (match gDiscLoopAsk.pending with | .resolutionChoice q (.castDuringResolution ..) => q == p0 | _ => false) &&
    gDiscLoopDone.pending == .none &&
    (gDiscLoopDone.player p0).hand.size == 1 &&
    (exiledObjs gDiscLoopDone).isEmpty &&
    (gDiscLoopDone.player p0).library.size == 1 &&
    (gDiscLoopDone.player p0).life == lifeBeforeLoop + 11
  mustHold "p6r_discoverDirect" discoverDirectOk &&
  mustHold "p6r.replay" (replayOk #[gDiscAsk]) &&
  mustHold "p6r.replay" (replayOk #[gDiscDone]) &&
  mustHold "p6r_discoverLoopResume" discoverLoopResumeOk &&
  mustHold "p6r.replay" (replayOk #[gDiscLoopAsk]) &&
  mustHold "p6r.replay" (replayOk #[gDiscLoopDone])

#guard
  let p1 : PlayerId := ⟨1⟩
  -- 2. `Core.deliverStepOutcomeToInterp?` walks past `.seqRest` to enclosing `.bindClose` and merges overrides.
  let blueWallDef : CardDef := creature "P6BlueWall" (ManaCost.ofColor .blue) #[.wall] 0 4
  let gOv0 := addPermanent (addPermanent gBase bear p1 p1) blueWallDef p0 p0
  let targetBearId := (gOv0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let srcWallId := (gOv0.permanentsOf p0).find? (·.name == blueWallDef.name) |>.get!.id
  let lifeBeforeOv := (gOv0.player p0).life
  let excessAndColorInstr : Instruction :=
    .bind ⟨0⟩
      (.seq #[
        .seq #[
          .damage (.deal .this (.objects (.target 0)) (.const 5) { trackExcess := true }),
          .player (.choose .you .color)
        ],
        .life (.gain .you (.const 1))
      ])
      (.seq #[
        .life (.gain .you (.stepMetric .excessDamage ⟨0⟩)),
        .ifCond (.exists (.inZones .battlefield (.hasColor (.fromStep ⟨0⟩))))
          (.life (.gain .you (.const 10)))
          .noop
      ])
  let gOvAsk :=
    gOv0.runInstruction
      { controller := p0, sourceId := some srcWallId, targets := #[.permanent targetBearId],
        targetSlots := #[#[.permanent targetBearId]] }
      excessAndColorInstr
  let topIsSeqRest :=
    match gOvAsk.topInterp? with
    | some st =>
      (match st.stack.back? with | some (.seqRest ..) => true | _ => false) &&
      st.stack.any fun | .bindClose _ _ _ _ (some ov) => ov.excessDamage == 3 | _ => false
    | none => false
  -- Choose blue (mode 1): must walk past `.seqRest`, merge `chosenColor? := some .blue` with `excessDamage := 3`,
  -- run `+1` from `.seqRest`, then `+3` (excess) and `+10` (blue permanent matches chosen color) = `+14` life!
  let gOvDone := mustApply gOvAsk p0 (.chooseMode 1)
  -- Also verify `.parity`, `.subtype`, and `.player` merge with a pre-existing `excessDamage` override under `.seqRest`.
  let gMergeDirect0 :=
    gOv0.pushTask (.interp {
      ctx := { controller := p0 }
      queue := #[]
      stack := #[
        .bindClose ⟨0⟩ gOv0.events.size ⟨1⟩ .noop (some { excessDamage := 4 }),
        .seqRest #[.noop] 0 false
      ]
    })
  let mergedParityOk :=
    match gMergeDirect0.deliverStepOutcomeToInterp? { chosenParity? := some true, succeeded := true } with
    | some g1 =>
      match g1.topInterp? with
      | some st =>
        st.stack.any fun
          | .bindClose _ _ _ _ (some ov) => ov.excessDamage == 4 && ov.chosenParity? == some true && ov.succeeded
          | _ => false
      | none => false
    | none => false
  let deliverMergeOk :=
    (match gOvAsk.pending with | .resolutionChoice q (.chooseOption (.color 0 none _ _)) => q == p0 | _ => false) &&
    topIsSeqRest &&
    gOvDone.pending == .none &&
    (gOvDone.player p0).life == lifeBeforeOv + 14 &&
    mergedParityOk
  mustHold "p6r_deliverMerge" deliverMergeOk &&
  mustHold "p6r.replay" (replayOk #[gOvAsk]) &&
  mustHold "p6r.replay" (replayOk #[gOvDone])

#guard
  let shiftAstCoreOk :=
    -- (a) `TriggeredAbility.pattern` + targeted vs untargeted body + reflexive `xBound?`:
    (match shiftInstrTargetSlots 1 (.queueReflexiveTrigger {
        word := .when, pattern := diePat0
        effect := {
          targets := { slots := #[{
            domain := .object .battlefield (.hasType .creature)
            count := .upToX
            xBound? := some (.objectStat .power (.target 0))
          }] }
          body := .damage (.deal .this (.targetSlot 0) (.const 1))
        }
      }) with
      | .queueReflexiveTrigger ab =>
        ab.pattern == diePat1 &&
        ab.effect.targets.slots[0]?.bind (·.xBound?) == some (.objectStat .power (.target 1)) &&
        ab.effect.body == .damage (.deal .this (.targetSlot 0) (.const 1))
      | _ => false) &&
    -- (b) `DelayedTriggerSpec.pattern` + untargeted body shifted, targeted body preserved:
    (match shiftInstrTargetSlots 1 (.installEffect (.createDelayedTrigger {
        pattern := diePat0
        effect := { body := .moveZone (.target 0) .exile .exile {} }
      })) with
      | .installEffect (.createDelayedTrigger dt) =>
        dt.pattern == diePat1 && dt.effect.body == .moveZone (.target 1) .exile .exile {}
      | _ => false) &&
    -- (c) `MoveChoiceSpec.groupConstraint?` and `SearchLibrarySpec.groupConstraint?`:
    (match shiftInstrTargetSlots 1 (.moveZone (.inZones .yourGraveyard .anyObject) (.battlefield (.player .you)) .put
        { choice? := some { groupConstraint? := some (.totalManaValueAtMost (.objectStat .power (.target 0))) } }) with
      | .moveZone _ _ _ mods =>
        mods.choice?.bind (·.groupConstraint?) == some (.totalManaValueAtMost (.objectStat .power (.target 1)))
      | _ => false) &&
    (match shiftInstrTargetSlots 1 (.player (.searchLibrary {
        groupConstraint? := some (.totalManaValueAtMost (.objectStat .power (.target 0)))
      })) with
      | .player (.searchLibrary sp) =>
        sp.groupConstraint? == some (.totalManaValueAtMost (.objectStat .power (.target 1)))
      | _ => false) &&
    -- (d) `PlayerOp.addMana` `ManaProductionSpec`:
    (match shiftInstrTargetSlots 1 (.player (.addMana .you {
        spec := .sequence #[(.colored .green, .objectStat .power (.target 0))]
      })) with
      | .player (.addMana _ ms) =>
        ms.spec == .sequence #[(.colored .green, .objectStat .power (.target 1))]
      | _ => false) &&
    -- (e) `MoveMods.enterKeywords` & `EnterMods.grantKeywordsUntilEot`:
    (match shiftInstrTargetSlots 1 (.moveZone (.target 0) (.battlefield (.player .you)) .put
        { enterKeywords := #[.ward (CostSpec.ofItems #[.payLife (.objectStat .power (.target 0))])] }) with
      | .moveZone _ _ _ mods =>
        mods.enterKeywords == #[.ward (CostSpec.ofItems #[.payLife (.objectStat .power (.target 1))])]
      | _ => false) &&
    (match shiftInstrTargetSlots 1 (.create (.tokens .you (.const 1) (.predefined .treasure #[])
        { grantKeywordsUntilEot := #[.landwalk (.sameAs (.target 0))] })) with
      | .create (.tokens _ _ _ em) =>
        em.grantKeywordsUntilEot == #[.landwalk (.sameAs (.target 1))]
      | _ => false)
  mustHold "p6r_shiftAstCore" shiftAstCoreOk

#guard
  let untargetedGainAb : ActivatedAbility := {
    cost := CostSpec.tapOnly
    effect := { body := .life (.gain .you (.objectStat .power (.target 0))) }
  }
  let targetedTrigAb : TriggeredAbility := {
    word := .when
    pattern := diePat0
    effect := {
      targets := TargetSpec.single creTargetSlot
      body := .damage (.deal .this (.targetSlot 0) (.const 2))
    }
  }
  let untargetedTrigAb : TriggeredAbility := {
    word := .when
    pattern := diePat0
    effect := { body := .life (.gain .you (.objectStat .power (.target 0))) }
  }
  let shiftAstGrantsOk :=
    -- (f) `ContinuousModification.grantActivated` / `grantTriggered` / `grantStatic` / `grantKeywords`,
    --     preserving own `.target 0` on targeted granted abilities while shifting outer references:
    (match shiftInstrTargetSlots 1 (.installEffect (.applyContinuous .untilEndOfTurn (.target 0)
        (.all #[
          .grantActivated #[targetedPingAb, untargetedGainAb],
          .grantTriggered #[targetedTrigAb, untargetedTrigAb],
          .grantStatic #[.continuous none { zones := .battlefield, pred := .sameAs (.target 0) }
            (.modifyPT (.const 1) (.const 1))],
          .grantKeywords #[.protection (.quality (.sameAs (.target 0)))]
        ]))) with
      | .installEffect (.applyContinuous _ (.target 1) (.all #[
          .grantActivated #[a1, a2],
          .grantTriggered #[t1, t2],
          .grantStatic #[.continuous none sc _],
          .grantKeywords #[.protection (.quality (.sameAs (.target 1)))]
        ])) =>
        a1 == targetedPingAb &&
        a2.effect.body == .life (.gain .you (.objectStat .power (.target 1))) &&
        t1.pattern == diePat1 && t1.effect.body == targetedTrigAb.effect.body &&
        t2.pattern == diePat1 && t2.effect.body == .life (.gain .you (.objectStat .power (.target 1))) &&
        sc.pred == .sameAs (.target 1)
      | _ => false) &&
    -- (g) `CustomTokenSpec` & `EmblemSpec`:
    (match shiftInstrTargetSlots 1 (.create (.emblem .you {
        triggeredAbilities := #[targetedTrigAb]
        activatedAbilities := #[targetedPingAb, untargetedGainAb]
      })) with
      | .create (.emblem _ emb) =>
        emb.triggeredAbilities[0]?.map (·.pattern) == some diePat1 &&
        emb.triggeredAbilities[0]?.map (·.effect.body) == some targetedTrigAb.effect.body &&
        emb.activatedAbilities[0]? == some targetedPingAb &&
        emb.activatedAbilities[1]?.map (·.effect.body) ==
          some (.life (.gain .you (.objectStat .power (.target 1))))
      | _ => false)
  mustHold "p6r_shiftAstGrants" shiftAstGrantsOk

#guard
  -- End-to-end 2-mode spell resolution (`chosenModes := #[0, 1]`):
  -- Mode 1 targets `creA` (1/1, slot 0); Mode 2 targets `creB` (4/4, shifted to slot 1).
  let creADef : CardDef := creature "P6OneOne" ManaCost.empty #[.elf] 1 1
  let creBDef : CardDef := creature "P6FourFour" ManaCost.empty #[.beast] 4 4
  let gMod0 := addPermanent (addPermanent gBase creADef p0 p0) creBDef p0 p0
  let creAId := (gMod0.permanentsOf p0).find? (·.name == creADef.name) |>.get!.id
  let creBId := (gMod0.permanentsOf p0).find? (·.name == creBDef.name) |>.get!.id
  let modalInstr : Instruction :=
    .chooseModes {
      minModes := .const 2, maxModes := .const 2
      modes := #[
        { targets := TargetSpec.single creTargetSlot
          body := .permanent (.setTapped (.target 0) true) },
        { targets := TargetSpec.single creTargetSlot
          body := .seq #[
            .player (.addMana .you { spec := .sequence #[(.colored .green, .objectStat .power (.target 0))] }),
            .installEffect (.createDelayedTrigger {
              pattern := diePat0
              effect := Effect.gainLife 1
            }),
            .installEffect (.applyContinuous .untilEndOfTurn (.target 0) (.grantActivated #[targetedPingAb]))
          ] }
      ]
    }
  let gModRes :=
    ((gMod0.change (.pushContinuationFrame { resolvingModes := some #[0, 1] })).runInstruction
      { controller := p0, targets := #[.permanent creAId, .permanent creBId] }
      modalInstr).change .popContinuationFrame
  let greenPool := ((gModRes.player p0).manaPool.units.filter (·.mana == .colored .green)).size
  let delayedPatShifted :=
    gModRes.delayedTriggers.any fun dt =>
      match dt.kind with
      | .generic pat .. => pat == diePat1
      | _ => false
  let creBGainedPing :=
    (gModRes.activatedAbilitiesOf (gModRes.object! creBId)).any (·.effect.body == targetedPingAb.effect.body)
  let creADidNotGainPing :=
    !(gModRes.activatedAbilitiesOf (gModRes.object! creAId)).any (·.effect.body == targetedPingAb.effect.body)
  let modalEndToEndOk :=
    (gModRes.object! creAId).status.tapped &&
    !(gModRes.object! creBId).status.tapped &&
    greenPool == 4 &&
    delayedPatShifted &&
    creBGainedPing &&
    creADidNotGainPing
  mustHold "p6r_modalEndToEnd" modalEndToEndOk &&
  mustHold "p6r.replay" (replayOk #[gModRes])

end Part28aG7


end Phase6ReviewRegressions

/-! ### Phase 7 Regressions: single Layer-3 application invariant across non-idempotent
chained text changes, authoritative `evalLayer6Aux` CR 613.8 dependency + CR 613.7c
keyword-counter timestamp ordering, `replaceTokenBatchesChoice` `.replaceTokens`
`CustomTokenSpec.abilities` preservation and `.extraTokenWith` non-Treasure /
`extraCount > 1` / non-Food `triggerPred`, and error-returning `declareAttackers` /
`declareBlockers` without panics -/
section Phase7Regressions

namespace Part28aG8

private def p0 : PlayerId := ⟨0⟩

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 7 regression guard failed: {label}"

private def replayOk (gs : Array Game) : Bool :=
  gs.all fun g => Game.replayEvents g.events == g

-- 3. `replaceTokenBatchesChoice` fixes:
--    (a) `.replaceTokens` preserves `CustomTokenSpec.abilities`
--    (b) `.extraTokenWith` honors non-Treasure token spec, `extraCount > 1`, and non-Food `triggerPred`
private def tapGainLifeAb : ActivatedAbility := {
  cost := CostSpec.ofItems #[.tapSelf]
  effect := Effect.gainLife 1
}

private def repTokPermDef : CardDef := {
  name := "P7 Token Replacer"
  types := #[.enchantment]
  staticAbilities := #[
    .replacement none (.replaceTokens .you (.hasSubtype (.literal .goblin)) (.custom {
      types := #[.creature], subtypes := #[.dragon], colors := ColorSet.singleton .red,
      power? := some (.const 2), toughness? := some (.const 2),
      abilities := #[.activated tapGainLifeAb]
    })),
    .replacement none (.extraTokenWith .you (.hasSubtype (.literal .elf)) (.predefined .clue #[]) 2)
  ]
}

private def gTok0 := addPermanent miniAfterDraw repTokPermDef p0 p0

#guard
  -- 1. Non-idempotent chained Layer-3 text changes (`#[Goblin→Bear, Elf→Goblin]`):
  --    Under a single Layer-3 application, `Elf` becomes `Goblin` (NOT `Bear`!).
  --    Double-applying Layer 3 in `triggerModesOf`, `targetSpecOf`, or `resolveTop`
  --    would turn `Elf` → `Goblin` → `Bear`.
  let mode0ElfPump : Effect := {
    targets := .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .elf), .hasType .creature])) (.exact 1)
    body := .installEffect (.applyContinuous .untilEndOfTurn (.target 0) (.modifyPT (.const 2) (.const 2)))
  }
  let mode1ElfToken : Effect := {
    body := .create (.tokens .you (.const 1) (.custom {
      types := #[.creature], subtypes := #[.elf], colors := ColorSet.singleton .green,
      power? := some (.const 1), toughness? := some (.const 1), abilities := #[]
    }))
  }
  let l3ModalDef : CardDef := {
    bear with
    name := "P7 L3 Modal Source"
    subtypes := #[.wizard]
    triggeredAbilities := #[
      TriggeredAbility.mkModal .thisEnters #[mode0ElfPump, mode1ElfToken]
    ]
  }
  let goblinDef : CardDef := creature "P7 Goblin" ManaCost.empty #[.goblin] 1 1
  let gL3Base :=
    addPermanent (addPermanent (insertObject miniAfterDraw l3ModalDef p0 (.hand p0)) goblinDef p0 p0) bear p0 p0
  let srcHandId := (gL3Base.player p0).hand.back!
  let gobId := (gL3Base.permanentsOf p0).find? (·.name == goblinDef.name) |>.get!.id
  let bearId := (gL3Base.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  -- Install Goblin→Bear FIRST (earlier timestamp), then Elf→Goblin SECOND (later timestamp):
  let gL3Setup :=
    (gL3Base.createEffect
      (.layered (.permanentsOfSubtype p0 .wizard) (.text (.replaceCreatureType .goblin .bear)) .indefinite)
      (cause := some testCause)).createEffect
      (.layered (.permanentsOfSubtype p0 .wizard) (.text (.replaceCreatureType .elf .goblin)) .indefinite)
      (cause := some testCause)
  let (gL3Put, srcPermId) := gL3Setup.putOntoBattlefield srcHandId p0 (cause := some testCause)
  let srcPerm := gL3Put.object! srcPermId
  -- (a) `triggeredAbilities` applies the chain ONCE: Elf → Goblin (not Bear).
  let trigAbL3 := (gL3Put.triggeredAbilities srcPerm)[0]!
  let abModesOk :=
    match trigAbL3.effect.body with
    | .chooseModes ms =>
      ms.modes[0]!.targets ==
        .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .goblin), .hasType .creature])) (.exact 1) &&
      ms.modes[1]!.body == .create (.tokens .you (.const 1) (.custom {
        types := #[.creature], subtypes := #[.goblin], colors := ColorSet.singleton .green,
        power? := some (.const 1), toughness? := some (.const 1), abilities := #[]
      }))
    | _ => false
  -- (b) Put trigger on stack and verify `triggerModesOf` + `targetSpecOf` + legal targets:
  let gL3Trig := gL3Put.receivePriority p0
  let trigStackId := gL3Trig.stack[0]!.objectId
  let trigStackObj := gL3Trig.object! trigStackId
  let stackedModes := gL3Trig.triggerModesOf trigStackObj
  let triggerModesOnceOk :=
    stackedModes.size == 2 &&
    stackedModes[0]!.targetSpec ==
      .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .goblin), .hasType .creature])) (.exact 1)
  let gL3Mode0 := mustApply gL3Trig p0 (.chooseMode 0)
  let mode0Obj := gL3Mode0.object! trigStackId
  let mode0Spec := gL3Mode0.targetSpecOf mode0Obj
  let mode0Legal := gL3Mode0.legalTargetsForSpec p0 mode0Spec (some srcPermId) (stackSelfId := some trigStackId)
  let targetSpecOnceOk :=
    mode0Spec ==
      .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .goblin), .hasType .creature])) (.exact 1) &&
    mode0Legal.contains (.permanent gobId) &&
    !mode0Legal.contains (.permanent bearId)
  -- (c) Choose mode 1 and resolve via `resolveTop`: creates a Goblin token (NOT Bear)!
  let gL3Mode1 := mustApply gL3Trig p0 (.chooseMode 1)
  let gL3Res := gL3Mode1.resolveTop
  let createdGobTok := gL3Res.battlefield.any fun o =>
    o.printed.isToken && gL3Res.hasSubtype o .goblin && !gL3Res.hasSubtype o .bear
  let createdBearTok := gL3Res.battlefield.any fun o =>
    o.printed.isToken && gL3Res.hasSubtype o .bear
  let layer3OnceOk := abModesOk && triggerModesOnceOk && targetSpecOnceOk && createdGobTok && !createdBearTok
  mustHold "p7_layer3Once" layer3OnceOk &&
  mustHold "p7.replay" (replayOk #[gL3Mode0]) &&
  mustHold "p7.replay" (replayOk #[gL3Res])

#guard
  -- 2. Authoritative `evalLayer6Aux`: CR 613.7c keyword-counter timestamp ordering + CR 613.8 dependency.
  let gL6a0 := addPermanent miniAfterDraw bear p0 p0
  let cId := (gL6a0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  -- Flying counter (T1) -> lose all abilities (T2 > T1) -> trample counter (T3 > T2):
  let gL6a1 := gL6a0.recordPutCounters cId .flying 1 (some p0) (cause := some testCause)
  let gL6a2 := gL6a1.createEffect (.layered (.objects #[cId]) (.abilities {} .all) .indefinite) (cause := some testCause)
  let gL6a3 := gL6a2.recordPutCounters cId .trample 1 (some p0) (cause := some testCause)
  let cObjA := gL6a3.object! cId
  let snapA := gL6a3.snapshot cObjA
  let l6CounterTsOk :=
    !gL6a3.hasFlying cObjA &&
    gL6a3.hasTrample cObjA &&
    !snapA.keywords.contains Keyword.flying &&
    snapA.keywords.contains Keyword.trample
  -- CR 613.8 dependency: (T1) creatures without flying gain lifelink; (T2 > T1) gains flying.
  -- T1 depends on T2, so T2 applies first and T1 does NOT grant lifelink:
  let gL6b1 := gL6a0.createEffect
    (.layered (.creaturesWithout #[Keyword.flying]) (.abilities { keywords := #[Keyword.lifelink] } .none) .indefinite)
    (cause := some testCause)
  let gL6b2 := gL6b1.createEffect
    (.layered (.objects #[cId]) (.abilities { keywords := #[Keyword.flying] } .none) .indefinite)
    (cause := some testCause)
  let cObjB := gL6b2.object! cId
  let snapB := gL6b2.snapshot cObjB
  let l6DepOk :=
    gL6b2.hasFlying cObjB &&
    !gL6b2.hasLifelink cObjB &&
    snapB.keywords.contains Keyword.flying &&
    !snapB.keywords.contains Keyword.lifelink
  let (gTok1, _) := gTok0.createToken p0
    { name := "Goblin", types := #[.creature], subtypes := #[.goblin], isToken := true,
      power := some (.fixed 1), toughness := some (.fixed 1) } (cause := some testCause)
  let dragonTok? := (gTok1.permanentsOf p0).find? fun o => o.printed.isToken && gTok1.hasSubtype o .dragon
  let replacePreservesAbOk :=
    match dragonTok? with
    | some dt => (gTok1.activatedAbilitiesOf dt).any (·.effect.body == tapGainLifeAb.effect.body)
    | none => false
  mustHold "p7_l6CounterTs" l6CounterTsOk &&
  mustHold "p7.replay" (replayOk #[gL6a3]) &&
  mustHold "p7_l6Dep" l6DepOk &&
  mustHold "p7.replay" (replayOk #[gL6b2]) &&
  mustHold "p7_replacePreservesAb" replacePreservesAbOk &&
  mustHold "p7.replay" (replayOk #[gTok1])

#guard
  let p1 : PlayerId := ⟨1⟩
  let (gTok2, _) := gTok0.createToken p0
    { name := "Elf", types := #[.creature], subtypes := #[.elf], isToken := true,
      power := some (.fixed 1), toughness := some (.fixed 1) } (cause := some testCause)
  let elfCnt := ((gTok2.permanentsOf p0).filter fun o => o.printed.isToken && gTok2.hasSubtype o .elf).size
  let clueCnt := ((gTok2.permanentsOf p0).filter fun o => o.printed.isToken && gTok2.hasSubtype o .clue).size
  let treasCnt := ((gTok2.permanentsOf p0).filter fun o => o.printed.isToken && gTok2.hasSubtype o .treasure).size
  let (gTok3, _) := gTok0.createToken p0
    { name := "Bear", types := #[.creature], subtypes := #[.bear], isToken := true,
      power := some (.fixed 2), toughness := some (.fixed 2) } (cause := some testCause)
  let nonMatchClueCnt := ((gTok3.permanentsOf p0).filter fun o => o.printed.isToken && gTok3.hasSubtype o .clue).size
  let extraTokOk := elfCnt == 1 && clueCnt == 2 && treasCnt == 0 && nonMatchClueCnt == 0
  -- 4. `declareAttackers` / `declareBlockers` return `.error` (no panic) on nonexistent or duplicate IDs.
  let hasteBearDef : CardDef := { bear with name := "P7 Haste Bear", keywords := #[Keyword.haste] }
  let gComb0 := addPermanent (addPermanent miniAfterDraw hasteBearDef p0 p0) hero p1 p1
  let atkId := ((gComb0.permanentsOf p0).find? (fun (o : GameObject) => o.name == hasteBearDef.name)).get!.id
  let blkId := ((gComb0.permanentsOf p1).find? (fun (o : GameObject) => o.name == hero.name)).get!.id
  let gCombReady := skipToPending gComb0 .declareAttackers 40
  let missingAtkErr :=
    match gCombReady.apply p0 (.declareAttackers #[⟨999999⟩]) with
    | .error _ => true
    | .ok _ => false
  let dupAtkErr :=
    match gCombReady.apply p0 (.declareAttackers #[atkId, atkId]) with
    | .error _ => true
    | .ok _ => false
  let gBlkPrompt := skipToPending (mustApply gCombReady p0 (.declareAttackers #[atkId])) .declareBlockers 20
  let missingBlkErr :=
    match gBlkPrompt.apply p1 (.declareBlockers #[(⟨999999⟩, atkId)]) with
    | .error _ => true
    | .ok _ => false
  let missingBlkTargetErr :=
    match gBlkPrompt.apply p1 (.declareBlockers #[(blkId, ⟨999999⟩)]) with
    | .error _ => true
    | .ok _ => false
  mustHold "p7_extraTok" extraTokOk &&
  mustHold "p7.replay" (replayOk #[gTok2]) &&
  mustHold "p7.replay" (replayOk #[gTok3]) &&
  mustHold "p7_combatValidation" missingAtkErr &&
  mustHold "p7_combatValidation" dupAtkErr &&
  mustHold "p7_combatValidation" missingBlkErr &&
  mustHold "p7.replay" (replayOk #[gBlkPrompt]) &&
  mustHold "p7_combatValidation" missingBlkTargetErr

end Part28aG8


end Phase7Regressions

/-! ### Phase 8 Regressions: `ProposedSpell.effectiveFaceAndCost` & repeatable alt costs,
`AlternativeCastChoice` separation (Morph/Impending vs Kicker), `beamMeUpCreature` reservation,
`CostPick.isBfSacRemoval` on `.removeCounters` vs `.sacrifice`, Crew `effectiveCrewPower`
multiplier & negative-power clamping in `Agent` / `ManaSolver`, non-greedy `solveTwobridsPay`,
and `ManaSolver` flow planner / binary-searched `maxAffordableX` / exact `O(|P|)` forced-source
probing on >20 sources -/
section Phase8Regressions

namespace Part28aG9

private def p0 : PlayerId := ⟨0⟩

private def g0 := emptyHand miniAfterDraw p0

-- 3. `beamMeUpCreature` battlefield-removal reservation & `CostPick.isBfSacRemoval`
--    (`.removeCounters` allowed, self-sacrifice & altar-sacrifice blocked, plain `{T}` allowed):
private def elfDorkDef : CardDef := {
  creature "P8 ElfDork" (ManaCost.ofColor .green) #[.elf] 1 1 with
  keywords := #[Keyword.haste]
  activatedAbilities := #[
    ActivatedAbility.manaAbility (.sequence #[(.colored .green, .const 1)]),
    { cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self]
      effect := { body := Instruction.addMana { spec := .sequence #[(.colored .red, .const 1)] } } }
  ]
}

#guard
  -- 1. `applyRepeatableCostToProposed` preserves Sneak & Beam Me Up alt costs (`effectiveFaceAndCost`):
  let sneakSquadDef : CardDef := {
    creature "P8 SneakSquad" (ManaCost.ofGeneric 5) #[.ninja] 3 3 with
    keywords := #[.sneak (CostSpec.ofGeneric 1), .squad (CostSpec.ofGeneric 2)]
  }
  let hasteBearDef : CardDef := { bear with name := "P8 UnblockedAtk", keywords := #[Keyword.haste] }
  let gSn0 := insertObject (addPermanent g0 hasteBearDef p0 p0) sneakSquadDef p0 (.hand p0)
  let snAtkId := (gSn0.permanentsOf p0).find? (·.name == hasteBearDef.name) |>.get!.id
  let snCardId := (gSn0.player p0).hand.back!
  let gSnStep1 := skipToPending gSn0 .declareAttackers 40
  let gSnStep2 := skipToPending (mustApply gSnStep1 p0 (.declareAttackers #[snAtkId])) .declareBlockers 20
  let gSnNoBlk := mustApply gSnStep2 ⟨1⟩ (.declareBlockers #[])
  let gSnProp := mustApply gSnNoBlk p0 (.castWithSneak snCardId snAtkId)
  let gSnSquad1 := mustApply gSnProp p0 (.announceRepeatableCost 1)
  let bmuRepDef : CardDef := {
    name := "P8 BmuReplicate", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    keywords := #[.beamMeUp (CostSpec.ofGeneric 1), .replicate (CostSpec.ofGeneric 2)]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gBr0 := addPermanent (insertObject g0 bmuRepDef p0 (.graveyard p0)) bear p0 p0
  let brBearId := (gBr0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let brCardId := (gBr0.player p0).graveyard.back!
  let gBrProp := mustApply gBr0 p0 (.castWithBeamMeUp brCardId brBearId)
  let gBrRep1 := mustApply gBrProp p0 (.announceRepeatableCost 1)
  let altRepeatableOk :=
    gSnProp.pending == .chooseRepeatableCost p0 .squad &&
    gSnSquad1.proposedSpell.any (fun pr => pr.cost.manaValue == 3 && pr.timesSquad == 1) &&
    gBrProp.pending == .chooseRepeatableCost p0 .replicate &&
    gBrRep1.proposedSpell.any (fun pr => pr.cost.manaValue == 3 && pr.timesReplicate == 1)
  -- 2. `AlternativeCastChoice` separation (Impending + Kicker on the same card; `prop.kicked` stays false):
  let impKickDef : CardDef := {
    creature "P8 ImpKick" (ManaCost.ofGeneric 5) #[.avatar] 4 4 with
    types := #[.enchantment, .creature]
    keywords := #[.impending 3 (CostSpec.ofGeneric 1), .kicker (CostSpec.ofGeneric 2)]
  }
  let gIk0 := (insertObject g0 impKickDef p0 (.hand p0)).record
    (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }])
  let ikCardId := (gIk0.player p0).hand.back!
  let ikPriOk := gIk0.hasGameStatePriorityAction p0
  let gIkProp := mustApply gIk0 p0 (.cast ikCardId)
  let gIkImp := mustApply gIkProp p0 (.announceAlternativeCast true)
  let gIkDeclImp := mustApply gIkProp p0 (.announceAlternativeCast false)
  let gIkKicked := mustApply gIkDeclImp p0 (.announceKicker true)
  let altChoiceSepOk :=
    ikPriOk &&
    gIkProp.pending == .chooseAlternativeCast p0 .impending &&
    gIkImp.proposedSpell.any (fun pr =>
      pr.chosenAltCast == some .impending && !pr.kicked && pr.cost.manaValue == 1) &&
    gIkDeclImp.pending == .chooseKicker p0 &&
    gIkKicked.proposedSpell.any (fun pr =>
      pr.chosenAltCast == none && pr.kicked && pr.cost.manaValue == 7)
  mustHold "p8_altRepeatable" altRepeatableOk &&
  mustHold "p8.replay" (replayOk #[gSnSquad1]) &&
  mustHold "p8.replay" (replayOk #[gBrRep1]) &&
  mustHold "p8_altChoiceSep" altChoiceSepOk &&
  mustHold "p8.replay" (replayOk #[gIkImp]) &&
  mustHold "p8.replay" (replayOk #[gIkKicked])

#guard
  let bmuPlainDef : CardDef := {
    name := "P8 BmuPlain", manaCost := ManaCost.ofGeneric 5, types := #[.sorcery]
    keywords := #[.beamMeUp (CostSpec.ofMana (ManaCost.ofColor .green))]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let sacManaArtDef : CardDef := {
    name := "P8 SacAltar", types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.all #[.hasType .creature, .controlledBy .you]))]
      effect := { body := Instruction.addMana { spec := .sequence #[(.colored .green, .const 1)] } }
    }]
  }
  let remCtrManaArtDef : CardDef := {
    name := "P8 CtrExtractor", types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.removeCounters (.exact 1) (some .plusOnePlusOne)
        (.filter (.all #[.hasType .creature, .controlledBy .you]))]
      effect := { body := Instruction.addMana { spec := .sequence #[(.colored .green, .const 1)] } }
    }]
  }
  let gBmuRes0 := addPermanent (insertObject g0 bmuPlainDef p0 (.graveyard p0)) elfDorkDef p0 p0
  let elfId := (gBmuRes0.permanentsOf p0).find? (·.name == elfDorkDef.name) |>.get!.id
  let gBmuRes1 := gBmuRes0.recordPutCounters elfId .plusOnePlusOne 1 (some p0) (cause := some testCause)
  let gBmuSac0 := addPermanent gBmuRes1 sacManaArtDef p0 p0
  let bmuCardId := (gBmuSac0.player p0).graveyard.back!
  let gBmuSacProp := mustApply gBmuSac0 p0 (.castWithBeamMeUp bmuCardId elfId)
  let plainTapAllowedOk := (gBmuSacProp.apply p0 (.tapForMana elfId (.colored .green))).isOk
  let selfSacReservedErr :=
    match gBmuSacProp.apply p0 (.tapForMana elfId (.colored .red)) with
    | .error _ => true | .ok _ => false
  let sacArtId := (gBmuSacProp.permanentsOf p0).find? (·.name == sacManaArtDef.name) |>.get!.id
  let sacReservedErr :=
    match gBmuSacProp.apply p0 (.activateManaAbility sacArtId 0 #[.colored .green] #[elfId]) with
    | .error _ => true | .ok _ => false
  let gBmuCtr0 := addPermanent gBmuRes1 remCtrManaArtDef p0 p0
  let gBmuCtrProp := mustApply gBmuCtr0 p0 (.castWithBeamMeUp (gBmuCtr0.player p0).graveyard.back! elfId)
  let ctrArtId := (gBmuCtrProp.permanentsOf p0).find? (·.name == remCtrManaArtDef.name) |>.get!.id
  let ctrAllowedOk :=
    gBmuCtrProp.hasUsableNonPlainManaAbility p0 gBmuCtrProp.proposedSpell &&
    (gBmuCtrProp.apply p0 (.activateManaAbility ctrArtId 0 #[.colored .green] #[elfId])).isOk
  let beamReserveAndPickOk :=
    mustHold "p8_bmu_src" ((gBmuSacProp.manaSourcesForProposed p0 gBmuSacProp.proposedSpell.get!).any (fun (o, _) => o.id == elfId)) &&
    mustHold "p8_bmu_plainTap" plainTapAllowedOk &&
    mustHold "p8_bmu_selfSacErr" selfSacReservedErr &&
    mustHold "p8_bmu_noNonPlainSac" (!gBmuSacProp.hasUsableNonPlainManaAbility p0 gBmuSacProp.proposedSpell) &&
    mustHold "p8_bmu_sacErr" sacReservedErr &&
    mustHold "p8_bmu_ctrHasNonPlain" (gBmuCtrProp.hasUsableNonPlainManaAbility p0 gBmuCtrProp.proposedSpell) &&
    mustHold "p8_bmu_ctrActOk" (gBmuCtrProp.apply p0 (.activateManaAbility ctrArtId 0 #[.colored .green] #[elfId])).isOk &&
    ctrAllowedOk
  mustHold "p8_beamReserveAndPick" beamReserveAndPickOk &&
  mustHold "p8.replay" (replayOk #[gBmuSacProp]) &&
  mustHold "p8.replay" (replayOk #[gBmuCtrProp])

#guard
  -- 4. Crew power multiplier (`effectiveCrewPower`) & negative-power clamping in `Agent` & `ManaSolver`:
  let vehDef : CardDef := {
    name := "P8 Crew4Veh", types := #[.artifact], subtypes := #[.vehicle]
    power := some (.fixed 5), toughness := some (.fixed 5)
    keywords := #[.crew 4]
  }
  let pilotDef : CardDef := {
    creature "P8 DoublePilot" (ManaCost.ofGeneric 2) #[.pilot] 2 2 with
    staticAbilities := #[.ruleModifying none (.game (.crewStationPowerMultiplier .self 2))]
  }
  let negBearDef : CardDef := { bear with name := "P8 NegBear" }
  let gCrew0 :=
    addPermanent (addPermanent (addPermanent g0 vehDef p0 p0) pilotDef p0 p0) negBearDef p0 p0
  let vehId := (gCrew0.permanentsOf p0).find? (·.name == vehDef.name) |>.get!.id
  let pilotObj := (gCrew0.permanentsOf p0).find? (·.name == pilotDef.name) |>.get!
  let negBearId := (gCrew0.permanentsOf p0).find? (·.name == negBearDef.name) |>.get!.id
  let gCrew1 := gCrew0.createEffect (.pump negBearId (-4) 0) (cause := some testCause)
  let negBearObj := gCrew1.object! negBearId
  let agentActVeh :=
    match Agent.choose gCrew1 p0 with
    | some (.activate sid _) => sid == vehId
    | _ => false
  -- Paid crew-cost activated ability (`{G}, Tap creatures with total power >= 4`):
  -- with 1 Elf mana dork + 2/2 double-power Pilot (effective crew power 4), tapping the Elf for `{G}`
  -- still preserves the Crew 4 post-mana cost via `effectiveCrewPowerInt`!
  let paidVehDef : CardDef := {
    name := "P8 PaidCrew4Veh", types := #[.artifact], subtypes := #[.vehicle]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[
        .mana (ManaCost.ofColor .green),
        .tapObjects (.totalPowerAtLeast (.const 4))
          (.all #[.otherThan .this, .hasType .creature, .tapped false, .controlledBy .you])
      ]
      effect := Effect.gainLife 1
    }]
  }
  let gPaidCrew0 :=
    addPermanent (addPermanent (addPermanent g0 paidVehDef p0 p0) pilotDef p0 p0) elfDorkDef p0 p0
  let paidVehId := (gPaidCrew0.permanentsOf p0).find? (·.name == paidVehDef.name) |>.get!.id
  let gPaidCrewProp := mustApply gPaidCrew0 p0 (.activate paidVehId 0)
  let paidCrewProp := gPaidCrewProp.proposedSpell.get!
  let crewMultiplierOk :=
    gCrew1.effectiveCrewPower pilotObj vehId == 4 &&
    gCrew1.effectiveCrewPower negBearObj vehId == 0 &&
    agentActVeh &&
    gPaidCrewProp.hasCostPreservingPaymentSubset (gPaidCrewProp.player p0).manaPool paidCrewProp.cost
      (gPaidCrewProp.manaSourcesForProposed p0 paidCrewProp)
      (gPaidCrewProp.proposedManaSpend paidCrewProp) (some (p0, paidCrewProp))
  -- 5. Non-greedy `Mana.solveTwobridsPay`: spends restricted `{R}`+`{G}` over plain `{W}` for `{2/W}`:
  let creaRestr : ManaSpendRestriction := .onlyForSpells (.hasType .creature)
  let twobridPool : ManaPool := {
    units := #[
      { mana := .colored .white },
      { mana := .colored .red, restriction := some creaRestr },
      { mana := .colored .green, restriction := some creaRestr }
    ]
  }
  let twobridCost : ManaCost := { symbols := #[.twobrid .white] }
  let creaSpend := ManaSpend.forSpell (types := #[.creature])
  let twobridNonGreedyOk :=
    match twobridPool.payUnits? twobridCost creaSpend with
    | some (rem, spent) =>
      spent.size == 2 &&
      spent.all (fun u => u.restriction == some creaRestr) &&
      rem.units == #[{ mana := .colored .white }]
    | none => false
  -- 6. `ManaSolver` flow planner (noncreature preference + `.combination`), binary-searched
  --    `maxAffordableX` on 25 lands, and exact `O(|P|)` forced-source probing on >20 sources:
  let combLandDef : CardDef := {
    name := "P8 SimicComb", types := #[.land]
    activatedAbilities := #[
      ActivatedAbility.manaAbility (.combination (.explicit #[.colored .blue, .colored .green]) (.const 2))
    ]
  }
  let gPlan0 := addPermanent (addPermanent g0 combLandDef p0 p0) elfDorkDef p0 p0
  let combId := (gPlan0.permanentsOf p0).find? (·.name == combLandDef.name) |>.get!.id
  let ugCost : ManaCost := { symbols := #[.colored .blue, .colored .green] }
  let planCombOk :=
    match gPlan0.planStandaloneManaPayment p0 ugCost with
    | some plan =>
      plan.steps.size == 1 && plan.steps[0]!.1.id == combId
    | none => false
  mustHold "p8_crewMultiplier" crewMultiplierOk &&
  mustHold "p8.replay" (replayOk #[gCrew1]) &&
  mustHold "p8.replay" (replayOk #[gPaidCrewProp]) &&
  mustHold "p8_twobridNonGreedy" twobridNonGreedyOk &&
  mustHold "p8_planComb" planCombOk

#guard
  -- 25 Forests paying `{X}{G}` -> `maxAffordableX == 24`:
  let g25 := Id.run do
    let mut g := g0
    for _ in [0 : 25] do
      g := addPermanent g forest p0 p0
    return g
  let xGreenCost : ManaCost := { symbols := #[.x, .colored .green] }
  let maxX25Ok := g25.maxAffordableX p0 xGreenCost == 24
  -- 22 Forests + 1 Island + 1 Mountain (`n = 24 > 20`) paying `{U}{R}`:
  -- `uniquePayingSourceSet` finds exact forced 2-source set `{Island, Mountain}`!
  let g24Ur :=
    let g22 := Id.run do
      let mut g := g0
      for _ in [0 : 22] do
        g := addPermanent g forest p0 p0
      return g
    addPermanent (addPermanent g22 island p0 p0) mountain p0 p0
  let urCost : ManaCost := { symbols := #[.colored .blue, .colored .red] }
  let urSources := g24Ur.manaSources p0
  let forced24Ok :=
    urSources.size == 24 &&
    match g24Ur.uniquePayingSourceSet (g24Ur.player p0).manaPool urCost urSources with
    | some sub =>
      sub.size == 2 &&
      sub.any (fun (o, _) => o.name == "Island") &&
      sub.any (fun (o, _) => o.name == "Mountain")
    | none => false
  -- 22 Forests + 2 Islands (`n = 24 > 20`) paying `{U}`: NOT unique -> `none`:
  let g24UU :=
    let g22 := Id.run do
      let mut g := g0
      for _ in [0 : 22] do
        g := addPermanent g forest p0 p0
      return g
    addPermanent (addPermanent g22 island p0 p0) island p0 p0
  let nonUnique24Ok :=
    (g24UU.uniquePayingSourceSet (g24UU.player p0).manaPool (ManaCost.ofColor .blue) (g24UU.manaSources p0)).isNone
  mustHold "p8_maxX25" maxX25Ok &&
  mustHold "p8_forced24" forced24Ok &&
  mustHold "p8_nonUnique24" nonUnique24Ok

end Part28aG9


end Phase8Regressions

end Mtg.Engine.EventTests.Shard1_1

-- Merged from Part28f.lean
namespace Mtg.Engine.EventTests.Shard1_2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 18 Regressions: live *De-evolve* (can still attack, preserves noncreature subtypes
via `.setAndKeepNoncreatureSubtypes`), `StaticCombatRule.cantBlockMatching`, *Galvanizing Tenor* /
*Martok, Hero of the Empire* Battlefront `upToX` target bounds, *Dominion Infiltration* `chosenX`
bounds, *Pure Energy* CR 601.2d counter distribution & Ruling 1115 illegal target handling,
mandatory 2nd-mode enforcement on `"Choose two —"` and Teamwork modal spells (plus optional
1-mode decline preservation), *Quark, Humble Proprietor* blocking Treasure additional-cost
sacrifices, *Reconnaissance Partition* counter-removal cost (unambiguous & multi-kind), *Q, Stacking
the Deck* exile-zone grant + activation + casting copy + priority auto-pass (including Suspend),
self-sacrificing & modal `keepUntilEot`, non-boast `exileManaSymbols?`, scoped/emblem
`powerUpActivationLimit`, `interveningIf?` mana triggers, timed/finite `.preventDamage` &
`.preventDamageToPlayer`, and `replayOk` -/
section Phase18Regressions

-- Block 1: Defect #23 — layer/combat, targeting, divided counters, modal & sacrifice casting.
namespace Part28cG5

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 18 regression guard failed: {label}"

private def fails {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1

private def g3 : Game := emptyHand (g0.change (.addPlayer { id := p2, name := "Liliana" })) p2

private def crBear : CardDef := creature "P18 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def crElf : CardDef := creature "P18 Elf" (ManaCost.ofGeneric 1) #[.elf] 1 1

private def crOgre : CardDef := creature "P18 Ogre" (ManaCost.ofGeneric 4) #[.ogre] 4 4

private def foodElfDef : CardDef :=
  { creature "P18 Food Elf" (ManaCost.ofGeneric 3) #[.food, .elf] 5 4 with
    types := #[.artifact, .creature] }

private def gDe0 := addPermanent (addPermanent g0 foodElfDef p0 p0) deEvolve p0 p0

private def hostObj0 := (gDe0.permanentsOf p0).find? (·.name == foodElfDef.name) |>.get!

private def deObj0 := (gDe0.permanentsOf p0).find? (·.name == deEvolve.name) |>.get!

private def gDe := gDe0.attachSourceTo deObj0 hostObj0 (cause := some testCause)

private def gDeBlk0 := addPermanent (addPermanent (addPermanent (addPermanent g0 crBear p0 p0) deEvolve p0 p0) foodElfDef p1 p1) crElf p1 p1

private def p0AtkId := ((gDeBlk0.permanentsOf p0).find? (·.name == crBear.name) |>.get!).id

private def deOnOpp := (gDeBlk0.permanentsOf p0).find? (·.name == deEvolve.name) |>.get!

private def oppHost := (gDeBlk0.permanentsOf p1).find? (·.name == foodElfDef.name) |>.get!

private def gDeBlk1 := gDeBlk0.attachSourceTo deOnOpp oppHost (cause := some testCause)

private def gDeOppAtk := mustApply (gDeBlk1.beginStep .declareAttackers) p0 (.declareAttackers #[p0AtkId] (some p1))

-- 2. `StaticCombatRule.cantBlockMatching` evaluated in `canBlock`:
private def redCreature : CardDef := creature "P18 Red Cr" (ManaCost.ofColor .red) #[.goblin] 2 2

private def blueCreature : CardDef := creature "P18 Blue Cr" (ManaCost.ofColor .blue) #[.merfolk] 2 2

private def greenCreature : CardDef := creature "P18 Green Cr" (ManaCost.ofColor .green) #[.elf] 2 2

private def cbmRuleDef : CardDef := {
  name := "P18 CantBlockMatching", types := #[.enchantment],
  staticAbilities := #[.ruleModifying none (.combat (.cantBlockMatching
    (.all #[.hasType .creature, .hasColor (.literal .red)])
    (.all #[.hasType .creature, .hasColor (.literal .blue)])))]
}

private def gCbm0 :=
  addPermanent
    (addPermanent
      (addPermanent
        (addPermanent
          (addPermanent g0 cbmRuleDef p0 p0)
          blueCreature p0 p0)
        greenCreature p0 p0)
      redCreature p1 p1)
    greenCreature p1 p1

private def blueAtkId := ((gCbm0.permanentsOf p0).find? (·.name == blueCreature.name) |>.get!).id

private def greenAtkId := ((gCbm0.permanentsOf p0).find? (·.name == greenCreature.name) |>.get!).id

private def gCbm := mustApply (gCbm0.beginStep .declareAttackers) p0 (.declareAttackers #[blueAtkId, greenAtkId] (some p1))

-- 3. Live *Galvanizing Tenor* and *Martok, Hero of the Empire* Battlefront `upToX` target bounds:
private def gTen0 :=
  addPermanent
    (addPermanent
      (addPermanent g3 galvanizingTenor p0 p0)
      crBear p1 p1)
    crElf p1 p1

private def tenId := (gTen0.permanentsOf p0).find? (·.name == galvanizingTenor.name) |>.get!.id

private def p1Cr1 := (gTen0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id

private def gTenAtk := mustApply (gTen0.beginStep .declareAttackers) p0 (.declareAttackers #[tenId] (some p1))

private def gTenChosen := mustApply gTenAtk p0 (.target (.permanent p1Cr1))

private def gTenRes := gTenChosen.resolveTop

private def gMar0 :=
  addPermanent
    (addPermanent
      (addPermanent
        (addPermanent g3 martokHeroOfTheEmpire p0 p0)
        crBear p0 p0)
      crElf p0 p0)
    crOgre p0 p0

private def marBear := (gMar0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id

private def marElf := (gMar0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id

private def marOgre := (gMar0.permanentsOf p0).find? (·.name == crOgre.name) |>.get!.id

private def gMarAtk := mustApply (gMar0.beginStep .declareAttackers) p0
  (.declareAttackers #[marBear, marElf] none #[some p1, some p2])

private def gMarChosen := mustApply gMarAtk p0 (.targets #[.permanent marBear, .permanent marOgre])

private def gMarRes := gMarChosen.resolveTop

-- 4. Live *Dominion Infiltration* `chosenX` bounds (`X = 2`, `X = 0`, and reversal when < X targets):
private def gDom0 :=
  (insertObject
    (addPermanent
      (addPermanent
        (addPermanent g0 crBear p1 p1)
        crElf p1 p1)
      crOgre p1 p1)
    dominionInfiltration p0 (.hand p0)).addMana p0 (.colored .red) 5 (cause := some testCause)

private def domId := (gDom0.player p0).hand.back!

private def d1 := (gDom0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id

private def d2 := (gDom0.permanentsOf p1).find? (·.name == crElf.name) |>.get!.id

private def gDomCast := mustApply gDom0 p0 (.cast domId)

private def gDomX2 := mustApply gDomCast p0 (.chooseX 2)

private def gDomT2 := mustApply gDomX2 p0 (.targets #[.permanent d1, .permanent d2])

private def gDomPaid := mustApply gDomT2 p0 .pay

private def gDomRes := gDomPaid.resolveTop

private def gDomX0 := mustApply gDomCast p0 (.chooseX 0)

private def gDomX0Decl := mustApply gDomX0 p0 .decline

-- With only 1 opponent creature, announcing X = 2 must reverse cleanly instead of accepting 0 targets.
private def gDomFew0 :=
  (insertObject (addPermanent g0 crBear p1 p1) dominionInfiltration p0 (.hand p0)).addMana
    p0 (.colored .red) 5 (cause := some testCause)

private def domFewId := (gDomFew0.player p0).hand.back!

private def gDomFewX2 := mustApply (mustApply gDomFew0 p0 (.cast domFewId)) p0 (.chooseX 2)

-- 5. Live *Pure Energy* CR 601.2d counter distribution & Ruling 1115 illegal target handling:
private def gPe0 :=
  (insertObject
    (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0)
    pureEnergy p0 (.hand p0)).addMana p0 (.colored .white) 2 (cause := some testCause)

private def peId := (gPe0.player p0).hand.back!

private def peA := (gPe0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id

private def peB := (gPe0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id

private def gPeCast := mustApply gPe0 p0 (.cast peId)

private def gPeSplit := mustApply (mustApply gPeCast p0 (.divideDamage #[(.permanent peA, 1), (.permanent peB, 1)])) p0 .pay

private def gPeSplitRes := gPeSplit.resolveTop

private def gPeSingle := mustApply (mustApply gPeCast p0 (.target (.permanent peA))) p0 .pay

private def gPeSingleRes := gPeSingle.resolveTop

-- Ruling 1115: target 0 (`peA`) leaves before resolution; target 1 (`peB`) still receives only 1 counter.
private def gPeIll := (gPeSplit.move peA .exile none (cause := some testCause)).1.resolveTop

-- 6. Mandatory 2nd-mode enforcement ("Choose two —" and Teamwork) + optional 1-mode decline preservation:
private def gAus0 :=
  (insertObject g0 austereCommand p0 (.hand p0)).addMana p0 (.colored .white) 6 (cause := some testCause)

private def ausId := (gAus0.player p0).hand.back!

private def gAusM0 := mustApply (mustApply gAus0 p0 (.cast ausId)) p0 (.chooseMode 0)

private def gAusM1 := mustApply gAusM0 p0 (.chooseMode 1)

-- Optional "you may choose two instead" (*Flame of Anor* while controlling a Wizard): 1-mode decline still works!
private def wizDef : CardDef := creature "P18 Wizard" (ManaCost.ofGeneric 2) #[.wizard] 2 2

private def gFla0 :=
  (insertObject
    (addPermanent (addPermanent g0 wizDef p0 p0) crBear p1 p1)
    flameOfAnor p0 (.hand p0))
    |>.addMana p0 (.colored .blue) 2 (cause := some testCause)
    |>.addMana p0 (.colored .red) 1 (cause := some testCause)

private def flaId := (gFla0.player p0).hand.back!

private def gFlaCast := mustApply gFla0 p0 (.cast flaId)

private def gFlaM0 := mustApply gFlaCast p0 (.chooseMode 0)

private def gFlaDecl1 := mustApply gFlaM0 p0 .decline

#guard
  -- 1. Live *De-evolve* (can still attack, cannot block, loses other creature types, keeps noncreature subtypes):
  let salamanderSub : CardSubtype := CardSubtype.ofOracleD "Salamander"
  let hostObj := gDe.object! hostObj0.id
  let oppElfId := ((gDeBlk0.permanentsOf p1).find? (·.name == crElf.name) |>.get!).id
  let deAstKeepsNoncreature : Bool :=
    deEvolve.staticAbilities.any fun
      | .continuous _ _ mod =>
        mod.flatten.any fun
          | .modifyTypes tm => tm.mode == .setAndKeepNoncreatureSubtypes && tm.subtypes == #[salamanderSub]
          | _ => false
      | _ => false
  let deEvolveOk :=
    deAstKeepsNoncreature &&
    gDe.power hostObj == 1 &&
    gDe.toughness hostObj == 4 &&
    gDe.hasSubtype hostObj salamanderSub &&
    gDe.hasSubtype hostObj .food &&
    !gDe.hasSubtype hostObj .elf &&
    gDe.canAttack hostObj &&
    gDeOppAtk.canBlock (gDeOppAtk.object! oppElfId) (gDeOppAtk.object! p0AtkId) &&
    !gDeOppAtk.canBlock (gDeOppAtk.object! oppHost.id) (gDeOppAtk.object! p0AtkId)
  let redBlkId := ((gCbm0.permanentsOf p1).find? (·.name == redCreature.name) |>.get!).id
  let greenBlkId := ((gCbm0.permanentsOf p1).find? (·.name == greenCreature.name) |>.get!).id
  let cantBlockMatchingOk :=
    !gCbm.canBlock (gCbm.object! redBlkId) (gCbm.object! blueAtkId) &&
    gCbm.canBlock (gCbm.object! redBlkId) (gCbm.object! greenAtkId) &&
    gCbm.canBlock (gCbm.object! greenBlkId) (gCbm.object! blueAtkId)
  mustHold "p18_deEvolve" deEvolveOk &&
  mustHold "p18_cantBlockMatching" cantBlockMatchingOk

#guard
  let p1Cr2 := (gTen0.permanentsOf p1).find? (·.name == crElf.name) |>.get!.id
  let tenTrigObj := gTenAtk.objectAwaitingTargets.get!
  let tenorOk :=
    gTenAtk.pending == .chooseTargets p0 &&
    gTenAtk.announcedTargetBounds tenTrigObj == (0, 1) &&
    fails (gTenAtk.apply p0 (.targets #[.permanent p1Cr1, .permanent p1Cr2])) &&
    (gTenRes.object! p1Cr1).status.goaded &&
    !(gTenRes.object! p1Cr2).status.goaded
  let marTrigObj := gMarAtk.objectAwaitingTargets.get!
  let martokOk :=
    gMarAtk.pending == .chooseTargets p0 &&
    gMarAtk.announcedTargetBounds marTrigObj == (0, 2) &&
    fails (gMarAtk.apply p0 (.targets #[.permanent marBear, .permanent marElf, .permanent marOgre])) &&
    (gMarRes.object! marBear).status.plusOnePlusOne == 1 &&
    (gMarRes.object! marOgre).status.plusOnePlusOne == 1 &&
    (gMarRes.object! marElf).status.plusOnePlusOne == 0
  mustHold "p18_tenor" tenorOk &&
  mustHold "p18_martok" martokOk

#guard
  let d3 := (gDom0.permanentsOf p1).find? (·.name == crOgre.name) |>.get!.id
  let domObjX2 := gDomX2.objectAwaitingTargets.get!
  let domObjX0 := gDomX0.objectAwaitingTargets.get!
  let dominionOk :=
    gDomX2.pending == .chooseTargets p0 &&
    gDomX2.announcedTargetBounds domObjX2 == (2, 2) &&
    fails (gDomX2.apply p0 .decline) &&
    fails (gDomX2.apply p0 (.target (.permanent d1))) &&
    fails (gDomX2.apply p0 (.targets #[.permanent d1, .permanent d2, .permanent d3])) &&
    ((gDomRes.permanentsOf p0).filter (·.printed.isToken)).size == 2 &&
    gDomX0.pending == .chooseTargets p0 &&
    gDomX0.announcedTargetBounds domObjX0 == (0, 0) &&
    fails (gDomX0.apply p0 (.target (.permanent d1))) &&
    gDomX0Decl.pending == .activateManaAbilities p0 &&
    gDomFewX2.proposedSpell.isNone &&
    gDomFewX2.pending == .none &&
    (gDomFewX2.object! domFewId).zone == .hand p0
  mustHold "p18_dominionInfiltration" dominionOk

#guard
  let pureEnergyOk :=
    gPeCast.pending == .chooseTargets p0 &&
    gPeCast.announcingDividedDamage &&
    fails (gPeCast.apply p0 (.divideDamage #[(.permanent peA, 0), (.permanent peB, 2)])) &&
    fails (gPeCast.apply p0 (.divideDamage #[(.permanent peA, 1)])) &&
    fails (gPeCast.apply p0 (.divideDamage #[(.permanent peA, 2), (.permanent peB, 1)])) &&
    (gPeSplitRes.object! peA).status.plusOnePlusOne == 1 &&
    (gPeSplitRes.object! peB).status.plusOnePlusOne == 1 &&
    (gPeSingleRes.object! peA).status.plusOnePlusOne == 2 &&
    (gPeSingleRes.object! peB).status.plusOnePlusOne == 0 &&
    (gPeIll.object! peB).status.plusOnePlusOne == 1
  mustHold "p18_pureEnergy" pureEnergyOk

#guard
  -- Teamwork modal spell: `minModesFor` raises from 1 to 2 when teamwork is announced, and 1-mode decline fails.
  let twThreeModal : CardDef := {
    widowSBite with
    name := "P18 Teamwork Three"
    spellAbility := some {
      effect := {
        body := .chooseModes {
          minModes := .const 1, maxModes := .const 1
          altCountIf? := some (.castPred (.teamworkPaid .this), .const 2, .const 3)
          modes := #[Effect.gainLife 1, Effect.gainLife 2, Effect.gainLife 3]
        }
      }
    }
  }
  let gTw0 :=
    (insertObject (addPermanent g0 crOgre p0 p0) twThreeModal p0 (.hand p0)).addMana
      p0 (.colored .black) 2 (cause := some testCause)
  let twId := (gTw0.player p0).hand.back!
  let twOgreId := (gTw0.permanentsOf p0).find? (·.name == crOgre.name) |>.get!.id
  let gTwCast := mustApply gTw0 p0 (.cast twId)
  let twSpellId := gTwCast.proposedSpell.get!.spellId
  let twMinBefore := gTwCast.minModesFor p0 twThreeModal
  let gTwMode0 := mustApply gTwCast p0 (.chooseMode 0)
  let gTwWithTw :=
    ((gTwMode0.record (GameEvent.announced gTwMode0.turnNumber twSpellId (costs := #[.teamwork #[twOgreId]])
      (cause := some (.costPayment .teamwork p0 (some twSpellId))))).changeProposal (.teamworkPaid true)).change
      (.pending (.chooseMode p0))
  let twMinAfter := gTwWithTw.minModesFor p0 twThreeModal
  let modalEnforceOk :=
    gAusM0.pending == .chooseMode p0 &&
    fails (gAusM0.apply p0 .decline) &&
    gAusM1.pending == .activateManaAbilities p0 &&
    twMinBefore == 1 &&
    twMinAfter == 2 &&
    fails (gTwWithTw.apply p0 .decline) &&
    gFlaCast.maxModesFor p0 flameOfAnor == 2 &&
    gFlaCast.minModesFor p0 flameOfAnor == 1 &&
    gFlaM0.pending == .chooseMode p0 &&
    gFlaDecl1.pending == .chooseTargets p0
  mustHold "p18_modalEnforce" modalEnforceOk

#guard
  let replayOk (gs : Array Game) : Bool :=
    gs.all fun g => Game.replayEvents g.events == g
  -- 7. Live *Quark, Humble Proprietor* blocking Treasure additional-cost sacrifices:
  let gQk0 :=
    (insertObject
      (insertObject
        (addPermanent (addPermanent (addPermanent g0 quarkHumbleProprietor p0 p0) Game.treasureToken p0 p0) crBear p1 p1)
        improvisedClub p0 (.hand p0))
      stirUpTrouble p0 (.hand p0))
      |>.addMana p0 (.colored .red) 2 (cause := some testCause)
      |>.addMana p0 (.colored .black) 1 (cause := some testCause)
  let qkTreas := (gQk0.permanentsOf p0).find? (·.name == Game.treasureToken.name) |>.get!
  let qkQuark := (gQk0.permanentsOf p0).find? (·.name == quarkHumbleProprietor.name) |>.get!
  let clubId := (gQk0.player p0).hand[0]!
  let stirId := (gQk0.player p0).hand[1]!
  let qkChoicesNoSelf := gQk0.sacrificeCreatureOrArtifactChoices p0 qkQuark.id
  let artOnlyClub : CardDef :=
    fromOracle [
      "P18 Art Sac Spell",
      "{1}{R}",
      "Instant",
      "As an additional cost to cast this spell, sacrifice an artifact.",
      "P18 Art Sac Spell deals 4 damage to any target."
    ]
  let gQkArt := insertObject gQk0 artOnlyClub p0 (.hand p0)
  let artClubId := (gQkArt.player p0).hand.back!
  let artSacOrPay : CardDef :=
    fromOracle [
      "P18 Art Sac Or Pay",
      "{B}",
      "Sorcery",
      "As an additional cost to cast this spell, sacrifice an artifact or pay {4}.",
      "Destroy target creature."
    ]
  let gQkOrPay := insertObject gQk0 artSacOrPay p0 (.hand p0)
  let artOrPayId := (gQkOrPay.player p0).hand.back!
  let gQkOrPayRich := gQkOrPay.addMana p0 .colorless 4 (cause := some testCause)
  -- Casting *Improvised Club* with Quark + Treasure in play: trying to sacrifice Treasure must fail, Quark succeeds!
  let gClubCast := mustApply gQk0 p0 (.cast clubId)
  let gClubTgt := mustApply gClubCast p0 (.target (.player p1))
  let gClubPay := mustApply gClubTgt p0 .pay
  let quarkOk :=
    gQk0.cantSacrificeObject p0 qkTreas &&
    !gQk0.cantSacrificeObject p0 qkQuark &&
    qkChoicesNoSelf.isEmpty &&
    (gQkArt.mandatorySacrificeError? p0 artClubId artOnlyClub).isSome &&
    fails (gQkArt.apply p0 (.cast artClubId)) &&
    !gQkOrPay.canPayAnnouncedAdditionalWith p0 (gQkOrPay.object! artOrPayId)
      (fun _ _ c => (gQkOrPay.player p0).manaPool.canPay c {}) &&
    gQkOrPayRich.canPayAnnouncedAdditionalWith p0 (gQkOrPayRich.object! artOrPayId)
      (fun _ _ c => (gQkOrPayRich.player p0).manaPool.canPay c {}) &&
    fails (gClubPay.apply p0 (.sacrifice qkTreas.id)) &&
    !(fails (gClubPay.apply p0 (.sacrifice qkQuark.id))) &&
    (gQk0.findObject? stirId).isSome
  mustHold "p18_quark" quarkOk &&
  mustHold "p18.block1.replay" (replayOk #[
    gDe, gDeOppAtk, gCbm, gTenRes, gMarRes, gDomRes, gDomX0Decl, gDomFewX2,
    gPeSplitRes, gPeSingleRes, gPeIll, gAusM1, gFlaDecl1, gClubPay
  ])

-- Block 2: Defect #24 — self counter-removal cost, exile-zone activation & priority,
-- ManaAbilities fixes, and timed/finite damage prevention.

end Part28cG5

namespace Part28cG6

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 18 regression guard failed: {label}"

private def replayOk (gs : Array Game) : Bool :=
  gs.all fun g => Game.replayEvents g.events == g

private def g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1

private def crBear : CardDef := creature "P18B Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

#guard
  let fails {α : Type} : Except String α → Bool
    | .error _ => true
    | .ok _ => false
  -- 1. Live *Reconnaissance Partition* (`.removeCounters cnt none .self`):
  --    blocked at 0 counters, removes 1 charge counter unambiguously, prompts `.counterKinds` with 2 kinds.
  let gRp0 := addPermanent g0 reconnaissancePartition p0 p0
  let rpId := (gRp0.permanentsOf p0).find? (·.name == reconnaissancePartition.name) |>.get!.id
  let rpAb := (gRp0.activatedAbilitiesOf (gRp0.object! rpId))[0]!
  -- At 0 counters, cannot activate.
  let rpZeroBlocked :=
    !gRp0.canActivate p0 (gRp0.object! rpId) rpAb (idx? := some 0) &&
    fails (gRp0.apply p0 (.activate rpId 0))
  -- Add 2 charge counters -> activates unambiguously (mode 1: draw a card), removes 1 charge counter.
  let gRp2 :=
    insertObject (gRp0.putCountersCore rpId .charge 2 (cause := some testCause)) crBear p0 (.library p0)
  let gRpAct := mustApply gRp2 p0 (.activate rpId 0)
  let gRpDone := mustApply gRpAct p0 (.chooseMode 1)
  let gRpRes := gRpDone.resolveTop
  -- Add a +1/+1 counter alongside the charge counters -> activating opens `.counterKinds` prompt.
  let gRpMix := gRp2.putCountersCore rpId .plusOnePlusOne 1 (cause := some testCause)
  let gRpMixAct := mustApply gRpMix p0 (.activate rpId 0)
  let gRpMixPrompt := mustApply gRpMixAct p0 (.chooseMode 1)
  let gRpMixChosen := mustApply gRpMixPrompt p0 (.chooseMode 0)
  let rpPromptKindsOk : Bool :=
    match gRpMixPrompt.pending with
    | .resolutionChoice q (.payProposalCost sid (.counterKinds _ _ tid kinds _ _)) =>
      q == p0 && sid == rpId && tid == rpId &&
        kinds.contains .charge && kinds.contains .plusOnePlusOne
    | _ => false
  let rpOk :=
    rpZeroBlocked &&
    gRp2.canActivate p0 (gRp2.object! rpId) rpAb (idx? := some 0) &&
    gRpDone.pending == .none &&
    (gRpDone.object! rpId).status.charge == 1 &&
    (gRpDone.object! rpId).status.tapped &&
    (gRpRes.player p0).hand.size == 1 &&
    rpPromptKindsOk &&
    gRpMixChosen.pending == .none &&
    (gRpMixChosen.object! rpId).status.charge + (gRpMixChosen.object! rpId).status.plusOnePlusOne == 2
  mustHold "p18_reconPartition" rpOk &&
  mustHold "p18.block2.replay" (replayOk #[gRpRes]) &&
  mustHold "p18.block2.replay" (replayOk #[gRpMixChosen])

#guard
  let crElf : CardDef := creature "P18B Elf" (ManaCost.ofGeneric 1) #[.elf] 1 1
  -- 2. Live *Q, Stacking the Deck* exile-zone grant + activation + cast copy + priority auto-pass (incl. Suspend):
  let clearLib (g : Game) (p : PlayerId) : Game :=
    (g.player p).library.foldl (fun acc id => (acc.move id (.graveyard p) none (cause := some testCause)).1) g
  let gQ0 :=
    (insertObject
      (insertObject
        (addPermanent (clearLib g0 p0) qStackingTheDeck p0 p0)
        crBear p0 (.library p0))
      crElf p0 (.hand p0))
      |>.addMana p0 (.colored .green) 2 (cause := some testCause)
  let qId := (gQ0.permanentsOf p0).find? (·.name == qStackingTheDeck.name) |>.get!.id
  let handCardId := (gQ0.player p0).hand.back!
  let qTrig := qStackingTheDeck.triggeredAbilities[0]!
  let gQTrig0 := gQ0.applyTriggeredAbility p0 qTrig (some qId)
  let gQTrig :=
    match gQTrig0.pending with
    | .resolveRandom (.shuffleLibrary _) => mustApply gQTrig0 p0 (.supplyOrder #[])
    | _ => gQTrig0
  let qExBear? := (gQTrig.zoneObjects .exile).find? (·.name == crBear.name)
  let qExId := (qExBear?.map (·.id)).getD ⟨0⟩
  let qExAbs := match qExBear? with | some o => gQTrig.activatedAbilitiesOf o | none => #[]
  -- Remove `qId` and give `p0` an uncastable expensive card in hand so ONLY the exiled card's ability gives priority action!
  let bigUnplayable : CardDef := creature "P18B Big" (ManaCost.ofGeneric 9) #[.dragon] 9 9
  let gQPrio :=
    insertObject
      ((emptyHand ((gQTrig.move qId (.graveyard p0) none (cause := some testCause)).1) p0).emptyManaPools)
      bigUnplayable p0 (.hand p0)
  let gQPrioOppTurn := { gQPrio with activePlayer := p1 }
  -- Activate the exiled card's granted ability, exile `handCardId` from hand, resolve, and cast the copy!
  let gQAct0 := mustApply gQTrig p0 (.activate qExId 0)
  let gQAct1 := mustApply gQAct0 p0 (.choosePermanents #[handCardId])
  let gQRes := gQAct1.resolveTop
  let qCopyId :=
    match gQRes.pending with
    | .resolutionChoice _ (.castDuringResolution spec) => spec.eligible[0]!
    | _ => ⟨0⟩
  let gQCastCopy := mustApply (mustApply gQRes p0 (.cast qCopyId)) p0 .pay
  let gQCopyEntered := gQCastCopy.resolveTop
  -- `hasGameStatePriorityAction` detects affordable Suspend cards in hand (and returns false when unaffordable).
  let gSuspNoMana := insertObject g0 chronomanticEscape p0 (.hand p0)
  let gSuspWithMana := gSuspNoMana.addMana p0 (.colored .white) 3 (cause := some testCause)
  let qAndPriorityOk :=
    qExBear?.isSome &&
    qExAbs.size == 1 &&
    qExAbs[0]!.isFromExile &&
    gQPrio.hasGameStatePriorityAction p0 &&
    !gQPrioOppTurn.hasGameStatePriorityAction p0 &&
    gQAct1.pending == .none &&
    (gQAct1.findObject? handCardId).isNone &&
    (gQAct1.zoneObjects .exile).any (·.name == crElf.name) &&
    gQCopyEntered.pending == .none &&
    (gQCopyEntered.permanentsOf p0).any (·.name == crBear.name) &&
    !gSuspNoMana.hasGameStatePriorityAction p0 &&
    gSuspWithMana.hasGameStatePriorityAction p0
  mustHold "p18_qAndPriority" qAndPriorityOk &&
  mustHold "p18.block2.replay" (replayOk #[gQCopyEntered])

#guard
  -- 3. `ManaAbilities.lean` fixes:
  -- (a) Self-sacrificing and modal `keepUntilEot` mana abilities preserve mana through `emptyManaPools`:
  let sacKeepManaDef : CardDef := {
    name := "P18B Sac Keep Mana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.sacrifice (.count (.const 1)) .self]
      effect := { body := .player (.addMana .you {
        spec := .sequence #[(.colored .red, .const 2)]
        dontLoseUntilEot := true
      }) }
    }]
  }
  let modalKeepManaDef : CardDef := {
    name := "P18B Modal Keep Mana"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.sacrifice (.count (.const 1)) .self]
      effect := { body := .chooseModes {
        minModes := .const 1, maxModes := .const 1
        modes := #[
          { body := .player (.addMana .you {
              spec := .sequence #[(.colored .green, .const 1)]
              dontLoseUntilEot := true
            }) },
          { body := .player (.addMana .you {
              spec := .sequence #[(.colored .blue, .const 1)]
              dontLoseUntilEot := false
            }) }
        ]
      } }
    }]
  }
  let gKm0 := addPermanent (addPermanent g0 sacKeepManaDef p0 p0) modalKeepManaDef p0 p0
  let kmSacId := (gKm0.permanentsOf p0).find? (·.name == sacKeepManaDef.name) |>.get!.id
  let kmModId := (gKm0.permanentsOf p0).find? (·.name == modalKeepManaDef.name) |>.get!.id
  let gKm1 := mustApply gKm0 p0 (.activateManaAbility kmSacId 0 #[.colored .red, .colored .red])
  let gKm2 := mustApply gKm1 p0 (.activateManaAbility kmModId 0 #[.colored .green])
  let gKmStep := gKm2.emptyManaPools
  let gKmEot := (gKm2.beginStep .cleanup).emptyManaPools
  let keepUntilEotOk :=
    (gKm1.findObject? kmSacId).isNone &&
    (gKm1.player p0).graveyard.any (fun id => (gKm1.object! id).name == sacKeepManaDef.name) &&
    (gKm2.findObject? kmModId).isNone &&
    (gKm2.player p0).graveyard.any (fun id => (gKm2.object! id).name == modalKeepManaDef.name) &&
    (gKmStep.player p0).manaPool.red == 2 &&
    (gKmStep.player p0).manaPool.green == 1 &&
    (gKmEot.player p0).manaPool.total == 0
  mustHold "p18_keepUntilEot" keepUntilEotOk &&
  mustHold "p18.block2.replay" (replayOk #[gKmStep]) &&
  mustHold "p18.block2.replay" (replayOk #[gKmEot])

#guard
  -- (b) Non-boast `exileManaSymbols?` abilities activate without attacking and do not record `isBoast`:
  let nonBoastAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.exile (.totalManaSymbolsAtLeast (some .black) (.const 15))
      { zones := #[.graveyard], owner := .ofPlayer .you } (.filter .anyObject)]
    effect := Effect.gainLife 2
    tag? := none
  }
  let nonBoastManaAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.exile (.totalManaSymbolsAtLeast (some .black) (.const 2))
      { zones := #[.graveyard], owner := .ofPlayer .you } (.filter .anyObject)]
    effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .black, .const 1)] }) }
    tag? := none
  }
  let nonBoastSrcDef : CardDef := { crBear with name := "P18B NonBoast", activatedAbilities := #[nonBoastAb, nonBoastManaAb] }
  let blackCardDef : CardDef := {
    name := "P18B Black Card"
    manaCost := { symbols := Array.replicate 15 (.colored .black) }
    types := #[.sorcery]
  }
  let gNb0 := insertObject (addPermanent g0 nonBoastSrcDef p0 p0) blackCardDef p0 (.graveyard p0)
  let nbId := (gNb0.permanentsOf p0).find? (·.name == nonBoastSrcDef.name) |>.get!.id
  let nbGyId := (gNb0.player p0).graveyard.back!
  let nbPreIdx := gNb0.events.size
  let gNbAct := mustApply gNb0 p0 (.activate nbId 0)
  let gNbPaid := mustApply gNbAct p0 (.choosePermanents #[nbGyId])
  let gNbMana := mustApply gNb0 p0 (.activateManaAbility nbId 0 #[.colored .black] #[nbGyId])
  let nbRecordedBoast : Bool :=
    (gNbPaid.events.extract nbPreIdx gNbPaid.events.size).any fun e =>
      match e.change with
      | .rules (.cast (.abilityActivated _ _ _ (.nonMana _ _ _ isBoast _ _))) => isBoast
      | _ => false
  let nonBoastOk :=
    gNb0.canActivate p0 (gNb0.object! nbId) nonBoastAb (idx? := some 0) &&
    gNbPaid.pending == .none &&
    (gNbPaid.findObject? nbGyId).isNone &&
    (gNbPaid.zoneObjects .exile).any (·.name == blackCardDef.name) &&
    !nbRecordedBoast &&
    (gNbMana.player p0).manaPool.black == 1
  mustHold "p18_nonBoast" nonBoastOk &&
  mustHold "p18.block2.replay" (replayOk #[gNbPaid])

#guard
  -- (c)–(d) `powerUpActivationLimit` scope/emblem & `triggeredTapForManaUnits` `interveningIf?`:
  let heroDef : CardDef := creature "P18B Hero" (ManaCost.ofGeneric 2) #[.hero] 2 2
  let scopedPuDef : CardDef := {
    name := "P18B Hero PU Scope", types := #[.enchantment],
    staticAbilities := #[.ruleModifying none (.player (.extraAbilityActivation .powerUp
      { zones := .battlefield, pred := .all #[.hasSubtype (.literal .hero), .controlledBy .you] } 1))]
  }
  let emblemPuDef : CardDef := {
    name := "P18B PU Emblem", types := #[],
    staticAbilities := #[.ruleModifying none (.player (.extraAbilityActivation .powerUp
      { zones := .battlefield, pred := .all #[.hasType .creature, .controlledBy .you] } 1))]
  }
  let gPu0 := addPermanent (addPermanent (addPermanent g0 scopedPuDef p0 p0) heroDef p0 p0) crBear p0 p0
  let puHero := (gPu0.permanentsOf p0).find? (·.name == heroDef.name) |>.get!
  let puBear := (gPu0.permanentsOf p0).find? (·.name == crBear.name) |>.get!
  let gPuEmb := insertObject gPu0 emblemPuDef p0 .command
  let powerUpScopeOk :=
    gPu0.powerUpActivationLimit p0 (some puHero) == 2 &&
    gPu0.powerUpActivationLimit p0 (some puBear) == 1 &&
    gPuEmb.powerUpActivationLimit p0 (some puHero) == 3 &&
    gPuEmb.powerUpActivationLimit p0 (some puBear) == 2
  let condTapManaTrig : TriggeredAbility := {
    word := .whenever
    pattern := .activateAbility .you (.hasType .land) (.tappedForMana none)
    interveningIf? := some (.playerPred .you (.controls { zones := .battlefield, pred := .hasSubtype (.literal .hero) } (.const 1)))
    effect := { body := .player (.addMana .you { spec := .sequence #[(.colored .green, .const 1)] }) }
  }
  let condManaEnchDef : CardDef := {
    name := "P18B Cond Mana Trig", types := #[.enchantment],
    triggeredAbilities := #[condTapManaTrig]
  }
  let gTmNoHero := addPermanent (addPermanent g0 condManaEnchDef p0 p0) forest p0 p0
  let tmForestNo := (gTmNoHero.permanentsOf p0).find? (·.name == forest.name) |>.get!.id
  let gTmTapNo := mustApply gTmNoHero p0 (.tapForMana tmForestNo (.colored .green))
  let gTmWithHero := addPermanent gTmNoHero heroDef p0 p0
  let gTmTapYes := mustApply gTmWithHero p0 (.tapForMana tmForestNo (.colored .green))
  mustHold "p18_powerUpScope" powerUpScopeOk &&
  mustHold "p18_triggeredManaIf" ((gTmTapNo.player p0).manaPool.green == 1 && (gTmTapYes.player p0).manaPool.green == 2) &&
  mustHold "p18.block2.replay" (replayOk #[gTmTapNo, gTmTapYes])

private def gP18Prev0 := addPermanent (addPermanent g0 crBear p0 p0) crBear p1 p1
private def p18P0BearId := (gP18Prev0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
private def p18P1BearId := (gP18Prev0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id
private def p18FinitePerm2Eot : Effect := {
  body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamage .self (some (.const 2))))
}

#guard
  -- 4(a)–(c). Timed `.untilEndOfTurn` and finite 3-damage shields on permanent & player:
  let timedPrevEff : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn
      (.preventDamage (.matching { zones := .battlefield, pred := .sameAs (.target 0) }) none))
  }
  let gPrevTimed := gP18Prev0.applyEffect p0 timedPrevEff #[.permanent p18P1BearId]
  let gPrevBlocked := gPrevTimed.dealDamageToPlayer p0 3 (source := some (gPrevTimed.object! p18P1BearId))
    (cause := some testCause)
  let gPrevAfterEot := gPrevTimed.expireMatching (·.duration.endsAtCleanup)
  let gPrevDeals := gPrevAfterEot.dealDamageToPlayer p0 3 (source := some (gPrevAfterEot.object! p18P1BearId))
    (cause := some testCause)
  let finitePermEff : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamage .self (some (.const 3))))
  }
  let gFinP0 := gP18Prev0.applyUnifiedAbility p0 finitePermEff #[] (some p18P0BearId)
  let gFinP1 := gFinP0.dealDamageFrom "Shock" (gFinP0.object! p18P0BearId) 2 (cause := some testCause)
  let gFinP2 := gFinP1.dealDamageFrom "Shock" (gFinP1.object! p18P0BearId) 2 (cause := some testCause)
  let gFinP3 := gFinP2.dealDamageFrom "Ping" (gFinP2.object! p18P0BearId) 1 (cause := some testCause)
  let gFinPEot := gFinP1.expireMatching (·.duration.endsAtCleanup)
  let gFinPAfterEot := gFinPEot.dealDamageFrom "Ping" (gFinPEot.object! p18P0BearId) 1 (cause := some testCause)
  let finitePlayerEff : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamageToPlayer .you (some (.const 3))))
  }
  let gFinPl0 := gP18Prev0.applyEffect p0 finitePlayerEff #[]
  let gFinPl1 := gFinPl0.dealDamageToPlayer p0 2 (cause := some testCause)
  let gFinPl2 := gFinPl1.dealDamageToPlayer p0 2 (cause := some testCause)
  let gFinPl3 := gFinPl2.dealDamageToPlayer p0 2 (cause := some testCause)
  let ok :=
    (gPrevBlocked.player p0).life == (gP18Prev0.player p0).life &&
    (gPrevDeals.player p0).life == (gP18Prev0.player p0).life - 3 &&
    (gFinP1.object! p18P0BearId).status.damage == 0 &&
    (gFinP2.object! p18P0BearId).status.damage == 1 &&
    (gFinP3.object! p18P0BearId).status.damage == 2 &&
    (gFinPAfterEot.object! p18P0BearId).status.damage == 1 &&
    (gFinPl1.player p0).life == (gP18Prev0.player p0).life &&
    (gFinPl2.player p0).life == (gP18Prev0.player p0).life - 1 &&
    (gFinPl3.player p0).life == (gP18Prev0.player p0).life - 3
  mustHold "p18_preventDamageBasic" ok &&
  mustHold "p18.block2.replay" (replayOk #[gPrevBlocked, gPrevDeals, gFinP3, gFinPAfterEot, gFinPl3])

#guard
  -- 4(d)–(f). CR 616.1 choice between competing prevention & damage-multiplication effects:
  let finitePerm2Perm : Effect := {
    body := .installEffect (.applyReplacement .indefinite (.preventDamage .self (some (.const 2))))
  }
  let gTwoSh0 := gP18Prev0.applyUnifiedAbility p0 p18FinitePerm2Eot #[] (some p18P0BearId)
  let eotShieldEid := gTwoSh0.activeEffects.back!.1
  let gTwoSh1 := gTwoSh0.applyUnifiedAbility p0 finitePerm2Perm #[] (some p18P0BearId)
  let permShieldEid := gTwoSh1.activeEffects.back!.1
  let gTwoShPrompt := gTwoSh1.dealDamageFrom "Shock" (gTwoSh1.object! p18P0BearId) 2 (cause := some testCause)
  let (twoShPromptOk, idEotSh?, idPermSh?) :=
    match gTwoShPrompt.pending with
    | .chooseReplacement chooser choices =>
      let eotId? := choices.find? (fun (c : ReplacementId) => c.effectId == some eotShieldEid)
      let permId? := choices.find? (fun (c : ReplacementId) => c.effectId == some permShieldEid)
      (chooser == p0 && choices.size == 2 && eotId?.isSome && permId?.isSome, eotId?, permId?)
    | _ => (false, none, none)
  let gPickEot1 :=
    match idEotSh? with
    | some cid => mustApply gTwoShPrompt p0 (.chooseReplacement cid)
    | none => gTwoShPrompt
  let gPickEot2 := (gPickEot1.expireMatching (·.duration.endsAtCleanup)).dealDamageFrom
    "Shock" (gPickEot1.object! p18P0BearId) 2 (cause := some testCause)
  let gPickPerm1 :=
    match idPermSh? with
    | some cid => mustApply gTwoShPrompt p0 (.chooseReplacement cid)
    | none => gTwoShPrompt
  let gPickPerm2 := (gPickPerm1.expireMatching (·.duration.endsAtCleanup)).dealDamageFrom
    "Shock" (gPickPerm1.object! p18P0BearId) 2 (cause := some testCause)
  let finitePl2Perm : Effect := {
    body := .installEffect (.applyReplacement .indefinite (.preventDamageToPlayer .you (some (.const 2))))
  }
  let preventAllPlEot : Effect := {
    body := .installEffect (.applyReplacement .untilEndOfTurn (.preventDamageToPlayer .you none))
  }
  let gMixPl0 := gP18Prev0.applyEffect p0 finitePl2Perm #[]
  let finPlEid := gMixPl0.activeEffects.back!.1
  let gMixPl1 := gMixPl0.applyEffect p0 preventAllPlEot #[]
  let gMixPlPrompt := gMixPl1.dealDamageToPlayer p0 2 (cause := some testCause)
  let (mixPlPromptOk, idFinPl?, idAllPl?) :=
    match gMixPlPrompt.pending with
    | .chooseReplacement chooser choices =>
      let finId? := choices.find? (fun (c : ReplacementId) => c.effectId == some finPlEid)
      let allId? := choices.find? (fun (c : ReplacementId) => c.kind == .preventAllDamageToPlayer && c.effectId.isNone)
      (chooser == p0 && choices.size == 2 && finId?.isSome && allId?.isSome, finId?, allId?)
    | _ => (false, none, none)
  let gMixPickAll :=
    match idAllPl? with
    | some cid => mustApply gMixPlPrompt p0 (.chooseReplacement cid)
    | none => gMixPlPrompt
  let gMixPickAllAfter := (gMixPickAll.expireMatching (·.duration.endsAtCleanup)).dealDamageToPlayer
    p0 2 (cause := some testCause)
  let gMixPickFin :=
    match idFinPl? with
    | some cid => mustApply gMixPlPrompt p0 (.chooseReplacement cid)
    | none => gMixPlPrompt
  let gMixPickFinAfter := (gMixPickFin.expireMatching (·.duration.endsAtCleanup)).dealDamageToPlayer
    p0 2 (cause := some testCause)
  let gMulSh0 := gP18Prev0.applyUnifiedAbility p0 p18FinitePerm2Eot #[] (some p18P0BearId)
  let mulFinEid := gMulSh0.activeEffects.back!.1
  let idMulDmg : ReplacementId := { kind := .multiplyDamage, object := some p18P1BearId }
  let gMulSh1 := gMulSh0.createEffect (.replacement {
    id := idMulDmg
    source := some p18P1BearId
    controller := some p1
    affectedPlayer := p0
    kind := .multiplyDamage none 2
  }) (cause := some testCause)
  let gMulPrompt := gMulSh1.dealDamageFrom "Bolt" (gMulSh1.object! p18P0BearId) 3 (cause := some testCause)
  let (mulPromptOk, idMulFin?) :=
    match gMulPrompt.pending with
    | .chooseReplacement chooser choices =>
      let finId? := choices.find? (fun (c : ReplacementId) => c.effectId == some mulFinEid)
      (chooser == p0 && choices.size == 2 && finId?.isSome && choices.contains idMulDmg, finId?)
    | _ => (false, none)
  let gMulPickFin :=
    match idMulFin? with
    | some cid => mustApply gMulPrompt p0 (.chooseReplacement cid)
    | none => gMulPrompt
  let gMulPickMul := mustApply gMulPrompt p0 (.chooseReplacement idMulDmg)
  let ok :=
    twoShPromptOk &&
    (gPickEot1.object! p18P0BearId).status.damage == 0 &&
    (gPickEot2.object! p18P0BearId).status.damage == 0 &&
    (gPickPerm1.object! p18P0BearId).status.damage == 0 &&
    (gPickPerm2.object! p18P0BearId).status.damage == 2 &&
    mixPlPromptOk &&
    (gMixPickAllAfter.player p0).life == (gP18Prev0.player p0).life &&
    (gMixPickFinAfter.player p0).life == (gP18Prev0.player p0).life - 2 &&
    mulPromptOk &&
    (gMulPickFin.object! p18P0BearId).status.damage == 2 &&
    (gMulPickMul.object! p18P0BearId).status.damage == 4
  mustHold "p18_preventDamageCr616" ok &&
  mustHold "p18.block2.replay" (replayOk #[gPickEot2, gPickPerm2, gMixPickAllAfter, gMixPickFinAfter, gMulPickFin, gMulPickMul])

end Part28cG6


end Phase18Regressions

/-! ### Phase 19: Live-Catalog Silent Parser Drops, Trigger `eventAmount`, & CR 608.2c Regressions -/
section Phase19Regressions

namespace Part28cG7

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := ((emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain).change (.priority p0)

private def bear : CardDef := creature "P19 Bear" ManaCost.empty #[.bear] 2 2

private def boltDef : CardDef := {
  name := "P19 Bolt", manaCost := ManaCost.ofColor .red, types := #[.instant]
  spellAbility := some { effect := { targets := .anyTarget, body := Instruction.dealDamageFixed (.targetSlot 0) 1 } }
}

private def plainsDef : CardDef := { name := "P19 Plains", types := #[.land], subtypes := #[.plains] }

private def p2Cd : PlayerId := ⟨2⟩
private def gCd0 : Game :=
  let g3 := g0.change (.addPlayer { id := p2Cd, name := "P19 Third" })
  let g :=
    addPermanent (addPermanent (addPermanent (addPermanent g3 Catalog.cloakAndDaggerEntwined p0 p0)
      bear p1 p1) (creature "P19 P2Bear" ManaCost.empty #[.bear] 2 2) p2Cd p2Cd)
      (creature "P19 P0Bear" ManaCost.empty #[.bear] 2 2) p0 p0
  insertObject (insertObject g boltDef p1 (.hand p1)) plainsDef p1 (.hand p1)
private def cdId := (gCd0.permanentsOf p0).find? (·.name == Catalog.cloakAndDaggerEntwined.name) |>.get!.id
private def p1BearId := (gCd0.permanentsOf p1).find? (·.name == "P19 Bear") |>.get!.id
private def p1BoltId := (gCd0.player p1).hand.find? (fun id => (gCd0.findObject? id).any (·.name == "P19 Bolt")) |>.get!
private def cdAb := Catalog.cloakAndDaggerEntwined.triggeredAbilities[0]!

#guard
  -- 1(a)–(c). Live `Catalog.cloakAndDaggerEntwined`: target legality, hand/creature exile & return, decline.
  let p2BearId := (gCd0.permanentsOf p2Cd).find? (·.name == "P19 P2Bear") |>.get!.id
  let p0BearId := (gCd0.permanentsOf p0).find? (·.name == "P19 P0Bear") |>.get!.id
  let p1PlainsId := (gCd0.player p1).hand.find? (fun id => (gCd0.findObject? id).any (·.name == "P19 Plains")) |>.get!
  let cdSpec := cdAb.effect.targets
  let slot1ForP1 := gCd0.legalTargetsForSlot p0 cdSpec.slots[1]! (some cdId) none #[#[.player p1]]
  let gCdPrompt := gCd0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  let cdCands :=
    match gCdPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) => if q == p0 then spec.candidates else #[]
    | _ => #[]
  let gCdExHand := mustApply gCdPrompt p0 (.choosePermanents #[p1BoltId])
  let gCdRetHand := (gCdExHand.move cdId (.graveyard p0) none (cause := some testCause)).1
  let gCdExCrea := mustApply gCdPrompt p0 (.choosePermanents #[p1BearId])
  let gCdRetCrea := (gCdExCrea.move cdId (.graveyard p0) none (cause := some testCause)).1
  let gCdDecline := mustApply gCdPrompt p0 .decline
  let ok :=
    slot1ForP1.contains (.permanent p1BearId) &&
    !slot1ForP1.contains (.permanent p2BearId) &&
    !slot1ForP1.contains (.permanent p0BearId) &&
    cdCands.contains p1BoltId && cdCands.contains p1BearId && !cdCands.contains p1PlainsId &&
    gCdExHand.pending == .none &&
    (gCdExHand.followMovedToZone? p1BoltId (· == .exile)).isSome &&
    (gCdRetHand.player p1).hand.any (fun id => (gCdRetHand.findObject? id).any (·.name == "P19 Bolt")) &&
    gCdExCrea.pending == .none &&
    (gCdExCrea.followMovedToZone? p1BearId (· == .exile)).isSome &&
    (gCdRetCrea.permanentsOf p1).any (·.name == "P19 Bear") &&
    gCdDecline.pending == .none &&
    (gCdDecline.player p1).hand.contains p1BoltId &&
    (gCdDecline.findObject? p1BearId).any (·.isOnBattlefield)
  mustHold "p19_cloakAndDaggerNormal" ok &&
  mustHold "p19.replay" (replayOk #[gCdRetHand, gCdRetCrea, gCdDecline])

#guard
  -- 1(d)–(f). Live `Catalog.cloakAndDaggerEntwined` Rulings 485, 556, and 577.
  let gCdLeft0 := (gCd0.move cdId (.graveyard p0) none (cause := some testCause)).1
  let gCdLeftRes := gCdLeft0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  let gCdCtrl0 := gCd0.createEffect (.layered (.objects #[p1BearId]) (.control p2Cd) .indefinite) (cause := some testCause)
  let gCdCtrlPrompt := gCdCtrl0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  let cdCtrlCands :=
    match gCdCtrlPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) => if q == p0 then spec.candidates else #[]
    | _ => #[]
  let gCdCtrlDone := mustApply gCdCtrlPrompt p0 (.choosePermanents #[p1BoltId])
  let gCdHex0 := gCd0.createEffect (.playerRule p1 (.hexproof none) .untilEndOfTurn) (cause := some testCause)
  let gCdHexPreRev := gCdHex0.events.size
  let gCdHexPrompt := gCdHex0.applyTriggeredAbility p0 cdAb (some cdId) #[.player p1, .permanent p1BearId]
  let cdHexCands :=
    match gCdHexPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) => if q == p0 then spec.candidates else #[]
    | _ => #[]
  let cdHexRevealed := (gCdHexPrompt.events.extract gCdHexPreRev gCdHexPrompt.events.size).any fun e =>
    match e.change with | .rules (.player (.revealed _ _)) => true | _ => false
  let gCdHexDone := mustApply gCdHexPrompt p0 (.choosePermanents #[p1BearId])
  let ok :=
    gCdLeftRes.pending == .none &&
    (gCdLeftRes.player p1).hand.contains p1BoltId &&
    (gCdLeftRes.findObject? p1BearId).any (·.isOnBattlefield) &&
    (gCdLeftRes.log.any (·.contains "reveals their hand")) &&
    cdCtrlCands == #[p1BoltId] &&
    (gCdCtrlDone.followMovedToZone? p1BoltId (· == .exile)).isSome &&
    !cdHexRevealed &&
    cdHexCands == #[p1BearId] &&
    (gCdHexDone.followMovedToZone? p1BearId (· == .exile)).isSome
  mustHold "p19_cloakAndDaggerRulings" ok &&
  mustHold "p19.replay" (replayOk #[gCdLeftRes, gCdCtrlDone, gCdHexDone])

#guard
  -- 2. Live `Catalog.namorTheSubMariner`:
  --    2-blue noncreature spell -> 2 Merfolk tokens; red noncreature spell -> no trigger;
  --    blue creature spell -> no trigger; countering the blue spell still resolves Namor's trigger (Ruling 612).
  let blue2Spell : CardDef := {
    name := "P19 Blue2", manaCost := { symbols := #[.colored .blue, .colored .blue] }, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let blueCrea : CardDef := creature "P19 BlueCrea" { symbols := #[.colored .blue, .colored .blue] } #[.merfolk] 2 2
  let redSpell : CardDef := {
    name := "P19 Red1", manaCost := ManaCost.ofColor .red, types := #[.instant]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gNamBase := addPermanent g0 Catalog.namorTheSubMariner p0 p0
  let gNamBlue0 :=
    (insertObject gNamBase blue2Spell p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .blue }, { mana := .colored .blue }])
  let gNamBlueCast := mustApply (mustApply gNamBlue0 p0 (.cast (gNamBlue0.player p0).hand.back!)) p0 .pay
  -- Stack has [blue2Spell, Namor trigger]. Resolve Namor trigger first (normal):
  let gNamBlueRes := mustApply (mustApply gNamBlueCast p0 .pass) p1 .pass
  let namBlueToks := (gNamBlueRes.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Merfolk")
  -- Ruling 612: counter blue2Spell while Namor trigger is still on stack -> Namor trigger STILL creates 2 Merfolk!
  let blueSpellStackId := gNamBlueCast.stack[0]!.objectId
  let gNamCountered := gNamBlueCast.counterStackSpell blueSpellStackId
  let gNamCounteredRes := mustApply (mustApply gNamCountered p0 .pass) p1 .pass
  let namCounteredToks := (gNamCounteredRes.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Merfolk")
  -- Non-blue noncreature spell -> does NOT trigger Namor!
  let gNamRed0 :=
    (insertObject gNamBase redSpell p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .red }])
  let gNamRedCast := mustApply (mustApply gNamRed0 p0 (.cast (gNamRed0.player p0).hand.back!)) p0 .pay
  -- Blue creature spell -> does NOT trigger Namor!
  let gNamCrea0 :=
    (insertObject gNamBase blueCrea p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .blue }, { mana := .colored .blue }])
  let gNamCreaCast := mustApply (mustApply gNamCrea0 p0 (.cast (gNamCrea0.player p0).hand.back!)) p0 .pay
  let namorOk :=
    gNamBlueCast.stack.size == 2 &&
    namBlueToks.size == 2 &&
    namCounteredToks.size == 2 &&
    gNamRedCast.stack.size == 1 &&
    gNamCreaCast.stack.size == 1
  mustHold "p19_namor" namorOk &&
  mustHold "p19.replay" (replayOk #[gNamBlueRes]) &&
  mustHold "p19.replay" (replayOk #[gNamCounteredRes])

#guard
  -- 3. Live `Catalog.occultEpiphany`:
  --    (a) X = 3: draws enchantment/sorcery/instant, discards 2 creatures + 1 land -> creates 2 Spirits (not 3, not 5!).
  --    (b) Ruling 992: X = 2 discarding artifact creature + legendary instant -> creates 3 Spirits (artifact, creature, instant).
  let enchDef : CardDef := { name := "P19 Ench", types := #[.enchantment] }
  let sorcDef : CardDef := { name := "P19 Sorc", types := #[.sorcery] }
  let instDef : CardDef := { name := "P19 Inst", types := #[.instant] }
  let artCreaDef : CardDef := {
    name := "P19 ArtCrea", types := #[.artifact, .creature], subtypes := #[.construct]
    power := some (.fixed 1), toughness := some (.fixed 1)
  }
  let legInstDef : CardDef := {
    name := "P19 LegInst", supertypes := #[.legendary], types := #[.instant]
  }
  let gOcc0 := emptyLibrary g0 p0
  let gOcc0 := insertObject (insertObject (insertObject gOcc0 enchDef p0 (.library p0)) sorcDef p0 (.library p0)) instDef p0 (.library p0)
  let gOcc0 := insertObject (insertObject (insertObject gOcc0 bear p0 (.hand p0)) bear p0 (.hand p0)) plainsDef p0 (.hand p0)
  let gOcc0 := insertObject gOcc0 Catalog.occultEpiphany p0 (.hand p0)
  let occId := (gOcc0.player p0).hand.back!
  let gOcc0 := gOcc0.record (GameEvent.manaAdded g0.turnNumber p0 #[
    { mana := .colored .blue }, { mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let gOccCast := mustApply (mustApply (mustApply gOcc0 p0 (.cast occId)) p0 (.chooseX 3)) p0 .pay
  let gOccDisc0 := mustApply (mustApply gOccCast p0 .pass) p1 .pass
  -- Discard the 2 Bears + 1 Plains (2 distinct card types: creature, land) while keeping the 3 drawn spells!
  let occDiscIds := (gOccDisc0.player p0).hand.filter fun id =>
    (gOccDisc0.findObject? id).any (fun o => o.name == "P19 Bear" || o.name == "P19 Plains")
  let gOccDone := Id.run do
    let mut g := gOccDisc0
    for cid in occDiscIds do
      if g.pending != .none then
        g := mustApply g p0 (.discard cid)
    return g
  let occSpirits := (gOccDone.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Spirit")
  -- (b) Ruling 992: artifact creature + legendary instant -> 3 distinct card types (artifact, creature, instant)
  let gOcc2_0 := emptyLibrary g0 p0
  let gOcc2_0 := insertObject (insertObject gOcc2_0 plainsDef p0 (.library p0)) plainsDef p0 (.library p0)
  let gOcc2_0 := insertObject (insertObject gOcc2_0 artCreaDef p0 (.hand p0)) legInstDef p0 (.hand p0)
  let gOcc2_0 := insertObject gOcc2_0 Catalog.occultEpiphany p0 (.hand p0)
  let occ2Id := (gOcc2_0.player p0).hand.back!
  let gOcc2_0 := gOcc2_0.record (GameEvent.manaAdded g0.turnNumber p0 #[
    { mana := .colored .blue }, { mana := .colorless }, { mana := .colorless }])
  let gOcc2Cast := mustApply (mustApply (mustApply gOcc2_0 p0 (.cast occ2Id)) p0 (.chooseX 2)) p0 .pay
  let gOcc2Disc0 := mustApply (mustApply gOcc2Cast p0 .pass) p1 .pass
  let occ2DiscIds := (gOcc2Disc0.player p0).hand.filter fun id =>
    (gOcc2Disc0.findObject? id).any (fun o => o.name == "P19 ArtCrea" || o.name == "P19 LegInst")
  let gOcc2Done := Id.run do
    let mut g := gOcc2Disc0
    for cid in occ2DiscIds do
      if g.pending != .none then
        g := mustApply g p0 (.discard cid)
    return g
  let occ2Spirits := (gOcc2Done.permanentsOf p0).filter (fun o => o.printed.isToken && o.name == "Spirit")
  let occultEpiphanyOk :=
    occDiscIds.size == 3 &&
    gOccDone.pending == .none &&
    occSpirits.size == 2 &&
    occ2DiscIds.size == 2 &&
    gOcc2Done.pending == .none &&
    occ2Spirits.size == 3
  mustHold "p19_occultEpiphany" occultEpiphanyOk &&
  mustHold "p19.replay" (replayOk #[gOccDone]) &&
  mustHold "p19.replay" (replayOk #[gOcc2Done])

#guard
  -- 4. Live `Catalog.ironFistLivingWeapon` & `Catalog.redHulk`: `"any other target"` rejects self-target.
  let gIf0 := addPermanent (addPermanent g0 Catalog.ironFistLivingWeapon p0 p0) bear p1 p1
  let ifId := (gIf0.permanentsOf p0).find? (·.name == Catalog.ironFistLivingWeapon.name) |>.get!.id
  let ifOppBearId := (gIf0.permanentsOf p1).find? (·.name == "P19 Bear") |>.get!.id
  let pumpSpell : CardDef := {
    name := "P19 Pump", manaCost := ManaCost.ofColor .red, types := #[.instant]
    spellAbility := some { effect := { targets := .creature, body := Instruction.pump (.target 0) (.const 1) (.const 1) } }
  }
  let gIf1 :=
    (insertObject gIf0 pumpSpell p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .red }])
  let gIfCast := mustApply (mustApply (mustApply gIf1 p0 (.cast (gIf1.player p0).hand.back!)) p0 (.target (.permanent ifId))) p0 .pay
  -- Resolve Iron Fist's cast trigger (grants tap ability until EOT)
  let gIfGranted := mustApply (mustApply gIfCast p0 .pass) p1 .pass
  let ifGrantedAb? := (gIfGranted.activatedAbilitiesOf (gIfGranted.object! ifId))[0]?
  let ifLegalTargets :=
    match ifGrantedAb? with
    | some ab => gIfGranted.legalTargets p0 ab.effect (some ifId)
    | none => #[]
  -- Red Hulk: Enrage puts +1/+1 counter and queues reflexive trigger rejecting Red Hulk itself!
  let gRh0 := addPermanent (addPermanent g0 Catalog.redHulk p0 p0) bear p1 p1
  let rhId := (gRh0.permanentsOf p0).find? (·.name == Catalog.redHulk.name) |>.get!.id
  let rhOppBearId := (gRh0.permanentsOf p1).find? (·.name == "P19 Bear") |>.get!.id
  let gRhDmg := gRh0.withBatch (some testCause) fun g =>
    g.dealDamageFrom "Ping" (g.object! rhId) 1 (cause := some testCause)
  let gRhTrig := gRhDmg.receivePriority p0
  let gRhRefl := mustApply (mustApply gRhTrig p0 .pass) p1 .pass
  let rhReflEntry? := gRhRefl.stack.back?
  let rhLegalTargets :=
    match rhReflEntry?.bind (fun se => gRhRefl.findObject? se.objectId) with
    | some obj => gRhRefl.legalProposedTargets p0 obj
    | none => #[]
  let gRhDone := mustApply (mustApply (mustApply gRhRefl p0 (.target (.player p1))) p0 .pass) p1 .pass
  let selfTargetRejectOk :=
    ifGrantedAb?.isSome &&
    !ifLegalTargets.contains (.permanent ifId) &&
    ifLegalTargets.contains (.permanent ifOppBearId) &&
    ifLegalTargets.contains (.player p1) &&
    !rhLegalTargets.contains (.permanent rhId) &&
    rhLegalTargets.contains (.permanent rhOppBearId) &&
    rhLegalTargets.contains (.player p1) &&
    (gRhDone.player p1).life == (gRh0.player p1).life - 1
  -- 5. Live `Catalog.saltVampire`:
  --    Empty / lands-only opponent hand -> accepting does NOT make opponent draw;
  --    opponent with nonland card -> exiles nonland card AND opponent draws 1.
  let svAb := Catalog.saltVampire.triggeredAbilities[0]!
  let gSvLand0 := insertObject (addPermanent g0 Catalog.saltVampire p0 p0) plainsDef p1 (.hand p1)
  let svId1 := (gSvLand0.permanentsOf p0).find? (·.name == Catalog.saltVampire.name) |>.get!.id
  let gSvLand1 := gSvLand0.applyTriggeredAbility p0 svAb (some svId1) #[.player p1]
  let gSvLandDone :=
    match gSvLand1.pending with
    | .resolutionChoice q (.chooseBool ..) => mustApply gSvLand1 q .accept
    | _ => gSvLand1
  let gSvNonland0 := insertObject gSvLand0 boltDef p1 (.hand p1)
  let svBoltId := (gSvNonland0.player p1).hand.find? (fun id => (gSvNonland0.findObject? id).any (·.name == "P19 Bolt")) |>.get!
  let gSvNl1 := gSvNonland0.applyTriggeredAbility p0 svAb (some svId1) #[.player p1]
  let gSvNl2 :=
    match gSvNl1.pending with
    | .resolutionChoice q (.chooseBool ..) => mustApply gSvNl1 q .accept
    | _ => gSvNl1
  let gSvNlDone :=
    match gSvNl2.pending with
    | .resolutionChoice q (.chooseObjects ..) => mustApply gSvNl2 q (.choosePermanents #[svBoltId])
    | _ => gSvNl2
  let saltVampireOk :=
    gSvLandDone.pending == .none &&
    (gSvLandDone.player p1).hand.size == 1 &&
    gSvNlDone.pending == .none &&
    (gSvNlDone.followMovedToZone? svBoltId (· == .exile)).isSome &&
    (gSvNlDone.player p1).hand.size == 2
  mustHold "p19_selfTargetReject" selfTargetRejectOk &&
  mustHold "p19.replay" (replayOk #[gIfGranted]) &&
  mustHold "p19.replay" (replayOk #[gRhDone]) &&
  mustHold "p19_saltVampire" saltVampireOk &&
  mustHold "p19.replay" (replayOk #[gSvLandDone]) &&
  mustHold "p19.replay" (replayOk #[gSvNlDone])

#guard
  -- 6. Live Plan enchantment (`Catalog.doomReignsSupreme`) CR 608.2c order:
  --    life loss and life gain RulesEvents precede the `.put .plan` counter RulesEvent.
  let gPlan0 := addPermanent g0 Catalog.doomReignsSupreme p0 p0
  let planId := (gPlan0.permanentsOf p0).find? (·.name == Catalog.doomReignsSupreme.name) |>.get!.id
  let planAb := Catalog.doomReignsSupreme.triggeredAbilities[0]!
  let prePlanEvs := gPlan0.events.size
  let gPlanRes := gPlan0.applyTriggeredAbility p0 planAb (some planId) #[]
  let planSlice := gPlanRes.events.extract prePlanEvs gPlanRes.events.size
  let loseIdx? := planSlice.findIdx? fun e => match e.change with | .rules (.life (.lost ..)) => true | _ => false
  let gainIdx? := planSlice.findIdx? fun e => match e.change with | .rules (.life (.gained ..)) => true | _ => false
  let planCtrIdx? := planSlice.findIdx? fun e => match e.change with | .rules (.permanent (.counters _ .plan (.put 1) _)) => true | _ => false
  let planOrderOk :=
    match loseIdx?, gainIdx?, planCtrIdx? with
    | some li, some gi, some pi =>
      li < pi && gi < pi &&
      (gPlanRes.object! planId).status.counterCount .plan == 1 &&
      (gPlanRes.player p1).life == (gPlan0.player p1).life - 1 &&
      (gPlanRes.player p0).life == (gPlan0.player p0).life + 1
    | _, _, _ => false
  mustHold "p19_planOrder" planOrderOk &&
  mustHold "p19.replay" (replayOk #[gPlanRes])

end Part28cG7


end Phase19Regressions

end Mtg.Engine.EventTests.Shard1_2
end
