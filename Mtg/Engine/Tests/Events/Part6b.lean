import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/-! ### Phase 33 Item 2: Modal `chosen` revalidation & departed-seat guards in `stepPostStep`, and `.restorePending` cost/2HG-combat/`.unlessPays` completion -/
section Phase33Item2EventAlignment

private def mustApply33i2 (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Phase33Item2EventAlignment apply failed: {e}"

namespace Part6G20

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase := addPermanent (addPermanent g3 bear p0 p0) hero p1 p1

private def p0Bear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

-- 2a. Departed-seat `!g.stillInGame p` and controller/caster guards in `Continuations.stepPostStep`:
private def gLeftP1 := gBase.playerLeavesGame p1

private def oppTrig : TriggeredAbility :=
  TriggeredAbility.mkTrigger (.gainLife .you) { targets := .creature, body := Instruction.tap (.target 0) }

private def gP0TrigAwaiting := gLeftP1.putTriggeredAbilityOnStack p0 p0Bear oppTrig "triggers" (eventCause := some testCause)

private def p0TrigId := gP0TrigAwaiting.stack.back!.objectId

-- When `p0` has an open `proposedSpell`, `.resumeChooseTargetsAfterLeave p2` neither reverses/grants priority
-- when `prop.spellId` is gone nor leaves `p0`'s live targeted proposal without `.chooseTargets p0`:
private def tapSpellDef : CardDef := {
  name := "P33 Tap Spell"
  manaCost := ManaCost.empty
  types := #[.sorcery]
  spellAbility := some { effect := { targets := .creature, body := Instruction.tap (.target 0) } }
}

private def gTap0 := insertObject gLeftP1 tapSpellDef p0 (.hand p0)

private def gTapCast := mustApply33i2 gTap0 p0 (.cast (gTap0.player p0).hand.back!)

private def vanishedProp : ProposedSpell := { gTapCast.proposedSpell.get! with spellId := ⟨999999⟩ }

private def vanishedPropP2 : ProposedSpell := { vanishedProp with caster := p2 }

-- Queued waiting trigger proves whether `receivePriority` ran (which stacks waiting triggers):
private def probeWt : WaitingTrigger := {
  controller := p0
  source := p0Bear
  ability := TriggeredAbility.mkTrigger (.gainLife .you) (Effect.gainLife 1)
  pattern := .thisEnters
  checked := true
  eventCause := some testCause
}

private def gTrigWithProbe := (gP0TrigAwaiting.change (.pending .none)).change (.waitingTriggers #[probeWt])

private def gOwnVanishedWithTrig := gTrigWithProbe.changes #[.pushProposalScope p0 (.spell true), .proposedSpell (some vanishedProp)]

private def gOtherCasterVanishedWithTrig :=
  gTrigWithProbe.changes #[.pushProposalScope p2 (.spell true), .proposedSpell (some vanishedPropP2)]

private def gTargetOwnP2SeatWithTrig := gOtherCasterVanishedWithTrig.stepPostStep (.resumeChooseTargetsAfterLeave p2)

private def gTargetOwnP2SeatAnnounced := mustApply33i2 gTargetOwnP2SeatWithTrig p0 (.target (.permanent p0Bear.id))

private def gTargetOtherCasterSameSeat := gOtherCasterVanishedWithTrig.stepPostStep (.resumeChooseTargetsAfterLeave p0)

private def gTargetOtherAnnouncedB := mustApply33i2 gTargetOtherCasterSameSeat p0 (.target (.permanent p0Bear.id))

-- (4) Plain `reverseProposedSpell` (`alwaysGrantPriority == false`) while `p0TrigId` still needs targets:
--     both with a post-checkpoint kept stack entry + `probeWt` (stacks `waitingTriggers` via `receivePriority` and prompts `.chooseTargets p0`)
--     and with no waiting triggers / kept events (prompts `.chooseTargets p0` and queues priority for `p2`):
private def gPlainRevWithTrig :=
  (gOtherCasterVanishedWithTrig.change (.stackEntry p0TrigId .clearChosenModes)).reverseProposedSpell

-- (5) Proposal reversal when a kept `.player (.gameEnded ..)` event is replayed while a non-proposal
--     stacked trigger still needs targets (`triggerNeedingTargets.isSome`): both `alwaysGrantPriority`
--     (`.resumeChooseTargetsAfterLeave` and `afterTriggerTargetsChosen`) and plain `reverseProposedSpell`
--     tear down continuation frames / resolving entries via `receivePriority` without opening `.chooseTargets`:
private def simpleResAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) (Effect.gainLife 1)

private def gResAbStack := gLeftP1.putTriggeredAbilityOnStack p0 p0Bear simpleResAb "triggers" (eventCause := some testCause)

private def resAbId := gResAbStack.stack.back!.objectId

private def resAbSnap := gResAbStack.snapshot (gResAbStack.object! resAbId)

private def gOverStackCont :=
  (((gResAbStack.change (.pushContinuationFrame {
    resolutionFinish := some (.ability resAbId resAbSnap p0 (some p0Bear.id) none)
  })).putTriggeredAbilityOnStack p0 p0Bear oppTrig "triggers" (eventCause := some testCause)).change (.pending .none))

private def gOverBaseCont :=
  ((gOverStackCont.changes #[.pushProposalScope p0 (.spell true), .proposedSpell (some vanishedProp)]).playerLeavesGame
    p2).decideGameIfFinished.get!

private def gOverBaseFlat :=
  ((gP0TrigAwaiting.changes #[.pending .none, .pushProposalScope p0 (.spell true), .proposedSpell (some vanishedProp)]).playerLeavesGame
    p2).decideGameIfFinished.get!

private def gOverAlwaysGrantFlat := gOverBaseFlat.stepPostStep (.resumeChooseTargetsAfterLeave p0)

-- (ii) `.resumeTriggerModesAfterLeave`: source with 3 modes (mode 0 token-only, mode 1 gain 2 life,
--      mode 2 draw 1), choosing 2 modes: `p0` picks mode 0 (`remaining == 1, chosen == #[0]`), then
--      `p1` leaves removing the token -> `validChosen == #[]` and `needed == 2`!
--      Also verify `needed == 0` finalizes `validChosen == #[1]` when `remaining == 0`:
private def chooseTwoTrigAb : TriggeredAbility :=
  TriggeredAbility.mkModal .thisEnters #[
    { targets := (.ofDomain (.object .battlefield (.isToken true)))
      body := Instruction.destroy (.target 0) },
    { body := Instruction.gainLifeFixed 2 },
    { body := Instruction.drawFixed 1 }
  ] (minModes := .const 2) (maxModes := .const 2)

private def threeModesDef : CardDef := {
  bear with
  name := "P33 Three Modes"
  triggeredAbilities := #[chooseTwoTrigAb]
}

private def _sharedTuple69 := (addPermanent g3 threeModesDef p0 p0).createOneToken p1
  { bear with name := "P33 Tok2", isToken := true } (cause := some testCause)
private def gTrigModes0 := _sharedTuple69.1

private def threeSrc := (gTrigModes0.permanentsOf p0).find? (·.name == "P33 Three Modes") |>.get!

private def gTrigModesStack := gTrigModes0.putTriggeredAbilityOnStack p0 threeSrc chooseTwoTrigAb "enters" (eventCause := some testCause)

private def trigModesObjId := gTrigModesStack.stack.back!.objectId

private def gTrigModesPicked0 := mustApply33i2 gTrigModesStack p0 (.chooseMode 0)

private def gTrigModesAfterLeave := gTrigModesPicked0.concede p1

#guard
  -- Calling `.resumeChooseTargetsAfterLeave p1` (departed) or `.resumeChooseTargetsAfterLeave p2`
  -- (living non-controller) prompts `p0` via `afterTriggerTargetsChosen` instead of removing `p0`'s trigger:
  let gTargetPostDeparted := (gP0TrigAwaiting.change (.pending .none)).stepPostStep (.resumeChooseTargetsAfterLeave p1)
  let gTargetPostWrongSeat := (gP0TrigAwaiting.change (.pending .none)).stepPostStep (.resumeChooseTargetsAfterLeave p2)
  let gTargetOtherPropLive := (gTapCast.change (.pending .none)).stepPostStep (.resumeChooseTargetsAfterLeave p2)
  let gVanishedOnCastP2 := gTapCast.changes #[.proposedSpell (some vanishedPropP2), .pending .none]
  let gTargetOwnPropGone := gVanishedOnCastP2.stepPostStep (.resumeChooseTargetsAfterLeave p2)
  let gTargetOtherPropGone := gVanishedOnCastP2.stepPostStep (.resumeChooseTargetsAfterLeave p0)
  mustHold "2a.departedSeatGuardsOk" ((gTargetPostDeparted.findObject? p0TrigId).any (·.zone == .stack)) &&
  mustHold "2.replay"
    (replayOk #[gLeftP1]) &&
  mustHold "2.replay"
    (replayOk #[gP0TrigAwaiting]) &&
  mustHold "2.replay"
    (replayOk #[gTargetPostDeparted]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetPostDeparted.pending == .chooseTargets p0) &&
  mustHold "2a.departedSeatGuardsOk" ((gTargetPostWrongSeat.findObject? p0TrigId).any (·.zone == .stack)) &&
  mustHold "2.replay"
    (replayOk #[gTargetPostWrongSeat]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetPostWrongSeat.pending == .chooseTargets p0) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherPropLive.pending == .chooseTargets p0) &&
  mustHold "2.replay"
    (replayOk #[gTargetOtherPropLive]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherPropLive.proposedSpell.isSome) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnPropGone.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gTargetOwnPropGone]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnPropGone.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnPropGone.priority == p2) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherPropGone.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gTargetOtherPropGone]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherPropGone.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherPropGone.priority == p2)

#guard
  -- (1) Own vanished proposal (`caster == p2` while `activePlayer == p0`, plus `caster == p0`)
  --     + `p0`'s trigger: reverses the proposal, queues priority for caster, prompts `.chooseTargets p0`, and returns priority to caster:
  let gTargetOwnSeatWithTrig := gOwnVanishedWithTrig.stepPostStep (.resumeChooseTargetsAfterLeave p0)
  let gTargetOwnSeatAnnounced := mustApply33i2 gTargetOwnSeatWithTrig p0 (.target (.permanent p0Bear.id))
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnSeatWithTrig.proposedSpell.isNone) &&
  mustHold "2.replay"
    (replayOk #[gTargetOwnSeatWithTrig]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnSeatWithTrig.pending == .chooseTargets p0) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnSeatAnnounced.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gTargetOwnSeatAnnounced]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnSeatAnnounced.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnSeatAnnounced.priority == p0) &&
  mustHold "2a.departedSeatGuardsOk" ((gTargetOwnSeatAnnounced.stack.find? (·.objectId == p0TrigId)).any (fun se =>
      se.targetsAnnounced && se.targets == #[.permanent p0Bear.id])) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnSeatAnnounced.waitingTriggers.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnP2SeatWithTrig.proposedSpell.isNone) &&
  mustHold "2.replay"
    (replayOk #[gTargetOwnP2SeatWithTrig]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnP2SeatWithTrig.pending == .chooseTargets p0) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnP2SeatWithTrig.queuedPriorityRecipient? == some p2) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnP2SeatAnnounced.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gTargetOwnP2SeatAnnounced]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnP2SeatAnnounced.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnP2SeatAnnounced.priority == p2)

#guard
  -- (2) Other player's vanished proposal (`caster != p` on both `p == p2` and `caster == p2, p == p0`) + `p0`'s trigger:
  --     prompts `.chooseTargets p0` first, and once `p0Bear.id` is announced, `afterTriggerTargetsChosen` reverses the
  --     vanished proposal (preserving `p0TrigId`'s target) and runs `receivePriority` for the vanished caster:
  let gTargetOtherPropGoneWithTrig := gOwnVanishedWithTrig.stepPostStep (.resumeChooseTargetsAfterLeave p2)
  let gTargetOtherAnnouncedA := mustApply33i2 gTargetOtherPropGoneWithTrig p0 (.target (.permanent p0Bear.id))
  mustHold "2a.departedSeatGuardsOk" ((gTargetOwnP2SeatAnnounced.stack.find? (·.objectId == p0TrigId)).any (fun se =>
      se.targetsAnnounced && se.targets == #[.permanent p0Bear.id])) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOwnP2SeatAnnounced.waitingTriggers.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherPropGoneWithTrig.proposedSpell.isSome) &&
  mustHold "2.replay"
    (replayOk #[gTargetOtherPropGoneWithTrig]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherPropGoneWithTrig.pending == .chooseTargets p0) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedA.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gTargetOtherAnnouncedA]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedA.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedA.priority == p0) &&
  mustHold "2a.departedSeatGuardsOk" ((gTargetOtherAnnouncedA.stack.find? (·.objectId == p0TrigId)).any (fun se =>
      se.targetsAnnounced && se.targets == #[.permanent p0Bear.id])) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedA.waitingTriggers.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherCasterSameSeat.proposedSpell.isSome) &&
  mustHold "2.replay"
    (replayOk #[gTargetOtherCasterSameSeat]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherCasterSameSeat.pending == .chooseTargets p0) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedB.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gTargetOtherAnnouncedB]) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedB.proposedSpell.isNone)

#guard
  -- (3) No-legal-target trigger (`ceaseToExist` CR 603.3d) alongside own vs other vanished `proposedSpell`:
  let tokOnlyTrig : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.gainLife .you)
      { targets := (.ofDomain (.object .battlefield (.isToken true)))
        body := Instruction.tap (.target 0) }
  let gNoLegalTrig0 :=
    ((gLeftP1.putTriggeredAbilityOnStack p0 p0Bear tokOnlyTrig "triggers" (eventCause := some testCause)).change
      (.pending .none)).change (.waitingTriggers #[probeWt])
  let noLegalTrigId := gNoLegalTrig0.stack.back!.objectId
  let gNoLegalOwnRemoved :=
    (gNoLegalTrig0.changes #[.pushProposalScope p2 (.spell true), .proposedSpell (some vanishedPropP2)]).stepPostStep
      (.resumeChooseTargetsAfterLeave p2)
  let gNoLegalOtherRemoved :=
    (gNoLegalTrig0.changes #[.pushProposalScope p2 (.spell true), .proposedSpell (some vanishedPropP2)]).stepPostStep
      (.resumeChooseTargetsAfterLeave p0)
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedB.priority == p2) &&
  mustHold "2a.departedSeatGuardsOk" ((gTargetOtherAnnouncedB.stack.find? (·.objectId == p0TrigId)).any (fun se =>
      se.targetsAnnounced && se.targets == #[.permanent p0Bear.id])) &&
  mustHold "2a.departedSeatGuardsOk" (gTargetOtherAnnouncedB.waitingTriggers.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOwnRemoved.proposedSpell.isNone) &&
  mustHold "2.replay"
    (replayOk #[gNoLegalOwnRemoved]) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOwnRemoved.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOwnRemoved.priority == p2) &&
  mustHold "2a.departedSeatGuardsOk" ((gNoLegalOwnRemoved.findObject? noLegalTrigId).isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOwnRemoved.waitingTriggers.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOtherRemoved.proposedSpell.isNone) &&
  mustHold "2.replay"
    (replayOk #[gNoLegalOtherRemoved]) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOtherRemoved.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOtherRemoved.priority == p2) &&
  mustHold "2a.departedSeatGuardsOk" ((gNoLegalOtherRemoved.findObject? noLegalTrigId).isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gNoLegalOtherRemoved.waitingTriggers.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevWithTrig.proposedSpell.isNone) &&
  mustHold "2.replay"
    (replayOk #[gPlainRevWithTrig]) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevWithTrig.pending == .chooseTargets p0)

#guard
  let gPlainRevAnnounced := mustApply33i2 gPlainRevWithTrig p0 (.target (.permanent p0Bear.id))
  let gPlainRevNoWt :=
    (gP0TrigAwaiting.changes #[.pending .none,
      .pushProposalScope p2 (.spell true), .proposedSpell (some vanishedPropP2)]).reverseProposedSpell
  let gOverAlwaysGrantCont := gOverBaseCont.stepPostStep (.resumeChooseTargetsAfterLeave p0)
  mustHold "2a.departedSeatGuardsOk" (gPlainRevWithTrig.queuedPriorityRecipient? == some p2) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevAnnounced.waitingTriggers.isEmpty) &&
  mustHold "2.replay"
    (replayOk #[gPlainRevAnnounced]) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevAnnounced.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevAnnounced.priority == p2) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevNoWt.proposedSpell.isNone) &&
  mustHold "2.replay"
    (replayOk #[gPlainRevNoWt]) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevNoWt.pending == .chooseTargets p0) &&
  mustHold "2a.departedSeatGuardsOk" (gPlainRevNoWt.queuedPriorityRecipient? == some p2) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantCont.over) &&
  mustHold "2.replay"
    (replayOk #[gOverAlwaysGrantCont]) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantCont.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantCont.continuations.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantCont.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" ((gOverAlwaysGrantCont.findObject? resAbId).isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantFlat.over) &&
  mustHold "2.replay"
    (replayOk #[gOverAlwaysGrantFlat]) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantFlat.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantFlat.continuations.isEmpty)

#guard
  let gOverPlainRevCont := gOverBaseCont.reverseProposedSpell
  let gOverPlainRevFlat := gOverBaseFlat.reverseProposedSpell
  let gOverOtherSeatLeave := gOverBaseCont.stepPostStep (.resumeChooseTargetsAfterLeave p2)
  mustHold "2a.departedSeatGuardsOk" (gOverAlwaysGrantFlat.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevCont.over) &&
  mustHold "2.replay"
    (replayOk #[gOverPlainRevCont]) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevCont.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevCont.continuations.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevCont.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" ((gOverPlainRevCont.findObject? resAbId).isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevFlat.over) &&
  mustHold "2.replay"
    (replayOk #[gOverPlainRevFlat]) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevFlat.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevFlat.continuations.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gOverPlainRevFlat.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gOverOtherSeatLeave.over) &&
  mustHold "2.replay"
    (replayOk #[gOverOtherSeatLeave]) &&
  mustHold "2a.departedSeatGuardsOk" (gOverOtherSeatLeave.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gOverOtherSeatLeave.continuations.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gOverOtherSeatLeave.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" ((gOverOtherSeatLeave.findObject? resAbId).isNone)

#guard
  let overTrigId := gOverStackCont.stack.back!.objectId
  let gOverAfterTrigBracketed :=
    (((gOverStackCont.changes #[
      .pushProposalScope p0 (.spell true),
      .proposedSpell (some vanishedProp),
      .beginProposalAction .costAction,
      .stackEntry overTrigId (.targetsAnnounced true),
      .endProposalAction]).playerLeavesGame p2).decideGameIfFinished.get!).afterTriggerTargetsChosen
  let gOverAfterTrigDirect := gOverBaseCont.afterTriggerTargetsChosen
  let gModePostDeparted :=
    ((gLeftP1.change (.pushContinuationFrame {})).stepPostStep (.resumeTriggerModesAfterLeave p1 p0TrigId 1 1 #[])).runUntilIdleOrPrompt 0
  let gUpToPostDeparted :=
    ((gLeftP1.change (.pushContinuationFrame {})).stepPostStep (.resumeTriggerModesAfterLeave p1 p0TrigId 0 1 #[])).runUntilIdleOrPrompt 0
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigBracketed.over) &&
  mustHold "2.replay"
    (replayOk #[gOverAfterTrigBracketed]) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigBracketed.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigBracketed.continuations.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigBracketed.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" ((gOverAfterTrigBracketed.findObject? resAbId).isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigDirect.over) &&
  mustHold "2.replay"
    (replayOk #[gOverAfterTrigDirect]) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigDirect.pending == .none) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigDirect.continuations.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gOverAfterTrigDirect.proposedSpell.isNone) &&
  mustHold "2a.departedSeatGuardsOk" ((gOverAfterTrigDirect.findObject? resAbId).isNone) &&
  mustHold "2a.departedSeatGuardsOk" (gModePostDeparted.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gModePostDeparted]) &&
  mustHold "2a.departedSeatGuardsOk" (gModePostDeparted.continuations.isEmpty) &&
  mustHold "2a.departedSeatGuardsOk" (gUpToPostDeparted.pending == .none) &&
  mustHold "2.replay"
    (replayOk #[gUpToPostDeparted]) &&
  mustHold "2a.departedSeatGuardsOk" (gUpToPostDeparted.continuations.isEmpty)

#guard
  -- 2b. Revalidation of already-selected modes in `chosen` across `.resumeChooseModeAfterLeave`,
  --     `.resumeTriggerModesAfterLeave`, `.resumeUpToTriggerModesAfterLeave`, and `.resumeHawkeyeModesAfterLeave`:
  -- (i) Modal spell (`Choose one or both` `ModalSpec`) where mode 0 targets a token (only `p1` controls one)
  --     and mode 1 gains 2 life: `p0` picks mode 0 while `chooseMode` stays open for the optional second mode;
  --     then `p1` concedes, removing the only token! `validChosen` drops mode 0 via `StackEntryChange.clearChosenModes`
  --     and re-opens `Pending.chooseMode p0` with `chosenModesOf == #[]`!
  let modalBothSpell : CardDef := {
    name := "P33 Modal Both"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := {
      body := .chooseModes {
        maxModes := .const 2
        modes := #[
          { targets := (.ofDomain (.object .battlefield (.isToken true)))
            body := Instruction.destroy (.target 0) },
          { body := Instruction.gainLifeFixed 2 }
        ]
      }
    } }
  }
  let (gModal0, _) := (insertObject g3 modalBothSpell p0 (.hand p0)).createOneToken p1
    { bear with name := "P33 Token", isToken := true } (cause := some testCause)
  let modalSpellId := (gModal0.player p0).hand.back!
  let gModalCast := mustApply33i2 gModal0 p0 (.cast modalSpellId)
  let stackModalId := gModalCast.stack.back!.objectId
  let gModalPicked0 := mustApply33i2 gModalCast p0 (.chooseMode 0)
  let gModalAfterLeave := gModalPicked0.concede p1
  let modalSpellClearedOk :=
    gModalPicked0.chosenModesOf (gModalPicked0.object! stackModalId) == #[0] &&
    gModalAfterLeave.pending == .chooseMode p0 &&
    gModalAfterLeave.chosenModesOf (gModalAfterLeave.object! stackModalId) == #[]
  let gTrigModesFinalize0 :=
    (gTrigModesAfterLeave.change (.pending .none)).stepPostStep
      (.resumeTriggerModesAfterLeave p0 trigModesObjId 2 2 #[1, 2])
  let trigModesRevalOk :=
    (match gTrigModesAfterLeave.pending with
     | .resolutionChoice q (.chooseOption (.mode (.stackTrigger oid 2 2 #[]) ..)) =>
       q == p0 && oid == trigModesObjId
     | _ => false) &&
    gTrigModesFinalize0.pending == .none &&
    (gTrigModesFinalize0.stack.find? (·.objectId == trigModesObjId)).any (·.targetsAnnounced)
  mustHold "2b.modalSpellClearedOk" modalSpellClearedOk &&
  mustHold "2.replay"
    (replayOk #[gModal0]) &&
  mustHold "2.replay"
    (replayOk #[gModalCast]) &&
  mustHold "2.replay"
    (replayOk #[gModalPicked0]) &&
  mustHold "2.replay"
    (replayOk #[gModalAfterLeave]) &&
  mustHold "2b.trigModesRevalOk" trigModesRevalOk &&
  mustHold "2.replay"
    (replayOk #[gTrigModes0]) &&
  mustHold "2.replay"
    (replayOk #[gTrigModesStack]) &&
  mustHold "2.replay"
    (replayOk #[gTrigModesPicked0]) &&
  mustHold "2.replay"
    (replayOk #[gTrigModesAfterLeave]) &&
  mustHold "2.replay"
    (replayOk #[gTrigModesFinalize0])

#guard
  -- (iii) `.resumeTriggerModesAfterLeave` (`0..max`):
  --       when `chosen` contained invalidated mode `0`, `validChosen` filters out `0` (re-opening when
  --       another legal mode remains choosable, or finalizing `validChosen` when none remain):
  let gUpToReopen :=
    ((gTrigModesAfterLeave.change (.pushContinuationFrame {})).change (.pending .none)).stepPostStep
      (.resumeTriggerModesAfterLeave p0 trigModesObjId 0 2 #[0, 1])
  let gUpToFilter :=
    ((gTrigModesAfterLeave.change (.pushContinuationFrame {})).change (.pending .none)).stepPostStep
      (.resumeTriggerModesAfterLeave p0 trigModesObjId 0 3 #[0, 1, 2])
  let gHkNoCreatures := g3
  let gHkStack :=
    gHkNoCreatures.putReflexiveTrigger p0 none
      { body := .chooseModes { minModes := .const 0, maxModes := .eventAmount, modes := Effect.hawkeyeModeEffects } }
      (lastKnownPower := some 2)
  let hkObjId := gHkStack.stack.back!.objectId
  -- Mode 0 (`Net — target creature`) is illegal on empty battlefield while modes 1 and 2 are legal:
  let gHkReopen :=
    ((gHkStack.change (.pushContinuationFrame {})).change (.pending .none)).stepPostStep
      (.resumeTriggerModesAfterLeave p0 hkObjId 0 2 #[0, 2])
  let gHkFiltered :=
    (gHkStack.change (.pending .none)).stepPostStep
      (.resumeTriggerModesAfterLeave p0 hkObjId 0 3 #[0, 1, 2])
  let upToAndHkFilterOk :=
    (match gUpToReopen.pending with
     | .resolutionChoice q (.chooseOption (.mode (.stackTrigger oid 0 2 #[1]) ..)) =>
       q == p0 && oid == trigModesObjId
     | _ => false) &&
    gUpToFilter.pending == .none &&
    gUpToFilter.chosenModesOf (gUpToFilter.object! trigModesObjId) == #[1, 2] &&
    (match gHkReopen.pending with
     | .resolutionChoice q (.chooseOption (.mode (.stackTrigger oid 0 2 #[2]) ..)) =>
       q == p0 && oid == hkObjId
     | _ => false) &&
    gHkFiltered.pending == .none &&
    (gHkFiltered.stack.find? (·.objectId == hkObjId)).any (!·.targetsAnnounced) &&
    gHkFiltered.chosenModesOf (gHkFiltered.object! hkObjId) == #[1, 2]
  mustHold "2b.upToAndHkFilterOk" upToAndHkFilterOk &&
  mustHold "2.replay"
    (replayOk #[gUpToReopen]) &&
  mustHold "2.replay"
    (replayOk #[gUpToFilter]) &&
  mustHold "2.replay"
    (replayOk #[gHkStack]) &&
  mustHold "2.replay"
    (replayOk #[gHkReopen]) &&
  mustHold "2.replay"
    (replayOk #[gHkFiltered])

#guard
  -- 2c. `.restorePending` proposal-cost `proposalCostPromptStillPayable`, 2HG attacker
  --     `.assignCombatDamage`, and `.unlessPays` flushing:
  let gRestoreDeadCost :=
    gLeftP1.stepWorkStep (.restorePending (.resolutionChoice p1 (.payProposalCost ⟨0⟩ .discardCard)) none #[])
  -- `.assignCombatDamage q true`: departed `q` with no living teammate needing assignment clears
  -- `pendingBlockerAssignments` and logs CR 800.4j, whereas living `q` without needing assignment
  -- keeps `pendingBlockerAssignments` untouched and does NOT log CR 800.4j:
  let p0BearId := p0Bear.id
  let dummyAsgn : CreatureCombatAssignment := { source := p0BearId, toCreatures := #[], toPlayer := 2 }
  let gWithAsgnLiving := gBase.change (.pendingBlockerAssignments #[dummyAsgn])
  let gRestoreLivingAtk :=
    gWithAsgnLiving.stepWorkStep (.restorePending (.assignCombatDamage p0 true) none #[])
  let gWithAsgnDead := (gWithAsgnLiving.playerLeavesGame p0).change (.pendingBlockerAssignments #[dummyAsgn])
  let gRestoreDeadAtk :=
    gWithAsgnDead.stepWorkStep (.restorePending (.assignCombatDamage p0 true) none #[])
  -- 2HG (`areTeammates p0 p1`): when `p0` departed and living teammate `p1` controls a multi-blocked
  -- attacker needing assignment, `.restorePending (.assignCombatDamage p0 true)` hands off to `p1` (CR 800.4h):
  let g2HG0 := mkTwoHeadedGiant18 3302
  let g2HG1 :=
    addPermanent (addPermanent (addPermanent g2HG0 bear p1 p1) bear p2 p2) hero p2 p2
  let p1AtkId := (g2HG1.permanentsOf p1)[0]!.id
  let b1Id := (g2HG1.permanentsOf p2)[0]!.id
  let b2Id := (g2HG1.permanentsOf p2)[1]!.id
  let g2HGCombat :=
    (((g2HG1.record (GameEvent.attacked g2HG1.turnNumber p1 (g2HG1.snapshot (g2HG1.object! p1AtkId)) p2)).record
      (GameEvent.blockersDeclared g2HG1.turnNumber p2
        #[(g2HG1.snapshot (g2HG1.object! b1Id), p1AtkId), (g2HG1.snapshot (g2HG1.object! b2Id), p1AtkId)])).record
      (GameEvent.becameBlocked g2HG1.turnNumber (g2HG1.snapshot (g2HG1.object! p1AtkId)) #[b1Id, b2Id])).playerLeavesGame p0
  let g2HGHandoff :=
    g2HGCombat.stepWorkStep (.restorePending (.assignCombatDamage p0 true) none #[])
  -- `.unlessPays` flushing in `.restorePending` when `p1` left via `playerLeavesGame`:
  let unlessPay2 : Pending :=
    .resolutionChoice p1 (.chooseBool "may pay {2}" (some (CostSpec.ofGeneric 2))
      (kind := .interp (isUnlessPays := true)))
  let gUnless0 :=
    gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }
        queue := #[]
        stack := #[.unlessPays p1 (Instruction.gainLifeFixed 3)]
      }),
      .pending unlessPay2 ]
  let p0LifeBefore := (gUnless0.player p0).life
  let gUnlessLeft := (gUnless0.change (.pending .none)).playerLeavesGame p1
  let gUnlessRestored :=
    (gUnlessLeft.stepWorkStep (.restorePending unlessPay2 none #[p1])).runUntilIdleOrPrompt 0
  let restorePendingCompleteOk :=
    gRestoreDeadCost.pending == .none &&
    gRestoreLivingAtk.pending == .none &&
    gRestoreLivingAtk.pendingBlockerAssignments == #[dummyAsgn] &&
    !gRestoreLivingAtk.log.any (·.endsWith "(CR 800.4j)") &&
    gRestoreDeadAtk.pending == .none &&
    gRestoreDeadAtk.pendingBlockerAssignments.isEmpty &&
    gRestoreDeadAtk.log.any (· == "no active player assigns combat damage (CR 800.4j)") &&
    g2HGHandoff.pending == .assignCombatDamage p1 true &&
    g2HGHandoff.log.any (·.endsWith "assigns combat damage (CR 800.4h)") &&
    gUnlessRestored.pending == .none &&
    gUnlessRestored.topInterp?.isNone &&
    (gUnlessRestored.player p0).life == p0LifeBefore + 3
  mustHold "2c.restorePendingCompleteOk" restorePendingCompleteOk &&
  mustHold "2.replay"
    (replayOk #[gRestoreDeadCost]) &&
  mustHold "2.replay"
    (replayOk #[gRestoreLivingAtk]) &&
  mustHold "2.replay"
    (replayOk #[gRestoreDeadAtk]) &&
  mustHold "2.replay"
    (replayOk #[g2HGCombat]) &&
  mustHold "2.replay"
    (replayOk #[g2HGHandoff]) &&
  mustHold "2.replay"
    (replayOk #[gUnlessRestored])

end Part6G20


end Phase33Item2EventAlignment

/-! ### Phase 33 Item 3: `redirectPendingAfterLeave` `q != p` proposal-cost, `.mayAttachEquipment`, `.payWard`, staged-retarget, and `--norandom` `AfterRandom` revalidation -/
section Phase33Item3EventAlignment

private def mustApply33i3 (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Phase33Item3EventAlignment apply failed: {e}"

namespace Part6G21

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase := addPermanent (addPermanent (addPermanent g3 bear p0 p0) hero p1 p1) bear p2 p2

private def p0Bear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

#guard
  -- 3a. `redirectPendingAfterLeave` `q != p` proposal-cost revalidation (`.crew` / `.chooseTeamworkCreatures`):
  --     `p0` steals `p1`'s Vehicle (`crew := some 2`) and activates Crew; while `Pending.resolutionChoice p0 (.crew ...)`
  --     is open, `p1` concedes, removing the Vehicle! `resumeProposalCostAfterLeave` reverses `p0`'s proposal!
  --     Conversely, if `p0` owns the Vehicle and still controls `p0Bear` (power 2), `p1` conceding keeps `.crew` open!
  let vehicleDef : CardDef := {
    name := "P33 Skiff"
    manaCost := ManaCost.empty
    types := #[.artifact]
    subtypes := #[.vehicle]
    power := some (.fixed 3)
    toughness := some (.fixed 3)
    keywords := #[.crew 2]
  }
  let gStolenVeh0 := addPermanent gBase vehicleDef p1 p0
  let stolenVehId := (gStolenVeh0.permanentsOf p0).find? (·.name == "P33 Skiff") |>.get!.id
  let gCrewStolen := mustApply33i3 gStolenVeh0 p0 (.activate stolenVehId 0)
  let gCrewStolenAfterLeave := gCrewStolen.concede p1
  -- When `.resumeProposalCostAfterLeave` reverses a living caster's proposal,
  -- `.proposalScope` unwind discards proposal-internal tails above the scope (`gCrewSeqTail`),
  -- while a pre-proposal task saved below `.proposalScope` (`gCrewCkptAfterLeave`) runs once via `reverseProposedSpell`:
  let p0LifeBeforeCrew := (gStolenVeh0.player p0).life
  let gStolenVehWithCont :=
    gStolenVeh0.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.finishPostStep (.gainLifePlayer p0 3))) ]
  let gCrewCkptAfterLeave := (mustApply33i3 gStolenVehWithCont p0 (.activate stolenVehId 0)).concede p1
  let savedCrewPending := gCrewStolen.pending
  let (gCrewVehGone, _) := (gCrewStolen.change (.pending .none)).move stolenVehId .exile none (cause := some testCause)
  let gCrewSeqTail :=
    ((gCrewVehGone.pushTask (.work (.finishPostStep (.gainLifePlayer p0 3)))).pushTask
      (.work (.finishPostStep (.resumeProposalCostAfterLeave p0 savedCrewPending)))).runUntilIdleOrPrompt 0
  let gOwnVeh0 := addPermanent gBase vehicleDef p0 p0
  let ownVehId := (gOwnVeh0.permanentsOf p0).find? (·.name == "P33 Skiff") |>.get!.id
  let gCrewOwn := mustApply33i3 gOwnVeh0 p0 (.activate ownVehId 0)
  let gCrewOwnAfterLeave := gCrewOwn.concede p1
  let proposalCostLeaveOk :=
    (match gCrewStolen.pending with | .resolutionChoice q (.payProposalCost vid (.crew _ 2)) => q == p0 && vid == stolenVehId | _ => false) &&
    gCrewStolenAfterLeave.pending == .none &&
    gCrewStolenAfterLeave.proposedSpell.isNone &&
    gCrewStolenAfterLeave.stack.isEmpty &&
    gCrewCkptAfterLeave.proposedSpell.isNone &&
    (gCrewCkptAfterLeave.player p0).life == p0LifeBeforeCrew + 3 &&
    gCrewSeqTail.proposedSpell.isNone &&
    (gCrewSeqTail.player p0).life == p0LifeBeforeCrew &&
    (match gCrewOwnAfterLeave.pending with | .resolutionChoice q (.payProposalCost vid (.crew _ 2)) => q == p0 && vid == ownVehId | _ => false) &&
    gCrewOwnAfterLeave.proposedSpell.isSome
  mustHold "3a.proposalCostLeaveOk" proposalCostLeaveOk &&
  mustHold "3.replay"
    (replayOk #[gCrewStolen]) &&
  mustHold "3.replay"
    (replayOk #[gCrewStolenAfterLeave]) &&
  mustHold "3.replay"
    (replayOk #[gCrewCkptAfterLeave]) &&
  mustHold "3.replay"
    (replayOk #[gCrewSeqTail]) &&
  mustHold "3.replay"
    (replayOk #[gCrewOwn]) &&
  mustHold "3.replay"
    (replayOk #[gCrewOwnAfterLeave])

#guard
  let p1Hero := (gBase.permanentsOf p1).find? (·.name == hero.name) |>.get!
  let p2Bear := (gBase.permanentsOf p2).find? (·.name == bear.name) |>.get!
  -- 3b. `.attachEquipment`, `.payWard`, and multi-slot staged target reversion (`q != p`):
  let equipDef : CardDef := {
    name := "P33 Blade"
    manaCost := ManaCost.empty
    types := #[.artifact]
    subtypes := #[.equipment]
  }
  -- (i) `.attachEquipment`: when `p0` only controls a stolen Equipment owned by `p1`, `p1` leaving cancels;
  --     when `p0` controls their own Equipment and `hostId` is `p2`'s creature (`!g.controlledBy o p0`), it stays open!
  let gEquipStolen0 := addPermanent gBase equipDef p1 p0
  let stolenEqId := (gEquipStolen0.permanentsOf p0).find? (·.name == equipDef.name) |>.get!.id
  let gEquipStolen :=
    (gEquipStolen0.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.chooseObjects {
        candidates := #[stolenEqId]
        prompt := "may attach an Equipment you control"
        policy := .range 0 1 true
        defaultPick := .canAttachTo p0Bear.id
        action := .attachEquipment p0Bear.id none false
        liveZone? := some .battlefield
      })))
  let gEquipStolenGone := gEquipStolen.concede p1
  let gEquipOwn0 := addPermanent gBase equipDef p0 p0
  let ownEqId := (gEquipOwn0.permanentsOf p0).find? (·.name == equipDef.name) |>.get!.id
  let ownEquipPrompt : Pending := .resolutionChoice p0 (.chooseObjects {
    candidates := #[ownEqId]
    prompt := "may attach an Equipment you control"
    policy := .range 0 1 true
    defaultPick := .canAttachTo p2Bear.id
    action := .attachEquipment p2Bear.id none false
    liveZone? := some .battlefield
  })
  let gEquipOwnOnP2 :=
    (gEquipOwn0.change (.pushContinuationFrame {})).change (.pending ownEquipPrompt)
  let gEquipOwnKept := gEquipOwnOnP2.concede p1
  -- (ii) `.payWard` (`q != p`):
  --      - when `spellId` left the stack with `p1`, `.payWard p0 spellId ...` clears to `.none`;
  --      - when `cost == .sacrificePermanents 1 1 #[p0Bear.id]` (`paid > 0`) and `p0`'s only other permanent
  --        was stolen from `p1`, `p1` leaving logs `"cannot finish paying ward"` and counters `spellId`!
  let simpleAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) (Effect.gainLife 1)
  let gP1AbStack := gBase.putTriggeredAbilityOnStack p1 p1Hero simpleAb "triggers" (eventCause := some testCause)
  let p1AbId := gP1AbStack.stack.back!.objectId
  let gWardSpellGone :=
    ((gP1AbStack.change (.pushContinuationFrame {})).change
      (.pending (.payWard p0 p1AbId (CostSpec.ofGeneric 1)))).concede p1
  let gP0AbStack := (addPermanent gBase bear p1 p0).putTriggeredAbilityOnStack p0 p0Bear simpleAb "triggers" (eventCause := some testCause)
  let p0AbId := gP0AbStack.stack.back!.objectId
  let gWardPartialUnpayable :=
    ((gP0AbStack.change (.pushContinuationFrame {})).change
      (.pending (.payWard p0 p0AbId (CostSpec.sacrificePermanents 2) #[p0Bear.id]))).concede p1
  -- (iii) Multi-slot staged target reversion on `.retargetStackObjects`:
  let twoTargetSpell : CardDef := {
    name := "P33 Twin Tap"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := {
      body := .chooseModes {
        maxModes := .const 2
        modes := #[
          { targets := .creature, body := Instruction.tap (.target 0) },
          { targets := .creature, body := Instruction.tap (.target 0) }
        ]
      }
    } }
  }
  let gTwin0 := insertObject gBase twoTargetSpell p0 (.hand p0)
  let handTwinId := (gTwin0.player p0).hand.back!
  let (gTwin1, twinId) := gTwin0.move handTwinId .stack (some p0) (cause := some testCause)
  let gTwinOnStack :=
    gTwin1.change (.pushStack {
      objectId := twinId
      controller := p0
      targets := #[Target.permanent p0Bear.id, Target.permanent p2Bear.id]
      targetsAnnounced := true
    })
  -- Staged slot 0 was retargeted to `p1Hero.id` (which leaves with `p1`), while slot 1 is still `p2Bear.id`:
  let stagedBefore := #[Target.permanent p1Hero.id, Target.permanent p2Bear.id]
  let gRetargetAfterLeave :=
    ((gTwinOnStack.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.retargetStackObjects #[twinId] 1 stagedBefore false)))).concede p1
  let gCopySlotAfterLeave :=
    ((gTwinOnStack.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.retargetStackObjects #[twinId] 1 stagedBefore true)))).concede p1
  let equipWardAndRetargetOk :=
    gEquipStolenGone.pending == .none && gEquipStolenGone.continuations.isEmpty &&
    gEquipOwnKept.pending == ownEquipPrompt &&
    gWardSpellGone.pending == .none && gWardSpellGone.continuations.isEmpty &&
    gWardPartialUnpayable.pending == .none &&
    (gWardPartialUnpayable.findObject? p0AbId).isNone &&
    gWardPartialUnpayable.log.any (·.endsWith "cannot finish paying ward") &&
    gRetargetAfterLeave.pending == .resolutionChoice p0
      (.retargetStackObjects #[twinId] 1 #[Target.permanent p0Bear.id, Target.permanent p2Bear.id] false) &&
    gCopySlotAfterLeave.pending == .resolutionChoice p0
      (.retargetStackObjects #[twinId] 1 #[Target.permanent p0Bear.id, Target.permanent p2Bear.id] true)
  mustHold "3b.equipWardAndRetargetOk" equipWardAndRetargetOk &&
  mustHold "3.replay"
    (replayOk #[gEquipStolenGone]) &&
  mustHold "3.replay"
    (replayOk #[gEquipOwnKept]) &&
  mustHold "3.replay"
    (replayOk #[gWardSpellGone]) &&
  mustHold "3.replay"
    (replayOk #[gWardPartialUnpayable]) &&
  mustHold "3.replay"
    (replayOk #[gTwinOnStack]) &&
  mustHold "3.replay"
    (replayOk #[gRetargetAfterLeave]) &&
  mustHold "3.replay"
    (replayOk #[gCopySlotAfterLeave])

#guard
  -- 3c. `AfterRandom.player?`, `--norandom` `.resolveRandom` (`PostStep.runAfterRandom` &
  --     `autoResolveSingleChooseObject`), `resolveRandomCreatureReveal`, and `Actions.rawActor` `.outside`:
  let afterRandomPlayerOk :=
    AfterRandom.none.player? == Option.none &&
    (AfterRandom.gainLife p0 1).player? == some p0 &&
    (AfterRandom.gainLife p1 2).player? == some p1 &&
    (AfterRandom.putOnTop p1 #[]).player? == some p1 &&
    (AfterRandom.continueInterpreter p1).player? == some p1
  -- `.shuffleLibrary p1` with `afterRandom == .gainLife p0 3`: when `p1` concedes (`q == p`),
  -- `PostStep.runAfterRandom` runs `.gainLife p0 3` so surviving `p0` gains 3 life and `afterRandom == .none`!
  let p0LifeBeforeShuf := (gBase.player p0).life
  let gShufRunAfter :=
    ((gBase.change (.pushContinuationFrame {})).changes #[
      .pending (.resolveRandom (.shuffleLibrary p1)),
      .afterRandom (.gainLife p0 3) ]).concede p1
  -- `.shuffleLibrary p0` with `afterRandom == .gainLife p1 1`: when `p1` concedes (`q != p`),
  -- `afterRandom` is cleared to `.none` while `shuffleLibrary p0` stays open:
  let gShufDropAfter :=
    ((gBase.change (.pushContinuationFrame {})).changes #[
      .pending (.resolveRandom (.shuffleLibrary p0)),
      .afterRandom (.gainLife p1 1) ]).concede p1
  -- `.chooseObject #[p0HandId, p1HandId]` with `afterRandom == .continueInterpreter p0` and top
  -- `InterpCont.afterRandomObject (.discard p0)`: when `p1` concedes, `liveIds` shrinks to
  -- `#[p0HandId]` (`size == 1`) and `autoResolveSingleChooseObject` discards `p0HandId`!
  let p0HandId := (gBase.player p0).hand[0]!
  let p1HandId := (gBase.player p1).hand[0]!
  let gChooseObjAuto :=
    ((gBase.change (.pushContinuationFrame {})).changes #[
      .pushTask (.interp { ctx := { controller := p0 }, queue := #[], stack := #[.afterRandomObject (.discard p0)] }),
      .pending (.resolveRandom (.chooseObject #[p0HandId, p1HandId])),
      .afterRandom (.continueInterpreter p0) ]).concede p1
  -- `resolveRandomCreatureReveal` filters vanished cards owned by departed `p1` out of `revealed`:
  let p0LibTop := (gBase.player p0).library.back!
  let p1LibTop := (gBase.player p1).library.back!
  let gLeftP1 := gBase.playerLeavesGame p1
  let gRevealFiltered := gLeftP1.resolveRandomCreatureReveal p0 #[p0Bear.id, p0LibTop, p1LibTop] p0Bear.id
  -- `finishAfterRandom` and `PostStep.runAfterRandom` run `.gainLife` for surviving `p0` and
  -- skip `.gainLife` for departed `p1`:
  let p0LifeBeforeFinish := (gLeftP1.player p0).life
  let gFinishGainSurviving :=
    ((gLeftP1.change (.pushContinuationFrame {})).change
      (.afterRandom (.gainLife p0 3))).finishAfterRandom false
  let gPostRunGainSurviving :=
    gLeftP1.stepPostStep (.runAfterRandom (.gainLife p0 3))
  let p1LifeDeadBefore := (gLeftP1.player p1).life
  let gPostRunGainDeparted :=
    gLeftP1.stepPostStep (.runAfterRandom (.gainLife p1 5))
  -- `Actions.rawActor` on `.resolveRandom (.orderInto #[] (.outside p2) none)` returns `some p2`:
  let gOrderOutside := gBase.change (.pending (.resolveRandom (.orderInto #[] (.outside p2) none)))
  let norandomRevalOk :=
    afterRandomPlayerOk &&
    gShufRunAfter.pending == .none &&
    gShufRunAfter.afterRandom == .none &&
    (gShufRunAfter.player p0).life == p0LifeBeforeShuf + 3 &&
    (gFinishGainSurviving.player p0).life == p0LifeBeforeFinish + 3 &&
    (gPostRunGainSurviving.player p0).life == p0LifeBeforeFinish + 3 &&
    (gPostRunGainDeparted.player p1).life == p1LifeDeadBefore &&
    gShufDropAfter.pending == .resolveRandom (.shuffleLibrary p0) &&
    gShufDropAfter.afterRandom == .none &&
    gChooseObjAuto.pending == .none &&
    gChooseObjAuto.afterRandom == .none &&
    !(gChooseObjAuto.player p0).hand.contains p0HandId &&
    !(gRevealFiltered.player p0).library.contains p1LibTop &&
    gOrderOutside.rawActor == some p2
  mustHold "3c.norandomRevalOk" norandomRevalOk &&
  mustHold "3.replay"
    (replayOk #[gShufRunAfter]) &&
  mustHold "3.replay"
    (replayOk #[gFinishGainSurviving]) &&
  mustHold "3.replay"
    (replayOk #[gPostRunGainSurviving]) &&
  mustHold "3.replay"
    (replayOk #[gPostRunGainDeparted]) &&
  mustHold "3.replay"
    (replayOk #[gShufDropAfter]) &&
  mustHold "3.replay"
    (replayOk #[gChooseObjAuto]) &&
  mustHold "3.replay"
    (replayOk #[gRevealFiltered]) &&
  mustHold "3.replay"
    (replayOk #[gOrderOutside])

end Part6G21


end Phase33Item3EventAlignment

/-! ### Phase 33 Item 4: `stillInGame` guards (`playerCanBeTargetedBy`, `emptyManaPools`, `finishProliferate`, `canPayLife`) and Layer 1 `g.name` / `originalSnapshot.name` reads -/
section Phase33Item4EventAlignment

private def mustApply33i4 (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Phase33Item4EventAlignment apply failed: {e}"

namespace Part6G22

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase := addPermanent (addPermanent (addPermanent g3 bear p0 p0) forest p1 p1) bear p2 p2

#guard
  -- 4a. `g.stillInGame` guards in `playerCanBeTargetedBy`, `playerLeavesGameCore` + `emptyManaPools`,
  --     `finishProliferate` + `finishProliferateLoop`, and `canPayLife`:
  let gP1WithMana :=
    (gBase.addMana p1 (.colored .green) 1).addPlayerCounters p1 .poison 1
  let preLeaveEvents := gP1WithMana.events.size
  let gP1Departed := gP1WithMana.concede p1
  let emptiedOnLeave :=
    (gP1Departed.events.extract preLeaveEvents gP1Departed.events.size).any fun e =>
      match e.change with
      | .rules (.player (.manaEmptied pid _)) => pid == p1
      | _ => false
  let preStepEmptyIdx := gP1Departed.events.size
  let gAfterEmptyPools := gP1Departed.emptyManaPools
  let noRepeatDepartedEmpty :=
    !(gAfterEmptyPools.events.extract preStepEmptyIdx gAfterEmptyPools.events.size).any fun e =>
      match e.change with
      | .rules (.player (.manaEmptied pid _)) => pid == p1
      | _ => false
  let gProlifPrompt :=
    (gP1Departed.change (.pushContinuationFrame {})).change (.pending (.chooseProliferate p0 1))
  let prolifRejectsDeparted :=
    match gProlifPrompt.finishProliferate p0 #[Target.player p1] with
    | .error msg => mentions msg "is no longer in the game (CR 701.34a / 800.4a)"
    | .ok _ => false
  let p1PoisonBefore := (gP1Departed.player p1).poison
  let gProlifLoopSkips :=
    gP1Departed.withBatch (some testCause) fun g =>
      g.finishProliferateLoop p0 #[Target.player p1] #[] #[] false 0 (some testCause)
  let stillInGameChecksOk :=
    gBase.playerCanBeTargetedBy p0 p1 none &&
    !gP1Departed.playerCanBeTargetedBy p0 p1 none &&
    emptiedOnLeave &&
    (gP1Departed.player p1).manaPool.isEmpty &&
    noRepeatDepartedEmpty &&
    prolifRejectsDeparted &&
    (gProlifLoopSkips.player p1).poison == p1PoisonBefore &&
    gBase.canPayLife p1 0 &&
    !gP1Departed.canPayLife p1 0
  mustHold "4a.stillInGameChecksOk" stillInGameChecksOk &&
  mustHold "4.replay"
    (replayOk #[gP1WithMana]) &&
  mustHold "4.replay"
    (replayOk #[gP1Departed]) &&
  mustHold "4.replay"
    (replayOk #[gAfterEmptyPools]) &&
  mustHold "4.replay"
    (replayOk #[gProlifLoopSkips])

#guard
  -- 4b. Layer 1 `g.name` / `pr.originalSnapshot.name` queries in `ResolutionHelpers`,
  --     `CastExtras`, `StateBasedActions`, and `ResolutionChoices`:
  let sphinxCopyDef : CardDef := { bear with name := "Sphinx's Approach" }
  let cloneCardDef : CardDef := { bear with name := "Cloned Illusion" }
  let gGy0 := insertObject gBase bear p0 (.graveyard p0)
  let gyId := (gGy0.player p0).graveyard.back!
  let gGySphinx := gGy0.createEffect (ContinuousEffectSpec.copy gyId sphinxCopyDef) (cause := some testCause)
  let p0BearId := (gBase.permanentsOf p0)[0]!.id
  let gSrcCopied := gBase.createEffect (ContinuousEffectSpec.copy p0BearId cloneCardDef) (cause := some testCause)
  let gHand0 := insertObject gBase bear p2 (.hand p2)
  let p2HandId := (gHand0.player p2).hand.back!
  let gHandCopied := gHand0.createEffect (ContinuousEffectSpec.copy p2HandId cloneCardDef) (cause := some testCause)
  let gDiscRevealed := gHandCopied.beginRevealDiscard p0 p2 false
  let p0TopLibId := (gBase.player p0).library.back!
  let gLibCopied := gBase.createEffect (ContinuousEffectSpec.copy p0TopLibId cloneCardDef) (cause := some testCause)
  let gMilled := gLibCopied.mill p0 1 (cause := some testCause)
  let gExile0 := insertObject gBase bear p0 .exile
  let exId := (gExile0.objects.filter (fun o => o.owner == p0 && o.zone == .exile))[0]!.id
  let gExCopied := gExile0.createEffect (ContinuousEffectSpec.copy exId cloneCardDef) (cause := some testCause)
  let gMovedToHand :=
    gExCopied.withBatch (some testCause) fun g =>
      g.movePublicCardsToHandLoop p0 #[exId] 1 true (some testCause)
  -- Token outside battlefield (`CR 704.5d`) logs its Layer 1 copy name before `ceaseToExist`:
  let (gTok0, tok) := gBase.createOneToken p0 { bear with name := "Printed Cub", isToken := true } (cause := some testCause)
  let gTokCopied := gTok0.createEffect (ContinuousEffectSpec.copy tok.id cloneCardDef) (cause := some testCause)
  let (gTokGy, tokGyId) := gTokCopied.move tok.id (.graveyard p0) none (cause := some testCause)
  let gTokGyCopied := gTokGy.createEffect (ContinuousEffectSpec.copy tokGyId cloneCardDef) (cause := some testCause)
  let gAfterSba := gTokGyCopied.checkSBA
  -- `ResolutionChoices` `.zemoBoastExile`: when `sourceId` left the battlefield before choosing exiled cards,
  -- `pr.originalSnapshot.name` supplies the Layer 1 name (`"Cloned Zemo"`) to the activated ability log!
  let blackCardDef : CardDef := {
    bear with
    name := "Black Fuel"
    manaCost := { symbols := Array.replicate 15 (.colored .black) }
  }
  let gZemo00 :=
    insertObject (addPermanent gBase bear p2 p1) blackCardDef p0 (.graveyard p0)
  let zemoSrc := (gZemo00.permanentsOf p1).back!
  let blackGyId := (gZemo00.player p0).graveyard.back!
  let cloneZemoDef : CardDef := { bear with name := "Cloned Zemo" }
  let gZemo0 :=
    (gZemo00.createEffect
      (.layered (.objects #[zemoSrc.id]) (.control p0) (.whileInZone blackGyId (.graveyard p0)))
      (cause := some testCause)).concede p1
  let gZemoCopied := gZemo0.createEffect (ContinuousEffectSpec.copy zemoSrc.id cloneZemoDef) (cause := some testCause)
  let zemoObj := gZemoCopied.object! zemoSrc.id
  let zemoSnap := gZemoCopied.snapshot zemoObj
  let (gZemoStack, abObj) := gZemoCopied.putStackAbility zemoObj p0
    (abilityEffect := some ActivatedAbility.zemoBoastAbility.effect)
  let abId := abObj.id
  let zemoProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := abId
    original := zemoObj
    originalSnapshot := zemoSnap
    kind := .activatedAbility
    sourceId := some zemoSrc.id
    activation := some ActivatedAbility.zemoBoastAbility
  }
  let gZemoPrompt :=
    (gZemoStack.change (.pushContinuationFrame {})).changes #[
      .pushProposalScope p0 .activatedAbility,
      .proposedSpell (some zemoProp),
      .pending (.resolutionChoice p0 (.payProposalCost zemoSrc.id (.zemoBoastExile abId))) ]
  let gZemoActivated := mustApply33i4 gZemoPrompt p0 (.choosePermanents #[blackGyId])
  let layeredNameReadsOk :=
    gGy0.graveyardCardsNamed p0 "Sphinx's Approach" == #[] &&
    gGySphinx.graveyardCardsNamed p0 "Sphinx's Approach" == #[gyId] &&
    gSrcCopied.effectSourceName (some p0BearId) == "Cloned Illusion" &&
    gDiscRevealed.log.any (fun s => mentions s "Cloned Illusion") &&
    gMilled.log.any (·.endsWith "mills Cloned Illusion") &&
    gMovedToHand.log.any (·.endsWith "puts Cloned Illusion into their hand") &&
    gAfterSba.log.any (· == "Cloned Illusion ceases to exist (token left the battlefield)") &&
    gZemoActivated.log.any (fun s => mentions s "Cloned Zemo")
  mustHold "4b.layeredNameReadsOk" layeredNameReadsOk &&
  mustHold "4.replay"
    (replayOk #[gGySphinx]) &&
  mustHold "4.replay"
    (replayOk #[gSrcCopied]) &&
  mustHold "4.replay"
    (replayOk #[gDiscRevealed]) &&
  mustHold "4.replay"
    (replayOk #[gMilled]) &&
  mustHold "4.replay"
    (replayOk #[gMovedToHand]) &&
  mustHold "4.replay"
    (replayOk #[gAfterSba]) &&
  mustHold "4.replay"
    (replayOk #[gZemoActivated])

end Part6G22


end Phase33Item4EventAlignment

/-! ### Phase 34 Item 1: `reverseToProposalCheckpointCore?` non-proposal modal trigger preservation, `finishResolutionChoice` / `finishAndGrantPriority` / `afterWardResolved` proposal reversal & `TaskFrame.interp` ordering -/
section Phase34Item1EventAlignment

namespace Part6G23

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase :=
  addPermanent
    (addPermanent
      (addPermanent (insertObject g3 bear p0 (.hand p0)) bear p0 p0)
      hero p1 p1)
    bear p2 p2

private def p0Bear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

private def handBoltId := (gBase.player p0).hand.back!

-- 1a. `Core.reverseToProposalCheckpointCore?` preserves:
--     - non-proposal modal trigger `.abilityEffect` and `TriggerQueueEvent.modeChosen` on stack, and
--     - non-proposal modal trigger `.noLegalMode` stack removal (`ZoneEvent.moved _ .stack .command`).
private def simpleTrigAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) (Effect.gainLife 1)

private def gCp0 := gBase.change (.pushProposalScope p0 (.spell true))

private def _sharedTuple22 := gCp0.move handBoltId .stack (some p0) (cause := some testCause)
private def gCp1 := _sharedTuple22.1
private def stackBoltId := _sharedTuple22.2

private def boltProp : ProposedSpell := {
  caster := p0
  cost := ManaCost.ofColor .red
  spellId := stackBoltId
  original := gBase.object! handBoltId
  originalSnapshot := gBase.snapshot (gBase.object! handBoltId)
}

private def gWithProp :=
  gCp1.changes #[
    .pushStack { objectId := stackBoltId, controller := p0, targets := #[] },
    .proposedSpell (some boltProp),
    .pending (.activateManaAbilities p0) ]

-- 1b. `finishResolutionChoice` and `finishAndGrantPriority`:
-- (i) Game-over (`g.over`) with an orphaned `proposedSpell` reverses the proposal to hand BEFORE
--     `completeActiveResolutions.clearTransientPromptsOnGameOver`:
private def _sharedTuple25 := gWithProp.move stackBoltId (.graveyard p0) none (cause := some testCause)
private def gVanishedProp0 := _sharedTuple25.1

private def gVanishedProp := (gVanishedProp0.change (.removeStackEntry stackBoltId)).change (.pending .none)

private def gOverWithProp :=
  gVanishedProp.record (GameEvent.gameEnded gVanishedProp.turnNumber (.won p0))

#guard
  let gWithTrigs0 :=
    (gBase.putTriggeredAbilityOnStack p0 p0Bear simpleTrigAb "triggers" (eventCause := some testCause)).putTriggeredAbilityOnStack
      p0 p0Bear simpleTrigAb "triggers" (eventCause := some testCause)
  let modalTrigId := gWithTrigs0.stack[0]!.objectId
  let noLegalTrigId := gWithTrigs0.stack[1]!.objectId
  let gModalCp0 := gWithTrigs0.change (.pushProposalScope p0 (.spell true))
  let (gModalCp1, modalStackBoltId) := gModalCp0.move handBoltId .stack (some p0) (cause := some testCause)
  let modalBoltProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.ofColor .red
    spellId := modalStackBoltId
    original := gBase.object! handBoltId
    originalSnapshot := gBase.snapshot (gBase.object! handBoltId)
  }
  let gModalWithProp :=
    gModalCp1.changes #[
      .pushStack { objectId := modalStackBoltId, controller := p0, targets := #[] },
      .proposedSpell (some modalBoltProp),
      .pending (.activateManaAbilities p0) ]
  -- Install `.abilityEffect (some (Effect.gainLife 2))` and record `triggerModeChosen` on `modalTrigId`,
  -- and remove `noLegalTrigId` with `.gameRule .noLegalMode` after the checkpoint:
  let gWithModalTrig :=
    (gModalWithProp.changeObject modalTrigId (.abilityEffect (some (Effect.gainLife 2)))).record
      (GameEvent.triggerModeChosen gModalWithProp.turnNumber p0Bear.id 1 (lifetime := true)
        (cause := some (.gameRule .triggeredAbility)))
  let gWithBothModalTrigs :=
    gWithModalTrig.ceaseToExist noLegalTrigId (cause := some (.gameRule .noLegalMode))
  -- Reverse the spell proposal:
  let gReversedModal := gWithBothModalTrigs.reverseProposedSpell (resumeContinuation := false)
  let hasModeChosenEvent :=
    gReversedModal.events.any fun e =>
      match e.change with
      | .rules (.triggerQueue (.modeChosen src m lt)) => src == p0Bear.id && m == 1 && lt
      | _ => false
  let checkpointPreservationOk :=
    mustHold "1a.propNone" gReversedModal.proposedSpell.isNone &&
    mustHold "1a.handBolt" ((gReversedModal.player p0).hand.contains handBoltId) &&
    mustHold "1a.modalOnStack" (gReversedModal.stack.any (·.objectId == modalTrigId)) &&
    mustHold "1a.modalAbEff" ((gReversedModal.object! modalTrigId).abilityEffect == some (Effect.gainLife 2)) &&
    mustHold "1a.modeChosenEv" hasModeChosenEvent &&
    mustHold "1a.noLegalRemoved" (!gReversedModal.stack.any (·.objectId == noLegalTrigId)) &&
    mustHold "1a.noLegalGone" (gReversedModal.findObject? noLegalTrigId).isNone
  mustHold "1a.checkpointPreservationOk" checkpointPreservationOk &&
  mustHold "1.replay"
    (replayOk #[gWithBothModalTrigs]) &&
  mustHold "1.replay"
    (replayOk #[gReversedModal])

#guard
  let gFinishFraOver := gOverWithProp.finishResolutionChoice
  let gFinishGrantOver := gOverWithProp.finishAndGrantPriority p0
  -- (ii) `triggerNeedingTargets` is prompted before `waitingTriggers`:
  let targTrigAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.gainLife .you) {
      targets := .creature
      body := Instruction.tap (.target 0)
    }
  let gUnannouncedTrig :=
    (gBase.putTriggeredAbilityOnStack p0 p0Bear targTrigAb "triggers" (eventCause := some testCause)).changes #[
      .waitingTriggers #[{ controller := p0, source := p0Bear, ability := simpleTrigAb },
                         { controller := p0, source := p0Bear, ability := simpleTrigAb }],
      .pushContinuationFrame {},
      .pending .none ]
  let gFraPromptsTarg := gUnannouncedTrig.finishResolutionChoice
  let gGrantPromptsTarg := gUnannouncedTrig.finishAndGrantPriority p0
  -- (iii) Vanished `proposedSpell` (`spellId` no longer on `.stack`) is reversed by both
  --       `finishResolutionChoice` and `finishAndGrantPriority` (and live `proposedSpell` in
  --       `finishAndGrantPriority` pops empty top continuation frames without granting idle priority):
  let gFraRevVanished := gVanishedProp.finishResolutionChoice
  let gGrantRevVanished := gVanishedProp.finishAndGrantPriority p0
  let gLivePropGrant :=
    ((gWithProp.change (.pushContinuationFrame {})).change (.pending .none)).finishAndGrantPriority p0
  let finishFraAndGrantOk :=
    gFinishFraOver.over && gFinishFraOver.proposedSpell.isNone &&
    (gFinishFraOver.player p0).hand.contains handBoltId &&
    gFinishGrantOver.over && gFinishGrantOver.proposedSpell.isNone &&
    (gFinishGrantOver.player p0).hand.contains handBoltId &&
    gFraPromptsTarg.pending == .chooseTargets p0 &&
    gFraPromptsTarg.continuations.isEmpty &&
    gGrantPromptsTarg.pending == .chooseTargets p0 &&
    gGrantPromptsTarg.continuations.isEmpty &&
    gFraRevVanished.proposedSpell.isNone &&
    (gFraRevVanished.player p0).hand.contains handBoltId &&
    gGrantRevVanished.proposedSpell.isNone &&
    (gGrantRevVanished.player p0).hand.contains handBoltId &&
    gLivePropGrant.proposedSpell.isSome &&
    gLivePropGrant.continuations.isEmpty &&
    gLivePropGrant.pending == .none
  mustHold "1b.finishFraAndGrantOk" finishFraAndGrantOk &&
  mustHold "1.replay"
    (replayOk #[gFinishFraOver]) &&
  mustHold "1.replay"
    (replayOk #[gFinishGrantOver]) &&
  mustHold "1.replay"
    (replayOk #[gFraPromptsTarg]) &&
  mustHold "1.replay"
    (replayOk #[gGrantPromptsTarg]) &&
  mustHold "1.replay"
    (replayOk #[gFraRevVanished]) &&
  mustHold "1.replay"
    (replayOk #[gGrantRevVanished]) &&
  mustHold "1.replay"
    (replayOk #[gLivePropGrant])

#guard
  let p1Hero := (gBase.permanentsOf p1).find? (·.name == hero.name) |>.get!
  -- 1c. `Casting.afterWardResolved`:
  --     - Game-over (`g.over`) reverses orphaned `proposedSpell` before `completeActiveResolutions`;
  --     - Live `proposedSpell` returns without granting idle priority;
  --     - Vanished `proposedSpell` reverses via `reverseProposedSpell`;
  --     - `TaskFrame.interp` (`.branchOnChoice` and queued instruction) resumes and drains
  --       before popping the continuation frame.
  let gWardOver := gOverWithProp.afterWardResolved
  let gWardLiveProp :=
    ((gWithProp.change (.pushContinuationFrame {})).change (.pending .none)).afterWardResolved
  let gWardVanishedProp := gVanishedProp.afterWardResolved
  let interpCtx34 : InterpCtx := { controller := p0, sourceId := some p0Bear.id }
  let gWardMayResume :=
    (gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := interpCtx34
        queue := #[]
        stack := #[.onBoolChoice (Instruction.gainLifeFixed 4) .noop (answer? := some true)]
      }),
      .pending .none ]).afterWardResolved
  let gWardTrigSeqResume :=
    (gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := interpCtx34
        queue := #[Instruction.gainLifeFixed 4]
        stack := #[]
      }),
      .pending .none ]).afterWardResolved
  let afterWardOk :=
    gWardOver.over && gWardOver.proposedSpell.isNone &&
    (gWardOver.player p0).hand.contains handBoltId &&
    gWardLiveProp.proposedSpell.isSome &&
    gWardLiveProp.continuations.isEmpty &&
    gWardLiveProp.pending == .none &&
    gWardVanishedProp.proposedSpell.isNone &&
    (gWardVanishedProp.player p0).hand.contains handBoltId &&
    (gWardMayResume.player p0).life == (gBase.player p0).life + 4 &&
    gWardMayResume.topInterp?.isNone &&
    gWardMayResume.continuations.isEmpty &&
    (gWardTrigSeqResume.player p0).life == (gBase.player p0).life + 4 &&
    gWardTrigSeqResume.continuations.isEmpty &&
    (gBase.object! p1Hero.id).zone == .battlefield
  mustHold "1c.afterWardOk" afterWardOk &&
  mustHold "1.replay"
    (replayOk #[gWardOver]) &&
  mustHold "1.replay"
    (replayOk #[gWardLiveProp]) &&
  mustHold "1.replay"
    (replayOk #[gWardVanishedProp]) &&
  mustHold "1.replay"
    (replayOk #[gWardMayResume]) &&
  mustHold "1.replay"
    (replayOk #[gWardTrigSeqResume])

end Part6G23


end Phase34Item1EventAlignment

/-! ### Phase 34 Item 2: `proposalCostPromptStillPayable`, `.restorePending` departed-seat ordering, and `.resume*AfterLeave` game-over / vanished-proposal guards -/
section Phase34Item2EventAlignment

namespace Part6G24

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase :=
  addPermanent
    (addPermanent (insertObject g3 bear p0 (.hand p0)) bear p0 p0)
    bear p1 p1

private def handBoltId := (gBase.player p0).hand.back!

-- 2a. `proposalCostPromptStillPayable`:
--     Requires `!g.over && g.stillInGame caster` and a matching `g.proposedSpell` whose `spellId`
--     is still on `.stack` (or on `.battlefield` for `.turnFaceUp`).
private def gCp0 := gBase.change (.pushProposalScope p0 (.spell true))

private def _sharedTuple8 := gCp0.move handBoltId .stack (some p0) (cause := some testCause)
private def gCp1 := _sharedTuple8.1
private def stackBoltId := _sharedTuple8.2

private def boltProp : ProposedSpell := {
  caster := p0
  cost := ManaCost.ofColor .red
  spellId := stackBoltId
  original := gBase.object! handBoltId
  originalSnapshot := gBase.snapshot (gBase.object! handBoltId)
}

private def gLiveProp :=
  gCp1.changes #[
    .pushStack { objectId := stackBoltId, controller := p0, targets := #[] },
    .proposedSpell (some boltProp) ]

private def _sharedTuple12 := gLiveProp.move stackBoltId (.graveyard p0) none (cause := some testCause)
private def gVanished0 := _sharedTuple12.1

private def gVanishedProp := gVanished0.change (.removeStackEntry stackBoltId)

private def discP0Prompt : Pending := .resolutionChoice p0 (.payProposalCost stackBoltId .discardCard)

#guard
  let p0Bear := (gBase.permanentsOf p0)[0]!
  let gOverLiveProp := gLiveProp.record (GameEvent.gameEnded gLiveProp.turnNumber (.won p0))
  let gTurnFaceUpProp :=
    gBase.change (.proposedSpell (some {
      caster := p0
      cost := ManaCost.empty
      spellId := p0Bear.id
      original := p0Bear
      originalSnapshot := gBase.snapshot p0Bear
      kind := .turnFaceUp
    }))
  let (gTurnFaceUpGone0, _) := gTurnFaceUpProp.move p0Bear.id (.graveyard p0) none (cause := some testCause)
  let discP1Prompt : Pending := .resolutionChoice p1 (.payProposalCost stackBoltId .discardCard)
  let discTurnFaceUpPrompt : Pending := .resolutionChoice p0 (.payProposalCost p0Bear.id .discardCard)
  let gRestoreVanishedCost :=
    gVanishedProp.stepWorkStep (.restorePending discP0Prompt none #[])
  let proposalCostPayableOk :=
    gLiveProp.proposalCostPromptStillPayable p0 discP0Prompt &&
    !gLiveProp.proposalCostPromptStillPayable p1 discP1Prompt &&
    !gBase.proposalCostPromptStillPayable p0 discP0Prompt &&
    !gOverLiveProp.proposalCostPromptStillPayable p0 discP0Prompt &&
    !gVanishedProp.proposalCostPromptStillPayable p0 discP0Prompt &&
    gTurnFaceUpProp.proposalCostPromptStillPayable p0 discTurnFaceUpPrompt &&
    !gTurnFaceUpGone0.proposalCostPromptStillPayable p0 discTurnFaceUpPrompt &&
    gRestoreVanishedCost.proposedSpell.isNone &&
    (gRestoreVanishedCost.player p0).hand.contains handBoltId
  -- 2b. `stepWorkStep` `.restorePending` departed-seat ordering:
  --     When `saved` has `promptSeat? == some p1` and `!g.stillInGame p1`, `effectiveDeparted`
  --     prepends `p1` (`#[p1] ++ departed.filter (· != p1)`) even when `departed` was `#[p2]`!
  let gLeftP1 := gBase.playerLeavesGame p1
  let depP1CostPrompt : Pending := .resolutionChoice p1 (.chooseObjects {
    prompt := "may discard a card"
    policy := .costPick .discardACard none true
    action := .payPickThen .discardACard (Instruction.drawFixed 1) none
  })
  let gRestoreDepartedSeat :=
    ((gLeftP1.change (.pushContinuationFrame {})).change (.pending .none)).stepWorkStep
      (.restorePending depP1CostPrompt none #[p2])
  let departedSeatOrderOk :=
    gRestoreDepartedSeat.pending == .none &&
    gRestoreDepartedSeat.continuations.isEmpty &&
    gRestoreDepartedSeat.log.any (·.endsWith "declines (CR 800.4f)")
  mustHold "2a.proposalCostPayableOk" proposalCostPayableOk &&
  mustHold "2.replay"
    (replayOk #[gLiveProp]) &&
  mustHold "2.replay"
    (replayOk #[gOverLiveProp]) &&
  mustHold "2.replay"
    (replayOk #[gVanishedProp]) &&
  mustHold "2.replay"
    (replayOk #[gRestoreVanishedCost]) &&
  mustHold "2b.departedSeatOrderOk" departedSeatOrderOk &&
  mustHold "2.replay"
    (replayOk #[gRestoreDepartedSeat])

#guard
  let gOverProp := gVanishedProp.record (GameEvent.gameEnded gVanishedProp.turnNumber (.won p0))
  -- 2c. `stepPostStep` (`.resumeChooseModeAfterLeave`, `.resumeChooseTargetsAfterLeave`,
  --     `.resumeTriggerModesAfterLeave`, and `.resumeProposalCostAfterLeave`):
  --     - Game-over (`g.over`) reverses any orphaned `proposedSpell` before `completeActiveResolutions`;
  --     - Departed `p1` tears down cleanly without re-opening `.resolutionChoice` or emitting
  --       post-departure announcements or stack removals;
  --     - Living `p0` with vanished `proposedSpell` reverses in `.resumeChooseModeAfterLeave`,
  --       `.resumeChooseTargetsAfterLeave`, and `.resumeProposalCostAfterLeave`.
  let gOverModePost := gOverProp.stepPostStep (.resumeChooseModeAfterLeave p0)
  let gOverTargPost := gOverProp.stepPostStep (.resumeChooseTargetsAfterLeave p0)
  let gOverTrigModePost := (gOverProp.stepPostStep (.resumeTriggerModesAfterLeave p0 stackBoltId 1 1 #[])).runUntilIdleOrPrompt 0
  let gOverUpToModePost := (gOverProp.stepPostStep (.resumeTriggerModesAfterLeave p0 stackBoltId 0 1 #[])).runUntilIdleOrPrompt 0
  let gOverCostPost := gOverProp.stepPostStep (.resumeProposalCostAfterLeave p0 discP0Prompt)
  let simpleTrigAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) (Effect.gainLife 1)
  let gP1TrigStack :=
    gBase.putTriggeredAbilityOnStack p1 (gBase.permanentsOf p1)[0]! simpleTrigAb "triggers" (eventCause := some testCause)
  let p1TrigId := gP1TrigStack.stack.back!.objectId
  let gP1TrigLeft :=
    (gP1TrigStack.record (GameEvent.playerLeftGame gP1TrigStack.turnNumber p1)).changes #[
      .pushContinuationFrame {},
      .pending .none ]
  let gP1TrigFinished := gP1TrigLeft.finishResolutionChoice
  let gDepartedTrigModes :=
    (gP1TrigLeft.stepPostStep (.resumeTriggerModesAfterLeave p1 p1TrigId 1 1 #[])).runUntilIdleOrPrompt 0
  let gDepartedUpToModes :=
    (gP1TrigLeft.stepPostStep (.resumeTriggerModesAfterLeave p1 p1TrigId 0 1 #[])).runUntilIdleOrPrompt 0
  let gVanishedModePost := gVanishedProp.stepPostStep (.resumeChooseModeAfterLeave p0)
  let gVanishedTargPost := gVanishedProp.stepPostStep (.resumeChooseTargetsAfterLeave p0)
  let gVanishedCostPost := gVanishedProp.stepPostStep (.resumeProposalCostAfterLeave p0 discP0Prompt)
  let resumePostStepsOk :=
    mustHold "2c.overPostSteps"
      ((#[gOverModePost, gOverTargPost, gOverTrigModePost, gOverUpToModePost, gOverCostPost]).all
        (fun g => g.over && g.proposedSpell.isNone && (g.player p0).hand.contains handBoltId)) &&
    mustHold "2c.departedTrigModes"
      ((#[gDepartedTrigModes, gDepartedUpToModes]).all
        (fun g =>
          g.pending == .none && g.continuations.isEmpty && g.tasks.isEmpty &&
          g.stack == gP1TrigFinished.stack &&
          g.priority == gP1TrigFinished.priority &&
          !(g.events.extract gP1TrigLeft.events.size g.events.size).any (fun e =>
            match e.change with | .rules _ => true | _ => false))) &&
    mustHold "2c.vanishedPostSteps"
      ((#[gVanishedModePost, gVanishedTargPost, gVanishedCostPost]).all
        (fun g => g.proposedSpell.isNone && (g.player p0).hand.contains handBoltId))
  mustHold "2c.resumePostStepsOk" resumePostStepsOk &&
  mustHold "2.replay"
    (replayOk #[gOverProp]) &&
  mustHold "2.replay"
    (replayOk #[gOverModePost]) &&
  mustHold "2.replay"
    (replayOk #[gOverTargPost]) &&
  mustHold "2.replay"
    (replayOk #[gOverTrigModePost]) &&
  mustHold "2.replay"
    (replayOk #[gOverUpToModePost]) &&
  mustHold "2.replay"
    (replayOk #[gOverCostPost]) &&
  mustHold "2.replay"
    (replayOk #[gDepartedTrigModes]) &&
  mustHold "2.replay"
    (replayOk #[gDepartedUpToModes]) &&
  mustHold "2.replay"
    (replayOk #[gVanishedModePost]) &&
  mustHold "2.replay"
    (replayOk #[gVanishedTargPost]) &&
  mustHold "2.replay"
    (replayOk #[gVanishedCostPost])

end Part6G24


end Phase34Item2EventAlignment

end Mtg.Engine.EventTests
