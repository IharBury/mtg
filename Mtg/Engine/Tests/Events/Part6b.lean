import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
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

/-! ### Phase 34 Item 3: `sourceStillPayable` (`removePlusOneX`), `isProposalAbortedByLeave` (`sourceId`), and `redirectPendingAfterLeave` cleanup -/
section Phase34Item3EventAlignment

namespace Part6G25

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

private def p1Hero := (gBase.permanentsOf p1).find? (·.name == hero.name) |>.get!

private def handBoltId := (gBase.player p0).hand.back!

-- 3a. `Choices.sourceStillPayable` (`removePlusOneX`) & `Leaving.isProposalAbortedByLeave` (`sourceId`):
private def _sharedTuple8 := gBase.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
private def gAbStack0 := _sharedTuple8.1
private def abObj := _sharedTuple8.2

private def abId := abObj.id

private def gAbX2 := gAbStack0.record (GameEvent.announced gAbStack0.turnNumber abId #[] (some 2) #[])

private def gBear1Counter := gAbX2.addCounters (gAbX2.object! p0Bear.id) .plusOnePlusOne 1 (cause := some testCause)

private def gBear2Counters := gBear1Counter.addCounters (gBear1Counter.object! p0Bear.id) .plusOnePlusOne 1 (cause := some testCause)

private def gBearStolen :=
  gBear2Counters.createEffect (.control p0Bear.id p1) (cause := some testCause)

-- Deferred rewind on a `castAsPartOfResolution` scope (`+2` life below `.proposalScope`)
-- when the departure also paused a departure batch with a post-leave continuation (`+3` life)
-- preserves both the pre-proposal resolution task AND the departure-batch continuation (`Review #3 Comment 1`):
private def gResCastCkpt0 :=
  (gBase.change (.addPlayer { id := ⟨3⟩, name := "Jace" })).changes #[
    .pushContinuationFrame {},
    .pushTask (.work (.gainLife p0 2 (some testCause))),
    .pushProposalScope p0 .activatedAbility ]

private def _sharedTuple44 :=
  gResCastCkpt0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
private def gResCastCkpt1 := _sharedTuple44.1
private def resCastAbObj := _sharedTuple44.2

private def resCastProp : ProposedSpell := {
  caster := p0
  cost := ManaCost.empty
  spellId := resCastAbObj.id
  original := resCastAbObj
  originalSnapshot := gResCastCkpt1.snapshot resCastAbObj
  kind := .activatedAbility
  sourceId := some p0Bear.id
  resolutionCast := true
}

private def depBid34 : BatchId := ⟨905⟩

private def gResCastDep :=
  (gResCastCkpt1.change (.proposedSpell (some resCastProp))).record
    (GameEvent.playerLeftGame gResCastCkpt1.turnNumber p1
      (cause := some (.gameRule .playerLeftGame)))

private def depStartIdx34 := gResCastDep.events.size

private def gResCastWithLeaveOuter :=
  gResCastDep.changes #[
    .pauseBatch depBid34 (some (.gameRule .playerLeftGame)) (some depStartIdx34)
      (some { gResCastDep.openBatch with pending := .chooseReplacement p1 #[] }),
    .pushTask (.work (.closeBatch depBid34 depStartIdx34)),
    .pushTask (.work (.gainLife p0 3 (some testCause))) ]

-- A second departure in `leavePlayersWhoLostCore` while `rewindProposalIn == true`
-- preserves both the departure batch continuation and the pre-proposal resolution task (`Review #4`):
private def gMultiLeave0 :=
  (gResCastWithLeaveOuter.createEffect (.control p0Bear.id p2) (cause := some testCause)).record
    (GameEvent.playerLost gResCastWithLeaveOuter.turnNumber p2 .conceded)

private def _sharedTuple65 :=
  gMultiLeave0.withBatchReturn none fun g =>
    let (g', s', dep', rw') :=
      g.leavePlayersWhoLostCore none #[p1] true (flushDismissed := false)
    (g', (s', dep', rw'))
private def gMultiAfter := _sharedTuple65.1
private def sMulti := _sharedTuple65.2.1
private def depMulti := _sharedTuple65.2.2.1
private def rwMulti := _sharedTuple65.2.2.2

#guard
  let removeXProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := abId
    original := abObj
    originalSnapshot := gAbX2.snapshot abObj
    kind := .activatedAbility
    sourceId := some p0Bear.id
    removePlusOneX := true
  }
  -- `p0` proposes an activated ability from `p1Hero` (`sourceId == some p1Hero.id`) while at `.chooseX p0`:
  -- when `p1` concedes, `isProposalAbortedByLeave p1 == true` immediately reverses `p0`'s proposal
  -- (rolling back journaled proposal actions and not emitting `.ceasedToExist` for `p0`'s stack ability)!
  let gCpChooseX0 := gBase.change (.pushProposalScope p0 .activatedAbility)
  let (gCpChooseX1, p1SrcAbObj) := gCpChooseX0.putStackAbility p1Hero p0 (abilityEffect := some (Effect.gainLife 1))
  let gCpChooseX2 :=
    gCpChooseX1.withProposalAction .costAction fun g =>
      g.becomeTapped (g.object! p0Bear.id) (cause := some testCause)
  let p1SrcProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := p1SrcAbObj.id
    original := p1SrcAbObj
    originalSnapshot := gCpChooseX2.snapshot p1SrcAbObj
    kind := .activatedAbility
    sourceId := some p1Hero.id
  }
  let gChooseXBorrowedSrc :=
    gCpChooseX2.changes #[
      .proposedSpell (some p1SrcProp),
      .pending (.chooseX p0) ]
  let gChooseXAfterP1Leave := gChooseXBorrowedSrc.concede p1
  let p1SrcAbCeasedOnP1Leave :=
    gChooseXAfterP1Leave.events.any fun ev =>
      match ev with
      | .rules _ (.zone (.ceasedToExist snap)) _ _ => snap.id == some p1SrcAbObj.id
      | _ => false
  -- Outer non-proposal task preserved below `.proposalScope` across unpaused leave rewind (`Comment 1`):
  let gWithOuter0 :=
    gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gWithOuter1, outerSrcAbObj) :=
    gWithOuter0.putStackAbility p1Hero p0 (abilityEffect := some (Effect.gainLife 1))
  let outerSrcProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := outerSrcAbObj.id
    original := outerSrcAbObj
    originalSnapshot := gWithOuter1.snapshot outerSrcAbObj
    kind := .activatedAbility
    sourceId := some p1Hero.id
  }
  let gChooseXWithOuter :=
    gWithOuter1.changes #[
      .proposedSpell (some outerSrcProp),
      .pending (.chooseX p0) ]
  let gChooseXWithOuterAfterLeave := (gChooseXWithOuter.playerLeavesGame p1).runUntilIdleOrPrompt 0
  mustHold "3a.sourceAndLeaveAbortOk" (!gBear1Counter.sourceStillPayable removeXProp) &&
  mustHold "3.replay"
    (replayOk #[gBear1Counter]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gBear2Counters.sourceStillPayable removeXProp) &&
  mustHold "3.replay"
    (replayOk #[gBear2Counters]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (!gBearStolen.sourceStillPayable removeXProp) &&
  mustHold "3.replay"
    (replayOk #[gBearStolen]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gChooseXAfterP1Leave.proposedSpell.isNone) &&
  mustHold "3.replay"
    (replayOk #[gChooseXAfterP1Leave]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gChooseXAfterP1Leave.proposalCheckpoints.isEmpty) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gChooseXAfterP1Leave.pending == .none) &&
  mustHold "3a.sourceAndLeaveAbortOk" ((gChooseXAfterP1Leave.findObject? p1SrcAbObj.id).isNone) &&
  mustHold "3a.sourceAndLeaveAbortOk" (!(gChooseXAfterP1Leave.object! p0Bear.id).status.tapped) &&
  mustHold "3a.sourceAndLeaveAbortOk" (!p1SrcAbCeasedOnP1Leave) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gChooseXAfterP1Leave.log.any (·.contains "the activation is reversed (CR 602.2 / 734.1)")) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gChooseXWithOuterAfterLeave.proposedSpell.isNone) &&
  mustHold "3.replay"
    (replayOk #[gChooseXWithOuterAfterLeave]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gChooseXWithOuterAfterLeave.proposalCheckpoints.isEmpty) &&
  mustHold "3a.sourceAndLeaveAbortOk" ((gChooseXWithOuterAfterLeave.player p0).life == (gBase.player p0).life + 2)

#guard
  -- Deferred rewind (`rewindProposal := true`) still rewinds when `p1` only controlled `p0Bear`
  -- and control returned to `p0` during `p1`'s departure (`Comment 2`):
  let gStolenSrc0 := gBearStolen.change (.pushProposalScope p0 .activatedAbility)
  let (gStolenSrc1, stolenSrcAbObj) :=
    gStolenSrc0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let stolenSrcProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := stolenSrcAbObj.id
    original := stolenSrcAbObj
    originalSnapshot := gStolenSrc1.snapshot stolenSrcAbObj
    kind := .activatedAbility
    sourceId := some p0Bear.id
  }
  let gStolenSrcChooseX :=
    gStolenSrc1.changes #[
      .proposedSpell (some stolenSrcProp),
      .pending (.chooseX p0) ]
  let (gStolenLeaveCore, savedStolen?, rwStolen) :=
    gStolenSrcChooseX.playerLeavesGameCore p1 (deferRestore := true)
  -- Also test `restorePending .none` with `rewindProposal := true` after `p1` left (when `sourceStillPayable` is true again):
  let gStolenDeferred0 :=
    (gBearStolen.concede p1).change (.pushProposalScope p0 .activatedAbility)
  let (gStolenDeferred1, stolenDefAbObj) :=
    gStolenDeferred0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let stolenDefProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := stolenDefAbObj.id
    original := stolenDefAbObj
    originalSnapshot := gStolenDeferred1.snapshot stolenDefAbObj
    kind := .activatedAbility
    sourceId := some p0Bear.id
  }
  let gStolenDeferred2 :=
    gStolenDeferred1.change (.proposedSpell (some stolenDefProp))
  let gStolenDeferredRewound :=
    gStolenDeferred2.stepWorkStep
      (.restorePending .none none (departed := #[p1]) (rewindProposal := true))
  -- Unrelated `restorePending .none` (`rewindProposal := false`) does NOT reverse a legal `{T}` activation
  -- whose `{T}` cost was already paid (`Comment 2`):
  let gTapPaid0 := gBase.change (.pushProposalScope p0 .activatedAbility)
  let (gTapPaid1, tapPaidAbObj) :=
    gTapPaid0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let gTapPaid2 :=
    gTapPaid1.withProposalAction .costAction fun g =>
      g.becomeTapped (g.object! p0Bear.id) (cause := some testCause)
  let tapPaidProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := tapPaidAbObj.id
    original := tapPaidAbObj
    originalSnapshot := gTapPaid2.snapshot tapPaidAbObj
    kind := .activatedAbility
    sourceId := some p0Bear.id
    tapSource := true
  }
  let gTapPaid3 := gTapPaid2.change (.proposedSpell (some tapPaidProp))
  let gTapPaidAfterUnrelatedRestore :=
    gTapPaid3.stepWorkStep
      (.restorePending .none none (departed := #[p1]) (rewindProposal := false))
  mustHold "3a.sourceAndLeaveAbortOk" (gStolenLeaveCore.proposedSpell.isNone) &&
  mustHold "3.replay"
    (replayOk #[gStolenLeaveCore]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gStolenLeaveCore.proposalCheckpoints.isEmpty) &&
  mustHold "3a.sourceAndLeaveAbortOk" (savedStolen?.isNone) &&
  mustHold "3a.sourceAndLeaveAbortOk" (!rwStolen) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gStolenLeaveCore.tasks.isEmpty) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gStolenDeferred2.sourceStillPayable stolenDefProp) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gStolenDeferredRewound.proposedSpell.isNone) &&
  mustHold "3.replay"
    (replayOk #[gStolenDeferredRewound]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gStolenDeferredRewound.proposalCheckpoints.isEmpty) &&
  mustHold "3a.sourceAndLeaveAbortOk" (!gTapPaid3.sourceStillPayable tapPaidProp) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gTapPaidAfterUnrelatedRestore.proposedSpell.isSome) &&
  mustHold "3.replay"
    (replayOk #[gTapPaidAfterUnrelatedRestore]) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gTapPaidAfterUnrelatedRestore.hasProposalScope)

#guard
  let gResCastDeferredRestore :=
    (gResCastWithLeaveOuter.pushTask
      (.work (.restorePending .none none (departed := #[p1]) (rewindProposal := true)))).runUntilIdleOrPrompt 0
  -- Chaining `runPostCastCleanup`'s `.resolveRandom (.orderInto ...)` with an already-saved departure prompt
  -- (`saved? == some (.scry p0 ...)`) keeps both prompts instead of dropping `.orderInto` (`Review #3 Comment 2`):
  let gCasc2 :=
    insertObject
      (insertObject
        (insertObject gBase bear p0 .exile)
        bear p0 .exile)
      bear p0 .exile
  let cascExIds := (gCasc2.objects.filter (fun o => o.zone == .exile && o.owner == p0)).map (·.id)
  let cascCard0 := cascExIds[0]!
  let cascCard1 := cascExIds[1]!
  let cascCard2 := cascExIds[2]!
  let gCascCkpt :=
    gCasc2.changes #[
      .pushContinuationFrame {},
      .postCastCleanup (some (.cascadeBottom p0 cascCard0 #[cascCard1, cascCard2])),
      .pushProposalScope p0 (.spell false) ]
  let (gCascStack0, cascStackId) := gCascCkpt.move cascCard0 .stack (some p0) (cause := some testCause)
  let cascProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := cascStackId
    original := gCascCkpt.object! cascCard0
    originalSnapshot := gCascCkpt.snapshot (gCascCkpt.object! cascCard0)
    kind := .spell
    resolutionCast := true
  }
  let savedScryPrompt : Pending := .scry p0 1
  let gCascWithProp := gCascStack0.change (.proposedSpell (some cascProp))
  let gCascRestored :=
    gCascWithProp.stepWorkStep
      (.restorePending savedScryPrompt none (departed := #[p1]) (rewindProposal := true))
  let cascOpenedOrderInto :=
    match gCascRestored.pending with
    | .resolveRandom (.orderInto ids (.library q) _) =>
      q == p0 && ids.size == 3 && ids.contains cascCard0 && ids.contains cascCard1 && ids.contains cascCard2
    | _ => false
  let gCascAfterOrder :=
    match gCascRestored.supplyOrder #[cascCard0, cascCard1, cascCard2] with
    | .ok g' => g'
    | .error _ => gCascRestored
  mustHold "3a.sourceAndLeaveAbortOk" (gResCastDeferredRestore.proposedSpell.isNone) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gResCastDeferredRestore.proposalCheckpoints.isEmpty) &&
  mustHold "3a.sourceAndLeaveAbortOk" ((gResCastDeferredRestore.player p0).life == (gBase.player p0).life + 5) &&
  mustHold "3a.sourceAndLeaveAbortOk" cascOpenedOrderInto &&
  mustHold "3a.sourceAndLeaveAbortOk" (gCascAfterOrder.pending == savedScryPrompt) &&
  mustHold "3a.sourceAndLeaveAbortOk" rwMulti

#guard
  let gMultiRestored :=
    (gMultiAfter.restoreSavedPostLeave sMulti (departed := depMulti) (rewindProposal := rwMulti)).runUntilIdleOrPrompt 0
  -- 3b. `redirectPendingAfterLeave`:
  -- (i) `.payOrLetCounter`:
  --     - `q == p1` with `p0`'s spell on stack counters `p0`'s spell (unless `controlledBy o p1`);
  --     - `q == p0` when `spellId` left `.stack` clears `.payOrLetCounter` & `TaskFrame.interp`;
  --     - `q == p0` with `spellId == none` and `.unlessPays` whose target left (or controller left)
  --       clears `.payOrLetCounter` & `TaskFrame.interp`.
  let (gBoltStack0, stackBoltId) := gBase.move handBoltId .stack (some p0) (cause := some testCause)
  let gBoltOnStack :=
    gBoltStack0.change (.pushStack {
      objectId := stackBoltId
      controller := p0
      targets := #[Target.player p2]
      targetsAnnounced := true
    })
  let gPayOrCounterP1Leaves :=
    (gBoltOnStack.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp { ctx := { controller := p0 }, queue := #[], stack := #[] }),
      .pending (.resolutionChoice p1 (.chooseBool "may pay {2}" (some (CostSpec.ofGeneric 2))
        (kind := .interp (isUnlessPays := true) (counterSpellId? := some stackBoltId)))) ]).concede p1
  let gPayOrCounterSpellGone :=
    (gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p1 }
        queue := #[]
        stack := #[.unlessPays p0 (Instruction.gainLifeFixed 1)]
      }),
      .pending (.resolutionChoice p0 (.chooseBool "may pay {2}" (some (CostSpec.ofGeneric 2))
        (kind := .interp (isUnlessPays := true) (counterSpellId? := some stackBoltId)))) ]).concede p1
  let gPayOrCounterInsteadIllegal :=
    (gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0, targets := #[Target.permanent p1Hero.id], targetSpec := .creature }
        queue := #[]
        stack := #[.unlessPays p0 (Instruction.tap (.target 0))]
      }),
      .pending (.resolutionChoice p0 (.chooseBool "may pay {2}" (some (CostSpec.ofGeneric 2))
        (kind := .interp (isUnlessPays := true)))) ]).concede p1
  mustHold "3a.sourceAndLeaveAbortOk" (gMultiRestored.proposedSpell.isNone) &&
  mustHold "3a.sourceAndLeaveAbortOk" (gMultiRestored.proposalCheckpoints.isEmpty) &&
  mustHold "3a.sourceAndLeaveAbortOk" ((gMultiRestored.player p0).life == (gBase.player p0).life + 5) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.payOrCounterP1" (gPayOrCounterP1Leaves.pending == .none &&
      (gPayOrCounterP1Leaves.player p0).graveyard.size == 1)) &&
  mustHold "3.replay"
    (replayOk #[gPayOrCounterP1Leaves]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.payOrCounterSpellGone" (gPayOrCounterSpellGone.pending == .none &&
      gPayOrCounterSpellGone.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gPayOrCounterSpellGone]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.payOrCounterInsteadIllegal" (gPayOrCounterInsteadIllegal.pending == .none &&
      gPayOrCounterInsteadIllegal.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gPayOrCounterInsteadIllegal])

#guard
  -- (ii) `.freeCopies`, `.ceaseCopy`, and `.bottomExiledRandom`:
  let (gCopy0, exCopyId1) := gBase.move handBoltId .exile none (isCopy := some true) (cause := some testCause)
  let gCopiesFreeP1Leaves :=
    ((gCopy0.change (.pushContinuationFrame {
      pendingFreeCopies := some (p1, #[exCopyId1], 3, 1)
    })).change (.pending (.resolutionChoice p1 (.castDuringResolution (.freeCopies #[exCopyId1] 3 1))))).concede p1
  let gCopiesFreeUnpayable :=
    ((gCopy0.change (.pushContinuationFrame {
      pendingFreeCopies := some (p0, #[exCopyId1], 0, 0)
    })).change (.pending (.resolutionChoice p0 (.castDuringResolution (.freeCopies #[exCopyId1] 0 0))))).concede p1
  let gMayCastCopyP1Leaves :=
    ((gCopy0.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p1 (.castDuringResolution { eligible := #[exCopyId1], cleanup := .ceaseCopy })))).concede p1
  let gMayCastCopyGone :=
    ((gBase.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.castDuringResolution { eligible := #[handBoltId], cleanup := .ceaseCopy })))).concede p1
  mustHold "3b.redirectCleanupOk" (mustHold "3b.copiesFreeP1" (gCopiesFreeP1Leaves.pending == .none &&
      (gCopiesFreeP1Leaves.findObject? exCopyId1).isNone &&
      gCopiesFreeP1Leaves.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gCopiesFreeP1Leaves]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.copiesFreeUnpayable" (gCopiesFreeUnpayable.pending == .none &&
      (gCopiesFreeUnpayable.findObject? exCopyId1).isNone &&
      gCopiesFreeUnpayable.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gCopiesFreeUnpayable]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.mayCastCopyP1" (gMayCastCopyP1Leaves.pending == .none &&
      (gMayCastCopyP1Leaves.findObject? exCopyId1).isNone &&
      gMayCastCopyP1Leaves.log.any (·.endsWith "ceases to exist"))) &&
  mustHold "3.replay"
    (replayOk #[gMayCastCopyP1Leaves]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.mayCastCopyGone" (gMayCastCopyGone.pending == .none &&
      gMayCastCopyGone.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gMayCastCopyGone])

#guard
  let p0TopLibId := (gBase.player p0).library.back!
  let (gCasc0, exOtherId) := gBase.move p0TopLibId .exile none (cause := some testCause)
  let gCascadeCardGone :=
    ((gCasc0.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p0 (.castDuringResolution {
        eligible := #[handBoltId]
        cleanup := .bottomExiledRandom p0 #[exOtherId, p1Hero.id]
      })))).concede p1
  -- (iii) `.chooseOption (.mode .interp)`, `.chooseObjects` (tap Humans), and `.putFromHand`:
  let gTrigOrP1Leaves :=
    (gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p1, sourceId := some p0Bear.id }
        queue := #[]
        stack := #[.chooseBranch #[Instruction.gainLifeFixed 2] false]
      }),
      .pending (.resolutionChoice p1 (.chooseOption (.mode .interp))) ]).concede p1
  let gTapHumansP1Leaves :=
    ((gBase.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p1 (.chooseObjects {
        candidates := #[]
        prompt := "tap any number of untapped Humans you control"
        policy := .range 0 0 true
        action := .resumeInterp
        liveZone? := some .battlefield
      })))).concede p1
  let gPutArtP1Leaves :=
    ((gBase.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p1 (.chooseObjects {
        candidates := #[]
        prompt := "may put an artifact card from your hand onto the battlefield"
        policy := .range 0 1 true
        action := .putFromHand false true
        liveZone? := some .hand
      })))).concede p1
  mustHold "3b.redirectCleanupOk" (mustHold "3b.cascadeCardGone" (gCascadeCardGone.pending == .none &&
      (gCascadeCardGone.findObject? exOtherId).isNone &&
      (gCascadeCardGone.player p0).library.size == (gCasc0.player p0).library.size + 1 &&
      gCascadeCardGone.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gCascadeCardGone]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.trigOrP1" (gTrigOrP1Leaves.pending == .none && gTrigOrP1Leaves.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gTrigOrP1Leaves]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.tapHumansP1" (gTapHumansP1Leaves.pending == .none && gTapHumansP1Leaves.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gTapHumansP1Leaves]) &&
  mustHold "3b.redirectCleanupOk" (mustHold "3b.putArtP1" (gPutArtP1Leaves.pending == .none && gPutArtP1Leaves.continuations.isEmpty)) &&
  mustHold "3.replay"
    (replayOk #[gPutArtP1Leaves])

end Part6G25


end Phase34Item3EventAlignment

/-! ### Phase 34 Item 4: `stillInGame` guards (`addManaUnits`, `temptWithTheRing`, `createCommandObject`, `.emblemCastSpellDamage`, `.elspethEmblem`, `registerDelayedTrigger`, `setPlayerControl`, `shuffleThen`, `.fblthpSearch`) and Layer 1–6 characteristic queries (`Interpreter`, `Turns`, `SpellResolution`) -/
section Phase34Item4EventAlignment

namespace Part6G26

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def gBase := addPermanent (addPermanent g3 bear p0 p0) bear p2 p2

private def p0Bear := (gBase.permanentsOf p0)[0]!

#guard
  let p1 : PlayerId := ⟨1⟩
  let gLeftP1 := gBase.concede p1
  -- 4a. `g.stillInGame` guards on departed `p1`:
  let gAddManaDead := gLeftP1.addMana p1 (.colored .green) 2
  let gAddManaUnitsDead := gLeftP1.addManaUnits p1 #[{ mana := .colored .red }]
  let gTemptDead := gLeftP1.temptWithTheRing p1
  let gCmdObjDead := gLeftP1.createCommandObject p1 { name := "Dead Emblem", types := #[] }
  let gChandraEmblemDead :=
    gLeftP1.applyAbilityEffect p1 (Effect.emblemCastSpellDamage 2) #[] none
  let gElspethEmblemDead :=
    gLeftP1.applyAbilityEffect p1 elspethSunsChampion.activatedAbilities[2]!.effect #[] none
  let gDelayTrigDead :=
    gLeftP1.registerDelayedTrigger {
      controller := p1
      source := some p0Bear
      kind := .endStepExile p0Bear.id
      cause := testCause
    }
  let gCtrlTargetDead := gLeftP1.setPlayerControl p1 p0
  let gCtrlByDead := gLeftP1.setPlayerControl p0 p1
  -- `shuffleThen` on departed `p1` skips `shuffleLibrary p1` and runs `PostStep.runAfterRandom`
  -- so surviving `p0` gains 3 life without opening `.resolveRandom (.shuffleLibrary p1)`:
  let p0LifeBeforeShufDead := (gLeftP1.player p0).life
  let gShuffleThenDead := gLeftP1.shuffleThen p1 (.gainLife p0 3)
  let gFblthpDead :=
    gLeftP1.applyAbilityEffect p1 fblthpKnowsTheWay.triggeredAbilities[0]!.effect #[] (some p0Bear.id)
  let stillInGameGuardsOk :=
    mustHold "4a.addMana" (gAddManaDead == gLeftP1) &&
    mustHold "4a.addManaUnits" (gAddManaUnitsDead == gLeftP1) &&
    mustHold "4a.tempt" (gTemptDead == gLeftP1) &&
    mustHold "4a.cmdObj" (gCmdObjDead == gLeftP1) &&
    mustHold "4a.chandra" (gChandraEmblemDead.objects == gLeftP1.objects && gChandraEmblemDead.log == gLeftP1.log && gChandraEmblemDead.pending == .none) &&
    mustHold "4a.elspeth" (gElspethEmblemDead.objects == gLeftP1.objects && gElspethEmblemDead.log == gLeftP1.log) &&
    mustHold "4a.delayTrig" (gDelayTrigDead == gLeftP1) &&
    mustHold "4a.ctrlTarget" (gCtrlTargetDead == gLeftP1) &&
    mustHold "4a.ctrlBy" (gCtrlByDead == gLeftP1) &&
    mustHold "4a.shufflePending" (gShuffleThenDead.pending == .none) &&
    mustHold "4a.shuffleLife" ((gShuffleThenDead.player p0).life == p0LifeBeforeShufDead + 3) &&
    mustHold "4a.fblthp" (gFblthpDead.objects == gLeftP1.objects && gFblthpDead.log == gLeftP1.log && gFblthpDead.pending == .none)
  mustHold "4a.stillInGameGuardsOk" stillInGameGuardsOk &&
  mustHold "4.replay"
    (replayOk #[gLeftP1]) &&
  mustHold "4.replay"
    (replayOk #[gShuffleThenDead])

#guard
  -- 4b. Layer 1–6 characteristic queries in `Interpreter`, `Turns`, and `SpellResolution`:
  -- (i) `Interpreter` Fblthp distinct-name search: checks `g.hasSupertype o .basic && g.isLand o`:
  --     Insert a non-land card (`bear`) into `p0`'s library and apply Layer 1 copy effects so
  --     `targetLibId` becomes a basic land (`mountain`) while all other library cards become `bear`;
  --     Fblthp's trigger with `X = 1` finds `targetLibId` and puts it into `p0`'s hand!
  let gFblthpLib := insertObject gBase bear p0 (.library p0)
  let libIds := (gFblthpLib.player p0).library
  let targetLibId := libIds.back!
  let otherLibIds := libIds.pop
  let gFblthp0 :=
    otherLibIds.foldl
      (fun g id => g.createEffect (ContinuousEffectSpec.copy id bear) (cause := some testCause))
      ((gFblthpLib.record (GameEvent.announced gFblthpLib.turnNumber p0Bear.id #[] (some 1) #[])).createEffect
        (ContinuousEffectSpec.copy targetLibId mountain) (cause := some testCause))
  let gFblthp1 :=
    let g := gFblthp0.applyAbilityEffect p0 fblthpKnowsTheWay.triggeredAbilities[0]!.effect #[] (some p0Bear.id)
    match g.pending with
    | .resolutionChoice p (.chooseObjects { candidates := ids, action := .finishSearch .., .. }) =>
      if ids == #[targetLibId] then mustApply g p (.choosePermanents ids)
      else g
    | _ => g
  let fblthpLayeredOk :=
    mustHold "4b.fblthp" ((gFblthp1.followMovedToZone? targetLibId (· == .hand p0)).isSome)
  -- (ii) `Turns.expireEffectsByDuration`: logs `{acc.name o} is no longer a copy of {printed.name}`
  --      using the remaining Layer 1 name (`"Indefinite Clone"`) after the `.untilEndOfTurn` copy expires:
  let cloneIndefDef : CardDef := { bear with name := "Indefinite Clone" }
  let cloneEotDef : CardDef := { bear with name := "EOT Clone" }
  let gExpire0 :=
    (gBase.createEffect (ContinuousEffectSpec.copy p0Bear.id cloneIndefDef) (cause := some testCause)).createEffect
      (ContinuousEffectSpec.copy p0Bear.id cloneEotDef (untilEot := true))
      (cause := some testCause)
  let gExpired := gExpire0.expireEffectsByDuration (fun _ d => d == .untilEndOfTurn) (some testCause)
  let expireLogOk :=
    mustHold "4b.expire"
      (gExpired.log.any (· == "Indefinite Clone is no longer a copy of EOT Clone"))
  -- (iii) `Turns.discardCleanupIds`: logs `g.name card` (`"Cloned Cleanup Card"`) when discarding:
  let p0HandId := (gBase.player p0).hand.back!
  let cloneCleanupDef : CardDef := { bear with name := "Cloned Cleanup Card" }
  let gCleanup0 := gBase.createEffect (ContinuousEffectSpec.copy p0HandId cloneCleanupDef) (cause := some testCause)
  let gCleanedUp := gCleanup0.discardCleanupIds p0 #[p0HandId]
  let cleanupLogOk :=
    mustHold "4b.cleanup"
      (gCleanedUp.log.any (·.endsWith "discards Cloned Cleanup Card (cleanup)"))
  -- (iv) `SpellResolution.resolveTop`: resolves a cloned stack ability whose Layer 1 name is
  --      `"Cloned Trigger Source's ability"`, pausing on `.resolutionChoice p0 (.chooseBool ..)` with `topInterp?.isSome`:
  let pauseTrigAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.gainLife .you) {
      body := Instruction.may .you none (Instruction.drawFixed 1)
    }
  let gTrigStack0 :=
    gBase.putTriggeredAbilityOnStack p0 p0Bear pauseTrigAb "triggers"
      (eventCause := some testCause)
  let stackTrigId := gTrigStack0.stack.back!.objectId
  let cloneAbDef : CardDef := { bear with name := "Cloned Trigger Source's ability" }
  let gTrigCopied :=
    gTrigStack0.createEffect (ContinuousEffectSpec.copy stackTrigId cloneAbDef) (cause := some testCause)
  let gTrigResolving := gTrigCopied.resolveTop
  let resolveTopSrcNameOk :=
    mustHold "4b.resolveTop"
      (gTrigCopied.name (gTrigCopied.object! stackTrigId) == "Cloned Trigger Source's ability" &&
       (match gTrigResolving.pending with | .resolutionChoice q (.chooseBool ..) => q == p0 | _ => false) &&
       gTrigResolving.topInterp?.isSome)
  mustHold "4b.layeredQueriesOk" fblthpLayeredOk &&
  mustHold "4.replay"
    (replayOk #[gFblthp1]) &&
  mustHold "4b.layeredQueriesOk" expireLogOk &&
  mustHold "4.replay"
    (replayOk #[gExpired]) &&
  mustHold "4b.layeredQueriesOk" cleanupLogOk &&
  mustHold "4.replay"
    (replayOk #[gCleanedUp]) &&
  mustHold "4b.layeredQueriesOk" resolveTopSrcNameOk &&
  mustHold "4.replay"
    (replayOk #[gTrigResolving])

end Part6G26


end Phase34Item4EventAlignment

/-! ### Phase 35 Item 1: Preserve pre-proposal resolution tasks below `.proposalScope` across multi-player departures when an earlier non-aborting departure precedes an aborting departure -/
section Phase35Item1EventAlignment

namespace Part6G27

private def p0 : PlayerId := ⟨0⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana", teammate := some p3 })).change
    (.addPlayer { id := p3, name := "Jace", teammate := some p2 })

private def gBase := addPermanent (addPermanent g4 bear p0 p0) bear p3 p3

private def p0Bear := (gBase.permanentsOf p0)[0]!

private def baseLife := (gBase.player p0).life

private def leaveCause : EventCause := .gameRule .playerLeftGame

-- Shared `castAsPartOfResolution` setup with pre-proposal resolution tasks (`+2` and `+3` life)
-- stacked below `.proposalScope`:
private def gResCast0 :=
  gBase.changes #[
    .pushContinuationFrame {},
    .pushTask (.work (.gainLife p0 2 (some testCause))),
    .pushTask (.work (.gainLife p0 3 (some testCause))),
    .pushProposalScope p0 .activatedAbility ]

private def _sharedTuple9 :=
  gResCast0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
private def gResCast1 := _sharedTuple9.1
private def resCastAbObj := _sharedTuple9.2

private def resCastProp : ProposedSpell := {
  caster := p0
  cost := ManaCost.empty
  spellId := resCastAbObj.id
  original := resCastAbObj
  originalSnapshot := gResCast1.snapshot resCastAbObj
  kind := .activatedAbility
  sourceId := some p0Bear.id
  resolutionCast := true
}

#guard
  -- `p3` controls `p0Bear` (so `p2` leaving first does NOT abort `resCastProp`, while `p3` leaving second DOES abort it):
  let gMultiSetup :=
    (gResCast1.createEffect (.control p0Bear.id p3) (cause := some testCause)).changes #[
      .proposedSpell (some resCastProp),
      .pending (.chooseX p0) ]
  -- 1a. `leavePlayersWhoLostCore` across `#[p2, p3]`:
  --     `p2` leaves without aborting, then `p3` leaves and aborts:
  --     both pre-proposal tasks below `.proposalScope` (`+2` and `+3` life) run (`+5` life total)!
  let gLostBoth :=
    (gMultiSetup.record (GameEvent.playerLost gMultiSetup.turnNumber p2 .conceded (cause := some leaveCause))).record
      (GameEvent.playerLost gMultiSetup.turnNumber p3 .conceded (cause := some leaveCause))
  let (gLpwlAfter, sLpwl, depLpwl, rwLpwl) := gLostBoth.leavePlayersWhoLostCore
  let gLpwlRestored :=
    (gLpwlAfter.restoreSavedPostLeave sLpwl (departed := depLpwl) (rewindProposal := rwLpwl)).runUntilIdleOrPrompt 0
  let gLpwlDirect := gLostBoth.leavePlayersWhoLost.runUntilIdleOrPrompt 0
  -- 1b. Team `concede p2` (`stepConcedeTail` across `#[p2, p3]`) across the same `castAsPartOfResolution` setup:
  let gConcedeBoth := gMultiSetup.concede p2
  mustHold "1a.lpwl"
    ((gLpwlRestored.player p2).leftTheGame &&
      (gLpwlRestored.player p3).leftTheGame &&
      gLpwlRestored.proposedSpell.isNone &&
      gLpwlRestored.proposalCheckpoints.isEmpty &&
      (gLpwlRestored.player p0).life == baseLife + 5 &&
      (gLpwlDirect.player p0).life == baseLife + 5) &&
  mustHold "1.replay"
    (replayOk #[gLpwlAfter]) &&
  mustHold "1.replay"
    (replayOk #[gLpwlRestored]) &&
  mustHold "1.replay"
    (replayOk #[gLpwlDirect]) &&
  mustHold "1b.concedeTail"
    ((gConcedeBoth.player p2).leftTheGame &&
      (gConcedeBoth.player p3).leftTheGame &&
      gConcedeBoth.proposedSpell.isNone &&
      gConcedeBoth.proposalCheckpoints.isEmpty &&
      (gConcedeBoth.player p0).life == baseLife + 5) &&
  mustHold "1.replay"
    (replayOk #[gConcedeBoth])

#guard
  -- 1c. Proposal-internal `.completeActivation` pushed ABOVE `.proposalScope` is discarded on rewind,
  --     while all three pre-proposal tasks below `.proposalScope` (`+2`, `+3`, `+4` life) survive (`+9` life total)!
  let gStripBase0 :=
    gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushTask (.work (.gainLife p0 3 (some testCause))),
      .pushTask (.work (.gainLife p0 4 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gStripBase1, stripAbObj) :=
    gStripBase0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let stripProp : ProposedSpell := {
    resCastProp with
    spellId := stripAbObj.id
    original := stripAbObj
    originalSnapshot := gStripBase1.snapshot stripAbObj
  }
  let gStripKeeper0 :=
    ((gStripBase1.createEffect (.control p0Bear.id p3) (cause := some testCause)).changes #[
      .proposedSpell (some stripProp),
      .pending (.chooseX p0),
      .pushTask (.work .completeActivation) ]).record
      (GameEvent.playerLost gStripBase1.turnNumber p3 .conceded (cause := some leaveCause))
  let (gStripAfter, sStrip, depStrip, rwStrip) :=
    gStripKeeper0.leavePlayersWhoLostCore none #[p2] false
  let gStripRestored :=
    (gStripAfter.restoreSavedPostLeave sStrip (departed := depStrip) (rewindProposal := rwStrip)).runUntilIdleOrPrompt 0
  -- 1d. Single pre-proposal task below `.proposalScope` is NOT duplicated across either `#[p3, p2]` or `#[p2, p3]` departure:
  let gNonMoved0 :=
    gBase.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gNonMoved1, nonMovedAbObj) :=
    gNonMoved0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let nonMovedProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := nonMovedAbObj.id
    original := nonMovedAbObj
    originalSnapshot := gNonMoved1.snapshot nonMovedAbObj
    kind := .activatedAbility
    sourceId := some p0Bear.id
  }
  let gNonMoved2 :=
    (gNonMoved1.createEffect (.control p0Bear.id p3) (cause := some testCause)).changes #[
      .proposedSpell (some nonMovedProp),
      .pending (.chooseX p0) ]
  let gNonMovedAbortFirst := gNonMoved2.concede p3
  let gNonMovedNonAbortFirst := gNonMoved2.concede p2
  mustHold "1c.stripKeeperAndMovedCkpt"
    (gStripRestored.proposedSpell.isNone &&
      gStripRestored.proposalCheckpoints.isEmpty &&
      gStripRestored.stack.isEmpty &&
      (gStripRestored.player p0).life == baseLife + 9) &&
  mustHold "1.replay"
    (replayOk #[gStripAfter]) &&
  mustHold "1.replay"
    (replayOk #[gStripRestored]) &&
  mustHold "1d.nonMovedNotDuplicated"
    (gNonMovedAbortFirst.proposedSpell.isNone &&
      (gNonMovedAbortFirst.player p0).life == baseLife + 2 &&
      gNonMovedNonAbortFirst.proposedSpell.isNone &&
      (gNonMovedNonAbortFirst.player p0).life == baseLife + 2) &&
  mustHold "1.replay"
    (replayOk #[gNonMovedAbortFirst]) &&
  mustHold "1.replay"
    (replayOk #[gNonMovedNonAbortFirst])

end Part6G27


end Phase35Item1EventAlignment

/-! ### Phase 35 Item 2: Preserve live non-proposal `savedPausedBatch?` across `Leaving.playerLeavesGameCore` when `shouldRewindProposal` is true -/
section Phase35Item2EventAlignment

namespace Part6G28

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def b0EtbDef : CardDef := {
  bear with
  name := "P35i2 Returned Bear"
  triggeredAbilities := #[.onEnterDraw 1]
}

private def b1RetDef : CardDef := { bear with name := "P35i2 Trailing Bear" }

private def b3DualAsEnters : CardDef := {
  bear with
  name := "P35i2 Dual Choice Bear"
  staticAbilities := #[.asEntersChooseCreatureType, .asEntersChooseOddEven]
}

private def oringDef : CardDef := { name := "P35i2 O-Ring", types := #[.enchantment] }

private def gSetup0 :=
  insertObject
    (insertObject
      (insertObject
        (addPermanent (addPermanent g4 oringDef p2 p2) bear p3 p3)
        b0EtbDef p0 .exile)
      b3DualAsEnters p3 .exile)
    b1RetDef p1 .exile

private def oringId := (gSetup0.permanentsOf p2).find? (·.name == oringDef.name) |>.get!.id

private def p3PropSrc := (gSetup0.permanentsOf p3).find? (·.name == bear.name) |>.get!

private def b0ExId := (gSetup0.objects.find? (·.name == b0EtbDef.name)).get!.id

private def b3ExId := (gSetup0.objects.find? (·.name == b3DualAsEnters.name)).get!.id

private def b1ExId := (gSetup0.objects.find? (·.name == b1RetDef.name)).get!.id

private def gLinkedP3 := gSetup0.changeObject oringId (.linkedExile #[b0ExId, b3ExId, b1ExId])

-- 2a. Non-proposal `origBid` paused by `p2`'s departure (`p2Oring` returning `#[b0ExId, b3ExId, b1ExId]`
--     and pausing on `.chooseReplacement p3` with `.closeBatch origBid` queued) while `p0` has an active
--     proposal whose source (`p3PropSrc`) is owned by `p3`:
--     - `playerLeavesGameCore p3 (deferRestore := true)` retains `origBid` in `g.currentBatch`
--       and defers `rewindAbortedProposalOnLeave` (`rw == true`);
--     - `restoreSavedPostLeave` and `concede p3` finish returning `b1ExId`, close `origBid`
--       (queuing/stacking `P35i2 Returned Bear`'s `.onEnterDraw 1` trigger), clear `g.currentBatch`,
--       dismiss `p0`'s stale `.chooseX` prompt, and rewind `p0`'s proposal!
private def gCkptP3 := gLinkedP3.change (.pushProposalScope p0 .activatedAbility)

private def _sharedTuple18 :=
  gCkptP3.putStackAbility p3PropSrc p0 (abilityEffect := some (Effect.gainLife 1))
private def gPropStackP3 := _sharedTuple18.1
private def abObjP3 := _sharedTuple18.2

private def propOnP3 : ProposedSpell := {
  caster := p0
  cost := ManaCost.empty
  spellId := abObjP3.id
  original := abObjP3
  originalSnapshot := gPropStackP3.snapshot abObjP3
  kind := .activatedAbility
  sourceId := some p3PropSrc.id
}

private def gPropActiveP3 :=
  gPropStackP3.changes #[.proposedSpell (some propOnP3), .pending (.chooseX p0)]

private def gPausedP3 := gPropActiveP3.concede p2

private def etbTriggered (g : Game) : Bool :=
  (g.permanentsOf p0).any (·.name == b0EtbDef.name) &&
    (g.permanentsOf p1).any (·.name == b1RetDef.name) &&
    (g.waitingTriggers.any (fun wt => wt.source.name == b0EtbDef.name) ||
      g.stack.any (fun se => (g.findObject? se.objectId).any (fun o => (g.name o).contains b0EtbDef.name)))

#guard
  let origBidP3? := gPausedP3.currentBatch.map Prod.fst
  let (gCoreP3, savedCoreP3?, rwCoreP3) :=
    gPausedP3.playerLeavesGameCore p3 (deferRestore := true)
  let gRestoredCoreP3 :=
    (gCoreP3.restoreSavedPostLeave savedCoreP3? (departed := #[p3]) (rewindProposal := rwCoreP3)).runUntilIdleOrPrompt 0
  mustHold "2a.coreRetainsBatchAndDefersRewind"
    (origBidP3?.isSome &&
      gCoreP3.currentBatch.map Prod.fst == origBidP3? &&
      rwCoreP3 &&
      gCoreP3.proposedSpell.isSome) &&
  mustHold "2.replay"
    (replayOk #[gPausedP3]) &&
  mustHold "2.replay"
    (replayOk #[gCoreP3]) &&
  mustHold "2a.restoredClosesBatchAndRewinds"
    (gRestoredCoreP3.currentBatch.isNone &&
      gRestoredCoreP3.pending == .none &&
      gRestoredCoreP3.proposedSpell.isNone &&
      gRestoredCoreP3.proposalCheckpoints.isEmpty &&
      etbTriggered gRestoredCoreP3) &&
  mustHold "2.replay"
    (replayOk #[gRestoredCoreP3])

#guard
  let gConcedeP3 := gPausedP3.concede p3
  mustHold "2a.concedeClosesBatchAndRewinds"
    (gConcedeP3.currentBatch.isNone &&
      gConcedeP3.pending == .none &&
      gConcedeP3.proposedSpell.isNone &&
      gConcedeP3.proposalCheckpoints.isEmpty &&
      etbTriggered gConcedeP3) &&
  mustHold "2.replay"
    (replayOk #[gConcedeP3])

#guard
  let p0DualAsEnters : CardDef := {
    bear with
    name := "P35i2 P0 Dual Choice Bear"
    staticAbilities := #[.asEntersChooseCreatureType, .asEntersChooseOddEven]
  }
  -- 2b. Non-proposal `origBid` paused by `p2`'s departure on `.chooseReplacement p0` (living chooser `p0`)
  --     while `p3` concedes and aborts `p0`'s proposal: `p3` leaving retains `origBid` AND keeps
  --     `.chooseReplacement p0` open; when `p0` finishes choosing replacement options (`"Bear"` + `odd`),
  --     `origBid` closes with `p0DualAsEnters` on the battlefield and `p0`'s proposal is rewound!
  let gSetupP0 :=
    insertObject (addPermanent (addPermanent g4 oringDef p2 p2) bear p3 p3) p0DualAsEnters p0 .exile
  let oringIdP0 := (gSetupP0.permanentsOf p2).find? (·.name == oringDef.name) |>.get!.id
  let p3PropSrcP0 := (gSetupP0.permanentsOf p3).find? (·.name == bear.name) |>.get!
  let p0ExId := (gSetupP0.objects.find? (·.name == p0DualAsEnters.name)).get!.id
  let gLinkedP0 := gSetupP0.changeObject oringIdP0 (.linkedExile #[p0ExId])
  let gCkptP0 := gLinkedP0.change (.pushProposalScope p0 .activatedAbility)
  let (gPropStackP0, abObjP0) :=
    gCkptP0.putStackAbility p3PropSrcP0 p0 (abilityEffect := some (Effect.gainLife 1))
  let propOnP0 : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := abObjP0.id
    original := abObjP0
    originalSnapshot := gPropStackP0.snapshot abObjP0
    kind := .activatedAbility
    sourceId := some p3PropSrcP0.id
  }
  let gPausedP0 :=
    (gPropStackP0.changes #[.proposedSpell (some propOnP0), .pending (.chooseX p0)]).concede p2
  let origBidP0? := gPausedP0.currentBatch.map Prod.fst
  let gAfterP3LeaveOnP0Prompt := gPausedP0.concede p3
  let gAfterP0Type := mustApply gAfterP3LeaveOnP0Prompt p0 (.chooseName "Bear")
  let gAfterP0Done := mustApply gAfterP0Type p0 (.chooseMode 1)
  -- 2c. Checkpoint-only `ckpt.currentBatch` without any queued `.closeBatch` is NOT passed to
  --     `restorePausedBatch` (which would close it via `finishOpenBatchAndLinkedExile`), so
  --     `reverseToProposalCheckpoint?` restores `ckpt.currentBatch` intact:
  let ckptOnlyBid : BatchId := ⟨gSetup0.nextBatchId⟩
  let gCkptBatch0 :=
    (gSetup0.change (.pauseBatch ckptOnlyBid (some testCause) (some gSetup0.events.size) none)).change
      (.pushProposalScope p0 .activatedAbility)
  let (gCkptBatch1, abCkptBatch) :=
    gCkptBatch0.putStackAbility p3PropSrc p0 (abilityEffect := some (Effect.gainLife 1))
  let propCkptBatch : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := abCkptBatch.id
    original := abCkptBatch
    originalSnapshot := gCkptBatch1.snapshot abCkptBatch
    kind := .activatedAbility
    sourceId := some p3PropSrc.id
  }
  let gCkptBatch2 :=
    gCkptBatch1.changes #[.proposedSpell (some propCkptBatch), .pending (.chooseX p0)]
  let gAfterCkptOnlyLeave := gCkptBatch2.playerLeavesGame p3
  mustHold "2b.livingChooserKeepsPromptThenRewinds"
    (origBidP0?.isSome &&
      gAfterP3LeaveOnP0Prompt.currentBatch.map Prod.fst == origBidP0? &&
      gAfterP3LeaveOnP0Prompt.proposedSpell.isSome &&
      gAfterP0Done.currentBatch.isNone &&
      gAfterP0Done.proposedSpell.isNone &&
      gAfterP0Done.proposalCheckpoints.isEmpty &&
      gAfterP0Done.pending == .none &&
      (gAfterP0Done.permanentsOf p0).any (fun o =>
        o.name == p0DualAsEnters.name &&
        o.status.chosenOdd == some true &&
        o.status.chosenCreatureType.isSome)) &&
  mustHold "2.replay"
    (replayOk #[gPausedP0]) &&
  mustHold "2.replay"
    (replayOk #[gAfterP3LeaveOnP0Prompt]) &&
  mustHold "2.replay"
    (replayOk #[gAfterP0Type]) &&
  mustHold "2.replay"
    (replayOk #[gAfterP0Done]) &&
  mustHold "2c.ckptOnlyBatchPreserved"
    (gAfterCkptOnlyLeave.proposedSpell.isNone &&
      gAfterCkptOnlyLeave.proposalCheckpoints.isEmpty &&
      gAfterCkptOnlyLeave.currentBatch.map Prod.fst == some ckptOnlyBid) &&
  mustHold "2.replay"
    (replayOk #[gAfterCkptOnlyLeave])

end Part6G28


end Phase35Item2EventAlignment

/-! ### Phase 35 Item 3: Thread `savedPending`, `departed`, and `rewindProposal` with `deferRestore` across `Concede.runConcedeTail` and `StateBasedActions.runSbaFixpointCore` -/
section Phase35Item3EventAlignment

private def hasSbaFixpointTask (g : Game) : Bool :=
  g.tasks.any fun
    | .sbaFixpoint _ => true
    | _ => false

private def countConcedeTailTasks (g : Game) : Nat :=
  g.tasks.foldl (fun acc f =>
    match f with
    | .driver (.concedeTail _) => acc + 1
    | _ => acc) 0

namespace Part6G29

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def p3 : PlayerId := ⟨3⟩

private def g4 :=
  (miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })).change
    (.addPlayer { id := p3, name := "Jace" })

private def baseLife := (g4.player p0).life

#guard
  -- 3a(i). `runConcedeTail` SBA pass pauses on `.chooseLegend` (both direct with outer task
  --        AND end-to-end `concede p1` with `savedPending` from `midResolutionOrBatch == false`):
  --        chains a SINGLE `.driver (.concedeTail ...)` carrying `savedPending`, `departed`, `rewindProposal`
  --        (with NO `.sbaFixpoint`), restores `savedPending` when `keepLegend` resolves,
  --        and runs the outer task once (`+3` life) when `savedPending` completes!
  let legDef : CardDef := { bear with name := "P35i3 Legend", supertypes := #[.legendary] }
  let gLeg0 := addPermanent (addPermanent g4 legDef p0 p0) legDef p0 p0
  let legIds := (gLeg0.permanentsOf p0).filter (·.name == legDef.name) |>.map (·.id)
  let gLegDirect :=
    (gLeg0.logLookAtTop p0 1 (looked := gLeg0.scryLookedIds p0 1)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 3 (some testCause))) ]
  let gLegDirectPaused :=
    gLegDirect.runConcedeTail {
      savedPriority := some p0
      savedPending := some (.scry p0 1)
      departed := #[p1]
    }
  let gLegDirectResolved := mustApply gLegDirectPaused p0 (.keepLegend legIds[0]!)
  let gLegDirectAfterScry :=
    mustApply gLegDirectResolved p0 (.scry (gLegDirectResolved.scryLookedIds p0 1) #[])
  let gLegE2e0 :=
    (gLeg0.changeControl (gLeg0.object! legIds[1]!) p1 (untilEot := true) (cause := some testCause)).change
      (.pushProposalScope p0 .activatedAbility)
  let (gLegE2e1, legAbObj) :=
    gLegE2e0.putStackAbility (gLegE2e0.object! legIds[0]!) p0 (abilityEffect := some (Effect.gainLife 1))
  let legProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := legAbObj.id, original := legAbObj
    originalSnapshot := gLegE2e1.snapshot legAbObj, kind := .activatedAbility
    sourceId := some legIds[0]!
  }
  let gLegE2e2 := gLegE2e1.changes #[.proposedSpell (some legProp), .pending (.chooseX p0)]
  let gLegE2ePaused := gLegE2e2.concede p1
  let gLegE2eResolved := mustApply gLegE2ePaused p0 (.keepLegend legIds[0]!)
  let legPausedContOk :=
    gLegDirectPaused.legendChoicePending? &&
    !hasSbaFixpointTask gLegDirectPaused &&
    countConcedeTailTasks gLegDirectPaused == 1 &&
    gLegE2ePaused.legendChoicePending? &&
    !hasSbaFixpointTask gLegE2ePaused &&
    countConcedeTailTasks gLegE2ePaused == 1
  mustHold "3a.legendPause" legPausedContOk &&
  mustHold "3.replay"
    (replayOk #[gLegDirectPaused]) &&
  mustHold "3.replay"
    (replayOk #[gLegE2ePaused]) &&
  mustHold "3a.legendResolved"
    (gLegDirectResolved.pending == .scry p0 1 &&
      (gLegDirectAfterScry.player p0).life == baseLife + 3 &&
      gLegE2eResolved.pending == .chooseX p0 &&
      gLegE2eResolved.proposedSpell.isSome) &&
  mustHold "3.replay"
    (replayOk #[gLegDirectResolved]) &&
  mustHold "3.replay"
    (replayOk #[gLegDirectAfterScry]) &&
  mustHold "3.replay"
    (replayOk #[gLegE2eResolved])

#guard
  -- 3a(ii). `runConcedeTail` SBA pass pauses on `.chooseReplacement` (0/0 creature dying with two
  --         replacement choices on `p0` while `savedPending = some (.scry p0 1)` and outer task queued):
  let zeroDef : CardDef := { bear with name := "P35i3 Zero", power := some (.fixed 0), toughness := some (.fixed 0) }
  let leyA3 : CardDef := { name := "P35i3 LeyA", types := #[.enchantment] }
  let leyB3 : CardDef := { name := "P35i3 LeyB", types := #[.enchantment] }
  let gSbaRepl0 :=
    addPermanent (addPermanent (addPermanent g4 zeroDef p0 p0) leyA3 p0 p0) leyB3 p0 p0
  let zeroId := (gSbaRepl0.permanentsOf p0).find? (·.name == zeroDef.name) |>.get!.id
  let leyA3Id := (gSbaRepl0.permanentsOf p0).find? (·.name == leyA3.name) |>.get!.id
  let leyB3Id := (gSbaRepl0.permanentsOf p0).find? (·.name == leyB3.name) |>.get!.id
  let rid3A : ReplacementId := { kind := .exileOppDeath, object := some leyA3Id }
  let rid3B : ReplacementId := { kind := .exileOppDeath, object := some leyB3Id }
  let gSbaRepl1 :=
    (((gSbaRepl0.logLookAtTop p0 1 (looked := gSbaRepl0.scryLookedIds p0 1)).createEffect
      (.replacement { id := rid3A, source := some leyA3Id, controller := some p0, affectedPlayer := p0,
                      kind := .exileInsteadOfGraveyard (some zeroId) false })
      (cause := some testCause)).createEffect
      (.replacement { id := rid3B, source := some leyB3Id, controller := some p0, affectedPlayer := p0,
                      kind := .exileInsteadOfGraveyard (some zeroId) false })
      (cause := some testCause)).changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 3 (some testCause))) ]
  let gSbaReplPaused :=
    gSbaRepl1.runConcedeTail {
      savedPriority := some p0
      savedPending := some (.scry p0 1)
      departed := #[p1]
    }
  let sbaReplPausedOk :=
    (match gSbaReplPaused.pending with
     | .chooseReplacement q cs => q == p0 && cs == #[rid3A, rid3B]
     | _ => false) &&
    !hasSbaFixpointTask gSbaReplPaused &&
    countConcedeTailTasks gSbaReplPaused == 1
  let gSbaReplResolved := mustApply gSbaReplPaused p0 (.chooseReplacement rid3A)
  let gSbaReplAfterScry :=
    mustApply gSbaReplResolved p0 (.scry (gSbaReplResolved.scryLookedIds p0 1) #[])
  mustHold "3a.sbaReplPause" sbaReplPausedOk &&
  mustHold "3.replay"
    (replayOk #[gSbaReplPaused]) &&
  mustHold "3a.sbaReplResolved"
    (gSbaReplResolved.pending == .scry p0 1 &&
      (gSbaReplAfterScry.player p0).life == baseLife + 3) &&
  mustHold "3.replay"
    (replayOk #[gSbaReplResolved]) &&
  mustHold "3.replay"
    (replayOk #[gSbaReplAfterScry])

#guard
  -- 3b. Secondary loser `p2` loses during `runConcedeTail`'s SBA pass (`p2` is at 0 life):
  --     (i) Direct `runConcedeTail` with `castAsPartOfResolution` (`+2` and `+3` life below `.proposalScope`,
  --         `departed = #[p1]`): `runSbaFixpointCore (deferRestore := true)` threads `departed` into
  --         `leavePlayersWhoLostCore` without premature `restoreSavedPostLeave`, and `runConcedeTail`
  --         drains both `+2` and `+3` life (`baseLife + 5`)!
  --     (ii) End-to-end `concede p1` from `midResolutionOrBatch == false` while `p0` is at `.chooseX p0`
  --          on `secBear` (controlled by `p2` at 0 life): `p1` leaves with `saved? = some (.chooseX p0)`,
  --          `runConcedeTail` runs SBAs, `p2` loses and aborts `p0`'s proposal, clearing `saved?`
  --          and rewinding `proposedSpell` / `proposalCheckpoints` cleanly!
  let gSec0 := addPermanent g4 bear p0 p0
  let secBear := (gSec0.permanentsOf p0)[0]!
  let gSec1 :=
    gSec0.changes #[
      .pushContinuationFrame {},
      .pushTask (.work (.gainLife p0 2 (some testCause))),
      .pushTask (.work (.gainLife p0 3 (some testCause))),
      .pushProposalScope p0 .activatedAbility ]
  let (gSec2, secAbObj) :=
    gSec1.putStackAbility secBear p0 (abilityEffect := some (Effect.gainLife 1))
  let secProp : ProposedSpell := {
    caster := p0
    cost := ManaCost.empty
    spellId := secAbObj.id
    original := secAbObj
    originalSnapshot := gSec2.snapshot secAbObj
    kind := .activatedAbility
    sourceId := some secBear.id
    resolutionCast := true
  }
  let gSec3 :=
    ((gSec2.createEffect (.control secBear.id p2) (cause := some testCause)).loseLife p2 20
      (cause := some testCause)).change (.proposedSpell (some secProp))
  let gSecFcp :=
    gSec3.runConcedeTail {
      savedPriority := some p0
      savedPending := some (.chooseX p0)
      departed := #[p1]
    }
  let gSecE2e0 :=
    ((gSec0.createEffect (.control secBear.id p2) (cause := some testCause)).loseLife p2 20
      (cause := some testCause)).change (.pushProposalScope p0 .activatedAbility)
  let (gSecE2e1, secE2eAbObj) :=
    gSecE2e0.putStackAbility secBear p0 (abilityEffect := some (Effect.gainLife 1))
  let secE2eProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := secE2eAbObj.id, original := secE2eAbObj
    originalSnapshot := gSecE2e1.snapshot secE2eAbObj, kind := .activatedAbility
    sourceId := some secBear.id
  }
  let gSecE2e2 := gSecE2e1.changes #[.proposedSpell (some secE2eProp), .pending (.chooseX p0)]
  let gSecAfterConcedeP1 := gSecE2e2.concede p1
  mustHold "3b.secondaryLoserThreadsAndRewinds"
    ((gSecFcp.player p2).leftTheGame &&
      gSecFcp.proposedSpell.isNone &&
      gSecFcp.proposalCheckpoints.isEmpty &&
      (gSecFcp.player p0).life == baseLife + 5 &&
      (gSecAfterConcedeP1.player p1).leftTheGame &&
      (gSecAfterConcedeP1.player p2).leftTheGame &&
      gSecAfterConcedeP1.proposedSpell.isNone &&
      gSecAfterConcedeP1.proposalCheckpoints.isEmpty &&
      gSecAfterConcedeP1.pending == .none) &&
  mustHold "3.replay"
    (replayOk #[gSecFcp]) &&
  mustHold "3.replay"
    (replayOk #[gSecAfterConcedeP1])

end Part6G29


end Phase35Item3EventAlignment

/-! ### Phase 35 Item 4: Complete `Choices.sourceStillPayable`, `Leaving.isProposalAbortedByLeave` indirect control-loss detection, `Decisions.proposalCostPromptStillPayable`, and `Continuations.stepPostStep` `.resumeChooseModeAfterLeave` / `.resumeChooseTargetsAfterLeave` source-payability checks -/
section Phase35Item4EventAlignment

namespace Part6G30

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 := miniAfterDraw.change (.addPlayer { id := p2, name := "Liliana" })

private def auraDef : CardDef := { name := "P35i4 Mind Lease", types := #[.enchantment] }

private def vehicleDef : CardDef := {
  name := "P35i4 Skiff", types := #[.artifact], subtypes := #[.vehicle]
  power := some (.fixed 4), toughness := some (.fixed 4)
}

private def pwDef : CardDef := {
  name := "P35i4 Walker", types := #[.planeswalker], loyalty := some 3
}

private def blackMv15 : CardDef := {
  name := "P35i4 Fifteen Black"
  manaCost := { symbols := Array.replicate 15 (.colored .black) }
  types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2)
}

private def gBase0 :=
  insertObject
    (insertObject
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent
              (addPermanent g3 bear p0 p0)
              bear p2 p2)
            auraDef p1 p1)
          vehicleDef p0 p0)
        pwDef p0 p0)
      blackMv15 p0 (.graveyard p0))
    bear p0 (.hand p0)

private def pwInitId := (gBase0.permanentsOf p0).find? (·.name == pwDef.name) |>.get!.id

private def gBase := gBase0.recordPutCounters pwInitId .loyalty 3 (some p0) (cause := some testCause)

private def p0Bear := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!

-- 4a. `Choices.sourceStillPayable`: `removeStoryCounter` and `removeIndestructibleCounter`:
private def _sharedTuple16 := gBase.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
private def gAb0 := _sharedTuple16.1
private def ab0 := _sharedTuple16.2

private def storyAb : ActivatedAbility := { cost := CostSpec.ofItems #[.removeCounters (.exact 1) (some .story) .self], effect := Effect.gainLife 1 }

private def storyProp : ProposedSpell := {
  caster := p0, cost := ManaCost.empty, spellId := ab0.id, original := ab0
  originalSnapshot := gAb0.snapshot ab0, kind := .activatedAbility
  sourceId := some p0Bear.id, activation := some storyAb
}

private def morphDef : CardDef := { creature "P35i4 Morph" ManaCost.empty #[.human] 3 3 with keywords := #[.morph CostSpec.empty] }

private def gMorphAdded := addPermanent gBase morphDef p0 p0

private def gMorph0 := setFaceDown gMorphAdded
  (gMorphAdded.permanentsOf p0 |>.find? (·.name == morphDef.name) |>.get!.id) true

private def morphObj := (gMorph0.permanentsOf p0).find? (·.status.faceDown) |>.get!

private def morphProp : ProposedSpell := {
  caster := p0, cost := ManaCost.empty, spellId := morphObj.id, sourceId := some morphObj.id
  original := morphObj, originalSnapshot := gMorph0.snapshot morphObj
  kind := .turnFaceUp, needsDiscardCard := true
}

#guard
  let indestAb : ActivatedAbility := { cost := CostSpec.ofItems #[.removeCounters (.exact 1) (some .indestructible) .self], effect := Effect.gainLife 1 }
  let indestProp : ProposedSpell := { storyProp with activation := some indestAb }
  let gWithStory := gAb0.recordPutCounters p0Bear.id .story 1 (some p0) (cause := some testCause)
  let gStoryStolen := gWithStory.createEffect (.control p0Bear.id p2) (cause := some testCause)
  let gWithIndest := gAb0.recordPutCounters p0Bear.id .indestructible 1 (some p0) (cause := some testCause)
  let gIndestStolen := gWithIndest.createEffect (.control p0Bear.id p2) (cause := some testCause)
  let sourceCountersPayableOk :=
    !gAb0.sourceStillPayable storyProp &&
    gWithStory.sourceStillPayable storyProp &&
    !gStoryStolen.sourceStillPayable storyProp &&
    !gAb0.sourceStillPayable indestProp &&
    gWithIndest.sourceStillPayable indestProp &&
    !gIndestStolen.sourceStillPayable indestProp
  mustHold "4a.sourceCountersPayable" sourceCountersPayableOk &&
  mustHold "4.replay"
    (replayOk #[gWithStory]) &&
  mustHold "4.replay"
    (replayOk #[gStoryStolen]) &&
  mustHold "4.replay"
    (replayOk #[gWithIndest]) &&
  mustHold "4.replay"
    (replayOk #[gIndestStolen])

#guard
  let p2Bear := (gBase.permanentsOf p2).find? (·.name == bear.name) |>.get!
  let p1Aura := (gBase.permanentsOf p1).find? (·.name == auraDef.name) |>.get!
  -- 4b. `Leaving.isProposalAbortedByLeave` indirect Layer 2 control-loss detection:
  --     (i) `p1`'s `p1Aura` (`.whileSourceOnBattlefield p1Aura.id`) grants `p0` control of `p2Bear`;
  --         `p0` proposes an `{X}` ability of `p2Bear` at `.chooseX p0`; when `p1` concedes OR leaves,
  --         `p0` loses control of `p2Bear` and `p0`'s proposal immediately aborts and rewinds!
  let mkIndirectGame (dur : EffectDuration) : Game :=
    let g0 :=
      (gBase.createEffect (.layered (.objects #[p2Bear.id]) (.control p0) dur)
        (cause := some testCause)).change (.pushProposalScope p0 .activatedAbility)
    let (g1, abObj) := g0.putStackAbility p2Bear p0 (abilityEffect := some (Effect.gainLife 1))
    let prop : ProposedSpell := {
      caster := p0, cost := ManaCost.empty, spellId := abObj.id, original := abObj
      originalSnapshot := g1.snapshot abObj, kind := .activatedAbility, sourceId := some p2Bear.id
    }
    g1.changes #[.proposedSpell (some prop), .pending (.chooseX p0)]
  let gIndWhileBf := mkIndirectGame (.whileSourceOnBattlefield p1Aura.id)
  let gIndUntilLeaves := mkIndirectGame (.untilSourceLeaves p1Aura.id)
  let gIndWhileInZone := mkIndirectGame (.whileInZone p1Aura.id .battlefield)
  let gIndWhileCnt :=
    (gBase.recordPutCounters p1Aura.id .charge 1 (some p1) (cause := some testCause)) |> fun gC =>
      let g0 :=
        (gC.createEffect (.layered (.objects #[p2Bear.id]) (.control p0) (.whileSourceHasCounter p1Aura.id .charge))
          (cause := some testCause)).change (.pushProposalScope p0 .activatedAbility)
      let (g1, abObj) := g0.putStackAbility p2Bear p0 (abilityEffect := some (Effect.gainLife 1))
      let prop : ProposedSpell := {
        caster := p0, cost := ManaCost.empty, spellId := abObj.id, original := abObj
        originalSnapshot := g1.snapshot abObj, kind := .activatedAbility, sourceId := some p2Bear.id
      }
      g1.changes #[.proposedSpell (some prop), .pending (.activateManaAbilities p0)]
  let gIndConceded := gIndWhileBf.concede p1
  let gIndLeftDirect := gIndWhileBf.playerLeavesGame p1
  let gIndCntConceded := gIndWhileCnt.concede p1
  --     (ii) CR 613.8 dependency via `.creaturesControlledBy p1`: `p1` controls `p2Bear` and `p0` has
  --          `.layered (.creaturesControlledBy p1) (.control p0) .indefinite`; when `p1` concedes,
  --          `p1`'s control effect ends, `.creaturesControlledBy p1` stops matching `p2Bear`, and `p0`'s
  --          proposal aborts and rewinds!
  let gDep0 :=
    ((gBase.createEffect (.control p2Bear.id p1) (cause := some testCause)).createEffect
      (.layered (.creaturesControlledBy p1) (.control p0) .indefinite)
      (cause := some testCause)).change (.pushProposalScope p0 .activatedAbility)
  let (gDep1, depAbObj) := gDep0.putStackAbility p2Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let depProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := depAbObj.id, original := depAbObj
    originalSnapshot := gDep1.snapshot depAbObj, kind := .activatedAbility, sourceId := some p2Bear.id
  }
  let gDep2 := gDep1.changes #[.proposedSpell (some depProp), .pending (.activateManaAbilities p0)]
  let gDepConceded := gDep2.concede p1
  --     (iii) Negative check: `p0Bear` (owned by `p0`) was stolen by `p1` and reclaimed by `p0` via `p1Aura`;
  --           when `p1` concedes, `p0` STILL controls `p0Bear`, so `p0`'s proposal is NOT aborted!
  let gReclaimed0 :=
    ((gBase.createEffect (.control p0Bear.id p1) (cause := some testCause)).createEffect
      (.layered (.objects #[p0Bear.id]) (.control p0) (.whileSourceOnBattlefield p1Aura.id))
      (cause := some testCause)).change (.pushProposalScope p0 .activatedAbility)
  let (gReclaimed1, recAbObj) := gReclaimed0.putStackAbility p0Bear p0 (abilityEffect := some (Effect.gainLife 1))
  let recProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := recAbObj.id, original := recAbObj
    originalSnapshot := gReclaimed1.snapshot recAbObj, kind := .activatedAbility, sourceId := some p0Bear.id
  }
  let gReclaimed2 := gReclaimed1.changes #[.proposedSpell (some recProp), .pending (.chooseX p0)]
  let gReclaimedAfterP1 := gReclaimed2.concede p1
  let indirectAbortOk :=
    gIndWhileBf.isProposalAbortedByLeave p1 &&
    gIndUntilLeaves.isProposalAbortedByLeave p1 &&
    gIndWhileInZone.isProposalAbortedByLeave p1 &&
    gIndWhileCnt.isProposalAbortedByLeave p1 &&
    gIndConceded.proposedSpell.isNone &&
    gIndConceded.proposalCheckpoints.isEmpty &&
    gIndConceded.pending == .none &&
    gIndLeftDirect.proposedSpell.isNone &&
    gIndLeftDirect.proposalCheckpoints.isEmpty &&
    gIndCntConceded.proposedSpell.isNone &&
    gDep2.isProposalAbortedByLeave p1 &&
    gDepConceded.proposedSpell.isNone &&
    gDepConceded.proposalCheckpoints.isEmpty &&
    !gReclaimed2.isProposalAbortedByLeave p1 &&
    gReclaimedAfterP1.proposedSpell.isSome &&
    gReclaimedAfterP1.pending == .chooseX p0
  mustHold "4b.indirectAbort" indirectAbortOk &&
  mustHold "4.replay"
    (replayOk #[gIndConceded]) &&
  mustHold "4.replay"
    (replayOk #[gIndLeftDirect]) &&
  mustHold "4.replay"
    (replayOk #[gIndCntConceded]) &&
  mustHold "4.replay"
    (replayOk #[gDepConceded]) &&
  mustHold "4.replay"
    (replayOk #[gReclaimedAfterP1])

#guard
  let p0Veh := (gBase.permanentsOf p0).find? (·.name == vehicleDef.name) |>.get!
  let p0Pw := (gBase.permanentsOf p0).find? (·.name == pwDef.name) |>.get!
  -- 4c. `Decisions.proposalCostPromptStillPayable`:
  --     - `.costPicks`, `.crew`, `.zemoBoastExile` require `g.sourceStillPayable prop`;
  --     - `prop.kind == .turnFaceUp` requires `g.sourceStillPayable prop` (`faceDown` & controlled by `caster`);
  --     - `.sacrificePermanent` on `.activatedAbility` allows an already-tapped non-loyalty source,
  --       while checking loyalty payability (`controlledBy`, `!loyaltyActivatedThisTurn`, counter count / `minusX`).
  let gCostPicksOk := gAb0.change (.proposedSpell (some { storyProp with activation := none, tapSource := true }))
  let gCostPicksTapped := gCostPicksOk.becomeTapped (gCostPicksOk.object! p0Bear.id) (cause := some testCause)
  let costPicksPrompt : Pending := .resolutionChoice p0 (.payProposalCost p0Bear.id (.costPicks #[.discardACard] false))
  let (gCrew0, crewAbObj) := gBase.putStackAbility p0Veh p0 (abilityEffect := some (Effect.gainLife 1))
  let crewProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := crewAbObj.id, original := crewAbObj
    originalSnapshot := gCrew0.snapshot crewAbObj, kind := .activatedAbility, sourceId := some p0Veh.id
  }
  let gCrewOk := gCrew0.change (.proposedSpell (some crewProp))
  let gCrewStolen := gCrewOk.createEffect (.control p0Veh.id p2) (cause := some testCause)
  let crewPrompt : Pending := .resolutionChoice p0 (.payProposalCost p0Veh.id (.crew crewAbObj.id 2))
  let zemoPrompt : Pending := .resolutionChoice p0 (.payProposalCost p0Bear.id (.zemoBoastExile ab0.id))
  let gZemoOk := gAb0.change (.proposedSpell (some { storyProp with activation := none }))
  let gZemoStolen := gZemoOk.createEffect (.control p0Bear.id p2) (cause := some testCause)
  let gMorphOk := gMorph0.change (.proposedSpell (some morphProp))
  let gMorphFaceUp := setFaceDown gMorphOk morphObj.id false
  let gMorphStolen := gMorphOk.createEffect (.control morphObj.id p2) (cause := some testCause)
  let morphDiscardPrompt : Pending := .resolutionChoice p0 (.payProposalCost morphObj.id .discardCard)
  -- `.sacrificeArtifactOrCreature` on `.activatedAbility`:
  let gSacTapPaid :=
    gCostPicksTapped.change
      (.proposedSpell (some { storyProp with activation := none, tapSource := true, needsSacrificeOther := true }))
  let sacNonLoyaltyPrompt : Pending := .resolutionChoice p0 (.payProposalCost p0Bear.id .sacrificeArtifactOrCreature)
  let (gPw0, pwAbObj) := gBase.putStackAbility p0Pw p0 (abilityEffect := some (Effect.gainLife 1))
  let pwMinus3Ab : ActivatedAbility := {
    cost := CostSpec.ofItems #[.loyalty (.minus 3)], effect := Effect.gainLife 1
  }
  let pwMinus4Ab : ActivatedAbility := {
    cost := CostSpec.ofItems #[.loyalty (.minus 4)], effect := Effect.gainLife 1
  }
  let pwMinusXAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.loyalty .minusX], effect := Effect.gainLife 1
  }
  let mkPwProp (ab : ActivatedAbility) : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := pwAbObj.id, original := pwAbObj
    originalSnapshot := gPw0.snapshot pwAbObj, kind := .activatedAbility
    sourceId := some p0Pw.id, activation := some ab, needsSacrificeOther := true
  }
  let sacPwPrompt : Pending := .resolutionChoice p0 (.payProposalCost p0Pw.id .sacrificeArtifactOrCreature)
  let gPwOk := gPw0.change (.proposedSpell (some (mkPwProp pwMinus3Ab)))
  let gPwTooLow := gPw0.change (.proposedSpell (some (mkPwProp pwMinus4Ab)))
  let gPwStolen := gPwOk.createEffect (.control p0Pw.id p2) (cause := some testCause)
  let gPwAlreadyUsed :=
    gPwOk.record
      (GameEvent.abilityActivated gPwOk.turnNumber p0Pw.id (gPwOk.snapshot (gPwOk.object! p0Pw.id)) p0
        (.nonMana (some (-1)) false false false none false) (cause := some testCause))
  let gPwMinusX3Ok :=
    (gPw0.record (GameEvent.announced gPw0.turnNumber pwAbObj.id #[] (some 3) #[])).change
      (.proposedSpell (some (mkPwProp pwMinusXAb)))
  let gPwMinusX4Fail :=
    (gPw0.record (GameEvent.announced gPw0.turnNumber pwAbObj.id #[] (some 4) #[])).change
      (.proposedSpell (some (mkPwProp pwMinusXAb)))
  let costPromptPayableOk :=
    gCostPicksOk.proposalCostPromptStillPayable p0 costPicksPrompt &&
    !gCostPicksTapped.proposalCostPromptStillPayable p0 costPicksPrompt &&
    gCrewOk.proposalCostPromptStillPayable p0 crewPrompt &&
    !gCrewStolen.proposalCostPromptStillPayable p0 crewPrompt &&
    gZemoOk.proposalCostPromptStillPayable p0 zemoPrompt &&
    !gZemoStolen.proposalCostPromptStillPayable p0 zemoPrompt &&
    gMorphOk.proposalCostPromptStillPayable p0 morphDiscardPrompt &&
    !gMorphFaceUp.proposalCostPromptStillPayable p0 morphDiscardPrompt &&
    !gMorphStolen.proposalCostPromptStillPayable p0 morphDiscardPrompt &&
    gSacTapPaid.proposalCostPromptStillPayable p0 sacNonLoyaltyPrompt &&
    gPwOk.proposalCostPromptStillPayable p0 sacPwPrompt &&
    !gPwTooLow.proposalCostPromptStillPayable p0 sacPwPrompt &&
    !gPwStolen.proposalCostPromptStillPayable p0 sacPwPrompt &&
    !gPwAlreadyUsed.proposalCostPromptStillPayable p0 sacPwPrompt &&
    gPwMinusX3Ok.proposalCostPromptStillPayable p0 sacPwPrompt &&
    !gPwMinusX4Fail.proposalCostPromptStillPayable p0 sacPwPrompt
  mustHold "4c.costPromptPayable" costPromptPayableOk &&
  mustHold "4.replay"
    (replayOk #[gPwAlreadyUsed])

#guard
  -- 4d. `Continuations.stepPostStep` `.resumeChooseModeAfterLeave` and `.resumeChooseTargetsAfterLeave`:
  let mode1 : Effect := Effect.gainLife 1
  let mode2 : Effect := Effect.gainLife 2
  let gModeCkpt := gBase.change (.pushProposalScope p0 .activatedAbility)
  let (gMode1, modeAbObj) := gModeCkpt.putStackAbility p0Bear p0 (abilityEffect := some mode1)
  let modalAbProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := modeAbObj.id, original := modeAbObj
    originalSnapshot := gMode1.snapshot modeAbObj, kind := .activatedAbility
    sourceId := some p0Bear.id, abilityModes := #[mode1, mode2], tapSource := true
  }
  let gModalAbLegal :=
    (gMode1.change (.proposedSpell (some modalAbProp))).stepPostStep (.resumeChooseModeAfterLeave p0)
  let gModalAbStolen :=
    ((gMode1.createEffect (.control p0Bear.id p2) (cause := some testCause)).change
      (.proposedSpell (some modalAbProp))).stepPostStep (.resumeChooseModeAfterLeave p0)
  let gMorphCkpt := gMorph0.change (.pushProposalScope p0 .turnFaceUp)
  let gMorphModeLegal :=
    (gMorphCkpt.changes #[.proposedSpell (some morphProp), .pending (.chooseMode p0)]).stepPostStep
      (.resumeChooseModeAfterLeave p0)
  let gMorphModeStolen :=
    ((gMorphCkpt.createEffect (.control morphObj.id p2) (cause := some testCause)).changes #[
      .proposedSpell (some morphProp), .pending (.chooseMode p0) ]).stepPostStep
      (.resumeChooseModeAfterLeave p0)
  let targEff : Effect := { targets := .player, body := Instruction.gainLifeFixed 1 }
  let (gTarg1, targAbObj) := gModeCkpt.putStackAbility p0Bear p0 (abilityEffect := some targEff)
  let targAbProp : ProposedSpell := {
    caster := p0, cost := ManaCost.empty, spellId := targAbObj.id, original := targAbObj
    originalSnapshot := gTarg1.snapshot targAbObj, kind := .activatedAbility
    sourceId := some p0Bear.id, tapSource := true
  }
  let gTargLegal :=
    (gTarg1.changes #[.proposedSpell (some targAbProp), .pending (.chooseTargets p0)]).stepPostStep
      (.resumeChooseTargetsAfterLeave p0)
  let gTargStolen :=
    ((gTarg1.createEffect (.control p0Bear.id p2) (cause := some testCause)).changes #[
      .proposedSpell (some targAbProp), .pending (.chooseTargets p0) ]).stepPostStep
      (.resumeChooseTargetsAfterLeave p0)
  let postStepPayabilityOk :=
    gModalAbLegal.proposedSpell.isSome && gModalAbLegal.pending == .chooseMode p0 &&
    gModalAbStolen.proposedSpell.isNone && gModalAbStolen.proposalCheckpoints.isEmpty &&
    gMorphModeLegal.proposedSpell.isSome &&
    gMorphModeStolen.proposedSpell.isNone && gMorphModeStolen.proposalCheckpoints.isEmpty &&
    gTargLegal.proposedSpell.isSome && gTargLegal.pending == .chooseTargets p0 &&
    gTargStolen.proposedSpell.isNone && gTargStolen.proposalCheckpoints.isEmpty
  mustHold "4d.postStepPayability" postStepPayabilityOk &&
  mustHold "4.replay"
    (replayOk #[gModalAbLegal]) &&
  mustHold "4.replay"
    (replayOk #[gModalAbStolen]) &&
  mustHold "4.replay"
    (replayOk #[gMorphModeLegal]) &&
  mustHold "4.replay"
    (replayOk #[gMorphModeStolen]) &&
  mustHold "4.replay"
    (replayOk #[gTargLegal]) &&
  mustHold "4.replay"
    (replayOk #[gTargStolen])

end Part6G30


end Phase35Item4EventAlignment

end Mtg.Engine.EventTests
