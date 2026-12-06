import Mtg.Engine.Agent
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests


/- Phase 13 Review Round 5 regressions: dual replacement pauses across
`CostPick` + `payActivationExtraCosts`, multi-step non-active priority
preservation via `proposalCheckpoint` (CR 117.3c), and deferred `becomeCast`
follow-ups (Path of Ancestry scry, `pendingMayCastFromExile`, and
`pendingFreeCopies`) after a cost pauses on `Pending.chooseReplacement`. -/
namespace Part2cG1

private def opp : PlayerId := ⟨1⟩

private def headHuntDef : CardDef :=
  { bear with name := "Phase13 Head Hunt", staticAbilities := #[.exileOppDeathCreateWolf] }

private def sacSpellDef : CardDef := {
  name := "Phase13 Altar Bolt"
  manaCost := ManaCost.empty
  types := #[.instant]
  spellAbility := some { effect := { body := Instruction.drawFixed 1 }, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
}

private def freeDrawDef : CardDef := {
  name := "Phase13 Free Draw"
  manaCost := ManaCost.empty
  types := #[.sorcery]
  spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
}

-- (a) `{T}, Sacrifice this, Sacrifice a legendary artifact` where BOTH the
--     chosen legendary artifact AND the sacrificed source pause on
--     `Pending.chooseReplacement` must defer `completeActivation` /
--     `payActivationExtraCosts` until the first choice finishes instead of
--     overwriting it:
private def mountDoomEngineDef : CardDef := {
  bear with
  name := "Phase13 Mount Doom Engine"
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.tapSelf, .sacrifice (.exact 1) .self, .sacrifice (.exact 1) (.filter (.all #[.hasSupertype .legendary, .hasType .artifact]))]
    effect := { body := Instruction.drawFixed 1 }
  }]
}

private def legArtBearDef : CardDef := {
  bear with
  name := "Phase13 Legendary Relic Bear"
  supertypes := #[.legendary]
  types := #[.artifact, .creature]
}

private def _sharedTuple6 :=
  let g := addPermanent (addPermanent (addPermanent miniAfterDraw mountDoomEngineDef me me) legArtBearDef me me) headHuntDef opp opp
  let engId := (g.battlefield.filter (·.name == "Phase13 Mount Doom Engine"))[0]!.id
  let artId := (g.battlefield.filter (·.name == "Phase13 Legendary Relic Bear"))[0]!.id
  let headId := (g.battlefield.filter (·.name == "Phase13 Head Hunt"))[0]!.id
  let idHead : ReplacementId := { kind := .exileOppDeath, object := some headId }
  let g := g.recordPutCounters engId .finality 1 (some me) (cause := some testCause)
  let g := g.recordPutCounters artId .finality 1 (some me) (cause := some testCause)
  let g := mustApply g me (.activate engId 0)
  let gP1 := mustApply g me (.choosePermanents #[artId])
  let gP2 := mustApply gP1 me (.chooseReplacement idHead)
  let gD := mustApply gP2 me (.chooseReplacement idHead)
  (gP1, gP2, gD, engId, artId)
private def gMdPause1 := _sharedTuple6.1
private def gMdPause2 := _sharedTuple6.2.1
private def gMdDone := _sharedTuple6.2.2.1
private def mdEngId := _sharedTuple6.2.2.2.1
private def mdArtId := _sharedTuple6.2.2.2.2

private def mountDoomDualPauseOk :=
  (match gMdPause1.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
  gMdPause1.proposedSpell.isSome &&
  (gMdPause1.findObject? mdEngId).any (fun o => o.isOnBattlefield && !o.status.tapped) &&
  (gMdPause1.findObject? mdArtId).any (·.isOnBattlefield) &&
  (match gMdPause2.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
  (gMdPause2.findObject? mdArtId).all (!·.isOnBattlefield) &&
  (gMdPause2.findObject? mdEngId).any (fun o => o.isOnBattlefield && o.status.tapped) &&
  gMdDone.pending == .none &&
  gMdDone.continuations.isEmpty &&
  gMdDone.waitingTriggers.isEmpty &&
  (gMdDone.findObject? mdArtId).all (!·.isOnBattlefield) &&
  (gMdDone.findObject? mdEngId).all (!·.isOnBattlefield) &&
  gMdDone.stack.size == 3 &&
  gMdDone.priority == me &&
  Game.replayEvents gMdPause1.events == gMdPause1 &&
  Game.replayEvents gMdPause2.events == gMdPause2 &&
  Game.replayEvents gMdDone.events == gMdDone

-- (b) Multi-step activation costs by non-active player `opp` where step 1 pauses
--     on `Pending.chooseReplacement` (pushing a `ContinuationFrame`) and step 2
--     does NOT pause must still return priority to `opp` (CR 117.3c) and drain
--     `continuations`:
private def dualSacActDef : CardDef := {
  bear with
  name := "Phase13 Dual Sac Engine"
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.sacrifice (.exact 1) .self, .sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .any #[.hasType .creature, .hasType .artifact]]))]
    effect := { body := Instruction.drawFixed 1 }
  }]
}

private def twoPickActDef : CardDef := {
  bear with
  name := "Phase13 Two Pick Engine"
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.sacrifice (.exact 1) (.filter (.all #[.hasSupertype .legendary, .hasType .artifact])), .sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .hasType .creature]))]
    effect := { body := Instruction.drawFixed 1 }
  }]
}

private def gOppDualSacDone :=
  let g := addPermanent (addPermanent (addPermanent miniAfterDraw dualSacActDef opp opp) bear opp opp) headHuntDef me me
  let g := mustApply g me .pass
  let engId := (g.battlefield.filter (·.name == "Phase13 Dual Sac Engine"))[0]!.id
  let plainBearId := (g.battlefield.filter (fun o => o.name == "Event Bear" && o.controller == some opp))[0]!.id
  let headId := (g.battlefield.filter (·.name == "Phase13 Head Hunt"))[0]!.id
  let idHead : ReplacementId := { kind := .exileOppDeath, object := some headId }
  let g := g.recordPutCounters engId .finality 1 (some opp) (cause := some testCause)
  let g := mustApply g opp (.activate engId 0)
  let g := mustApply g opp .pay
  let g := mustApply g opp (.chooseReplacement idHead)
  mustApply g opp (.sacrifice plainBearId)

private def gOppTwoPickDone :=
  let g := addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw twoPickActDef opp opp) legArtBearDef opp opp) bear opp opp) headHuntDef me me
  let g := mustApply g me .pass
  let engId := (g.battlefield.filter (·.name == "Phase13 Two Pick Engine"))[0]!.id
  let legArtId := (g.battlefield.filter (fun o => o.name == "Phase13 Legendary Relic Bear" && o.controller == some opp))[0]!.id
  let plainBearId := (g.battlefield.filter (fun o => o.name == "Event Bear" && o.controller == some opp))[0]!.id
  let headId := (g.battlefield.filter (·.name == "Phase13 Head Hunt"))[0]!.id
  let idHead : ReplacementId := { kind := .exileOppDeath, object := some headId }
  let g := g.recordPutCounters legArtId .finality 1 (some opp) (cause := some testCause)
  let g := mustApply g opp (.activate engId 0)
  let g := mustApply g opp (.choosePermanents #[legArtId])
  let g := mustApply g opp (.chooseReplacement idHead)
  mustApply g opp (.choosePermanents #[plainBearId])

private def oppMultiStepPrioOk :=
  gOppDualSacDone.pending == .none &&
  gOppDualSacDone.continuations.isEmpty &&
  gOppDualSacDone.priority == opp &&
  gOppDualSacDone.stack.size == 3 &&
  Game.replayEvents gOppDualSacDone.events == gOppDualSacDone &&
  gOppTwoPickDone.pending == .none &&
  gOppTwoPickDone.continuations.isEmpty &&
  gOppTwoPickDone.priority == opp &&
  gOppTwoPickDone.stack.size == 3 &&
  Game.replayEvents gOppTwoPickDone.events == gOppTwoPickDone

-- (c) Path of Ancestry scry after a creature spell's sacrifice cost pauses on
--     `Pending.chooseReplacement` (for both active `me` and non-active `opp`):
private def poaDef5 : CardDef := {
  name := "Phase13 Path of Ancestry"
  types := #[.land]
  staticAbilities := #[.entersTapped]
  activatedAbilities := #[ActivatedAbility.manaAbility (.colorAmong (.commanderColorIdentity .you) false)]
  triggeredAbilities := #[TriggeredAbility.onManaSpentCastCommanderTypeScry]
}

private def elfCmdrDef5 : CardDef := {
  name := "Phase13 Elf Commander"
  manaCost := ⟨#[.colored .green]⟩
  types := #[.creature]
  supertypes := #[.legendary]
  subtypes := #[.elf]
  power := some (.fixed 2)
  toughness := some (.fixed 2)
}

private def elfSacCreatureDef : CardDef := {
  name := "Phase13 Altar Elf"
  manaCost := ⟨#[.colored .green]⟩
  types := #[.creature]
  subtypes := #[.elf]
  keywords := #[Keyword.flash]
  power := some (.fixed 1)
  toughness := some (.fixed 1)
  spellAbility := some { additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
}

private def _sharedTuple16 :=
  let g0 : Game :=
    match Start.start {
      seats := #[
        { name := "Chandra", deck := testRedDeck, commanders := #[elfCmdrDef5] },
        { name := "Nissa", deck := testGreenDeck }
      ]
      format := .constructed
      seed := 1
      startingPlayer := some 0
    } with
    | .ok g => passBoth (keepOpeningHands g 8)
    | .error e => panic! e
  let g := insertObject (addPermanent (addPermanent (addPermanent g0 poaDef5 me me) bear me me) headHuntDef opp opp) elfSacCreatureDef me (.hand me)
  let poaId := (g.battlefield.filter (fun (o : GameObject) => o.name == "Phase13 Path of Ancestry" && o.controller == some me))[0]!.id
  let sacBearId := (g.battlefield.filter (fun (o : GameObject) => o.name == "Event Bear" && o.controller == some me))[0]!.id
  let headId := (g.battlefield.filter (fun (o : GameObject) => o.name == "Phase13 Head Hunt"))[0]!.id
  let idHead : ReplacementId := { kind := .exileOppDeath, object := some headId }
  let elfSpellId := (g.player me).hand.back!
  let g := g.recordPutCounters sacBearId .finality 1 (some me) (cause := some testCause)
  let g := mustApply g me (.cast elfSpellId)
  let g := mustApply g me (.tapForMana poaId (.colored .green))
  let g := mustApply g me .pay
  let gPaused := mustApply g me (.sacrifice sacBearId)
  let gScry := mustApply gPaused me (.chooseReplacement idHead)
  let topId := (gScry.player me).library.back!
  let gDone := mustApply gScry me (.scry #[topId] #[])
  (gPaused, gScry, gDone)
private def gAncPaused := _sharedTuple16.1
private def gAncScry := _sharedTuple16.2.1
private def gAncDone := _sharedTuple16.2.2

private def gOppAncDone :=
  let g0 : Game :=
    match Start.start {
      seats := #[
        { name := "Chandra", deck := testRedDeck },
        { name := "Nissa", deck := testGreenDeck, commanders := #[elfCmdrDef5] }
      ]
      format := .constructed
      seed := 1
      startingPlayer := some 0
    } with
    | .ok g => passBoth (keepOpeningHands g 8)
    | .error e => panic! e
  let g := insertObject (addPermanent (addPermanent (addPermanent g0 poaDef5 opp opp) bear opp opp) headHuntDef me me) elfSacCreatureDef opp (.hand opp)
  let poaId := (g.battlefield.filter (fun (o : GameObject) => o.name == "Phase13 Path of Ancestry" && o.controller == some opp))[0]!.id
  let sacBearId := (g.battlefield.filter (fun (o : GameObject) => o.name == "Event Bear" && o.controller == some opp))[0]!.id
  let headId := (g.battlefield.filter (fun (o : GameObject) => o.name == "Phase13 Head Hunt"))[0]!.id
  let idHead : ReplacementId := { kind := .exileOppDeath, object := some headId }
  let elfSpellId := (g.player opp).hand.back!
  let g := g.recordPutCounters sacBearId .finality 1 (some opp) (cause := some testCause)
  let g := mustApply g me .pass
  let g := mustApply g opp (.cast elfSpellId)
  let g := mustApply g opp (.tapForMana poaId (.colored .green))
  let g := mustApply g opp .pay
  let g := mustApply g opp (.sacrifice sacBearId)
  let gScry := mustApply g opp (.chooseReplacement idHead)
  let topId := (gScry.player opp).library.back!
  mustApply gScry opp (.scry #[topId] #[])

private def ancestryAfterCostRepOk :=
  (match gAncPaused.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
  (match gAncScry.pending with | .scry p 1 1 => p == me | _ => false) &&
  gAncDone.pending == Pending.none &&
  gAncDone.continuations.isEmpty &&
  gAncDone.priority == me &&
  gAncDone.stack.size == 2 &&
  gOppAncDone.pending == Pending.none &&
  gOppAncDone.continuations.isEmpty &&
  gOppAncDone.priority == opp &&
  gOppAncDone.stack.size == 2 &&
  Game.replayEvents gAncPaused.events == gAncPaused &&
  Game.replayEvents gAncScry.events == gAncScry &&
  Game.replayEvents gAncDone.events == gAncDone &&
  Game.replayEvents gOppAncDone.events == gOppAncDone

-- (d) `pendingMayCastFromExile` and `pendingFreeCopies` offers must still run
--     after a cast spell's sacrifice cost pauses on `Pending.chooseReplacement`:
private def _sharedTuple19 :=
  let g := addPermanent (addPermanent miniAfterDraw bear me me) headHuntDef opp opp
  let sacBearId := (g.battlefield.filter (fun o => o.name == "Event Bear" && o.controller == some me))[0]!.id
  let headId := (g.battlefield.filter (·.name == "Phase13 Head Hunt"))[0]!.id
  let idHead : ReplacementId := { kind := .exileOppDeath, object := some headId }
  let g := g.recordPutCounters sacBearId .finality 1 (some me) (cause := some testCause)
  let g := insertObject (insertObject g sacSpellDef me .exile) freeDrawDef me .exile
  let exSac := (g.objects.filter (fun o => o.name == "Phase13 Altar Bolt" && o.zone == .exile))[0]!.id
  let exDraw := (g.objects.filter (fun o => o.name == "Phase13 Free Draw" && o.zone == .exile))[0]!.id
  let g := (g.change (.pushContinuationFrame {})).change (.pending (.resolutionChoice me (.castDuringResolution (.exileCasts #[exSac, exDraw] 2))))
  let g := mustApply g me (.choosePermanents #[exSac])
  let g := mustApply g me .pay
  let g := mustApply g me (.sacrifice sacBearId)
  let gNext := mustApply g me (.chooseReplacement idHead)
  let gDone := mustApply gNext me (.choosePermanents #[exDraw])
  (gNext, gDone)
private def gMayExNext := _sharedTuple19.1
private def gMayExDone := _sharedTuple19.2

private def _sharedTuple20 :=
  let g := addPermanent (addPermanent miniAfterDraw bear me me) headHuntDef opp opp
  let sacBearId := (g.battlefield.filter (fun o => o.name == "Event Bear" && o.controller == some me))[0]!.id
  let headId := (g.battlefield.filter (·.name == "Phase13 Head Hunt"))[0]!.id
  let idHead : ReplacementId := { kind := .exileOppDeath, object := some headId }
  let g := g.recordPutCounters sacBearId .finality 1 (some me) (cause := some testCause)
  let g := insertObject (insertObject g sacSpellDef me .exile) freeDrawDef me .exile
  let cpSac := (g.objects.filter (fun o => o.name == "Phase13 Altar Bolt" && o.zone == .exile))[0]!.id
  let cpDraw := (g.objects.filter (fun o => o.name == "Phase13 Free Draw" && o.zone == .exile))[0]!.id
  let g := (g.change (.pushContinuationFrame {})).change (.pending (.resolutionChoice me (.castDuringResolution (.freeCopies #[cpSac, cpDraw] 4 2))))
  let g := mustApply g me (.cast cpSac)
  let g := mustApply g me .pay
  let g := mustApply g me (.sacrifice sacBearId)
  let gNext := mustApply g me (.chooseReplacement idHead)
  let gDone := mustApply gNext me (.cast cpDraw)
  (gNext, gDone)
private def gCopyNext := _sharedTuple20.1
private def gCopyDone := _sharedTuple20.2

private def exileAndCopyOffersAfterCostRepOk :=
  (match gMayExNext.pending with | .resolutionChoice p (.castDuringResolution { eligible := ids, cleanup := .multiExile left, .. }) => p == me && ids.size == 1 && left == 1 | _ => false) &&
  gMayExDone.pending == Pending.none &&
  gMayExDone.pendingMayCastFromExile.isNone &&
  gMayExDone.continuations.isEmpty &&
  gMayExDone.stack.size == 3 &&
  Game.replayEvents gMayExNext.events == gMayExNext &&
  Game.replayEvents gMayExDone.events == gMayExDone &&
  (match gCopyNext.pending with | .resolutionChoice p (.castDuringResolution { eligible := ids, cleanup := .multiFreeCopies _ left, .. }) => p == me && ids.size == 1 && left == 1 | _ => false) &&
  gCopyDone.pending == Pending.none &&
  gCopyDone.pendingFreeCopies.isNone &&
  gCopyDone.continuations.isEmpty &&
  gCopyDone.stack.size == 3 &&
  Game.replayEvents gCopyNext.events == gCopyNext &&
  Game.replayEvents gCopyDone.events == gCopyDone

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 13 Round 5 guard failed: {label}"

#guard
  mustHold "mountDoomDualPauseOk" mountDoomDualPauseOk

#guard
  mustHold "oppMultiStepPrioOk" oppMultiStepPrioOk

#guard
  mustHold "ancestryAfterCostRepOk" ancestryAfterCostRepOk

#guard
  mustHold "exileAndCopyOffersAfterCostRepOk" exileAndCopyOffersAfterCostRepOk

#guard
  mustHold "reviewRound5ContOk" mountDoomDualPauseOk

#guard
  mustHold "reviewRound5ContOk" oppMultiStepPrioOk

#guard
  mustHold "reviewRound5ContOk" ancestryAfterCostRepOk

#guard
  mustHold "reviewRound5ContOk" exileAndCopyOffersAfterCostRepOk

end Part2cG1


/- Phase 14 isolation & replay tests:
   1. Paused `withProposalAction` / `activateManaAbility` CR 734.1 bracketing.
   2. Multi-step `payCostPickItems` `chooseReplacement` chaining & loyalty `+N`
      activation cost replacement (CR 118.11).
   3. Irreversible `lookedAt`, `searched`, and `drawFromEmptyAttempted` during
      CR 734.1 proposal reversal (plus SBA empty-library loss).
   4. Face-down morph `turnFaceUp` (`ProposalKind.turnFaceUp`, priority/control
      gates, CR 734.1 reversal, post-turn-face-up SBA) & mid-resolution `{X}`
      `castExiledAsAbilityResolves` (`resolutionCast := true`).
   5. Single-writer `entersWith` without duplicate post-entry counter events,
      Cursed Mirror EOT `isCopy == false`, `PendingReplacement.move` `attachedTo`
      preservation, replaced `ZoneVerb.discard` / `.sacrifice`,
      `recordPutCounters` replaced count `n'` (no double-multiply on
      `.tapAndStun` / `empowerJace`), and CR 119.5 `setLife` life gain.
   6. Combat `replaceDamage` CR 616.1 chooser, `DamageEvent.prevented`, and
      unpreventable shield + loyalty removal on planeswalkers (CR 120.3c / 122.1c).
   7. Simultaneous batch `preBattlefield` look-back, `.attackPumpPerPlains`
      `DelayedTrigger` routing & CR 608.2b fizzle, reflexive trigger CR 608.2b
      fizzle, and flicker `followMovedToZone?` isolation across a 2nd move.
   8. CR 800.4a/c/d/i/j multiplayer `concede` cleanup & replay determinism. -/
namespace Part2cG2

private def opp : PlayerId := ⟨1⟩

private def samsonDef14 : CardDef :=
  { bear with name := "Phase14 Doc Samson", staticAbilities := #[.extraCounterOnPermanents] }

private def pwPlusDef14 : CardDef := {
  name := "Phase14 Plus PW"
  supertypes := #[.legendary]
  types := #[.planeswalker]
  subtypes := #[.chandra]
  loyalty := some 4
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.loyalty (.plus 1)]
    effect := { body := Instruction.drawFixed 1 }
  }]
}

-- 1. Paused `activateManaAbility` CR 734.1 bracketing (pain land + damage choice + reversal).
private def rgSpellDef : CardDef := {
  name := "Phase14 RG Spell"
  manaCost := ⟨#[.colored .red, .colored .green]⟩
  types := #[.instant]
  spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
}

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 14 guard failed: {label}"

#guard
  let openProposalActionDepth (g : Game) : Nat :=
    g.events.foldl (fun d e =>
      match e.change with
      | .engine (.beginProposalAction _) => d + 1
      | .engine .endProposalAction => d - 1
      | _ => d) 0
  let painLandDef : CardDef := {
    name := "Phase14 Pain Land"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .red, .const 1)]) (damageYou := 1)]
  }
  let (gPainPaused, gPainResumed, gPainRev, painSpellId, painLandId) :=
    let g := addPermanent (addPermanent miniAfterDraw bear opp opp) painLandDef me me
    let g := insertObject g rgSpellDef me (.hand me)
    let oppBearId := (g.battlefield.filter (fun o => o.name == "Event Bear" && o.controller == some opp))[0]!.id
    let landId := (g.battlefield.filter (·.name == "Phase14 Pain Land"))[0]!.id
    let spellId := (g.player me).hand.back!
    let idAddMe : ReplacementId := { kind := .addNoncombatDamage, object := some oppBearId }
    let idMulMe : ReplacementId := { kind := .multiplyDamage, object := some oppBearId }
    let g := (g.createEffect (.replacement {
      id := idAddMe, source := some oppBearId, controller := some opp,
      affectedPlayer := me, kind := .addNoncombatDamage (some landId) 2
    }) (cause := some testCause)).createEffect (.replacement {
      id := idMulMe, source := some oppBearId, controller := some opp,
      affectedPlayer := me, kind := .multiplyDamage (some landId) 2
    }) (cause := some testCause)
    let g := mustApply g me (.cast spellId)
    let gPaused := mustApply g me (.tapForMana landId (.colored .red))
    let gResumed := mustApply gPaused me (.chooseReplacement idAddMe)
    let gRev := mustApply gResumed me .pay
    (gPaused, gResumed, gRev, spellId, landId)
  let painLandBracketOk :=
    (match gPainPaused.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    openProposalActionDepth gPainPaused == 1 &&
    openProposalActionDepth gPainResumed == 0 &&
    gPainResumed.pending == .activateManaAbilities me &&
    (gPainResumed.player me).manaPool.red == 1 &&
    (gPainResumed.player me).life == 14 &&
    gPainRev.pending == .none &&
    gPainRev.proposedSpell.isNone &&
    gPainRev.proposalCheckpoints.isEmpty &&
    gPainRev.stack.isEmpty &&
    (gPainRev.player me).hand.contains painSpellId &&
    !(gPainRev.object! painLandId).status.tapped &&
    (gPainRev.player me).manaPool.total == 0 &&
    (gPainRev.player me).life == 20 &&
    [gPainPaused, gPainResumed, gPainRev].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "painLandBracketOk" painLandBracketOk

#guard
  let headHuntDef : CardDef :=
    { bear with name := "Phase14 Head Hunt", staticAbilities := #[.exileOppDeathCreateWolf] }
  -- 2. Multi-item `payCostPickItems` `chooseReplacement` chaining & loyalty `+N` replacement.
  let (gPickP1, gPickP2, gPickDone, pickB1, pickB2) :=
    let g := addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero me me) headHuntDef opp opp
    let b1 := (g.battlefield.filter (fun o => o.name == "Event Bear" && o.controller == some me))[0]!.id
    let b2 := (g.battlefield.filter (fun o => o.name == "Event Hero" && o.controller == some me))[0]!.id
    let headId := (g.battlefield.filter (·.name == "Phase14 Head Hunt"))[0]!.id
    let idHead : ReplacementId := { kind := .exileOppDeath, object := some headId }
    let g := g.recordPutCounters b1 .finality 1 (some me) (cause := some testCause)
    let g := g.recordPutCounters b2 .finality 1 (some me) (cause := some testCause)
    let gP1 := g.payCostPickItems me (some b1) (some b1) (.custom CostSpec.sacrificeArtifactOrCreature.items[0]!) #[b1, b2]
    let gP2 := mustApply gP1 me (.chooseReplacement idHead)
    let gD := mustApply gP2 me (.chooseReplacement idHead)
    (gP1, gP2, gD, b1, b2)
  let gLoyaltyPlus :=
    let g := addPermanent (addPermanent miniAfterDraw samsonDef14 me me) pwPlusDef14 me me
    let pwId := (g.battlefield.filter (fun (o : GameObject) => o.name == "Phase14 Plus PW"))[0]!.id
    let g := g.recordPutCounters pwId .loyalty 2 (some me) (cause := some testCause)
    mustApply g me (.activate pwId 0)
  let chandraLoyaltyAfter :=
    (gLoyaltyPlus.battlefield.filter (fun (o : GameObject) => o.name == "Phase14 Plus PW"))[0]!.status.loyaltyCounters
  let costPickAndLoyaltyOk :=
    (match gPickP1.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    (gPickP1.findObject? pickB1).any (·.isOnBattlefield) &&
    (gPickP1.findObject? pickB2).any (·.isOnBattlefield) &&
    (match gPickP2.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    (gPickP2.findObject? pickB1).all (!·.isOnBattlefield) &&
    (gPickP2.findObject? pickB2).any (·.isOnBattlefield) &&
    (gPickDone.findObject? pickB2).all (!·.isOnBattlefield) &&
    gPickDone.pending == .none &&
    chandraLoyaltyAfter == 5 &&
    [gPickP1, gPickP2, gPickDone, gLoyaltyPlus].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "costPickAndLoyaltyOk" costPickAndLoyaltyOk

#guard
  -- 3. Irreversible `lookedAt`, `searched`, and `drawFromEmptyAttempted` across CR 734.1 reversal.
  let (gIrrevKeep, gEmptyDrawSba, libPeekId) :=
    let g0 := insertObject miniAfterDraw rgSpellDef me (.hand me)
    let spId := (g0.player me).hand.back!
    let peekId := (g0.player me).library.back!
    let gProp := mustApply g0 me (.cast spId)
    let g1 := ((gProp.change (.beginProposalAction (.manaAbility none))).record
      (GameEvent.lookedAt gProp.turnNumber me #[peekId] (cause := some testCause))).record
      (GameEvent.searched gProp.turnNumber me me #[peekId] (cause := some testCause))
      |>.change .endProposalAction
    let gRev1 := mustApply g1 me .pay
    let g2 := ((gProp.change (.beginProposalAction (.manaAbility none))).record
      (GameEvent.drawFromEmptyAttempted gProp.turnNumber me (cause := some (.gameRule .abilityActivated))))
      |>.change .endProposalAction
    let gRev2 := (mustApply g2 me .pay).checkSBA
    (gRev1, gRev2, peekId)
  let irrevProposalEventsOk :=
    gIrrevKeep.stack.isEmpty &&
    gIrrevKeep.events.any (fun e =>
      match e.change with
      | .rules (.player (.lookedAt p ids)) => p == me && ids == #[libPeekId]
      | _ => false) &&
    gIrrevKeep.events.any (fun e =>
      match e.change with
      | .rules (.player (.searched p owner found)) => p == me && owner == me && found == #[libPeekId]
      | _ => false) &&
    gEmptyDrawSba.events.any (fun e =>
      match e.change with
      | .rules (.player (.drawFromEmptyAttempted p)) => p == me
      | _ => false) &&
    (gEmptyDrawSba.player me).lost &&
    [gIrrevKeep, gEmptyDrawSba].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "irrevProposalEventsOk" irrevProposalEventsOk

#guard
  -- 4. Face-down morph `turnFaceUp` & mid-resolution `{X}` `castExiledAsAbilityResolves`.
  let morphZeroDef : CardDef := {
    creature "Phase14 Fragile Morph" { symbols := #[.colored .blue] } #[.illusion] 0 0 with
    keywords := #[.morph (CostSpec.ofMana ⟨#[.colored .blue]⟩)]
  }
  let islandDef : CardDef := {
    name := "Phase14 Island"
    types := #[.land]
    subtypes := #[.island]
  }
  let redLandDef : CardDef := {
    name := "Phase14 Mountain"
    types := #[.land]
    subtypes := #[.mountain]
  }
  let (morphGatesOk, gMorphRev, gMorphTurned, morphId0, morphLandId) :=
    let g := addPermanent (addPermanent miniAfterDraw morphZeroDef me me) redLandDef me me
    let g := addPermanent g islandDef me me
    let mId := (g.battlefield.filter (·.name == "Phase14 Fragile Morph"))[0]!.id
    let rLand := (g.battlefield.filter (·.name == "Phase14 Mountain"))[0]!.id
    let uLand := (g.battlefield.filter (·.name == "Phase14 Island"))[0]!.id
    let g := setFaceDown g mId true
    let oppCtrlRej := (g.apply opp (.activate mId 0)).isOk == false
    let gOppPrio := mustApply g me .pass
    let noPrioRej := (gOppPrio.apply me (.activate mId 0)).isOk == false
    let gProp := mustApply g me (.activate mId 0)
    let propKindOk := gProp.proposedSpell.any (·.kind == .turnFaceUp) && gProp.pending == .activateManaAbilities me
    let gTappedWrong := mustApply gProp me (.tapForMana rLand (.colored .red))
    let gRev := mustApply gTappedWrong me .pay
    let gProp2 := mustApply gRev me (.activate mId 0)
    let gPaid := mustApply (mustApply gProp2 me (.tapForMana uLand (.colored .blue))) me .pay
    (oppCtrlRej && noPrioRej && propKindOk, gRev, gPaid, mId, rLand)
  let xBurnDef : CardDef := {
    name := "Phase14 X Burn"
    manaCost := ⟨#[.x, .colored .red]⟩
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let gResXDone :=
    let g := insertObject miniAfterDraw xBurnDef opp .exile
    let exId := (g.objects.filter (fun o => o.name == "Phase14 X Burn" && o.zone == .exile))[0]!.id
    let g := g.addMana opp (.colored .red) 3
    let g := ((g.change (.priority opp)).change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice opp (.castDuringResolution {
        eligible := #[exId]
        withoutPaying := false
        acceptSingle := true
        defaultTryCast := false
        agentTryCast := true
        filter := .fromExileNonland
        prompt := "may cast a spell, or decline"
      })))
    let g := mustApply g opp (.cast exId)
    let g := mustApply g opp (.chooseX 2)
    mustApply g opp .pay
  let morphAndResCastOk :=
    morphGatesOk &&
    (gMorphRev.object! morphId0).status.faceDown &&
    !(gMorphRev.object! morphLandId).status.tapped &&
    gMorphRev.priority == me &&
    (gMorphTurned.findObject? morphId0).all (!·.isOnBattlefield) &&
    gMorphTurned.events.any (fun e =>
      match e.change with
      | .rules (.permanent (.turnedFaceUp snap)) => snap.id == some morphId0
      | _ => false) &&
    gResXDone.pending == .none &&
    gResXDone.continuations.isEmpty &&
    gResXDone.stack.size == 1 &&
    gResXDone.priority == me &&
    (gResXDone.player opp).manaPool.total == 0 &&
    [gMorphRev, gMorphTurned, gResXDone].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "morphAndResCastOk" morphAndResCastOk

#guard
  -- 5a. Single-writer `entersWith` and Cursed Mirror EOT `isCopy == false`.
  let (gSingleWriter, swStartIdx, swNewId) :=
    let g := addPermanent miniAfterDraw samsonDef14 me me
    let g := insertObject g pwPlusDef14 me (.hand me)
    let cid := (g.player me).hand.back!
    let preIdx := g.events.size
    let (g1, nid) := g.putOntoBattlefield cid me (cause := some testCause)
    let g1 := g1.afterPermanentEnters (g1.object! nid)
    (g1, preIdx, nid)
  let swSlice := gSingleWriter.events.extract swStartIdx gSingleWriter.events.size
  let swHasLoyalty5 :=
    swSlice.any (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ _ .battlefield _ _ ew _)) => ew.contains (.loyalty, 5)
      | _ => false)
  let swZeroCounterEvents :=
    !swSlice.any (fun e =>
      match e.change with
      | .rules (.permanent (.counters ..)) => true
      | _ => false)
  let mirrorDef14 : CardDef := {
    name := "Phase14 Cursed Mirror"
    types := #[.artifact]
    staticAbilities := #[.asEntersMayCopyCreatureHasteUntilEot]
  }
  let (gMirrorCopy14, gMirrorClean14, mirrorPermId) :=
    let g0 := addPermanent miniAfterDraw hero opp opp
    let hId := (g0.battlefield.filter (fun (o : GameObject) => o.name == hero.name))[0]!.id
    let g0 := insertObject g0 mirrorDef14 me (.hand me)
    let mHand := (g0.player me).hand.back!
    let (g1, _) := g0.putOntoBattlefield mHand me (cause := some testCause)
    let rid :=
      match g1.pending with
      | .chooseReplacement _ cs =>
        (cs.find? (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.entersAsCopyCreatureUntilEot hId)).get!
      | _ => panic! "expected mirror replacement choice"
    let gCopy := mustApply g1 me (.chooseReplacement rid)
    let mPerm := (gCopy.battlefield.filter (fun (o : GameObject) => o.printed.name == "Phase14 Cursed Mirror"))[0]!.id
    let gClean := gCopy.clearEOT
    (gCopy, gClean, mPerm)
  let singleWriterAndMirrorOk :=
    (gSingleWriter.object! swNewId).status.loyaltyCounters == 5 &&
    swHasLoyalty5 && swZeroCounterEvents &&
    (gMirrorCopy14.snapshot (gMirrorCopy14.object! mirrorPermId)).isCopy &&
    gMirrorCopy14.name (gMirrorCopy14.object! mirrorPermId) == hero.name &&
    !(gMirrorClean14.snapshot (gMirrorClean14.object! mirrorPermId)).isCopy &&
    gMirrorClean14.name (gMirrorClean14.object! mirrorPermId) == "Phase14 Cursed Mirror" &&
    [gSingleWriter, gMirrorCopy14, gMirrorClean14].all
      (fun g => Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "singleWriterAndMirrorOk" singleWriterAndMirrorOk

#guard
  -- 5b. `PendingReplacement.move` `attachedTo` preservation across parity-choice Aura entry.
  let auraOddEvenDef : CardDef := {
    name := "Phase14 Parity Aura"
    types := #[.enchantment]
    subtypes := #[.aura]
    staticAbilities := #[.asEntersChooseOddEven]
  }
  let (gAuraPaused, gAuraAttached, auraHostId, auraPermId) :=
    let g0 := addPermanent miniAfterDraw bear me me
    let hostId := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Event Bear"))[0]!.id
    let g0 := insertObject g0 auraOddEvenDef me (.hand me)
    let aHand := (g0.player me).hand.back!
    let (gP, _) := g0.move aHand .battlefield (some me) (attachedTo := some hostId) (cause := some testCause)
    let gA := mustApply gP me (.chooseMode 1)
    let aPerm := (gA.battlefield.filter (fun (o : GameObject) => o.name == "Phase14 Parity Aura"))[0]!.id
    (gP, gA, hostId, aPerm)
  let auraAttachedOk :=
    (match gAuraPaused.pending with | Pending.chooseReplacement p _ => p == me | _ => false) &&
    (gAuraAttached.object! auraPermId).attachedTo == some auraHostId &&
    (gAuraAttached.object! auraPermId).status.chosenOdd == some true &&
    [gAuraPaused, gAuraAttached].all
      (fun g => Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "auraAttachedOk" auraAttachedOk

#guard
  -- 5c. Replaced `ZoneVerb.discard` / `.sacrifice`, `recordPutCounters` replaced count `n'`,
  --     and CR 119.5 `setLife` life gain.
  let discardVerbPreserved :=
    let gD0 := insertObject miniAfterDraw bear me (.hand me)
    let hid := ((gD0.player me).hand.filter (fun id => (gD0.object! id).name == bear.name))[0]!
    let gD0 := gD0.createEffect
      (.replacement { id := { kind := .finalityCounterExile, object := some hid },
                      affectedPlayer := me, kind := .exileInsteadOfGraveyard (some hid) false } .untilEndOfTurn)
    let (gD1, _) := gD0.move hid (.graveyard me) none (verb := some .discard) (cause := some testCause)
    gD1.events.any (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ (.hand _) .exile ZoneVerb.discard _ _ _)) => true
      | _ => false)
  let (gSacExile, sacExileVerbOk) :=
    let g0 := addPermanent miniAfterDraw bear me me
    let bid := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Event Bear"))[0]!.id
    let g0 := g0.recordPutCounters bid .finality 1 (some me) (cause := some testCause)
    let preIdx := g0.events.size
    let g1 := g0.sacrificeToGraveyard (g0.object! bid) "sacrifice bear" (cause := some testCause)
    let ok :=
      (g1.events.extract preIdx g1.events.size).any (fun e =>
        match e.change with
        | .rules (.zone (.moved _ _ .battlefield .exile ZoneVerb.sacrifice _ _ _)) => true
        | _ => false)
    (g1, ok)
  let (gCountersAndLife, countersAndLifeSubOk) :=
    let g0 := addPermanent (addPermanent miniAfterDraw samsonDef14 me me) bear me me
    let bid := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Event Bear"))[0]!.id
    let g1 := (g0.becomeTapped (g0.object! bid)).recordPutCounters bid .stun 1
    let g2 := (g1.empowerJace me 2).empowerJace me 2
    let jaceLoyalty :=
      ((g2.battlefield.filter (fun (o : GameObject) => g2.hasSubtype o .jace))[0]!).status.loyaltyCounters
    let g3 := g2.setLife me 25 "set life to 25" (cause := some testCause)
    let ok :=
      (g3.object! bid).status.stun == 2 &&
      jaceLoyalty == 6 &&
      (g3.player me).life == 25 &&
      g3.loggedLifeGained me == 5
    (g3, ok)
  let verbsCountersLifeOk :=
    discardVerbPreserved && sacExileVerbOk && countersAndLifeSubOk &&
    [gSacExile, gCountersAndLife].all
      (fun g => Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "verbsCountersLifeOk" verbsCountersLifeOk

#guard
  -- 6. Combat `replaceDamage` CR 616.1 chooser, `DamageEvent.prevented`, and planeswalker shield + loyalty.
  let (gCbtPrompt, gCbtResolved, cbtBlkId, idShieldCbt, cbtPrev6Ok) :=
    let g0 := addPermanent (addPermanent miniAfterDraw { bear with power := some (.fixed 3) } me me) { hero with toughness := some (.fixed 4) } opp opp
    let atkId := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Event Bear"))[0]!.id
    let blkId := (g0.battlefield.filter (fun (o : GameObject) => o.name == hero.name))[0]!.id
    let g0 := g0.recordPutCounters blkId .shield 1 (some opp) (cause := some testCause)
    let idShield : ReplacementId := { kind := .shieldCounterPreventDamage, object := some blkId }
    let idMul : ReplacementId := { kind := .multiplyDamage, object := some atkId }
    let g1 := ((g0.createEffect
      (.replacement {
        id := idMul, source := some atkId, controller := some me,
        affectedPlayer := me, kind := .multiplyDamage (some atkId) 2
      }) (cause := some testCause)).record
      (GameEvent.attackersDeclared g0.turnNumber me #[(g0.snapshot (g0.object! atkId), .player opp)])).record
      (GameEvent.combatDamageAssigned g0.turnNumber true #[{ source := atkId, toCreatures := #[(blkId, 3)], toPlayer := 0 }])
    let preIdx := g1.events.size
    let gP := g1.dealAssignedCombatDamage
    let gR := mustApply gP opp (.chooseReplacement idMul)
    let prev6 :=
      (gR.events.extract preIdx gR.events.size).any (fun e =>
        match e.change with
        | .rules (.damage (.prevented _ (.permanent snap) 6)) => snap.id == some blkId
        | _ => false)
    (gP, gR, blkId, idShield, prev6)
  let (gPrevEv, prevEvOk) :=
    let protDef : CardDef := { bear with name := "Phase14 Protected Bear", staticAbilities := #[.preventAllDamageToThis] }
    let g0 := addPermanent (addPermanent miniAfterDraw bear me me) protDef opp opp
    let src := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Event Bear" && o.controller == some me))[0]!
    let tgt := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Phase14 Protected Bear"))[0]!
    let preIdx := g0.events.size
    let g1 := g0.dealDamageFrom "Event Bear" tgt 3 (source := some src) (cause := some testCause)
    let ok :=
      (g1.object! tgt.id).status.damage == 0 &&
      (g1.events.extract preIdx g1.events.size).any (fun e =>
        match e.change with
        | .rules (.damage (.prevented _ _ 3)) => true
        | _ => false)
    (g1, ok)
  let (gPwShield, pwShieldOk) :=
    let g0 := addPermanent (addPermanent miniAfterDraw bear me me) pwPlusDef14 opp opp
    let src := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Event Bear" && o.controller == some me))[0]!
    let pwId := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Phase14 Plus PW"))[0]!.id
    let g0 := g0.recordPutCounters pwId .loyalty 4 (some opp) (cause := some testCause)
    let g0 := g0.recordPutCounters pwId .shield 1 (some opp) (cause := some testCause)
    let g1 := g0.markDamageOn (g0.object! pwId) 2 "Event Bear deals 2 damage"
      (source := some (g0.snapshot src)) (sourceObj := some src)
      (unpreventable := true) (cause := some testCause)
    let pwAfter := g1.object! pwId
    (g1, pwAfter.status.shield == 0 && pwAfter.status.loyaltyCounters == 2)
  let combatDmgAndShieldPwOk :=
    (match gCbtPrompt.pending with | Pending.chooseReplacement p cs => p == opp && cs.contains idShieldCbt | _ => false) &&
    (gCbtResolved.object! cbtBlkId).status.shield == 0 &&
    (gCbtResolved.object! cbtBlkId).status.damage == 0 &&
    cbtPrev6Ok && prevEvOk && pwShieldOk &&
    [gCbtPrompt, gCbtResolved, gPrevEv, gPwShield].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "combatDmgAndShieldPwOk" combatDmgAndShieldPwOk

#guard
  -- 7a. Simultaneous batch `preBattlefield` look-back and flicker `followMovedToZone?`.
  let diesWatcherDef : CardDef := {
    bear with
    name := "Phase14 Dies Watcher"
    triggeredAbilities := #[
      TriggeredAbility.ofPattern .anotherCreatureOrPlaneswalkerYouControlDies
        (Instruction.gainLifeFixed 1)
    ]
  }
  let (gSimDies, simDiesOk) :=
    let g0 := addPermanent (addPermanent miniAfterDraw diesWatcherDef me me) diesWatcherDef me me
    let w1 := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Phase14 Dies Watcher"))[0]!.id
    let w2 := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Phase14 Dies Watcher"))[1]!.id
    let preBf := g0.battlefield
    let g1 := g0.withBatch (some testCause) fun g =>
      let g := g.destroyPermanent (g.object! w1) (cause := some testCause) (preBattlefield := some preBf)
      g.destroyPermanent (g.object! w2) (cause := some testCause) (preBattlefield := some preBf)
    (g1, g1.waitingTriggers.size == 2)
  let (gFlickerIso, flickerIsoOk) :=
    let g0 := addPermanent miniAfterDraw bear me me
    let origId := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Event Bear"))[0]!.id
    let (g1, exId) := g0.move origId .exile none (cause := some testCause)
    let (g2, handId) := g1.move exId (.hand me) none (cause := some testCause)
    let ok :=
      (g1.followMovedToZone? origId (fun (z : Zone) => z == Zone.exile)).map (fun (o : GameObject) => o.id) == some exId &&
      (g2.followMovedToZone? origId (fun (z : Zone) => z == Zone.exile)).isNone &&
      (g2.followMovedToZone? exId (fun (z : Zone) => z == Zone.hand me)).map (fun (o : GameObject) => o.id) == some handId
    (g2, ok)
  mustHold "simDiesAndFlickerOk"
    (simDiesOk && flickerIsoOk &&
     [gSimDies, gFlickerIso].all (fun g => Game.replayEvents g.events == g && allRulesEventsClassified g))

#guard
  -- 7b. `.attackPumpPerPlains` `DelayedTrigger` sourceless & LKI source + CR 608.2b fizzle.
  let g0 := addPermanent miniAfterDraw bear me me
  let card0Present := (g0.findObject? ⟨0⟩).isSome
  let bId := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Event Bear"))[0]!.id
  let (g1, dtCause) := g0.allocDelayedCause (some me) none
  let g1 := g1.registerDelayedTrigger {
    controller := me
    source := none
    kind := .onAttackThisTurn Effect.triggerPumpTargetPerPlains
    cause := dtCause
  }
  let regOk := g1.delayedTriggers.any (fun (dt : DelayedTrigger) =>
    dt.kind == DelayedTriggerKind.onAttackThisTurn Effect.triggerPumpTargetPerPlains && dt.source.isNone)
  let g2 := (g1.record (GameEvent.attackersDeclared g1.turnNumber me
    #[(g1.snapshot (g1.object! bId), .player opp)])).receivePriority me
  let sourcelessOk :=
    card0Present &&
    (match g2.stack.back?.bind (fun se => g2.findObject? se.objectId) with
     | some stObj => stObj.sourceId.isNone && stObj.name == "Delayed Trigger's ability"
     | none => false) &&
    g2.events.any (fun e =>
      match e.change with
      | .rules (.triggerQueue (.triggered src _ ab _)) =>
        ab == TriggeredAbility.onYouAttackPumpTargetPerPlains &&
        src.id.isNone && src.name == "Delayed Trigger"
      | _ => false)
  let g3 := mustApply g2 me (.target (Target.permanent bId))
  let (g4, _) := g3.move bId (.graveyard me) none (cause := some testCause)
  let preRes := g4.events.size
  let gDtFizzle := g4.resolveTop
  let fizzled :=
    gDtFizzle.stack.isEmpty &&
    (gDtFizzle.events.extract preRes gDtFizzle.events.size).any (fun e =>
      match e.change with
      | .rules (.stackObject (.removedOnResolution _)) => true
      | _ => false)
  let sagaPlaceholderDef : CardDef := {
    name := "Roads Go Ever, Ever On"
    types := #[.enchantment]
    subtypes := #[.saga]
  }
  let gS0 := addPermanent (addPermanent miniAfterDraw bear me me) sagaPlaceholderDef me me
  let sbId := (gS0.battlefield.filter (fun (o : GameObject) => o.name == "Event Bear"))[0]!.id
  let sagaId := (gS0.battlefield.filter (fun (o : GameObject) => o.name == "Roads Go Ever, Ever On"))[0]!.id
  let (gS1, _) := gS0.move sagaId (.graveyard me) none (cause := some testCause)
  let (gS1, dtCauseS) := gS1.allocDelayedCause (some me) (some sagaId)
  let gS1 := gS1.registerDelayedTrigger {
    controller := me
    source := gS1.damageSourceById? sagaId
    kind := .onAttackThisTurn Effect.triggerPumpTargetPerPlains
    cause := dtCauseS
  }
  let gDtLki := (gS1.record (GameEvent.attackersDeclared gS1.turnNumber me
    #[(gS1.snapshot (gS1.object! sbId), .player opp)])).receivePriority me
  let lkiSourceOk :=
    match gDtLki.stack.back?.bind (fun se => gDtLki.findObject? se.objectId) with
    | some stObj => stObj.sourceId == some sagaId && stObj.name == "Roads Go Ever, Ever On's ability"
    | none => false
  mustHold "dtFizzleAndLkiOk"
    (regOk && sourcelessOk && fizzled && lkiSourceOk &&
     [gDtFizzle, gDtLki].all (fun g => Game.replayEvents g.events == g && allRulesEventsClassified g))

#guard
  -- 7c. Reflexive trigger CR 608.2b fizzle.
  let planDef14 : CardDef := {
    name := "Phase14 Plan"
    types := #[.enchantment]
  }
  let g0 := addPermanent (addPermanent miniAfterDraw planDef14 me me) bear opp opp
  let planId := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Phase14 Plan"))[0]!.id
  let bId := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Event Bear" && o.controller == some opp))[0]!.id
  let g1 := mustApply (g0.applyTriggeredAbility me .onFourthPlanDividedDamage (some planId)) me
    (.divideDamage #[(Target.permanent bId, 7)])
  let (g2, _) := g1.move bId .exile none (cause := some testCause)
  let preRes := g2.events.size
  let gReflFizzle := g2.resolveTop
  let fizzled :=
    gReflFizzle.stack.isEmpty &&
    (gReflFizzle.events.extract preRes gReflFizzle.events.size).any (fun e =>
      match e.change with
      | .rules (.stackObject (.removedOnResolution _)) => true
      | _ => false)
  mustHold "reflFizzleOk"
    (fizzled && Game.replayEvents gReflFizzle.events == gReflFizzle && allRulesEventsClassified gReflFizzle)

#guard
  -- 8. CR 800.4a/c/d/i/j multiplayer `concede` cleanup & replay determinism.
  let (gConcedeAfter, concedeSubOk) :=
    let p0 : PlayerId := ⟨0⟩
    let p1 : PlayerId := ⟨1⟩
    let p2 : PlayerId := ⟨2⟩
    let g0 : Game :=
      match Start.start {
        seats := #[
          { name := "Chandra", deck := testRedDeck },
          { name := "Nissa", deck := testGreenDeck },
          { name := "Liliana", deck := testRedDeck }
        ]
        format := .constructed
        seed := 3
        startingPlayer := some 0
      } with
      | .ok g => keepOpeningHands g 16
      | .error e => panic! e
    let g := addPermanent (addPermanent (addPermanent g0 bear p1 p1) hero p0 p0) { bear with name := "Phase14 Bribed Bear" } p2 p1
    let p1OwnId := (g.battlefield.filter (fun (o : GameObject) => o.name == "Event Bear" && o.owner == p1))[0]!.id
    let p0HeroId := (g.battlefield.filter (fun (o : GameObject) => o.name == "Event Hero" && o.owner == p0))[0]!.id
    let p2BribedId := (g.battlefield.filter (fun (o : GameObject) => o.name == "Phase14 Bribed Bear"))[0]!.id
    let g := g.createEffect (.control p0HeroId p1 (untilSourceLeaves := some p1OwnId)) (cause := some testCause)
    let g := g.registerDelayedTrigger { controller := p1, source := none, kind := .onAttackThisTurn Effect.triggerPumpTargetPerPlains, cause := testCause }
    let gAfter := mustApply g p1 .concede
    let ok :=
      (gAfter.player p1).lost &&
      (gAfter.player p1).leftTheGame &&
      !gAfter.over &&
      (gAfter.findObject? p1OwnId).all (fun (o : GameObject) => !o.isOnBattlefield) &&
      (gAfter.findObject? p0HeroId).any (fun (o : GameObject) => o.isOnBattlefield && gAfter.controllerOf o == some p0) &&
      (gAfter.findObject? (gAfter.followMoved p2BribedId)).any (fun (o : GameObject) => o.zone == Zone.exile) &&
      !gAfter.delayedTriggers.any (fun (dt : DelayedTrigger) => dt.controller == p1)
    (gAfter, ok)
  let concedeCleanupOk :=
    concedeSubOk &&
    Game.replayEvents gConcedeAfter.events == gConcedeAfter &&
    allRulesEventsClassified gConcedeAfter
  mustHold "concedeCleanupOk" concedeCleanupOk

#guard
  -- 9. Multi-kind `proliferateTarget` CR 616.1 pause chaining & deferred `.proliferated` event.
  let prolifWatcherDef : CardDef := {
    bear with
    name := "Phase14 Prolif Watcher"
    triggeredAbilities := #[
      TriggeredAbility.ofPattern (.playerAction .you .proliferate)
        (Instruction.gainLifeFixed 1)
    ]
  }
  let (gProlifP1, gProlifP2, gProlifDone, prolifSubOk) :=
    let g0 := addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) samsonDef14 me me) prolifWatcherDef me me
    let bId := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Event Bear"))[0]!.id
    let docId := (g0.battlefield.filter (fun (o : GameObject) => o.name == "Phase14 Doc Samson"))[0]!.id
    let g0 := g0.record (GameEvent.counters g0.turnNumber (some me) (g0.snapshot (g0.object! bId)) .plusOnePlusOne 1 (cause := testCause))
    let g0 := g0.record (GameEvent.counters g0.turnNumber (some me) (g0.snapshot (g0.object! bId)) .shield 1 (cause := testCause))
    let idDocPlus : ReplacementId := { kind := .extraCounterOnPermanents, object := some docId, counterKind := some .plusOnePlusOne }
    let idDbl : ReplacementId := { kind := .multiplyCountersPut, object := some docId }
    let dblSpec : ReplacementSpec := {
      id := idDbl
      source := some docId
      controller := some me
      affectedPlayer := me
      kind := .modifyCountersPut (some bId) none 0 2
    }
    let g0 := g0.createEffect (.replacement dblSpec) (cause := some testCause)
    let preEvIdx := g0.events.size
    let hasProlifSince (g : Game) : Bool :=
      (g.events.extract preEvIdx g.events.size).any (fun e =>
        match e.change with
        | .rules (.player (.proliferated ..)) => true
        | _ => false)
    let gP1 := g0.proliferateTarget me #[Target.permanent bId]
    -- Prompt 1 (+1/+1): choose Doc Samson (+1) first, then *2 => (1 + 1) * 2 = 4 added (total 5).
    let gP2 := mustApply gP1 me (.chooseReplacement idDocPlus)
    -- Prompt 2 (.shield): choose *2 first, then Doc Samson (+1) => (1 * 2) + 1 = 3 added (total 4).
    let gDone := mustApply gP2 me (.chooseReplacement idDbl)
    let ok :=
      (match gP1.pending with | Pending.chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
      !hasProlifSince gP1 &&
      gP1.waitingTriggers.isEmpty &&
      gP1.stack.isEmpty &&
      (gP1.object! bId).status.plusOnePlusOne == 1 &&
      (gP1.object! bId).status.shield == 1 &&
      (match gP2.pending with | Pending.chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
      !hasProlifSince gP2 &&
      gP2.waitingTriggers.isEmpty &&
      gP2.stack.isEmpty &&
      (gP2.object! bId).status.plusOnePlusOne == 5 &&
      (gP2.object! bId).status.shield == 1 &&
      gDone.pending == .none &&
      hasProlifSince gDone &&
      (gDone.object! bId).status.plusOnePlusOne == 5 &&
      (gDone.object! bId).status.shield == 4 &&
      gDone.stack.size == 1
    (gP1, gP2, gDone, ok)
  let proliferateTargetPauseOk :=
    prolifSubOk &&
    [gProlifP1, gProlifP2, gProlifDone].all (fun g =>
      Game.replayEvents g.events == g && allRulesEventsClassified g)
  mustHold "proliferateTargetPauseOk" proliferateTargetPauseOk

end Part2cG2


end Mtg.Engine.EventTests
