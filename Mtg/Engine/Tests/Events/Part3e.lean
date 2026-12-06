import Mtg.Engine.Agent
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase20EventAlignment

def opp20 : PlayerId := ⟨1⟩

private def mkThreePlayer20 (_seed : UInt64 := 0) : Game := miniThreePlayer

private def mkTwoHeadedGiant20 (_seed : UInt64 := 0) : Game := miniTwoHeadedGiant

-- 1. Unified CR 303.4f–g,i `.asEntersAttachAura` across multi-card (`returnLinkedExile`),
--    token (`createToken`), CR 616.1c–d (`entersAsCopy` / `entersBackFaceUp`) Aura entries,
--    and Adventure spell copies (`obj.isCopy` ceasing to exist on `.stack` without `.playPermission`, CR 704.5e / 707.10 / 716.3d).
namespace Part3G37

private def testAura20 : CardDef := aura "Phase20 Aura" (ManaCost.ofColor .green) "Enchant creature"

private def auraTokenDef20 : CardDef := { testAura20 with name := "Phase20 Aura Token", isToken := true }

-- 1a. Multi-card `returnLinkedExile`: returning an Aura + a creature simultaneously when 2 hosts exist prompts `.asEntersAttachAura`!
private def gRet0 : Game :=
  addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero opp20 opp20)
    { bear with name := "Phase20 Jailer" } me me

private def hostA := (gRet0.battlefield.filter (·.name == bear.name))[0]!.id

private def hostB := (gRet0.battlefield.filter (·.name == hero.name))[0]!.id

private def jailerId := (gRet0.battlefield.filter (·.name == "Phase20 Jailer"))[0]!.id

private def gRet1 : Game := insertObject (insertObject gRet0 testAura20 me .exile) { bear with name := "Phase20 Returned Bear" } me .exile

private def exAuraId := (gRet1.objects.filter (fun o => o.name == "Phase20 Aura" && o.zone == .exile))[0]!.id

private def exBearId := (gRet1.objects.filter (fun o => o.name == "Phase20 Returned Bear" && o.zone == .exile))[0]!.id

private def gRet2 : Game := gRet1.changeObject jailerId (.linkedExile #[exAuraId, exBearId])

private def gRetPrompt : Game := gRet2.returnLinkedExileMoves (gRet2.object! jailerId).linkedExile

private def gRetDone : Game :=
  match gRetPrompt.pending with
  | .chooseReplacement _ cs =>
    let pick := cs.find? (fun r => r.kind == .asEntersAttachAura hostB) |>.getD cs[0]!
    mustApply gRetPrompt me (.chooseReplacement pick)
  | _ => gRetPrompt

-- 1b. Token Aura via `createToken`: 0 hosts -> does NOT enter `.battlefield`; 2 hosts -> prompts `.asEntersAttachAura`!
private def _h14 := miniAfterDraw.createToken me auraTokenDef20 (cause := some testCause)
private def gTokZero := _h14.1

private def gTokTwo0 : Game := addPermanent (addPermanent miniAfterDraw bear me me) hero opp20 opp20

private def tokHostB := (gTokTwo0.battlefield.filter (·.name == hero.name))[0]!.id

private def _h17 := gTokTwo0.createToken me auraTokenDef20 (cause := some testCause)
private def gTokPrompt := _h17.1

private def gTokDone : Game :=
  match gTokPrompt.pending with
  | .chooseReplacement _ cs =>
    let pick := cs.find? (fun r => r.kind == .asEntersAttachAura tokHostB) |>.getD cs[0]!
    mustApply gTokPrompt me (.chooseReplacement pick)
  | _ => gTokPrompt

-- 1c. CR 616.1c–d: non-Aura entering as a copy of `testAura20` (and DFC entering back-face-up as Aura) prompts `.asEntersAttachAura`!
private def gCopyAura0 : Game :=
  (insertObject gTokTwo0 bear me (.hand me)).createEffect
    (.replacement { id := { kind := .entersAsCopy }, affectedPlayer := me, kind := .entersAsCopy none testAura20 } .untilEndOfTurn)
    (cause := some testCause)

private def handBearId := (gCopyAura0.player me).hand.back!

private def _h22 := gCopyAura0.putOntoBattlefield handBearId me (cause := some testCause)
private def gCopyAuraPrompt := _h22.1

private def gCopyAuraDone : Game :=
  match gCopyAuraPrompt.pending with
  | .chooseReplacement _ cs =>
    let pick := cs.find? (fun r => r.kind == .asEntersAttachAura hostA) |>.orElse
      (fun _ => cs.find? (fun r => r.kind == .asEntersAttachAura tokHostB)) |>.getD cs[0]!
    mustApply gCopyAuraPrompt me (.chooseReplacement pick)
  | _ => gCopyAuraPrompt

private def dfcBackAura : CardDef := { bear with name := "Phase20 Front Creature", otherFace := some testAura20 }

private def gBackZero0 : Game :=
  (insertObject miniAfterDraw dfcBackAura me (.graveyard me)).createEffect
    (.replacement { id := { kind := .entersBackFaceUp }, affectedPlayer := me, kind := .entersBackFaceUp none } .untilEndOfTurn)
    (cause := some testCause)

private def backGyId := (gBackZero0.player me).graveyard.back!

private def _h27 := gBackZero0.putOntoBattlefield backGyId me (cause := some testCause)
private def gBackZeroDone := _h27.1

#guard
  let retPromptOk :=
    match gRetPrompt.pending with
    | .chooseReplacement p cs =>
      p == me && cs.any (fun r => r.kind == .asEntersAttachAura hostB)
    | _ => false
  let multiReturnAuraOk : Bool :=
    retPromptOk &&
    gRetDone.pending == .none &&
    gRetDone.battlefield.any (fun o => o.name == "Phase20 Aura" && o.attachedTo == some hostB) &&
    gRetDone.battlefield.any (fun o => o.name == "Phase20 Returned Bear")
  let tokenAuraOk : Bool :=
    !gTokZero.battlefield.any (·.name == "Phase20 Aura Token") &&
    (match gTokPrompt.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gTokDone.battlefield.any (fun o => o.name == "Phase20 Aura Token" && o.attachedTo == some tokHostB)
  let copyAndBackAuraOk : Bool :=
    (match gCopyAuraPrompt.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gCopyAuraDone.battlefield.any (fun o => o.name == "Phase20 Aura" && o.attachedTo.isSome) &&
    (gBackZeroDone.object! backGyId).zone == .graveyard me &&
    !gBackZeroDone.battlefield.any (·.name == "Phase20 Aura")
  mustHold "1a.multiReturnAuraOk" multiReturnAuraOk &&
  mustHold "1b.tokenAuraOk" tokenAuraOk &&
  mustHold "1c.copyAndBackAuraOk" copyAndBackAuraOk

#guard
  -- 1d. Adventure spell copy (`obj.isCopy == true`) resolving ceases to exist on `.stack` without `.playPermission` (CR 704.5e / 707.10 / 716.3d)!
  let advSpellFace : SubFace := {
    kind := .adventure
    name := "Phase20 Adv Instant"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let advCardDef : CardDef := { bear with name := "Phase20 Adventurer", subFaces := #[advSpellFace] }
  let gAdv0 : Game := insertObject miniAfterDraw advCardDef me (.hand me)
  let advHandId := (gAdv0.player me).hand.back!
  let gAdvCast : Game := mustApply gAdv0 me (.castAdventure advHandId)
  let origAdvObj := gAdvCast.object! gAdvCast.stack.back!.objectId
  let (gAdvCopied, copyAdvId?) := gAdvCast.copyStackSpellWithId origAdvObj me
  let copyAdvId := copyAdvId?.getD ⟨0⟩
  let preCopyResEffects := gAdvCopied.activeEffects.size
  let gAdvCopyResolved : Game := gAdvCopied.resolveTop
  let gAdvOrigResolved : Game := gAdvCopyResolved.resolveTop
  let adventureCopyOk : Bool :=
    copyAdvId?.isSome &&
    (gAdvCopyResolved.findObject? copyAdvId).isNone &&
    gAdvCopyResolved.activeEffects.size == preCopyResEffects &&
    gAdvOrigResolved.objects.any (fun o => o.name == "Phase20 Adventurer" && o.zone == .exile && (gAdvOrigResolved.playPermission o).isSome)
  mustHold "1d.adventureCopyOk" adventureCopyOk &&
  mustHold "1.replay" ([gRetPrompt, gRetDone, gTokZero, gTokPrompt, gTokDone, gCopyAuraPrompt, gCopyAuraDone, gBackZeroDone, gAdvCopied, gAdvCopyResolved, gAdvOrigResolved].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G37

-- 2. CR 607.2a `leaveTriggerExile` vs CR 610.3 `linkedExile` (`exileSearchedLinkedLoop`),
--    departed-source LKI on `onLeaveReturnExiled`, `returnLinkedExileToHand`, and Currency Converter `.currencyReturn`.
#guard
  -- 2a. `exileSearchedLinkedLoop` stores `leaveTriggerExile` (NOT `linkedExile`), so source departure does NOT auto-return onto `.battlefield`!
  let gEx0 : Game := addPermanent (insertObject miniAfterDraw plains me (.library me)) { name := "Phase20 Saga Box", types := #[.enchantment] } me me
  let sagaSrcId := (gEx0.battlefield.filter (·.name == "Phase20 Saga Box"))[0]!.id
  let libPlainsId := (gEx0.player me).library.back!
  let gEx1 : Game := gEx0.exileSearchedLinkedLoop me #[libPlainsId] (some sagaSrcId) (cause := some testCause)
  let exPlainsId := (gEx1.objects.filter (fun o => o.name == plains.name && o.zone == .exile))[0]!.id
  let sagaObj1 := gEx1.object! sagaSrcId
  let (gSagaGone, _) := gEx1.move sagaSrcId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let leaveTriggerVsLinkedOk : Bool :=
    sagaObj1.leaveTriggerExile == #[exPlainsId] &&
    sagaObj1.linkedExile.isEmpty &&
    (gSagaGone.object! exPlainsId).zone == .exile &&
    !gSagaGone.battlefield.any (·.name == plains.name)

  -- 2b. Departed-source LKI: `returnLinkedExileToHand (some sagaSrcId)` & Currency Converter `.currencyReturn` find exiled cards after source departed!
  let gHandAfterDepart : Game := gSagaGone.applyEffect me Effect.chapterReturnLinkedExileToHand #[] (sourceId := some sagaSrcId)
  let gCur0 : Game := addPermanent (insertObject miniAfterDraw plains me (.graveyard me)) { name := "Phase20 Currency Box", types := #[.artifact] } me me
  let curSrcId := (gCur0.battlefield.filter (·.name == "Phase20 Currency Box"))[0]!.id
  let gyPlainsId := (gCur0.player me).graveyard.back!
  let gCur1 : Game := gCur0.exileSearchedLinkedLoop me #[gyPlainsId] (some curSrcId) (cause := some testCause)
  let curExId := (gCur1.objects.filter (fun o => o.name == plains.name && o.zone == .exile))[0]!.id
  let (gCurDeparted, _) := gCur1.move curSrcId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let gCurResolved : Game :=
    gCurDeparted.withResolvingContext (some curSrcId) me fun g =>
      g.applyAbilityEffect me currencyConverter.activatedAbilities[1]!.effect #[] (some curSrcId)
  let departedSagaAndCurrencyOk : Bool :=
    (gHandAfterDepart.player me).hand.any (fun id => (gHandAfterDepart.object! id).name == plains.name) &&
    !(gCurResolved.objects.any (fun o => o.id == curExId && o.zone == .exile)) &&
    gCurResolved.battlefield.any (fun o => gCurResolved.hasSubtype o .treasure)

  -- 2c. `onLeaveReturnExiled` reconstructs `leaveTriggerExile` via LKI when `sourceId` has already moved to `.graveyard`!
  let gFh0 : Game := addPermanent (addPermanent miniAfterDraw { bear with name := "Phase20 Hunter" } me me) hero opp20 opp20
  let hunterId := (gFh0.battlefield.filter (·.name == "Phase20 Hunter"))[0]!.id
  let huntedObj := (gFh0.battlefield.filter (·.name == hero.name))[0]!
  let gFh1 : Game := gFh0.exileSearchedLinkedLoop me #[huntedObj.id] (some hunterId) (cause := some testCause)
  let (gFhDead, _) := gFh1.move hunterId (.graveyard me) none (verb := some .destroy) (cause := some testCause)
  let gFhReturned : Game :=
    gFhDead.withResolvingContext (some hunterId) me fun g =>
      g.applyTriggeredAbility me .onLeaveReturnExiled (some hunterId)
  let departedHunterLkiOk : Bool :=
    !gFhDead.battlefield.any (·.name == hero.name) &&
    gFhReturned.battlefield.any (fun o => o.name == hero.name && o.controller == some opp20)

  mustHold "2a.leaveTriggerVsLinkedOk" leaveTriggerVsLinkedOk &&
  mustHold "2b.departedSagaAndCurrencyOk" departedSagaAndCurrencyOk &&
  mustHold "2c.departedHunterLkiOk" departedHunterLkiOk &&
  mustHold "2.replay" ([gEx1, gSagaGone, gHandAfterDepart, gCur1, gCurDeparted, gCurResolved, gFh1, gFhDead, gFhReturned].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 3. `finishConcedePriority` `hasWaitingTriggers` & active-prompt preservation across `concede`,
--    `afterWardResolved` post-ward continuation chaining, and CR 122.1c SBA shield-counter destruction & CR 800.4a departure guards.
#guard
  -- 3a. Active prompt (`Pending.scry`) on `⟨0⟩` is preserved when `⟨1⟩` concedes in 3-player game,
  --     and a `WaitingTrigger` queued on `⟨0⟩` when `⟨2⟩` concedes is flushed onto `g.stack` by `finishConcedePriority`!
  let g3p0 : Game := mkThreePlayer20 301
  let g3pScry : Game := g3p0.beginScry ⟨0⟩ 1
  let g3pAfterConcedePrompt : Game := g3pScry.concede ⟨1⟩
  let promptPreservedOk : Bool :=
    match g3pAfterConcedePrompt.pending with
    | .scry p _ _ => p == ⟨0⟩
    | _ => false
  let diesWatcher : CardDef := {
    bear with
    name := "Phase20 Dies Watcher"
    triggeredAbilities := #[.onEnterDraw 1]
  }
  let g3pTrig0 : Game := addPermanent (addPermanent (mkThreePlayer20 302) diesWatcher ⟨0⟩ ⟨0⟩) bear ⟨0⟩ ⟨2⟩
  -- Give `⟨2⟩` priority and queue a waiting trigger before `⟨2⟩` concedes so `finishConcedePriority` sees `hasWaitingTriggers`:
  let watcherObj := (g3pTrig0.battlefield.filter (·.name == "Phase20 Dies Watcher"))[0]!
  let wtConcede : WaitingTrigger := {
    controller := ⟨0⟩
    source := watcherObj
    ability := .onEnterDraw 1
    pattern := .thisLeaves
    checked := true
    eventCause := testCause
  }
  let g3pTrig1 : Game := (g3pTrig0.change (.priority ⟨2⟩)).recordReflexiveTrigger wtConcede
  let g3pTrigConceded : Game := g3pTrig1.concede ⟨2⟩
  let concedeFlushedTriggersOk : Bool :=
    !g3pTrigConceded.hasWaitingTriggers &&
    g3pTrigConceded.stack.size == 1

  -- 3b. `afterWardResolved` / `finishWardAndDrain`: declining `.payWard` drains an outer `pendingReplacement` continuation!
  let wardTargetDef : CardDef := { bear with name := "Phase20 Ward Host", keywords := #[.ward (CostSpec.ofGeneric 2)] }
  let gWd0 : Game := addPermanent (insertObject miniAfterDraw { lightningBolt with manaCost := ManaCost.empty } me (.hand me)) wardTargetDef opp20 opp20
  let wdHostId := (gWd0.battlefield.filter (·.name == "Phase20 Ward Host"))[0]!.id
  let wdBoltId := (gWd0.player me).hand.back!
  let gWdCast : Game := mustApply (mustApply gWd0 me (.cast wdBoltId)) me (.target (Target.permanent wdHostId))
  let wdTrigEntry := gWdCast.stack.back!
  let gWdPrompt0 : Game := gWdCast.resolveTop
  -- Push a post-ward log continuation into `outerPendingReplacements` and verify declining ward drains it!
  let gWdPrompt : Game := gWdPrompt0.change (.pushTask (.work (.logMessage "Phase20 post-ward continuation ran")))
  let gWdDeclined : Game := mustApply gWdPrompt me .decline
  let wardContinuationOk : Bool :=
    (gWdCast.object! wdTrigEntry.objectId).triggeredAbility.isSome &&
    gWdDeclined.pending == .none &&
    gWdDeclined.tasks.isEmpty &&
    gWdDeclined.log.any (·.contains "Phase20 post-ward continuation ran")

  -- 3c. CR 122.1c SBA shield-counter destruction & CR 800.4a damage/life departure guards!
  let gSh0 : Game := addPermanent miniAfterDraw bear me me
  let shBearId := (gSh0.battlefield.filter (·.name == bear.name))[0]!.id
  let gSh1 : Game :=
    (gSh0.recordPutCounters shBearId .shield 1 (some me) (cause := some testCause)).record
      (GameEvent.damageMarked gSh0.turnNumber shBearId 2 (cause := testCause))
  let preSbaIdx := gSh1.events.size
  let gShAfterSba : Game := gSh1.checkSBA
  let sbaSlice := gShAfterSba.events.extract preSbaIdx gShAfterSba.events.size
  let shieldRemovedIdx? := sbaSlice.findIdx? fun e =>
    match e.change with
    | .rules (.permanent (.counters _ .shield (.removed 1) _)) => true
    | _ => false
  let destroyedIdx? := sbaSlice.findIdx? fun e =>
    match e.change with
    | .rules (.zone (.moved before _ .battlefield (.graveyard _) .destroy _ _ _)) => before.id == some shBearId
    | _ => false
  -- Departure guards on `gainLife`, `loseLife`, `setLife`, `dealDamageToPlayer`:
  let gDep0 : Game := (mkThreePlayer20 303).concede ⟨2⟩
  let preDepEvs := gDep0.events.size
  let gDepAfter : Game :=
    (((gDep0.gainLife ⟨2⟩ 5 (cause := some testCause)).loseLife ⟨2⟩ 3 (cause := some testCause)).setLife
      ⟨2⟩ 10 "set departed" (cause := some testCause)).dealDamageToPlayer ⟨2⟩ 4 (cause := some testCause)
  let sbaShieldAndDepartedLifeOk : Bool :=
    (match shieldRemovedIdx?, destroyedIdx? with | some si, some di => si < di | _, _ => false) &&
    gShAfterSba.log.any (·.contains "A shield counter is removed") &&
    gDepAfter.events.size == preDepEvs

  mustHold "3a.promptPreservedOk" promptPreservedOk &&
  mustHold "3a.concedeFlushedTriggersOk" concedeFlushedTriggersOk &&
  mustHold "3b.wardContinuationOk" wardContinuationOk &&
  mustHold "3c.sbaShieldAndDepartedLifeOk" sbaShieldAndDepartedLifeOk &&
  mustHold "3.replay" ([g3pAfterConcedePrompt, g3pTrigConceded, gWdDeclined, gShAfterSba, gDepAfter].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 4. CR 601.2b,f,g pre-stack zone cost calculation (`announceX`), `payLife > 0` mana-ability window,
--    `Casting.canCast` (`payLifeEqualManaValue` & `cosmicAwarenessFlash`), and `forObject` provenance.
#guard
  -- 4a. Casting an `{X}{R}` spell from `.exile` while controlling `costReductionNotFromHand := 2`:
  --     `announceX` with `X = 2` evaluates `applyCastCostReductions` against `prop.original.zone == .exile` so `{2}{R}` reduces to `{R}`!
  let reducerDef : CardDef := { bear with name := "Phase20 Exile Reducer", staticAbilities := #[.costReductionNotFromHand 2] }
  let xBurnDef : CardDef := {
    name := "Phase20 X Burn"
    manaCost := { symbols := #[.x, .colored .red] }
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let gExX0 : Game :=
    (addPermanent (insertObject miniAfterDraw xBurnDef me .exile) reducerDef me me).addMana
      me (.colored .red) 1 (cause := some testCause)
  let exBurnId := (gExX0.objects.filter (fun o => o.name == "Phase20 X Burn" && o.zone == .exile))[0]!.id
  let gExX1 : Game := gExX0.createEffect (.playPermission exBurnId { player := me } 1) (cause := some testCause)
  let gExXCast : Game := mustApply gExX1 me (.cast exBurnId)
  let gExXChosen : Game := mustApply gExXCast me (.chooseX 2)
  let gExXPaid : Game := mustApply gExXChosen me .pay
  let preStackZoneCostOk : Bool :=
    gExXPaid.pending == .none &&
    gExXPaid.stack.size == 1 &&
    (gExXPaid.object! gExXPaid.stack.back!.objectId).chosenX == some 2

  -- 4b. `payLifeEqualManaValue` (`canCast` respects `lifeLocked` / `life < mv`; targeted cast opens `.activateManaAbilities` window and records `forObject`)
  --     & `cosmicAwarenessFlash` checks departed opponents while excluding 2HG teammates!
  let twoMvPingDef : CardDef := {
    lightningBolt with
    name := "Phase20 TwoMV Ping"
    manaCost := ManaCost.ofGeneric 2
  }
  let gLifeCast0 : Game := insertObject miniAfterDraw twoMvPingDef me .exile
  let lifePingId := (gLifeCast0.objects.filter (fun o => o.name == "Phase20 TwoMV Ping" && o.zone == .exile))[0]!.id
  let gLifeCast1 : Game := gLifeCast0.createEffect (.playPermission lifePingId { player := me, payLifeEqualManaValue := true } 1) (cause := some testCause)
  let gLifeLocked : Game := gLifeCast1.createEffect (.lifeCantChange me) (cause := some testCause)
  let gLifeTarget : Game := mustApply (mustApply gLifeCast1 me (.cast lifePingId)) me (.target (Target.player opp20))
  let openedPayWindow := gLifeTarget.pending == .activateManaAbilities me
  let stackedPingId := gLifeTarget.proposedSpell.map (·.spellId) |>.getD ⟨0⟩
  let gLifePaid : Game := mustApply gLifeTarget me .pay
  let lifeCostHasForObj := gLifePaid.events.any fun e =>
    match e.change, e.cause? with
    | .rules (.life (.lost p 2 false false)), some (.costPayment .life q (some oid)) =>
      p == me && q == me && oid == stackedPingId
    | _, _ => false
  -- `cosmicAwarenessFlash`:
  let flashGrantDef : CardDef := {
    name := "Phase20 Cosmic Grant"
    types := #[.enchantment]
    staticAbilities := #[StaticAbility.flashIfOpponentCastThisTurn]
  }
  let gFlash2hg0 : Game := addPermanent mkTwoHeadedGiant20 flashGrantDef ⟨0⟩ ⟨0⟩
  let gFlash2hgMateCast : Game :=
    let g := insertObject gFlash2hg0 { lightningBolt with manaCost := ManaCost.empty } ⟨1⟩ (.hand ⟨1⟩)
    let cid := (g.player ⟨1⟩).hand.back!
    mustApply (mustApply (g.change (.priority ⟨1⟩)) ⟨1⟩ (.cast cid)) ⟨1⟩ (.target (Target.player ⟨2⟩))
  let gFlash3p0 : Game := addPermanent (mkThreePlayer20 402) flashGrantDef ⟨0⟩ ⟨0⟩
  let gFlash3pOppCast : Game :=
    let g := insertObject gFlash3p0 { lightningBolt with manaCost := ManaCost.empty } ⟨2⟩ (.hand ⟨2⟩)
    let cid := (g.player ⟨2⟩).hand.back!
    (mustApply (mustApply (g.change (.priority ⟨2⟩)) ⟨2⟩ (.cast cid)) ⟨2⟩ (.target (Target.player ⟨1⟩))).concede ⟨2⟩
  let lifeCastAndFlashOk : Bool :=
    gLifeCast1.canCast me (gLifeCast1.object! lifePingId) &&
    !gLifeLocked.canCast me (gLifeLocked.object! lifePingId) &&
    openedPayWindow &&
    lifeCostHasForObj &&
    !gFlash2hgMateCast.cosmicAwarenessFlash ⟨0⟩ &&
    gFlash3pOppCast.cosmicAwarenessFlash ⟨0⟩

  -- 4c. Optional mana payment in `ResolutionChoices` (`chooseBool` with mana cost) threads `forObject := some srcId`!
  let gMayPay0 : Game :=
    (addPermanent miniAfterDraw hero me me).addMana me (.colored .red) 1 (cause := some testCause)
  let mpHeroId := (gMayPay0.battlefield.filter (·.name == hero.name))[0]!.id
  let preMpEvs := gMayPay0.events.size
  let gMayPayDone : Game :=
    gMayPay0.withResolvingContext (some mpHeroId) me fun g =>
      let gPrompt := (g.chainTask (.interp {
        ctx := { controller := me, sourceId := some mpHeroId }
        queue := #[]
        stack := #[.onBoolChoice (Instruction.gainLifeFixed 1) .noop] })).change
        (.pending (.resolutionChoice me (.chooseBool "may pay {R}"
          (cost? := some (CostSpec.ofMana ⟨#[.colored .red]⟩))
          (sourceId := some mpHeroId))))
      match gPrompt.answerResolutionChoice me .accept with
      | .ok g' => g'
      | .error e => panic! e
  let manaSpentForObjOk := (gMayPayDone.events.extract preMpEvs gMayPayDone.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.player (.manaSpent p _ (some oid))), some (.costPayment .mana q (some oid2)) =>
      p == me && q == me && oid == mpHeroId && oid2 == mpHeroId
    | _, _ => false

  mustHold "4a.preStackZoneCostOk" preStackZoneCostOk &&
  mustHold "4b.lifeCastAndFlashOk" lifeCastAndFlashOk &&
  mustHold "4c.manaSpentForObjOk" manaSpentForObjOk &&
  mustHold "4.replay" ([gExXPaid, gLifeLocked, gLifeTarget, gLifePaid, gFlash2hgMateCast, gFlash3pOppCast, gMayPayDone].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 5. Modal `.activatedAbility` `CastEvent.announced`, non-ability modal spell `resolvingModes` cleanup,
--    and `!wt.checked` multi-copy (`prowessTriggers`) `TriggerQueueEvent.triggered`.
#guard
  -- 5a. Modal activated ability emits exactly one `CastEvent.announced` with `modes := #[1]` and respects `sourceId` protection in `modeIsChoosable`!
  let modalActDef : CardDef := {
    name := "Phase20 Modal Rod"
    manaCost := ManaCost.ofColor .red
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.mkModal CostSpec.empty #[
      {
        targets := .creature
        body := Instruction.tap (.target 0)
      },
      {
        body := Instruction.drawFixed 1
      }
    ]]
  }
  let protRedBear : CardDef := {
    bear with
    name := "Phase20 ProtRed Bear"
    keywords := #[.protection (.color (.literal .red))]
  }
  -- Only creature on battlefield has protection from red, so Mode 0 is unchoosable for `modalActDef` (`sourceId`), while Mode 1 is choosable!
  let gModAct0 : Game := addPermanent (addPermanent miniAfterDraw modalActDef me me) protRedBear opp20 opp20
  let rodId := (gModAct0.battlefield.filter (·.name == "Phase20 Modal Rod"))[0]!.id
  let preActIdx := gModAct0.events.size
  let gModAct1 : Game := mustApply gModAct0 me (.activate rodId 0)
  let mode0Rejected := !(gModAct1.apply me (.chooseMode 0)).isOk
  let gModActChosen : Game := mustApply gModAct1 me (.chooseMode 1)
  let actAnnouncedModes := (gModActChosen.events.extract preActIdx gModActChosen.events.size).filterMap fun e =>
    match e.change with
    | .rules (.cast (.announced _ ms _ _)) => some ms
    | _ => none
  let modalActivatedOk : Bool :=
    mode0Rejected &&
    actAnnouncedModes == #[#[1]] &&
    gModActChosen.stack.size == 1

  -- 5b. Non-ability modal spell clears `g.resolvingModes` after resolution!
  let modalSorcery20 : CardDef := {
    name := "Phase20 Modal Sorcery"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some {
      effect := { body := .chooseModes { modes := #[
        { body := Instruction.drawFixed 1 },
        { body := Instruction.gainLifeFixed 2 }
      ] } }
    }
  }
  let gModSp0 : Game := insertObject miniAfterDraw modalSorcery20 me (.hand me)
  let modSpId := (gModSp0.player me).hand.back!
  let gModSpStacked : Game := mustApply (mustApply gModSp0 me (.cast modSpId)) me (.chooseMode 0)
  let gModSpResolved : Game := gModSpStacked.resolveTop
  let resolvingModesClearedOk : Bool :=
    gModSpResolved.resolvingModes.isNone &&
    gModSpResolved.stack.isEmpty

  -- 5c. Double prowess (`prowessInstances := 2`) emits 2 `TriggerQueueEvent.triggered` events!
  let dblProwessDef : CardDef := {
    (creature "Phase20 Twin Monk" ManaCost.empty #[.monk] 1 2 (keywords := #[Keyword.prowess])) with
    keywords := #[Keyword.prowess, Keyword.prowess]
  }
  let gProw0 : Game := addPermanent (insertObject miniAfterDraw modalSorcery20 me (.hand me)) dblProwessDef me me
  let monkId := (gProw0.battlefield.filter (·.name == "Phase20 Twin Monk"))[0]!.id
  let prowSpId := (gProw0.player me).hand.back!
  let preProwIdx := gProw0.events.size
  let gProwCast : Game := mustApply (mustApply gProw0 me (.cast prowSpId)) me (.chooseMode 1)
  let prowTriggeredCount := (gProwCast.events.extract preProwIdx gProwCast.events.size).filter (fun e =>
    match e.change with
    | .rules (.triggerQueue (.triggered s _ _ _)) => s.id == some monkId
    | _ => false) |>.size
  let doubleProwessTriggeredOk : Bool := prowTriggeredCount == 2

  mustHold "5a.modalActivatedOk" modalActivatedOk &&
  mustHold "5b.resolvingModesClearedOk" resolvingModesClearedOk &&
  mustHold "5c.doubleProwessTriggeredOk" doubleProwessTriggeredOk &&
  mustHold "5.replay" ([gModActChosen, gModSpStacked, gModSpResolved, gProwCast].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 6. CR 707.10c `.copySourceSpellXTimes`, `.damageUpToOneAndPlayer` skipped-slot indexing,
--    `Targeting.spellPaidTeamwork` isolation, and CR 701.14b fight/target legality.
#guard
  -- 6a. `copyThisSpellXTimesThenDamage` cast with `X = 2` creates 2 stack copies and offers `.newTargetsForCopies` for both!
  let pbbDef20 : CardDef := {
    name := "Phase20 Barrage"
    manaCost := { symbols := #[.x, .colored .red, .colored .red] }
    types := #[.sorcery]
    triggeredAbilities := #[.onCastCopyThisSpellXTimes]
    spellAbility := some { effect := Effect.dealDamageToCreature 1 }
  }
  let gPbb0 : Game :=
    (addPermanent (addPermanent (insertObject miniAfterDraw pbbDef20 me (.hand me)) bear opp20 opp20) hero opp20 opp20).addMana
      me (.colored .red) 4 (cause := some testCause)
  let pbbHandId := (gPbb0.player me).hand.back!
  let oppBearId := (gPbb0.battlefield.filter (fun o => o.name == bear.name && gPbb0.controlledBy o opp20))[0]!.id
  let oppHeroId := (gPbb0.battlefield.filter (fun o => o.name == hero.name && gPbb0.controlledBy o opp20))[0]!.id
  let gPbbCast : Game :=
    mustApply (mustApply (mustApply (mustApply gPbb0 me (.cast pbbHandId)) me (.chooseX 2)) me (.target (Target.permanent oppBearId))) me .pay
  let gPbbTrigRes : Game := gPbbCast.resolveTop
  let gPbbRetargeted : Game :=
    mustApply (mustApply gPbbTrigRes me (.choosePermanents #[oppHeroId])) me .decline
  let copyXTimesOk : Bool :=
    (match gPbbTrigRes.pending with
     | .resolutionChoice p (.retargetStackObjects cs ..) => p == me && cs.size == 2
     | _ => false) &&
    gPbbRetargeted.pending == .none &&
    gPbbRetargeted.stack.size == 3

  -- 6b. Up-to-one + player damage with slot `0` skipped (`resolvingSkippedSlots := #[0]`) deals 2 damage to `opp20`!
  let upToOneAndPlEff : Effect := {
    targets := (.ofSlots #[
      { domain := .creatureOrPlaneswalker, count := .upTo 1 },
      .of .anyPlayer
    ])
    body := Instruction.dealDamageFixed (.both (.target 0) (.target 1)) 2
  }
  let gSkip0 : Game := addPermanent miniAfterDraw bear me me
  let skipSrcId := (gSkip0.battlefield.filter (·.name == bear.name))[0]!.id
  let oppPreLife := (gSkip0.player opp20).life
  let gSkip1 : Game :=
    gSkip0.withResolvingContext (some skipSrcId) me fun g =>
      (g.change (.resolvingSkippedSlots #[0])).applyAbilityEffect
        me upToOneAndPlEff #[Target.player opp20] (some skipSrcId)
  let skippedSlotDamageOk : Bool := (gSkip1.player opp20).life == oppPreLife - 2

  -- 6c. `Targeting.spellPaidTeamwork` returns `false` when an unrelated teamwork spell sits on `g.stack`, and `true` when retargeting a teamwork copy!
  let gTw0 : Game := insertObject miniAfterDraw bear me .stack (some me)
  let twSpId := (gTw0.objects.filter (fun o => o.name == bear.name && o.zone == .stack))[0]!.id
  let gTw1 : Game :=
    (gTw0.putStackEntry me twSpId).record
      (GameEvent.announced gTw0.turnNumber twSpId (costs := #[.teamwork #[⟨10⟩, ⟨11⟩]]))
  let gTwCopyPrompt : Game := gTw1.change (.pending (.resolutionChoice me (.retargetStackObjects #[twSpId])))
  let teamworkIsolationOk : Bool :=
    !gTw1.spellPaidTeamwork &&
    gTwCopyPrompt.spellPaidTeamwork

  -- 6d. CR 701.14b fight legality: non-creature artifact or hexproof opponent creature cannot fight!
  let nonCreatureArt : CardDef := { name := "Phase20 Relic", manaCost := ManaCost.empty, types := #[.artifact] }
  let hexOppDef : CardDef := { bear with name := "Phase20 Hex Fighter", keywords := #[Keyword.hexproof] }
  let gFg0 : Game := addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) nonCreatureArt opp20 opp20) hexOppDef opp20 opp20
  let myFighterId := (gFg0.battlefield.filter (fun o => o.name == bear.name && gFg0.controlledBy o me))[0]!.id
  let relicId := (gFg0.battlefield.filter (·.name == "Phase20 Relic"))[0]!.id
  let hexFighterId := (gFg0.battlefield.filter (·.name == "Phase20 Hex Fighter"))[0]!.id
  let fightEff : Effect := { targets := .creature, body := .damage (.fight .this (.target 0)) }
  let gFgRelic : Game := gFg0.applyAbilityEffect me fightEff #[Target.permanent relicId] (some myFighterId)
  let gFgHex : Game := gFg0.applyAbilityEffect me fightEff #[Target.permanent hexFighterId] (some myFighterId)
  let fightLegalityOk : Bool :=
    (gFgRelic.object! myFighterId).status.damage == 0 &&
    gFgRelic.log.back? == some "The target is no longer legal" &&
    (gFgHex.object! myFighterId).status.damage == 0 &&
    gFgHex.log.back? == some "The target is no longer legal"

  mustHold "6a.copyXTimesOk" copyXTimesOk &&
  mustHold "6b.skippedSlotDamageOk" skippedSlotDamageOk &&
  mustHold "6c.teamworkIsolationOk" teamworkIsolationOk &&
  mustHold "6d.fightLegalityOk" fightLegalityOk &&
  mustHold "6.replay" ([gPbbCast, gPbbTrigRes, gPbbRetargeted, gSkip1, gTw1, gTwCopyPrompt, gFgRelic, gFgHex].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 7. CR 508.8 combat-phase bound, empty-assigner `beginCombatDamageAssignment`,
--    player-only `attackTaxPerCreature`, `Agent.choose` `mustAttackIfAble`, and CR 506.5 / 810.7f `attackingAlone`.
namespace Part3G43

-- 7a. CR 508.8: token created attacking in `.beginningOfCombat` advances into `.declareBlockers` even when `declareAttackers #[]` declares 0;
--     and an extra `.combat` phase after a prior combat with attackers skips `.declareBlockers` when 0 attack in the extra combat!
private def gBoc0 : Game := miniAfterDraw.beginStep .beginningOfCombat

private def _h1 := gBoc0.createOneToken me bear (attacking := true) (cause := some testCause)
private def gBoc1 := _h1.1
private def bocTok := _h1.2

private def gBocExiled : Game := (gBoc1.move bocTok.id .exile none (cause := some testCause)).1

private def gBocDecl : Game := mustApply (mustApply gBocExiled me .pass) opp20 .pass

private def gBocZeroDecl : Game := mustApply gBocDecl me (.declareAttackers #[] none #[] #[])

private def gBocAfterDecl : Game := mustApply (mustApply gBocZeroDecl me .pass) opp20 .pass

-- Extra combat phase after a combat where `skBear` attacked (and was exiled before extra combat):
private def gExCb0 : Game := addPermanent miniAfterDraw { bear with keywords := #[Keyword.haste] } me me

private def exCbAtk := (gExCb0.battlefield.filter (·.name == bear.name))[0]!.id

private def gExCb1 : Game := mustApply (mustApply (gExCb0.beginStep .beginningOfCombat) me .pass) opp20 .pass

private def gExCb2 : Game := mustApply gExCb1 me (.declareAttackers #[exCbAtk] none #[] #[])

private def gExCb3 : Game := ((gExCb2.move exCbAtk .exile none (cause := some testCause)).1).record
  (GameEvent.extraPhaseAdded gExCb2.turnNumber .combat .current (cause := testCause))

-- Advance out of first combat into postcombat / extra combat `.declareAttackers`:
private def gExCbBlk : Game := mustApply (mustApply gExCb3 me .pass) opp20 .pass

private def gExCbDmg : Game := mustApply (mustApply gExCbBlk me .pass) opp20 .pass

private def gExCbEoc : Game := mustApply (mustApply gExCbDmg me .pass) opp20 .pass

private def gExCb2Boc : Game := mustApply (mustApply gExCbEoc me .pass) opp20 .pass

private def gExCb2Decl : Game := mustApply (mustApply gExCb2Boc me .pass) opp20 .pass

private def gExCb2Zero : Game := mustApply gExCb2Decl me (.declareAttackers #[] none #[] #[])

private def gExCb2After : Game := mustApply (mustApply gExCb2Zero me .pass) opp20 .pass

-- 7b. First-strike attacker (with no regular-damage assigners) deals damage in FS step and regular `.combatDamage` step grants priority without prompting!
private def fsHeroDef : CardDef := { bear with name := "Phase20 FS Hero", keywords := #[Keyword.firstStrike, Keyword.haste] }

private def gFs0 : Game := addPermanent miniAfterDraw fsHeroDef me me

private def fsId := (gFs0.battlefield.filter (·.name == "Phase20 FS Hero"))[0]!.id

private def gFs1 : Game := mustApply (mustApply (gFs0.beginStep .beginningOfCombat) me .pass) opp20 .pass

private def gFs2 : Game := mustApply gFs1 me (.declareAttackers #[fsId] none #[] #[])

private def gFsBlk : Game := mustApply (mustApply gFs2 me .pass) opp20 .pass

private def gFsBlkDone : Game := mustApply gFsBlk opp20 (.declareBlockers #[])

private def gFsDmg1 : Game := mustApply (mustApply gFsBlkDone me .pass) opp20 .pass

private def gFsDmg2 : Game := mustApply (mustApply gFsDmg1 me .pass) opp20 .pass

-- 7c. Player-only `attackTaxPerCreature` (attacking planeswalker is untaxed) & `Agent.choose` prioritizes `mustAttackIfAble`!
private def taxEnchDef : CardDef := {
  name := "Phase20 Tax Ench"
  types := #[.enchantment]
  staticAbilities := #[.creaturesCantAttackYouUnlessPayIfEnduringStory 2]
}

private def pwDef20 : CardDef := {
  name := "Phase20 Target PW"
  types := #[.planeswalker]
  loyalty := some 3
}

private def mustBearDef : CardDef := {
  bear with
  name := "Phase20 Must Bear"
  keywords := #[Keyword.haste]
  staticAbilities := #[.attacksEachCombatIfAble]
}

private def gTax0__s32 : Game :=
  (addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw { bear with keywords := #[Keyword.haste] } me me) mustBearDef me me) taxEnchDef opp20 opp20) pwDef20 opp20 opp20).record
    (GameEvent.gainedDesignation miniAfterDraw.turnNumber opp20 .enduringStory (cause := some testCause))

private def optAtkId := (gTax0__s32.battlefield.filter (fun o => o.name == bear.name && gTax0__s32.controlledBy o me))[0]!.id

private def mustAtkId := (gTax0__s32.battlefield.filter (·.name == "Phase20 Must Bear"))[0]!.id

private def oppPwId := (gTax0__s32.battlefield.filter (·.name == "Phase20 Target PW"))[0]!.id

private def gTax0 : Game := gTax0__s32.recordPutCounters oppPwId .loyalty 3 (some opp20) (cause := some testCause)

private def gTaxDecl : Game := mustApply (mustApply (gTax0.beginStep .beginningOfCombat) me .pass) opp20 .pass

private def gPwUntaxed : Game := mustApply gTaxDecl me (.declareAttackers #[optAtkId, mustAtkId] (some opp20) #[] #[some oppPwId, some oppPwId])

-- With Tomik (`planeswalkersAttackedByOneAtMost`) limiting `oppPwId` to 1 attacker and 0 mana in pool,
-- `Agent.choose` prioritizes `mustAtkId` (which `mustAttackIfAble`) over `optAtkId`!
private def tomikDef : CardDef := { bear with name := "Phase20 Tomik", staticAbilities := #[.planeswalkersAttackedByOneAtMost] }

private def gTomikDecl : Game := addPermanent gTaxDecl tomikDef opp20 opp20

-- 7d. CR 506.5 / 810.7f `attackingAlone`: in 2HG, when both `⟨0⟩` and teammate `⟨1⟩` control 1 attacking creature, neither attacks alone!
private def gAlone0 : Game := addPermanent (addPermanent mkTwoHeadedGiant20 { bear with keywords := #[Keyword.haste] } ⟨0⟩ ⟨0⟩) { hero with keywords := #[Keyword.haste] } ⟨1⟩ ⟨1⟩

private def a0 := (gAlone0.battlefield.filter (·.name == bear.name))[0]!.id

private def a1 := (gAlone0.battlefield.filter (·.name == hero.name))[0]!.id

private def gAloneOne : Game := gAlone0.markAttacking a0 (cause := some testCause)

private def gAloneBoth : Game := gAloneOne.markAttacking a1 (cause := some testCause)

#guard
  let combatPhaseBoundOk : Bool :=
    gBocAfterDecl.step == .declareBlockers &&
    gExCb2Boc.step.phase == .combat &&
    gExCb2Boc.step == .beginningOfCombat &&
    gExCb2After.step == .endOfCombat
  let fsEmptySecondStepOk : Bool :=
    gFsDmg1.step == .combatDamage &&
    gFsDmg1.pending == .none &&
    (gFsDmg1.player opp20).life == (gFs0.player opp20).life - 2 &&
    gFsDmg2.step == .combatDamage &&
    gFsDmg2.pending == .none &&
    (gFsDmg2.player opp20).life == (gFs0.player opp20).life - 2
  mustHold "7a.combatPhaseBoundOk" combatPhaseBoundOk &&
  mustHold "7b.fsEmptySecondStepOk" fsEmptySecondStepOk

#guard
  -- With 0 mana: attacking `opp20` directly fails, while attacking `oppPwId` with both creatures succeeds without paying tax!
  let directPlayerTaxed := !(gTaxDecl.apply me (.declareAttackers #[mustAtkId] (some opp20) #[] #[none])).isOk
  let agentPickedMust : Bool :=
    match Agent.choose gTomikDecl me with
    | some act =>
      match gTomikDecl.apply me act with
      | .ok gAfter => (gAfter.object! mustAtkId).status.attacking && !(gAfter.object! optAtkId).status.attacking
      | .error _ => false
    | none => false
  let taxAndAgentOk : Bool :=
    gTaxDecl.attackTaxPerCreature opp20 == 2 &&
    directPlayerTaxed &&
    (gPwUntaxed.object! mustAtkId).status.attackingPlaneswalker? == some oppPwId &&
    agentPickedMust
  let gDeclOne : Game :=
    match (gAlone0.beginStep .declareAttackers).declareAttackers ⟨0⟩ #[a0] with
    | .ok g => g
    | .error e => panic! e
  let isAlone (g : Game) (ctrl : PlayerId) (id : ObjectId) : Bool :=
    EvalExpr.evalObjectPred g { controller := ctrl } (.live (g.object! id)) (.combatRole .attackingAlone)
  let attackingAlone2hgOk : Bool :=
    isAlone gAloneOne ⟨0⟩ a0 &&
    isAlone gDeclOne ⟨0⟩ a0 &&
    !isAlone gAloneBoth ⟨0⟩ a0 &&
    !isAlone gAloneBoth ⟨1⟩ a1
  mustHold "7c.taxAndAgentOk" taxAndAgentOk &&
  mustHold "7d.attackingAlone2hgOk" attackingAlone2hgOk

#guard
  mustHold "7.replay" ([gBocAfterDecl, gExCb2After, gFsDmg1, gFsDmg2, gPwUntaxed, gTomikDecl, gAloneOne, gAloneBoth].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G43

-- 8. CR 810 Two-Headed Giant win/loss/teammate & CR 800.4i departed-opponent queries,
--    CR 724.1 / 810.5 `playerControl` & self-control limits, and batched `createEffects` / multi-effect helpers.
#guard
  -- 8a. CR 810 Two-Headed Giant:
  --     - Opponent's `opponentsCantWin := true` blocks `.winTheGame` on `⟨0⟩`'s team;
  --     - Teammate's `.opponentsCantCastOnYourTurn` allows teammate `⟨1⟩` to cast while blocking opponent `⟨2⟩`;
  --     - `corruptedToxicLifelink` ignores teammate poison (`>= 3`) and activates on opponent poison (`>= 3`);
  --     - Departed opponent's `loggedNoncombatDamage` still grants `.flyingHasteIfOpponentDealtNoncombat` (CR 800.4i)!
  let cantWinDef : CardDef := { bear with name := "Phase20 NoWin Angel", staticAbilities := #[.cantLoseAndOpponentsCantWin] }
  let abolisherDef : CardDef := { bear with name := "Phase20 Teammate Abolisher", staticAbilities := #[.opponentsCantCastOnYourTurn] }
  let corruptedDef : CardDef := { bear with name := "Phase20 Corrupted Bear", keywords := #[.toxic 1], staticAbilities := #[.corruptedToxicLifelink] }
  let freeInstant20 : CardDef := { name := "Phase20 Free Opt", manaCost := ManaCost.empty, types := #[.instant], spellAbility := some { effect := { body := Instruction.gainLifeFixed 1 } }}
  let g2hWin0 : Game := addPermanent (addPermanent (addPermanent mkTwoHeadedGiant20 cantWinDef ⟨2⟩ ⟨2⟩) abolisherDef ⟨0⟩ ⟨0⟩) corruptedDef ⟨0⟩ ⟨0⟩
  let corId := (g2hWin0.battlefield.filter (·.name == "Phase20 Corrupted Bear"))[0]!.id
  let g2hTryWin : Game :=
    g2hWin0.withResolvingContext none ⟨0⟩ fun g =>
      g.applyTriggeredAbility ⟨0⟩ (TriggeredAbility.mkTrigger .thisEnters { body := .player (.setStatus .you .winGame) }) none
  let g2hMateSpell0 : Game := (insertObject g2hWin0 freeInstant20 ⟨1⟩ (.hand ⟨1⟩)).change (.priority ⟨1⟩)
  let mateSpId := (g2hMateSpell0.player ⟨1⟩).hand.back!
  let g2hMateCastOk : Game := mustApply g2hMateSpell0 ⟨1⟩ (.cast mateSpId)
  let g2hOppSpell0 : Game := (insertObject g2hWin0 freeInstant20 ⟨2⟩ (.hand ⟨2⟩)).change (.priority ⟨2⟩)
  let oppSpId := (g2hOppSpell0.player ⟨2⟩).hand.back!
  let oppCastBlocked := !(g2hOppSpell0.apply ⟨2⟩ (.cast oppSpId)).isOk
  let g2hMatePoison : Game := g2hWin0.record (GameEvent.poisoned g2hWin0.turnNumber ⟨1⟩ 3 (cause := testCause))
  let g2hOppPoison : Game := g2hMatePoison.record (GameEvent.poisoned g2hMatePoison.turnNumber ⟨2⟩ 3 (cause := testCause))
  -- CR 800.4i departed-opponent `loggedNoncombatDamage`:
  let noncombatFlierDef : CardDef := {
    bear with
    name := "Phase20 Noncombat Flier"
    staticAbilities := #[.flyingHasteIfOpponentDealtNoncombat]
  }
  let gDepDmg0 : Game := addPermanent (mkThreePlayer20 801) noncombatFlierDef ⟨0⟩ ⟨0⟩
  let flierId := (gDepDmg0.battlefield.filter (·.name == "Phase20 Noncombat Flier"))[0]!.id
  let gDepDmg1 : Game := (gDepDmg0.dealDamageToPlayer ⟨2⟩ 1 (cause := some testCause)).concede ⟨2⟩
  let twoHeadedAndDepartedOk : Bool :=
    !g2hTryWin.over &&
    g2hMateCastOk.stack.size == 1 &&
    oppCastBlocked &&
    !g2hMatePoison.hasLifelink (g2hMatePoison.object! corId) &&
    g2hOppPoison.hasLifelink (g2hOppPoison.object! corId) &&
    gDepDmg1.hasFlying (gDepDmg1.object! flierId) &&
    gDepDmg1.hasHaste (gDepDmg1.object! flierId)

  -- 8b. CR 724.1 / 805.4 / 810.2,5 2HG shared-turn `playerControl` expiry, departed-teammate skip,
  --     extra-turn single-turn expiry, & self-control limits (`canChooseOutsideGame`, `canMakeTournamentDecision`)!
  let g2hCtrl0 : Game := mkTwoHeadedGiant20 802
  let g2hCtrl1 : Game :=
    g2hCtrl0.withResolvingContext none ⟨0⟩ fun g =>
      g.setPlayerControl ⟨0⟩ ⟨3⟩ (onNextTurn := true)
  -- `startNextTurnAndBegin` advances `⟨0⟩ -> ⟨1⟩` (still team 0/1), `⟨1⟩ -> ⟨2⟩` (teammate of `⟨3⟩`),
  -- `⟨2⟩ -> ⟨3⟩` (`⟨3⟩`'s own half of that shared turn), and `⟨3⟩ -> ⟨0⟩` (next opposing turn):
  let g2hCtrlMateTurn : Game := g2hCtrl1.startNextTurnAndBegin
  let g2hCtrlTeamSeat1 : Game := g2hCtrlMateTurn.startNextTurnAndBegin
  let g2hCtrlTeamSeat2 : Game := g2hCtrlTeamSeat1.startNextTurnAndBegin
  let g2hCtrlAfterTeamTurn : Game := g2hCtrlTeamSeat2.startNextTurnAndBegin
  -- Skipping a departed teammate `⟨2⟩` keeps `onNextTurn` control of still-living `⟨3⟩` for `⟨3⟩`'s turn:
  let g2hDepMate0 : Game := g2hCtrl1.playerLeavesGame ⟨2⟩
  let g2hDepMateTurn1 : Game := g2hDepMate0.startNextTurnAndBegin
  let g2hDepMateTargetTurn : Game := g2hDepMateTurn1.startNextTurnAndBegin
  let g2hDepMateAfter : Game := g2hDepMateTargetTurn.startNextTurnAndBegin
  -- Consecutive turns of the same non-teammate player (extra turn -> regular turn) still expire after 1 turn:
  let gExCtrl0 : Game :=
    (miniAfterDraw.record (GameEvent.extraTurnAdded miniAfterDraw.turnNumber opp20 .current (cause := testCause))).withResolvingContext none me fun g =>
      g.setPlayerControl me opp20 (onNextTurn := true)
  let gExCtrlTurn1 : Game := gExCtrl0.startNextTurnAndBegin
  let gExCtrlTurn2 : Game := gExCtrlTurn1.startNextTurnAndBegin
  let twoHeadedCtrlAndSelfOk : Bool :=
    g2hCtrl1.log.any (·.contains "Two-Headed Giant team") &&
    !g2hCtrlMateTurn.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    g2hCtrlTeamSeat1.activePlayer == ⟨2⟩ &&
    g2hCtrlTeamSeat1.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    g2hCtrlTeamSeat1.controlsPlayer ⟨0⟩ ⟨2⟩ &&
    g2hCtrlTeamSeat2.activePlayer == ⟨3⟩ &&
    g2hCtrlTeamSeat2.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    g2hCtrlTeamSeat2.controlsPlayer ⟨0⟩ ⟨2⟩ &&
    g2hCtrlAfterTeamTurn.activePlayer == ⟨0⟩ &&
    !g2hCtrlAfterTeamTurn.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    !g2hCtrlAfterTeamTurn.controlsPlayer ⟨0⟩ ⟨2⟩ &&
    g2hCtrlAfterTeamTurn.controlOnNextTakenTurn.isEmpty &&
    !g2hDepMateTurn1.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    g2hDepMateTargetTurn.activePlayer == ⟨3⟩ &&
    g2hDepMateTargetTurn.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    !g2hDepMateAfter.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    gExCtrlTurn1.controlsPlayer me opp20 &&
    !gExCtrlTurn2.controlsPlayer me opp20 &&
    gExCtrlTurn2.controlOnNextTakenTurn.isEmpty &&
    g2hCtrlTeamSeat1.canChooseOutsideGame ⟨0⟩ ⟨0⟩ &&
    !g2hCtrlTeamSeat1.canChooseOutsideGame ⟨0⟩ ⟨3⟩ &&
    g2hCtrlTeamSeat1.canMakeTournamentDecision ⟨0⟩ ⟨0⟩ &&
    !g2hCtrlTeamSeat1.canMakeTournamentDecision ⟨0⟩ ⟨3⟩

  -- 8c. `createEffects` with `effs.size > 1` stamps all created continuous effects with one shared `BatchId`!
  let gBatchEff0 : Game := addPermanent miniAfterDraw bear me me
  let beId := (gBatchEff0.battlefield.filter (·.name == bear.name))[0]!.id
  let preBeIdx := gBatchEff0.events.size
  let gBatchEff1 : Game := gBatchEff0.createEffects #[
    .pump beId 1 1,
    .keywordsUntilEot beId #[Keyword.flying]
  ] (cause := some testCause)
  let beBatches := (gBatchEff1.events.extract preBeIdx gBatchEff1.events.size).filterMap fun e =>
    match e.change with
    | .rules (.continuousEffect (.created ..)) => some e.batch
    | _ => none
  let batchedCreateEffectsOk : Bool :=
    beBatches.size == 2 && beBatches[0]!.isSome && beBatches[0]! == beBatches[1]!

  mustHold "8a.twoHeadedAndDepartedOk" twoHeadedAndDepartedOk &&
  mustHold "8b.twoHeadedCtrlAndSelfOk" twoHeadedCtrlAndSelfOk &&
  mustHold "8c.batchedCreateEffectsOk" batchedCreateEffectsOk &&
  mustHold "8.replay" ([g2hTryWin, g2hMateCastOk, g2hMatePoison, g2hOppPoison, gDepDmg1, g2hCtrl1, g2hCtrlMateTurn, g2hCtrlTeamSeat1, g2hCtrlTeamSeat2, g2hCtrlAfterTeamTurn, g2hDepMate0, g2hDepMateTurn1, g2hDepMateTargetTurn, g2hDepMateAfter, gExCtrl0, gExCtrlTurn1, gExCtrlTurn2, gBatchEff1].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Phase20EventAlignment

end Mtg.Engine.EventTests
