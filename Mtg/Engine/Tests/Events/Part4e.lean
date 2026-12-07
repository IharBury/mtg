import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase22EventAlignment

def opp22 : PlayerId := ⟨1⟩

-- 1. Reflexive damage triggers, `KeywordAbility` choices, non-smuggled
--    `triggerCauseId` / `triggerCauseController` / `chosenMode` trigger reads, and sentinel-free
--    `Option ObjectId := none` prompts.
namespace Part4G7

-- 1a. Reflexive damage trigger (`putReflexiveTrigger`) & `ResolutionChoice.chooseKeyword` (`KeywordAbility`):
private def gRef2 : Game :=
  let g := addPermanent miniAfterDraw bear opp22 opp22
  let bId := (g.battlefield.filter (·.name == bear.name))[0]!.id
  let g := g.putReflexiveTrigger me none
    { targets := .anyTarget, body := Instruction.dealDamageFixed (.targetSlot 0) 2 }
  let g := mustApply g me (.target (Target.permanent bId))
  g.resolveTop

private def gKw0 : Game :=
  let g := addPermanent miniAfterDraw bear me me
  let bId := (g.battlefield.filter (·.name == bear.name))[0]!.id
  g.change (.pending (.resolutionChoice me (.chooseOption (.keyword bId #[Keyword.trample, Keyword.hexproof]))))

private def gKw1 : Game := mustApply gKw0 me (.chooseMode 0)

private def forest22 : CardDef := { name := "Phase22 Forest", types := #[.land], supertypes := #[.basic], subtypes := #[.forest] }

private def gFor0 : Game := addPermanent (addPermanent (addPermanent miniAfterDraw forest22 me me) forest22 me me) forest22 me me

private def fIds := (gFor0.battlefield.filter (·.name == "Phase22 Forest")).map (·.id)

private def abForId : ObjectId := ⟨gFor0.nextObjectId⟩

private def gFor1 : Game :=
  let g := gFor0.record (GameEvent.triggerPutOnStack gFor0.turnNumber abForId (gFor0.snapshot (gFor0.object! fIds[0]!)) me
    (spec := { sourceId := some fIds[0]!, triggerCauseId := some fIds[0]! }))
  g.changes #[.popStack, .pushContinuationFrame { resolvingAbility := some abForId }]

private def villain22 : CardDef := { bear with name := "Phase22 Villain", subtypes := #[.villain] }

private def gVil0 : Game := addPermanent (addPermanent miniAfterDraw villain22 me me) bear me me

private def vilId := (gVil0.battlefield.filter (·.name == "Phase22 Villain"))[0]!.id

private def srcBearId := (gVil0.battlefield.filter (·.name == bear.name))[0]!.id

private def abVilId : ObjectId := ⟨gVil0.nextObjectId⟩

private def gVil1 : Game :=
  let g := gVil0.record (GameEvent.triggerPutOnStack gVil0.turnNumber abVilId (gVil0.snapshot (gVil0.object! srcBearId)) me
    (spec := { sourceId := some srcBearId, triggerCauseId := some vilId }))
  g.changes #[.popStack, .pushContinuationFrame { resolvingAbility := some abVilId }]

private def hydeAb : TriggeredAbility := .onStep Effect.stepHydeChoose

private def gHyde0 : Game :=
  let g := addPermanent miniAfterDraw bear me me
  let bId := (g.battlefield.filter (·.name == bear.name))[0]!.id
  let abId : ObjectId := ⟨g.nextObjectId⟩
  let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId (g.snapshot (g.object! bId)) me
    (spec := { triggeredAbility := some hydeAb, sourceId := some bId }))
  let g := g.record (GameEvent.announced g.turnNumber abId (modes := #[0]))
  g.resolveTop

#guard
  let bAfterRef2 := (gRef2.battlefield.filter (·.name == bear.name))[0]!
  let kwBear := (gKw1.battlefield.filter (·.name == bear.name))[0]!
  let typedKindKwOk : Bool :=
    bAfterRef2.status.damage == 2 &&
    gKw1.pending == .none &&
    KeywordAbility.hasTrample (gKw1.effectiveKeywords kwBear) &&
    !KeywordAbility.hasHexproof (gKw1.effectiveKeywords kwBear)
  let otherForestsExpr : ObjectExpr :=
    .inZones .battlefield (.all #[.hasSubtype (.literal .forest), .controlledBy .you, .otherThan .triggerSubject])
  let forEnv : EvalEnv := { controller := me, sourceId := some fIds[0]!, triggerSubjectId := some fIds[0]! }
  let twoOtherForestsOk :=
    EvalExpr.evalCondition gFor1 forEnv (.cmp .ge (.count otherForestsExpr) (.const 2))
  let threeOtherForestsOk :=
    EvalExpr.evalCondition gFor1 forEnv (.cmp .ge (.count otherForestsExpr) (.const 3))
  let vilTargetOk : Bool := gVil1.villainConniveTarget? me srcBearId #[] == some vilId
  let hydeBear := (gHyde0.battlefield.filter (·.name == bear.name))[0]!
  let nonSmuggledOk : Bool :=
    twoOtherForestsOk && !threeOtherForestsOk && vilTargetOk &&
    hydeBear.status.plusOnePlusOne == 1
  mustHold "1a.typedKindKwOk" typedKindKwOk &&
  mustHold "1b.nonSmuggledOk" nonSmuggledOk

#guard
  -- 1b. Non-smuggled `triggerCauseController`, `triggerCauseId` (`otherThan .triggerSubject`, `villainConniveTarget?`),
  --     and `StackEntry.chosenMode` (`resolvingModes` on `.stepHydeChoose`):
  let gMillCtrl : Game :=
    let g := miniAfterDraw
    let abId : ObjectId := ⟨g.nextObjectId⟩
    let snap : EventObject := { owner := me, controller := some me, name := "Phase22 Mill Src", zone := .battlefield }
    let ab : TriggeredAbility := .onPlayerLosesLifeMillThatMany
    let g := g.record (GameEvent.triggerPutOnStack g.turnNumber abId snap me
      (spec := { triggeredAbility := some ab, lastKnownPower := some 2, triggerCauseController := some opp22 }))
    let preLib := (g.player opp22).library.size
    let g := g.resolveTop
    if (g.player opp22).library.size == preLib - 2 then g else panic! "mill count mismatch"
  -- 1c. Sentinel-free `Option ObjectId := none` prompts:
  let gPlace0 : Game :=
    miniAfterDrawFrame.changes #[
      .pushTask (.interp { ctx := { controller := me }, queue := #[], stack := #[.chooseBranch #[Instruction.drawFixed 1, Instruction.noop] true] }),
      .pending (.resolutionChoice me (.chooseOption (.mode (.interp true "top" none false 1) #[0, 1] "choose top or bottom")))]
  let gPlace1 : Game := mustApply gPlace0 me .chooseTop
  let gWardNone0 : Game :=
    let g := miniAfterDrawFrame.changes #[
      .pushTask (.interp { ctx := { controller := me }, queue := #[], stack := #[.unlessPays me (Instruction.drawFixed 1)] }),
      .pending (.resolutionChoice me (.chooseBool "may pay {2}" (cost? := some (CostSpec.ofGeneric 2))
        (defaultAns := .payManaForAgent) (kind := .interp true none)))]
    mustApply g me .decline
  let art22 : CardDef := { name := "Phase22 Art", types := #[.artifact] }
  let gPutArt0 : Game :=
    let g := insertObject miniAfterDraw art22 me (.hand me)
    let artId := (g.player me).hand.back!
    g.change (.pending (.resolutionChoice me (.chooseObjects {
      candidates := #[artId]
      prompt := "may put an artifact card from your hand onto the battlefield, or decline"
      policy := .range 0 1 true
      defaultPick := .agentFirst 1
      action := .putFromHand (tapped := false) (isArtifact := true)
      acceptCastAlias := true
      liveZone? := some .hand
    })))
  let gPutArt1 : Game := mustApply gPutArt0 me .decline
  let gHydeNone0 : Game :=
    miniAfterDraw.applyTriggeredAbility me (.onStep Effect.stepHydeChoose) none
  let gHydeNone1 : Game := mustApply gHydeNone0 me (.chooseMode 0)
  let gPickNone0 : Game :=
    let g := addPermanent miniAfterDraw art22 me me
    let artId := (g.battlefield.filter (·.name == "Phase22 Art"))[0]!.id
    let pick : CostPick := .custom (.sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .hasType .artifact])))
    g.change (.pending (.resolutionChoice me (.chooseObjects {
      candidates := #[artId]
      prompt := s!"may {pick.phrase}, or decline"
      policy := .costPick pick none true
      action := .payPickThen pick (Instruction.drawFixed 1) none
      acceptSacrificeAlias := true
      liveZone? := some .battlefield
    })))
  let artPermId := (gPickNone0.battlefield.filter (·.name == "Phase22 Art"))[0]!.id
  let gPickNone1 : Game := mustApply gPickNone0 me (.choosePermanents #[artPermId])
  let sentinelFreeOk : Bool :=
    gPlace1.pending == .none &&
    (gWardNone0.player me).hand.size == (miniAfterDraw.player me).hand.size + 1 &&
    gPutArt1.pending == .none &&
    gHydeNone1.pending == .none &&
    !gPickNone1.battlefield.any (·.name == "Phase22 Art")
  mustHold "1c.sentinelFreeOk" sentinelFreeOk &&
  mustHold "1.replay" ([gRef2, gKw1, gMillCtrl, gFor1, gVil1, gHyde0, gPlace1, gWardNone0, gPutArt1, gHydeNone1, gPickNone1].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G7

-- 2. Pause-safe library-exile loops (`watchCombatDamageExileUntilNonland`, `resolveCascade`,
--    `grimaExileUntilInstantOrSorcery`) and `requestOrderInto` when entered under
--    `Pending.chooseReplacement` without spinning infinitely or clobbering `.chooseReplacement`.
#guard
  let idExA : ReplacementId := { kind := .exileOppDeath, object := some ⟨920⟩ }
  let idExB : ReplacementId := { kind := .exileOppDeath, object := some ⟨921⟩ }
  let land22 : CardDef := { name := "Phase22 Land", types := #[.land] }
  let bolt22 : CardDef := {
    name := "Phase22 Bolt"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let mkPausedGyMove (base : Game) : Game :=
    let g := (base.createEffect
      (.replacement { id := idExA, affectedPlayer := me, kind := .exileInsteadOfGraveyard none false })
      (cause := some testCause)).createEffect
      (.replacement { id := idExB, affectedPlayer := me, kind := .exileInsteadOfGraveyard none false })
      (cause := some testCause)
    let hId := (g.player me).hand.back!
    (g.move hId (.graveyard me) none (cause := some testCause)).1

  -- 2a. `watchCombatDamageExileUntilNonland` entered while `g.pending == .chooseReplacement`:
  let gNonland0 : Game :=
    let g := emptyLibrary miniAfterDraw opp22
    let g := insertObject (insertObject g bolt22 opp22 (.library opp22)) land22 opp22 (.library opp22)
    let g := mkPausedGyMove g
    g.applyTriggeredAbility me (.onWatch Effect.watchCombatDamageExileUntilNonland) none #[Target.player opp22]
  let nonlandPaused :=
    match gNonland0.pending with
    | .chooseReplacement p cs => p == me && cs.size == 2 && (gNonland0.player opp22).library.size == 2
    | _ => false
  let gNonland1 : Game := mustApply gNonland0 me (.chooseReplacement idExA)
  let nonlandDoneOk : Bool :=
    nonlandPaused &&
    (gNonland1.player opp22).library.isEmpty &&
    gNonland1.objects.any (fun o => o.name == "Phase22 Bolt" && o.zone == .exile && (gNonland1.playPermission o).isSome)

  -- 2b. `resolveCascade` entered while `g.pending == .chooseReplacement`:
  let gCas0 : Game :=
    let g := emptyLibrary miniAfterDraw me
    let g := insertObject (insertObject g bolt22 me (.library me)) land22 me (.library me)
    let g := mkPausedGyMove g
    g.resolveCascade me 3
  let casPaused :=
    match gCas0.pending with
    | .chooseReplacement p cs => p == me && cs.size == 2 && (gCas0.player me).library.size == 2
    | _ => false
  let gCas1 : Game := mustApply gCas0 me (.chooseReplacement idExA)
  let gCas2 : Game := mustApply gCas1 me .decline
  let cascadeDoneOk : Bool :=
    casPaused &&
    (match gCas1.pending with | .resolutionChoice _ (.castDuringResolution { cleanup := .bottomExiledRandom .., .. }) => true | _ => false) &&
    gCas2.pending == .none &&
    (gCas2.player me).library.size == 2

  -- 2c. `exileUntilInstantOrSorceryLoop` & `requestOrderInto` entered under `Pending.chooseReplacement`:
  let gGrima0 : Game :=
    let g := emptyLibrary miniAfterDraw opp22
    let g := insertObject (insertObject g bolt22 opp22 (.library opp22)) land22 opp22 (.library opp22)
    let g := mkPausedGyMove g
    let (g, c) := g.allocDelayedCause (some me)
    g.exileUntilInstantOrSorceryLoop opp22 me (cause := some c)
  let grimaPaused :=
    match gGrima0.pending with
    | .chooseReplacement p cs => p == me && cs.size == 2 && (gGrima0.player opp22).library.size == 2
    | _ => false
  let gGrima1 : Game := mustApply gGrima0 me (.chooseReplacement idExA)
  let gGrima2 : Game := mustApply gGrima1 me .decline
  let gOrd0 : Game :=
    let g := insertObject (insertObject miniAfterDraw bear opp22 .exile) hero opp22 .exile
    let exIds := (g.objects.filter (fun o => o.zone == .exile && o.owner == opp22)).map (·.id)
    let g := mkPausedGyMove g
    g.requestOrderInto exIds (.library opp22) "Phase22 order" (cause := some testCause)
  let ordPaused :=
    match gOrd0.pending with
    | .chooseReplacement p _ =>
      p == me && (gOrd0.objects.filter (fun o => o.zone == .exile && o.owner == opp22)).size == 2
    | _ => false
  let gOrd1 : Game := mustApply gOrd0 me (.chooseReplacement idExA)
  let grimaAndOrderOk : Bool :=
    grimaPaused &&
    (match gGrima1.pending with | .resolutionChoice _ (.castDuringResolution { cleanup := .bottomExiledRandom .., .. }) => true | _ => false) &&
    gGrima2.pending == .none &&
    (gGrima2.player opp22).library.size == 2 &&
    ordPaused &&
    gOrd1.pending == .none &&
    (gOrd1.objects.filter (fun o => o.zone == .exile && o.owner == opp22)).isEmpty

  mustHold "2a.nonlandDoneOk" nonlandDoneOk &&
  mustHold "2b.cascadeDoneOk" cascadeDoneOk &&
  mustHold "2c.grimaAndOrderOk" grimaAndOrderOk &&
  mustHold "2.replay" ([gNonland0, gNonland1, gCas0, gCas1, gCas2, gGrima0, gGrima1, gOrd0, gOrd1].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 3. `outerCont?` preservation in `.sarumanExileCopyMayCast`, `.fblthpSearch`, &
--    `castExiledAsAbilityResolves`, plus post-move `followMovedToZone?` in
--    `.exileReturnBrieflyIfMvAtMost`, `.exileFlicker`, and `.exileFromRevealedHand`.
namespace Part4G9

private def boltDraw22 : CardDef := {
  name := "Phase22 Copy Bolt"
  manaCost := ManaCost.ofGeneric 1
  types := #[.instant]
  spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
}

-- 3a. Saruman reflexive exile-copy-may-cast preserves `outerCont?` across both decline and accept:
private def gSar0 : Game :=
  let g := insertObject miniAfterDraw boltDraw22 opp22 (.graveyard opp22)
  let bId := (g.player opp22).graveyard.back!
  let g := (g.change (.pushContinuationFrame {})).change
    (.pushTask (.work (.restorePending (.scry me 1))))
  let sarEff : Effect := {
    targets := (.ofDomain (.object .anyGraveyard (.isKind .card)))
    body := .bind ⟨0⟩ (.moveZone (.target 0) .exile .exile {})
      (.stack (.mayCastOrPlay (.stepObjects ⟨0⟩) { copyAndCast := true, freeCast := true, maxCasts? := some 1 }))
  }
  g.applyAbilityEffect me sarEff #[Target.card bId]

private def gSarDeclined : Game := mustApply gSar0 me .decline

private def gSarAccepted : Game := mustApply gSar0 me .accept

-- 3b. Fblthp search preserves `outerCont?`:
private def forestBasic22 : CardDef := { name := "Forest", types := #[.land], supertypes := #[.basic], subtypes := #[.forest] }

private def gFbl0 : Game :=
  let g := addPermanent (insertObject (emptyLibrary miniAfterDraw me) forestBasic22 me (.library me)) bear me me
  let srcId := (g.battlefield.filter (·.name == bear.name))[0]!.id
  let g := g.record (GameEvent.announced g.turnNumber srcId (x := some 1))
  let g := (g.change (.pushContinuationFrame {})).change
    (.pushTask (.work (.restorePending (.scry me 1))))
  let g := g.applyAbilityEffect me fblthpKnowsTheWay.triggeredAbilities[0]!.effect #[] (some srcId)
  let g := match g.pending with
    | .resolutionChoice p (.chooseObjects { candidates := ids, action := .finishSearch .., .. }) =>
      mustApply g p (.choosePermanents ids)
    | _ => g
  g.finishAndGrantPriority

-- 3c. `castDuringResolution` preserves `outerCont?` on cast AND on cost-reversal + decline:
private def gCastExBase : Game :=
  let g := insertObject miniAfterDraw boltDraw22 me .exile
  let exId := (g.objects.filter (fun o => o.name == "Phase22 Copy Bolt" && o.zone == .exile))[0]!.id
  let startIdx := g.events.size
  let elseDmg : Instruction :=
    .ifCond (.not (.stepSucceeded ⟨0⟩)) (Instruction.dealDamageFixed (.players .opponents) 2) .noop
  (g.change (.pushContinuationFrame { resolvingContext := some (none, me) })).changes #[
    .pushTask (.work (.restorePending (.scry me 1))),
    .pushTask (.interp { ctx := { controller := me }, queue := #[], stack := #[.bindClose ⟨0⟩ startIdx ⟨0⟩ elseDmg none] }),
    .pending (.resolutionChoice me (.castDuringResolution {
      eligible := #[exId]
      withoutPaying := false
      acceptSingle := true
      defaultTryCast := false
      agentTryCast := true
      filter := .fromExileNonland
    }))]

private def exBoltId := (gCastExBase.objects.filter (fun o => o.name == "Phase22 Copy Bolt" && o.zone == .exile))[0]!.id

private def gCastExOk : Game :=
  let g := gCastExBase.addMana me (.colored .red) 1
  let g := mustApply g me (.cast exBoltId)
  mustApply g me .pay

private def gCastExCancel1 : Game :=
  let g := mustApply gCastExBase me (.cast exBoltId)
  mustApply g me .pay

private def gCastExCancel2 : Game := mustApply gCastExCancel1 me .decline

-- 3d. Post-move `followMovedToZone?` in `returnIfThenExileAtEndStep`, `.exileFlicker`, & `.exileRevealedHand`:
private def gBrief : Game :=
  let g := addPermanent miniAfterDraw bear me me
  let bId := (g.battlefield.filter (·.name == bear.name))[0]!.id
  let briefEff : Effect := {
    targets := .creature
    body := .moveZone (.target 0) .exile .exile {
      delayedReturn? := some (.returnIfThenExileAtEndStep (.stat .manaValue .le (.const 3)) true .controller)
    }
  }
  g.applyEffect me briefEff #[Target.permanent bId]

private def gFlicker : Game :=
  let g := addPermanent miniAfterDraw bear me me
  let bId := (g.battlefield.filter (·.name == bear.name))[0]!.id
  g.applyTriggeredAbility me (.onCasting Effect.castingExileFlicker) none #[Target.permanent bId]

private def gRevHand0 : Game :=
  let g := addPermanent (insertObject miniAfterDraw boltDraw22 opp22 (.hand opp22)) bear me me
  let srcId := (g.battlefield.filter (·.name == bear.name))[0]!.id
  let hId := (g.player opp22).hand.back!
  let g := (g.chainTask (.interp {
    ctx := { controller := me, sourceId := some srcId }
    queue := #[]
    stack := #[.onObjectsChoice (.exileRevealedHand me opp22 (some srcId) testCause)] })).beginResolutionChoice me
    (.chooseObjects {
      candidates := #[hId]
      prompt := s!"choose a nonland card from {(g.player opp22).name}'s hand to exile"
      policy := .range 1 1 false
      defaultPick := .first 1
      action := .resumeInterp
      subjectPlayer? := some opp22
    })
  mustApply g me (.choosePermanents #[hId])

#guard
  let sarOuterOk : Bool :=
    gSarDeclined.pending == .scry me 1 &&
    gSarAccepted.pending == .scry me 1 &&
    gSarAccepted.stack.size == 1
  let fblOuterOk : Bool :=
    gFbl0.pending == .scry me 1 &&
    (gFbl0.player me).hand.any (fun id => (gFbl0.object! id).name == "Forest")
  let castExOuterOk : Bool :=
    gCastExOk.pending == .scry me 1 &&
    gCastExOk.stack.size == 1 &&
    (match gCastExCancel1.pending with | .resolutionChoice _ (.castDuringResolution ..) => true | _ => false) &&
    gCastExCancel2.pending == .scry me 1 &&
    (gCastExCancel2.player opp22).life == (miniAfterDraw.player opp22).life - 2
  mustHold "3a.sarOuterOk" sarOuterOk &&
  mustHold "3b.fblOuterOk" fblOuterOk &&
  mustHold "3c.castExOuterOk" castExOuterOk

#guard
  let briefBear := (gBrief.battlefield.filter (·.name == bear.name))[0]!
  let exiledBear? := gFlicker.objects.find? (fun o => o.name == bear.name && o.zone == .exile)
  let revSrcId := (gRevHand0.battlefield.filter (·.name == bear.name))[0]!.id
  let exiledHandBolt? := gRevHand0.objects.find? (fun o => o.name == "Phase22 Copy Bolt" && o.zone == .exile)
  let followPostMoveOk : Bool :=
    briefBear.status.tapped &&
    exiledBear?.any (fun ex => ex.id != ⟨0⟩ && gFlicker.delayedTriggers.any (fun dt =>
      match dt.kind with | .endStepReturn oid => oid == ex.id | _ => false)) &&
    exiledHandBolt?.any (fun ex => ex.exiledBy == some revSrcId)
  mustHold "3d.followPostMoveOk" followPostMoveOk

#guard
  mustHold "3.replay" ([gSarDeclined, gSarAccepted, gFbl0, gCastExOk, gCastExCancel1, gCastExCancel2, gBrief, gFlicker, gRevHand0].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G9

-- 4. Sequential `putCountersDeferredLog`, deferred post-replacement logs (`moveToOwnerGraveyard`,
--    `surveilMoveLoop`), and CR 614.6 arrival-zone checks (`sacrificedCreaturePower`).
#guard
  -- 4a. Sequential `putCountersDeferredLog` chains across `Pending.chooseReplacement` so the second
  --     counter-put reads `before` AFTER the first counter-put resolves (logging 4 and 4, never 8!):
  let idAddCtr22 : ReplacementId := { kind := .extraCounterOnPermanents, object := some ⟨941⟩ }
  let idMulCtr22 : ReplacementId := { kind := .multiplyCountersPut, object := some ⟨942⟩ }
  let gSeq0 : Game :=
    let g := addPermanent miniAfterDraw hero me me
    let hId := (g.battlefield.filter (·.name == hero.name))[0]!.id
    let g := (g.createEffect
      (.replacement { id := idAddCtr22, affectedPlayer := me, kind := .modifyCountersPut (some hId) (some .plusOnePlusOne) (add := 1) (mult := 1) })
      (cause := some testCause)).createEffect
      (.replacement { id := idMulCtr22, affectedPlayer := me, kind := .modifyCountersPut (some hId) (some .plusOnePlusOne) (add := 0) (mult := 2) })
      (cause := some testCause)
    let g := g.putCountersDeferredLog hId .plusOnePlusOne 1 (some me) (.playerPutsOn me) (cause := some testCause)
    g.putCountersDeferredLog hId .plusOnePlusOne 1 (some me) (.playerPutsOn me) (cause := some testCause)
  let gSeq1 : Game := mustApply gSeq0 me (.chooseReplacement idAddCtr22)
  let gSeq2 : Game := mustApply gSeq1 me (.chooseReplacement idAddCtr22)
  let heroAfterSeq := (gSeq2.battlefield.filter (·.name == hero.name))[0]!
  let seqLogsOk : Bool :=
    (match gSeq0.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    (match gSeq1.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gSeq2.pending == .none &&
    heroAfterSeq.status.plusOnePlusOne == 8 &&
    !gSeq2.log.any (fun s => s.contains "8 +1/+1") &&
    (gSeq2.log.filter (fun s => s.contains "4 +1/+1")).size == 2

  -- 4b. Deferred post-replacement logs (`moveToOwnerGraveyard` & `surveilMoveLoop`) when replaced to `.exile`,
  --     plus CR 614.6 sacrifice-power check when sacrifice is exiled instead of put into graveyard:
  let idExA22 : ReplacementId := { kind := .exileOppDeath, object := some ⟨940⟩ }
  let gExOnly0 : Game :=
    miniAfterDraw.createEffect
      (.replacement { id := idExA22, affectedPlayer := me, kind := .exileInsteadOfGraveyard none false })
      (cause := some testCause)
  let handCardId := (gExOnly0.player me).hand.back!
  let gMoveGyReplaced : Game :=
    gExOnly0.moveToOwnerGraveyard (gExOnly0.object! handCardId) "Card is put into its owner's graveyard" (cause := some testCause)
  let topLibId := (gExOnly0.player me).library.back!
  let gSurvReplaced : Game :=
    let g := (gExOnly0.change (.pushContinuationFrame {})).change (.continuation (.surveilReturnMvAtMost (some 10)))
    g.surveilMoveLoop me #[topLibId] (some testCause)
  let big44 : CardDef := { bear with name := "Phase22 Big 4/4", power := some (.fixed 4), toughness := some (.fixed 4) }
  let gSacPow0 : Game :=
    let g := addPermanent (addPermanent gExOnly0 big44 me me) bear me me
    let bigId := (g.battlefield.filter (·.name == "Phase22 Big 4/4"))[0]!.id
    let srcId := (g.battlefield.filter (·.name == bear.name))[0]!.id
    let sacPowEff : Effect := {
      body := .optional .you (some { CostSpec.sacrificeAnotherCreature with bindVar? := some ⟨0⟩ })
        (.permanent (.modifyCounters (.put .plusOnePlusOne (.stepMetric .sumPower ⟨0⟩)) .this))
        .noop
    }
    let g := g.applyAbilityEffect me sacPowEff #[] (some srcId)
    mustApply g me (.choosePermanents #[bigId])
  let deferredAndArrivalOk : Bool :=
    !gMoveGyReplaced.log.any (fun s => s.contains "owner's graveyard") &&
    (gMoveGyReplaced.followMovedToZone? handCardId (· == .exile)).isSome &&
    !gSurvReplaced.log.any (fun s => s.contains "(surveil)") &&
    !(gSurvReplaced.player me).hand.any (fun id => id == topLibId) &&
    (gSurvReplaced.followMovedToZone? topLibId (· == .exile)).isSome &&
    gSacPow0.objects.any (fun o => o.name == "Phase22 Big 4/4" && o.zone == .exile) &&
    (gSacPow0.battlefield.filter (·.name == bear.name))[0]!.status.plusOnePlusOne == 4

  mustHold "4a.seqLogsOk" seqLogsOk &&
  mustHold "4b.deferredAndArrivalOk" deferredAndArrivalOk &&
  mustHold "4.replay" ([gSeq0, gSeq1, gSeq2, gMoveGyReplaced, gSurvReplaced, gSacPow0].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 5. `finishProposedSpellCosts` `outerCont?` preservation, CR 734.1 post-prior-cost reversal
--    (`paySneak` returning the caster's only creature before `additionalCostSacrificeCreature`),
--    and `Action.decline` reversal on `.sacrificePermanent` / `.discardForAdditionalCost` only
--    when zero legal choices remain.
#guard
  -- 5a. `finishProposedSpell` (`Action.pay`) preserves `outerCont?`:
  let oneInstant22 : CardDef := {
    name := "Phase22 One Instant"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let zeroInstant22 : CardDef := {
    name := "Phase22 Zero Instant"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let gPropOuterCast : Game :=
    let g := (insertObject miniAfterDraw oneInstant22 me (.hand me)).addMana me (.colored .red) 1
    let spId := (g.player me).hand.back!
    let g := mustApply g me (.cast spId)
    let g := (g.change (.pushContinuationFrame {})).change
      (.insertTask 0 (.work (.restorePending (.scry me 1))))
    mustApply g me .pay
  let propOuterOk : Bool :=
    gPropOuterCast.pending == .scry me 1 &&
    gPropOuterCast.stack.size == 1

  -- 5b. Sneak + `additionalCostSacrificeCreature`:
  --     (i) when the unblocked attacker is `me`'s ONLY creature, `castWithSneak` rejects upfront
  --         (Phase 52: `validateFrontFaceCast` excludes `sneakAttacker` from `mandatorySacrificeError?`);
  --     (ii) when a second creature is present at proposal time but leaves before `.pay`, `paySneak`
  --         returns the attacker to hand leaving 0 creatures to sacrifice, so `.finalize` reverses
  --         the entire proposed spell per CR 734.1 (attacker back on `.battlefield`, sneak spell in `.hand`!):
  let sneakSacCreature22 : CardDef := {
    bear with
    name := "Phase22 Sneak Sac"
    manaCost := ManaCost.ofGeneric 4
    spellAbility := some { additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
    keywords := #[.sneak CostSpec.empty]
  }
  let gSneak0 : Game :=
    let g := addPermanent (insertObject miniAfterDraw sneakSacCreature22 me (.hand me)) bear me me
    let atkId := (g.battlefield.filter (·.name == bear.name))[0]!.id
    let g := g.beginStep .declareAttackers
    let g := mustApply g me (.declareAttackers #[atkId] none #[] #[])
    g.advanceStep
  let gSneakUnblocked : Game := mustApply gSneak0 opp22 (.declareBlockers #[])
  let sneakCardId := ((gSneakUnblocked.player me).hand.filter (fun id => (gSneakUnblocked.object! id).name == "Phase22 Sneak Sac"))[0]!
  let atkBearId := (gSneakUnblocked.battlefield.filter (·.name == bear.name))[0]!.id
  let sneakRejectedUpfront : Bool :=
    !(gSneakUnblocked.apply me (.castWithSneak sneakCardId atkBearId)).isOk
  let gSneakProposedThenSole : Game :=
    let g := addPermanent gSneakUnblocked hero me me
    let heroId := (g.battlefield.filter (·.name == hero.name))[0]!.id
    let g := mustApply g me (.castWithSneak sneakCardId atkBearId)
    (g.move heroId .exile none (cause := some testCause)).1
  let sneakReversedOrRejected : Bool :=
    sneakRejectedUpfront &&
    match gSneakProposedThenSole.apply me .pay with
    | .error _ => false
    | .ok gAfter =>
      gAfter.proposedSpell.isNone &&
      gAfter.battlefield.any (·.name == bear.name) &&
      (gAfter.player me).hand.any (fun id => (gAfter.object! id).name == "Phase22 Sneak Sac")
  let gSneakWithExtra : Game :=
    let g := addPermanent gSneakUnblocked hero me me
    let g := mustApply g me (.castWithSneak sneakCardId atkBearId)
    mustApply g me .pay
  let sneakExtraPromptsSacOk : Bool :=
    (match gSneakWithExtra.pending with | .resolutionChoice q (.payProposalCost _ .sacrificeArtifactOrCreature) => q == me | _ => false) &&
    !(gSneakWithExtra.apply me .decline).isOk

  -- 5c. `.payProposalCost` (`.sacrificeArtifactOrCreature` / `.discardCard`) allow `Action.decline` reversal when 0 choices remain:
  let gZeroSac0 : Game :=
    let g := insertObject miniAfterDraw sneakSacCreature22 me (.hand me)
    let spId := (g.player me).hand.back!
    let orig := g.object! spId
    let g := g.pushProposalScope me (.spell true)
    let (g, newSpId) := g.move spId .stack (some me) (verb := some .cast) (actor := some me)
    g.changes #[
      .proposedSpell (some { caster := me, spellId := newSpId, original := orig, cost := ManaCost.empty, needsSacrificeOther := true }),
      .pending (.resolutionChoice me (.payProposalCost newSpId .sacrificeArtifactOrCreature))]
  let gZeroSacRev : Game := mustApply gZeroSac0 me .decline
  let gZeroDisc0 : Game :=
    let g := emptyHand miniAfterDraw me
    let g := insertObject g zeroInstant22 me (.hand me)
    let spId := (g.player me).hand.back!
    let orig := g.object! spId
    let g := g.pushProposalScope me (.spell true)
    let (g, newSpId) := g.move spId .stack (some me) (verb := some .cast) (actor := some me)
    g.changes #[
      .proposedSpell (some { caster := me, spellId := newSpId, original := orig, cost := ManaCost.empty, needsDiscardCard := true }),
      .pending (.resolutionChoice me (.payProposalCost newSpId .discardCard))]
  let gZeroDiscRev : Game := mustApply gZeroDisc0 me .decline
  let zeroChoiceDeclineRevOk : Bool :=
    sneakReversedOrRejected &&
    sneakExtraPromptsSacOk &&
    gZeroSacRev.pending == .none &&
    gZeroSacRev.proposedSpell.isNone &&
    (gZeroSacRev.player me).hand.any (fun id => (gZeroSacRev.object! id).name == "Phase22 Sneak Sac") &&
    gZeroDiscRev.pending == .none &&
    gZeroDiscRev.proposedSpell.isNone &&
    (gZeroDiscRev.player me).hand.any (fun id => (gZeroDiscRev.object! id).name == "Phase22 Zero Instant")

  mustHold "5a.propOuterOk" propOuterOk &&
  mustHold "5b_c.zeroChoiceDeclineRevOk" zeroChoiceDeclineRevOk &&
  mustHold "5.replay" ([gPropOuterCast, gSneakUnblocked, gSneakWithExtra, gZeroSacRev, gZeroDiscRev].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 6. CR 614.12 simultaneous `preBfOk` (`selfEntersTapped`, `entersWithHopePerCreature`,
--    `replaceCountersPutChoice` `entersWith`) when `g.currentBatch.isNone`, plus unbatched
--    `Movement.move` sharing one arrival `BatchId` with `.entersUntappedPayLife`.
#guard
  let leg22 : CardDef := { bear with name := "Phase22 CoLegend", supertypes := #[.legendary] }
  let checkLand22 : CardDef := { name := "Phase22 CheckLand", types := #[.land], staticAbilities := #[.entersTappedUnlessLegendary] }
  let hopeCr22 : CardDef := { bear with name := "Phase22 HopeCr", staticAbilities := #[.entersWithHopePerCreature] }
  let doc22 : CardDef := { bear with name := "Phase22 CoDoc", staticAbilities := #[.extraCounterOnPermanents] }
  let plusCr22 : CardDef := { bear with name := "Phase22 PlusCr", staticAbilities := #[.entersWithPlusOneCounters 1] }

  -- 6a. Simultaneous entry via `putToBattlefieldLoop` (`g.currentBatch == none`, `preBattlefield := some preBf`):
  --     none of the co-entering permanents were on `preBf`, so `CheckLand` enters tapped, `HopeCr` gets 1 hope
  --     (counting only itself, excluding co-entering `CoLegend` and `CoDoc`), and `PlusCr` gets 1 (NOT 2!) +1/+1 counter!
  let gSim0 : Game :=
    insertObject (insertObject (insertObject (insertObject (insertObject miniAfterDraw
      leg22 me (.hand me))
      checkLand22 me (.hand me))
      hopeCr22 me (.hand me))
      doc22 me (.hand me))
      plusCr22 me (.hand me)
  let preBf22 := gSim0.battlefield
  let handTail := (gSim0.player me).hand.extract ((gSim0.player me).hand.size - 5) (gSim0.player me).hand.size
  let gSimDone : Game :=
    gSim0.putToBattlefieldLoop me handTail #[] false false false false false .none (some testCause) (some preBf22)
  let simLand := (gSimDone.battlefield.filter (·.name == "Phase22 CheckLand"))[0]!
  let simHope := (gSimDone.battlefield.filter (·.name == "Phase22 HopeCr"))[0]!
  let simPlus := (gSimDone.battlefield.filter (·.name == "Phase22 PlusCr"))[0]!
  -- Control check: when `CoDoc` and `CoLegend` ARE already on `preBattlefield`, `CheckLand` enters untapped,
  -- `HopeCr` gets 4 hope counters (2 pre-existing creatures + 1 self + 1 from `CoDoc`), and `PlusCr` gets 2 +1/+1 counters!
  let gSeqCtrl0 : Game :=
    insertObject (insertObject (insertObject (addPermanent (addPermanent miniAfterDraw leg22 me me) doc22 me me)
      checkLand22 me (.hand me))
      hopeCr22 me (.hand me))
      plusCr22 me (.hand me)
  let ctrlTail := (gSeqCtrl0.player me).hand.extract ((gSeqCtrl0.player me).hand.size - 3) (gSeqCtrl0.player me).hand.size
  let gSeqCtrlDone : Game :=
    gSeqCtrl0.putToBattlefieldLoop me ctrlTail #[] false false false false false .none (some testCause) (some gSeqCtrl0.battlefield)
  let ctrlLand := (gSeqCtrlDone.battlefield.filter (·.name == "Phase22 CheckLand"))[0]!
  let ctrlHope := (gSeqCtrlDone.battlefield.filter (·.name == "Phase22 HopeCr"))[0]!
  let ctrlPlus := (gSeqCtrlDone.battlefield.filter (·.name == "Phase22 PlusCr"))[0]!
  let simultaneousPreBfOk : Bool :=
    simLand.status.tapped &&
    simHope.status.hope == 1 &&
    simPlus.status.plusOnePlusOne == 1 &&
    !ctrlLand.status.tapped &&
    ctrlHope.status.hope == 4 &&
    ctrlPlus.status.plusOnePlusOne == 2

  -- 6b. Unbatched `putOntoBattlefield` of a shock land (`entersTappedUnlessPayLife := some 2`):
  --     accepting `.entersUntappedPayLife 2` records `.life (.lost ...)` and `.zone (.moved ... .battlefield)`
  --     under the SAME non-`none` arrival `BatchId`!
  let shockLand22 : CardDef := { name := "Phase22 ShockLand", types := #[.land], staticAbilities := #[.entersTappedUnlessPayLife 2] }
  let gShock0 : Game := insertObject miniAfterDraw shockLand22 me (.hand me)
  let shockId := (gShock0.player me).hand.back!
  let preShockIdx := gShock0.events.size
  let (gShockPrompt, _) := gShock0.putOntoBattlefield shockId me (cause := some testCause)
  let payLifeRid : ReplacementId :=
    match gShockPrompt.pending with
    | .chooseReplacement _ cs => (cs.find? (fun r => r.kind == .entersUntappedPayLife 2)).getD cs[0]!
    | _ => { kind := .entersUntappedPayLife 2 }
  let gShockPaid : Game := mustApply gShockPrompt me (.chooseReplacement payLifeRid)
  let shockSlice := gShockPaid.events.extract preShockIdx gShockPaid.events.size
  let lifeBatch? := shockSlice.findSome? fun e =>
    match e.change with | .rules (.life (.lost ..)) => some e.batch | _ => none
  let enterBatch? := shockSlice.findSome? fun e =>
    match e.change with | .rules (.zone (.moved _ _ _ .battlefield ..)) => some e.batch | _ => none
  let shockBatchOk : Bool :=
    lifeBatch?.any Option.isSome &&
    lifeBatch? == enterBatch? &&
    !(gShockPaid.battlefield.filter (·.name == "Phase22 ShockLand"))[0]!.status.tapped

  mustHold "6a.simultaneousPreBfOk" simultaneousPreBfOk &&
  mustHold "6b.shockBatchOk" shockBatchOk &&
  mustHold "6.replay" ([gSimDone, gSeqCtrlDone, gShockPrompt, gShockPaid].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 7. CR 614.6 / 701.47a `finishFreshAmass` choice under `tokenDoubling`, `createdTokensThisWay`
--    across multiplied token creation (`.createAlienPerInvasion`), and CR 616.1
--    `enterWithPlusOnes` preserving unrelated `replacementOrder` entries.
#guard
  let doubler22 : CardDef := { bear with name := "Phase22 Doubler", staticAbilities := #[.tokenDoubling] }
  -- 7a. `finishFreshAmass` under `tokenDoubling` prompts `.chooseCards` across the 2 fresh 0/0 Armies:
  let gAmass0 : Game := (addPermanent miniAfterDraw doubler22 me me).amassGoblins me 3
  let amassPromptIds : Array ObjectId :=
    match gAmass0.pending with
    | .resolutionChoice q (.chooseObjects { candidates := ids, action := .amassArmy sub 3 none, .. }) =>
      if q == me && sub == .goblin && ids.size == 2 then ids else #[]
    | _ => #[]
  let chosenArmyId := amassPromptIds[1]!
  let gAmass1 : Game := mustApply gAmass0 me (.choosePermanents #[chosenArmyId])
  let survivingArmies := gAmass1.battlefield.filter (·.name == "Goblin Army")
  let freshAmassChoiceOk : Bool :=
    amassPromptIds.size == 2 &&
    survivingArmies.size == 1 &&
    survivingArmies[0]!.id == chosenArmyId &&
    survivingArmies[0]!.status.plusOnePlusOne == 3

  -- 7b. `createdTokensThisWay` across multiplied token creation (`.createAlienPerInvasion`):
  --     with 2 invasion counters and `tokenDoubling`, BOTH created Alien tokens get 2 +1/+1 counters!
  let gAlien0 : Game :=
    let g := addPermanent miniAfterDraw doubler22 me me
    let dId := (g.battlefield.filter (·.name == "Phase22 Doubler"))[0]!.id
    let g := g.recordPutCounters dId .invasion 2 (some me) (cause := some testCause)
    g.applyTriggeredAbility me (.onCombatCreateAlienPerInvasion) (some dId)
  let aliens := gAlien0.battlefield.filter (fun o => o.printed.isToken && gAlien0.hasSubtype o .alien)
  let multipliedCreatedTokensOk : Bool :=
    aliens.size == 2 &&
    aliens.all (·.status.plusOnePlusOne == 2)

  -- 7c. CR 616.1 `enterWithPlusOnes` consumes ONLY applied counter-replacement IDs from `replacementOrder`,
  --     preserving unrelated queued `ReplacementId` entries!
  let docOrd22 : CardDef := { bear with name := "Phase22 OrdDoc", staticAbilities := #[.extraCounterOnPermanents] }
  let plusOne22 : CardDef := { bear with name := "Phase22 OrdPlus", staticAbilities := #[.entersWithPlusOneCounters 1] }
  let unrelatedRid : ReplacementId := { kind := .exileOppDeath, object := some ⟨970⟩ }
  let gOrdKeep0 : Game :=
    let g := insertObject (addPermanent miniAfterDraw docOrd22 me me) plusOne22 me (.hand me)
    let docId := (g.battlefield.filter (·.name == "Phase22 OrdDoc"))[0]!.id
    let docRid : ReplacementId := { kind := .extraCounterOnPermanents, object := some docId, counterKind := some .plusOnePlusOne }
    let g := (g.change (.pushContinuationFrame {})).change (.replacementOrder #[docRid, unrelatedRid])
    let pId := (g.player me).hand.back!
    (g.putOntoBattlefield pId me (cause := some testCause)).1
  let ordPlusPerm := (gOrdKeep0.battlefield.filter (·.name == "Phase22 OrdPlus"))[0]!
  let replacementOrderPreservedOk : Bool :=
    ordPlusPerm.status.plusOnePlusOne == 2 &&
    gOrdKeep0.replacementOrder == #[unrelatedRid]

  mustHold "7a.freshAmassChoiceOk" freshAmassChoiceOk &&
  mustHold "7b.multipliedCreatedTokensOk" multipliedCreatedTokensOk &&
  mustHold "7c.replacementOrderPreservedOk" replacementOrderPreservedOk &&
  mustHold "7.replay" ([gAmass0, gAmass1, gAlien0, gOrdKeep0].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Phase22EventAlignment

end Mtg.Engine.EventTests
