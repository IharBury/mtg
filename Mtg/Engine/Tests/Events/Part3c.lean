import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase19EventAlignment

def opp19 : PlayerId := ⟨1⟩

private def mkThreePlayer19 (_seed : UInt64 := 0) : Game := miniThreePlayer

private def mkTwoHeadedGiant19 (_seed : UInt64 := 0) : Game := miniTwoHeadedGiant

-- 1. `Damage.gainLife` 3-replacement pause/resume ordering & phased-out Ring-bearer retention.
#guard
  -- 1a. CR 616.1f–g: 3 competing `.modifyLifeGain` effects (`+ 3`, `* 2`, `* 4`) on gaining 2 life:
  --     picking `* 2` first (`2 * 2 = 4`, leaving non-commuting `{+ 3, * 4}`), then `+ 3` (`4 + 3 = 7`),
  --     then auto-applying `* 4` (`7 * 4 = 28`) yields `20 + 28 = 48` life without re-applying `* 2` or restarting from `2`!
  let idAdd3 : ReplacementId := { kind := .addLifeGain, object := some ⟨901⟩ }
  let idMul2 : ReplacementId := { kind := .multiplyLifeGain, object := some ⟨902⟩ }
  let idMul4 : ReplacementId := { kind := .multiplyLifeGain, object := some ⟨903⟩ }
  let gGl0 : Game :=
    ((miniAfterDraw.createEffect
      (.replacement { id := idAdd3, affectedPlayer := me, kind := .modifyLifeGain me 3 1 })
      (cause := some testCause)).createEffect
      (.replacement { id := idMul2, affectedPlayer := me, kind := .modifyLifeGain me 0 2 })
      (cause := some testCause)).createEffect
      (.replacement { id := idMul4, affectedPlayer := me, kind := .modifyLifeGain me 0 4 })
      (cause := some testCause)
  let gGlPause1 : Game := gGl0.gainLife me 2 (cause := some testCause)
  let gGlPause2 : Game := mustApply gGlPause1 me (.chooseReplacement idMul2)
  let gGlDone : Game := mustApply gGlPause2 me (.chooseReplacement idAdd3)
  let gainLifeOrderOk : Bool :=
    (match gGlPause1.pending with | .chooseReplacement p cs => p == me && cs.size == 3 | _ => false) &&
    (match gGlPause2.pending with | .chooseReplacement p cs => p == me && cs.size == 2 && !cs.contains idMul2 | _ => false) &&
    gGlDone.pending == .none &&
    (gGlDone.player me).life == 48

  -- 1b. CR 702.26b,g / 701.54a: phasing out a Ring-bearer keeps `ringBearerId` without emitting
  --     `PermanentEvent.designation _ .ringBearer false`, treats `isRingBearer` as `false` while phased out,
  --     and restores `isRingBearer == true` once phased in!
  let gRb0 : Game := addPermanent miniAfterDraw bear me me
  let rbId := (gRb0.battlefield.filter (·.name == bear.name))[0]!.id
  let gRb1 : Game := gRb0.setRingBearer me (some rbId) (cause := some testCause)
  let prePhaseIdx := gRb1.events.size
  let gRbPhased : Game :=
    gRb1.withBatch (some testCause) fun g =>
      g.record (GameEvent.phasedOut g.turnNumber (g.snapshot (g.object! rbId)) false (cause := testCause))
  let hadClearOnPhaseOut := (gRbPhased.events.extract prePhaseIdx gRbPhased.events.size).any fun e =>
    match e.change with
    | .rules (.permanent (.designation _ .ringBearer false)) => true
    | _ => false
  let gRbPhasedIn : Game :=
    gRbPhased.withBatch (some testCause) fun g =>
      g.record (GameEvent.phasedIn g.turnNumber (g.snapshot (g.object! rbId)) (cause := testCause))
  let phasedRingBearerOk : Bool :=
    gRb1.isRingBearer me (gRb1.object! rbId) &&
    !hadClearOnPhaseOut &&
    (gRbPhased.player me).ringBearerId == some rbId &&
    !gRbPhased.isRingBearer me (gRbPhased.object! rbId) &&
    (gRbPhasedIn.player me).ringBearerId == some rbId &&
    gRbPhasedIn.isRingBearer me (gRbPhasedIn.object! rbId)

  mustHold "1a.gainLifeOrderOk" gainLifeOrderOk &&
  mustHold "1b.phasedRingBearerOk" phasedRingBearerOk &&
  mustHold "1.replay" ([gGlPause1, gGlPause2, gGlDone, gRbPhased, gRbPhasedIn].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 2. Pause-safety of `applyRiddlesPiles`, `returnLinkedExileToHand`, multiplayer idle-priority `concede`, & `.payWard` decline.
namespace Part3G30

-- 2a. `applyRiddlesPiles` pauses cleanly per card on competing graveyard->exile replacements without dropping remaining cards!
private def idExA : ReplacementId := { kind := .exileOppDeath, object := some ⟨910⟩ }

private def idExB : ReplacementId := { kind := .exileOppDeath, object := some ⟨911⟩ }

private def gRid0 : Game :=
  (miniAfterDraw.createEffect
    (.replacement { id := idExA, affectedPlayer := me, kind := .exileInsteadOfGraveyard none false })
    (cause := some testCause)).createEffect
    (.replacement { id := idExB, affectedPlayer := me, kind := .exileInsteadOfGraveyard none false })
    (cause := some testCause)

private def lib := (gRid0.player me).library

private def c1 := lib[lib.size - 1]!

private def c2 := lib[lib.size - 2]!

private def c3 := lib[lib.size - 3]!

private def gRidP1 : Game := gRid0.applyRiddlesPiles me #[c1, c2] #[c3] true

private def gRidP2 : Game := mustApply gRidP1 me (.chooseReplacement idExA)

private def gRidDone : Game := mustApply gRidP2 me (.chooseReplacement idExB)

-- 2b. `returnLinkedExileToHand` clears `linkedExile` across `Pending.chooseReplacement` only after arrival,
--     and preserves `linkedExile` when an exiled token cannot move out of exile (CR 111.8)!
private def sagaDummy : CardDef := { name := "Phase19 Link Saga", manaCost := ManaCost.empty, types := #[.enchantment] }

private def gLk0 : Game := addPermanent (insertObject miniAfterDraw bear me .exile) sagaDummy me me

private def sagaId := (gLk0.battlefield.filter (·.name == "Phase19 Link Saga"))[0]!.id

private def exCardId := (gLk0.objects.filter (fun o => o.name == bear.name && o.zone == .exile))[0]!.id

private def gLk1 : Game := gLk0.change (.object sagaId (.pushLinkedExile exCardId))

private def gLkReturned : Game := gLk1.applyEffect me Effect.chapterReturnLinkedExileToHand #[] (sourceId := some sagaId)

-- Exiled token (`CR 111.8`): `move` leaves it in exile, so `linkedExile` is not falsely cleared or logged returned!
private def _h17 := (addPermanent miniAfterDraw sagaDummy me me).createOneToken me { bear with name := "Phase19 Link Tok" }
  (cause := some testCause)
private def gTokLk0 := _h17.1
private def tokLk := _h17.2

private def sagaTokId := (gTokLk0.battlefield.filter (·.name == "Phase19 Link Saga"))[0]!.id

private def _h19 := gTokLk0.move tokLk.id .exile none (cause := some testCause)
private def gTokLk1 := _h19.1
private def exTokId := _h19.2

private def gTokLk2 : Game := gTokLk1.change (.object sagaTokId (.pushLinkedExile exTokId))

private def gTokLkBlocked : Game := gTokLk2.applyEffect me Effect.chapterReturnLinkedExileToHand #[] (sourceId := some sagaTokId)

-- 2c. Multiplayer idle-priority `concede`:
--     (i) when `⟨0⟩` & `⟨1⟩` already passed (`consecutivePasses == 2`) and `⟨2⟩` concedes, step advances cleanly;
--     (ii) when `⟨2⟩` controlled a legendary permanent owned by `⟨1⟩` and `⟨1⟩` already controls an identical legend,
--          `concede ⟨2⟩` pauses on `chooseLegend` instead of advancing the step early!
private def g3Idle0 : Game := mkThreePlayer19 42

private def g3Passed2 : Game := mustApply (mustApply g3Idle0 ⟨0⟩ .pass) ⟨1⟩ .pass

private def g3ConcedeAdv : Game := g3Passed2.concede ⟨2⟩

private def legDef19 : CardDef := { bear with name := "Phase19 Legend", supertypes := #[.legendary] }

private def g3Leg0 : Game := addPermanent (addPermanent (mkThreePlayer19 43) legDef19 ⟨1⟩ ⟨1⟩) legDef19 ⟨1⟩ ⟨1⟩

private def legIds := (g3Leg0.battlefield.filter (·.name == "Phase19 Legend")).map (·.id)

private def g3Leg1 : Game := g3Leg0.changeControl (g3Leg0.object! legIds[1]!) ⟨2⟩ (untilEot := true) (cause := some testCause)

private def g3LegPassed : Game := mustApply (mustApply g3Leg1 ⟨0⟩ .pass) ⟨1⟩ .pass

private def g3LegPaused : Game := g3LegPassed.concede ⟨2⟩

private def g3LegResolved : Game := mustApply g3LegPaused ⟨1⟩ (.keepLegend legIds[0]!)

#guard
  let riddlesPauseOk : Bool :=
    (match gRidP1.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    (gRidP1.object! c2).zone == .library me &&
    (match gRidP2.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gRidDone.pending == .none &&
    (gRidDone.followMovedToZone? c1 (· == .exile)).isSome &&
    (gRidDone.followMovedToZone? c2 (· == .exile)).isSome &&
    (gRidDone.followMovedToZone? c3 (· == .hand me)).isSome
  let linkedReturnOk : Bool :=
    (gLkReturned.object! sagaId).linkedExile.isEmpty &&
    (gLkReturned.followMovedToZone? exCardId (· == .hand me)).isSome &&
    (gTokLkBlocked.object! sagaTokId).linkedExile == #[exTokId] &&
    (gTokLkBlocked.object! exTokId).zone == .exile
  let stepBefore := g3Idle0.step
  let concedeIdleOk : Bool :=
    g3ConcedeAdv.step != stepBefore &&
    g3LegPaused.step == g3LegPassed.step &&
    g3LegPaused.legendChoicePending? &&
    g3LegResolved.pending == .none
  mustHold "2a.riddlesPauseOk" riddlesPauseOk &&
  mustHold "2b.linkedReturnOk" linkedReturnOk &&
  mustHold "2c.concedeIdleOk" concedeIdleOk

#guard
  -- 2d. `Decisions.decline` on `.payWard` clears `g.pending` and runs outer `pendingReplacement`!
  let gWd0 : Game := addPermanent (insertObject miniAfterDraw lightningBolt me (.hand me)) bear opp19 opp19
  let boltId := (gWd0.player me).hand.back!
  let wardSrcId := (gWd0.battlefield.filter (·.name == bear.name))[0]!.id
  let (gWd1, boltStackId) := gWd0.move boltId .stack (some me) (verb := some .cast) (actor := some me)
    (cause := some (.gameRule .spellCast))
  let gWd1 : Game :=
    gWd1.change (.pushStack { objectId := boltStackId, controller := me, targets := #[Target.permanent wardSrcId], targetsAnnounced := true })
  let gWd2 : Game :=
    gWd1.changes #[
      .priority opp19,
      .pending (.payWard me boltStackId (CostSpec.ofGeneric 2)),
      .pushTask (.driver (.receivePriority me))]
  let gWdDeclined : Game := mustApply gWd2 me .decline
  let wardDeclineOk : Bool :=
    gWdDeclined.pending == .none &&
    gWdDeclined.stack.isEmpty &&
    gWdDeclined.priority == me
  mustHold "2d.wardDeclineOk" wardDeclineOk &&
  mustHold "2.replay" ([gRidP1, gRidP2, gRidDone, gLkReturned, gTokLkBlocked, g3ConcedeAdv, g3LegPaused, g3LegResolved, gWdDeclined].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G30

-- 3. `Damage.markDamageOn` non-creature planeswalker damage, clamped loyalty removal, & lifelink provenance.
#guard
  -- 3a. Non-creature planeswalker dealt 2 damage loses 2 loyalty WITHOUT `DamageEvent.marked`, so animating into
  --     a 2/2 creature later in the turn does NOT destroy it via CR 704.5g!
  let pwDef19 : CardDef := {
    name := "Phase19 Walker"
    manaCost := ManaCost.empty
    supertypes := #[.legendary]
    types := #[.planeswalker]
    subtypes := #[.jace]
    loyalty := some 5
  }
  let gPw0 : Game := addPermanent miniAfterDraw pwDef19 me me
  let pwId := (gPw0.battlefield.filter (·.name == "Phase19 Walker"))[0]!.id
  let gPw0 : Game := gPw0.recordPutCounters pwId .loyalty 5 (some me) (cause := some testCause)
  let gPwDmg : Game := gPw0.markDamageOn (gPw0.object! pwId) 2 "2 dmg to walker" (cause := some testCause)
  let gPwAnim : Game :=
    (gPwDmg.setUntilEotForm (gPwDmg.object! pwId) (2, 2) (#[] : Array KeywordAbility) "becomes 2/2 creature"
      (additionalCreature := true)).checkSBA
  -- 3b. Clamped loyalty removal: 2 loyalty dealt 5 damage removes 2 (not 5); 0 loyalty dealt 3 damage emits 0 counter events!
  let gPwClamp0 : Game := addPermanent miniAfterDraw pwDef19 me me
  let pwClampId := (gPwClamp0.battlefield.filter (·.name == "Phase19 Walker"))[0]!.id
  let gPwClamp1 : Game := gPwClamp0.recordPutCounters pwClampId .loyalty 2 (some me) (cause := some testCause)
  let preClampIdx := gPwClamp1.events.size
  let gPwClamp2 : Game := gPwClamp1.markDamageOn (gPwClamp1.object! pwClampId) 5 "5 dmg to 2-loyalty walker" (cause := some testCause)
  let removedAmts := (gPwClamp2.events.extract preClampIdx gPwClamp2.events.size).filterMap fun e =>
    match e.change with
    | .rules (.permanent (.counters _ .loyalty (.removed k) _)) => some k
    | _ => none
  let preZeroLoyIdx := gPwClamp2.events.size
  let gPwZeroLoy : Game := gPwClamp2.markDamageOn (gPwClamp2.object! pwClampId) 3 "3 dmg at 0 loyalty" (cause := some testCause)
  let zeroLoyEvents := (gPwZeroLoy.events.extract preZeroLoyIdx gPwZeroLoy.events.size).filter fun e =>
    match e.change with
    | .rules (.permanent (.counters _ .loyalty (.removed _) _)) => true
    | _ => false
  let pwDamageAndLoyaltyOk : Bool :=
    (gPwDmg.object! pwId).status.counterCount .loyalty == 3 &&
    (gPwDmg.object! pwId).status.damage == 0 &&
    gPwAnim.battlefield.any (·.id == pwId) &&
    removedAmts == #[2] &&
    zeroLoyEvents.isEmpty

  -- 3c. Lifelink noncombat damage under `.multiplyDamage` passes `rep.cause` (`EventCause.replaced`) into `gainLife`!
  let llDef19 : CardDef := { bear with name := "Phase19 Lifelinker", keywords := #[Keyword.lifelink] }
  let gLl0 : Game := addPermanent miniAfterDraw llDef19 me me
  let llId := (gLl0.battlefield.filter (·.name == "Phase19 Lifelinker"))[0]!.id
  let idMulDmg : ReplacementId := { kind := .multiplyDamage, object := some llId }
  let gLl1 : Game :=
    gLl0.createEffect (.replacement { id := idMulDmg, source := some llId, controller := some me,
                                      affectedPlayer := opp19, kind := .multiplyDamage (some llId) 2 })
      (cause := some testCause)
  let preLlIdx := gLl1.events.size
  let gLlDone : Game :=
    gLl1.dealDamageToPlayer opp19 2 (source := some (gLl1.object! llId)) (cause := some testCause)
  let gainedReplaced := (gLlDone.events.extract preLlIdx gLlDone.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.life (.gained p 4)), some (.replaced r _) => p == me && r == idMulDmg
    | _, _ => false

  mustHold "3ab.pwDamageAndLoyaltyOk" pwDamageAndLoyaltyOk &&
  mustHold "3c.gainedReplaced" gainedReplaced &&
  mustHold "3.replay" ([gPwDmg, gPwAnim, gPwClamp2, gPwZeroLoy, gLlDone].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 4. CR 118.9 `payLifeEqualManaValue`, CR 119.4b/8 `canPayLife` & `payLifeCost`, `forObject`, & `.library`/`.command` `fromZone`.
namespace Part3G32

-- 4a. CR 118.9 / 601.2g: 0-MV exiled spell with `payLifeEqualManaValue` casts for 0 life;
--     2-MV exiled spell with `payLifeEqualManaValue` and 0 mana in pool proposes cleanly, opens
--     `.activateManaAbilities me`, and pays 2 life with `forObject == some spellId` on `.pay`!
private def mv2Bear : CardDef := creature "Phase19 2MV Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def gPl0 : Game := insertObject (insertObject miniAfterDraw bear me .exile) mv2Bear me .exile

private def exZeroId := (gPl0.objects.filter (fun o => o.name == bear.name && o.zone == .exile))[0]!.id

private def exTwoId := (gPl0.objects.filter (fun o => o.name == "Phase19 2MV Bear" && o.zone == .exile))[0]!.id

private def gPl1 : Game :=
  (gPl0.createEffect
    (.playPermission exZeroId { player := me, whileExiled := true, payLifeEqualManaValue := true })
    (cause := some testCause)).createEffect
    (.playPermission exTwoId { player := me, whileExiled := true, payLifeEqualManaValue := true })
    (cause := some testCause)

private def gCastZero : Game := mustApply gPl1 me (.cast exZeroId)

private def gCastTwoProp : Game := mustApply gPl1 me (.cast exTwoId)

private def gCastTwoPaid : Game := mustApply gCastTwoProp me .pay

-- 4b. CR 119.4b / 119.8: `canPayLife` & `payLifeCost` forbid `n > 0` under `lifeCantChange` / `lifeLocked` while allowing `0`!
private def gLc : Game := miniAfterDraw.createEffect (.lifeCantChange me) (cause := some testCause)

-- 4c. `offerMayPayPick` with `sourceId := none` never leaks `noSourceSentinelId` into `forObject`;
--     `activateManaAbility` on a `tapPayLifeAddOneOf` land stamps `forObject := some landId`!
private def painLand19 : CardDef := {
  name := "Phase19 Pain Land"
  manaCost := ManaCost.empty
  types := #[.land]
  activatedAbilities := #[ActivatedAbility.manaAbility
    (.oneOf (.explicit #[.colored .red, .colored .green]) (.const 1))
    (CostSpec.ofItems #[.tapSelf, .payLife (.const 1)])]
}

private def gMp0 : Game := addPermanent miniAfterDraw painLand19 me me

private def landId := (gMp0.battlefield.filter (·.name == "Phase19 Pain Land"))[0]!.id

private def gLandPaid : Game := mustApply gMp0 me (.activateManaAbility landId 0 #[.colored .red] #[])

private def discId := (miniAfterDraw.player me).hand.back!

private def gSourceless0 : Game :=
  miniAfterDrawFrame.beginResolutionChoice me (.chooseObjects {
    candidates := (miniAfterDraw.player me).hand
    prompt := "may discard a card, or decline"
    policy := .costPick .discardACard none true
    action := .payPickThen .discardACard .noop none
    acceptDiscardAlias := true
  }) "Discard a card?"

private def gSourcelessPaid : Game := mustApply gSourceless0 me (.choosePermanents #[discId])

#guard
  let twoStackId := gCastTwoProp.stack.back!.objectId
  let preAcceptIdx := gCastTwoProp.events.size
  let paidForSpell := (gCastTwoPaid.events.extract preAcceptIdx gCastTwoPaid.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.life (.lost p 2 false)), some (.costPayment .life payer (some oid)) =>
      p == me && payer == me && oid == twoStackId
    | _, _ => false
  let payLifeMvOk : Bool :=
    gCastZero.pending == .none &&
    (gCastZero.player me).life == 20 &&
    gCastZero.stack.size == 1 &&
    gCastTwoProp.pending == .activateManaAbilities me &&
    (gCastTwoPaid.player me).life == 18 &&
    paidForSpell
  let lifeLockCostOk : Bool :=
    gLc.canPayLife me 0 &&
    !gLc.canPayLife me 1 &&
    (gLc.payLifeCost me 0).isOk &&
    !(gLc.payLifeCost me 1).isOk
  let preLandIdx := gMp0.events.size
  let landForObjOk := (gLandPaid.events.extract preLandIdx gLandPaid.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.life (.lost _ 1 false)), some (.costPayment .life _ (some oid)) => oid == landId
    | _, _ => false
  let preSlIdx := gSourceless0.events.size
  let sourcelessForObjOk := (gSourcelessPaid.events.extract preSlIdx gSourcelessPaid.events.size).any fun e =>
    match e.change, e.cause? with
    | .rules (.zone (.moved _ _ (.hand _) (.graveyard _) ..)), some (.costPayment .discard _ forObj) => forObj == none
    | _, _ => false
  mustHold "4a.payLifeMvOk" payLifeMvOk &&
  mustHold "4b.lifeLockCostOk" lifeLockCostOk &&
  mustHold "4c.forObjOk" landForObjOk &&
  mustHold "4c.forObjOk" sourcelessForObjOk

#guard
  -- 4d. `CastEvent.spellCast` records actual `.library` `fromZone` when casting from top of library!
  let topCasterDef : CardDef := { bear with name := "Phase19 Top Caster", staticAbilities := #[.mayCastCreaturesFromTop] }
  let gLib0 : Game := insertObject (addPermanent miniAfterDraw topCasterDef me me) bear me (.library me)
  let topBearId := (gLib0.player me).library.back!
  let preLibCastIdx := gLib0.events.size
  let gLibCast : Game := mustApply gLib0 me (.cast topBearId)
  let libFromZoneOk := (gLibCast.events.extract preLibCastIdx gLibCast.events.size).any fun e =>
    match e.change with
    | .rules (.cast (.spellCast _ p z)) => p == me && z == .library me
    | _ => false
  mustHold "4d.libFromZoneOk" libFromZoneOk &&
  mustHold "4.replay" ([gCastZero, gCastTwoProp, gCastTwoPaid, gLc, gLandPaid, gSourcelessPaid, gLibCast].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G32

-- 5. CR 603.3b–d per-trigger target prompting, departed-token `.stackTriggerUnusedMode`, 0-mode `announced`,
--    `stepHydeChoose` Mode 1 on non-`+1/+1` counters, departed-opponent noncombat damage, & `.gainLifePlusOnes` protection.
namespace Part3G33

-- 5a. Ordered `putTriggerBatch` where trigger 1 requires a target and trigger 2 is untargeted:
--     trigger 1 is placed on `g.stack` and prompts `chooseTargets me` BEFORE trigger 2 enters `g.stack`,
--     and answering the target places trigger 2 without re-prompting `chooseTriggerToStack`!
private def tgtPingTrig : TriggeredAbility :=
  TriggeredAbility.mkTrigger .thisEnters {
    targets := .opponent
    body := Instruction.dealDamageFixed (.targetSlot 0) 1
  }

private def drawTrig : TriggeredAbility := .onEnterDraw 1

private def dualEnterDef : CardDef := {
  bear with
  name := "Phase19 Dual Enter"
  triggeredAbilities := #[tgtPingTrig, drawTrig]
}

private def gTb0 : Game := insertObject miniAfterDraw dualEnterDef me (.hand me)

private def deHandId := (gTb0.player me).hand.back!

private def gTbCast : Game := mustApply gTb0 me (.cast deHandId)

private def gTbOrderPrompt : Game := mustApply (mustApply gTbCast me .pass) opp19 .pass

private def gTbAfterOrder : Game := mustApply gTbOrderPrompt me (.stackTriggers #[0, 1])

private def gTbAfterTarget : Game := mustApply gTbAfterOrder me (.target (Target.player opp19))

-- 5b. Departed-token `.stackTriggerUnusedMode` records `TriggerQueueEvent.modeChosen` even after `ceaseToExist`,
--     and 0-mode `.chooseUpToXModes` (`chosenX := 0`) + `.upToTriggerModes` `.decline` emit `CastEvent.announced #[]`!
private def unusedAb : TriggeredAbility := TriggeredAbility.mkTrigger (.gainLife .you) Effect.triggerGollumMode

private def _h11 := miniAfterDraw.createOneToken me { bear with name := "Phase19 Mode Token", triggeredAbilities := #[unusedAb] }
  (cause := some testCause)
private def gTokU0 := _h11.1
private def tokU := _h11.2

private def gTokU1 : Game := gTokU0.ceaseToExist tokU.id (cause := some testCause)

private def gTokU2 : Game := gTokU1.putTriggeredAbilityOnStack me tokU unusedAb "triggers" (eventCause := some testCause)

private def gTokUModeChosen : Game := mustApply gTokU2 me (.chooseMode 0)

private def upToAb : TriggeredAbility := TriggeredAbility.mkTrigger .thisEnters Effect.enterChooseUpToXModes

private def xZeroSrc : GameObject := { (miniAfterDraw.object! (miniAfterDraw.player me).library[0]!) with chosenX := some 0 }

private def gX0 : Game := miniAfterDraw.putTriggeredAbilityOnStack me xZeroSrc upToAb "enters" (eventCause := some testCause)

private def xOneSrc : GameObject := { xZeroSrc with chosenX := some 1 }

private def gX1 : Game := miniAfterDraw.putTriggeredAbilityOnStack me xOneSrc upToAb "enters" (eventCause := some testCause)

private def gX1Declined : Game := mustApply gX1 me .decline

-- 5c. `stepHydeChoose` Mode 1 removes a non-`+1/+1` counter (`.shield`) from a creature and draws 1 card!
private def gHy0 : Game := addPermanent miniAfterDraw bear me me

private def hyBear := (gHy0.battlefield.filter (·.name == bear.name))[0]!.id

private def gHy1 : Game := gHy0.recordPutCounters hyBear .shield 1 (some me) (cause := some testCause)

private def gHyPrompt : Game :=
  gHy1.applyTriggeredAbility me (.onStep Effect.stepHydeChoose) (some hyBear) #[Target.permanent hyBear]

private def gHyDone : Game := mustApply gHyPrompt me (.chooseMode 1)

-- 5d. CR 800.4i departed-opponent `condOpponentDealtNoncombatDamageLastTurn` & `.gainLifePlusOnes` `sourceId` protection!
private def g3Nc0 : Game := mkThreePlayer19 44

private def g3Nc1 : Game := g3Nc0.dealDamageToPlayer ⟨1⟩ 2 (cause := some testCause)

private def g3Nc2 : Game := (g3Nc1.concede ⟨1⟩).startNextTurnAndBegin

#guard
  let perTriggerBatchOk : Bool :=
    gTbOrderPrompt.pending == .chooseTriggerToStack me &&
    gTbAfterOrder.pending == .chooseTargets me &&
    gTbAfterOrder.stack.size == 1 &&
    gTbAfterOrder.waitingTriggers.size == 1 &&
    gTbAfterOrder.waitingTriggers[0]!.ordered &&
    gTbAfterTarget.pending == .none &&
    gTbAfterTarget.stack.size == 2 &&
    gTbAfterTarget.waitingTriggers.isEmpty
  let preUnusedIdx := gTokU2.events.size
  let unusedModeRecorded := (gTokUModeChosen.events.extract preUnusedIdx gTokUModeChosen.events.size).any fun e =>
    match e.change with
    | .rules (.triggerQueue (.modeChosen sid 0 true)) => sid == tokU.id
    | _ => false
  let preX0Idx := miniAfterDraw.events.size
  let x0Announced := (gX0.events.extract preX0Idx gX0.events.size).any fun e =>
    match e.change with
    | .rules (.cast (.announced _ #[] _ _)) => true
    | _ => false
  let preDeclineIdx := gX1.events.size
  let x1DeclineAnnounced := (gX1Declined.events.extract preDeclineIdx gX1Declined.events.size).any fun e =>
    match e.change with
    | .rules (.cast (.announced _ #[] _ _)) => true
    | _ => false
  let handBeforeHy := (gHy1.player me).hand.size
  let hydeShieldOk : Bool :=
    (gHyDone.object! hyBear).status.shield == 0 &&
    (gHyDone.player me).hand.size == handBeforeHy + 1
  let depOppHeld := g3Nc2.evalTriggerCond ⟨0⟩ none none TriggeredAbility.condOpponentDealtNoncombatDamageLastTurn
  mustHold "5a.perTriggerBatchOk" perTriggerBatchOk &&
  mustHold "5b.modesAndAnnouncedOk" unusedModeRecorded &&
  mustHold "5b.modesAndAnnouncedOk" x0Announced &&
  mustHold "5b.modesAndAnnouncedOk" x1DeclineAnnounced &&
  mustHold "5c.hydeShieldOk" hydeShieldOk &&
  mustHold "5d.depOppAndProtOk" depOppHeld

#guard
  let proWhiteBear : CardDef := { bear with name := "Phase19 ProWhite Bear", keywords := #[.protection (.color (.literal .white))] }
  let whiteWatcher : CardDef := {
    bear with
    name := "Phase19 White Watcher"
    manaCost := ManaCost.ofColor .white
    triggeredAbilities := #[TriggeredAbility.mkTrigger (.gainLife .you) Effect.resourceGainLifePlusOnes]
  }
  let gPwProt0 : Game := addPermanent (addPermanent miniAfterDraw proWhiteBear me me) whiteWatcher me me
  let pwBearId := (gPwProt0.battlefield.filter (·.name == "Phase19 ProWhite Bear"))[0]!.id
  let wSrc := gPwProt0.battlefield.filter (·.name == "Phase19 White Watcher") |>.getD 0 default
  let protTargetingOk : Bool :=
    !(gPwProt0.legalTriggerTargets me wSrc.printed.triggeredAbilities[0]! (some wSrc.id)).contains (Target.permanent pwBearId)
  mustHold "5d.depOppAndProtOk" protTargetingOk &&
  mustHold "5.replay" ([gTbOrderPrompt, gTbAfterOrder, gTbAfterTarget, gTokUModeChosen, gX0, gX1Declined, gHyDone, g3Nc2].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G33

-- 6. CR 707.10c / 800.4d copy-retarget guards & CR 608.2b multi-target / shared-constraint legality.
#guard
  -- 6a. `execStack` `.copyStackObject`: untargeted spell skips `.retargetStackObjects`; `lost` controller skips `.retargetStackObjects`;
  --     and a copy whose original target became hexproof may `.decline` to keep its illegal target (CR 707.10c)!
  let copyCastEff : Effect := { body := .stack (.copyStackObject .triggerSubject (.const 1) true) }
  let untargetedSorcery : CardDef := {
    name := "Phase19 Untargeted Draw"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let gCp0 : Game := addPermanent (insertObject miniAfterDraw untargetedSorcery me (.hand me)) bear me me
  let cpSrc := (gCp0.battlefield.filter (·.name == bear.name))[0]!
  let uId := (gCp0.player me).hand.back!
  let (gCp1, uStackId) := gCp0.move uId .stack (some me) (verb := some .cast) (actor := some me) (cause := some testCause)
  let gCp1 : Game := gCp1.putStackEntry me uStackId
  let gCp1 : Game := gCp1.putTriggeredAbilityOnStack me cpSrc (.onEnterDraw 1) "cast"
    (cause := some (gCp1.object! uStackId)) (eventCause := some testCause)
  let gCp1 : Game := gCp1.changes #[.pushContinuationFrame {}, .resolvingAbility (some gCp1.stack.back!.objectId)]
  let gCpUntargeted : Game := gCp1.applyUnifiedAbility me copyCastEff #[]
  -- Targeted spell copied while original target gained hexproof: `.decline` keeps unchanged target!
  let gCpT0 : Game := addPermanent (addPermanent (insertObject miniAfterDraw lightningBolt me (.hand me)) bear opp19 opp19) hero me me
  let cpTSrc := (gCpT0.battlefield.filter (·.name == hero.name))[0]!
  let bHand := (gCpT0.player me).hand.back!
  let oppBear := (gCpT0.battlefield.filter (·.name == bear.name))[0]!.id
  let (gCpT1, bStackId) := gCpT0.move bHand .stack (some me) (verb := some .cast) (actor := some me) (cause := some testCause)
  let gCpT1 : Game :=
    gCpT1.change (.pushStack { objectId := bStackId, controller := me, targets := #[Target.permanent oppBear], targetsAnnounced := true })
  let gCpT1 : Game := gCpT1.createEffect (.keywordsUntilEot oppBear #[Keyword.hexproof]) (cause := some testCause)
  let gCpT2 : Game := gCpT1.putTriggeredAbilityOnStack me cpTSrc (.onEnterDraw 1) "cast"
    (cause := some (gCpT1.object! bStackId)) (eventCause := some testCause)
  let gCpT2 : Game := gCpT2.changes #[.pushContinuationFrame {}, .resolvingAbility (some gCpT2.stack.back!.objectId)]
  let gCpTPrompt : Game := gCpT2.applyUnifiedAbility me copyCastEff #[]
  let gCpTDeclined : Game := mustApply gCpTPrompt me .decline
  -- `lost` controller skips `.retargetStackObjects` (CR 800.4d):
  let gCpLost : Game :=
    (gCpT2.record (GameEvent.playerLost gCpT2.turnNumber me .conceded (cause := some testCause))).applyUnifiedAbility me copyCastEff #[]
  let copyGuardsOk : Bool :=
    gCpUntargeted.pending == Pending.none &&
    gCpUntargeted.stack.size == 3 &&
    (match gCpTPrompt.pending with | .resolutionChoice p (.retargetStackObjects ..) => p == me | _ => false) &&
    gCpTDeclined.pending == Pending.none &&
    gCpLost.pending == Pending.none

  -- 6b. CR 608.2b shared-constraint legality (`targetsAllIllegalForSpec` on `.twoNonlandsSharingType` &
  --     `.upToTwoCreaturesTotalMvAtMost 3`) + `putPalantirInfluence` player legality!
  let enchDef19 : CardDef := { name := "Phase19 Enchantment", manaCost := ManaCost.empty, types := #[.enchantment] }
  let gSh0 : Game := addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero me me) enchDef19 me me
  let shBear := (gSh0.battlefield.filter (·.name == bear.name))[0]!.id
  let shHero := (gSh0.battlefield.filter (·.name == hero.name))[0]!.id
  let shEnch := (gSh0.battlefield.filter (·.name == "Phase19 Enchantment"))[0]!.id
  let (gShOneLeft, _) := gSh0.move shHero (.graveyard me) none (cause := some testCause)
  let twoMvA : CardDef := creature "Phase19 2MV A" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let twoMvB : CardDef := creature "Phase19 2MV B" (ManaCost.ofGeneric 2) #[.bear] 2 2
  let gMv0 : Game := addPermanent (addPermanent miniAfterDraw twoMvA opp19 opp19) twoMvB opp19 opp19
  let mvAId := (gMv0.battlefield.filter (·.name == "Phase19 2MV A"))[0]!.id
  let mvBId := (gMv0.battlefield.filter (·.name == "Phase19 2MV B"))[0]!.id
  let gPal0 : Game := (addPermanent miniAfterDraw { enchDef19 with name := "Phase19 Palantir" } me me).createEffect
    (.protectionFromEverything opp19) (cause := some testCause)
  let palId := (gPal0.battlefield.filter (·.name == "Phase19 Palantir"))[0]!.id
  let (gPalRefused, palRes) := gPal0.putPalantirInfluence palId (some opp19)
  let sharedLegalityOk : Bool :=
    !gSh0.targetsAllIllegalForSpec me .twoNonlandsSharingType #[Target.permanent shBear, Target.permanent shHero] &&
    gSh0.targetsAllIllegalForSpec me .twoNonlandsSharingType #[Target.permanent shBear, Target.permanent shEnch] &&
    !gShOneLeft.targetsAllIllegalForSpec me .twoNonlandsSharingType #[Target.permanent shBear, Target.permanent shHero] &&
    gMv0.targetsAllIllegalForSpec me (.upToTwoCreaturesTotalMvAtMost 3) #[Target.permanent mvAId, Target.permanent mvBId] &&
    !gMv0.targetsAllIllegalForSpec me (.upToTwoCreaturesTotalMvAtMost 4) #[Target.permanent mvAId, Target.permanent mvBId] &&
    palRes.isNone

  mustHold "6a.copyGuardsOk" copyGuardsOk &&
  mustHold "6b.sharedLegalityOk" sharedLegalityOk &&
  mustHold "6.replay" ([gCpUntargeted, gCpTPrompt, gCpTDeclined, gCpLost, gShOneLeft, gPalRefused].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 7. CR 704.5e off-stack copy zone moves, CR 303.4f–g non-cast Aura `putOntoBattlefield`, & batched `Pumps`.
#guard
  -- 7a. CR 704.5e / 707.10f / 707.12:
  --     (i) permanent spell copy resolving onto `.battlefield` becomes a token (`isToken == true`) and survives `checkSBA`;
  --     (ii) countered spell copy moved again (`.graveyard` -> `.hand`) before `checkSBA` keeps `isCopy == true` and ceases to exist in `checkSBA`!
  let gSc0 : Game := insertObject miniAfterDraw bear me (.hand me)
  let bCardId := (gSc0.player me).hand.back!
  let gScCast : Game := mustApply gSc0 me (.cast bCardId)
  let origSpellObj := gScCast.object! gScCast.stack.back!.objectId
  let (gScCopied, _) := gScCast.copyStackSpellWithId origSpellObj me
  let gScPermResolved : Game := (gScCopied.resolveTop).checkSBA
  -- Countered copy moved `.stack` -> `.graveyard` -> `.hand` before SBAs:
  let (gScCopied2, gyCopyOpt) := gScCast.copyStackSpellWithId origSpellObj me
  let gyCopyId := gyCopyOpt.getD ⟨0⟩
  let (gCopyGy, gyArrId) := gScCopied2.move gyCopyId (.graveyard me) none (cause := some testCause)
  let (gCopyHand, handArrId) := gCopyGy.move gyArrId (.hand me) none (cause := some testCause)
  let gCopySba : Game := gCopyHand.checkSBA
  let offStackCopyOk : Bool :=
    gyCopyOpt.isSome &&
    (gScPermResolved.permanentsOf me).any (fun o => o.name == bear.name && o.printed.isToken) &&
    (gCopyGy.object! gyArrId).isCopy &&
    (gCopyHand.object! handArrId).isCopy &&
    (gCopySba.findObject? handArrId).isNone &&
    !(gCopySba.player me).hand.contains handArrId

  -- 7b. CR 303.4f–g single-card non-cast Aura `putOntoBattlefield`:
  --     0 hosts -> stays in graveyard; 1 hexproof opponent host -> attaches without targeting; 2 hosts -> prompts `.asEntersAttachAura`!
  let testAura19 : CardDef := aura "Phase19 Aura" (ManaCost.ofColor .green) "Enchant creature"
  let hexBear19 : CardDef := { bear with name := "Phase19 Hex Host", keywords := #[Keyword.hexproof] }
  let gAuZero0 : Game := insertObject miniAfterDraw testAura19 me (.graveyard me)
  let auZeroId := (gAuZero0.player me).graveyard.back!
  let (gAuZeroDone, _) := gAuZero0.putOntoBattlefield auZeroId me (cause := some testCause)
  let gAuOne0 : Game := addPermanent (insertObject miniAfterDraw testAura19 me (.graveyard me)) hexBear19 opp19 opp19
  let auOneId := (gAuOne0.player me).graveyard.back!
  let hexHostId := (gAuOne0.battlefield.filter (·.name == "Phase19 Hex Host"))[0]!.id
  let (gAuOneDone, auEnteredId) := gAuOne0.putOntoBattlefield auOneId me (cause := some testCause)
  let gAuTwo0 : Game := addPermanent (insertObject gAuOne0 testAura19 me (.graveyard me)) bear me me
  let myHostId := (gAuTwo0.battlefield.filter (·.name == bear.name))[0]!.id
  let auTwoCardId := (gAuTwo0.player me).graveyard.back!
  let (gAuTwoPrompt, _) := gAuTwo0.putOntoBattlefield auTwoCardId me (cause := some testCause)
  let gAuTwoDone : Game :=
    match gAuTwoPrompt.pending with
    | .chooseReplacement _ cs =>
      let pick := cs.find? (fun r => r.kind == .asEntersAttachAura myHostId) |>.getD cs[0]!
      mustApply gAuTwoPrompt me (.chooseReplacement pick)
    | _ => gAuTwoPrompt
  let singleAuraPutOk : Bool :=
    (gAuZeroDone.object! auZeroId).zone == .graveyard me &&
    (gAuOneDone.object! auEnteredId).isOnBattlefield &&
    (gAuOneDone.object! auEnteredId).attachedTo == some hexHostId &&
    (match gAuTwoPrompt.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gAuTwoDone.pending == .none &&
    gAuTwoDone.battlefield.any (fun o => o.name == "Phase19 Aura" && o.attachedTo == some myHostId)

  -- 7c. Batched `Pumps.pumpPermanent` (`trample := true`) & `Pumps.grantUntilEotKeywords` share one `BatchId`!
  let gPm0 : Game := addPermanent miniAfterDraw bear me me
  let pmBear := (gPm0.battlefield.filter (·.name == bear.name))[0]!.id
  let prePmIdx := gPm0.events.size
  let gPm1 : Game := gPm0.pumpPermanent (gPm0.object! pmBear) 2 2 (trample := true)
  let pmBatches := (gPm1.events.extract prePmIdx gPm1.events.size).filterMap fun e =>
    match e.change with
    | .rules (.continuousEffect (.created ..)) => some e.batch
    | _ => none
  let preKwIdx := gPm1.events.size
  let gPm2 : Game := gPm1.grantUntilEotKeywords (gPm1.object! pmBear) [Keyword.flying, Keyword.vigilance]
  let kwBatches := (gPm2.events.extract preKwIdx gPm2.events.size).filterMap fun e =>
    match e.change with
    | .rules (.continuousEffect (.created ..)) => some e.batch
    | _ => none
  let batchedPumpsOk : Bool :=
    pmBatches.size == 2 && pmBatches[0]!.isSome && pmBatches[0]! == pmBatches[1]! &&
    kwBatches.size == 2 && kwBatches[0]!.isSome && kwBatches[0]! == kwBatches[1]!

  mustHold "7a.offStackCopyOk" offStackCopyOk &&
  mustHold "7b.singleAuraPutOk" singleAuraPutOk &&
  mustHold "7c.batchedPumpsOk" batchedPumpsOk &&
  mustHold "7.replay" ([gScPermResolved, gCopyGy, gCopyHand, gCopySba, gAuZeroDone, gAuOneDone, gAuTwoPrompt, gAuTwoDone, gPm1, gPm2].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 8. CR 701.15b goad & `leftoverFlyingRestriction`, CR 508.8 combat step-skip fidelity,
--    CR 810 Two-Headed Giant Hexproof/Ward, CR 724.1 `playerControl` window/expiry, & `hasActiveEffect` `durationActive`.
namespace Part3G36

-- 8a. CR 701.15b goad non-goader player attacks & `leftoverFlyingRestriction`:
--     in a 3-player game (`⟨0⟩` active, `⟨1⟩` goader with planeswalker `pw1`, `⟨2⟩` other opponent),
--     a creature goaded by `⟨1⟩` MUST attack `⟨2⟩` (attacking `pw1` or `⟨1⟩` is illegal while attacking `⟨2⟩` is legal)!
private def pwGoadDef : CardDef := {
  name := "Phase19 Goader PW"
  manaCost := ManaCost.empty
  supertypes := #[.legendary]
  types := #[.planeswalker]
  subtypes := #[.jace]
  loyalty := some 3
}

private def gGd0__s1 : Game := addPermanent (addPermanent (mkThreePlayer19 45) { bear with keywords := #[Keyword.haste] } ⟨0⟩ ⟨0⟩) pwGoadDef ⟨1⟩ ⟨1⟩

private def gdAtk := (gGd0__s1.battlefield.filter (·.name == bear.name))[0]!.id

private def gdPw := (gGd0__s1.battlefield.filter (·.name == "Phase19 Goader PW"))[0]!.id

private def gGd0 : Game :=
  (gGd0__s1.recordPutCounters gdPw .loyalty 3 (some ⟨1⟩) (cause := some testCause)).record
    (GameEvent.designation gGd0__s1.turnNumber (gGd0__s1.snapshot (gGd0__s1.object! gdAtk)) (.goaded ⟨1⟩ true) true (cause := testCause))

private def gGd1__s5 : Game := gGd0.beginStep .beginningOfCombat

private def gGd1 : Game := mustApply (mustApply (mustApply gGd1__s5 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass

private def gGdAttackP2 : Game := mustApply gGd1 ⟨0⟩ (.declareAttackers #[gdAtk] (some ⟨2⟩) #[] #[none])

-- `leftoverFlyingRestriction`: flying `.attacksEachCombatIfAble` creature is NOT forced to attack `opp` who has `.flyingCantAttackYouOrBlockYours`,
-- unless `opp` controls a planeswalker (or when `opp` controls no planeswalker, `declareAttackers #[]` succeeds)!
private def moatLikeDef : CardDef := {
  name := "Phase19 AntiFlyer"
  manaCost := ManaCost.empty
  types := #[.enchantment]
  staticAbilities := #[.flyingCantAttackYouOrBlockYours]
}

private def mustFlyerDef : CardDef := {
  bear with
  name := "Phase19 Must Flyer"
  keywords := #[Keyword.flying, Keyword.haste]
  staticAbilities := #[.attacksEachCombatIfAble]
}

private def gFl0 : Game := addPermanent (addPermanent miniAfterDraw mustFlyerDef me me) moatLikeDef opp19 opp19

private def gFl1 : Game := mustApply (mustApply (gFl0.beginStep .beginningOfCombat) me .pass) opp19 .pass

private def gFlNoAtk : Game := mustApply gFl1 me (.declareAttackers #[] none #[] #[])

-- 8b. CR 508.8 / 509.1 / 510.1 combat step-skip fidelity:
--     0 attackers declared skips to `.endOfCombat`, whereas 1 attacker declared then exiled during `.declareAttackers`
--     priority still enters `.declareBlockers` and `.combatDamage` (with NO empty `CombatEvent.damageAssigned`)!
private def gSkZero : Game := mustApply (mustApply gFlNoAtk me .pass) opp19 .pass

private def gSk0 : Game := addPermanent miniAfterDraw { bear with keywords := #[Keyword.haste] } me me

private def skAtk := (gSk0.battlefield.filter (·.name == bear.name))[0]!.id

private def gSk1 : Game := mustApply (mustApply (gSk0.beginStep .beginningOfCombat) me .pass) opp19 .pass

private def gSk2 : Game := mustApply gSk1 me (.declareAttackers #[skAtk] none #[] #[])

private def _h21 := gSk2.move skAtk .exile none (cause := some testCause)
private def gSk3 := _h21.1

private def gSkBlk : Game := mustApply (mustApply gSk3 me .pass) opp19 .pass

private def gSkDmg : Game := mustApply (mustApply gSkBlk me .pass) opp19 .pass

-- 8c. CR 810 Two-Headed Giant Hexproof / Ward teammate vs opponent checks!
private def wardBear19 : CardDef := { bear with name := "Phase19 Ward Bear", keywords := #[.ward (CostSpec.ofGeneric 2)] }

private def hexBear2hg : CardDef := { bear with name := "Phase19 2HG Hex", keywords := #[Keyword.hexproof] }

private def freePing19 : CardDef := { lightningBolt with name := "Phase19 Free Ping", manaCost := ManaCost.empty }

private def g2h0 : Game := addPermanent (addPermanent mkTwoHeadedGiant19 wardBear19 ⟨1⟩ ⟨1⟩) hexBear2hg ⟨2⟩ ⟨2⟩

private def wbId := (g2h0.battlefield.filter (·.name == "Phase19 Ward Bear"))[0]!.id

private def g2hBoltMate0 : Game := insertObject g2h0 freePing19 ⟨0⟩ (.hand ⟨0⟩)

private def bMateCard := (g2hBoltMate0.player ⟨0⟩).hand.back!

private def g2hMateCast : Game := mustApply (mustApply g2hBoltMate0 ⟨0⟩ (.cast bMateCard)) ⟨0⟩ (.target (Target.permanent wbId))

private def g2hBoltOpp0 : Game := (insertObject g2h0 freePing19 ⟨2⟩ (.hand ⟨2⟩)).change (.priority ⟨2⟩)

private def bOppCard := (g2hBoltOpp0.player ⟨2⟩).hand.back!

private def g2hOppCast : Game := mustApply (mustApply g2hBoltOpp0 ⟨2⟩ (.cast bOppCard)) ⟨2⟩ (.target (Target.permanent wbId))

#guard
  let attackPwRejected := !(gGd1.apply ⟨0⟩ (.declareAttackers #[gdAtk] (some ⟨1⟩) #[] #[some gdPw])).isOk
  let attackGoaderRejected := !(gGd1.apply ⟨0⟩ (.declareAttackers #[gdAtk] (some ⟨1⟩) #[] #[none])).isOk
  let goadAndFlyerOk : Bool :=
    attackPwRejected && attackGoaderRejected &&
    (gGdAttackP2.object! gdAtk).status.attackingTarget == some (.player ⟨2⟩) &&
    gFlNoAtk.pending == .none
  let preDmgStepIdx := gSkBlk.events.size
  let hadEmptyDmgAssigned := (gSkDmg.events.extract preDmgStepIdx gSkDmg.events.size).any fun e =>
    match e.change with
    | .rules (.combat (.damageAssigned ..)) => true
    | _ => false
  let combatSkipFidelityOk : Bool :=
    gSkZero.step == .endOfCombat &&
    gSkBlk.step == .declareBlockers &&
    gSkBlk.pending == .none &&
    gSkDmg.step == .combatDamage &&
    gSkDmg.pending == .none &&
    !hadEmptyDmgAssigned
  let hbId := (g2h0.battlefield.filter (·.name == "Phase19 2HG Hex"))[0]!.id
  let twoHeadedHexWardOk : Bool :=
    !g2h0.canBeTargetedBy ⟨0⟩ (g2h0.object! hbId) &&
    !g2h0.canBeTargetedBy ⟨1⟩ (g2h0.object! hbId) &&
    g2h0.canBeTargetedBy ⟨3⟩ (g2h0.object! hbId) &&
    g2hMateCast.pending == .none &&
    g2hMateCast.stack.size == 1 &&
    g2hOppCast.pending == .none &&
    g2hOppCast.stack.size == 2
  mustHold "8a.goadAndFlyerOk" goadAndFlyerOk &&
  mustHold "8b.combatSkipFidelityOk" combatSkipFidelityOk &&
  mustHold "8c.twoHeadedHexWardOk" twoHeadedHexWardOk

#guard
  -- 8d. CR 724.1 `playerControl` (`onNextTurn == true` vs `false`) & `Core.hasActiveEffect` `durationActive`!
  let gPcNext0 : Game := miniAfterDraw.createEffect (.playerControl me opp19 true) (cause := some testCause)
  let gPcNextOpp : Game := gPcNext0.startNextTurnAndBegin
  let gPcNextAfter : Game := gPcNextOpp.startNextTurnAndBegin
  let gPcNow0 : Game := miniAfterDraw.createEffect (.playerControl me opp19 false) (cause := some testCause)
  let gPcNowEot : Game := gPcNow0.clearEOT
  let gHa0 : Game := addPermanent miniAfterDraw bear me me
  let haSrc := (gHa0.battlefield.filter (·.name == bear.name))[0]!.id
  let addLandSpec : ContinuousEffectSpec := .playerRule me (.additionalLands 1) (.whileSourceOnBattlefield haSrc)
  let gHa1 : Game := gHa0.createEffect addLandSpec (cause := some testCause)
  let gHaPhased : Game := gHa1.record (GameEvent.phasedOut gHa1.turnNumber (gHa1.snapshot (gHa1.object! haSrc)) false (cause := testCause))
  let gHaPhasedIn : Game := gHaPhased.record (GameEvent.phasedIn gHaPhased.turnNumber (gHaPhased.snapshot (gHaPhased.object! haSrc)) (cause := testCause))
  let ctrlAndDurationActiveOk : Bool :=
    !gPcNext0.controlsPlayer me opp19 &&
    !gPcNext0.controlOnNextTakenTurn.isEmpty &&
    gPcNextOpp.controlsPlayer me opp19 &&
    !gPcNextAfter.controlsPlayer me opp19 &&
    gPcNextAfter.controlOnNextTakenTurn.isEmpty &&
    gPcNow0.controlsPlayer me opp19 &&
    !gPcNowEot.controlsPlayer me opp19 &&
    gHa1.hasActiveEffect addLandSpec &&
    !gHaPhased.hasActiveEffect addLandSpec &&
    gHaPhasedIn.hasActiveEffect addLandSpec
  mustHold "8d.ctrlAndDurationActiveOk" ctrlAndDurationActiveOk &&
  mustHold "8.replay" ([gGdAttackP2, gFlNoAtk, gSkZero, gSkBlk, gSkDmg, g2hMateCast, g2hOppCast, gPcNext0, gPcNextOpp, gPcNextAfter, gPcNow0, gPcNowEot, gHa1, gHaPhased, gHaPhasedIn].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part3G36

end Phase19EventAlignment

end Mtg.Engine.EventTests
