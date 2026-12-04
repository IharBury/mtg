import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase21EventAlignment

def opp21 : PlayerId := ⟨1⟩

private def mkThreePlayer21 (_seed : UInt64 := 0) : Game := miniThreePlayer

private def mkTwoHeadedGiant21 (_seed : UInt64 := 0) : Game := miniTwoHeadedGiant

-- 1. Concede `.restorePending` ordering after post-leave `checkSBA`, multi-teammate departure
--    pause chaining (`concedePlayersLoop`), and `flushUnlessPays` outer continuation preservation.
#guard
  let headWolf21 : CardDef := {
    bear with
    name := "Phase21 Head Wolf"
    staticAbilities := #[.exileOppDeathCreateWolf]
  }
  -- 1a. 3-player game: `⟨0⟩` is paused on `.scry ⟨0⟩ 1` while `⟨1⟩` concedes; `⟨1⟩` held temporary
  --     control of `⟨2⟩`'s lethal-damaged creature with `.finality` + `headWolf21` on `⟨0⟩`, so
  --     post-leave `checkSBA` pauses on `.chooseReplacement ⟨2⟩` BEFORE `.scry ⟨0⟩ 1` is restored!
  let g3p0 : Game :=
    let g := addPermanent (addPermanent mkThreePlayer21 headWolf21 ⟨0⟩ ⟨0⟩) bear ⟨2⟩ ⟨2⟩
    let victimId := (g.battlefield.filter (·.name == bear.name))[0]!.id
    let g := g.recordPutCounters victimId .finality 1 (some ⟨2⟩) (cause := some testCause)
    let g := setMarkedDamage g victimId 2
    let g := g.createEffect (.layered (.objects #[victimId]) (.control ⟨1⟩) .untilEndOfTurn) (cause := some testCause)
    g.change (.pending (.scry ⟨0⟩ 1))
  let victim3pId := (g3p0.battlefield.filter (·.name == bear.name))[0]!.id
  let fin3pId : ReplacementId := { kind := .finalityCounterExile, object := some victim3pId }
  let g3pConcede : Game := mustApply g3p0 ⟨1⟩ .concede
  let sbaPausedBeforeRestore : Bool :=
    match g3pConcede.pending with
    | .chooseReplacement p cs => p == ⟨2⟩ && cs.contains fin3pId
    | _ => false
  let g3pAfterSba : Game := mustApply g3pConcede ⟨2⟩ (.chooseReplacement fin3pId)
  let restoreAfterSbaOk : Bool :=
    sbaPausedBeforeRestore &&
    (g3pConcede.player ⟨1⟩).leftTheGame &&
    g3pAfterSba.pending == .scry ⟨0⟩ 1

  -- 1b. 2HG (`mkTwoHeadedGiant21`): Team A (`⟨0⟩, ⟨1⟩`) concedes -> both teammates leave;
  --     and in a 4-seat game with paired teammates (`⟨0⟩, ⟨1⟩`) vs `⟨2⟩` vs `⟨3⟩`, post-leave `checkSBA`
  --     pauses across BOTH returned lethal creatures before `.scry ⟨2⟩ 1` is restored!
  let g2hCon0 : Game := mkTwoHeadedGiant21
  let g2hCon1 : Game := mustApply g2hCon0 ⟨0⟩ .concede
  let teamBothLeftOk : Bool :=
    (g2hCon1.player ⟨0⟩).lost &&
    (g2hCon1.player ⟨1⟩).lost &&
    g2hCon1.over
  let g3pLoop0 : Game :=
    let cfg : StartConfig := {
      seats := #[
        { name := "P0", deck := testRedDeck, teammate := some ⟨1⟩ },
        { name := "P1", deck := testGreenDeck, teammate := some ⟨0⟩ },
        { name := "P2", deck := testRedDeck },
        { name := "P3", deck := testGreenDeck }
      ]
      format := .constructed
      seed := 222
      startingPlayer := some 0
    }
    let base :=
      match Start.start cfg with
      | .ok g => (keepOpeningHands g 30).advanceStep
      | .error e => panic! e
    let g := addPermanent (addPermanent (addPermanent base headWolf21 ⟨3⟩ ⟨3⟩) bear ⟨2⟩ ⟨2⟩) hero ⟨2⟩ ⟨2⟩
    let vA := (g.battlefield.filter (·.name == bear.name))[0]!.id
    let vB := (g.battlefield.filter (·.name == hero.name))[0]!.id
    let g := (g.recordPutCounters vA .finality 1 (some ⟨2⟩) (cause := some testCause)).recordPutCounters
      vB .finality 1 (some ⟨2⟩) (cause := some testCause)
    let g := setMarkedDamage (setMarkedDamage g vA 2) vB 2
    let g := (g.createEffect (.layered (.objects #[vA]) (.control ⟨0⟩) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.layered (.objects #[vB]) (.control ⟨1⟩) .untilEndOfTurn) (cause := some testCause)
    g.change (.pending (.scry ⟨2⟩ 1))
  let vLoopA := (g3pLoop0.battlefield.filter (·.name == bear.name))[0]!.id
  let vLoopB := (g3pLoop0.battlefield.filter (·.name == hero.name))[0]!.id
  let finLoopA : ReplacementId := { kind := .finalityCounterExile, object := some vLoopA }
  let finLoopB : ReplacementId := { kind := .finalityCounterExile, object := some vLoopB }
  let gLoop1 : Game := mustApply g3pLoop0 ⟨0⟩ .concede
  let gLoop2 : Game := mustApply gLoop1 ⟨2⟩ (.chooseReplacement finLoopA)
  let gLoop3 : Game := mustApply gLoop2 ⟨2⟩ (.chooseReplacement finLoopB)
  let multiDepartChainOk : Bool :=
    teamBothLeftOk &&
    (gLoop1.player ⟨0⟩).leftTheGame &&
    (gLoop1.player ⟨1⟩).leftTheGame &&
    (match gLoop1.pending with | .chooseReplacement p cs => p == ⟨2⟩ && cs.contains finLoopA | _ => false) &&
    (match gLoop2.pending with | .chooseReplacement p cs => p == ⟨2⟩ && cs.contains finLoopB | _ => false) &&
    gLoop3.pending == .scry ⟨2⟩ 1

  -- 1c. Resuming unified `.unlessPays` continuation preserves outer `pendingReplacement` (`PendingReplacement.restorePending`).
  let gFlush0 : Game :=
    (miniAfterDrawFrame.changes #[
      .bindStepOutcome ⟨999⟩ { succeeded := false },
      .pushTask (.work (.restorePending (.scry me 1))),
      .pushTask (.interp { ctx := { controller := me }, queue := #[], stack := #[.unlessPays me (Instruction.drawFixed 1)] })
    ])
  let handBeforeFlush := (gFlush0.player me).hand.size
  let gFlush1 : Game := gFlush0.drainPendingContinuations
  let flushPreservesContOk : Bool :=
    (gFlush1.player me).hand.size == handBeforeFlush + 1 &&
    gFlush1.pending == .scry me 1

  mustHold "1a.restoreAfterSbaOk" restoreAfterSbaOk &&
  mustHold "1b.multiDepartChainOk" multiDepartChainOk &&
  mustHold "1c.flushPreservesContOk" flushPreservesContOk &&
  mustHold "1.replay" ([g3pConcede, g3pAfterSba, g2hCon1, gLoop1, gLoop2, gLoop3, gFlush1].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 2. CR 702.26g indirectly phased-out attachment unattach & non-self phase-in, plus
--    CR 701.3a–b / 301.5c attachment legality and no-op re-attach timestamp preservation (CR 613.7e).
#guard
  let eqDef21 : CardDef := {
    name := "Phase21 Blade"
    types := #[.artifact]
    subtypes := #[.equipment]
    manaCost := ManaCost.ofColor .white
  }
  let proWhiteBear21 : CardDef := {
    bear with
    name := "Phase21 ProWhite Bear"
    keywords := #[.protection (.color (.literal .white))]
  }
  let relic21 : CardDef := { name := "Phase21 Noncreature Relic", types := #[.artifact] }
  let gPh0 : Game :=
    addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) eqDef21 me me) proWhiteBear21 me me) relic21 me me
  let hostId := (gPh0.battlefield.filter (·.name == bear.name))[0]!.id
  let eqId := (gPh0.battlefield.filter (·.name == "Phase21 Blade"))[0]!.id
  let proId := (gPh0.battlefield.filter (·.name == "Phase21 ProWhite Bear"))[0]!.id
  let relicId := (gPh0.battlefield.filter (·.name == "Phase21 Noncreature Relic"))[0]!.id
  -- 2a. Attach `eqId` to `hostId`; check no-op re-attach preserves `PermanentEvent.attached` count and timestamp!
  let gAtt1 : Game := gPh0.attachSourceTo (gPh0.object! eqId) (gPh0.object! hostId)
  let attCount1 := gAtt1.events.filter (fun e => match e.change with | .rules (.permanent (.attached ..)) => true | _ => false) |>.size
  let eqTs1 := gAtt1.objectEntryTimestamp (gAtt1.object! eqId)
  let gAttNoop : Game := gAtt1.attachSourceTo (gAtt1.object! eqId) (gAtt1.object! hostId)
  let attCount2 := gAttNoop.events.filter (fun e => match e.change with | .rules (.permanent (.attached ..)) => true | _ => false) |>.size
  -- Check `canAttachEquipmentTo` rejects noncreature, protection, self, and creature-Equipment (CR 301.5c):
  let gAnimEq : Game := gAtt1.createEffect (.additionalCreature eqId (untilEot := true)) (cause := some testCause)
  let attachLegalityOk : Bool :=
    attCount1 == 1 && attCount2 == 1 &&
    gAttNoop.objectEntryTimestamp (gAttNoop.object! eqId) == eqTs1 &&
    !gPh0.canAttachEquipmentTo (gPh0.object! eqId) (gPh0.object! relicId) &&
    !gPh0.canAttachEquipmentTo (gPh0.object! eqId) (gPh0.object! proId) &&
    !gAnimEq.canAttachEquipmentTo (gAnimEq.object! eqId) (gAnimEq.object! hostId)
  -- 2b. Phase out `oppHostId` (with `eqId` attached) -> `eqId` phases out indirectly (`phasedWith == some oppHostId`).
  --     `phaseInControlled me` does NOT phase `eqId` in while `oppHostId` is still phased out on `.battlefield` (CR 702.26g);
  --     once `oppHostId` leaves `.battlefield` (exiled), `eqId` unattaches (`attachedTo == none`), stays phased out
  --     immediately (`gHostExiled`), and phases in directly on `phaseInControlled me` (CR 702.26h)!
  let gPhOpp0 : Game := addPermanent gAtt1 bear opp21 opp21
  let oppHostId := (gPhOpp0.battlefield.filter (fun o => o.name == bear.name && o.controller == some opp21))[0]!.id
  let gAttOpp : Game := gPhOpp0.attachSourceTo (gPhOpp0.object! eqId) (gPhOpp0.object! oppHostId)
  let gPhased : Game := gAttOpp.phaseOut (gAttOpp.object! oppHostId) (cause := some testCause)
  let gTrySelfIn : Game := gPhased.phaseInControlled me
  let (gHostExiled, _) := gPhased.move oppHostId .exile none (cause := some testCause)
  let gEqAfterIn : Game := gHostExiled.phaseInControlled me
  let indirectPhaseOk : Bool :=
    (gPhased.object! eqId).status.phasedOut &&
    (gPhased.object! eqId).status.phasedWith == some oppHostId &&
    (gTrySelfIn.object! eqId).status.phasedOut &&
    (gHostExiled.object! eqId).attachedTo == none &&
    (gHostExiled.object! eqId).status.phasedOut &&
    !(gEqAfterIn.object! eqId).status.phasedOut &&
    (gEqAfterIn.object! eqId).status.phasedWith.isNone &&
    (gEqAfterIn.object! eqId).attachedTo == none

  mustHold "2a.attachLegalityOk" attachLegalityOk &&
  mustHold "2b.indirectPhaseOk" indirectPhaseOk &&
  mustHold "2.replay" ([gAtt1, gAttNoop, gAnimEq, gAttOpp, gPhased, gTrySelfIn, gHostExiled, gEqAfterIn].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 3. CR 608.2b target revalidation (`.venserPerm`, `applyDestroy` `.forAmass`, `applyExile` `.copyAndHost`),
--    `.eaglesBirds` departed-player guard, and deferred post-replacement logs (`putCountersDeferredLog`).
#guard
  -- 3a. Target revalidation: `opp21`'s creature targeted by `.venserPerm` and `.forAmass` gains hexproof before resolution -> fizzles!
  let gVal0 : Game := addPermanent miniAfterDraw bear opp21 opp21
  let oppBearId := (gVal0.battlefield.filter (·.name == bear.name))[0]!.id
  let gHex : Game := gVal0.createEffect (.keywordsUntilEot oppBearId #[Keyword.hexproof]) (cause := some testCause)
  let gVenserFizzle : Game := gHex.applyAbilityEffect me venserFerventForger.triggeredAbilities[0]!.modeEffects[1]! #[Target.permanent oppBearId]
  let gAmassFizzle : Game := gHex.applyUnified me {
    targets := .creature
    body := .bind ⟨0⟩ (Instruction.destroy (.target 0))
      (Instruction.ifThen (.stepSucceeded ⟨0⟩) (Instruction.amassFixed 1 .orc))
  } #[Target.permanent oppBearId]
  let targetRevalOk : Bool :=
    (gVenserFizzle.permanentsOf me).isEmpty &&
    (gAmassFizzle.object! oppBearId).isOnBattlefield &&
    (gAmassFizzle.permanentsOf me).isEmpty
  -- 3b. `.eaglesBirds` in 3-player where `⟨2⟩` has left the game does NOT create tokens for departed `⟨2⟩`!
  let gEagles0 : Game := mustApply mkThreePlayer21 ⟨2⟩ .concede
  let eagles2Kind : DelayedTriggerKind := .atNextStep .upkeep { body := Instruction.createTokensFixed .birdSoldier 2 }
  let gEaglesLive : Game := gEagles0.resolveDelayedTrigger ⟨0⟩ eagles2Kind testCause
  let gEaglesDeparted : Game := gEaglesLive.resolveDelayedTrigger ⟨2⟩ eagles2Kind testCause
  let eaglesDepartedGuardOk : Bool :=
    (gEaglesDeparted.permanentsOf ⟨0⟩).size == 2 &&
    (gEaglesDeparted.permanentsOf ⟨2⟩).isEmpty
  -- 3c. `putCountersDeferredLog` logs modified post-replacement count (1 -> 2 under `modifyCountersPut`).
  let gLog0 : Game := addPermanent miniAfterDraw bear me me
  let lbId := (gLog0.battlefield.filter (·.name == bear.name))[0]!.id
  let idDblCtr : ReplacementId := { kind := .multiplyCountersPut, object := some lbId }
  let gLog1 : Game := gLog0.createEffect (.replacement {
    id := idDblCtr, source := some lbId, controller := some me,
    affectedPlayer := me, kind := .modifyCountersPut (some lbId) (some .hone) (add := 0) (mult := 2)
  }) (cause := some testCause)
  let gLog2 : Game := gLog1.putCountersDeferredLog lbId .hone 1 (some me) .getsCount (cause := some testCause)
  let deferredLogOk : Bool :=
    (gLog2.object! lbId).status.hone == 2 &&
    gLog2.log.any (·.contains "gets 2 hone counter(s)") &&
    !gLog2.log.any (·.contains "gets 1 hone counter(s)")

  mustHold "3a.targetRevalOk" targetRevalOk &&
  mustHold "3b.eaglesDepartedGuardOk" eaglesDepartedGuardOk &&
  mustHold "3c.deferredLogOk" deferredLogOk &&
  mustHold "3.replay" ([gHex, gVenserFizzle, gAmassFizzle, gEagles0, gEaglesLive, gEaglesDeparted, gLog2].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

-- 4. CR 101.2 `cantCastSpellsThisTurn`, flash/`canCast` parity (`ignoreTiming`, `castOnlyIfGraveyardAtLeast`),
--    CR 601.2b,f,h caster-identity Thalia & `announceAdditionalCost` reduction order, *Countersculpt* behold
--    deferred to 601.2h, Morph / Impending `applyKickerToProposed` (no Thalia tax, `anyMana`), and CR 602.2b / 734.1 non-cancellation.
namespace Part4G4

-- 4a. CR 101.2 `cantCastSpellsThisTurn` blocks `canCast`, `castSpell`, `castFreeCopy`, and `castExiledAsAbilityResolves`.
private def freeShock21 : CardDef := { shock with name := "Phase21 Free Shock", manaCost := ManaCost.empty }

private def gSilence0 : Game :=
  let g := insertObject (insertObject miniAfterDraw freeShock21 me (.hand me)) freeShock21 me .exile
  g.createEffect (.playerRule me .cantCastSpells .untilEndOfTurn) (cause := some testCause)

-- 4b. `canCast` parity: `PlayPermission.ignoreTiming` allows sorcery on opponent's turn; `castOnlyIfGraveyardAtLeast` excludes self in graveyard!
private def sorc21 : CardDef := { name := "Phase21 Sorcery", manaCost := ManaCost.empty, types := #[.sorcery], spellAbility := some { effect := Effect.draw 1 }}

private def gyThresholdSorc21 : CardDef := {
  sorc21 with
  name := "Phase21 Threshold Sorc"
  staticAbilities := #[.castOnlyIfGraveyardAtLeast 2]
}

private def gOppTurn0 : Game :=
  let g := ((miniAfterDraw.record (GameEvent.turnBegan (miniAfterDraw.turnNumber + 1) opp21)).record
    (GameEvent.stepBegan (miniAfterDraw.turnNumber + 1) .precombatMain opp21)).change (.priority me)
  let g := insertObject g sorc21 me .exile
  let exId := (g.objects.filter (fun o => o.name == "Phase21 Sorcery" && o.zone == .exile))[0]!.id
  g.createEffect (.playPermission exId { player := me, withoutManaCost := true, ignoreTiming := true }
    (d := .untilEndOfTurn)) (cause := some testCause)

private def gGyThresh0 : Game :=
  let g := insertObject (insertObject miniAfterDraw gyThresholdSorc21 me (.graveyard me)) bear me (.graveyard me)
  let gyId := (g.objects.filter (·.name == "Phase21 Threshold Sorc"))[0]!.id
  g.createEffect (.playPermission gyId { player := me, withoutManaCost := true } (d := .untilEndOfTurn))
    (cause := some testCause)

-- 4c. Non-owner caster Thalia tax, `announceAdditionalCost` reduction order, and *Countersculpt* behold deferred to 601.2h!
private def thalia21 : CardDef := { bear with name := "Phase21 Thalia", staticAbilities := #[.opponentsNoncreatureSpellsCostMore] }

private def bilbo21 : CardDef := { bear with name := "Phase21 Bilbo", staticAbilities := #[.costReductionNotFromHand 1] }

private def beholdInst21 : CardDef := {
  name := "Phase21 Behold Instant"
  manaCost := { symbols := #[.colored .blue, .colored .blue] }
  types := #[.instant]
  spellAbility := some { additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.beholdOrPayGeneric .jace 1)] }
}

private def jaceCard21 : CardDef := {
  name := "Phase21 Hand Jace"
  types := #[.planeswalker]
  subtypes := #[.jace]
  loyalty := some 3
}

-- Non-owner caster Thalia: `opp21`'s exiled 0-cost noncreature spell cast by `me` under Thalia costs `{1}`!
private def gThaliaEx0 : Game :=
  let g := addPermanent (insertObject miniAfterDraw sorc21 opp21 .exile) thalia21 opp21 opp21
  let exId := (g.objects.filter (fun o => o.name == "Phase21 Sorcery" && o.zone == .exile))[0]!.id
  g.createEffect (.playPermission exId { player := me, withoutManaCost := true } (d := .untilEndOfTurn))
    (cause := some testCause)

private def oppExSorcId := (gThaliaEx0.objects.filter (fun o => o.name == "Phase21 Sorcery" && o.zone == .exile))[0]!.id

private def gThaliaProp : Game := mustApply gThaliaEx0 me (.cast oppExSorcId)

-- `announceAdditionalCost true` from exile with `costReductionNotFromHand := 1`: `{U}{U} + {1} - {1} == {U}{U}`!
private def gBeholdEx0 : Game :=
  let g := addPermanent (insertObject (insertObject miniAfterDraw beholdInst21 me .exile) jaceCard21 me (.hand me)) bilbo21 me me
  let exId := (g.objects.filter (fun o => o.name == "Phase21 Behold Instant" && o.zone == .exile))[0]!.id
  (g.createEffect (.playPermission exId { player := me } (d := .untilEndOfTurn))
    (cause := some testCause)).addMana me (.colored .blue) 2

private def exBehId := (gBeholdEx0.objects.filter (fun o => o.name == "Phase21 Behold Instant" && o.zone == .exile))[0]!.id

private def jaceHandId := (gBeholdEx0.objects.filter (·.name == "Phase21 Hand Jace"))[0]!.id

private def gBehPayGen : Game := mustApply (mustApply gBeholdEx0 me (.cast exBehId)) me (.chooseAdditionalCost true)

-- Choosing behold (`chooseAdditionalCost false`) does NOT reveal at 601.2b; reveals at 601.2h (`pay`), and reverses if Jace leaves hand before `pay`!
private def gBehChoose : Game := mustApply (mustApply gBeholdEx0 me (.cast exBehId)) me (.chooseAdditionalCost false)

private def gBehPaid : Game := mustApply gBehChoose me .pay

private def _h31 := gBehChoose.move jaceHandId .exile none (cause := some testCause)
private def gBehLostJace := _h31.1

private def gBehReversed : Game := mustApply gBehLostJace me .pay

-- 4d. Morph face-down cast under Thalia costs `{3}` (not `{4}`), and colored Impending under `PlayPermission.anyMana` becomes generic `{2}`!
private def morphNoncrDef21 : CardDef := {
  name := "Phase21 Morph Enchantment"
  manaCost := { symbols := #[.colored .blue] }
  types := #[.enchantment]
  keywords := #[.morph (CostSpec.ofGeneric 2)]
}

private def impColoredDef21 : CardDef := {
  bear with
  name := "Phase21 Colored Impending"
  keywords := #[.impending 2 (CostSpec.ofMana { symbols := #[.colored .blue, .colored .blue] })]
}

private def gMorphThalia0 : Game :=
  let g := addPermanent (insertObject (insertObject miniAfterDraw morphNoncrDef21 me .exile) impColoredDef21 me .exile) thalia21 opp21 opp21
  let exM := (g.objects.filter (fun o => o.name == "Phase21 Morph Enchantment" && o.zone == .exile))[0]!.id
  let exI := (g.objects.filter (fun o => o.name == "Phase21 Colored Impending" && o.zone == .exile))[0]!.id
  (g.createEffect (.playPermission exM { player := me, anyMana := true } (d := .untilEndOfTurn))
    (cause := some testCause)).createEffect (.playPermission exI { player := me, anyMana := true } (d := .untilEndOfTurn))
    (cause := some testCause)

private def exMorphId := (gMorphThalia0.objects.filter (fun o => o.name == "Phase21 Morph Enchantment" && o.zone == .exile))[0]!.id

private def exImpAnyId := (gMorphThalia0.objects.filter (fun o => o.name == "Phase21 Colored Impending" && o.zone == .exile))[0]!.id

private def gMorphProp : Game := mustApply (mustApply gMorphThalia0 me (.cast exMorphId)) me (.announceAlternativeCast true)

private def gImpAnyProp : Game := mustApply (mustApply gMorphThalia0 me (.cast exImpAnyId)) me (.announceAlternativeCast true)

-- 4e. CR 602.2b / 734.1 partial-payment non-cancellation: once `{1}` mana is paid on `{1}, Sacrifice another creature:`, `.decline` is blocked while a creature exists!
private def sacAbDef21 : CardDef := {
  name := "Phase21 Altar"
  types := #[.artifact]
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1), .sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .hasType .creature]))]
    effect := Effect.draw 1
  }]
}

private def gSacAb0 : Game := (addPermanent (addPermanent miniAfterDraw sacAbDef21 me me) bear me me).addMana me .colorless 1

private def altarId := (gSacAb0.battlefield.filter (·.name == "Phase21 Altar"))[0]!.id

private def sacBearId := (gSacAb0.battlefield.filter (·.name == bear.name))[0]!.id

private def gSacAbPaidMana : Game := mustApply (mustApply gSacAb0 me (.activate altarId 0)) me .pay

private def _h48 := gSacAbPaidMana.move sacBearId .exile none (cause := some testCause)
private def gSacAbNoCreature := _h48.1

private def gSacAbRev : Game := mustApply gSacAbNoCreature me .decline

#guard
  let hShock := (gSilence0.player me).hand.back!
  let exShock := (gSilence0.objects.filter (fun o => o.name == "Phase21 Free Shock" && o.zone == .exile))[0]!.id
  let gSilenceEx : Game := gSilence0.change (.pending (.resolutionChoice me (.castDuringResolution {
    eligible := #[exShock]
    withoutPaying := false
    acceptSingle := true
    defaultTryCast := false
    agentTryCast := true
    filter := .fromExileNonland
  })))
  let gSilenceCopy : Game := gSilence0.change (.pending (.resolutionChoice me (.castDuringResolution (.freeCopies #[exShock] 1 1))))
  let silenceBlocksAllOk : Bool :=
    !gSilence0.canCast me (gSilence0.object! hShock) &&
    !(gSilence0.castSpell me hShock).isOk &&
    !(gSilenceEx.apply me (.cast exShock)).isOk &&
    !(gSilenceCopy.apply me (.cast exShock)).isOk
  let exSorcId := (gOppTurn0.objects.filter (fun o => o.name == "Phase21 Sorcery" && o.zone == .exile))[0]!.id
  let gyThreshId := (gGyThresh0.objects.filter (·.name == "Phase21 Threshold Sorc"))[0]!.id
  let canCastParityOk : Bool :=
    gOppTurn0.canCast me (gOppTurn0.object! exSorcId) &&
    !gGyThresh0.canCast me (gGyThresh0.object! gyThreshId) &&
    !(gGyThresh0.castSpell me gyThreshId).isOk
  mustHold "4a.silenceBlocksAllOk" silenceBlocksAllOk &&
  mustHold "4b.canCastParityOk" canCastParityOk

#guard
  let thaliaNonOwnerTaxOk : Bool := gThaliaProp.proposedSpell.map (·.cost) == some (ManaCost.ofGeneric 1)
  let addCostReducedOk : Bool :=
    gBehPayGen.proposedSpell.map (·.cost) == some ({ symbols := #[.colored .blue, .colored .blue] } : ManaCost)
  let notRevealedAt6012b : Bool :=
    !gBehChoose.events.any (fun e => match e.change with | .rules (.player (.revealed ..)) => true | _ => false)
  let revealedAt6012h : Bool :=
    gBehPaid.events.any (fun e => match e.change with | .rules (.player (.revealed p ids)) => p == me && ids == #[jaceHandId] | _ => false)
  let beholdTimingOk : Bool :=
    thaliaNonOwnerTaxOk && addCostReducedOk && notRevealedAt6012b && revealedAt6012h &&
    gBehReversed.stack.isEmpty && gBehReversed.proposedSpell.isNone
  let morphCostOk : Bool :=
    gMorphProp.proposedSpell.map (·.cost) == some (ManaCost.ofGeneric 3) &&
    gImpAnyProp.proposedSpell.map (·.cost) == some (ManaCost.ofGeneric 2)
  mustHold "4c.beholdTimingOk" beholdTimingOk &&
  mustHold "4d.morphCostOk" morphCostOk

#guard
  let declineBlockedAfterMana : Bool := !(gSacAbPaidMana.apply me .decline).isOk
  let partialPaymentNonCancelOk : Bool :=
    declineBlockedAfterMana &&
    gSacAbRev.stack.isEmpty &&
    gSacAbRev.proposedSpell.isNone &&
    (gSacAbRev.player me).manaPool.total == 1
  mustHold "4e.partialPaymentNonCancelOk" partialPaymentNonCancelOk

#guard
  mustHold "4.replay" ([gSilence0, gOppTurn0, gGyThresh0, gThaliaProp, gBehPayGen, gBehPaid, gBehReversed, gMorphProp, gImpAnyProp, gSacAbPaidMana, gSacAbRev].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G4

-- 5. Modal teamwork `altCountIf?` gating, CR 110.1 / 115.1c / 115.10a `.youTargetSomething`
--    player/permanent filter, CR 707.10 vs CR 707.12 copy cast semantics, and Impending / face-down Morph stack copies.
namespace Part4G5

-- 5a. Modal teamwork `altCountIf?`: only chooses both modes when ALL modes have legal targets!
private def twModalDef21 : CardDef := {
  name := "Phase21 Teamwork Command"
  manaCost := ManaCost.empty
  types := #[.sorcery]
  keywords := #[.teamwork 2]
  spellAbility := some { effect := {
    body := .chooseModes {
      modes := #[
        Effect.canonicalDestroy .creature,
        Effect.canonicalDestroy .artifact
      ]
      minModes := .const 1
      maxModes := .const 1
      altCountIf? := some (.castPred (.teamworkPaid .this), .const 2, .const 2)
    }
  } }
}

private def relicTw21 : CardDef := { name := "Phase21 Target Artifact", types := #[.artifact] }

private def gTwOne0 : Game := insertObject (addPermanent miniAfterDraw bear me me) twModalDef21 me (.hand me)

private def twBearId := (gTwOne0.battlefield.filter (·.name == bear.name))[0]!.id

private def twCard1 := (gTwOne0.player me).hand.back!

private def gTwOne1 : Game :=
  mustApply (mustApply (mustApply (mustApply gTwOne0 me (.cast twCard1)) me (.chooseMode 0)) me (.announceTeamwork true)) me (.choosePermanents #[twBearId])

private def gTwBoth0 : Game := addPermanent gTwOne0 relicTw21 opp21 opp21

private def gTwBoth1 : Game :=
  mustApply (mustApply (mustApply (mustApply gTwBoth0 me (.cast twCard1)) me (.chooseMode 0)) me (.announceTeamwork true)) me (.choosePermanents #[twBearId])

-- 5b. CR 110.1 / 115.1c / 115.10a `.youTargetSomething` fires on `.player` / `.permanent`, NOT `.card` (graveyard or stack)!
private def youTargetTrig21 : TriggeredAbility := TriggeredAbility.watchYouTargetDrawOnce

private def watcher21 : CardDef := {
  name := "Phase21 Target Watcher"
  types := #[.enchantment]
  triggeredAbilities := #[youTargetTrig21]
}

private def targeterArt21 : CardDef := {
  name := "Phase21 Targeter"
  types := #[.artifact]
  activatedAbilities := #[
    { cost := CostSpec.empty, effect := Effect.returnCreatureFromGyThenAmass 0 },
    { cost := CostSpec.empty, effect := Effect.counterSpell },
    { cost := CostSpec.empty, effect := shock.spellEffect.get! }
  ]
}

private def dummySorc21 : CardDef := {
  name := "Phase21 Stack Dummy"
  manaCost := ManaCost.empty
  types := #[.sorcery]
  spellAbility := some { effect := Effect.draw 1 }
}

private def gYtBase : Game :=
  insertObject (insertObject (addPermanent (addPermanent (addPermanent miniAfterDraw watcher21 me me) targeterArt21 me me) bear opp21 opp21) bear me (.graveyard me)) dummySorc21 me (.hand me)

private def targeterId := (gYtBase.battlefield.filter (·.name == "Phase21 Targeter"))[0]!.id

private def gyBearId := (gYtBase.objects.filter (fun o => o.name == bear.name && o.zone == .graveyard me))[0]!.id

private def dummySpId := (gYtBase.objects.filter (fun o => o.name == "Phase21 Stack Dummy" && o.zone == .hand me))[0]!.id

private def gYtWithSpell : Game := mustApply gYtBase me (.cast dummySpId)

private def stackSpellTargetId := gYtWithSpell.stack[0]!.objectId

private def gYtGy : Game := mustApply (mustApply gYtWithSpell me (.activate targeterId 0)) me (.target (.card gyBearId))

private def gYtStack : Game := mustApply (mustApply gYtGy me (.activate targeterId 1)) me (.target (.card stackSpellTargetId))

private def gYtPing : Game := mustApply (mustApply gYtStack me (.activate targeterId 2)) me (.target (.player opp21))

#guard
  let teamworkModalOk : Bool :=
    gTwOne1.chosenModesOf (gTwOne1.object! gTwOne1.proposedSpell.get!.spellId) == #[0] &&
    gTwBoth1.chosenModesOf (gTwBoth1.object! gTwBoth1.proposedSpell.get!.spellId) == #[0, 1]
  let gyDidNotTrigger : Bool := gYtGy.stack.size == 2
  let stackSpellDidNotTrigger : Bool := gYtStack.stack.size == 3
  let playerDidTrigger : Bool := gYtPing.stack.size == 5
  let youTargetCheckOk : Bool := gyDidNotTrigger && stackSpellDidNotTrigger && playerDidTrigger
  mustHold "5a.teamworkModalOk" teamworkModalOk &&
  mustHold "5b.youTargetCheckOk" youTargetCheckOk

#guard
  -- 5c. CR 707.10 stack copies (`wasCast == false`, Impending & face-down Morph stack copies) vs CR 707.12 `createPreparedCopy` (`isCopy == true`, cast)!
  let impCopyDef21 : CardDef := { bear with name := "Phase21 Impending Copy", keywords := #[.impending 2 CostSpec.empty] }
  let gImp0 : Game := insertObject miniAfterDraw impCopyDef21 me (.hand me)
  let impCardId := (gImp0.player me).hand.back!
  let gImpStack : Game := mustApply (mustApply gImp0 me (.cast impCardId)) me (.announceAlternativeCast true)
  let origImpStackId := gImpStack.stack.back!.objectId
  let gImpCopied : Game := (gImpStack.copyStackSpellWithId (gImpStack.object! origImpStackId) me).1
  let copyImpStackId := gImpCopied.stack.back!.objectId
  let gImpCopyRes : Game := gImpCopied.resolveTop
  let copyImpPerm := (gImpCopyRes.battlefield.filter (·.name == "Phase21 Impending Copy"))[0]!
  let morphCopyDef21 : CardDef := { bear with name := "Phase21 Morph Copy", power := some (.fixed 5), toughness := some (.fixed 5), keywords := #[.morph (CostSpec.ofGeneric 2)] }
  let gMph0 : Game := (insertObject miniAfterDraw morphCopyDef21 me (.hand me)).addMana me .colorless 3
  let mphCardId := (gMph0.player me).hand.back!
  let gMphStack : Game := mustApply (mustApply (mustApply gMph0 me (.cast mphCardId)) me (.announceAlternativeCast true)) me .pay
  let gMphCopied : Game := (gMphStack.copyStackSpellWithId (gMphStack.object! gMphStack.stack.back!.objectId) me).1
  let mphCopyStackObj := gMphCopied.object! gMphCopied.stack.back!.objectId
  let gMphCopyRes : Game := gMphCopied.resolveTop
  let mphCopyPerm := (gMphCopyRes.battlefield.filter (·.printed.isToken))[0]!
  -- CR 707.12 `createPreparedCopy`: `isCopy == true` in `.exile`, survives SBA while prepared (ruling 736),
  -- casting emits `CastEvent.announced`, and copy ceases to exist after resolving!
  let prepFace21 : SubFace := { kind := .prepare, name := "Phase21 Prepared Bolt", manaCost := ManaCost.empty, types := #[.instant], spellAbility := some { effect := Effect.draw 1 } }
  let prepHostDef21 : CardDef := { bear with name := "Phase21 Prepared Host", subFaces := #[prepFace21] }
  let gPrep0 : Game := addPermanent miniAfterDraw prepHostDef21 me me
  let prepHost := (gPrep0.battlefield.filter (·.name == "Phase21 Prepared Host"))[0]!
  let gPrep1 : Game := gPrep0.becomePrepared prepHost (cause := some testCause)
  let prepCopyObj := (gPrep1.objects.filter (fun o => o.name == "Phase21 Prepared Bolt" && o.zone == .exile))[0]!
  let gPrepSba : Game := gPrep1.checkSBA
  let gPrepCast : Game := (mustApply gPrep1 me (.cast prepCopyObj.id)).resolveTop
  let copySemanticsOk : Bool :=
    !gImpCopied.wasCast copyImpStackId &&
    copyImpPerm.printed.isToken &&
    copyImpPerm.status.time == 2 &&
    !gImpCopyRes.isCreature copyImpPerm &&
    mphCopyStackObj.status.faceDown &&
    mphCopyPerm.printed.isToken &&
    mphCopyPerm.status.faceDown &&
    gMphCopyRes.name mphCopyPerm == "" &&
    gMphCopyRes.power mphCopyPerm == 2 &&
    gMphCopyRes.toughness mphCopyPerm == 2 &&
    prepCopyObj.isCopy &&
    (gPrepSba.objects.filter (fun o => o.name == "Phase21 Prepared Bolt" && o.zone == .exile)).size == 1 &&
    !(gPrepCast.player me).graveyard.any (fun id => (gPrepCast.object! id).name == "Phase21 Prepared Bolt") &&
    gPrepCast.events.any (fun e => match e.change with | .rules (.cast (.spellCast ..)) => true | _ => false)
  mustHold "5c.copySemanticsOk" copySemanticsOk &&
  mustHold "5.replay" ([gTwOne1, gTwBoth1, gYtGy, gYtStack, gYtPing, gImpCopied, gImpCopyRes, gMphCopied, gMphCopyRes, gPrep1, gPrepCast].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G5

-- 6. Two-Headed Giant CR 810.8d 15-poison team SBA, CR 805.10d–e / 810.7 shared team blocking &
--    `legalBlockerCount`, CR 500.4 / 514.2 / 724.1 / 805.4 / 810.2 mid-shared-turn `playerControl` &
--    `.untilNextTurnOf` expiry & 2HG opponent filters, and simultaneous `withBatch` invariants.
namespace Part4G6

-- 6a. CR 810.8d: 10 + 4 = 14 poison survives in 2HG, whereas 10 + 5 = 15 loses!
private def gPsn14 : Game :=
  ((mkTwoHeadedGiant21.record
    (GameEvent.poisoned mkTwoHeadedGiant21.turnNumber ⟨0⟩ 10 (cause := testCause))).record
    (GameEvent.poisoned mkTwoHeadedGiant21.turnNumber ⟨1⟩ 4 (cause := testCause))).checkSBA

private def gPsn15 : Game :=
  (gPsn14.record
    (GameEvent.poisoned gPsn14.turnNumber ⟨1⟩ 1 (cause := testCause))).checkSBA

-- 6b. CR 805.10d–e / 810.7: menace attacker blocked jointly by `⟨2⟩`'s creature + teammate `⟨3⟩`'s creature!
private def menaceAtk21 : CardDef := { bear with name := "Phase21 Menace", keywords := #[Keyword.menace, Keyword.haste] }

private def gBlk2h0 : Game :=
  let g := addPermanent (addPermanent (addPermanent mkTwoHeadedGiant21 bear ⟨2⟩ ⟨2⟩) hero ⟨3⟩ ⟨3⟩) menaceAtk21 ⟨0⟩ ⟨0⟩
  g.beginStep .declareAttackers

private def mAtkId := (gBlk2h0.battlefield.filter (·.name == "Phase21 Menace"))[0]!.id

private def b2Id := (gBlk2h0.battlefield.filter (·.name == bear.name))[0]!.id

private def b3Id := (gBlk2h0.battlefield.filter (·.name == hero.name))[0]!.id

private def gBlk2hAtk : Game := mustApply gBlk2h0 ⟨0⟩ (.declareAttackers #[mAtkId] (some ⟨2⟩) #[] #[])

private def gBlk2hStep : Game := gBlk2hAtk.advanceStep

private def blkChooser := gBlk2hStep.currentBlockersPlayer

private def gBlk2hJoint : Game := mustApply gBlk2hStep blkChooser (.declareBlockers #[(b2Id, mAtkId), (b3Id, mAtkId)])

-- 6c. Mid-shared-turn `playerControl` (`onNextTurn := true`) & `.untilNextTurnOf` wait for the NEXT shared turn,
--     and `costReductionEqualOppArtifacts` ignores teammate artifacts in 2HG!
private def oppArtSpell21 : CardDef := {
  name := "Phase21 Opp Art Spell"
  manaCost := ManaCost.ofGeneric 3
  types := #[.sorcery]
  staticAbilities := #[.costReductionEqualOppArtifacts]
}

private def art21 : CardDef := { name := "Phase21 Art", types := #[.artifact] }

private def g2hArt0 : Game :=
  insertObject (addPermanent (addPermanent (addPermanent mkTwoHeadedGiant21 art21 ⟨1⟩ ⟨1⟩) art21 ⟨1⟩ ⟨1⟩) art21 ⟨2⟩ ⟨2⟩) oppArtSpell21 ⟨0⟩ (.hand ⟨0⟩)

-- Start on Team B seat 1 (`⟨2⟩`, two seat advances from `⟨0⟩` -> `⟨1⟩` -> `⟨2⟩`), then grant `⟨0⟩` `playerControl ⟨0⟩ ⟨2⟩ true` and `.untilNextTurnOf ⟨2⟩`:
private def gMidTeamB1 : Game :=
  let g := mkTwoHeadedGiant21.startNextTurnAndBegin.startNextTurnAndBegin -- activePlayer == ⟨2⟩ (seat 1 of Team B's shared turn)
  let g := g.withResolvingContext none ⟨0⟩ fun g => g.setPlayerControl ⟨0⟩ ⟨2⟩ (onNextTurn := true)
  g.createEffect (.playerRule ⟨0⟩ (.additionalLands 1) (.untilNextTurnOf ⟨2⟩)) (cause := some testCause)

private def gMidTeamB2 : Game := gMidTeamB1.startNextTurnAndBegin -- activePlayer == ⟨3⟩ (seat 2 of SAME shared turn!)

private def gNextTeamA1 : Game := gMidTeamB2.startNextTurnAndBegin -- ⟨0⟩

private def gNextTeamA2 : Game := gNextTeamA1.startNextTurnAndBegin -- ⟨1⟩

private def gNextTeamB1 : Game := gNextTeamA2.startNextTurnAndBegin -- NEXT shared turn of Team B (`⟨2⟩`)!

private def gNextTeamB2 : Game := gNextTeamB1.startNextTurnAndBegin -- seat 2 (`⟨3⟩`) of Team B's NEXT shared turn!

private def gAfterNextTeamB : Game := gNextTeamB2.startNextTurnAndBegin -- back to `⟨0⟩` -> expires!

#guard
  let poison2hgOk : Bool :=
    !gPsn14.over &&
    !(gPsn14.player ⟨0⟩).lost &&
    gPsn15.over &&
    (gPsn15.player ⟨0⟩).lost &&
    (gPsn15.player ⟨1⟩).lost
  let singleBlkRejected : Bool := !(gBlk2hStep.declareBlockers blkChooser #[(b2Id, mAtkId)]).isOk
  let sharedBlockingOk : Bool :=
    gBlk2hStep.legalBlockerCount (gBlk2hStep.object! mAtkId) 2 &&
    !gBlk2hStep.legalBlockerCount (gBlk2hStep.object! mAtkId) 1 &&
    singleBlkRejected &&
    (gBlk2hJoint.object! mAtkId).status.blocked &&
    (gBlk2hJoint.blockersOf mAtkId).size == 2
  let artSpellObj := g2hArt0.object! (g2hArt0.player ⟨0⟩).hand.back!
  -- Teammate `⟨1⟩` has 2 artifacts (ignored!), opponent `⟨2⟩` has 1 artifact -> `{3}` reduced by 1 = `{2}`!
  let oppArtFilterOk : Bool := g2hArt0.playManaCost artSpellObj oppArtSpell21 == ManaCost.ofGeneric 2
  let midSharedTurnOk : Bool :=
    oppArtFilterOk &&
    gMidTeamB1.activePlayer == ⟨2⟩ &&
    !gMidTeamB1.controlsPlayer ⟨0⟩ ⟨2⟩ &&
    gMidTeamB1.additionalLandsThisTurn ⟨0⟩ == 1 &&
    gMidTeamB2.activePlayer == ⟨3⟩ &&
    !gMidTeamB2.controlsPlayer ⟨0⟩ ⟨2⟩ &&
    !gMidTeamB2.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    gMidTeamB2.additionalLandsThisTurn ⟨0⟩ == 1 &&
    gNextTeamB1.activePlayer == ⟨2⟩ &&
    gNextTeamB1.controlsPlayer ⟨0⟩ ⟨2⟩ &&
    gNextTeamB1.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    gNextTeamB1.additionalLandsThisTurn ⟨0⟩ == 0 &&
    gNextTeamB2.activePlayer == ⟨3⟩ &&
    gNextTeamB2.controlsPlayer ⟨0⟩ ⟨2⟩ &&
    gNextTeamB2.controlsPlayer ⟨0⟩ ⟨3⟩ &&
    !gAfterNextTeamB.controlsPlayer ⟨0⟩ ⟨2⟩
  mustHold "6a.poison2hgOk" poison2hgOk &&
  mustHold "6b.sharedBlockingOk" sharedBlockingOk &&
  mustHold "6c.midSharedTurnOk" midSharedTurnOk

#guard
  -- 6d. Simultaneous `withBatch`: `emptyManaPools`, `setRingBearer`, and two-batch `finishFrcRestBottom` (`applyDackOnHits`)!
  let gPool0 : Game := (miniAfterDraw.addMana me (.colored .red) 1).addMana opp21 (.colored .green) 1
  let prePoolIdx := gPool0.events.size
  let gPool1 : Game := gPool0.emptyManaPools
  let poolBatches := (gPool1.events.extract prePoolIdx gPool1.events.size).filterMap fun e =>
    match e.change with | .rules (.player (.manaEmptied ..)) => some e.batch | _ => none
  let gRb0 : Game := addPermanent (addPermanent miniAfterDraw bear me me) hero me me
  let rb1 := (gRb0.battlefield.filter (·.name == bear.name))[0]!.id
  let rb2 := (gRb0.battlefield.filter (·.name == hero.name))[0]!.id
  let gRb1 : Game := gRb0.setRingBearer me (some rb1) (cause := some testCause)
  let preRbIdx := gRb1.events.size
  let gRb2 : Game := gRb1.setRingBearer me (some rb2) (cause := some testCause)
  let rbBatches := (gRb2.events.extract preRbIdx gRb2.events.size).filterMap fun e =>
    match e.change with | .rules (.permanent (.designation _ .ringBearer _)) => some e.batch | _ => none
  let gDack0 : Game := addPermanent (addPermanent mkThreePlayer21 bear ⟨0⟩ ⟨0⟩) hero ⟨0⟩ ⟨0⟩
  let dHit1 := (gDack0.battlefield.filter (·.name == bear.name))[0]!.id
  let dHit2 := (gDack0.battlefield.filter (·.name == hero.name))[0]!.id
  let preDackIdx := gDack0.events.size
  let gDack1 : Game := gDack0.resumeInterpreter {
    ctx := { controller := ⟨0⟩ }
    queue := #[]
    stack := #[.afterRevealUntil ⟨0⟩ #[] false #[dHit1, dHit2] testCause]
  }
  let goadBatches := (gDack1.events.extract preDackIdx gDack1.events.size).filterMap fun e =>
    match e.change with | .rules (.permanent (.designation _ (.goaded ..) true)) => some e.batch | _ => none
  let ctrlBatches := (gDack1.events.extract preDackIdx gDack1.events.size).filterMap fun e =>
    match e.change with | .rules (.continuousEffect (.created _ (.layered _ (.control _) _))) => some e.batch | _ => none
  let batchInvariantsOk : Bool :=
    poolBatches.size == 2 && poolBatches[0]!.isSome && poolBatches[0]! == poolBatches[1]! &&
    rbBatches.size == 2 && rbBatches[0]!.isSome && rbBatches[0]! == rbBatches[1]! &&
    goadBatches.size == 2 && goadBatches[0]!.isSome && goadBatches[0]! == goadBatches[1]! &&
    ctrlBatches.size == 2 && ctrlBatches[0]!.isSome && ctrlBatches[0]! == ctrlBatches[1]! &&
    goadBatches[0]! != ctrlBatches[0]!
  mustHold "6d.batchInvariantsOk" batchInvariantsOk &&
  mustHold "6.replay" ([gPsn14, gPsn15, gBlk2hJoint, g2hArt0, gMidTeamB1, gMidTeamB2, gNextTeamB1, gNextTeamB2, gAfterNextTeamB, gPool1, gRb2, gDack1].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G6

end Phase21EventAlignment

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

section Phase23EventAlignment

def opp23 : PlayerId := ⟨1⟩

-- 1. Pause-safe continuation & library ordering: `drainPendingContinuations`
--    `interpWait?`-before-`outerPendingReplacements`, non-mana `payWard`
--    `.afterWardResolved`-before-`outerCont?`, `beginResolutionCastTargets`
--    post-`becomeCast` pause chaining, `moveIdsInOrder` `.fromTop` offsets, and
--    `triggerLootLandEntersTapped` graveyard-only check.
namespace Part4G14

-- 1a. `drainPendingContinuations` drains `.interp` BEFORE lower `.restorePending` on `tasks`:
private def gDrain0 : Game :=
  miniAfterDraw.changes #[
    .pushContinuationFrame { resolvingContext := some (none, me) },
    .pushTask (.work (.restorePending (.scry me 1))),
    .pushTask (.interp { ctx := { controller := me }, queue := #[Instruction.gainLifeFixed 3], stack := #[] })
  ]

private def gDrain1 : Game := gDrain0.drainPendingContinuations

-- 1b. Non-mana `payWard` (`.discardCard` & `.fivePoison`) runs outer task BEFORE `.afterWardResolved` (Phase 33 Item 1):
private def gWard0 : Game :=
  let g := insertObject (insertObject miniAfterDraw bear me (.hand me)) hero me .stack (some me)
  let spId := (g.objects.filter (fun o => o.name == hero.name && o.zone == .stack))[0]!.id
  let g := g.putStackEntry me spId
  (g.changes #[
    .pushContinuationFrame { resolvingContext := some (none, opp23) },
    .pushTask (.work (.restorePending (.scry me 1))),
    .pending (.payWard me spId CostSpec.discardCard)
  ])

private def handCardId := (gWard0.player me).hand.back!

private def gWardDisc : Game := mustApply gWard0 me (.discard handCardId)

private def gWardPsn0 : Game :=
  let spId := gWard0.stack[0]!.objectId
  gWard0.change (.pending (.payWard me spId (CostSpec.getPoisonCounters 5)))

private def gWardPsn : Game := mustApply gWardPsn0 me .pay

-- 1c. `beginResolutionCastTargets`: 0-mana untargeted exiled creature cast via `.mayCastExiledElseDamage`
--     preserves outer continuation after `becomeCast` without losing the outer continuation!
private def gResCast0 : Game :=
  let g := insertObject miniAfterDraw { bear with manaCost := ManaCost.empty } me .exile
  let exId := (g.objects.filter (fun o => o.name == bear.name && o.zone == .exile))[0]!.id
  g.changes #[
    .pushContinuationFrame { resolvingContext := some (none, me) },
    .pushTask (.work (.restorePending (.scry me 1))),
    .pending (.resolutionChoice me (.castDuringResolution {
      eligible := #[exId]
      withoutPaying := false
      acceptSingle := true
      defaultTryCast := false
      agentTryCast := true
      filter := .fromExileNonland
    }))
  ]

private def exCastId := (gResCast0.objects.filter (fun o => o.name == bear.name && o.zone == .exile))[0]!.id

private def gResCast1 : Game := mustApply gResCast0 me (.cast exCastId)

-- 1d. `moveIdsInOrder` / `moveIdsInOrderLoop` `.fromTop` offsets preserve bottom-group ordering across pauses:
private def cTop : CardDef := { bear with name := "Phase23 Top" }

private def cBot : CardDef := { bear with name := "Phase23 Bot" }

private def cIns1 : CardDef := { bear with name := "Phase23 Ins1" }

private def cIns2 : CardDef := { bear with name := "Phase23 Ins2" }

private def gLib0 : Game :=
  insertObject (insertObject (insertObject (insertObject miniAfterDraw cBot me (.library me)) cTop me (.library me)) cIns1 me (.graveyard me)) cIns2 me (.graveyard me)

private def ins1Id := (gLib0.objects.filter (·.name == "Phase23 Ins1"))[0]!.id

private def ins2Id := (gLib0.objects.filter (·.name == "Phase23 Ins2"))[0]!.id

private def gLibSync : Game := gLib0.moveIdsInOrder #[ins1Id, ins2Id] (.library me) (cause := some testCause)

-- Resumed `moveIdsInOrderLoop` when `ins1Id` entered `.library me` vs when `ins1Id` was exiled instead:
private def gLibResumed : Game :=
  let (g1, _) := gLib0.move ins1Id (.library me) none (libraryPosition := some .bottom) (cause := some testCause)
  g1.moveIdsInOrderLoop #[ins2Id] (.library me) "" (some testCause) 0 (some (ins1Id, .library me))

private def gLibRedirected : Game :=
  let (g1, _) := gLib0.move ins1Id .exile none (cause := some testCause)
  g1.moveIdsInOrderLoop #[ins2Id] (.library me) "" (some testCause) 0 (some (ins1Id, .library me))

-- 1e. `.lootLandEntersTapped`: exiled discard (`.exileInsteadOfGraveyard`) does NOT put the land onto `.battlefield`!
private def lootLandDef : CardDef := { forest with name := "Phase23 Loot Forest" }

private def gLoot0 : Game :=
  let g := miniAfterDraw
  let g := (g.player me).hand.foldl (fun acc hid => (acc.move hid .exile none (cause := some testCause)).1) g
  let g := insertObject (insertObject g bear me (.library me)) lootLandDef me (.library me)
  g.createEffect (.replacement {
    id := { kind := .exileOppDeath }
    source := none, controller := some opp23, affectedPlayer := me
    kind := .exileInsteadOfGraveyard none }) (cause := some testCause)

private def gLoot1 : Game := gLoot0.applyTriggeredAbility me (TriggeredAbility.mkTrigger .thisEnters Effect.triggerLootLandEntersTapped) none

private def lootHandLand := ((gLoot1.player me).hand.filter (fun id => (gLoot1.object! id).name == "Phase23 Loot Forest"))[0]!

private def gLoot2 : Game := mustApply gLoot1 me (.discard lootHandLand)

#guard
  let drainOrderOk : Bool :=
    (gDrain1.player me).life == (miniAfterDraw.player me).life + 3 &&
    gDrain1.pending == .scry me 1 &&
    gDrain1.tasks.isEmpty
  let wardOrderOk : Bool :=
    gWardDisc.pending == .scry me 1 &&
    gWardDisc.tasks == #[.driver .afterWard] &&
    gWardPsn.pending == .scry me 1 &&
    gWardPsn.tasks == #[.driver .afterWard] &&
    (gWardPsn.player me).poison == 5
  let resCastChainOk : Bool :=
    gResCast1.stack.size == 1 &&
    gResCast1.pending == .scry me 1
  mustHold "1a.drainOrderOk" drainOrderOk &&
  mustHold "1b.wardOrderOk" wardOrderOk &&
  mustHold "1c.resCastChainOk" resCastChainOk

#guard
  let libNames := (gLibSync.player me).library.map (fun id => (gLibSync.object! id).name)
  -- Bottom of library is `[0]!`: `Ins1` is `[0]!`, `Ins2` is `[1]!` (`fromTop (libSize - 1)`).
  let libHead := libNames.extract 0 2
  let resumedHead := ((gLibResumed.player me).library.map (fun id => (gLibResumed.object! id).name)).extract 0 2
  let redirectedBottom := (gLibRedirected.object! (gLibRedirected.player me).library[0]!).name
  let fromTopOffsetOk : Bool :=
    libHead == #["Phase23 Ins1", "Phase23 Ins2"] &&
    resumedHead == #["Phase23 Ins1", "Phase23 Ins2"] &&
    redirectedBottom == "Phase23 Ins2"
  let lootGyOnlyOk : Bool :=
    !(gLoot2.battlefield.any (·.name == "Phase23 Loot Forest")) &&
    gLoot2.objects.any (fun o => o.name == "Phase23 Loot Forest" && o.zone == .exile)
  mustHold "1d.fromTopOffsetOk" fromTopOffsetOk &&
  mustHold "1e.lootGyOnlyOk" lootGyOnlyOk

#guard
  mustHold "1.replay" ([gDrain1, gWardDisc, gWardPsn, gResCast1, gLibSync, gLibResumed, gLibRedirected, gLoot2].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G14

-- 2. Sequential multi-target CR 608.2b legality across replacement pauses & CR 615.6 deferred damage logs.
namespace Part4G15

-- 2a. Multi-target `countersOnCreatureTargetsLoop` pauses on target 0's replacement choice BEFORE putting counters on target 1:
private def gSeqTgt0 : Game :=
  let g := addPermanent (addPermanent miniAfterDraw bear me me) hero me me
  let bId := (g.battlefield.filter (·.name == bear.name))[0]!.id
  let rAdd : ReplacementId := { kind := .extraCounterOnPermanents, object := some ⟨981⟩ }
  let rMul : ReplacementId := { kind := .multiplyCountersPut, object := some ⟨982⟩ }
  let g := g.createEffect (.replacement {
    id := rAdd, source := none, controller := some me, affectedPlayer := me
    kind := .modifyCountersPut (some bId) (some .plusOnePlusOne) (add := 1) (mult := 1) }) (cause := some testCause)
  g.createEffect (.replacement {
    id := rMul, source := none, controller := some me, affectedPlayer := me
    kind := .modifyCountersPut (some bId) (some .plusOnePlusOne) (add := 0) (mult := 2) }) (cause := some testCause)

private def t0Id := (gSeqTgt0.battlefield.filter (·.name == bear.name))[0]!.id

private def t1Id := (gSeqTgt0.battlefield.filter (·.name == hero.name))[0]!.id

private def rAdd23 : ReplacementId := { kind := .extraCounterOnPermanents, object := some ⟨981⟩ }

private def gSeqPaused : Game :=
  gSeqTgt0.withBatch (some testCause) fun g =>
    g.applyEffect me {
      targets := TargetSpec.creature.asUpTo 2
      body := Instruction.putCounters .allTargets .plusOnePlusOne (.const 1)
    } #[.permanent t0Id, .permanent t1Id]

private def gSeqDone : Game := mustApply gSeqPaused me (.chooseReplacement rAdd23)

-- 2b. CR 615.6 prevented damage (`dealt == 0`) suppresses damage logs in `dealDamageLoseIndestructibleExileTo`
--     and unified `.damage (.deal ... (.players .opponent) ...)`!
private def gPrev0 : Game :=
  let g := addPermanent miniAfterDraw bear opp23 opp23
  let oppBearId := (g.battlefield.filter (·.name == bear.name))[0]!.id
  let prevSpec : PreventionSpec := {
    id := { kind := .preventAllDamageToPermanent, object := some oppBearId }
    source := some oppBearId, controller := some opp23, affectedPlayer := opp23
    kind := .preventAllDamageToPermanent oppBearId }
  (g.createEffect (.prevention prevSpec) (cause := some testCause)).createEffect
    (.protectionFromEverything opp23) (cause := some testCause)

private def oppBearId23 := (gPrev0.battlefield.filter (·.name == bear.name))[0]!.id

private def gSmitePrev : Game :=
  gPrev0.applyEffect me (Effect.dealDamageLoseIndestructibleExile 2) #[.permanent oppBearId23]
    (sourceId := some oppBearId23)

private def gOppDmgPrev : Game :=
  gPrev0.applyEffect me { body := Instruction.dealDamageFixed (.players .opponents) 2 } #[]

#guard
  let pausedBeforeSecond : Bool :=
    (match gSeqPaused.pending with | .chooseReplacement p _ => p == me | _ => false) &&
    (gSeqPaused.object! t1Id).status.plusOnePlusOne == 0
  let seqTargetsOk : Bool :=
    pausedBeforeSecond &&
    gSeqDone.pending == .none &&
    (gSeqDone.object! t0Id).status.plusOnePlusOne == 4 &&
    (gSeqDone.object! t1Id).status.plusOnePlusOne == 1
  let prePermLog := gPrev0.log.size
  let preOppLog := gPrev0.log.size
  let smiteLogs := gSmitePrev.log.extract prePermLog gSmitePrev.log.size
  let oppDmgLogs := gOppDmgPrev.log.extract preOppLog gOppDmgPrev.log.size
  let preventedNoSideEffectOk : Bool :=
    smiteLogs.any (·.contains "loses indestructible") &&
    !(smiteLogs.any (·.contains "is dealt")) &&
    !(oppDmgLogs.any (·.contains "deals"))
  mustHold "2a.seqTargetsOk" seqTargetsOk &&
  mustHold "2b.preventedNoSideEffectOk" preventedNoSideEffectOk

#guard
  -- 2c. CR 614.6 arrival gating on Clash of Elements (`logPutOnOwnerLibrary` / `clashOfElements`)
  --     and `Interpreter` `handDiscard` / `.logHandDiscard` when replaced to `.exile`:
  let gTopExiled : Game :=
    let g := addPermanent miniAfterDraw bear opp23 opp23
    let bid := (g.battlefield.filter (·.name == bear.name))[0]!.id
    let (g, _) := g.move bid .exile none (cause := some testCause)
    g.stepPostStep (.logPutOnOwnerLibrary bid opp23 bear.name true none)
  let clashShockDef23 : CardDef := {
    forest with
    name := "Phase23 Clash Linked Shock"
    staticAbilities := #[.entersTappedUnlessPayLife 2]
  }
  let gTopPaused0 : Game :=
    let g := addPermanent (insertObject miniAfterDraw clashShockDef23 me .exile) bear opp23 opp23
    let bid := (g.battlefield.filter (·.name == bear.name))[0]!.id
    let exId := (g.objects.filter (fun o => o.name == "Phase23 Clash Linked Shock" && o.zone == .exile))[0]!.id
    let g := g.change (.object bid (.pushLinkedExile exId))
    let g := g.applyEffect me clashOfElements.spellAbility.get!.effect #[.permanent bid]
    mustApply g opp23 .chooseTop
  let gTopPausedDone : Game :=
    match gTopPaused0.pending with
    | .chooseReplacement p cs => mustApply gTopPaused0 p (.chooseReplacement cs[0]!)
    | _ => gTopPaused0
  let idHdExA : ReplacementId := { kind := .exileOppDeath, object := some ⟨988⟩ }
  let idHdExB : ReplacementId := { kind := .exileOppDeath, object := some ⟨989⟩ }
  let gHdSync0 : Game :=
    miniAfterDraw.createEffect
      (.replacement { id := idHdExA, affectedPlayer := me, kind := .exileInsteadOfGraveyard none false })
      (cause := some testCause)
  let preHdSyncLog := gHdSync0.log.size
  let hdSyncCard := (gHdSync0.player me).hand.back!
  let gHdSync1 : Game := gHdSync0.discardFromHand me hdSyncCard
  let gHdPause0 : Game :=
    gHdSync0.createEffect
      (.replacement { id := idHdExB, affectedPlayer := me, kind := .exileInsteadOfGraveyard none false })
      (cause := some testCause)
  let preHdPauseLog := gHdPause0.log.size
  let hdPauseCard := (gHdPause0.player me).hand.back!
  let gHdPause1 : Game := gHdPause0.discardFromHand me hdPauseCard
  let gHdPause2 : Game := mustApply gHdPause1 me (.chooseReplacement idHdExA)
  let preHdNormLog := miniAfterDraw.log.size
  let gHdNorm : Game := miniAfterDraw.discardFromHand me (miniAfterDraw.player me).hand.back!
  let dfhSyncCard := (gHdSync0.player me).hand.back!
  let preDfhSyncLog := gHdSync0.log.size
  let gDfhSync : Game := gHdSync0.discardFromHand me dfhSyncCard
  let dpcPauseCard := (gHdPause0.player me).hand.back!
  let gDpcPause0 : Game := gHdPause0.beginDiscardCards #[me]
  let preDpcPauseLog := gDpcPause0.log.size
  let gDpcPause1 : Game := mustApply gDpcPause0 me (.discard dpcPauseCard)
  let gDpcPause2 : Game := mustApply gDpcPause1 me (.chooseReplacement idHdExA)
  let sacSelfEff : Effect := { body := Instruction.sacrifice .this }
  let gSacChSync0 : Game := addPermanent gHdSync0 bear me me
  let sacChSyncId := (gSacChSync0.battlefield.filter (·.name == bear.name))[0]!.id
  let preSacChSyncLog := gSacChSync0.log.size
  let gSacChSync1 : Game :=
    gSacChSync0.applyAbilityEffect me sacSelfEff #[] (some sacChSyncId)
  let gSacChPause0 : Game := addPermanent gHdPause0 bear me me
  let sacChPauseId := (gSacChPause0.battlefield.filter (·.name == bear.name))[0]!.id
  let preSacChPauseLog := gSacChPause0.log.size
  let gSacChPause1 : Game :=
    gSacChPause0.applyAbilityEffect me sacSelfEff #[] (some sacChPauseId)
  let gSacChPause2 : Game := mustApply gSacChPause1 me (.chooseReplacement idHdExA)
  let gSacChNorm0 : Game := addPermanent miniAfterDraw bear me me
  let sacChNormId := (gSacChNorm0.battlefield.filter (·.name == bear.name))[0]!.id
  let preSacChNormLog := gSacChNorm0.log.size
  let gSacChNorm1 : Game :=
    gSacChNorm0.applyAbilityEffect me sacSelfEff #[] (some sacChNormId)
  let clashAndHandDiscardArrivalOk : Bool :=
    (gTopExiled.player opp23).life == 20 &&
    !gTopExiled.log.any (·.contains "on the top of their library") &&
    (gTopPaused0.player opp23).life == 20 &&
    (gTopPausedDone.player opp23).life == 18 &&
    gTopPausedDone.log.any (·.contains s!"puts {bear.name} on the top of their library") &&
    (gHdSync1.followMovedToZone? hdSyncCard (· == .exile)).isSome &&
    !(gHdSync1.log.extract preHdSyncLog gHdSync1.log.size).any (·.contains "discards ") &&
    (match gHdPause1.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    (gHdPause2.followMovedToZone? hdPauseCard (· == .exile)).isSome &&
    !(gHdPause2.log.extract preHdPauseLog gHdPause2.log.size).any (·.contains "discards ") &&
    (gHdNorm.log.extract preHdNormLog gHdNorm.log.size).any (·.contains "discards ") &&
    (gDfhSync.followMovedToZone? dfhSyncCard (· == .exile)).isSome &&
    !(gDfhSync.log.extract preDfhSyncLog gDfhSync.log.size).any (·.contains "discards ") &&
    (gDpcPause2.followMovedToZone? dpcPauseCard (· == .exile)).isSome &&
    !(gDpcPause2.log.extract preDpcPauseLog gDpcPause2.log.size).any (·.contains "discards ") &&
    (gSacChSync1.followMovedToZone? sacChSyncId (· == .exile)).isSome &&
    !(gSacChSync1.log.extract preSacChSyncLog gSacChSync1.log.size).any (·.contains "is sacrificed") &&
    (gSacChPause2.followMovedToZone? sacChPauseId (· == .exile)).isSome &&
    !(gSacChPause2.log.extract preSacChPauseLog gSacChPause2.log.size).any (·.contains "is sacrificed") &&
    (gSacChNorm1.log.extract preSacChNormLog gSacChNorm1.log.size).any (·.contains "is sacrificed")
  mustHold "2c.clashAndHandDiscardArrivalOk" clashAndHandDiscardArrivalOk &&
  mustHold "2.replay" ([gSeqPaused, gSeqDone, gSmitePrev, gOppDmgPrev,
      gTopExiled, gTopPaused0, gTopPausedDone, gHdSync1, gHdPause1, gHdPause2, gHdNorm,
      gDfhSync, gDpcPause1, gDpcPause2, gSacChSync1, gSacChPause1, gSacChPause2, gSacChNorm1].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G15

-- 3. 0-mana `sneakAttacker` bounce, reduced-`{0}` `activateAbility` `CastEvent.announced`,
--    spell-sacrifice `CastEvent.announced`, CR 106.6 `fromTreasure` & `.cantNonartifact`, and
--    `payWard` / `payOrLetCounter` `manaSpentOn` provenance.
namespace Part4G16

-- 3a. 0-mana `sneakAttacker` returns the unblocked attacker to hand and records `costs := #[.sneak atkId ...]`:
private def zeroSneakDef : CardDef := {
  bear with
  name := "Phase23 Zero Sneak"
  keywords := #[.sneak CostSpec.empty]
}

private def gSnk0 : Game :=
  let g := insertObject (addPermanent miniAfterDraw { bear with keywords := #[Keyword.haste] } me me) zeroSneakDef me (.hand me)
  let atkId := (g.battlefield.filter (·.name == bear.name))[0]!.id
  let g := mustApply (mustApply (g.beginStep .beginningOfCombat) me .pass) opp23 .pass
  let g := mustApply g me (.declareAttackers #[atkId] none #[] #[])
  let g := mustApply (mustApply g me .pass) opp23 .pass
  mustApply g opp23 (.declareBlockers #[])

private def snkAtkId := (gSnk0.battlefield.filter (·.name == bear.name))[0]!.id

private def snkCardId := (gSnk0.objects.filter (fun o => o.name == "Phase23 Zero Sneak" && o.zone == .hand me))[0]!.id

private def gSnk1 : Game := mustApply (mustApply gSnk0 me (.castWithSneak snkCardId snkAtkId)) me .pay

-- 3b. Activated ability reduced from `{1}` to `{0}` (with no tap cost) finishes immediately and records `CastEvent.announced`!
private def oneManaArt23 : CardDef := {
  name := "Phase23 Zeroed Activator"
  types := #[.artifact]
  subtypes := #[.equipment]
  activatedAbilities := #[{
    cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 1)]
    costReductions := #[ActivationCostReduction.perEquipment 1]
    effect := Effect.draw 1
  }]
}

private def gRedAb0 : Game := addPermanent miniAfterDraw oneManaArt23 me me

private def actArtId := (gRedAb0.battlefield.filter (·.name == "Phase23 Zeroed Activator"))[0]!.id

private def gRedAb1 : Game := mustApply gRedAb0 me (.activate actArtId 0)

-- 3c. Spell with `additionalCostSacrificeCreature` records `CastEvent.announced` `costs := #[.sacrifice sacId]`!
private def sacSpellDef23 : CardDef := {
  name := "Phase23 Sac Sorcery"
  manaCost := ManaCost.empty
  types := #[.sorcery]
  spellAbility := some { effect := Effect.draw 1, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
}

private def gSacSp0 : Game := insertObject (addPermanent miniAfterDraw bear me me) sacSpellDef23 me (.hand me)

private def sacVictimId := (gSacSp0.battlefield.filter (·.name == bear.name))[0]!.id

private def sacSpCardId := (gSacSp0.player me).hand.back!

private def gSacSp1 : Game :=
  mustApply (mustApply (mustApply gSacSp0 me (.cast sacSpCardId)) me .pay) me (.sacrifice sacVictimId)

#guard
  let preSnkIdx := gSnk0.events.size
  let zeroSneakOk : Bool :=
    (gSnk1.player me).hand.any (fun id => (gSnk1.object! id).name == bear.name) &&
    !(gSnk1.battlefield.any (·.id == snkAtkId)) &&
    (gSnk1.events.extract preSnkIdx gSnk1.events.size).any (fun e =>
      match e.change with
      | .rules (.cast (.announced _ _ _ costs)) =>
        costs == #[.sneak snkAtkId (some (.player opp23))]
      | _ => false)
  let preRedAbIdx := gRedAb0.events.size
  let reducedActivateAnnouncedOk : Bool :=
    gRedAb1.pending == .none &&
    gRedAb1.stack.size == 1 &&
    (gRedAb1.events.extract preRedAbIdx gRedAb1.events.size).any (fun e =>
      match e.change with | .rules (.cast (.abilityActivated ..)) => true | _ => false)
  let preSacSpIdx := gSacSp0.events.size
  let sacSpellAnnouncedOk : Bool :=
    (gSacSp1.events.extract preSacSpIdx gSacSp1.events.size).any (fun e =>
      match e.change with
      | .rules (.cast (.announced _ _ _ costs)) => costs == #[.sacrifice sacVictimId]
      | _ => false)
  mustHold "3a.zeroSneakOk" zeroSneakOk &&
  mustHold "3b.reducedActivateAnnouncedOk" reducedActivateAnnouncedOk &&
  mustHold "3c.sacSpellAnnouncedOk" sacSpellAnnouncedOk

#guard
  -- 3d. CR 106.6 `fromTreasure` provenance does NOT preempt `.elf`, `.cantNonartifact` pays Ward/counter but NOT non-artifact spell,
  --     and `payWard` / `payOrLetCounter` do NOT credit `manaSpentOn` to the targeted `spellId`!
  let poolTreasureAndElf : ManaPool :=
    (({} : ManaPool).addUnits #[
      { mana := .colored .red, fromTreasure := true },
      { mana := .colored .green, restriction := some .elf }
    ])
  let elfSpend : ManaSpend := ManaSpend.forSpell #[.creature] #[] #[.elf]
  let afterElfGeneric := poolTreasureAndElf.pay? (ManaCost.ofGeneric 1) (spend := elfSpend)
  let poolCantNonart : ManaPool :=
    ({} : ManaPool).addUnits #[{ mana := .colored .blue, restriction := some .cantNonartifact }]
  let manaPriorityAndRestrOk : Bool :=
    afterElfGeneric.any (fun p => p.units.size == 1 && p.units[0]!.fromTreasure && p.units[0]!.restriction.isNone) &&
    !poolCantNonart.canPay (ManaCost.ofGeneric 1) (spend := ManaSpend.forSpell #[.creature]) &&
    poolCantNonart.canPay (ManaCost.ofGeneric 1)
  let gWardMana0 : Game :=
    let g := insertObject miniAfterDraw bear me .stack (some me)
    let targetSpId := (g.objects.filter (fun o => o.name == bear.name && o.zone == .stack))[0]!.id
    let wardPermG := addPermanent (g.putStackEntry me targetSpId) hero opp23 opp23
    let wardPermId := (wardPermG.battlefield.filter (·.name == hero.name))[0]!.id
    let wardPermG := wardPermG.addManaUnits me #[{ mana := .colored .blue, restriction := some .cantNonartifact }]
      (cause := testCause)
    wardPermG.changes #[
      .pushContinuationFrame { resolvingContext := some (some wardPermId, opp23) },
      .pending (.payWard me targetSpId (CostSpec.ofGeneric 1))
    ]
  let targetSpId23 := gWardMana0.stack[0]!.objectId
  let gWardMana1 : Game := mustApply gWardMana0 me .payGeneric
  let wardManaProvenanceOk : Bool :=
    manaPriorityAndRestrOk &&
    GameEvent.manaSpentOn gWardMana1.events targetSpId23 == 0
  mustHold "3d.wardManaProvenanceOk" wardManaProvenanceOk &&
  mustHold "3.replay" ([gSnk1, gRedAb1, gSacSp1, gWardMana1].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G16

-- 4. `equipWorthy` / `equipSubtype` per-ability target fidelity, face-down Morph casting &
--    special-action Layer-6 ability indexing, face-up stack-copy `copiable`, and self-dies triggers.
namespace Part4G17

-- 4a. Equipment with both `equipWorthyAbility` (idx 0) and `equipAbility` (idx 1):
--     idx 1 equips non-worthy Bear; idx 0 targets worthy Hero, and fizzles at CR 608.2b if Hero becomes Villain!
private def dualEquipDef : CardDef := {
  name := "Phase23 Hammer"
  types := #[.artifact]
  subtypes := #[.equipment]
  activatedAbilities := #[
    equipWorthyAbility ManaCost.empty,
    equipAbility ManaCost.empty
  ]
}

private def worthyHeroDef : CardDef := {
  hero with
  name := "Phase23 Worthy Hero"
  manaCost := ManaCost.ofColor .white
  supertypes := #[.legendary]
}

private def gEq0 : Game := addPermanent (addPermanent (addPermanent miniAfterDraw dualEquipDef me me) bear me me) worthyHeroDef me me

private def hammerId := (gEq0.battlefield.filter (·.name == "Phase23 Hammer"))[0]!.id

private def eqBearId := (gEq0.battlefield.filter (·.name == bear.name))[0]!.id

private def eqWorthyId := (gEq0.battlefield.filter (·.name == "Phase23 Worthy Hero"))[0]!.id

private def gPlainEq : Game := (mustApply (mustApply gEq0 me (.activate hammerId 1)) me (.target (.permanent eqBearId))).resolveTop

private def gWorthyStack : Game := mustApply (mustApply gEq0 me (.activate hammerId 0)) me (.target (.permanent eqWorthyId))

-- Make `eqWorthyId` Villain in Layer 4 before `equipWorthy` resolves -> no longer worthy -> fizzles!
private def gWorthyVillain : Game :=
  (gWorthyStack.createEffect (.layered (.objects #[eqWorthyId]) (.types .add #[] #[.villain] #[]) .untilEndOfTurn)
    (cause := some testCause)).resolveTop

-- 4b. Face-down Morph casting when front face is a targetless Sorcery, plus Layer-6 ability + CR 702.61b turn-face-up on face-down permanent!
private def morphSorcDef : CardDef := {
  name := "Phase23 Morph Sorcery"
  manaCost := ManaCost.ofColor .blue
  types := #[.sorcery]
  keywords := #[.morph CostSpec.empty]
  spellAbility := some { effect := (Effect.canonicalDestroy .creature) } -- no creatures in play!
}

private def elfLooterDef : CardDef := {
  bear with
  name := "Phase23 Gy Elf"
  subtypes := #[.elf]
  activatedAbilities := #[{ cost := CostSpec.empty, effect := Effect.draw 1 }]
}

private def gMphCast0 : Game := (insertObject miniAfterDraw morphSorcDef me (.hand me)).addMana me .colorless 3

private def mphSorcId := (gMphCast0.player me).hand.back!

private def gMphProposed : Game := mustApply gMphCast0 me (.cast mphSorcId)

private def gMphOnBf : Game := (mustApply (mustApply gMphProposed me (.announceAlternativeCast true)) me .pay).resolveTop

private def fdPermId := (gMphOnBf.battlefield.filter (·.status.faceDown))[0]!.id

-- Grant `.copyActivatedFromGySubtype .elf` in Layer 6 with `elfLooterDef` in graveyard -> `[morphAb, drawAb]`!
private def gFdLayer6 : Game :=
  let g := insertObject gMphOnBf elfLooterDef me (.graveyard me)
  g.createEffect (.layered (.objects #[fdPermId])
    (.abilities { staticAbilities := #[.copyActivatedFromGySubtype .elf] } .none) .untilEndOfTurn)
    (cause := some testCause)

-- Activate index 1 (Layer-6 granted `draw 1`) while face down -> goes on stack!
private def gFdAct1 : Game := mustApply gFdLayer6 me (.activate fdPermId 1)

#guard
  let worthyRejectsBear : Bool := !(mustApply gEq0 me (.activate hammerId 0) |>.apply me (.target (.permanent eqBearId))).isOk
  let equipFidelityOk : Bool :=
    worthyRejectsBear &&
    (gPlainEq.object! hammerId).attachedTo == some eqBearId &&
    (gWorthyVillain.object! hammerId).attachedTo.isNone
  let splitEnablerDef : CardDef := {
    bear with
    name := "Phase23 Split Enabler"
    staticAbilities := #[.instantSorcerySplitSecond]
  }
  let frontFaceRejected : Bool := !(gMphProposed.apply me (.announceAlternativeCast false)).isOk
  let fdAbs := gFdLayer6.activatedAbilitiesOf (gFdLayer6.object! fdPermId)
  -- Put a split-second instant on the stack: index 0 (`turnFaceUp` special action) is STILL legal (CR 702.61b)!
  let gFdSplit : Game :=
    let g := addPermanent (insertObject gFdLayer6 shock me .stack (some me)) splitEnablerDef me me
    let spId := (g.objects.filter (fun o => o.name == shock.name && o.zone == .stack))[0]!.id
    g.putStackEntry me spId
  let morphSpecialAllowedUnderSplit : Bool :=
    gFdSplit.splitSecondOnStack &&
    gFdSplit.canActivate me (gFdSplit.object! fdPermId) fdAbs[0]! &&
    !gFdSplit.canActivate me (gFdSplit.object! fdPermId) fdAbs[1]!
  let morphAndLayer6Ok : Bool :=
    frontFaceRejected &&
    fdAbs.size == 2 &&
    gFdAct1.stack.size == 1 &&
    (gFdAct1.object! fdPermId).status.faceDown &&
    morphSpecialAllowedUnderSplit
  mustHold "4a.equipFidelityOk" equipFidelityOk &&
  mustHold "4b.morphAndLayer6Ok" morphAndLayer6Ok

#guard
  -- 4c. Face-up `copyStackSpell` preserves `printed`, and non-`"another"` `.creatureYouControlDies` self-triggers!
  let gCopyFace0 : Game :=
    let g := insertObject miniAfterDraw shock me .stack (some me)
    let sid := (g.objects.filter (fun o => o.name == shock.name && o.zone == .stack))[0]!.id
    (g.putStackEntry me sid).setStackEntryTargets sid #[.player opp23]
  let origShockId := gCopyFace0.stack[0]!.objectId
  let gCopyFace1 : Game := (gCopyFace0.copyStackSpellWithId (gCopyFace0.object! origShockId) me).1
  let copyShockObj := gCopyFace1.object! gCopyFace1.stack.back!.objectId
  let selfDiesDef : CardDef := {
    bear with
    name := "Phase23 Self Dies"
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .creatureYouControlDies { body := Instruction.gainLifeFixed 2 }
    ]
  }
  let gSelfDies0 : Game := addPermanent miniAfterDraw selfDiesDef me me
  let sdId := (gSelfDies0.battlefield.filter (·.name == "Phase23 Self Dies"))[0]!.id
  let gSelfDies1 : Game := gSelfDies0.destroyPermanent (gSelfDies0.object! sdId)
  let copyAndSelfDiesOk : Bool :=
    copyShockObj.printed.name == shock.name &&
    gSelfDies1.waitingTriggers.size == 1 &&
    gSelfDies1.waitingTriggers[0]!.source.id == sdId
  mustHold "4c.copyAndSelfDiesOk" copyAndSelfDiesOk &&
  mustHold "4.replay" ([gPlainEq, gWorthyVillain, gMphOnBf, gFdAct1, gCopyFace1, gSelfDies1].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G17

-- 5. Shockland `n ≤ life < 2 * n` CR 616.1 re-entry, CR 616.1c->616.1e Clone copying `entersTapped`,
--    unified CR 616.1g ETB counter evaluation, CR 614.12 simultaneous lord isolation, and
--    single-prompt batched `replaceTokenCreationChoice`.
namespace Part4G18

-- 5a. Shockland (`entersTappedUnlessPayLife := some 2`) at `life == 3` (`2 ≤ life < 4`) alongside competing ETB effect:
--     paying 2 life drops `life` to 1, and CR 616.1 loop re-entry does NOT re-offer `entersTappedSelf`!
private def shockLand23 : CardDef := { forest with name := "Phase23 Shock", staticAbilities := #[.entersTappedUnlessPayLife 2] }

private def gShk0 : Game :=
  let g := insertObject (miniAfterDraw.loseLife me 17 (cause := some testCause)) shockLand23 me (.hand me)
  g.createEffect (.replacement {
    id := { kind := .entersWithExtraCounters }
    source := none, controller := some me, affectedPlayer := me
    kind := .entersWithExtraCounters none .charge 1 }) (cause := some testCause)

private def shkHandId := (gShk0.player me).hand.back!

private def gShk1 : Game := mustApply gShk0 me (.playLand shkHandId)

private def gShk2 : Game :=
  match gShk1.pending with
  | .chooseReplacement _ cs =>
    match cs.find? (fun r => r.kind == .entersUntappedPayLife 2) with
    | some payRid => mustApply gShk1 me (.chooseReplacement payRid)
    | none => gShk1
  | _ => gShk1

-- 5b. CR 616.1c -> 616.1e: untapped card entering as a copy of a tapped-entering creature enters TAPPED!
private def tappedTargetDef : CardDef := { bear with name := "Phase23 Tapped Template", staticAbilities := #[.entersTapped] }

private def untappedCloneCard : CardDef := { hero with name := "Phase23 Untapped Clone" }

private def gCln0 : Game :=
  let g := insertObject miniAfterDraw untappedCloneCard me (.hand me)
  let cid := (g.player me).hand.back!
  let g := g.createEffect (.replacement {
    id := { kind := .entersAsCopy }, source := none, controller := some me, affectedPlayer := me
    kind := .entersAsCopy none tappedTargetDef }) (cause := some testCause)
  (g.putOntoBattlefield cid me (cause := some testCause)).1

-- 5c. Unified CR 616.1g ETB counter evaluation (`1` printed + `1` extra under `+1` `modifyCountersPut` => `3`, NOT `4`)
--     AND CR 614.12 simultaneous batch isolation (`Doc Samson` co-entering with `1`-counter creature => `1`, NOT `2`)!
private def oneCounterBear : CardDef := { bear with name := "Phase23 Counter Bear", staticAbilities := #[.entersWithPlusOneCounters 1] }

private def gUnif0 : Game :=
  let g := insertObject miniAfterDraw oneCounterBear me (.hand me)
  let cid := (g.player me).hand.back!
  let g := g.createEffect (.replacement {
    id := { kind := .entersWithExtraCounters }, source := none, controller := some me, affectedPlayer := me
    kind := .entersWithExtraCounters none .plusOnePlusOne 1 }) (cause := some testCause)
  let g := g.createEffect (.replacement {
    id := { kind := .extraCounterOnPermanents }, source := none, controller := some me, affectedPlayer := me
    kind := .modifyCountersPut none (some .plusOnePlusOne) (add := 1) (mult := 1) }) (cause := some testCause)
  (g.putOntoBattlefield cid me (cause := some testCause)).1

private def docLord23 : CardDef := { bear with name := "Phase23 CoEntering Doc", staticAbilities := #[.extraCounterOnPermanents] }

private def gSimEtb0 : Game :=
  let g := insertObject (insertObject miniAfterDraw docLord23 me (.hand me)) oneCounterBear me (.hand me)
  let h := (g.player me).hand
  let docH := h[h.size - 2]!
  let bearH := h[h.size - 1]!
  g.withBatch (some testCause) fun g =>
    let (g, _) := g.putOntoBattlefield docH me (cause := some testCause)
    (g.putOntoBattlefield bearH me (cause := some testCause)).1

#guard
  let shkPerm := (gShk2.battlefield.filter (·.name == "Phase23 Shock"))[0]!
  let shockReentryOk : Bool :=
    (gShk2.player me).life == 1 &&
    !shkPerm.status.tapped &&
    shkPerm.status.counterCount .charge == 1
  let clnPerm := (gCln0.battlefield.filter (·.name == "Phase23 Tapped Template"))[0]!
  let cloneTappedTierOk : Bool := clnPerm.status.tapped
  let unifCounters := (gUnif0.battlefield.filter (·.name == "Phase23 Counter Bear"))[0]!.status.plusOnePlusOne
  let simBearCounters := (gSimEtb0.battlefield.filter (·.name == "Phase23 Counter Bear"))[0]!.status.plusOnePlusOne
  let etbCountersAndIsoOk : Bool :=
    unifCounters == 3 &&
    simBearCounters == 1
  mustHold "5a.shockReentryOk" shockReentryOk &&
  mustHold "5b.cloneTappedTierOk" cloneTappedTierOk &&
  mustHold "5c.etbCountersAndIsoOk" etbCountersAndIsoOk

#guard
  -- 5d. Batched multi-token `createKindTokens me .food 2` with two non-commuting token replacements prompts ONCE!
  let rBecomeDragon : ReplacementId := { kind := .artifactTokensBecomeDragons, object := some ⟨991⟩ }
  let rExtraFood : ReplacementId := { kind := .foodAlsoCreatesTreasure, object := some ⟨992⟩ }
  let gTok0 : Game :=
    let g := miniAfterDraw.createEffect (.replacement {
      id := rBecomeDragon, source := none, controller := some me, affectedPlayer := me
      kind := .artifactTokensBecome me Game.dragon55flyingToken }) (cause := some testCause)
    g.createEffect (.replacement {
      id := rExtraFood, source := none, controller := some me, affectedPlayer := me
      kind := .createExtraTokenWithFood me treasureToken }) (cause := some testCause)
  let gTokPaused : Game := gTok0.createKindTokens me .food 2 (cause := some testCause)
  let gTokDone : Game := mustApply gTokPaused me (.chooseReplacement rExtraFood)
  let gTokDoneAlt : Game := mustApply gTokPaused me (.chooseReplacement rBecomeDragon)
  let batchedMultiTokenOk : Bool :=
    (match gTokPaused.pending with | .chooseReplacement p cs => p == me && cs.size == 2 | _ => false) &&
    gTokDone.pending == .none &&
    (gTokDone.battlefield.filter (·.name == "Dragon")).size == 4 &&
    gTokDoneAlt.pending == .none &&
    (gTokDoneAlt.battlefield.filter (·.name == "Dragon")).size == 2
  mustHold "5d.batchedMultiTokenOk" batchedMultiTokenOk &&
  mustHold "5.replay" ([gShk2, gCln0, gUnif0, gSimEtb0, gTokPaused, gTokDone, gTokDoneAlt].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G18

-- 6. CR 702.26g–h nested & direct+indirect phasing, batched Saga lore counters, CR 121.2c APNAP
--    `twoPlayersEachDraw`, CR 810 2HG shared life / first-turn draw skip / shared poison,
--    simultaneous CR 704.3 SBA before `pl.lost`, and `EventObject.blockingIds` LKI reconstruction.
namespace Part4G19

-- 6a. CR 702.26g–h: direct+indirect collapse (`#[host, eq]` -> `eq.status.phasedWith == some host`) & nested chain!
private def eqA23 : CardDef := { name := "Phase23 EqA", types := #[.artifact], subtypes := #[.equipment] }

private def auraOnArt23 : CardDef := aura "Phase23 ArtAura" ManaCost.empty "Enchant artifact or non-Aura enchantment"

private def gPh0 : Game := addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) eqA23 me me) auraOnArt23 me me

private def phHost := (gPh0.battlefield.filter (·.name == bear.name))[0]!.id

private def phEq := (gPh0.battlefield.filter (·.name == "Phase23 EqA"))[0]!.id

private def phAura := (gPh0.battlefield.filter (·.name == "Phase23 ArtAura"))[0]!.id

private def gPh1 : Game := (gPh0.attachSourceTo (gPh0.object! phEq) (gPh0.object! phHost)).attachSourceTo
  (gPh0.object! phAura) (gPh0.object! phEq)

private def gPhOut : Game := gPh1.phaseOutPermanents #[gPh1.object! phHost, gPh1.object! phEq] (cause := some testCause)

private def gPhIn : Game := gPhOut.phaseInControlled me

-- 6b. Batched `addLoreAfterDrawStep` across 2 Sagas & CR 121.2c APNAP `twoPlayersEachDraw opp23 me`!
private def sagaDef23 : CardDef :=
  saga "Phase23 Saga" ManaCost.empty "" "I" #[chapter "I" "You gain 1 life." (Effect.gainLife 1)]

private def gSg0 : Game := addPermanent (addPermanent miniAfterDraw sagaDef23 me me) sagaDef23 me me

private def gSg1 : Game := gSg0.addLoreAfterDrawStep

private def gTwoDraw : Game :=
  miniAfterDraw.applyAbilityEffect me gleamingSplendor.activatedAbilities[0]!.effect
    #[.player opp23, .player me] none

-- 6c. CR 810 2HG: starting life 30, both starting teammates skip first-turn draw, shared life sync,
--     poison `.removed` spill across teammates, and team-once poison proliferate!
private def g2hStart : Game :=
  match Start.start {
    seats := #[
      { name := "Chandra", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "Nissa", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "Liliana", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "Jace", deck := testGreenDeck, teammate := some ⟨2⟩ }
    ]
    format := .constructed
    seed := 223
    startingPlayer := some 0
  } with
  | .ok g => keepOpeningHands g 30
  | .error e => panic! e

private def g2hSeat1 : Game := g2hStart.startNextTurnAndBegin

private def g2hSeat2 : Game := g2hSeat1.startNextTurnAndBegin

private def g2hLost4 : Game := g2hSeat2.loseLife ⟨0⟩ 4 (cause := some testCause)

private def g2hPsn0 : Game := g2hLost4.record (GameEvent.poisoned g2hLost4.turnNumber ⟨0⟩ 3 (cause := testCause))

private def g2hPsnSpill : Game := g2hPsn0.record
  (GameEvent.playerCounters g2hPsn0.turnNumber ⟨1⟩ .poison (.removed 2) (cause := testCause))

private def g2hProlif0 : Game := g2hPsnSpill.change (.pending (.chooseProliferate ⟨2⟩ 1))

private def g2hProlif1 : Game := mustApply g2hProlif0 ⟨2⟩ (.targets #[.player ⟨0⟩, .player ⟨1⟩])

-- 6d. Simultaneous CR 704.3 SBA before `pl.lost` (in 3-player game so game continues) & `EventObject.blockingIds` LKI!
private def zeroSpirit23 : CardDef := { creature "Phase23 0/0 Spirit" ManaCost.empty #[.spirit] 0 0 with }

private def watcherAnyDies23 : CardDef := {
  bear with
  name := "Phase23 Watcher"
  triggeredAbilities := #[
    TriggeredAbility.mkTrigger .creatureYouControlDies { body := Instruction.gainLifeFixed 1 }
  ]
}

private def g3pSba0 : Game :=
  let g := addPermanent (addPermanent mkThreePlayer21 watcherAnyDies23 ⟨2⟩ ⟨2⟩) zeroSpirit23 ⟨2⟩ ⟨2⟩
  g.loseLife ⟨1⟩ 20 (cause := some testCause)

private def g3pSba1 : Game := g3pSba0.checkSBA

private def gBlkLki0 : Game := addPermanent (addPermanent (addPermanent miniAfterDraw bear me me) hero me me) bear opp23 opp23

private def atkA := (gBlkLki0.battlefield.filter (fun o => o.name == bear.name && o.controller == some me))[0]!.id

private def atkB := (gBlkLki0.battlefield.filter (fun o => o.name == hero.name && o.controller == some me))[0]!.id

private def blkC := (gBlkLki0.battlefield.filter (fun o => o.name == bear.name && o.controller == some opp23))[0]!.id

private def blkSnapPre := gBlkLki0.snapshot (gBlkLki0.object! blkC)

private def gBlkLki1 : Game := gBlkLki0.record
  (GameEvent.blockersDeclared gBlkLki0.turnNumber opp23 #[(blkSnapPre, atkA), (blkSnapPre, atkB)])

#guard
  let phasingNestedAndCollapseOk : Bool :=
    (gPhOut.object! phHost).status.phasedOut &&
    (gPhOut.object! phHost).status.phasedWith.isNone &&
    (gPhOut.object! phEq).status.phasedOut &&
    (gPhOut.object! phEq).status.phasedWith == some phHost &&
    (gPhOut.object! phAura).status.phasedOut &&
    (gPhOut.object! phAura).status.phasedWith == some phEq &&
    !(gPhIn.object! phHost).status.phasedOut &&
    !(gPhIn.object! phEq).status.phasedOut &&
    !(gPhIn.object! phAura).status.phasedOut &&
    (gPhIn.object! phEq).attachedTo == some phHost &&
    (gPhIn.object! phAura).attachedTo == some phEq
  let preSgIdx := gSg0.events.size
  let sgBatches := (gSg1.events.extract preSgIdx gSg1.events.size).filterMap fun e =>
    match e.change with | .rules (.permanent (.counters _ .lore (.put 1) _)) => some e.batch | _ => none
  let preDrawIdx := miniAfterDraw.events.size
  let drawPlayers := (gTwoDraw.events.extract preDrawIdx gTwoDraw.events.size).filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.library _) (.hand p) (.draw _) ..)) => some p
    | _ => none
  let sagaBatchAndApnapDrawOk : Bool :=
    sgBatches.size == 2 && sgBatches[0]!.isSome && sgBatches[0]! == sgBatches[1]! &&
    drawPlayers == #[me, opp23]
  mustHold "6a.phasingNestedAndCollapseOk" phasingNestedAndCollapseOk &&
  mustHold "6b.sagaBatchAndApnapDrawOk" sagaBatchAndApnapDrawOk

#guard
  let start30Ok : Bool := g2hStart.players.all (·.life == 30)
  let skipSeat0 : Bool := g2hStart.skipsFirstDraw
  let skipSeat1 : Bool := g2hSeat1.activePlayer == ⟨1⟩ && g2hSeat1.skipsFirstDraw
  let noSkipSeat2 : Bool := g2hSeat2.activePlayer == ⟨2⟩ && !g2hSeat2.skipsFirstDraw
  let pre2hLifeIdx := g2hSeat2.events.size
  let lifeLostEvts := (g2hLost4.events.extract pre2hLifeIdx g2hLost4.events.size).filter fun e =>
    match e.change with | .rules (.life (.lost ..)) => true | _ => false
  let twoHgAllOk : Bool :=
    start30Ok && skipSeat0 && skipSeat1 && noSkipSeat2 &&
    (g2hLost4.player ⟨0⟩).life == 26 && (g2hLost4.player ⟨1⟩).life == 26 &&
    lifeLostEvts.size == 1 &&
    g2hPsnSpill.teamPoison ⟨0⟩ == 1 &&
    g2hProlif1.teamPoison ⟨0⟩ == 2
  let sbaSimultaneousOk : Bool :=
    (g3pSba1.player ⟨1⟩).lost &&
    (g3pSba1.player ⟨1⟩).leftTheGame &&
    !(g3pSba1.battlefield.any (·.name == "Phase23 0/0 Spirit")) &&
    g3pSba1.waitingTriggers.size == 1
  let blkSnap := gBlkLki1.snapshot (gBlkLki1.object! blkC)
  let blkReconstructed := Game.damageSourceObjectFromLki blkSnap
  let blockingIdsLkiOk : Bool :=
    blkSnap.blockingIds == #[atkA, atkB] &&
    blkReconstructed.status.blocking == #[atkA, atkB]
  mustHold "6c.twoHgAllOk" twoHgAllOk &&
  mustHold "6d.sbaSimultaneousOk" sbaSimultaneousOk &&
  mustHold "6e.blockingIdsLkiOk" blockingIdsLkiOk

#guard
  mustHold "6.replay" ([gPhOut, gPhIn, gSg1, gTwoDraw, g2hStart, g2hSeat1, g2hSeat2, g2hLost4, g2hPsnSpill, g2hProlif1, g3pSba1, gBlkLki1].all (fun g =>
    Game.replayEvents g.events == g && allRulesEventsClassified g))

end Part4G19

end Phase23EventAlignment

end Mtg.Engine.EventTests
