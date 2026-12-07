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

end Mtg.Engine.EventTests
