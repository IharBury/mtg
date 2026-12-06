import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/- Phase 7 isolation (CR 616.1e): player-chosen ordering within tier `616.1e`
(`g.replacementOrder` and `Pending.chooseReplacement` / `Action.chooseReplacement`),
resumption of paused events, non-sticky consumption of `replacementOrder`,
rejection of out-of-band `Action.chooseReplacement`, non-resolving `wrapReplacedCause`
preserving `nextEffectId`, `createAndMarkTokensAttacking` single-pass token
replacements, single-pass `replaceDamage` in `dealDamageFrom` / `dealDamageToPermanent`,
and Arwen + Doc Samson ETB counter replacement. -/
namespace Part1G8

private def gOrd0 := addPermanent (quiet miniAfterDraw) bear me me

private def ordBear := (gOrd0.battlefield.filter (·.name == "Event Bear"))[0]!

private def idAddDmg : ReplacementId := { kind := .addNoncombatDamage, object := some ordBear.id }

private def idMulDmg : ReplacementId := { kind := .multiplyDamage, object := some ordBear.id }

private def specAddDmg : ReplacementSpec :=
  { id := idAddDmg, source := some ordBear.id, controller := some me,
    affectedPlayer := opp, kind := .addNoncombatDamage (some ordBear.id) 2 }

private def specMulDmg : ReplacementSpec :=
  { id := idMulDmg, source := some ordBear.id, controller := some me,
    affectedPlayer := opp, kind := .multiplyDamage (some ordBear.id) 2 }

private def gOrd1 :=
  (gOrd0.createEffect (.replacement specAddDmg)).createEffect
    (.replacement specMulDmg)

-- Live prompt: dealing 3 noncombat damage with both +2 and *2 active pauses on `.chooseReplacement`.
private def dmgOrdCause : EventCause := .oneShotEffect (some ⟨711⟩) none (some me)

-- Competing graveyard replacements (Finality counter exile vs Head of the Hunt exile + Wolf trigger) prompt `chooseReplacement`.
private def gFinComp0 := addPermanent (addPermanent (quiet miniAfterDraw) bear me me)
  { bear with name := "Head of the Hunt Test", staticAbilities := #[.exileOppDeathCreateWolf] } opp opp

private def finCompBear := (gFinComp0.battlefield.filter (·.name == "Event Bear"))[0]!

private def headSource := (gFinComp0.battlefield.filter (·.name == "Head of the Hunt Test"))[0]!

private def idHeadWolf : ReplacementId := { kind := .exileOppDeath, object := some headSource.id }

private def gFinComp1 :=
  gFinComp0.recordPutCounters finCompBear.id .finality 1 (some me)
    (cause := some (.oneShotEffect (some ⟨713⟩) none (some me)))

private def arwCause : EventCause := .oneShotEffect (some ⟨717⟩) none (some me)

private def drwSubCause : EventCause := .oneShotEffect (some ⟨719⟩) none (some me)

#guard
  -- Out-of-band `Action.chooseReplacement` is rejected when no `.chooseReplacement` is pending.
  let outOfBandRejected :=
    match gOrd1.apply opp (.chooseReplacement idAddDmg) with
    | .error _ => true
    | .ok _ => false
  let gDmgPaused :=
    (quiet gOrd1).dealDamageToPlayer opp 3
      (source := some (gOrd1.object! ordBear.id)) (cause := some dmgOrdCause)
  let pausedPromptOk :=
    gDmgPaused.pending == .chooseReplacement opp #[idAddDmg, idMulDmg] &&
    (gDmgPaused.player opp).life == (gOrd0.player opp).life
  -- Choosing `idAddDmg` first resumes the damage event: (3 + 2) * 2 = 10 damage, and consumes `replacementOrder`.
  let gDmgAddFirst :=
    ((quiet gDmgPaused).apply opp (.chooseReplacement idAddDmg)).toOption.getD gDmgPaused
  -- Choosing `idMulDmg` first resumes the damage event: (3 * 2) + 2 = 8 damage, and consumes `replacementOrder`.
  let gDmgMulFirst :=
    ((quiet gDmgPaused).apply opp (.chooseReplacement idMulDmg)).toOption.getD gDmgPaused
  -- A subsequent damage event on `gDmgAddFirst` prompts again because `replacementOrder` was consumed.
  let gDmgSecondPaused :=
    (quiet gDmgAddFirst).dealDamageToPlayer opp 3
      (source := some (gDmgAddFirst.object! ordBear.id)) (cause := some dmgOrdCause)
  outOfBandRejected &&
  pausedPromptOk &&
  gDmgAddFirst.pending == Pending.none &&
  allRulesEventsClassified gDmgAddFirst &&
  gDmgAddFirst.replacementOrder.isEmpty &&
  gDmgMulFirst.pending == Pending.none &&
  allRulesEventsClassified gDmgMulFirst &&
  gDmgMulFirst.replacementOrder.isEmpty &&
  gDmgSecondPaused.pending == .chooseReplacement opp #[idAddDmg, idMulDmg] &&
  (gOrd0.player opp).life - (gDmgAddFirst.player opp).life == 10 &&
  (gOrd0.player opp).life - (gDmgMulFirst.player opp).life == 8

#guard
  let idFinExile : ReplacementId := { kind := .finalityCounterExile, object := some finCompBear.id }
  let gFinCompPaused :=
    (quiet gFinComp1).moveToOwnerGraveyard (gFinComp1.object! finCompBear.id) "dies"
      (verb := some .destroy) (cause := some (.oneShotEffect (some ⟨714⟩) none (some me)))
  let gFinChoseHead :=
    ((quiet gFinCompPaused).apply me (.chooseReplacement idHeadWolf)).toOption.getD gFinCompPaused
  let gFinChoseExile :=
    ((quiet gFinCompPaused).apply me (.chooseReplacement idFinExile)).toOption.getD gFinCompPaused
  let finChoiceOk :=
    gFinCompPaused.pending == .chooseReplacement me #[idFinExile, idHeadWolf] &&
    gFinChoseHead.objects.any (fun o => o.zone == .exile && o.name == "Event Bear") &&
    (gFinChoseHead.waitingTriggers.size + gFinChoseHead.stack.size) == 1 &&
    gFinChoseExile.objects.any (fun o => o.zone == .exile && o.name == "Event Bear") &&
    (gFinChoseExile.waitingTriggers.size + gFinChoseExile.stack.size) == 0
  -- Non-resolving replacement (`cause := none` outside a resolving spell/ability) does not mint an `EffectId`.
  let effBefore := gOrd1.nextEffectId
  let wrappedNonResolving := gOrd1.wrapReplacedCause idAddDmg none (some me)
  let nonResolvingCauseOk :=
    wrappedNonResolving == some (.replaced idAddDmg (.gameRule .continuousEffect)) &&
    gOrd1.nextEffectId == effBefore
  -- `createAndMarkTokensAttacking` with a token doubler + token-kind replacement applies each once.
  let specDoubleTok : ReplacementSpec :=
    { id := { kind := .multiplyTokenCreation, object := some ordBear.id }, source := some ordBear.id, controller := some me,
      affectedPlayer := me, kind := .multiplyTokenCreation me 2 }
  let specFoodTok : ReplacementSpec :=
    { id := { kind := .artifactTokensBecome, object := some ordBear.id }, source := some ordBear.id, controller := some me,
      affectedPlayer := me, kind := .artifactTokensBecome me foodToken }
  let gAtkTok0 :=
    ((gOrd0.createEffect (.replacement specDoubleTok)).createEffect
      (.replacement specFoodTok)).change (.resolvingAbility (some ordBear.id))
  let gAtkTok1 :=
    (quiet gAtkTok0).createAndMarkTokensAttacking me .treasure 1 false true
  let atkTokFoods := gAtkTok1.battlefield.filter (·.name == foodToken.name)
  let atkTokOk := atkTokFoods.size == 2
  -- Single-pass `replaceDamage` on `dealDamageFrom` and `dealDamageToPermanent` with a shield counter.
  let gShdDmg0 :=
    addPermanent (addPermanent (quiet miniAfterDraw) bear me me)
      { bear with name := "Attacker Bear" } opp opp
  let shdVictim := (gShdDmg0.battlefield.filter (·.name == "Event Bear"))[0]!
  let shdAttacker := (gShdDmg0.battlefield.filter (·.name == "Attacker Bear"))[0]!
  let shdRepId : ReplacementId := { kind := .shieldCounterPreventDamage, object := some shdVictim.id }
  let gShdDmg1 :=
    gShdDmg0.recordPutCounters shdVictim.id .shield 1 (some me)
      (cause := some (.oneShotEffect (some ⟨715⟩) none (some me)))
  let shdDmgCause : EventCause := .oneShotEffect (some ⟨716⟩) none (some opp)
  let gShdFrom :=
    (quiet gShdDmg1).dealDamageFrom "Attacker Bear" (gShdDmg1.object! shdVictim.id) 2
      (source := some (gShdDmg1.object! shdAttacker.id)) (cause := some shdDmgCause)
  let shdFromRemoved := gShdFrom.events.filter (fun e =>
    match e.change with
    | .rules (.permanent (.counters (.object o) .shield (.removed 1) _)) =>
      o.id == some shdVictim.id
    | _ => false)
  let singlePassDamageOk :=
    (gShdFrom.object! shdVictim.id).status.shield == 0 &&
    (gShdFrom.object! shdVictim.id).status.damage == 0 &&
    shdFromRemoved.size == 1 &&
    shdFromRemoved[0]!.cause? == some (.replaced shdRepId shdDmgCause)
  finChoiceOk &&
  allRulesEventsClassified gFinChoseHead &&
  allRulesEventsClassified gFinChoseExile &&
  nonResolvingCauseOk &&
  atkTokOk &&
  singlePassDamageOk &&
  allRulesEventsClassified gShdFrom

#guard
  -- Arwen (`othersEnterWithPlusOneEqualToughness := true`) + Doc Samson (`.extraCounterOnPermanents`) ETB counter replacement.
  let samsonDef : CardDef :=
    { bear with name := "Doc Samson Test", staticAbilities := #[.extraCounterOnPermanents] }
  let arwenDef : CardDef :=
    { bear with name := "Arwen Test", toughness := some (.fixed 2), staticAbilities := #[.othersEnterWithPlusOneEqualToughness] }
  let gArw0 :=
    insertObject
      (addPermanent (addPermanent (quiet miniAfterDraw) samsonDef me me) arwenDef me me)
      { bear with name := "Newcomer Bear" } me (.hand me)
  let newcomerCardId :=
    ((gArw0.player me).hand.filter (fun id => (gArw0.object! id).name == "Newcomer Bear"))[0]!
  let (gArw1, newcomerPermId) :=
    (quiet gArw0).putOntoBattlefield newcomerCardId me (cause := some arwCause)
  let arwenMovedBagOk := gArw1.events.any (fun e =>
    match e.change with
    | .rules (.zone (.moved _ after _ .battlefield _ _ bag _)) =>
      after.id == some newcomerPermId && bag.any (fun (k, c) => k == .plusOnePlusOne && c == 3)
    | _ => false)
  let arwenSamsonOk :=
    (gArw1.object! newcomerPermId).status.plusOnePlusOne == 3 &&
    arwenMovedBagOk
  -- Simultaneous graveyard move and SBA sweep resumption across multiple dying creatures.
  let finSetupCause : EventCause := .oneShotEffect (some ⟨718⟩) none (some me)
  let gSim0 := addPermanent gFinComp1 { bear with name := "Sim Dying Two" } me me
  let simC1 := (gSim0.battlefield.filter (·.name == "Event Bear"))[0]!
  let simC2 := (gSim0.battlefield.filter (·.name == "Sim Dying Two"))[0]!
  let gSim0 := gSim0.recordPutCounters simC2.id .finality 1 (some me)
    (cause := some finSetupCause)
  let c1FinId : ReplacementId := { kind := .finalityCounterExile, object := some simC1.id }
  let c2FinId : ReplacementId := { kind := .finalityCounterExile, object := some simC2.id }
  let gSimPaused1 := (quiet gSim0).moveSimultaneousToGraveyard #[simC1.id, simC2.id]
    (cause := some finSetupCause)
  let gSimPaused2 :=
    (gSimPaused1.apply me (.chooseReplacement c1FinId)).toOption.getD gSimPaused1
  let gSimDone :=
    (gSimPaused2.apply me (.chooseReplacement c2FinId)).toOption.getD gSimPaused2
  let simMoveBatches := gSimDone.events.filterMap (fun e =>
    match e.change with
    | .rules (.zone (.moved ..)) => some e.batch
    | _ => none)
  let simMoveOk :=
    gSimPaused1.pending == .chooseReplacement me #[c1FinId, idHeadWolf] &&
    gSimPaused2.pending == .chooseReplacement me #[c2FinId, idHeadWolf] &&
    gSimDone.pending == .none &&
    !gSimDone.battlefield.any (fun o => o.id == simC1.id || o.id == simC2.id) &&
    simMoveBatches.size == 2 && simMoveBatches[0]! == simMoveBatches[1]!
  -- SBA sweep: Creature 1 has lethal damage + Finality + Head of the Hunt; Creature 2 has lethal damage.
  -- Choosing Finality on Creature 1 queues no trigger, and Creature 2 still dies in the same SBA batch.
  let gSba0 :=
    setMarkedDamage (setMarkedDamage gSim0 simC1.id 2) simC2.id 2
  let gSbaPaused := (quiet gSba0).checkSBA
  let gSbaAfter1 :=
    (gSbaPaused.apply me (.chooseReplacement c1FinId)).toOption.getD gSbaPaused
  let gSbaDone :=
    (gSbaAfter1.apply me (.chooseReplacement c2FinId)).toOption.getD gSbaAfter1
  let sbaMoveBatches := gSbaDone.events.filterMap (fun e =>
    match e.change with
    | .rules (.zone (.moved ..)) => some e.batch
    | _ => none)
  let sbaResumeOk :=
    gSbaPaused.pending == .chooseReplacement me #[c1FinId, idHeadWolf] &&
    gSbaAfter1.pending == .chooseReplacement me #[c2FinId, idHeadWolf] &&
    gSbaDone.pending == .none &&
    !gSbaDone.battlefield.any (fun o => o.id == simC1.id || o.id == simC2.id) &&
    sbaMoveBatches.size == 2 && sbaMoveBatches[0]! == sbaMoveBatches[1]!
  arwenSamsonOk &&
  allRulesEventsClassified gArw1 &&
  simMoveOk &&
  allRulesEventsClassified gSimDone &&
  sbaResumeOk &&
  allRulesEventsClassified gSbaDone

#guard
  -- `fightCreatures` chains the second creature's fight damage after a replacement choice on the first.
  let gFight0 :=
    addPermanent (addPermanent gOrd0 { bear with name := "Fighter A" } me me)
      { bear with name := "Fighter B", toughness := some (.fixed 10) } opp opp
  let fighterA := (gFight0.battlefield.filter (·.name == "Fighter A"))[0]!
  let fighterB := (gFight0.battlefield.filter (·.name == "Fighter B"))[0]!
  let idFightAdd : ReplacementId := { kind := .addNoncombatDamage, object := some fighterA.id }
  let idFightMul : ReplacementId := { kind := .multiplyDamage, object := some fighterA.id }
  let gFight0 :=
    (gFight0.createEffect (.replacement {
      id := idFightAdd, source := some fighterA.id, controller := some me,
      affectedPlayer := opp, kind := .addNoncombatDamage (some fighterA.id) 2 })
      (cause := some dmgOrdCause)).createEffect
      (.replacement {
        id := idFightMul, source := some fighterA.id, controller := some me,
        affectedPlayer := opp, kind := .multiplyDamage (some fighterA.id) 2 })
      (cause := some dmgOrdCause)
  let gFightPaused := (quiet gFight0).fightCreatures (gFight0.object! fighterA.id)
    (gFight0.object! fighterB.id) (cause := some dmgOrdCause)
  let gFightDone :=
    (gFightPaused.apply opp (.chooseReplacement idFightAdd)).toOption.getD gFightPaused
  let fightBatches := gFightDone.events.filterMap (fun e =>
    match e.change with
    | .rules (.damage (.dealt ..)) => some e.batch
    | _ => none)
  let fightResumeOk :=
    gFightPaused.pending == .chooseReplacement opp #[idFightAdd, idFightMul] &&
    gFightDone.pending == .none &&
    (gFightDone.object! fighterB.id).status.damage == 8 &&
    (gFightDone.object! fighterA.id).status.damage == 2 &&
    fightBatches.size == 2 && fightBatches[0]! == fightBatches[1]!
  -- `finishEnteringAttackCard` stops on a `.counter` mod that opens `.chooseReplacement` before running `afterPermanentEnters`.
  let gEntAtk0 :=
    insertObject gOrd0 { bear with name := "Entering Striker" } me (.hand me)
  let strikerHandId :=
    ((gEntAtk0.player me).hand.filter (fun id => (gEntAtk0.object! id).name == "Entering Striker"))[0]!
  let (gEntAtk0, strikerId) :=
    (quiet gEntAtk0).putOntoBattlefield strikerHandId me (cause := some arwCause)
  let idCtrAdd : ReplacementId := { kind := .extraCounterOnPermanents, object := some strikerId }
  let idCtrMul : ReplacementId := { kind := .multiplyCountersPut, object := some strikerId }
  let gEntAtk0 :=
    (gEntAtk0.createEffect (.replacement {
      id := idCtrAdd, source := some strikerId, controller := some me,
      affectedPlayer := me, kind := .modifyCountersPut (some strikerId) (some .plusOnePlusOne) (add := 1) (mult := 1) })
      (cause := some arwCause)).createEffect
      (.replacement {
        id := idCtrMul, source := some strikerId, controller := some me,
        affectedPlayer := me, kind := .modifyCountersPut (some strikerId) (some .plusOnePlusOne) (add := 0) (mult := 2) })
      (cause := some arwCause)
  let gEntAtkPaused := gEntAtk0.finishEnteringAttackCard strikerId me "Entering Striker"
    [.counter .plusOnePlusOne 1 false, .counter .shield 1 false] .putOntoBattlefield (cause := some arwCause)
  let gEntAtkDone :=
    (gEntAtkPaused.apply me (.chooseReplacement idCtrAdd)).toOption.getD gEntAtkPaused
  let entAtkOk :=
    gEntAtkPaused.pending == .chooseReplacement me #[idCtrAdd, idCtrMul] &&
    (gEntAtkPaused.object! strikerId).status.shield == 0 &&
    gEntAtkDone.pending == .none &&
    (gEntAtkDone.object! strikerId).status.plusOnePlusOne == 4 &&
    (gEntAtkDone.object! strikerId).status.shield == 1
  fightResumeOk &&
  allRulesEventsClassified gFightDone &&
  entAtkOk &&
  allRulesEventsClassified gEntAtkDone

#guard
  -- Draw-step sub-draw pause: a `replaceDraw me 2 false` draws the first card of the draw step,
  -- then the second sub-draw pauses on competing `exceptFirst := true` replacements without restarting the first draw.
  let idDrwAll : ReplacementId := { kind := .replaceDraw, player := some me }
  let idDrwEx2 : ReplacementId := { kind := .drawTwoExceptFirstDrawStep, player := some me }
  let idDrwEx3 : ReplacementId := { kind := .drawTwoExceptFirstDrawStep, object := some ordBear.id, player := some me }
  let gDrwSub0 :=
    (((((quiet started).record (GameEvent.turnBegan started.turnNumber me)).record
      (GameEvent.stepBegan started.turnNumber .draw me)).createEffect
      (.replacement {
        id := idDrwAll, source := none, controller := some me,
        affectedPlayer := me, kind := .replaceDraw me 2 false })
      (cause := some drwSubCause)).createEffect
      (.replacement {
        id := idDrwEx2, source := none, controller := some me,
        affectedPlayer := me, kind := .replaceDraw me 2 true })
      (cause := some drwSubCause))
    |>.createEffect
      (.replacement {
        id := idDrwEx3, source := none, controller := some me,
        affectedPlayer := me, kind := .replaceDraw me 3 true })
      (cause := some drwSubCause)
  let handBeforeDrwSub := (gDrwSub0.player me).hand.size
  let gDrwSubPaused := (quiet gDrwSub0).draw me 1
  let gDrwSubDone :=
    (gDrwSubPaused.apply me (.chooseReplacement idDrwEx2)).toOption.getD gDrwSubPaused
  let drwSubResumeOk :=
    gDrwSubPaused.pending == .chooseReplacement me #[idDrwEx2, idDrwEx3] &&
    (gDrwSubPaused.player me).hand.size - handBeforeDrwSub == 1 &&
    gDrwSubDone.pending == .none &&
    (gDrwSubDone.player me).hand.size - handBeforeDrwSub == 7
  -- `commitEnteringAttackItems` pauses on an as-enters `.resolutionChoice` (`asEntersChooseOddEven`) before putting the second card onto the battlefield, keeping both in one batch.
  let oddEvenDef1 : CardDef := { bear with name := "Parity Striker 1", staticAbilities := #[.asEntersChooseOddEven] }
  let oddEvenDef2 : CardDef := { bear with name := "Parity Striker 2", staticAbilities := #[.asEntersChooseOddEven] }
  let gFraEnt0 :=
    insertObject
      (insertObject gOrd0 oddEvenDef1 me (.hand me))
      oddEvenDef2 me (.hand me)
  let pCard1 := ((gFraEnt0.player me).hand.filter (fun id => (gFraEnt0.object! id).name == "Parity Striker 1"))[0]!
  let pCard2 := ((gFraEnt0.player me).hand.filter (fun id => (gFraEnt0.object! id).name == "Parity Striker 2"))[0]!
  let item1 : EnteringAttackItem :=
    .card pCard1 me me true false #[] [] .putOntoBattlefield #[.player opp]
  let item2 : EnteringAttackItem :=
    .card pCard2 me me true false #[] [] .putOntoBattlefield #[.player opp]
  let gFraEntPaused1 :=
    (quiet gFraEnt0).commitEnteringAttackItems #[(item1, some (.player opp)), (item2, some (.player opp))]
      (cause := some arwCause)
  let gFraEntPaused2 :=
    (gFraEntPaused1.apply me (.chooseMode 0)).toOption.getD gFraEntPaused1
  let entered1Id := ((gFraEntPaused2.battlefield.filter (·.name == "Parity Striker 1"))[0]!).id
  let gFraEntDone :=
    (gFraEntPaused2.apply me (.chooseMode 1)).toOption.getD gFraEntPaused2
  let entered2Id := ((gFraEntDone.battlefield.filter (·.name == "Parity Striker 2"))[0]!).id
  let entAtkFraBatches := gFraEntDone.events.filterMap (fun e =>
    match e.change with
    | .rules (.zone (.moved ..)) => some e.batch
    | _ => none)
  let entAtkFraOk :=
    (match gFraEntPaused1.pending with
     | .chooseReplacement p cs =>
       p == me && cs.any (fun c => c.object == some entered1Id && c.kind == .asEntersChooseOdd false)
     | _ => false) &&
    !gFraEntPaused1.battlefield.any (·.name == "Parity Striker 1") &&
    (match gFraEntPaused2.pending with
     | .chooseReplacement p cs =>
       p == me && cs.any (fun c => c.object == some entered2Id && c.kind == .asEntersChooseOdd true)
     | _ => false) &&
    (gFraEntPaused2.object! entered1Id).status.chosenOdd == some false &&
    gFraEntDone.pending == .none &&
    (gFraEntDone.object! entered2Id).status.chosenOdd == some true &&
    entAtkFraBatches.size == 2 && entAtkFraBatches[0]! == entAtkFraBatches[1]!
  drwSubResumeOk &&
  allRulesEventsClassified gDrwSubDone &&
  entAtkFraOk &&
  allRulesEventsClassified gFraEntDone

#guard
  -- Life gain replacement choice (`+2` vs `*2`) and APNAP tie-breaking.
  let idAddLife : ReplacementId := { kind := .addLifeGain, object := some ordBear.id }
  let idMulLife : ReplacementId := { kind := .multiplyLifeGain, object := some ordBear.id }
  let specAddLife : ReplacementSpec :=
    { id := idAddLife, source := some ordBear.id, controller := some me,
      affectedPlayer := me, kind := .modifyLifeGain me (add := 2) (mult := 1) }
  let specMulLife : ReplacementSpec :=
    { id := idMulLife, source := some ordBear.id, controller := some me,
      affectedPlayer := me, kind := .modifyLifeGain me (add := 0) (mult := 2) }
  let gLife0 :=
    (gOrd0.createEffect (.replacement specAddLife)).createEffect
      (.replacement specMulLife)
  let lifeCause : EventCause := .oneShotEffect (some ⟨712⟩) none (some me)
  let gLifePaused := (quiet gLife0).gainLife me 3 (cause := some lifeCause)
  let gLifeAddFirst :=
    ((quiet gLifePaused).apply me (.chooseReplacement idAddLife)).toOption.getD gLifePaused
  let gLifeMulFirst :=
    ((quiet gLifePaused).apply me (.chooseReplacement idMulLife)).toOption.getD gLifePaused
  -- `dealAssignedCombatDamage` consumes `replacementOrder` per damage packet rather than leaking across blockers (CR 616.1).
  let cbtLifelinkDef : CardDef :=
    { bear with name := "Lifelink Striker", keywords := #[Keyword.lifelink] }
  let idCbtMul : ReplacementId := { kind := .multiplyDamage }
  let idCbtLifeAdd : ReplacementId := { kind := .addLifeGain, player := some me }
  let idCbtLifeMul : ReplacementId := { kind := .multiplyLifeGain, player := some me }
  let gCbt0 :=
    addPermanent
      (addPermanent
        (addPermanent (quiet miniAfterDraw) cbtLifelinkDef me me)
        { bear with name := "Second Striker" } me me)
      { bear with name := "Shield Blocker" } opp opp
  let cbtAtk1 := (gCbt0.battlefield.filter (·.name == "Lifelink Striker"))[0]!
  let cbtAtk2 := (gCbt0.battlefield.filter (·.name == "Second Striker"))[0]!
  let cbtBlk := (gCbt0.battlefield.filter (·.name == "Shield Blocker"))[0]!
  let idCbtBlkShield : ReplacementId := { kind := .shieldCounterPreventDamage, object := some cbtBlk.id }
  let gCbt1 :=
    (((((gCbt0.recordPutCounters cbtBlk.id .shield 1 (some opp)
          (cause := some (.oneShotEffect (some ⟨720⟩) none (some opp)))).createEffect
        (.replacement {
          id := idCbtMul, source := none, controller := some me,
          affectedPlayer := opp, kind := .multiplyDamage none 2 })
        (cause := some drwSubCause)).createEffect
        (.replacement {
          id := idCbtLifeAdd, source := none, controller := some me,
          affectedPlayer := me, kind := .modifyLifeGain me 2 1 })
        (cause := some drwSubCause)).createEffect
        (.replacement {
          id := idCbtLifeMul, source := none, controller := some me,
          affectedPlayer := me, kind := .modifyLifeGain me 0 2 })
        (cause := some drwSubCause)).change (.replacementOrder #[idCbtMul])).record
      (GameEvent.rules gCbt0.turnNumber (.combat (.damageAssigned false true #[
        { source := cbtAtk1.id, toCreatures := #[], toPlayer := 2 },
        { source := cbtAtk2.id, toCreatures := #[(cbtBlk.id, 2)], toPlayer := 0 }
      ])) (.turnBased (.assignCombatDamage false)))
  let gCbtPaused := (quiet gCbt1).dealAssignedCombatDamage
  let gCbtAfterDmg :=
    (gCbtPaused.apply opp (.chooseReplacement idCbtMul)).toOption.getD gCbtPaused
  let gCbtDone :=
    (gCbtAfterDmg.apply me (.chooseReplacement idCbtLifeAdd)).toOption.getD gCbtAfterDmg
  let cbtLifelinkOrderOk :=
    gCbtPaused.pending == .chooseReplacement opp #[idCbtBlkShield, idCbtMul] &&
    gCbtPaused.replacementOrder.isEmpty &&
    gCbtAfterDmg.pending == .chooseReplacement me #[idCbtLifeAdd, idCbtLifeMul] &&
    gCbtDone.pending == .none &&
    gCbtDone.replacementOrder.isEmpty &&
    (gCbt1.player opp).life - (gCbtDone.player opp).life == 4 &&
    (gCbtDone.player me).life - (gCbt1.player me).life == 12 &&
    (gCbtDone.object! cbtBlk.id).status.shield == 0 &&
    (gCbtDone.object! cbtBlk.id).status.damage == 0
  cbtLifelinkOrderOk &&
  allRulesEventsClassified gCbtDone &&
  (gLifeAddFirst.player me).life - (gOrd0.player me).life == 10 &&
  allRulesEventsClassified gLifeAddFirst &&
  (gLifeMulFirst.player me).life - (gOrd0.player me).life == 8 &&
  allRulesEventsClassified gLifeMulFirst

#guard
  let idLifeMe : ReplacementId := { kind := .addLifeGain, player := some me }
  let idLifeOpp : ReplacementId := { kind := .addLifeGain, player := some opp }
  let candMe : ReplacementCandidate :=
    (ReplacementOrPrevention.replacement {
      id := idLifeMe, affectedPlayer := me, kind := .modifyLifeGain me 1 1 }).toCandidate
  let candOpp : ReplacementCandidate :=
    (ReplacementOrPrevention.replacement {
      id := idLifeOpp, affectedPlayer := opp, kind := .modifyLifeGain opp 1 1 }).toCandidate
  let gActiveMe := gOrd0.record (GameEvent.turnBegan gOrd0.turnNumber me)
  let gActiveOpp := gOrd0.record (GameEvent.turnBegan (gOrd0.turnNumber + 1) opp)
  (gActiveMe.selectNextReplacementStep #[candOpp, candMe] #[]) == .chosen candMe #[] &&
  (gActiveOpp.selectNextReplacementStep #[candOpp, candMe] #[]) == .chosen candOpp #[]

end Part1G8


/- Phase 8 isolation (CR 611 / 613):
1. `ContinuousEffectEvent` (`created` / `expired`) and `ContinuousEffectSpec`
   evaluate Layers 1–7 (`copy`, `control`, `text`, `types` with `ObjectScope`
   dependency CR 613.8, `colors`, `abilities` add/remove, and `7a`–`7d` P/T
   sublayers `ptCda`, `ptSet`, `ptModify`, `ptSwitch`) purely from `g.activeEffects`.
2. `DelayedTrigger` (`CR 603.7`) table (`g.delayedTriggers`), including
   `.enrageAdditionalCombat` (`oneShot := true`).
3. `CounterBag` (`Status.counters` single source of truth), expanded `PlayerEvent`
   (`ringTempted`, `tookInitiative`, `completedDungeon`, `becameMonarch`,
   `ascended`, `becameDay`, `becameNight`), `CR 400.7d` cast metadata across
   `.stack -> .battlefield`, and `ContinuationFrame` stack (`g.continuations`). -/
#guard
  let g0 := addPermanent (addPermanent (quiet miniAfterDraw) bear me me) hero me me
  let b := (g0.battlefield.filter (·.name == "Event Bear"))[0]!
  let h := (g0.battlefield.filter (·.name == "Event Hero"))[0]!
  let cause8 : EventCause := .oneShotEffect (some ⟨801⟩) (some h.id) (some me)
  -- Layer 3 (text), Layer 4 (types + conditional scope CR 613.8), Layer 5 (colors),
  -- Layer 6 (abilities add/remove), and Layer 7a–7d (ptCda, ptSet, ptModify, ptSwitch):
  -- Even when 7d (`ptSwitch`), 7c (`ptModify`), and 7b (`ptSet`) are created out of
  -- sublayer order, CR 613.4 applies 7b (4/1) -> 7c (+2/+3 = 6/4 +1/+1 counter = 7/5) -> 7d (5/7).
  let gLayers :=
    (((((((g0.recordPutCounters b.id .plusOnePlusOne 1 (some me) (cause := some cause8)).createEffect
        (.layered (.objects #[b.id]) .ptSwitch .untilEndOfTurn) (cause := some cause8)).createEffect
        (.layered (.objects #[b.id]) (.ptModify 2 3) .untilEndOfTurn) (cause := some cause8)).createEffect
        (.layered (.objects #[b.id]) (.ptSet 4 1) .untilEndOfTurn) (cause := some cause8)).createEffect
        (.layered (.objects #[b.id]) (.text (.replaceCreatureType .bear .elf)) .untilEndOfTurn) (cause := some cause8)).createEffect
        (.layered (.creaturesControlledBy me) (.types .add #[.artifact] #[.construct] #[.legendary]) .untilEndOfTurn) (cause := some cause8)).createEffect
        (.layered (.objects #[b.id]) (.colors .set { blue := true }) .untilEndOfTurn) (cause := some cause8)).createEffect
        (.layered (.objects #[b.id]) (.abilities { keywords := #[Keyword.flying] } .none) .untilEndOfTurn) (cause := some cause8)
  let bAfter := gLayers.object! b.id
  let layersOk :=
    gLayers.power bAfter == 5 &&
    gLayers.toughness bAfter == 7 &&
    (gLayers.subtypes bAfter).contains .elf &&
    !(gLayers.subtypes bAfter).contains .bear &&
    (gLayers.subtypes bAfter).contains .construct &&
    gLayers.isArtifact bAfter &&
    gLayers.isLegendary bAfter &&
    gLayers.colors bAfter == ({ blue := true } : ColorSet) &&
    gLayers.hasFlying bAfter &&
    bAfter.status.counters == #[(.plusOnePlusOne, 1)]
  -- Delayed trigger `.endStepSacrifice` (CR 603.7): fires at `.end` step and removes itself (`isOneShot == true`).
  let gDelayed0 :=
    (g0.registerDelayedTrigger {
      controller := me
      source := some h
      kind := .endStepSacrifice b.id
      cause := cause8 }).record (GameEvent.stepBegan g0.turnNumber .postcombatMain g0.activePlayer)
  let gDelayed1 := (quiet gDelayed0).beginStep .end
  let delayedOk :=
    !gDelayed1.delayedTriggers.any (·.kind == .endStepSacrifice b.id) &&
    gDelayed1.stack.size == g0.stack.size + 1
  -- Expanded `PlayerEvent`s (`ringTempted`, `becameMonarch`, `gainedDesignation`) and `TurnEvent.dayNightChanged`
  let gPlEv :=
    (((((quiet g0).record (GameEvent.ringTempted g0.turnNumber me (some b.id) 1 (cause := some cause8))).record
      (GameEvent.becameMonarch g0.turnNumber me (cause := some cause8))).record
      (GameEvent.gainedDesignation g0.turnNumber me .citysBlessing (cause := some cause8))).record
      (GameEvent.rules g0.turnNumber (.turn (.dayNightChanged true)) cause8)).record
      (GameEvent.rules g0.turnNumber (.turn (.dayNightChanged false)) cause8)
  let plEvOk :=
    (gPlEv.player me).ringBearerId == some b.id &&
    (gPlEv.player me).theRingAbilities == 1 &&
    (gPlEv.player me).isMonarch &&
    (gPlEv.player me).citysBlessing &&
    !gPlEv.isNight
  -- ContinuationFrame stack (`g.continuations`): nested frame isolates scratch state and restores outer frame on pop.
  let gCont0 := (g0.change (.pushContinuationFrame {})).change (.bindStepOutcome ⟨0⟩ { chosenNumber := 7, succeeded := true })
  let gContPushed := (gCont0.change (.pushContinuationFrame {})).change (.bindStepOutcome ⟨0⟩ { chosenNumber := 99, succeeded := true })
  let readNum (g : Game) : Int := (g.currentStepEnv.find? (·.1 == ⟨0⟩)).map (·.2.chosenNumber) |>.getD 0
  let gContInner :=
    if readNum gContPushed == 99 then gContPushed.change .popContinuationFrame
    else (gContPushed.change (.bindStepOutcome ⟨0⟩ {})).change .popContinuationFrame
  let contOk :=
    readNum gCont0 == 7 &&
    readNum gContPushed == 99 &&
    readNum gContInner == 7 &&
    gContInner.continuations.size == gCont0.continuations.size
  layersOk &&
    delayedOk &&
    plEvOk &&
    contOk &&
    allRulesEventsClassified gLayers &&
    allRulesEventsClassified gDelayed1 &&
    allRulesEventsClassified gPlEv

/- Extra-turn cause alignment when a lost player's extra turn is skipped
(CR 500.7 / 800.4k): `pendingExtraCauses` pops alongside `extraTurns` so the
surviving player's extra turn inherits its own cause, not the skipped player's. -/
#guard
  let opp : PlayerId := ⟨1⟩
  let g0 := quiet miniAfterDraw
  let causeMe1 : EventCause := .oneShotEffect (some ⟨901⟩) none (some me)
  let causeMe2 : EventCause := .oneShotEffect (some ⟨902⟩) none (some me)
  let causeOpp : EventCause := .oneShotEffect (some ⟨903⟩) none (some opp)
  let forbidPowerUp : RuleModification := .player (.forbidAbilityActivation .any .powerUp)
  let gQueued :=
    (((g0.record (GameEvent.extraTurnAdded g0.turnNumber me .current (rule? := some forbidPowerUp) (cause := causeMe1))).record
        (GameEvent.extraTurnAdded g0.turnNumber me .current (rule? := some forbidPowerUp) (cause := causeMe2))).record
        (GameEvent.extraTurnAdded g0.turnNumber opp .current (rule? := some forbidPowerUp) (cause := causeOpp))).record
        (GameEvent.playerLost g0.turnNumber opp .effect (cause := some causeMe1))
  let gExtra1 := gQueued.startNextTurn
  let powerUpsCause? (g : Game) : Option EventCause :=
    g.events.findSomeRev? fun e =>
      match e.change with
      | .rules (.continuousEffect (.created _ .powerUpsForbiddenThisTurn)) => e.cause?
      | _ => none
  let gExtra2 := (gExtra1.clearEOT).startNextTurn
  gQueued.extraTurnPlayers == #[opp, me, me] &&
    gExtra1.activePlayer == me &&
    gExtra1.extraTurnPlayers == #[me] &&
    powerUpsCause? gExtra1 == some causeMe2 &&
    gExtra2.activePlayer == me &&
    gExtra2.extraTurns.isEmpty &&
    powerUpsCause? gExtra2 == some causeMe1 &&
    allRulesEventsClassified gExtra2

/- `.untilEndOfNextTurnOf` play permissions and control effects (CR 514.2 /
611.2a): `.turnBased .cleanupClear` events emitted during the creation turn's
cleanup step (and any CR 514.3a extra cleanup or an opponent's turn) do not
count as a turn of `p` beginning, so both last until cleanup of `p`'s next turn. -/
#guard
  let opp : PlayerId := ⟨1⟩
  let g0 := addPermanent (addPermanent (quiet miniAfterDraw) bear opp opp) hero me me
  let b := (g0.battlefield.filter (·.name == "Event Bear"))[0]!
  let h := (g0.battlefield.filter (·.name == "Event Hero"))[0]!
  let causeNext : EventCause := .oneShotEffect (some ⟨910⟩) (some h.id) (some me)
  let (g1, exId) := g0.move h.id .exile none (cause := some causeNext)
  let gInit :=
    (((g1.changeControl (g1.object! b.id) me (turnEndsLeft := 2)).createEffect
        (.playPermission exId { player := me } (turnEnds := 2)) (cause := some causeNext)).createEffect
        (.keywordsUntilEot b.id #[Keyword.haste]) (cause := some causeNext)).record
        (GameEvent.damageMarked g1.turnNumber b.id 1 (cause := causeNext))
  let hasPlayPerm (g : Game) : Bool :=
    g.activeEffects.any fun (_, s) =>
      match s with
      | .permission p (.playFromExile oid _) _ => p == some me && oid == exId
      | _ => false
  -- Turn 1 cleanup (emits `.cleanupClear` events from haste expiration and marked damage)
  let gClean1 := gInit.clearEOT
  let hadCleanupClear := gClean1.events.any (fun e => e.cause? == some (.turnBased .cleanupClear))
  -- Second CR 514.3a cleanup in Turn 1
  let gClean1b := gClean1.clearEOT
  -- Advance to `opp`'s turn and run `opp`'s cleanup
  let gOppTurn := gClean1b.startNextTurn
  let gOppClean := gOppTurn.clearEOT
  -- Advance to `me`'s next turn (`TurnEvent.turnBegan me false` recorded)
  let gMeNext := gOppClean.startNextTurn
  -- Cleanup of `me`'s next turn finally expires both
  let gMeNextClean := gMeNext.clearEOT
  hadCleanupClear &&
    !gClean1.hasHaste (gClean1.object! b.id) &&
    gClean1.controllerOf (gClean1.object! b.id) == some me &&
    gClean1.controlTurnEndsLeft (gClean1.object! b.id) == 2 &&
    hasPlayPerm gClean1 &&
    gClean1b.controllerOf (gClean1b.object! b.id) == some me &&
    hasPlayPerm gClean1b &&
    gOppTurn.activePlayer == opp &&
    gOppClean.controllerOf (gOppClean.object! b.id) == some me &&
    gOppClean.controlTurnEndsLeft (gOppClean.object! b.id) == 2 &&
    hasPlayPerm gOppClean &&
    gMeNext.activePlayer == me &&
    gMeNext.controllerOf (gMeNext.object! b.id) == some me &&
    gMeNext.controlTurnEndsLeft (gMeNext.object! b.id) == 1 &&
    hasPlayPerm gMeNext &&
    gMeNextClean.controllerOf (gMeNextClean.object! b.id) == some opp &&
    gMeNextClean.controlTurnEndsLeft (gMeNextClean.object! b.id) == 0 &&
    !hasPlayPerm gMeNextClean

/- Layer 4 CR 613.7 timestamp order and CR 613.8 dependency ordering:
1. Later object-scoped `.set` overrides an earlier `.creaturesControlledBy`
   type-adding effect without re-adding the overwritten type.
2. Earlier `.creaturesControlledBy` waits for a later `.additionalCreature` on
   a noncreature permanent (CR 613.8) and then applies to it.
3. `.notACreature`, `.returnedAsArtifact`, and `.onlyFoodArtifact` apply at
   their own timestamps instead of overriding later type/subtype additions. -/
#guard
  let shrineDef : CardDef := enchantment "Event Shrine" ManaCost.empty ""
  let g0 := addPermanent (addPermanent (addPermanent (quiet miniAfterDraw) bear me me) hero me me) shrineDef me me
  let b := (g0.battlefield.filter (·.name == "Event Bear"))[0]!
  let h := (g0.battlefield.filter (·.name == "Event Hero"))[0]!
  let s := (g0.battlefield.filter (·.name == "Event Shrine"))[0]!
  let c1 : EventCause := .oneShotEffect (some ⟨921⟩) none (some me)
  let c2 : EventCause := .oneShotEffect (some ⟨922⟩) none (some me)
  -- 1 & 2: earlier team artifact grant, then `b` becomes Enchantment Creature — God, and `s` becomes a creature
  let gSetOverride :=
    (((g0.createEffect
        (.layered (.creaturesControlledBy me) (.types .add #[.artifact] #[.construct] #[]) .untilEndOfTurn)
        (cause := some c1)).createEffect
        (.layered (.objects #[b.id]) (.types .set #[.enchantment, .creature] #[.god] #[.legendary]) .untilEndOfTurn)
        (cause := some c2)).createEffect
        (.additionalCreature s.id true) (cause := some c2))
  let bSet := gSetOverride.object! b.id
  let hSet := gSetOverride.object! h.id
  let sSet := gSetOverride.object! s.id
  let setAndDepOk :=
    gSetOverride.types bSet == #[.enchantment, .creature] &&
    !gSetOverride.isArtifact bSet &&
    gSetOverride.subtypes bSet == #[.god] &&
    gSetOverride.isLegendary bSet &&
    gSetOverride.isArtifact hSet &&
    (gSetOverride.subtypes hSet).contains .construct &&
    gSetOverride.isEnchantment sSet &&
    gSetOverride.isCreature sSet &&
    gSetOverride.isArtifact sSet &&
    (gSetOverride.subtypes sSet).contains .construct
  -- 3a: `.notACreature` / `.returnedAsArtifact` vs later `.additionalCreature`
  let gNotThenAdd :=
    ((g0.createEffect (.notACreature b.id) (cause := some c1)).createEffect
      (.additionalCreature b.id true) (cause := some c2))
  let gAddThenNot :=
    ((g0.createEffect (.additionalCreature s.id true) (cause := some c1)).createEffect
      (.notACreature s.id) (cause := some c2))
  let gRetThenAdd :=
    ((g0.createEffect (.returnedAsArtifact h.id) (cause := some c1)).createEffect
      (.additionalCreature h.id true) (cause := some c2))
  -- 3b: `.onlyFoodArtifact` vs `.additionalSubtype`
  let gFoodThenTreasure :=
    ((g0.createEffect (.onlyFoodArtifact b.id) (cause := some c1)).createEffect
      (.additionalSubtype b.id .treasure) (cause := some c2))
  let gTreasureThenFood :=
    ((g0.createEffect (.additionalSubtype b.id .treasure) (cause := some c1)).createEffect
      (.onlyFoodArtifact b.id) (cause := some c2))
  setAndDepOk &&
    gNotThenAdd.isCreature (gNotThenAdd.object! b.id) &&
    !gAddThenNot.isCreature (gAddThenNot.object! s.id) &&
    gRetThenAdd.isCreature (gRetThenAdd.object! h.id) &&
    gRetThenAdd.isArtifact (gRetThenAdd.object! h.id) &&
    gFoodThenTreasure.types (gFoodThenTreasure.object! b.id) == #[.artifact] &&
    gFoodThenTreasure.subtypes (gFoodThenTreasure.object! b.id) == #[.food, .treasure] &&
    gTreasureThenFood.subtypes (gTreasureThenFood.object! b.id) == #[.food] &&
    allRulesEventsClassified gSetOverride

/- Layer 6 CR 613.1f / 613.7c / 613.7e keyword-counter and ability-loss ordering:
1. Keyword counters (including `flying`, `shadow`, `deathtouch`, `lifelink`,
   `trample`, `indestructible`) placed BEFORE `.losesAbilitiesUntilEot` or
   BEFORE attaching a loses-abilities Aura are stripped.
2. Keyword counters placed AFTER ability loss grant their keywords while earlier
   printed and counter keywords remain lost.
3. Placing another counter of an earlier kind AFTER ability loss refreshes that
   counter kind's timestamp (CR 613.7c) and restores only that keyword. -/
namespace Part1G13

private def wingedDef : CardDef :=
  creature "WingedGuard" ManaCost.empty #[.bird] 2 2 (keywords := #[Keyword.vigilance])

private def freezeAura : CardDef :=
  { (enchantment "FreezeAura" ManaCost.empty "") with
    subtypes := #[.aura]
    staticAbilities := #[.enchantedLosesAbilitiesCantUntap] }

private def g0 := addPermanent (addPermanent (quiet miniAfterDraw) wingedDef me me) freezeAura me me

private def w := (g0.battlefield.filter (·.name == "WingedGuard"))[0]!

private def c1 : EventCause := .oneShotEffect (some ⟨931⟩) none (some me)

private def c2 : EventCause := .oneShotEffect (some ⟨932⟩) none (some me)

-- Put counters first, then lose all abilities until EOT
private def gCountersFirst :=
  (((((((g0.recordPutCounters w.id .flying 1 (some me) (cause := some c1)).recordPutCounters
      w.id .shadow 1 (some me) (cause := some c1)).recordPutCounters
      w.id .deathtouch 1 (some me) (cause := some c1)).recordPutCounters
      w.id .lifelink 1 (some me) (cause := some c1)).recordPutCounters
      w.id .trample 1 (some me) (cause := some c1)).recordPutCounters
      w.id .indestructible 1 (some me) (cause := some c1)).createEffect
      (.losesAbilitiesUntilEot w.id) (cause := some c2))

#guard
  let wLost := gCountersFirst.object! w.id
  let strippedOk :=
    !gCountersFirst.hasVigilance wLost &&
    !gCountersFirst.hasFlying wLost &&
    !gCountersFirst.hasShadow wLost &&
    !gCountersFirst.hasDeathtouch wLost &&
    !gCountersFirst.hasLifelink wLost &&
    !gCountersFirst.hasTrample wLost &&
    !gCountersFirst.hasIndestructible wLost &&
    gCountersFirst.effectiveKeywords wLost == (#[] : Array KeywordAbility)
  strippedOk

#guard
  let aura := (g0.battlefield.filter (·.name == "FreezeAura"))[0]!
  let c3 : EventCause := .oneShotEffect (some ⟨933⟩) none (some me)
  -- Refresh `.flying` counter timestamp (CR 613.7c) and add new `.haste` counter after ability loss
  let gRefreshed :=
    (gCountersFirst.recordPutCounters w.id .flying 1 (some me) (cause := some c3)).recordPutCounters
      w.id .haste 1 (some me) (cause := some c3)
  let wRef := gRefreshed.object! w.id
  let refreshedOk :=
    gRefreshed.hasFlying wRef &&
    gRefreshed.hasHaste wRef &&
    !gRefreshed.hasVigilance wRef &&
    !gRefreshed.hasShadow wRef &&
    !gRefreshed.hasDeathtouch wRef &&
    !gRefreshed.hasLifelink wRef &&
    !gRefreshed.hasTrample wRef &&
    !gRefreshed.hasIndestructible wRef &&
    (let ek := gRefreshed.effectiveKeywords wRef
     KeywordAbility.hasFlying ek && KeywordAbility.hasHaste ek && ek.size == 2)
  -- Attached loses-abilities Aura ordering (CR 613.7e vs 613.7c):
  -- Counter before attachment is stripped; counter after attachment applies.
  let gBeforeAura :=
    ((g0.recordPutCounters w.id .deathtouch 1 (some me) (cause := some c1)).record
      (GameEvent.attached g0.turnNumber (g0.snapshot aura) w.id (cause := c2))).recordPutCounters
      w.id .lifelink 1 (some me) (cause := some c3)
  let wAura := gBeforeAura.object! w.id
  let auraOk :=
    !gBeforeAura.hasVigilance wAura &&
    !gBeforeAura.hasDeathtouch wAura &&
    gBeforeAura.hasLifelink wAura &&
    gBeforeAura.effectiveKeywords wAura == #[Keyword.lifelink]
  refreshedOk &&
  allRulesEventsClassified gRefreshed &&
  auraOk &&
  allRulesEventsClassified gBeforeAura

end Part1G13


/- Layer 6 CR 613.1f / 613.7 timestamp ordering for `triggeredAbilities`,
`matchTriggers` (including subtype-enter and combat-damage token arms),
`hasCantBeBlocked` (Bilbo's Ring and My Precious), and `prowessTriggers`
(printed and Equipment-granted prowess). -/
namespace Part1G14

private def c1 : EventCause := .oneShotEffect (some ⟨941⟩) none (some me)

private def c2 : EventCause := .oneShotEffect (some ⟨942⟩) none (some me)

private def c3 : EventCause := .oneShotEffect (some ⟨943⟩) none (some me)

#guard
  let c4 : EventCause := .oneShotEffect (some ⟨944⟩) none (some me)
  -- 1. Triggered abilities (printed, granted, attached Equipment, subtype-enter, combat-damage token)
  let subEnterAb : TriggeredAbility := .onThisOrAnotherSubtypeEntersCreateTokens "Dwarf" .treasure 1
  let combatTokAb : TriggeredAbility := .onSubtypeYouControlCombatDamageCreateTokens "Dwarf" .treasure 2
  let preGrantAb : TriggeredAbility :=
    TriggeredAbility.ofPattern .thisAttacks (Instruction.drawFixed 1)
  let postGrantAb : TriggeredAbility :=
    TriggeredAbility.ofPattern .thisAttacks (Instruction.gainLifeFixed 2)
  let captainDef : CardDef :=
    creature "DwarfCaptain" ManaCost.empty #[.dwarf] 2 2
      (triggeredAbilities := #[.onAttackScry 1, subEnterAb, combatTokAb])
  let strikerDef : CardDef :=
    creature "DwarfStriker" ManaCost.empty #[.dwarf] 2 2
  let kitesailDef : CardDef :=
    { name := "Test Kitesail"
      types := #[.artifact]
      subtypes := #[.equipment]
      staticAbilities := #[.equippedGetsFlyingAndAttackGainLife] }
  let gT0 :=
    addPermanent
      (addPermanent
        (addPermanent (quiet miniAfterDraw) captainDef me me)
        strikerDef me me)
      kitesailDef me me
  let cap := (gT0.battlefield.filter (·.name == "DwarfCaptain"))[0]!
  let striker := (gT0.battlefield.filter (·.name == "DwarfStriker"))[0]!
  let kitesail := (gT0.battlefield.filter (·.name == "Test Kitesail"))[0]!
  let gEquippedAndGranted :=
    ((gT0.record (GameEvent.attached gT0.turnNumber (gT0.snapshot kitesail) cap.id (cause := c1))).createEffect
      (.grantedTriggered cap.id preGrantAb false) (cause := some c1)).createEffect
      (.grantedTriggered cap.id (.onEnterDraw 1) true) (cause := some c1)
  let beforeTriggerCount := (gEquippedAndGranted.triggeredAbilities (gEquippedAndGranted.object! cap.id)).size
  let gCapLost :=
    gEquippedAndGranted.createEffect (.losesAbilitiesUntilEot cap.id) (cause := some c2)
  let capLostEmpty := (gCapLost.triggeredAbilities (gCapLost.object! cap.id)).isEmpty
  -- Attacking while abilities are lost queues 0 triggers (neither printed, pre-grant, nor Kitesail)
  let atkEv :=
    GameEvent.attackersDeclared gCapLost.turnNumber me
      #[(gCapLost.snapshot (gCapLost.object! cap.id), .player ⟨1⟩)] (cause := some c3)
  let gAtkLost := gCapLost.record atkEv
  -- Dwarf token created OR nontoken Dwarf moved onto battlefield while abilities are lost queues 0 triggers
  let (gEnterTokLost, _) := gCapLost.createToken me strikerDef (cause := some c3)
  let gEnterMoveLost := addPermanent gCapLost strikerDef me me
  -- Striker dealing combat damage to player or battle while DwarfCaptain lost abilities queues 0 triggers
  let strikeSnap := gCapLost.snapshot (gCapLost.object! striker.id)
  let gDmgPlayerLost :=
    gCapLost.record (GameEvent.damagedPlayer gCapLost.turnNumber strikeSnap ⟨1⟩ 2 true (cause := c3))
  let battleSnap : EventObject := { name := "TestBattle", owner := ⟨1⟩, zone := .battlefield }
  let gDmgBattleLost :=
    gCapLost.record
      (GameEvent.rules gCapLost.turnNumber
        (.damage (.dealt #[{ source := strikeSnap, recipient := .battle battleSnap, amount := 2, combat := true }]))
        c3)
  -- Post-removal grant and post-removal re-attachment ARE retained and DO fire
  let gPostGrant :=
    (gCapLost.createEffect (.grantedTriggered cap.id postGrantAb true) (cause := some c3)).record
      (GameEvent.attached gCapLost.turnNumber (gCapLost.snapshot (gCapLost.object! kitesail.id)) cap.id (cause := c4))
  let postTriggers := gPostGrant.triggeredAbilities (gPostGrant.object! cap.id)
  let gAtkPost :=
    gPostGrant.record
      (GameEvent.attackersDeclared gPostGrant.turnNumber me
        #[(gPostGrant.snapshot (gPostGrant.object! cap.id), .player ⟨1⟩)] (cause := some c4))
  let triggersOk :=
    beforeTriggerCount == 6 &&
    capLostEmpty &&
    gAtkLost.waitingTriggers.isEmpty &&
    gEnterTokLost.waitingTriggers.isEmpty &&
    gEnterMoveLost.waitingTriggers.isEmpty &&
    gDmgPlayerLost.waitingTriggers.isEmpty &&
    gDmgBattleLost.waitingTriggers.isEmpty &&
    postTriggers.size == 2 &&
    postTriggers.contains postGrantAb &&
    gAtkPost.waitingTriggers.size == 2
  triggersOk &&
  allRulesEventsClassified gAtkPost

#guard
  -- 2. `hasCantBeBlocked` with Bilbo's Ring and My Precious
  let ringDef : CardDef :=
    { name := "Test Ring"
      types := #[.artifact]
      subtypes := #[.equipment]
      staticAbilities := #[.equippedHexproofUnblockableDuringYourTurn] }
  let preciousDef : CardDef :=
    { name := "Test Precious"
      types := #[.artifact]
      subtypes := #[.equipment]
      staticAbilities := #[.equippedCreatureHasKeywordsAndCantBeBlocked #[Keyword.hexproof]] }
  let gEq0 :=
    addPermanent
      (addPermanent
        (addPermanent (quiet miniAfterDraw) bear me me)
        ringDef me me)
      preciousDef me me
  let host := (gEq0.battlefield.filter (·.name == "Event Bear"))[0]!
  let ring := (gEq0.battlefield.filter (·.name == "Test Ring"))[0]!
  let precious := (gEq0.battlefield.filter (·.name == "Test Precious"))[0]!
  let gRingPre :=
    gEq0.record (GameEvent.attached gEq0.turnNumber (gEq0.snapshot ring) host.id (cause := c1))
  let gRingLost :=
    gRingPre.createEffect (.losesAbilitiesUntilEot host.id) (cause := some c2)
  let gRingRe :=
    gRingLost.record (GameEvent.attached gRingLost.turnNumber (gRingLost.snapshot (gRingLost.object! ring.id)) host.id (cause := c3))
  let gPrecPre :=
    gEq0.record (GameEvent.attached gEq0.turnNumber (gEq0.snapshot precious) host.id (cause := c1))
  let gPrecLost :=
    gPrecPre.createEffect (.losesAbilitiesUntilEot host.id) (cause := some c2)
  let gPrecRe :=
    gPrecLost.record (GameEvent.attached gPrecLost.turnNumber (gPrecLost.snapshot (gPrecLost.object! precious.id)) host.id (cause := c3))
  let unblockableOk :=
    gRingPre.hasCantBeBlocked (gRingPre.object! host.id) &&
    gRingPre.hasHexproof (gRingPre.object! host.id) &&
    !gRingLost.hasCantBeBlocked (gRingLost.object! host.id) &&
    !gRingLost.hasHexproof (gRingLost.object! host.id) &&
    gRingRe.hasCantBeBlocked (gRingRe.object! host.id) &&
    gRingRe.hasHexproof (gRingRe.object! host.id) &&
    gPrecPre.hasCantBeBlocked (gPrecPre.object! host.id) &&
    gPrecPre.hasHexproof (gPrecPre.object! host.id) &&
    !gPrecLost.hasCantBeBlocked (gPrecLost.object! host.id) &&
    !gPrecLost.hasHexproof (gPrecLost.object! host.id) &&
    gPrecRe.hasCantBeBlocked (gPrecRe.object! host.id) &&
    gPrecRe.hasHexproof (gPrecRe.object! host.id)
  unblockableOk &&
  allRulesEventsClassified gRingRe &&
  allRulesEventsClassified gPrecRe

#guard
  -- 3. `prowessTriggers` with printed prowess and Wizard's Staff
  let mageDef : CardDef :=
    { (creature "ProwessMage" ManaCost.empty #[.wizard] 1 2 (keywords := #[Keyword.prowess])) with
      keywords := #[Keyword.prowess] }
  let staffDef : CardDef :=
    { name := "Test Staff"
      types := #[.artifact]
      subtypes := #[.equipment]
      staticAbilities := #[.equippedCreatureHasKeywords #[Keyword.prowess]] }
  let gPw0 :=
    addPermanent (addPermanent (quiet miniAfterDraw) mageDef me me) staffDef me me
  let mage := (gPw0.battlefield.filter (·.name == "ProwessMage"))[0]!
  let staff := (gPw0.battlefield.filter (·.name == "Test Staff"))[0]!
  let gPwPre :=
    gPw0.record (GameEvent.attached gPw0.turnNumber (gPw0.snapshot staff) mage.id (cause := c1))
  let gPwLost :=
    gPwPre.createEffect (.losesAbilitiesUntilEot mage.id) (cause := some c2)
  let gPwRe :=
    gPwLost.record (GameEvent.attached gPwLost.turnNumber (gPwLost.snapshot (gPwLost.object! staff.id)) mage.id (cause := c3))
  let prowessOk :=
    (gPwPre.prowessTriggers (gPwPre.object! mage.id)).size == 2 &&
    (gPwLost.prowessTriggers (gPwLost.object! mage.id)).isEmpty &&
    !KeywordAbility.hasProwess (gPwLost.effectiveKeywords (gPwLost.object! mage.id)) &&
    (gPwRe.prowessTriggers (gPwRe.object! mage.id)).size == 1 &&
    KeywordAbility.hasProwess (gPwRe.effectiveKeywords (gPwRe.object! mage.id))
  prowessOk &&
  allRulesEventsClassified gPwRe

end Part1G14

end Mtg.Engine.EventTests
