import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

/- Phase 5.1 isolation: `TurnEvent` and `applyTurnEvent` drive `turnNumber`,
`activePlayer`, `step`, `isNight`, `extraTurns` (CR 500.7 LIFO), and
`additionalCombatPhases` (CR 500.8). Step/phase/turn transitions emit
`stepEnded`, `phaseEnded`, `phaseBegan`, `stepBegan`, `turnEnded`, and
`turnBegan`. -/
#guard
  let g0 := quiet miniAfterDraw
  -- Extra turns LIFO (CR 500.7) and extra combat phase (CR 500.8)
  let g1 :=
    (g0.record (GameEvent.extraTurnAdded g0.turnNumber me .current
      (cause := .oneShotEffect (some ⟨97⟩) none (some me)))).record
      (GameEvent.extraTurnAdded g0.turnNumber opp .current
        (cause := .oneShotEffect (some ⟨98⟩) none (some me)))
  let g2 := g1.record (GameEvent.extraPhaseAdded g1.turnNumber .combat .current
    (cause := .oneShotEffect (some ⟨99⟩) none (some me)))
  let g3 := g2.record (GameEvent.turnBegan (g2.turnNumber + 1) opp (extra := true))
  let g4 := (g3.record (GameEvent.stepBegan g3.turnNumber .endOfCombat opp)).record
    (GameEvent.phaseBegan g3.turnNumber .combat)
  let g5 := g4.applyChange (.rules (.turn (.dayNightChanged true)))
  -- Step advance across phase boundary (draw -> precombatMain)
  let gStep := (quiet (miniAfterDraw.record (GameEvent.stepBegan miniAfterDraw.turnNumber .draw miniAfterDraw.activePlayer))).advanceStep
  let turnEvents := gStep.events.filterMap (fun e =>
    match e.change with
    | .rules (.turn te) => some te
    | _ => none)
  g1.extraTurnPlayers == #[opp, me] &&
    g2.additionalCombatPhases == g0.additionalCombatPhases + 1 &&
    g3.turnNumber == g0.turnNumber + 1 &&
    g3.activePlayer == opp &&
    !g3.isFirstTurn &&
    g3.extraTurnPlayers == #[me] &&
    g4.additionalCombatPhases == g0.additionalCombatPhases &&
    g5.isNight &&
    turnEvents.contains (.stepEnded .draw) &&
    turnEvents.contains (.phaseEnded .beginning) &&
    turnEvents.contains (.phaseBegan .precombatMain) &&
    turnEvents.contains (.stepBegan .precombatMain me) &&
    allRulesEventsClassified g1 &&
    allRulesEventsClassified g2 &&
    allRulesEventsClassified gStep

/- Phase 5.2 isolation: `CombatEvent` (`attackersDeclared`, `becameAttacking`,
`blockersDeclared`, `becameBlocked`, `remainedUnblocked`, `damageAssigned`,
`removedFromCombat`) and `AttackTarget` (`player`, `planeswalker`, `battle`).
Verifies that `declareAttackers` batches `attackersDeclared` and non-vigilance
`PermanentEvent.tapped` under one `BatchId`, and that 508.4 `becameAttacking`
sets `attacking := true` and `attackingTarget` without firing "whenever …
attacks" triggers (CR 508.3a). -/
namespace Part1G2

private def attackWatcher : CardDef :=
  { (creature "Attack Watcher" ManaCost.empty #[.hero] 2 2) with
    triggeredAbilities := #[TriggeredAbility.ofPattern .creatureYouControlAttacks (Instruction.drawFixed 1)] }

private def oppWalker : CardDef :=
  { name := "Opp Walker"
    types := #[.planeswalker]
    subtypes := #[.jace]
    loyalty := some 4 }

private def g0 :=
  let g := addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw attackWatcher me me) bear me me) hero me me) oppWalker opp opp
  let g := addPermanent g bear opp opp
  let g := (g.record (GameEvent.stepBegan g.turnNumber .declareAttackers g.activePlayer)).change (.pending .declareAttackers)
  quiet g

private def bMe := (g0.battlefield.filter (fun o => o.name == bear.name && g0.controlledBy o me))[0]!

private def hMe := (g0.battlefield.filter (fun o => o.name == hero.name && g0.controlledBy o me))[0]!

private def pwOpp := (g0.battlefield.filter (·.name == "Opp Walker"))[0]!

-- 2. declareAttackers with bMe attacking opp
private def gAtk :=
  match g0.declareAttackers me #[bMe.id] (each := #[some opp]) with
  | .ok g => g
  | .error _ => g0

-- Andúril (ruling 181): when multiple legal attack targets exist (opp and pwOpp),
-- each Spirit token is asked separately before entering and may attack a different target.
private def gAnduril0 := (quiet g0).createAndMarkTokensAttacking me .spirit 2 true true (some hMe.id)

private def gAnduril1 :=
  match gAnduril0.apply me (.chooseMode 1) with
  | .ok g1 => g1
  | .error _ => gAnduril0

private def gAnduril2 :=
  match gAnduril1.apply me (.chooseMode 0) with
  | .ok g2 => g2
  | .error _ => gAnduril1

private def andurilCreatedTargets := gAnduril2.events.filterMap (fun e =>
  match e.change with
  | .rules (.zone (.created obj _)) => some (obj.attacking, obj.attackingTarget, e.batch)
  | _ => none)

#guard
  -- 1. 508.4 becameAttacking (targeting planeswalker) does NOT fire attack triggers
  let gBecame := g0.record (GameEvent.becameAttacking g0.turnNumber (g0.snapshot hMe) (.planeswalker pwOpp.id)
    (cause := .oneShotEffect (some ⟨77⟩) none (some me)))
  let hAfterBecame := gBecame.object! hMe.id
  let becameEvents := gBecame.events.filter (fun e =>
    match e.change with
    | .rules (.combat (.becameAttacking c (.planeswalker pid))) =>
      c.id == some hMe.id && pid == pwOpp.id
    | _ => false)
  let bAfterAtk := gAtk.object! bMe.id
  let atkCombatAndTap := gAtk.events.filter (fun e =>
    match e.change with
    | .rules (.combat (.attackersDeclared _ _)) => true
    | .rules (.permanent (.tapped o _)) => o.id == some bMe.id
    | _ => false)
  hAfterBecame.status.attacking &&
  allRulesEventsClassified gBecame &&
  hAfterBecame.status.attackingTarget == some (AttackTarget.planeswalker pwOpp.id) &&
  !gBecame.declaredAsAttackerThisTurn hAfterBecame.id &&
  gBecame.defendingPlayerOf hAfterBecame == opp &&
  becameEvents.size == 1 &&
  gBecame.waitingTriggers.isEmpty &&
  bAfterAtk.status.attacking &&
  allRulesEventsClassified gAtk &&
  bAfterAtk.status.attackingTarget == some (AttackTarget.player opp) &&
  gAtk.declaredAsAttackerThisTurn bAfterAtk.id &&
  atkCombatAndTap.size == 2 &&
  atkCombatAndTap[0]!.batch == atkCombatAndTap[1]!.batch &&
  atkCombatAndTap[0]!.cause? == some (.turnBased .declareAttackers) &&
  !gAtk.stack.isEmpty

#guard
  let bOpp := (g0.battlefield.filter (fun o => o.name == bear.name && g0.controlledBy o opp))[0]!
  -- 3. declareBlockers with bOpp blocking bMe while hMe (made attacking) remains unblocked
  let gBothAtk := (quiet gAtk).record (GameEvent.becameAttacking gAtk.turnNumber (gAtk.snapshot (gAtk.object! hMe.id)) (.player opp)
    (cause := .oneShotEffect (some ⟨78⟩) none (some me)))
  let gToBlk := quiet ((gBothAtk.record (GameEvent.stepBegan gBothAtk.turnNumber .declareBlockers gBothAtk.activePlayer)).changes #[
    .pending .declareBlockers,
    .blockersQueue #[opp]
  ])
  let gBlk :=
    match gToBlk.declareBlockers opp #[(bOpp.id, bMe.id)] with
    | .ok g => g
    | .error _ => gToBlk
  let hasBlockersDeclared := gBlk.events.any (fun e =>
    match e.change with
    | .rules (.combat (.blockersDeclared p decls)) =>
      p == opp && decls.any (fun (b, aid) => b.id == some bOpp.id && aid == bMe.id)
    | _ => false)
  let hasBecameBlocked := gBlk.events.any (fun e =>
    match e.change with
    | .rules (.combat (.becameBlocked a bids)) =>
      a.id == some bMe.id && bids == #[bOpp.id]
    | _ => false)
  let hasRemainedUnblocked := gBlk.events.any (fun e =>
    match e.change with
    | .rules (.combat (.remainedUnblocked a)) => a.id == some hMe.id
    | _ => false)
  -- 4. CombatEvent.removedFromCombat clears combat status
  let gRem := (quiet gBlk).removeFromCombat (gBlk.object! bMe.id)
    (cause := some (.oneShotEffect (some ⟨79⟩) none (some me)))
  let bAfterRem := gRem.object! bMe.id
  let bOppAfterRem := gRem.object! bOpp.id
  hasBlockersDeclared &&
  allRulesEventsClassified gBlk &&
  hasBecameBlocked &&
  hasRemainedUnblocked &&
  (gBlk.object! bMe.id).status.blocked &&
  (gBlk.object! bOpp.id).status.blocking == #[bMe.id] &&
  !bAfterRem.status.attacking &&
  allRulesEventsClassified gRem &&
  bAfterRem.status.attackingTarget.isNone &&
  !bAfterRem.status.blocked &&
  !bOppAfterRem.status.blocking.isEmpty &&
  (gRem.creaturesBlockedBy bOppAfterRem).isEmpty &&
  (gRem.blockersOf bMe.id).isEmpty

#guard
  -- 5. Entering attacking (default defendingPlayer vs planeswalker target via Sneak / tokens)
  let gEnter0 := insertObject (quiet g0) bear me (.graveyard me)
  let gyBearId := (gEnter0.objects.filter (fun o => o.name == bear.name && o.zone == .graveyard me))[0]!.id
  let (gEnterDefault, enteredDefId) := gEnter0.putOntoBattlefield gyBearId me (attacking := true)
    (cause := some (.oneShotEffect (some ⟨80⟩) none (some me)))
  let enteredDefMovedTarget := gEnterDefault.events.findSome? (fun e =>
    match e.change with
    | .rules (.zone (.moved _ after _ .battlefield _ _ _ _)) =>
      if after.id == some enteredDefId then after.attackingTarget else none
    | _ => none)
  let enteredDefBecameTarget := gEnterDefault.events.findSome? (fun e =>
    match e.change with
    | .rules (.combat (.becameAttacking c tgt)) =>
      if c.id == some enteredDefId then some tgt else none
    | _ => none)
  let gSneak0 :=
    let g := (quiet g0).record (GameEvent.becameAttacking g0.turnNumber (g0.snapshot hMe) (.planeswalker pwOpp.id)
      (cause := .oneShotEffect (some ⟨81⟩) none (some me)))
    let g := insertObject g bear me .stack (some me) {}
    let spId := (g.objects.filter (fun o => o.name == bear.name && o.zone == .stack))[0]!.id
    let g := g.putStackEntry me spId
    (g.record (GameEvent.stepBegan g.turnNumber .declareBlockers g.activePlayer)).change (.pending .none)
  let sneakSpellId := gSneak0.stack.back!.objectId
  let gSneak1 :=
    match gSneak0.paySneak me sneakSpellId hMe.id with
    | .ok g => g.resolveTop
    | .error _ => gSneak0
  let sneakEntered? := gSneak1.battlefield.find? (fun o =>
    o.name == bear.name && gSneak1.controlledBy o me && o.id != bMe.id)
  let gTokPw := (quiet g0).createKindTokens me .spirit 1 (tapped := true)
    (attacking := true) (attackingTarget := some (.planeswalker pwOpp.id))
    (cause := some (.oneShotEffect (some ⟨82⟩) none (some me)))
  let tokPw? := gTokPw.battlefield.find? (·.printed.isToken)
  let andurilSpirits := gAnduril2.battlefield.filter (·.printed.isToken)
  (gEnterDefault.object! enteredDefId).status.attackingTarget == some (AttackTarget.player gEnterDefault.defendingPlayer) &&
  allRulesEventsClassified gEnterDefault &&
  enteredDefMovedTarget == some (AttackTarget.player gEnterDefault.defendingPlayer) &&
  enteredDefBecameTarget == some (AttackTarget.player gEnterDefault.defendingPlayer) &&
  (sneakEntered?.map (·.status.attackingTarget)) == some (some (AttackTarget.planeswalker pwOpp.id)) &&
  allRulesEventsClassified gSneak1 &&
  (tokPw?.map (·.status.attackingTarget)) == some (some (AttackTarget.planeswalker pwOpp.id)) &&
  allRulesEventsClassified gTokPw &&
  !(gAnduril0.battlefield.any (·.printed.isToken)) &&
  !(gAnduril1.battlefield.any (·.printed.isToken)) &&
  andurilSpirits.size == 2 &&
  allRulesEventsClassified gAnduril2 &&
  andurilSpirits[0]!.status.attackingTarget == some (AttackTarget.planeswalker pwOpp.id) &&
  andurilSpirits[1]!.status.attackingTarget == some (AttackTarget.player opp) &&
  andurilCreatedTargets.size == 2

#guard
  let andurilBecameTargets := gAnduril2.events.filterMap (fun e =>
    match e.change with
    | .rules (.combat (.becameAttacking _ tgt)) => some (tgt, e.batch)
    | _ => none)
  -- Grim Reaper / returnFromGyTappedAttackingFinality (CR 508.4): asks before entering when multiple targets exist
  let gReaper0 := insertObject (quiet g0) bear me (.graveyard me)
  let reaperGyId := (gReaper0.objects.filter (fun o => o.name == bear.name && o.zone == .graveyard me))[0]!.id
  let gReaper1 := gReaper0.applyEffect me {
    targets := .creatureCardInYourGraveyard
    body := .moveZone (.target 0) (.battlefield .controller) .put {
      tapped := true, attacking := true, enterCounters := #[(.finality, .const 1)]
    }
  } #[.card reaperGyId]
  let gReaper2 :=
    match gReaper1.apply me (.chooseMode 1) with
    | .ok g => g
    | .error _ => gReaper1
  let reaperBear? := gReaper2.battlefield.find? (fun o =>
    o.name == bear.name && gReaper2.controlledBy o me && o.id != bMe.id)
  let reaperMovedTarget := gReaper2.events.findSome? (fun e =>
    match e.change with
    | .rules (.zone (.moved _ after _ .battlefield ..)) => after.attackingTarget
    | _ => none)
  andurilBecameTargets.size == 2 &&
  andurilCreatedTargets[0]!.1 &&
  andurilCreatedTargets[0]!.2.1 == some (AttackTarget.planeswalker pwOpp.id) &&
  andurilCreatedTargets[1]!.1 &&
  andurilCreatedTargets[1]!.2.1 == some (AttackTarget.player opp) &&
  andurilCreatedTargets[0]!.2.2 == andurilBecameTargets[0]!.2 &&
  andurilCreatedTargets[0]!.2.2 == andurilCreatedTargets[1]!.2.2 &&
  andurilCreatedTargets[0]!.2.2 == andurilBecameTargets[1]!.2 &&
  (gReaper1.object! reaperGyId).zone == .graveyard me &&
  (reaperBear?.map (·.status.attackingTarget)) == some (some (AttackTarget.planeswalker pwOpp.id)) &&
  allRulesEventsClassified gReaper2 &&
  reaperMovedTarget == some (AttackTarget.planeswalker pwOpp.id)

end Part1G2


/- Phase 5.3 isolation: `CastEvent` (`proposed`, `announced`, `targeted`,
`spellCast`, `abilityActivated`), `TriggerQueueEvent.putOnStack`,
`StackObjectEvent` (`copied`, `removedOnResolution`), and `GameEvent.landsPlayed`
via `ZoneEvent.moved` (`verb == .playLand`). Verifies that `applyStackObjectEvent`
copies `StackEntry` decisions (`targets`, `targetsAnnounced`, `chosenMode`,
`extraModes`, `dividedDamage`), `GameObject` stack/cast/adventure fields
(`chosenX`, `kicked`, `teamworkPaid`, `sneakPaid`, `sneakAttackWhom`,
`giftPromisedTo`, `adventurerCard`, `abilityEffect`, `triggeredAbility`,
`sourceId`), and `lastKnownPower` / `lastKnownToughness`. -/
#guard
  -- 1. Land play re-pointed at ZoneEvent.moved (.playLand) and recordLandPlayed helper
  let gLand0 := quiet miniAfterDraw
  let gLand1 := gLand0.recordLandPlayed me
  let landMovedEvents := gLand1.events.filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.outside _) (.outside _) .playLand (some p) _ _)) =>
      p == me && e.cause? == some (.specialAction .playLand me)
    | _ => false)
  gLand1.loggedLandsPlayed me == 1 &&
  allRulesEventsClassified gLand1 &&
  landMovedEvents.size == 1 &&
  !(gLand1.events.any GameEvent.enteredBattlefield)

#guard
  -- 2. CastEvent milestones via applyCastEvent
  let testModalSpell : CardDef :=
    { name := "Test Modal X Bolt"
      manaCost := { symbols := #[.x, .colored .red] }
      types := #[.instant]
      keywords := #[.kicker (CostSpec.ofGeneric 1), .gift .treasure]
      spellAbility := some { effect := {
        body := .chooseModes {
          minModes := .const 1
          maxModes := .const 2
          modes := #[Effect.dealDamage 2, Effect.gainLife 2]
        }
      } }}
  let gCast0 := insertObject (quiet miniAfterDraw) testModalSpell me .stack (some me)
    (adventurerCard := some bear)
  let spId := (gCast0.objects.filter (·.name == "Test Modal X Bolt"))[0]!.id
  let gCast0 := gCast0.putStackEntry me spId
  let gCast1 := gCast0.record (GameEvent.proposed gCast0.turnNumber spId me (.graveyard me) (.alternative "flashback"))
  let gCast2 := gCast1.record (GameEvent.announced gCast1.turnNumber spId
    (modes := #[0, 1]) (x := some 3) (costs := #[.kicker, .gift opp, .teamwork #[⟨1⟩, ⟨2⟩]]))
  let gCast3 := gCast2.record (GameEvent.targeted gCast2.turnNumber spId
    #[Target.player opp] (division := #[2]))
  let gCast4 := gCast3.record (GameEvent.spellCast gCast3.turnNumber me
    (gCast3.snapshot (gCast3.object! spId)) (.graveyard me))
  let spObj := gCast4.object! spId
  let spEntry := (gCast4.stackEntry? spId).getD { objectId := spId, controller := me, targets := #[] }
  -- 3. StackObjectEvent.copied copies StackEntry decisions and GameObject fields across stack copiers
  let gCast4 := gCast4.record (GameEvent.announced gCast4.turnNumber spId
    (costs := #[.sneak ⟨99⟩ (some (.player opp))])
    (cause := some (.costPayment .returnToHand me (some spId))))
  let gCast4 := gCast4.setStackEntryLastKnown spId
    (lastKnownPower := some 5) (lastKnownToughness := some 6)
  let gCast4 := gCast4.createEffect (.exileInstantSorceryInstead spId)
      (cause := some (.oneShotEffect (some ⟨86⟩) none (some me)))
  let gCopy1 := (gCast4.copyStackSpellWithId (gCast4.object! spId) me).1
  let copy1Entry := gCopy1.stack.back!
  let copy1Obj := gCopy1.object! copy1Entry.objectId
  let trigSpecId : ObjectId := ⟨gCopy1.nextObjectId⟩
  let gTrigSpec := gCopy1.record (GameEvent.triggerPutOnStack gCopy1.turnNumber trigSpecId
    (gCopy1.snapshot (gCopy1.object! spId)) me
    (spec := {
      abilityEffect := some { body := Instruction.drawFixed 2 }
      isReflexive := true
      triggerCauseId := some ⟨71⟩
      triggerCauseController := some opp
      triggerCausePower := some 4
      triggerCauseStatus := some { counters := #[(.plusOnePlusOne, 2)] }
      lastKnownPower := some 5
      lastKnownToughness := some 6 }))
  let gCopyTrig := (gTrigSpec.copyStackSpellWithId (gTrigSpec.object! trigSpecId) me).1
  let copyTrigObj := gCopyTrig.object! gCopyTrig.stack.back!.objectId
  -- Also test Loki and Way of the Cryomancer delayed spell-copy triggers
  let cryoCause : EventCause := .oneShotEffect (some ⟨87⟩) none (some me)
  let lokiCause : EventCause := .oneShotEffect (some ⟨88⟩) (some ⟨70⟩) (some me)
  let gCryoLoki0 :=
    let g := gCast4.registerDelayedTrigger
      { controller := me, source := none, kind := .copyNextInstantSorceryThisTurn none, cause := cryoCause }
    g.registerDelayedTrigger
      { controller := me, source := none, kind := .copyNextInstantSorceryThisTurn (some (some ⟨70⟩, 10)), cause := lokiCause }
  let gCryoLokiCast := gCryoLoki0.becomeCast me (gCryoLoki0.object! spId)
  let gCryoLokiStacked :=
    if gCryoLokiCast.pending != .none then applyIdle gCryoLokiCast
    else applyIdle (gCryoLokiCast.receivePriority me)
  let resolveCopyTrig (g : Game) : Game :=
    let g := g.resolveTop
    if g.pending != .none then applyIdle g else g
  let gCryoLoki := resolveCopyTrig (resolveCopyTrig (resolveCopyTrig gCryoLokiStacked))
  let copiedEvents := gCryoLoki.events.filterMap (fun e =>
    match e with
    | .rules _ (.stackObject (.copied orig copy ctrl)) c _ => some (orig, copy, ctrl, c)
    | _ => none)
  gCast4.castFromGraveyard spObj.id &&
  allRulesEventsClassified gCast4 &&
  copiedEvents.any (fun (_, _, _, c) => c == lokiCause) &&
  copiedEvents.any (fun (_, _, _, c) => c == cryoCause) &&
  copiedEvents.all (fun (orig, _, ctrl, _) => orig == spId && ctrl == me) &&
  copiedEvents.size == 2 &&
  allRulesEventsClassified gCryoLoki &&
  copy1Entry.targetsAnnounced &&
  copy1Entry.dividedDamage == #[2] &&
  copy1Entry.targets == #[Target.player opp] &&
  copy1Entry.extraModes == #[1] &&
  copy1Entry.chosenMode == some 0 &&
  gCopy1.lastKnownToughnessOf? copy1Obj.id == some 6 &&
  gCopy1.lastKnownPowerOf? copy1Obj.id == some 5 &&
  gCopyTrig.lastKnownToughnessOf? copyTrigObj.id == some 6 &&
  gCopyTrig.lastKnownPowerOf? copyTrigObj.id == some 5 &&
  copyTrigObj.triggerCauseStatus == some { counters := #[(.plusOnePlusOne, 2)] } &&
  copyTrigObj.triggerCausePower == some 4 &&
  copyTrigObj.triggerCauseController == some opp &&
  copyTrigObj.triggerCauseId == some ⟨71⟩ &&
  copyTrigObj.isReflexive &&
  copyTrigObj.abilityEffect == some { body := Instruction.drawFixed 2 } &&
  copy1Obj.adventurerCard == some bear &&
  gCopy1.sneakAttackTarget? copy1Obj.id == some (.player opp) &&
  gCopy1.sneakAttackWhom? copy1Obj.id == some opp &&
  gCopy1.sneakPaid copy1Obj.id &&
  gCopy1.teamworkPaid copy1Obj.id &&
  gCopy1.giftPromisedTo? copy1Obj.id == some opp &&
  gCopy1.wasKicked copy1Obj.id &&
  copy1Obj.chosenX == some 3 &&
  (gCopy1.boastExiledOf copy1Obj.id).isEmpty &&
  !gCopy1.isPreparedSpell copy1Obj.id &&
  !gCopy1.treasureManaSpent copy1Obj.id &&
  !gCopy1.exileInstantSorceryInstead copy1Obj &&
  !gCopy1.castFromHand copy1Obj.id &&
  !gCopy1.castFromGraveyard copy1Obj.id &&
  !gCopy1.wasCast copy1Obj.id &&
  copy1Obj.isCopy &&
  allRulesEventsClassified gCopy1 &&
  spEntry.targetsAnnounced &&
  spEntry.dividedDamage == #[2] &&
  spEntry.targets == #[Target.player opp] &&
  spEntry.extraModes == #[1] &&
  spEntry.chosenMode == some 0 &&
  gCast4.teamworkPaid spObj.id &&
  gCast4.giftPromisedTo? spObj.id == some opp &&
  gCast4.wasKicked spObj.id &&
  spObj.chosenX == some 3 &&
  gCast4.wasCast spObj.id

#guard
  -- 4. TriggerQueueEvent.putOnStack and StackObjectEvent.removedOnResolution (CR 608.2b)
  let gTrig0 := addPermanent (quiet miniAfterDraw) bear opp opp
  let oppBear := (gTrig0.battlefield.filter (fun o => o.name == bear.name && gTrig0.controlledBy o opp))[0]!
  let trigAb := TriggeredAbility.ofPattern .thisEnters (Instruction.destroy (.target 0)) (spec := .oppCreature)
  let gTrigPut := gTrig0.putTriggeredAbilityOnStack me (gTrig0.object! oppBear.id) trigAb "enters"
  let gTrig1 := gTrigPut.setStackEntryTargets gTrigPut.stack.back!.objectId #[Target.permanent oppBear.id]
  let hasTrigPutOnStack := gTrig1.events.any (fun e =>
    match e.change with
    | .rules (.triggerQueue (.putOnStack stackId _ ctrl _)) =>
      ctrl == me && gTrig1.stack.any (·.objectId == stackId) &&
        e.cause? == some (.gameRule .triggeredAbility)
    | _ => false)
  let (gTrig2, _) := (quiet gTrig1).move oppBear.id (.graveyard opp) (verb := some .destroy)
    (cause := some (.oneShotEffect (some ⟨89⟩) none (some me)))
  let gTrig3 := gTrig2.resolveTop
  let hasRemovedOnResolution := gTrig3.events.any (fun e =>
    match e.change with
    | .rules (.stackObject (.removedOnResolution _)) =>
      e.cause? == some (.gameRule .abilityFinishedResolving)
    | _ => false)
  -- Spell fizzle on resolution records .instantOrSorceryFinishedResolving cause
  let gFizzle0 := addPermanent (quiet miniAfterDraw) bear opp opp
  let fizzleBear := (gFizzle0.battlefield.filter (fun o => o.name == bear.name && gFizzle0.controlledBy o opp))[0]!
  let gFizzle0 := insertObject gFizzle0 lightningBolt me .stack (some me) {}
  let fizzleSpId := (gFizzle0.objects.filter (·.name == lightningBolt.name))[0]!.id
  let gFizzle0 := (gFizzle0.putStackEntry me fizzleSpId).setStackEntryTargets fizzleSpId #[Target.permanent fizzleBear.id]
  let (gFizzle1, _) := gFizzle0.move fizzleBear.id (.graveyard opp) (verb := some .destroy)
    (cause := some (.oneShotEffect (some ⟨90⟩) none (some me)))
  let gFizzle2 := (quiet gFizzle1).resolveTop
  let hasSpellRemovedOnResolution := gFizzle2.events.any (fun e =>
    match e.change with
    | .rules (.stackObject (.removedOnResolution _)) =>
      e.cause? == some (.gameRule .instantOrSorceryFinishedResolving)
    | _ => false)
  hasTrigPutOnStack &&
  allRulesEventsClassified gTrig1 &&
  hasRemovedOnResolution &&
  allRulesEventsClassified gTrig3 &&
  hasSpellRemovedOnResolution &&
  allRulesEventsClassified gFizzle2


/- Phase 6: `matchTriggers (pre : GameSnapshot) (post : Game) (batch : Array GameEvent)`
evaluates all triggers at outermost batch close, covers CR 603.10a–f look-back
via `pre`, records `TriggerQueueEvent.triggered`
with `cause := .gameRule .triggeredAbility`, and queries once-each-turn
triggers from the event log instead of `Status.firedOnceEachTurn`. -/
#guard
  -- 1. Simultaneous deaths (CR 603.10a): two creatures with "whenever another
  --    creature you control dies" dying in the same batch both see each other
  --    on `pre` and both trigger.
  let deathWatcherAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger .anotherCreatureOrPlaneswalkerYouControlDies
      { body := Instruction.gainLifeFixed 1 }
  let deathWatcherDef : CardDef :=
    { bear with
      name := "Simultaneous Watcher"
      triggeredAbilities := #[deathWatcherAb] }
  let gSim0 :=
    addPermanent (addPermanent (quiet miniAfterDraw) deathWatcherDef me me) deathWatcherDef me me
  let watchers := gSim0.battlefield.filter (·.name == "Simultaneous Watcher")
  let w1 := watchers[0]!
  let w2 := watchers[1]!
  let simCause : EventCause := .oneShotEffect (some ⟨90⟩) none (some me)
  let gSim1 :=
    gSim0.withBatch (some simCause) fun g =>
      let g := g.moveToOwnerGraveyard w1 "w1 dies" (verb := some .destroy) (cause := some simCause)
      g.moveToOwnerGraveyard w2 "w2 dies" (verb := some .destroy) (cause := some simCause)
  let simTrigSources := gSim1.waitingTriggers.map (·.source.id)
  let simTrigEvents := gSim1.events.filterMap (fun e =>
    match e with
    | .rules _ (.triggerQueue (.triggered src ctrl ab origin)) c b =>
      some (src.id, ctrl, ab, origin, c, b)
    | _ => none)
  let simDeathsOk :=
    simTrigSources.size == 2 &&
    simTrigSources.contains w1.id &&
    simTrigSources.contains w2.id &&
    simTrigEvents.size == 2 &&
    simTrigEvents.all (fun (_, ctrl, ab, origin, cause, bid) =>
      ctrl == me && ab == deathWatcherAb && origin == bid &&
        cause == .gameRule .triggeredAbility)
  -- 3. Phasing out (CR 603.10b / 702.26b / 702.26d): phasing out emits a
  --    look-back `phasedOut` event, does not fire `.thisLeaves` triggers, and a
  --    watcher that phases out in the same simultaneous batch as a dying
  --    creature still sees the death in `pre`.
  let leaveWatcherAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger .thisLeaves
      { body := Instruction.gainLifeFixed 2 }
  let phaserDef : CardDef :=
    { bear with
      name := "Phasing Watcher"
      triggeredAbilities := #[leaveWatcherAb, deathWatcherAb] }
  let gPhase0 :=
    addPermanent (addPermanent (quiet miniAfterDraw) phaserDef me me) bear me me
  let phaser := (gPhase0.battlefield.filter (·.name == "Phasing Watcher"))[0]!
  let victim := (gPhase0.battlefield.filter (·.name == bear.name))[0]!
  let phaseCause : EventCause := .oneShotEffect (some ⟨91⟩) none (some me)
  let gPhaseOnly := gPhase0.phaseOut phaser (cause := some phaseCause)
  let phaseOutNoLeaveOk :=
    gPhaseOnly.waitingTriggers.isEmpty &&
    gPhaseOnly.events.any (fun e =>
      match e.change with
      | .rules (.permanent (.phasedOut snap false)) =>
        snap.id == some phaser.id
      | _ => false)
  let gPhaseAndDie :=
    gPhase0.withBatch (some (.oneShotEffect (some ⟨91⟩) none (some me))) fun g =>
      let g := g.phaseOut phaser
      g.moveToOwnerGraveyard victim "Bear dies" (verb := some .destroy)
        (cause := some (.oneShotEffect (some ⟨91⟩) none (some me)))
  let phaseLookBackOk :=
    gPhaseAndDie.waitingTriggers.size == 1 &&
    gPhaseAndDie.waitingTriggers[0]!.source.id == phaser.id &&
    gPhaseAndDie.waitingTriggers[0]!.ability == deathWatcherAb
  simDeathsOk &&
  allRulesEventsClassified gSim1 &&
  phaseOutNoLeaveOk &&
  allRulesEventsClassified gPhaseOnly &&
  phaseLookBackOk &&
  allRulesEventsClassified gPhaseAndDie

#guard
  -- 4. Once-each-turn triggers are tracked via `TriggerQueueEvent.triggered`
  --    in `g.events` (`g.loggedTriggeredThisTurn`) rather than `Status`.
  let onceAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger (.gainLife .you)
      { body := Instruction.scryFixed 1 }
      (limit := .onceEachTurn)
  let onceDef : CardDef :=
    { bear with
      name := "Once Life Watcher"
      triggeredAbilities := #[onceAb] }
  let gOnce0 := addPermanent (quiet miniAfterDraw) onceDef me me
  let onceObj := (gOnce0.battlefield.filter (·.name == "Once Life Watcher"))[0]!
  let gOnce1 := gOnce0.gainLife me 1 (cause := some (.oneShotEffect (some ⟨92⟩) none (some me)))
  let gOnce2 := gOnce1.gainLife me 1 (cause := some (.oneShotEffect (some ⟨93⟩) none (some me)))
  let gOnceNextTurn :=
    (gOnce2.record (GameEvent.turnBegan (gOnce2.turnNumber + 1) me)).gainLife me 1
      (cause := some (.oneShotEffect (some ⟨94⟩) none (some me)))
  let onceEachTurnOk :=
    gOnce1.loggedTriggeredThisTurn onceObj.id onceAb &&
    gOnce1.waitingTriggers.size == 1 &&
    gOnce2.waitingTriggers.size == 1 &&
    gOnceNextTurn.waitingTriggers.size == 2
  -- 5. Simultaneous batch damage to an attacking Hulk increments
  --    `enrageGrantsAdditionalCombat` once per batch, and `thisDealtDamage`
  --    with `.oncePerBatch` sums damage across packets/events in the batch before replicating
  --    `extraTriggerCopies` across distinct abilities.
  let hulkEnrageAb : TriggeredAbility := TriggeredAbility.watchHulk
  let hulkDef : CardDef :=
    { bear with
      name := "Test Hulk"
      power := some (.fixed 6)
      toughness := some (.fixed 6)
      triggeredAbilities := #[hulkEnrageAb] }
  let gHulk0 := addPermanent (quiet miniAfterDraw) hulkDef me me
  let hulk0 := (gHulk0.battlefield.filter (·.name == "Test Hulk"))[0]!
  let gHulk0 := gHulk0.markAttacking hulk0.id
  let hulkCause : EventCause := .oneShotEffect (some ⟨95⟩) none (some me)
  let gHulkBatch :=
    gHulk0.withBatch (some hulkCause) fun g =>
      let h := g.object! hulk0.id
      let g := g.dealDamageToPermanent h 1 (source := some (g.snapshot h)) (cause := some hulkCause)
      let h := g.object! hulk0.id
      g.dealDamageToPermanent h 2 (source := some (g.snapshot h)) (cause := some hulkCause)
  let hulkBatchOk :=
    gHulkBatch.waitingTriggers.size == 1 &&
    gHulkBatch.waitingTriggers[0]!.lastKnownPower == some 3
  onceEachTurnOk &&
  hulkBatchOk &&
  allRulesEventsClassified gHulkBatch

#guard
  let dmgAb1 : TriggeredAbility :=
    TriggeredAbility.mkTrigger .thisDealtDamage
      { body := Instruction.gainLifeFixed 1 }
      (grouping := .oncePerBatch)
  let dmgAb2 : TriggeredAbility :=
    TriggeredAbility.mkTrigger .thisDealtDamage
      { body := Instruction.scryFixed 1 }
      (grouping := .oncePerBatch)
  let dmgWatcherDef : CardDef :=
    { bear with
      name := "Dual Damage Watcher"
      triggeredAbilities := #[dmgAb1, dmgAb2] }
  let doublerDef : CardDef :=
    { bear with
      name := "Trigger Doubler"
      staticAbilities := #[.extraTriggerAnotherYouControl #[] #[.creature]] }
  let gDmg0 :=
    addPermanent (addPermanent (quiet miniAfterDraw) dmgWatcherDef me me) doublerDef me me
  let dmgWatcher := (gDmg0.battlefield.filter (·.name == "Dual Damage Watcher"))[0]!
  let dmgCause : EventCause := .oneShotEffect (some ⟨96⟩) none (some me)
  let gDmgBatch :=
    gDmg0.withBatch (some dmgCause) fun g =>
      let w := g.object! dmgWatcher.id
      let g := g.dealDamageToPermanent w 1 (source := some (g.snapshot w)) (cause := some dmgCause)
      let w := g.object! dmgWatcher.id
      g.dealDamageToPermanent w 1 (source := some (g.snapshot w)) (cause := some dmgCause)
  let dmgTrigEvents := gDmgBatch.events.filter (fun e =>
    match e.change with
    | .rules (.triggerQueue (.triggered ..)) => true
    | _ => false)
  let dmgBatchCopiesOk :=
    gDmgBatch.waitingTriggers.size == 4 &&
    (gDmgBatch.waitingTriggers.filter (·.ability == dmgAb1)).size == 2 &&
    (gDmgBatch.waitingTriggers.filter (·.ability == dmgAb2)).size == 2 &&
    gDmgBatch.waitingTriggers.all (·.lastKnownPower == some 2) &&
    dmgTrigEvents.size == 4
  dmgBatchCopiesOk &&
  allRulesEventsClassified gDmgBatch


/- Phase 7 isolation (CR 614.5): each `ReplacementId` in `applied` applies at
most once to an event or any modified event that replaced it, even when
multiple replacement specs remain structurally applicable after the first
modification or share a `ReplacementId`. -/
#guard
  let gTerm0 := addPermanent (quiet miniAfterDraw) bear me me
  let bTerm := (gTerm0.battlefield.filter (·.name == "Event Bear"))[0]!
  let idAddCtr : ReplacementId := { kind := .extraCounterOnPermanents, object := some bTerm.id }
  let idMulCtr : ReplacementId := { kind := .multiplyCountersPut, object := some bTerm.id }
  let repDupA : ReplacementSpec :=
    { id := idAddCtr, source := some bTerm.id, controller := some me,
      affectedPlayer := me, kind := .modifyCountersPut (some bTerm.id) (some .plusOnePlusOne) (add := 1) (mult := 1) }
  let repDupB : ReplacementSpec :=
    { id := idAddCtr, source := some bTerm.id, controller := some me,
      affectedPlayer := me, kind := .modifyCountersPut (some bTerm.id) (some .plusOnePlusOne) (add := 10) (mult := 1) }
  let repSecond : ReplacementSpec :=
    { id := idMulCtr, source := some bTerm.id, controller := some me,
      affectedPlayer := me, kind := .modifyCountersPut (some bTerm.id) (some .plusOnePlusOne) (add := 0) (mult := 2) }
  let gTerm1 :=
    ((gTerm0.createEffect (.replacement repDupA)).createEffect
      (.replacement repDupB)).createEffect (.replacement repSecond)
  let baseCause : EventCause := .oneShotEffect (some ⟨701⟩) none (some me)
  let gTermPaused :=
    (quiet gTerm1).addPlusOnePlusOneTo (gTerm1.object! bTerm.id) 2 (cause := some baseCause)
  let gTerm2 :=
    ((quiet gTermPaused).apply me (.chooseReplacement idAddCtr)).toOption.getD gTermPaused
  -- `idAddCtr` applies once (2 -> 3), the duplicate `idAddCtr` is skipped by CR 614.5,
  -- and `idMulCtr` applies once (3 -> 6), then the loop terminates.
  let termCounterEvents := gTerm2.events.filter (fun e =>
    match e.change with
    | .rules (.permanent (.counters _ .plusOnePlusOne (.put n) _)) => n == 6
    | _ => false)
  (gTerm2.object! bTerm.id).status.plusOnePlusOne == 6 &&
    termCounterEvents.size == 1 &&
    termCounterEvents[0]!.cause? ==
      some (.replaced idMulCtr (.replaced idAddCtr baseCause)) &&
    allRulesEventsClassified gTerm2

/- Phase 7 isolation (CR 614.6): a replaced event never happens (is never
recorded in `g.events`), so abilities watching the replaced event do not
trigger, and the modified event carries `EventCause.replaced`. -/
namespace Part1G6

-- 2d. Draw replaced by two draws (`drawTwoExceptFirstDrawStep`, CR 614.11 / 121.2).
private def drawReplaceDef : CardDef :=
  { bear with
    name := "Draw Replacer"
    staticAbilities := #[.drawTwoExceptFirstDrawStep] }

private def gDrw0 := addPermanent (quiet miniAfterDraw) drawReplaceDef me me

private def drwCause : EventCause := .oneShotEffect (some ⟨708⟩) none (some me)

private def gDrw1 := (quiet gDrw0).draw me 1 (cause := some drwCause)

private def drwMoves := gDrw1.events.filter (fun e =>
  match e.change with
  | .rules (.zone (.moved _ _ (.library _) (.hand _) (.draw _) _ _ _)) => true
  | _ => false)

#guard
  -- 2a. Death replaced by finality counter exile (CR 122.1h / 614.6).
  let diesWatcherAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger .thisDies
      { body := Instruction.gainLifeFixed 5 }
  let finalityBearDef : CardDef :=
    { bear with
      name := "Finality Bear"
      triggeredAbilities := #[diesWatcherAb] }
  let gFin0 := addPermanent (quiet miniAfterDraw) finalityBearDef me me
  let finBear0 := (gFin0.battlefield.filter (·.name == "Finality Bear"))[0]!
  let gFin1 := gFin0.recordPutCounters finBear0.id .finality 1 (some me)
    (cause := some (.oneShotEffect (some ⟨702⟩) none (some me)))
  let finDeathCause : EventCause := .oneShotEffect (some ⟨703⟩) none (some me)
  let gFin2 :=
    (quiet gFin1).moveToOwnerGraveyard (gFin1.object! finBear0.id) "dies"
      (verb := some .destroy) (cause := some finDeathCause)
  let finHasGyMove := gFin2.events.any (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ .battlefield (.graveyard _) ..)) => true
    | _ => false)
  let finExileMoves := gFin2.events.filter (fun e =>
    match e.change with
    | .rules (.zone (.moved before _ .battlefield .exile .destroy _ _ _)) =>
      before.id == some finBear0.id
    | _ => false)
  let finalityId : ReplacementId := { kind := .finalityCounterExile, object := some finBear0.id }
  -- 2b. Destruction replaced by shield counter removal (CR 122.1c / 614.6).
  let gShd0 := addPermanent (quiet miniAfterDraw) bear me me
  let shdBear0 := (gShd0.battlefield.filter (·.name == "Event Bear"))[0]!
  let gShd1 := gShd0.recordPutCounters shdBear0.id .shield 1 (some me)
    (cause := some (.oneShotEffect (some ⟨704⟩) none (some me)))
  let shdDestroyCause : EventCause := .oneShotEffect (some ⟨705⟩) none (some me)
  let gShd2 :=
    (quiet gShd1).destroyPermanent (gShd1.object! shdBear0.id) (cause := some shdDestroyCause)
  let shdId : ReplacementId := { kind := .shieldCounterDestroy, object := some shdBear0.id }
  let shdRemovedEvents := gShd2.events.filter (fun e =>
    match e.change with
    | .rules (.permanent (.counters (.object o) .shield (.removed 1) _)) =>
      o.id == some shdBear0.id
    | _ => false)
  -- 2c. Untap during untap step replaced by stun counter removal (CR 122.1d / 614.6).
  let gStun0 := addPermanent (quiet miniAfterDraw) bear me me
  let stunBear0 := (gStun0.battlefield.filter (·.name == "Event Bear"))[0]!
  let gStun1 :=
    (gStun0.becomeTapped (gStun0.object! stunBear0.id)
      (cause := some (.oneShotEffect (some ⟨706⟩) none (some me)))).recordPutCounters
      stunBear0.id .stun 1 (some me)
      (cause := some (.oneShotEffect (some ⟨707⟩) none (some me)))
  let gStun2 := (quiet gStun1).beginStep .untap
  let stunId : ReplacementId := { kind := .stunCounterUntap, object := some stunBear0.id }
  let stunUntapEvents := gStun2.events.filter (fun e =>
    match e.change with
    | .rules (.permanent (.untapped o)) => o.id == some stunBear0.id
    | _ => false)
  let stunRemovedEvents := gStun2.events.filter (fun e =>
    match e.change with
    | .rules (.permanent (.counters (.object o) .stun (.removed 1) _)) =>
      o.id == some stunBear0.id
    | _ => false)
  !finHasGyMove &&
  allRulesEventsClassified gFin2 &&
  gFin2.waitingTriggers.isEmpty &&
  finExileMoves.size == 1 &&
  finExileMoves[0]!.cause? == some (.replaced finalityId finDeathCause) &&
  gShd2.events.all (fun e =>
      match e.change with
      | .rules (.zone (.moved ..)) => false
      | _ => true) &&
  allRulesEventsClassified gShd2 &&
  (gShd2.object! shdBear0.id).zone == .battlefield &&
  (gShd2.object! shdBear0.id).status.shield == 0 &&
  shdRemovedEvents.size == 1 &&
  shdRemovedEvents[0]!.cause? == some (.replaced shdId shdDestroyCause) &&
  stunUntapEvents.isEmpty &&
  allRulesEventsClassified gStun2 &&
  (gStun2.object! stunBear0.id).status.tapped &&
  (gStun2.object! stunBear0.id).status.stun == 0 &&
  stunRemovedEvents.size == 1 &&
  stunRemovedEvents[0]!.cause? == some (.replaced stunId (.turnBased .untapAll)) &&
  drwMoves.size == 2 &&
  allRulesEventsClassified gDrw1

#guard
  let drwReplacer := (gDrw0.battlefield.filter (·.name == "Draw Replacer"))[0]!
  let drwRepId : ReplacementId := { kind := .drawTwoExceptFirstDrawStep, object := some drwReplacer.id }
  -- 2e. Damage prevented by a prevention effect (CR 615.1 / 615.6).
  let gPrev0 := addPermanent (quiet miniAfterDraw) bear me me
  let prevBear := (gPrev0.battlefield.filter (·.name == "Event Bear"))[0]!
  let prevSpec : PreventionSpec :=
    { id := { kind := .preventAllDamageToPermanent, object := some prevBear.id }, source := some prevBear.id, controller := some me,
      affectedPlayer := me, kind := .preventAllDamageToPermanent prevBear.id }
  let gPrev1 := gPrev0.createEffect (.prevention prevSpec)
  let prevCause : EventCause := .oneShotEffect (some ⟨709⟩) none (some me)
  let gPrev2 :=
    (quiet gPrev1).dealDamageToPermanent (gPrev1.object! prevBear.id) 3
      (source := some (gPrev1.snapshot prevBear)) (cause := some prevCause)
  let prevDealtEvents := gPrev2.events.filter (fun e =>
    match e.change with
    | .rules (.damage (.dealt ..)) => true
    | _ => false)
  let prevPreventedEvents := gPrev2.events.filter (fun e =>
    match e.change with
    | .rules (.damage (.prevented _ (.permanent p) 3)) => p.id == prevBear.id
    | _ => false)
  drwMoves.all (fun e => e.cause? == some (.replaced drwRepId drwCause)) &&
  prevDealtEvents.isEmpty &&
  allRulesEventsClassified gPrev2 &&
  prevPreventedEvents.size == 1 &&
  prevPreventedEvents[0]!.cause? == some (.replaced prevSpec.id prevCause) &&
  (gPrev2.object! prevBear.id).status.damage == 0

end Part1G6


/- Phase 7 isolation (CR 616.1a–e): priority ordering (`self` -> `control` ->
`copy` -> `backFaceUp` -> `other`) applies in strict tier order even when
`g.replacementOrder` lists lower-priority tiers first. -/
#guard
  let dfcBackFace : CardDef :=
    { bear with name := "Back Face Bear", power := some (.fixed 5), toughness := some (.fixed 5) }
  let dfcFrontDef : CardDef :=
    { bear with
      name := "Front Face Bear"
      otherFace := some dfcBackFace }
  let copyTemplateDef : CardDef :=
    { hero with name := "Template Hero", otherFace := some dfcBackFace }
  let gTier0 :=
    insertObject (quiet miniAfterDraw) dfcFrontDef opp (.hand opp)
  let enterCardId :=
    ((gTier0.player opp).hand.filter (fun id => (gTier0.object! id).name == "Front Face Bear"))[0]!
  let enteredExpectedId : ObjectId := ⟨gTier0.nextObjectId⟩
  let idSelf : ReplacementId :=
    { kind := .entersWithPlusOneCounters, object := some enteredExpectedId }
  let idControl : ReplacementId := { kind := .entersUnderControl }
  let idCopy : ReplacementId := { kind := .entersAsCopy }
  let idBack : ReplacementId := { kind := .entersBackFaceUp }
  let idOther : ReplacementId := { kind := .entersWithExtraCounters }
  let specSelf : ReplacementSpec :=
    { id := idSelf, source := some enteredExpectedId, controller := some opp,
      affectedPlayer := opp, kind := .entersWithCountersSelf enteredExpectedId .plusOnePlusOne 1 }
  let specControl : ReplacementSpec :=
    { id := idControl, source := none, controller := some me,
      affectedPlayer := opp, kind := .entersUnderControl none me }
  let specCopy : ReplacementSpec :=
    { id := idCopy, source := none, controller := some me,
      affectedPlayer := me, kind := .entersAsCopy none copyTemplateDef }
  let specBack : ReplacementSpec :=
    { id := idBack, source := none, controller := some me,
      affectedPlayer := me, kind := .entersBackFaceUp none }
  let specOther : ReplacementSpec :=
    { id := idOther, source := none, controller := some me,
      affectedPlayer := me, kind := .entersWithExtraCounters none .plusOnePlusOne 2 }
  let gTier1 :=
    (((((gTier0.createEffect (.replacement specSelf)).createEffect
        (.replacement specControl)).createEffect
        (.replacement specCopy)).createEffect
        (.replacement specBack)).createEffect
        (.replacement specOther)).change
      (.replacementOrder #[idOther, idBack, idCopy, idControl, idSelf])
  let etbBaseCause : EventCause := .oneShotEffect (some ⟨710⟩) none (some me)
  let enterCandidate : GameObject :=
    { (gTier1.object! enterCardId) with
      id := enteredExpectedId, controller := some opp, defaultController := some opp }
  let etbRes :=
    gTier1.applyEtbReplacements enterCandidate (cause := some etbBaseCause)
  let (gTier2, enteredPermId) :=
    (quiet gTier1).putOntoBattlefield enterCardId opp (cause := some etbBaseCause)
  let enteredPerm := gTier2.object! enteredPermId
  etbRes.applied == #[idControl, idCopy, idBack, idOther, idSelf] &&
    enteredPermId == enteredExpectedId &&
    enteredPerm.controller == some me &&
    enteredPerm.name == "Back Face Bear" &&
    enteredPerm.status.transformed &&
    !enteredPerm.status.tapped &&
    enteredPerm.status.plusOnePlusOne == 3 &&
    etbRes.cause ==
      some (.replaced idSelf
        (.replaced idOther
          (.replaced idBack
            (.replaced idCopy
              (.replaced idControl etbBaseCause))))) &&
    allRulesEventsClassified gTier2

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
