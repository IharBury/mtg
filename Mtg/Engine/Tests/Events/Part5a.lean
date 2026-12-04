import Mtg.Engine.Agent
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common

namespace Mtg.Engine.EventTests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

section Phase24Item4EventAlignment

def opp24i4 : PlayerId := ⟨1⟩

private def mkTwoHeadedGiant24i4 (_seed : UInt64 := 0) : Game := miniTwoHeadedGiant

private def mkThreePlayer24i4 (_seed : UInt64 := 0) : Game := miniThreePlayer

-- 1. CR 514.2 / 602.5b / 603.2h / 606.3 / 805.4 / 805.4c / 810.2:
--    Two-Headed Giant shared-turn `turnNumber`, `"this turn"` queries, cleanup expiry, and `damageMarkedCleared`.
#guard
  let zeroZero24i4 : CardDef := creature "P24i4 0/0" ManaCost.empty #[.spirit] 0 0
  let onceAbDef : CardDef := {
    bear with
    name := "P24i4 Once-Per-Turn Bear"
    activatedAbilities := #[
      activated (Effect.gainLife 1) (ManaCost.empty) (turnLimit? := some 1)
    ]
  }
  let pwDef : CardDef := {
    name := "P24i4 Shared-Turn Walker"
    types := #[.planeswalker]
    loyalty := some 4
    activatedAbilities := #[
      { cost := CostSpec.ofItems #[.loyalty (.plus 1)], effect := Effect.gainLife 1 }
    ]
  }
  let g0 : Game :=
    addPermanent
      (insertObject (addPermanent mkTwoHeadedGiant24i4 onceAbDef ⟨0⟩ ⟨0⟩) pwDef ⟨0⟩ .battlefield (some ⟨0⟩)
        { summoningSick := false, counters := #[(.loyalty, 4)] })
      zeroZero24i4 ⟨0⟩ ⟨0⟩
  let bearId := (g0.battlefield.filter (·.name == onceAbDef.name))[0]!.id
  let pwId := (g0.battlefield.filter (·.name == pwDef.name))[0]!.id
  -- Mark 1 nonlethal damage, grant +1/+1 until EOT, die 1 creature, activate once-each-turn & loyalty, play 1 land for `⟨0⟩`:
  let g1 : Game :=
    let g := g0.checkSBA
    let g := g.dealDamageToPermanent (g.object! bearId) 1 (cause := some testCause)
    let g := g.createEffect (.pump bearId 1 1) (cause := some testCause)
    let g := mustApply g ⟨0⟩ (.activate bearId 0)
    let g := mustApply (mustApply (mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass) ⟨3⟩ .pass
    let g := mustApply g ⟨0⟩ (.activate pwId 0)
    let g := mustApply (mustApply (mustApply (mustApply g ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass) ⟨3⟩ .pass
    let mtnCard := insertObject g mountain ⟨0⟩ (.hand ⟨0⟩)
    let mtnId := ((mtnCard.player ⟨0⟩).hand.filter (fun id => (mtnCard.object! id).name == mountain.name))[0]!
    mustApply mtnCard ⟨0⟩ (.playLand mtnId)
  let preAdvanceIdx := g1.events.size
  -- Run Seat `⟨0⟩`'s cleanup step -> advances to teammate Seat `⟨1⟩` (still the same shared turn!):
  let gSeat1 : Game := g1.beginStep .cleanup
  let midClearedEvts := (gSeat1.events.extract preAdvanceIdx gSeat1.events.size).filter fun e =>
    match e.change with | .rules (.damage (.markedCleared _)) => true | _ => false
  -- Run Seat `⟨1⟩`'s cleanup step (`isSharedTurnFinalSeat`) -> clears EOT & damage and advances to opposing Seat `⟨2⟩`:
  let preFinalIdx := gSeat1.events.size
  let gSeat2 : Game := gSeat1.beginStep .cleanup
  let finalClearedEvts := (gSeat2.events.extract preFinalIdx gSeat2.events.size).filter fun e =>
    match e.change with | .rules (.damage (.markedCleared _)) => true | _ => false

  let sharedTurnLifecycleOk :=
    !g1.isSharedTurnFinalSeat &&
    g1.turnNumber == 1 &&
    -- On Seat `⟨1⟩`, `turnNumber` stays 1, EOT pump & marked damage persist, and `"this turn"` queries stay active:
    gSeat1.activePlayer == ⟨1⟩ &&
    gSeat1.turnNumber == 1 &&
    gSeat1.isSharedTurnFinalSeat &&
    (gSeat1.object! bearId).status.damage == 1 &&
    gSeat1.power (gSeat1.object! bearId) == 3 &&
    midClearedEvts.isEmpty &&
    gSeat1.activationsThisTurn bearId == 1 &&
    (gSeat1.abilitiesActivatedThisTurn bearId).contains 0 &&
    gSeat1.loyaltyActivatedThisTurn pwId &&
    gSeat1.loggedCreatureDeaths == 1 &&
    -- Per-player land play count (CR 805.4c): `⟨0⟩` played 1 land this turn, while `⟨1⟩` played 0:
    gSeat1.loggedLandsPlayed ⟨0⟩ == 1 &&
    gSeat1.loggedLandsPlayed ⟨1⟩ == 0 &&
    -- After Seat `⟨1⟩` finishes the shared turn, `turnNumber` increments to 2, EOT & damage clear, and `"this turn"` resets:
    gSeat2.activePlayer == ⟨2⟩ &&
    gSeat2.turnNumber == 2 &&
    (gSeat2.object! bearId).status.damage == 0 &&
    gSeat2.power (gSeat2.object! bearId) == 2 &&
    finalClearedEvts.size == 1 &&
    gSeat2.activationsThisTurn bearId == 0 &&
    !gSeat2.loyaltyActivatedThisTurn pwId &&
    gSeat2.loggedCreatureDeaths == 0

  mustHold "1.sharedTurnLifecycleOk" sharedTurnLifecycleOk &&
  mustHold "1.replay" (replayOk #[g1, gSeat1, gSeat2])

-- 2. CR 805.4a / 810.2: Active-team `"during your turn"` / `"on your turn"` checks across all 7 sites.
namespace Part5G2

-- Active player is `⟨0⟩` (Team A = `⟨0⟩, ⟨1⟩`; Team B = `⟨2⟩, ⟨3⟩`):
private def gBase := mkTwoHeadedGiant24i4

-- Jace tax trigger: no-op for active teammate `⟨1⟩`, prompts `⟨0⟩` with `{2}` for opponent `⟨2⟩`, and scopes `.cantAttackJaces` to `⟨2⟩`'s Jaces on decline:
private def jacePw24i4 : CardDef := { name := "Jace, Test Sculptor", types := #[.planeswalker], subtypes := #[.jace], loyalty := some 3 }

private def gJaceBoard :=
  insertObject
    (insertObject gBase jacePw24i4 ⟨2⟩ .battlefield (some ⟨2⟩) { summoningSick := false, counters := #[(.loyalty, 3)] })
    jacePw24i4 ⟨3⟩ .battlefield (some ⟨3⟩) { summoningSick := false, counters := #[(.loyalty, 3)] }

private def jaceTaxEff := jaceMultiverseArchitect.triggeredAbilities[0]!.effect

private def gJacePrompt := (gJaceBoard.change (.pushContinuationFrame {})).applyAbilityEffect ⟨2⟩ jaceTaxEff #[]

private def gJaceOpp := mustApply gJacePrompt ⟨0⟩ .decline

#guard
  let duringAbDef : CardDef := {
    bear with
    name := "P24i4 During-Your-Turn Bear"
    activatedAbilities := #[
      activated (Effect.gainLife 1) (ManaCost.empty) (condition? := some .isYourTurn)
    ]
  }
  let fsSelfDef : CardDef := {
    bear with
    name := "P24i4 First Strike Self"
    staticAbilities := #[.firstStrikeDuringYourTurn]
  }
  let eqLordDef : CardDef := {
    bear with
    name := "P24i4 Equipped Team Lord"
    staticAbilities := #[.equippedCreaturesHaveKeywordsDuringYourTurn #[Keyword.vigilance]]
  }
  let eqHexUnblockDef : CardDef := {
    name := "P24i4 Cloak Equipment"
    types := #[.artifact]
    subtypes := #[.equipment]
    staticAbilities := #[.equippedHexproofUnblockableDuringYourTurn]
  }
  let plainEqDef : CardDef := {
    name := "P24i4 Plain Equipment"
    types := #[.artifact]
    subtypes := #[.equipment]
  }
  let oppCombatDmgWatcherDef : CardDef := {
    bear with
    name := "P24i4 Combat Dmg Watcher"
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .opponentsDealtCombatDamageYourTurn
        { body := Instruction.gainLifeFixed 1 }
        (grouping := .oncePerBatch)
    ]
  }
  let gAct :=
    (addPermanent (addPermanent gBase duringAbDef ⟨1⟩ ⟨1⟩) duringAbDef ⟨2⟩ ⟨2⟩)
  let mateAbId := (gAct.battlefield.filter (fun o => o.name == duringAbDef.name && o.controller == some ⟨1⟩))[0]!.id
  let oppAbId := (gAct.battlefield.filter (fun o => o.name == duringAbDef.name && o.controller == some ⟨2⟩))[0]!.id
  let mateActOk := ((gAct.change (.priority ⟨1⟩)).apply ⟨1⟩ (.activate mateAbId 0)).isOk
  let oppActBlocked := !((gAct.change (.priority ⟨2⟩)).apply ⟨2⟩ (.activate oppAbId 0)).isOk
  let gKw :=
    let g := addPermanent (addPermanent gBase fsSelfDef ⟨1⟩ ⟨1⟩) fsSelfDef ⟨2⟩ ⟨2⟩
    let g := addPermanent (addPermanent g eqLordDef ⟨1⟩ ⟨1⟩) eqLordDef ⟨2⟩ ⟨2⟩
    let g := addPermanent (addPermanent g bear ⟨1⟩ ⟨1⟩) bear ⟨2⟩ ⟨2⟩
    let g := addPermanent (addPermanent g plainEqDef ⟨1⟩ ⟨1⟩) plainEqDef ⟨2⟩ ⟨2⟩
    let g := addPermanent (addPermanent g eqHexUnblockDef ⟨1⟩ ⟨1⟩) eqHexUnblockDef ⟨2⟩ ⟨2⟩
    let mateBear := (g.battlefield.filter (fun o => o.name == bear.name && o.controller == some ⟨1⟩))[0]!
    let oppBear := (g.battlefield.filter (fun o => o.name == bear.name && o.controller == some ⟨2⟩))[0]!
    let mateEq := (g.battlefield.filter (fun o => o.name == plainEqDef.name && o.controller == some ⟨1⟩))[0]!
    let oppEq := (g.battlefield.filter (fun o => o.name == plainEqDef.name && o.controller == some ⟨2⟩))[0]!
    let mateCloak := (g.battlefield.filter (fun o => o.name == eqHexUnblockDef.name && o.controller == some ⟨1⟩))[0]!
    let oppCloak := (g.battlefield.filter (fun o => o.name == eqHexUnblockDef.name && o.controller == some ⟨2⟩))[0]!
    let g := ((g.attachSourceTo mateEq mateBear).attachSourceTo oppEq oppBear)
    let g := ((g.attachSourceTo mateCloak (g.object! mateBear.id)).attachSourceTo oppCloak (g.object! oppBear.id))
    (g.createEffect (.firstStrikeOnYourTurn mateBear.id) (cause := some testCause)).createEffect
      (.firstStrikeOnYourTurn oppBear.id) (cause := some testCause)
  let mateSelf := (gKw.battlefield.filter (fun o => o.name == fsSelfDef.name && o.controller == some ⟨1⟩))[0]!
  let oppSelf := (gKw.battlefield.filter (fun o => o.name == fsSelfDef.name && o.controller == some ⟨2⟩))[0]!
  let mateHost := (gKw.battlefield.filter (fun o => o.name == bear.name && o.controller == some ⟨1⟩))[0]!
  let oppHost := (gKw.battlefield.filter (fun o => o.name == bear.name && o.controller == some ⟨2⟩))[0]!
  -- `.opponentsDealtCombatDamageYourTurn`: combat damage to `⟨2⟩` during `⟨0⟩`'s turn fires `⟨1⟩`'s watcher, not `⟨3⟩`'s:
  let gTrig0 :=
    addPermanent (addPermanent gBase oppCombatDmgWatcherDef ⟨1⟩ ⟨1⟩) oppCombatDmgWatcherDef ⟨3⟩ ⟨3⟩
  let mateWId := (gTrig0.battlefield.filter (fun o => o.name == oppCombatDmgWatcherDef.name && o.controller == some ⟨1⟩))[0]!.id
  let gTrig1 := gTrig0.withBatch (some testCause) fun g =>
    g.record (GameEvent.damagedPlayer g.turnNumber (g.snapshot (g.object! mateWId)) ⟨2⟩ 2 (combat := true) (cause := testCause))
  -- `Triggers.becomeTapped`: `during == true` for teammate `⟨1⟩` and `false` for opponent `⟨2⟩`:
  let gTap1 := gKw.becomeTapped mateHost (cause := some testCause)
  let gTap2 := gTap1.becomeTapped oppHost (cause := some testCause)
  let tapDuringOf (oid : ObjectId) : Option Bool :=
    gTap2.events.findSomeRev? fun e =>
      match e.change with
      | .rules (.permanent (.tapped eo d)) => if eo.id == some oid then some d else none
      | _ => none
  let jace2Obj := (gJaceBoard.battlefield.filter (fun o => o.name == jacePw24i4.name && o.controller == some ⟨2⟩))[0]!
  let gJaceMate := gJaceBoard.applyAbilityEffect ⟨1⟩ jaceTaxEff #[]
  mustHold "2.activeTeamDuringYourTurnOk" (gBase.isOnActiveTeam ⟨0⟩) &&
  mustHold "2.activeTeamDuringYourTurnOk" (gBase.isOnActiveTeam ⟨1⟩) &&
  mustHold "2.activeTeamDuringYourTurnOk" (!gBase.isOnActiveTeam ⟨2⟩) &&
  mustHold "2.activeTeamDuringYourTurnOk" mateActOk &&
  mustHold "2.activeTeamDuringYourTurnOk" oppActBlocked &&
  mustHold "2.activeTeamDuringYourTurnOk" (gKw.hasFirstStrike mateSelf) &&
  mustHold "2.activeTeamDuringYourTurnOk" (!gKw.hasFirstStrike oppSelf) &&
  mustHold "2.activeTeamDuringYourTurnOk" (gKw.hasVigilance mateHost) &&
  mustHold "2.activeTeamDuringYourTurnOk" (!gKw.hasVigilance oppHost) &&
  mustHold "2.activeTeamDuringYourTurnOk" (gKw.hasHexproof mateHost) &&
  mustHold "2.activeTeamDuringYourTurnOk" (gKw.hasCantBeBlocked mateHost) &&
  mustHold "2.activeTeamDuringYourTurnOk" (!gKw.hasHexproof oppHost) &&
  mustHold "2.activeTeamDuringYourTurnOk" (!gKw.hasCantBeBlocked oppHost) &&
  mustHold "2.activeTeamDuringYourTurnOk" (gKw.hasFirstStrike mateHost) &&
  mustHold "2.activeTeamDuringYourTurnOk" (!gKw.hasFirstStrike oppHost) &&
  mustHold "2.activeTeamDuringYourTurnOk" (gTrig1.waitingTriggers.size == 1) &&
  mustHold "2.activeTeamDuringYourTurnOk" (gTrig1.waitingTriggers[0]!.controller == ⟨1⟩) &&
  mustHold "2.replay" (replayOk #[gTrig1]) &&
  mustHold "2.activeTeamDuringYourTurnOk" (tapDuringOf mateHost.id == some true) &&
  mustHold "2.activeTeamDuringYourTurnOk" (tapDuringOf oppHost.id == some false) &&
  mustHold "2.replay" (replayOk #[gKw]) &&
  mustHold "2.replay" (replayOk #[gTap2]) &&
  mustHold "2.activeTeamDuringYourTurnOk" (gJaceMate.pending == .none) &&
  mustHold "2.activeTeamDuringYourTurnOk" (!gJaceMate.cantAttackJace ⟨0⟩ jace2Obj) &&
  mustHold "2.replay" (replayOk #[gJaceMate]) &&
  mustHold "2.activeTeamDuringYourTurnOk" (match gJacePrompt.pending with
     | .resolutionChoice ⟨0⟩ (.chooseBool _ (some cost) _ _ (.interp true none) ..) =>
       cost.soleGenericMana? == some 2
     | _ => false) &&
  mustHold "2.activeTeamDuringYourTurnOk" (gJaceOpp.cantAttackJace ⟨0⟩ (gJaceOpp.object! jace2Obj.id))

#guard
  let jace3Obj := (gJaceBoard.battlefield.filter (fun o => o.name == jacePw24i4.name && o.controller == some ⟨3⟩))[0]!
  mustHold "2.activeTeamDuringYourTurnOk" (!gJaceOpp.cantAttackJace ⟨0⟩ (gJaceOpp.object! jace3Obj.id)) &&
  mustHold "2.replay" (replayOk #[gJacePrompt]) &&
  mustHold "2.replay" (replayOk #[gJaceOpp])

end Part5G2

-- 3. CR 102.3 / 103.1a / 724.5 / 800.4a,m / 805.3 / 805.8 / 805.10a / 810.2 / 810.8a / 810.11:
--    Starting team first seat (`Start.startWithRng`), CR 805.8 shared team extra turns,
--    all 6 `matchesTrigger` `opp` arms, player-control edge cases, and `3+`-seat team win logs.
namespace Part5G3

-- 3b. CR 805.8 shared team extra turns:
--     On Seat `⟨0⟩`'s regular turn 1, `Effect.extraTurn` for teammate `⟨1⟩` queues `#[⟨0⟩, ⟨1⟩]`,
--     finishes regular Seat `⟨1⟩` (turn 1) first, then runs extra Seat `⟨0⟩` -> extra Seat `⟨1⟩` (both turn 2,
--     `powerUpsForbidden`), then advances to opposing Seat `⟨2⟩` (turn 3, `!powerUpsForbidden`):
private def gEx0 := mkTwoHeadedGiant24i4

#guard
  -- 3a. `Start.startWithRng` with `startingPlayer := none` picks only team first seats (`⟨0⟩` or `⟨2⟩`):
  let startSeats := (Array.range 16).map fun s =>
    match Start.start {
      seats := #[
        { name := "Chandra", deck := testRedDeck, teammate := some ⟨1⟩ },
        { name := "Nissa", deck := testGreenDeck, teammate := some ⟨0⟩ },
        { name := "Liliana", deck := testRedDeck, teammate := some ⟨3⟩ },
        { name := "Jace", deck := testGreenDeck, teammate := some ⟨2⟩ }
      ]
      format := .constructed
      seed := (s + 1).toUInt64
      startingPlayer := none
    } with
    | .ok g => g.startingPlayer
    | .error e => panic! e
  let startTeamFirstSeatOk :=
    startSeats.all (fun p => p == ⟨0⟩ || p == ⟨2⟩) &&
    startSeats.contains ⟨0⟩ &&
    startSeats.contains ⟨2⟩
  let gExQueued := gEx0.applyEffect ⟨1⟩ { body := .turn (.extraTurn .you (some (.player (.forbidAbilityActivation .any .powerUp)))) } #[]
  let gExRegMate := gExQueued.startNextTurnAndBegin
  let gExTurnSeat0 := gExRegMate.startNextTurnAndBegin
  let gExTurnSeat1 := gExTurnSeat0.startNextTurnAndBegin
  let gExAfter := gExTurnSeat1.startNextTurnAndBegin
  let sharedExtraTurnOk :=
    gExQueued.log.any (·.contains "Chandra and Nissa take an extra turn") &&
    gExQueued.extraTurnPlayers == #[⟨0⟩, ⟨1⟩] &&
    gExRegMate.activePlayer == ⟨1⟩ &&
    gExRegMate.turnNumber == 1 &&
    !gExRegMate.powerUpsForbidden &&
    gExRegMate.extraTurnPlayers == #[⟨0⟩, ⟨1⟩] &&
    gExTurnSeat0.activePlayer == ⟨0⟩ &&
    gExTurnSeat0.turnNumber == 2 &&
    gExTurnSeat0.powerUpsForbidden &&
    gExTurnSeat0.extraTurnPlayers == #[⟨1⟩] &&
    !gExTurnSeat0.isSharedTurnFinalSeat &&
    gExTurnSeat1.activePlayer == ⟨1⟩ &&
    gExTurnSeat1.turnNumber == 2 &&
    gExTurnSeat1.powerUpsForbidden &&
    gExTurnSeat1.extraTurns.isEmpty &&
    gExTurnSeat1.isSharedTurnFinalSeat &&
    gExAfter.activePlayer == ⟨2⟩ &&
    gExAfter.turnNumber == 3 &&
    !gExAfter.powerUpsForbidden
  mustHold "3a.startTeamFirstSeatOk" startTeamFirstSeatOk &&
  mustHold "3b.sharedExtraTurnOk" sharedExtraTurnOk &&
  mustHold "3.replay" (replayOk #[gExQueued]) &&
  mustHold "3.replay" (replayOk #[gExRegMate]) &&
  mustHold "3.replay" (replayOk #[gExTurnSeat0]) &&
  mustHold "3.replay" (replayOk #[gExTurnSeat1]) &&
  mustHold "3.replay" (replayOk #[gExAfter])

#guard
  -- 3c. All 6 `GameEvent.matchesTrigger` `opp` arms exclude teammates (`⟨1⟩`) and match opponents (`⟨2⟩`):
  let gSnap := addPermanent gEx0 bear ⟨1⟩ ⟨1⟩
  let smallSnap := { (gSnap.snapshot (gSnap.battlefield[0]!)) with power := some 1 }
  let eAtkYouMate := GameEvent.attackersDeclared 1 ⟨1⟩ #[(smallSnap, .player ⟨0⟩)]
  let eAtkYouOpp := GameEvent.attackersDeclared 1 ⟨2⟩ #[({ smallSnap with controller := some ⟨2⟩ }, .player ⟨0⟩)]
  let eAtkOppVsMate := GameEvent.attackersDeclared 1 ⟨0⟩ #[(smallSnap, .player ⟨1⟩)]
  let eAtkOppVsOpp := GameEvent.attackersDeclared 1 ⟨0⟩ #[(smallSnap, .player ⟨2⟩)]
  let eBlkMate := GameEvent.blockersDeclared 1 ⟨1⟩ #[({ smallSnap with controller := some ⟨1⟩ }, ⟨99⟩)]
  let eBlkOpp := GameEvent.blockersDeclared 1 ⟨2⟩ #[({ smallSnap with controller := some ⟨2⟩ }, ⟨99⟩)]
  let eBegCombatMate := GameEvent.stepBegan 1 .beginningOfCombat (active := ⟨1⟩)
  let eBegCombatOpp := GameEvent.stepBegan 1 .beginningOfCombat (active := ⟨2⟩)
  let eDrawStepMate := GameEvent.stepBegan 1 .draw (active := ⟨1⟩)
  let eDrawStepOpp := GameEvent.stepBegan 1 .draw (active := ⟨2⟩)
  let eLoyaltyMate := GameEvent.abilityActivated 1 ⟨99002⟩ smallSnap ⟨1⟩
    (.nonMana (some 1) false false false none false) (cause := some testCause)
  let eLoyaltyOpp := GameEvent.abilityActivated 1 ⟨99003⟩ smallSnap ⟨2⟩
    (.nonMana (some 1) false false false none false) (cause := some testCause)
  let oppAttacksYouPat : TriggerPattern :=
    .attacks (.all #[.hasType .creature, .controlledBy .opponent]) (.playerOrPlaneswalker .you)
  let matchesOppArmsOk :=
    !eventMatchesViaCore gEx0 eAtkYouMate ⟨0⟩ none oppAttacksYouPat &&
    eventMatchesViaCore gEx0 eAtkYouOpp ⟨0⟩ none oppAttacksYouPat &&
    !eventMatchesViaCore gEx0 eAtkOppVsMate ⟨0⟩ none .creaturesAttackYourOpponent &&
    eventMatchesViaCore gEx0 eAtkOppVsOpp ⟨0⟩ none .creaturesAttackYourOpponent &&
    !eventMatchesViaCore gEx0 eBlkMate ⟨0⟩ none .opponentSmallCreatureBlocks &&
    eventMatchesViaCore gEx0 eBlkOpp ⟨0⟩ none .opponentSmallCreatureBlocks &&
    !eventMatchesViaCore gEx0 eBegCombatMate ⟨0⟩ none (.stepBegins .beginningOfCombat (.player .opponent)) &&
    eventMatchesViaCore gEx0 eBegCombatOpp ⟨0⟩ none (.stepBegins .beginningOfCombat (.player .opponent)) &&
    !eventMatchesViaCore gEx0 eDrawStepMate ⟨0⟩ none .stepEachOpponentDrawStep &&
    eventMatchesViaCore gEx0 eDrawStepOpp ⟨0⟩ none .stepEachOpponentDrawStep &&
    !eventMatchesViaCore gEx0 eLoyaltyMate ⟨0⟩ none .opponentActivatesLoyaltyAbility &&
    eventMatchesViaCore gEx0 eLoyaltyOpp ⟨0⟩ none .opponentActivatesLoyaltyAbility
  -- 3d. Player-control edge cases:
  --     (i) `.controlsPlayer ⟨2⟩ true` in `expireUntilNextTurnEffects ⟨3⟩` stays while teammate `⟨2⟩` lives,
  --         and expires via `g.areTeammates ⟨2⟩ ⟨3⟩` once both teammates have `.lost == true`;
  --     (ii) `controllingPlayerOf?` returns `some ⟨1⟩` while `⟨1⟩` lives and `none` once `(g.player ⟨1⟩).lost`:
  let gCtrlEdge0 :=
    gEx0.createEffect (.playerControl ⟨0⟩ ⟨2⟩ true) (cause := some testCause)
  let gCtrlMateAlive := gCtrlEdge0.expireUntilNextTurnEffects ⟨3⟩
  let gCtrlTeamLost :=
    ((gCtrlEdge0.record (GameEvent.playerLost 1 ⟨2⟩ .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))).record
      (GameEvent.playerLost 1 ⟨3⟩ .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))).expireUntilNextTurnEffects ⟨3⟩
  let gLiveCtrl0 := mkThreePlayer24i4.createEffect (.playerControl ⟨1⟩ ⟨2⟩ false) (cause := some testCause)
  let gLostCtrl0 :=
    gLiveCtrl0.record (GameEvent.playerLost 1 ⟨1⟩ .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))
  let playerControlEdgeOk :=
    !gCtrlMateAlive.controlOnNextTakenTurn.isEmpty &&
    gCtrlTeamLost.controlOnNextTakenTurn.isEmpty &&
    gLiveCtrl0.controllingPlayerOf? ⟨2⟩ == some ⟨1⟩ &&
    gLostCtrl0.controllingPlayerOf? ⟨2⟩ == none
  mustHold "3c.matchesOppArmsOk" matchesOppArmsOk &&
  mustHold "3d.playerControlEdgeOk" playerControlEdgeOk &&
  mustHold "3.replay" (replayOk #[gCtrlMateAlive]) &&
  mustHold "3.replay" (replayOk #[gCtrlTeamLost]) &&
  mustHold "3.replay" (replayOk #[gLiveCtrl0]) &&
  mustHold "3.replay" (replayOk #[gLostCtrl0])

#guard
  -- 3e. `3+`-seat team win logs in `Leaving.decideGameIfFinished` and `TriggeredAbilities`:
  let gTriTeam : Game :=
    match Start.start {
      seats := #[
        { name := "P0", deck := testRedDeck, teammate := some ⟨1⟩ },
        { name := "P1", deck := testGreenDeck, teammate := some ⟨2⟩ },
        { name := "P2", deck := testRedDeck, teammate := some ⟨0⟩ },
        { name := "P3", deck := testGreenDeck }
      ]
      format := .constructed
      seed := 246
      startingPlayer := some 0
    } with
    | .ok g => (keepOpeningHands g 30).advanceStep
    | .error e => panic! e
  let gTriConcede := gTriTeam.concede ⟨3⟩
  let winTrigAb : TriggeredAbility :=
    TriggeredAbility.mkTrigger .stepYourUpkeep { body := .player (.setStatus .you .winGame) }
  let gTriTrigWin := gTriTeam.applyTriggeredAbility ⟨0⟩ winTrigAb none
  let threeSeatWinLogsOk :=
    gTriConcede.over &&
    gTriConcede.log.any (· == "P0, P1, and P2 win the game") &&
    gTriTrigWin.over &&
    gTriTrigWin.log.any (· == "P0, P1, and P2 win the game")
  mustHold "3e.threeSeatWinLogsOk" threeSeatWinLogsOk &&
  mustHold "3.replay" (replayOk #[gTriConcede]) &&
  mustHold "3.replay" (replayOk #[gTriTrigWin])

end Part5G3

-- 4. CR 704.3 / 704.5j / 704.8 / 800.4a:
--    Start-of-pass CR 704.5j `legendRuleGroups` evaluated before
--    `GameEvent.playerLost`, CR 704.5q counter annihilation, `dyingCreatures`, and `pwMoves`.
namespace Part5G4

#guard
  let zeroZero24i4 : CardDef := creature "P24i4 0/0" ManaCost.empty #[.spirit] 0 0
  let legDiesWatcherDef : CardDef := {
    legendaryCreature "P24i4 Dying Legend" ManaCost.empty #[.spirit] 2 2 with
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .thisDies { body := Instruction.gainLifeFixed 1 }
    ]
  }
  -- 4a. Before `GameEvent.playerLost`: in a 3-player game, `⟨1⟩` at 0 life controls two copies of `⟨0⟩`'s
  --     legendary creature; Pass 1 still applies CR 704.5j before `⟨1⟩` leaves the game at end of Pass 1:
  let gLostLeg0 : Game :=
    let g := addPermanent (addPermanent mkThreePlayer24i4 legDiesWatcherDef ⟨0⟩ ⟨1⟩) legDiesWatcherDef ⟨0⟩ ⟨1⟩
    g.loseLife ⟨1⟩ 20 (cause := some testCause)
  let gLostLeg1 := gLostLeg0.checkSBA
  let beforePlayerLostOk :=
    (gLostLeg1.player ⟨1⟩).lost &&
    (gLostLeg1.player ⟨1⟩).leftTheGame &&
    ((gLostLeg1.player ⟨0⟩).graveyard.any (fun id => (gLostLeg1.object! id).name == legDiesWatcherDef.name)) &&
    gLostLeg1.log.any (·.contains "legend rule, CR 704.5j")
  -- 4b. Before CR 704.5q counter annihilation: `annihHost` loses its `+1/+1` counter in 704.5q,
  --     yet two `Grizzly Bears` made Legendary by `.whileSourceHasCounter annihHostId .plusOnePlusOne`
  --     at start of Pass 1 still pause on `Pending.chooseLegend`:
  let gAnnih0 : Game :=
    let g := addPermanent (addPermanent (addPermanent miniAfterDraw hero me me) bear me me) bear me me
    let hostId := (g.battlefield.filter (·.name == hero.name))[0]!.id
    let bIds := (g.battlefield.filter (·.name == bear.name)).map (·.id)
    let g := (g.recordPutCounters hostId .plusOnePlusOne 1).recordPutCounters hostId .minusOneMinusOne 1
    g.createEffect (.layered (.objects bIds) (.types .add #[] #[] #[.legendary])
      (.whileSourceHasCounter hostId .plusOnePlusOne)) (cause := some testCause)
  let gAnnih1 := gAnnih0.checkSBA
  let gAnnihKept :=
    match gAnnih1.pending with
    | .chooseLegend p _ ids => mustApply gAnnih1 p (.keepLegend ids[0]!)
    | _ => gAnnih1
  let beforeCounterAnnihOk :=
    (match gAnnih1.pending with
     | .chooseLegend p nm ids => p == me && nm == bear.name && ids.size == 2
     | _ => false) &&
    (gAnnihKept.battlefield.filter (·.name == bear.name)).size == 1
  -- 4c. Before `dyingCreatures` (both directions):
  --     (i) 0/0 `zeroZero24i4` granting `.legendary` dies in `dyingCreatures`, yet Pass 1 still pauses on `chooseLegend`;
  --     (ii) 0/0 `zeroZero24i4` suppressing legend rule (`.legendRuleOff`) keeps Pass 1 from prompting `chooseLegend`,
  --          then Pass 2 prompts `chooseLegend` after the 0/0 dies!
  let gZeroGrant0 : Game :=
    let g := addPermanent (addPermanent (addPermanent miniAfterDraw zeroZero24i4 me me) bear me me) bear me me
    let zId := (g.battlefield.filter (·.name == zeroZero24i4.name))[0]!.id
    let bIds := (g.battlefield.filter (·.name == bear.name)).map (·.id)
    g.createEffect (.layered (.objects bIds) (.types .add #[] #[] #[.legendary])
      (.whileSourceOnBattlefield zId)) (cause := some testCause)
  let gZeroGrant1 := gZeroGrant0.checkSBA
  let gZeroBox0 : Game :=
    let g := addPermanent (addPermanent (addPermanent miniAfterDraw zeroZero24i4 me me) legDiesWatcherDef me me) legDiesWatcherDef me me
    let zId := (g.battlefield.filter (·.name == zeroZero24i4.name))[0]!.id
    g.createEffect (.playerRule me .legendRuleOff (.whileSourceOnBattlefield zId)) (cause := some testCause)
  let (gZeroBoxPass1, _) := gZeroBox0.checkSBACounted
  let gZeroBoxAll := gZeroBox0.checkSBA
  let beforeDyingCreaturesOk :=
    !(gZeroGrant1.battlefield.any (·.name == zeroZero24i4.name)) &&
    (match gZeroGrant1.pending with
     | .chooseLegend p nm ids => p == me && nm == bear.name && ids.size == 2
     | _ => false) &&
    !(gZeroBoxPass1.battlefield.any (·.name == zeroZero24i4.name)) &&
    gZeroBoxPass1.pending == .none &&
    (match gZeroBoxAll.pending with
     | .chooseLegend p nm ids => p == me && nm == legDiesWatcherDef.name && ids.size == 2
     | _ => false)
  mustHold "4a.beforePlayerLostOk" beforePlayerLostOk &&
  mustHold "4.replay" (replayOk #[gLostLeg1]) &&
  mustHold "4b.beforeCounterAnnihOk" beforeCounterAnnihOk &&
  mustHold "4.replay" (replayOk #[gAnnih1]) &&
  mustHold "4.replay" (replayOk #[gAnnihKept]) &&
  mustHold "4c.beforeDyingCreaturesOk" beforeDyingCreaturesOk &&
  mustHold "4.replay" (replayOk #[gZeroGrant1]) &&
  mustHold "4.replay" (replayOk #[gZeroBoxPass1]) &&
  mustHold "4.replay" (replayOk #[gZeroBoxAll])

#guard
  -- 4d. Before `pwMoves`: 0-loyalty planeswalker granting `.legendary` leaves in `pwMoves`, yet Pass 1 still pauses on `chooseLegend`:
  let zeroPwDef : CardDef := {
    name := "P24i4 Zero Loyalty PW"
    types := #[.planeswalker]
    loyalty := some 0
  }
  let gPwGrant0 : Game :=
    let g := addPermanent (addPermanent (addPermanent miniAfterDraw zeroPwDef me me) bear me me) bear me me
    let pwId := (g.battlefield.filter (·.name == zeroPwDef.name))[0]!.id
    let bIds := (g.battlefield.filter (·.name == bear.name)).map (·.id)
    g.createEffect (.layered (.objects bIds) (.types .add #[] #[] #[.legendary])
      (.whileSourceOnBattlefield pwId)) (cause := some testCause)
  let gPwGrant1 := gPwGrant0.checkSBA
  let beforePwMovesOk :=
    !(gPwGrant1.battlefield.any (·.name == zeroPwDef.name)) &&
    (match gPwGrant1.pending with
     | .chooseLegend p nm ids => p == me && nm == bear.name && ids.size == 2
     | _ => false)
  mustHold "4d.beforePwMovesOk" beforePwMovesOk &&
  mustHold "4.replay" (replayOk #[gPwGrant1])

end Part5G4

-- 5. CR 613.1d,f / 703.4f / 704.5s / 715.2d / 715.3c / 715.4:
--    Layer 4 (`g.hasSubtype o .saga`) and Layer 6 (`g.retainsPrintedAbilities o`) Saga checks across
--    `StateBasedActions.checkSBACounted`, `Triggers.addLoreAfterDrawStep`, `Core.loreAmongSagas`, and `Entering.finishOneResolution`.
#guard
  let sagaDef24 : CardDef :=
    saga "P24i4 Saga" ManaCost.empty "" "I" #[chapter "I" "You gain 1 life." (Effect.gainLife 1)]
  let tomDef24 : CardDef := {
    legendaryCreature "P24i4 Tom Watcher" ManaCost.empty #[.god, .bard] 4 4 with
    staticAbilities := #[.hexproofIndestructibleIfLore 4]
  }
  let gBase :=
    insertObject (addPermanent miniAfterDraw tomDef24 me me) sagaDef24 me .battlefield (some me)
      { summoningSick := false, counters := #[(.lore, 1)] }
  let sagaId := (gBase.battlefield.filter (·.name == sagaDef24.name))[0]!.id
  let sagaSnap := gBase.snapshot (gBase.object! sagaId)

  -- 5a. Layer 6 ability removal (`.abilities {} .all`): retains `.saga` subtype (`loreAmongSagas == 1`),
  --     but `retainsPrintedAbilities == false`, so `addLoreAfterDrawStep`, `checkSBA` 704.5s, and `finalSagaPlayer?` do NOT fire:
  let gL6 := gBase.createEffect (.layered (.objects #[sagaId]) (.abilities {} .all) .indefinite) (cause := some testCause)
  let gL6AfterDraw := gL6.addLoreAfterDrawStep
  let gL6AfterSba := gL6.checkSBA
  let gL6Fin := gL6.finishOneResolution (.ability ⟨99901⟩ sagaSnap me (some sagaId) (some 1))
  let layer6SagaOk :=
    gL6.hasSubtype (gL6.object! sagaId) .saga &&
    !gL6.retainsPrintedAbilities (gL6.object! sagaId) &&
    gL6.loreAmongSagas me == 1 &&
    (gL6AfterDraw.object! sagaId).status.lore == 1 &&
    (gL6AfterSba.object! sagaId).isOnBattlefield &&
    !gL6Fin.log.any (·.contains "last ability triggers")

  -- 5b. Layer 4 subtype removal (`.types .set #[.artifact] #[] #[]`): loses `.saga` subtype (`loreAmongSagas == 0`),
  --     even while `retainsPrintedAbilities == true`, so `addLoreAfterDrawStep`, `checkSBA` 704.5s, and `finalSagaPlayer?` do NOT fire:
  let gL4 := gBase.createEffect (.layered (.objects #[sagaId]) (.types .set #[.artifact] #[] #[]) .indefinite) (cause := some testCause)
  let gL4AfterDraw := gL4.addLoreAfterDrawStep
  let gL4AfterSba := gL4.checkSBA
  let gL4Fin := gL4.finishOneResolution (.ability ⟨99902⟩ sagaSnap me (some sagaId) (some 1))
  let layer4SagaOk :=
    !gL4.hasSubtype (gL4.object! sagaId) .saga &&
    gL4.retainsPrintedAbilities (gL4.object! sagaId) &&
    gL4.loreAmongSagas me == 0 &&
    (gL4AfterDraw.object! sagaId).status.lore == 1 &&
    (gL4AfterSba.object! sagaId).isOnBattlefield &&
    !gL4Fin.log.any (·.contains "last ability triggers")

  -- Control check: without Layer 4/6 overrides, `finishOneResolution` logs Tom's trigger and `checkSBA` sacrifices the Saga!
  let gNormalFin := gBase.finishOneResolution (.ability ⟨99903⟩ sagaSnap me (some sagaId) (some 1))
  let gNormalSba := gBase.checkSBA
  let normalControlOk :=
    gNormalFin.log.any (·.contains "last ability triggers") &&
    !gNormalSba.battlefield.any (·.id == sagaId)

  mustHold "5a.layer6SagaOk" layer6SagaOk &&
  mustHold "5b.layer4SagaOk" layer4SagaOk &&
  mustHold "5c.normalControlOk" normalControlOk &&
  mustHold "5.replay" (replayOk #[gL6AfterDraw, gL6AfterSba, gL6Fin, gL4AfterDraw, gL4AfterSba, gL4Fin, gNormalFin, gNormalSba])

end Phase24Item4EventAlignment

section Phase25Item1EventAlignment

private def mkThreePlayer25i1 (_seed : UInt64 := 0) : Game := miniThreePlayer

-- 1. CR 117.3 / 603.2c / 603.3b / 610.3 / 616.1 / 800.4a,f,h:
--    Generalized paused-batch preservation (`restorePausedBatch` for non-discard `currentBatch`)
--    and brand-new `Pending.chooseReplacement` opened inside `redirectPendingAfterLeave`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let gBase := mkThreePlayer25i1
  let leylineA : CardDef := { name := "P25i1 Leyline A", types := #[.enchantment] }
  let leylineB : CardDef := { name := "P25i1 Leyline B", types := #[.enchantment] }
  let gWithBears :=
    addPermanent (addPermanent (addPermanent (addPermanent gBase bear p0 p0) bear p2 p2) leylineA p0 p0) leylineB p0 p0
  let b0 := (gWithBears.battlefield.filter (fun o => o.name == bear.name && o.controller == some p0))[0]!.id
  let b2 := (gWithBears.battlefield.filter (fun o => o.name == bear.name && o.controller == some p2))[0]!.id
  let leyA := (gWithBears.battlefield.filter (·.name == leylineA.name))[0]!.id
  let leyB := (gWithBears.battlefield.filter (·.name == leylineB.name))[0]!.id
  let ridExileA : ReplacementId := { kind := .exileOppDeath, object := some leyA }
  let ridExileB : ReplacementId := { kind := .exileOppDeath, object := some leyB }
  let gTwoExiles :=
    (gWithBears.createEffect
      (.replacement { id := ridExileA, source := some leyA, controller := some p0, affectedPlayer := p2,
                      kind := .exileInsteadOfGraveyard (some b2) false }) (cause := some testCause)).createEffect
      (.replacement { id := ridExileB, source := some leyB, controller := some p0, affectedPlayer := p2,
                      kind := .exileInsteadOfGraveyard (some b2) false }) (cause := some testCause)

  -- 1a. Non-discard `origBid` paused on `Pending.chooseReplacement p2`: `p1` concedes mid-batch;
  --     `leaveBid` runs independently (`leaveBid != origBid`), `origBid` is restored via `restorePausedBatch`,
  --     and once `p2` resolves the replacement choice both `b0` and `b2` share `origBid`:
  let preSacIdx := gTwoExiles.events.size
  let gPausedBatch :=
    gTwoExiles.withBatch (some testCause) fun g =>
      g.sacrificePermanentsLoop #[(p0, b0), (p2, b2)] (preBattlefield := some g.battlefield) (cause := some testCause)
  let origBid? := gPausedBatch.currentBatch.map Prod.fst
  let gAfterP1Concede := mustApply gPausedBatch p1 .concede
  let leaveEvtBatch? :=
    ((gAfterP1Concede.events.extract preSacIdx gAfterP1Concede.events.size).find? (fun e =>
      match e.change with
      | .rules (.player (.leftGame q)) => q == p1
      | _ => false)).bind (·.batch)
  let gResolvedBatch :=
    match gAfterP1Concede.pending with
    | .chooseReplacement chooser cs => mustApply gAfterP1Concede chooser (.chooseReplacement cs[0]!)
    | _ => gAfterP1Concede
  let b0MoveBatch? :=
    ((gResolvedBatch.events.extract preSacIdx gResolvedBatch.events.size).find? (fun e =>
      match e.change with
      | .rules (.zone (.moved prev _ .battlefield ..)) => prev.id == some b0
      | _ => false)).bind (·.batch)
  let b2MoveBatch? :=
    ((gResolvedBatch.events.extract preSacIdx gResolvedBatch.events.size).find? (fun e =>
      match e.change with
      | .rules (.zone (.moved prev _ .battlefield .exile ..)) => prev.id == some b2
      | _ => false)).bind (·.batch)
  let nonDiscardPausedBatchOk :=
    origBid?.isSome &&
    leaveEvtBatch?.isSome &&
    leaveEvtBatch? != origBid? &&
    gAfterP1Concede.currentBatch.map Prod.fst == origBid? &&
    (match gAfterP1Concede.pending with | .chooseReplacement q _ => q == p2 | _ => false) &&
    gResolvedBatch.currentBatch.isNone &&
    gResolvedBatch.pending == .none &&
    b0MoveBatch? == origBid? &&
    b2MoveBatch? == origBid?

  -- 1b. Brand-new `Pending.chooseReplacement` opened on departure
  --     (APNAP `.sacrificeCreatures` on `p1` with `(p2, #[b2])` already chosen when `p1` concedes):
  --     batch stays paused on `Pending.chooseReplacement p2`, and once `p2` resolves it the batch
  --     closes and priority is granted to a living player:
  let gRedirAsk :=
    (gTwoExiles.chainTask (.interp {
      ctx := { controller := p0 }
      queue := #[]
      stack := #[.collectPlayersChoice (.sacrificeCreatures (.hasType .creature)) (some p1) #[] #[(p2, #[b2])]] })).beginResolutionChoice p1
      (.chooseObjects {
        candidates := #[]
        prompt := "sacrifice a creature"
        policy := .range 1 1 false
        defaultPick := .first 1
        action := .resumeInterp
        acceptSacrificeAlias := true
        liveZone? := some .battlefield })
  let gRedirConcede := mustApply gRedirAsk p1 .concede
  let gRedirDone :=
    match gRedirConcede.pending with
    | .chooseReplacement chooser cs => mustApply gRedirConcede chooser (.chooseReplacement cs[0]!)
    | _ => gRedirConcede
  let redirectNewReplacementOk :=
    (match gRedirConcede.pending with | .chooseReplacement q _ => q == p2 | _ => false) &&
    gRedirConcede.currentBatch.isSome &&
    gRedirDone.currentBatch.isNone &&
    gRedirDone.pending == .none &&
    !(gRedirDone.findObject? b2).any (·.isOnBattlefield) &&
    gRedirDone.stillInGame gRedirDone.priority

  mustHold "1a.nonDiscardPausedBatchOk" nonDiscardPausedBatchOk &&
  mustHold "1b.redirectNewReplacementOk" redirectNewReplacementOk &&
  mustHold "1.replay" (replayOk #[gPausedBatch, gAfterP1Concede, gResolvedBatch, gRedirConcede, gRedirDone])

-- 2. CR 400.3 / 608.2c / 614.6 / 616.1 / 701.50 / 800.4a,f–h:
--    Outer `g.pendingReplacement` preservation across `redirectPendingAfterLeave` & `commitEnteringAttackItems`,
--    `.discardChain` departure cleanup (`conniveSource`), and arrival-gated `.extrapolatePick`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gBase := mkThreePlayer25i1

  -- 2a. `.discardChain` final-discarder departure clears `conniveSource`:
  let gConn0 := addPermanent gBase bear p0 p0
  let connBearId := (gConn0.battlefield.filter (·.name == bear.name))[0]!.id
  let gConnAsk :=
    ((gConn0.change (.pushContinuationFrame {})).changes #[
      .conniveSource (some connBearId),
      .pending (.resolutionChoice p1 (.chooseObjects {
        candidates := gConn0.discardableHandIds p1
        prompt := "discard a card"
        policy := .range 1 1 false
        defaultPick := .last 1
        action := .discardChain #[]
        acceptDiscardAlias := true }))])
  let gConnLeft := mustApply gConnAsk p1 .concede
  let discardCleanupOk :=
    gConnLeft.pending == .none &&
    gConnLeft.conniveSource.isNone &&
    gConnLeft.log.any (·.contains "No card is discarded; the conniving creature does not receive a +1/+1 counter")

  -- 2b. Outer task preserved across `redirectPendingAfterLeave` (Palantír optional choice)
  --     and `ResolutionEffects.commitEnteringAttackItems` `.card` branch:
  let palDef : CardDef := { name := "P25i1 Palantir", types := #[.artifact] }
  let gPal0 := insertObject gBase palDef p0 .battlefield (some p0) { counters := #[(.influence, 2)] }
  let palId := (gPal0.battlefield.filter (·.name == palDef.name))[0]!.id
  let p0LifeBefore := (gPal0.player p0).life
  let p0LibBefore := (gPal0.player p0).library.size
  let palOptEff : Effect := {
    targets := .opponent
    body := .optional (.target 0) none
      (Instruction.drawFixed 1)
      (.bind ⟨0⟩ (Instruction.mill (.counterCount (some .influence) .this))
        (.life (.lose (.target 0) (.aggregate .sum (.stat .manaValue) (.stepObjects ⟨0⟩)))))
  }
  let gPalAsk :=
    (gPal0.chainWork (.finishPostStep (.gainLifePlayer p0 5))).applyAbilityEffect p0 palOptEff #[.player p1] (some palId)
  let gPalLeft := mustApply gPalAsk p1 .concede

  let colorCardDef : CardDef := {
    bear with
    name := "P25i1 Entering Attacker"
    staticAbilities := #[.entersTappedUnlessPayLife 2]
  }
  let gAtk0 := insertObject (gBase.beginStep .beginningOfCombat) colorCardDef p0 (.graveyard p0)
  let atkCardId := (gAtk0.player p0).graveyard.back!
  let atkLifeBefore := (gAtk0.player p0).life
  let atkItem : EnteringAttackItem :=
    .card atkCardId p0 p0 false false #[] [] .putOntoBattlefield #[.player p1]
  let gAtkPaused :=
    (gAtk0.chainWork (.finishPostStep (.gainLifePlayer p0 4))).commitEnteringAttackItems
      #[(atkItem, some (.player p1))] (some testCause)
  let gAtkDone :=
    match gAtkPaused.pending with
    | .chooseReplacement chooser _ => mustApply gAtkPaused chooser .decline
    | _ => gAtkPaused

  mustHold "2a.discardCleanupOk" discardCleanupOk &&
  mustHold s!"2b.palLife:{(gPalLeft.player p0).life}!={p0LifeBefore + 5}" ((gPalLeft.player p0).life == p0LifeBefore + 5) &&
  mustHold s!"2b.palLib:{(gPalLeft.player p0).library.size}!={p0LibBefore - 2}" ((gPalLeft.player p0).library.size == p0LibBefore - 2) &&
  mustHold "2b.atkPaused" (match gAtkPaused.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
  mustHold "2b.atkDonePending" (gAtkDone.pending == .none) &&
  mustHold s!"2b.atkDoneLife:{(gAtkDone.player p0).life}!={atkLifeBefore + 4}" ((gAtkDone.player p0).life == atkLifeBefore + 4) &&
  mustHold "2b.atkDoneBf" (gAtkDone.battlefield.any (fun o => o.name == colorCardDef.name && o.status.attacking)) &&
  mustHold "2.replay" (replayOk #[gConnLeft, gPalLeft, gAtkPaused, gAtkDone])

-- 3. CR 101.4 / 118.12a / 121.2 / 121.2c / 603.2c / 701.9b–c:
--    Simultaneous discard batching for *Thirst for Knowledge*, *Garruk, Veiled Butcher* (`garrukDiscardTwoEffect`),
--    and *Variable Chaser // Arc of Fortune* (`eachPlayerMayWheel`).
namespace Part5G8

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def discardWatcherDef : CardDef := {
  bear with
  name := "P25i1 Discard Watcher"
  triggeredAbilities := #[
    TriggeredAbility.ofPattern (.discard .any) (Instruction.gainLifeFixed 1)
      (grouping := .perPlayerInBatch)
  ]
}

-- 3b. *Garruk, Veiled Butcher* (`garrukDiscardTwoEffect`): APNAP choices collected before moving any card,
--     all 4 chosen cards discarded in one shared batch, and `controller` draws 1 card for `p1` (< 2 nonlands):
private def gGarruk0 :=
  insertObject
    (insertObject
      (insertObject
        (insertObject (addPermanent mkThreePlayer25i1 discardWatcherDef p0 p0) bear p1 (.hand p1))
        mountain p1 (.hand p1))
      bear p2 (.hand p2))
    hero p2 (.hand p2)

private def p0HandBefore := (gGarruk0.player p0).hand.size

private def p1Pick := #[
  ((gGarruk0.player p1).hand.filter (fun id => (gGarruk0.object! id).name == bear.name))[0]!,
  ((gGarruk0.player p1).hand.filter (fun id => (gGarruk0.object! id).name == mountain.name))[0]!
]

private def p2Pick := #[
  ((gGarruk0.player p2).hand.filter (fun id => (gGarruk0.object! id).name == bear.name))[0]!,
  ((gGarruk0.player p2).hand.filter (fun id => (gGarruk0.object! id).name == hero.name))[0]!
]

#guard
  -- 3a. *Thirst for Knowledge*: single `discardBatch` across two non-artifacts, `.decline` + two artifacts,
  --     and simultaneous `.choosePermanents #[art1, art2]`, firing `.playerDiscards` once in each case:
  let thirstStoneDef : CardDef := { name := "P25i1 Mind Stone", types := #[.artifact] }
  let gThirst0 :=
    insertObject
      (insertObject
        (insertObject
          (insertObject (addPermanent miniAfterDraw discardWatcherDef p0 p0) thirstStoneDef p0 (.hand p0))
          thirstStoneDef p0 (.hand p0))
        bear p0 (.hand p0))
      hero p0 (.hand p0)
  let stones := ((gThirst0.player p0).hand.filter (fun id => (gThirst0.object! id).name == thirstStoneDef.name)).extract 0 2
  let nonArts := #[
    ((gThirst0.player p0).hand.filter (fun id => (gThirst0.object! id).name == bear.name))[0]!,
    ((gThirst0.player p0).hand.filter (fun id => (gThirst0.object! id).name == hero.name))[0]!
  ]
  let runThirstSeq :=
    let g1 := gThirst0.applyEffect p0 Effect.drawThreeDiscardUnlessArtifact #[]
    let g2 := mustApply g1 p0 (.discard nonArts[0]!)
    mustApply g2 p0 (.discard nonArts[1]!)
  let runThirstDeclineTwoArts :=
    let g1 := mustApply (gThirst0.applyEffect p0 Effect.drawThreeDiscardUnlessArtifact #[]) p0 .decline
    let g2 := mustApply g1 p0 (.discard stones[0]!)
    mustApply g2 p0 (.discard stones[1]!)
  let runThirstSimultaneousTwoArts :=
    let g1 := gThirst0.applyEffect p0 Effect.drawThreeDiscardUnlessArtifact #[]
    mustApply g1 p0 (.choosePermanents stones)
  let oneDiscardTrig (g : Game) : Bool :=
    let moves := (g.events.extract gThirst0.events.size g.events.size).filter (fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ (.hand _) (.graveyard _) .discard ..)) => true
      | _ => false)
    g.pending == .none && g.discardBatch.isNone &&
      moves.size == 2 && moves[0]!.batch.isSome && moves[0]!.batch == moves[1]!.batch &&
      (g.waitingTriggers.size + g.stack.size) == 1
  let thirstBatchOk :=
    oneDiscardTrig runThirstSeq &&
    oneDiscardTrig runThirstDeclineTwoArts &&
    oneDiscardTrig runThirstSimultaneousTwoArts
  let gGarrukStart := gGarruk0.applyEffect p0 garrukDiscardTwoEffect #[]
  let gGarrukMid := mustApply gGarrukStart p1 (.choosePermanents p1Pick)
  let p1StillInHandMid := p1Pick.all (gGarrukMid.player p1).hand.contains
  let gGarrukDone := mustApply gGarrukMid p2 (.choosePermanents p2Pick)
  let garrukMoves := (gGarrukDone.events.extract gGarruk0.events.size gGarrukDone.events.size).filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.hand _) (.graveyard _) .discard ..)) => true
    | _ => false)
  let garrukBatchOk :=
    p1StillInHandMid &&
    gGarrukDone.pending == .none &&
    garrukMoves.size == 4 &&
    garrukMoves[0]!.batch.isSome &&
    garrukMoves.all (fun e => e.batch == garrukMoves[0]!.batch) &&
    (gGarrukDone.player p0).hand.size == p0HandBefore + 1 &&
    (gGarrukDone.waitingTriggers.size + gGarrukDone.stack.size) == 2
  mustHold "3a.thirstBatchOk" thirstBatchOk &&
  mustHold "3.replay" (replayOk #[runThirstSeq]) &&
  mustHold "3.replay" (replayOk #[runThirstDeclineTwoArts]) &&
  mustHold "3.replay" (replayOk #[runThirstSimultaneousTwoArts]) &&
  mustHold "3b.garrukBatchOk" garrukBatchOk &&
  mustHold "3.replay" (replayOk #[gGarrukStart]) &&
  mustHold "3.replay" (replayOk #[gGarrukMid]) &&
  mustHold "3.replay" (replayOk #[gGarrukDone])

#guard
  -- 3b2. *Garruk, Veiled Butcher* across a CR 616.1 replacement pause mid-batch:
  --      draws wait until the single shared batch completes, and an opponent who concedes
  --      during the replacement pause is excluded from the end-of-batch `stillInGame` draw count:
  let gRepSrcs :=
    addPermanent
      (addPermanent gGarruk0 { name := "P25i1 Garruk Rep A", types := #[.enchantment] } p0 p0)
      { name := "P25i1 Garruk Rep B", types := #[.enchantment] } p0 p0
  let gRepA := (gRepSrcs.battlefield.filter (·.name == "P25i1 Garruk Rep A"))[0]!.id
  let gRepB := (gRepSrcs.battlefield.filter (·.name == "P25i1 Garruk Rep B"))[0]!.id
  let gGarrukRep0 :=
    (gRepSrcs.createEffect
      (.replacement { id := { kind := .exileOppDeath, object := some gRepA },
                      source := some gRepA, controller := some p0, affectedPlayer := p1,
                      kind := .exileInsteadOfGraveyard (some p1Pick[0]!) false }) (cause := some testCause)).createEffect
      (.replacement { id := { kind := .exileOppDeath, object := some gRepB },
                      source := some gRepB, controller := some p0, affectedPlayer := p1,
                      kind := .exileInsteadOfGraveyard (some p1Pick[0]!) false }) (cause := some testCause)
  let gGarrukRepStart := gGarrukRep0.applyEffect p0 garrukDiscardTwoEffect #[]
  let gGarrukRepMid := mustApply gGarrukRepStart p1 (.choosePermanents p1Pick)
  let gGarrukRepPaused := mustApply gGarrukRepMid p2 (.choosePermanents p2Pick)
  let gGarrukRepDone :=
    match gGarrukRepPaused.pending with
    | .chooseReplacement chooser cs => mustApply gGarrukRepPaused chooser (.chooseReplacement cs[0]!)
    | _ => gGarrukRepPaused
  let garrukRepMoves := (gGarrukRepDone.events.extract gGarrukRep0.events.size gGarrukRepDone.events.size).filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.hand _) _ .discard ..)) => true
    | _ => false)
  let garrukRepPauseOk :=
    (match gGarrukRepPaused.pending with | .chooseReplacement q _ => q == p1 | _ => false) &&
    gGarrukRepPaused.currentBatch.isSome &&
    (gGarrukRepPaused.player p0).hand.size == p0HandBefore &&
    gGarrukRepDone.pending == .none &&
    gGarrukRepDone.currentBatch.isNone &&
    garrukRepMoves.size == 4 &&
    garrukRepMoves[0]!.batch.isSome &&
    garrukRepMoves.all (fun e => e.batch == garrukRepMoves[0]!.batch) &&
    (gGarrukRepDone.player p0).hand.size == p0HandBefore + 1
  let gGarrukRepLeave := mustApply gGarrukRepPaused p1 .concede
  let garrukRepLeaveOk :=
    gGarrukRepLeave.pending == .none &&
    gGarrukRepLeave.currentBatch.isNone &&
    (gGarrukRepLeave.player p0).hand.size == p0HandBefore
  mustHold "3b2.garrukRepPauseOk" garrukRepPauseOk &&
  mustHold "3.replay" (replayOk #[gGarrukRepDone]) &&
  mustHold "3b2.garrukRepLeaveOk" garrukRepLeaveOk &&
  mustHold "3.replay" (replayOk #[gGarrukRepPaused]) &&
  mustHold "3.replay" (replayOk #[gGarrukRepLeave])

#guard
  -- 3c. *Variable Chaser // Arc of Fortune* (`eachPlayerMayWheel`): APNAP yes/no choices collected before
  --     discarding all accepting players' hands in one shared batch, followed by individual CR 121.2 draws:
  let gWheel0 := addPermanent mkThreePlayer25i1 discardWatcherDef p0 p0
  let p0HandPreWheel := (gWheel0.player p0).hand
  let wheel2Eff : Effect := {
    body := .forEach (.eachPlayer .any) ⟨0⟩
      (Instruction.may (.stepPlayers ⟨0⟩) none
        (.seq #[
          .moveZone (.inZones (.handOf (.stepPlayers ⟨0⟩)) .anyObject) .graveyard .discard {},
          Instruction.drawFixed 2 (.stepPlayers ⟨0⟩)
        ]))
  }
  let gWheelAsk0 := gWheel0.applyEffect p0 wheel2Eff #[]
  let gWheelAsk1 := mustApply gWheelAsk0 p0 .accept
  let p0IntactDuringChoices := (gWheelAsk1.player p0).hand == p0HandPreWheel
  let gWheelAsk2 := mustApply gWheelAsk1 p1 .decline
  let gWheelDone := mustApply gWheelAsk2 p2 .accept
  let wheelMoves := (gWheelDone.events.extract gWheel0.events.size gWheelDone.events.size).filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.hand _) (.graveyard _) .discard ..)) => true
    | _ => false)
  let wheelDraws := (gWheelDone.events.extract gWheel0.events.size gWheelDone.events.size).filter (fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ (.library _) (.hand _) (.draw ..) ..)) => true
    | _ => false)
  let wheelBatchOk :=
    p0IntactDuringChoices &&
    gWheelDone.pending == .none &&
    !wheelMoves.isEmpty &&
    wheelMoves[0]!.batch.isSome &&
    wheelMoves.all (fun e => e.batch == wheelMoves[0]!.batch) &&
    wheelDraws.size == 4 &&
    wheelDraws.all (fun e => e.batch != wheelMoves[0]!.batch) &&
    (gWheelDone.player p0).hand.size == 2 &&
    (gWheelDone.player p2).hand.size == 2 &&
    gWheelDone.log.any (·.contains "keeps their hand") &&
    (gWheelDone.waitingTriggers.size + gWheelDone.stack.size) == 2
  mustHold "3c.wheelBatchOk" wheelBatchOk &&
  mustHold "3.replay" (replayOk #[gWheelAsk0]) &&
  mustHold "3.replay" (replayOk #[gWheelAsk1]) &&
  mustHold "3.replay" (replayOk #[gWheelAsk2]) &&
  mustHold "3.replay" (replayOk #[gWheelDone])

end Part5G8

end Phase25Item1EventAlignment

section Phase25Item2EventAlignment

-- 1. Multi-target / multi-slot target announcement & castability legality:
--    `.upToTwoCreaturesTotalMvAtMost` announcement cap, `.twoNonlandsSharingType` lookahead,
--    and `effectHasEnoughTargets` across cast / mode / trigger / resolution-cast entry points.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let mvCapSpell : CardDef := {
    name := "P25i2 Cap Grab"
    types := #[.sorcery]
    spellAbility := some {
      effect := { targets := .upToTwoCreaturesTotalMvAtMost 3 }
    }
  }
  let oneMvCub : CardDef := {
    name := "P25i2 Cub"
    manaCost := { symbols := #[.colored .green] }
    types := #[.creature]
    power := some (.fixed 1)
    toughness := some (.fixed 1)
  }
  let g0 := emptyHand miniAfterDraw p0
  let (gMv, mvCapObj) :=
    (addPermanent (addPermanent (addPermanent g0 grizzlyBears p0 p0) grizzlyBears p1 p1) oneMvCub p0 p0).allocObject
      mvCapSpell p0 (.hand p0)
  let bears := gMv.battlefield.filter (·.name == grizzlyBears.name)
  let cubId := (gMv.battlefield.filter (·.name == "P25i2 Cub"))[0]!.id
  let gMvProp := mustApply gMv p0 (.cast mvCapObj.id)
  let mvOverRejected :=
    (gMvProp.announceTargetChoices p0
      #[(Target.permanent bears[0]!.id, none), (Target.permanent bears[1]!.id, none)]).toOption.isNone
  let gMvOk :=
    match gMvProp.announceTargetChoices p0
        #[(Target.permanent bears[0]!.id, none), (Target.permanent cubId, none)] with
    | .ok g' => g'
    | .error e => panic! e

  let shareSpell : CardDef := {
    name := "P25i2 Share"
    types := #[.sorcery]
    spellAbility := some { effect := { targets := .twoNonlandsSharingType } }
  }
  let artA : CardDef := { name := "P25i2 Art A", types := #[.artifact] }
  let artB : CardDef := { name := "P25i2 Art B", types := #[.artifact] }
  let loneEnch : CardDef := { name := "P25i2 Ench", types := #[.enchantment] }
  let (gSh, shareObj) :=
    (addPermanent (addPermanent (addPermanent g0 artA p0 p0) artB p0 p0) loneEnch p0 p0).allocObject
      shareSpell p0 (.hand p0)
  let artAId := (gSh.battlefield.filter (·.name == "P25i2 Art A"))[0]!.id
  let artBId := (gSh.battlefield.filter (·.name == "P25i2 Art B"))[0]!.id
  let enchId := (gSh.battlefield.filter (·.name == "P25i2 Ench"))[0]!.id
  let gShProp := mustApply gSh p0 (.cast shareObj.id)
  let slot0 := gShProp.legalProposedTargets p0 (gShProp.object! gShProp.stack.back!.objectId)
  let (validPairOk, gShOk) :=
    match gShProp.announceTargets p0 #[.permanent artAId, .permanent artBId] with
    | .ok g' => (true, g')
    | .error _ => (false, gShProp)
  let invalidPairRejected :=
    match gShProp.announceTargets p0 #[.permanent artAId, .permanent enchId] with
    | .error _ => true
    | .ok _ => false
  let lookaheadOk :=
    slot0.contains (.permanent artAId) &&
    slot0.contains (.permanent artBId) &&
    !slot0.contains (.permanent enchId) &&
    validPairOk &&
    invalidPairRejected

  -- Trigger mode and resolution-cast `effectHasEnoughTargets`:
  let twoArtEff : Effect := { targets := .twoArtifactsYouControl }
  let gOneArt := addPermanent g0 artA p0 p0
  let oneArtObj := (gOneArt.battlefield.filter (·.name == "P25i2 Art A"))[0]!
  let trigNotChoosable := !gOneArt.triggerModeChoosable p0 oneArtObj twoArtEff
  let twoArtSpell : CardDef := { name := "P25i2 Dual Art", types := #[.sorcery], spellAbility := some { effect := twoArtEff }}
  let (gOneArtHand, twoArtCard) := gOneArt.allocObject twoArtSpell p0 (.hand p0)
  let twoArtCardId := twoArtCard.id
  let gResReversed := gOneArtHand.castAsPartOfResolution p0 twoArtCardId
  let resCastReversedOk :=
    !gOneArtHand.canCastFrontFace p0 (gOneArtHand.object! twoArtCardId) &&
    gResReversed.proposedSpell.isNone &&
    gResReversed.stack.isEmpty &&
    (gResReversed.object! twoArtCardId).zone == .hand p0

  mustHold "1.mvCap" (mvOverRejected && gMvOk.stack.back!.targets.size == 2) &&
  mustHold "1.lookahead" lookaheadOk &&
  mustHold "1.enoughTargets" (trigNotChoosable && resCastReversedOk) &&
  mustHold "1.replay" (replayOk #[gMvProp, gMvOk, gShProp, gShOk, gResReversed])

-- 2. CR 118.9a,c alternative-cost exclusivity, `actualCastManaValue`, and `payLifeEqualManaValue`
--    resolution casts (including `{X}` updating `payLife` via `ProposalChange.payLife`) without
--    leaking onto `withoutManaCost := true` casts.
#guard
  let p0 : PlayerId := ⟨0⟩
  let xSpell : CardDef := {
    name := "P25i2 X Drain"
    manaCost := { symbols := #[.x, .colored .black] }
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let fixedThreeMv : CardDef := {
    name := "P25i2 Three Drop"
    manaCost := { symbols := #[.generic 2, .colored .blue] }
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let g0 := emptyHand miniAfterDraw p0
  let (gHand0, xCard) := g0.allocObject xSpell p0 (.hand p0)
  let (gHand, threeCard) := gHand0.allocObject fixedThreeMv p0 (.hand p0)
  let xId := xCard.id
  let threeId := threeCard.id
  let lifePerm : PlayPermission := { player := p0, payLifeEqualManaValue := true }
  let gPerm :=
    (gHand.createEffect (.playPermission xId lifePerm) (cause := some testCause)).createEffect
      (.playPermission threeId lifePerm) (cause := some testCause)

  -- 2a. `withoutManaCost := true` resolution cast ignores unrelated `payLifeEqualManaValue` permission:
  let gFreeRes := gPerm.castAsPartOfResolution p0 threeId (withoutManaCost := true)
  let freeNoLifeLeak :=
    (gFreeRes.player p0).life == 20 &&
    gFreeRes.stack.size == 1 &&
    gFreeRes.proposedSpell.isNone

  -- 2b. `withoutManaCost := false` resolution cast with `payLifeEqualManaValue` pays 3 life for MV 3,
  --     and `{X}{B}` forces X=0 (CR 107.3b / Ruling 153) paying 1 life:
  let gLifeThreeProp := gPerm.castAsPartOfResolution p0 threeId (withoutManaCost := false)
  let gLifeThreePaid := mustApply gLifeThreeProp p0 .pay
  let gLifeXProp := gPerm.castAsPartOfResolution p0 xId (withoutManaCost := false)
  let gLifeXPaid := mustApply gLifeXProp p0 .pay
  let lifePermOk :=
    gLifeThreeProp.proposedSpell.any (·.payLife == 3) &&
    (gLifeThreePaid.player p0).life == 17 &&
    gLifeXProp.proposedSpell.any (·.payLife == 1) &&
    (gLifeXPaid.player p0).life == 19

  -- 2c. CR 119.4 / 601.1a / 608.2g: player at 2 life cannot pay 3 life for MV 3 spell via
  --     `payLifeEqualManaValue` (reversing cleanly to exile on `.pay`), while `castAsPartOfResolution
  --     (withoutManaCost := false)` skips the unpayable life grant (`payLife == 0`) for `{2}{U}`:
  let (gExLife0, threeExCard) := (gPerm.setLifeTotal p0 2).allocObject fixedThreeMv p0 .exile none
  let gExLife :=
    gExLife0.createEffect (.permission (some p0) (.playFromExile threeExCard.id lifePerm) .indefinite)
      (cause := some testCause)
  let gExLifeProp := mustApply gExLife p0 (.cast threeExCard.id)
  let gExLifeRejected := mustApply gExLifeProp p0 .pay
  let gLowLife := gPerm.setLifeTotal p0 2
  let gLowResProp := gLowLife.castAsPartOfResolution p0 threeId (withoutManaCost := false)
  let gLowRejected := mustApply gLowResProp p0 .pay
  let lowLifeRejectedOk :=
    gExLifeProp.proposedSpell.any (·.payLife == 3) &&
    gExLifeRejected.stack.isEmpty &&
    (gExLifeRejected.object! threeExCard.id).zone == .exile &&
    (gExLifeRejected.player p0).life == 2 &&
    gLowResProp.proposedSpell.any (·.payLife == 0) &&
    gLowRejected.stack.isEmpty &&
    (gLowRejected.object! threeId).zone == .hand p0 &&
    (gLowRejected.player p0).life == 2

  mustHold "2a.freeNoLifeLeak" freeNoLifeLeak &&
  mustHold "2b.lifePermOk" lifePermOk &&
  mustHold "2c.lowLifeRejectedOk" lowLifeRejectedOk &&
  mustHold "2.replay" (replayOk #[
    gFreeRes, gLifeThreeProp, gLifeThreePaid, gLifeXProp, gLifeXPaid,
    gExLifeProp, gExLifeRejected, gLowResProp, gLowRejected
  ])

-- 3. CR 734.1 proposal-checkpoint ordering & upfront `mayCast*` checks:
--    - reversing an unpayable/targetless Cascade cast restores `Pending.resolutionChoice p0 (.mayCastCascade ...)`
--      with `postCastCleanup == none` and card still in `.exile`;
--    - `defaultChoiceAction` declines uncastable Cascade hits cleanly;
--    - `mayCastFromLookedError` rejects under `splitSecondOnStack` (CR 702.61a);
--    - `.mayCastUpToFromExile` preserves `left` on an illegal pick (mandatory sacrifice unpayable / prohibited).
#guard
  let p0 : PlayerId := ⟨0⟩
  let needCreatureTarget : CardDef := {
    name := "P25i2 Target Creature Spell"
    manaCost := { symbols := #[.colored .red] }
    types := #[.sorcery]
    spellAbility := some { effect := { targets := .creature, body := Instruction.drawFixed 1 } }
  }
  let sacCostSpell : CardDef := {
    name := "P25i2 Sac Creature Spell"
    manaCost := { symbols := #[.colored .black] }
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 }, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
  }
  let drawSpell : CardDef := {
    name := "P25i2 Clean Draw"
    manaCost := { symbols := #[.colored .blue] }
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let samutGrant : CardDef := {
    name := "P25i2 Samut"
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    staticAbilities := #[.instantSorcerySplitSecond]
  }
  let g0 := emptyHand miniAfterDraw p0
  let (gEx0, hitCard) := g0.allocObject needCreatureTarget p0 .exile none
  let (gEx1, otherEx) := gEx0.allocObject drawSpell p0 .exile none
  let (gEx2, sacEx) := gEx1.allocObject sacCostSpell p0 .exile none

  -- 3a. Cascade on targetless `hitCard`: `defaultChoiceAction` declines and accepting rejects upfront;
  --     accepting an unpayable kicker Cascade hit and failing `.pay` reverses cleanly back to the Cascade prompt!
  let cascChoice : ResolutionChoice := .castDuringResolution {
    eligible := #[hitCard.id]
    withoutPaying := true
    acceptSingle := true
    cleanup := .bottomExiledRandom p0 #[otherEx.id]
    prompt := "cascade: cast the exiled card without paying its mana cost (accept), or decline"
  }
  let gCascPrompt := gEx2.change (.pending (.resolutionChoice p0 cascChoice))
  let defaultDeclines :=
    match gCascPrompt.defaultChoiceAction p0 cascChoice with
    | .decline => true
    | _ => false
  let targetlessRejectedUpfront := !(gCascPrompt.apply p0 .accept).isOk
  let kickerSpell : CardDef := {
    drawSpell with
    name := "P25i2 Kicker Draw"
    keywords := #[.kicker (CostSpec.ofGeneric 5)]
  }
  let (gExKick, kickCard) := gEx2.allocObject kickerSpell p0 .exile none
  let cascKickChoice : ResolutionChoice := .castDuringResolution {
    eligible := #[kickCard.id]
    withoutPaying := true
    acceptSingle := true
    cleanup := .bottomExiledRandom p0 #[otherEx.id]
    prompt := "cascade: cast the exiled card without paying its mana cost (accept), or decline"
  }
  let gCascKickPrompt := gExKick.change (.pending (.resolutionChoice p0 cascKickChoice))
  let gCascAccepted :=
    mustApply (mustApply (mustApply gCascKickPrompt p0 .accept) p0 (.announceKicker true)) p0 .pay
  let cascReversedCleanly :=
    targetlessRejectedUpfront &&
    gCascAccepted.pending == Pending.resolutionChoice p0 cascKickChoice &&
    gCascAccepted.postCastCleanup.isNone &&
    gCascAccepted.continuations.isEmpty &&
    (gCascAccepted.object! kickCard.id).zone == Zone.exile

  -- 3b. `castDuringResolution (.exileCasts ..)` with `left := 2`: picking `sacEx` (no creature to sacrifice) throws upfront
  --     and preserves `left == 2`, allowing `freeEx` to still be cast without paying mana!
  let exFreeSpell : CardDef := {
    name := "P25i2 Zero Mana Draw"
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let (gEx3, freeEx) := gEx2.allocObject exFreeSpell p0 .exile none
  let exChoice : ResolutionChoice := .castDuringResolution (.exileCasts #[sacEx.id, freeEx.id] 2)
  let gUpToPrompt := (gEx3.change (.pushContinuationFrame {})).change (.pending (.resolutionChoice p0 exChoice))
  let sacPickRejected := (gUpToPrompt.apply p0 (.choosePermanents #[sacEx.id])).toOption.isNone
  let gUpToValid := mustApply gUpToPrompt p0 (.choosePermanents #[freeEx.id])
  let upToPreservedOk :=
    sacPickRejected &&
    gUpToValid.pending == Pending.resolutionChoice p0 (.castDuringResolution (.exileCasts #[sacEx.id] 1))

  -- 3c. `mayCastFromLookedError` rejects when a spell with split second is on the stack (CR 702.61a):
  let gSamut := addPermanent g0 samutGrant p0 p0
  let (gLib0, topLooked) := gSamut.allocObject drawSpell p0 (.library p0) none
  let (gLib1, ssObj) := gLib0.allocObject drawSpell p0 .stack (some p0)
  let gLibSs := gLib1.putStackEntry p0 ssObj.id
  let splitSecLookedRejected :=
    gLibSs.splitSecondOnStack && (gLibSs.mayCastFromLookedError p0 #[topLooked.id] 10 topLooked.id).isSome

  mustHold "3a.cascadeCheckpointAndDefault" (defaultDeclines && cascReversedCleanly) &&
  mustHold "3b.upToFromExileLeftPreserved" upToPreservedOk &&
  mustHold "3c.splitSecLookedRejected" splitSecLookedRejected &&
  mustHold "3.replay" (replayOk #[gCascPrompt, gCascAccepted, gUpToPrompt, gUpToValid, gLibSs])

-- 4. CR 106.6 agent/default mana restrictions across `defaultChoiceAction` and `Agent`:
--    `.cantNonartifact` mana cannot pay for a nonartifact sorcery in graveyard `castDuringResolution` / `Agent.choose`,
--    while paying cleanly for an artifact card!
#guard
  let p0 : PlayerId := ⟨0⟩
  let sorcOne : CardDef := {
    name := "P25i2 One Mana Sorc"
    manaCost := ManaCost.ofGeneric 1
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let artOne : CardDef := {
    name := "P25i2 One Mana Construct"
    manaCost := ManaCost.ofGeneric 1
    types := #[.artifact, .creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
  }
  let g0 := emptyHand miniAfterDraw p0
  let (gGy0, sorcGy) := g0.allocObject sorcOne p0 (.graveyard p0) none
  let (gGy1, artGy) := gGy0.allocObject artOne p0 (.graveyard p0) none
  let gRestrictedPool := gGy1.addMana p0 .colorless 1 (restriction := some .cantNonartifact) (cause := some testCause)
  let mkGyChoice (ids : Array ObjectId) : ResolutionChoice :=
    .castDuringResolution {
      eligible := ids
      withoutPaying := false
      exileInstantSorceryInstead := true
      defaultTryCast := false
      agentTryCast := true
      filter := .fromGraveyardArtifactInstantOrSorcery
    }
  let gySorcOnly : ResolutionChoice := mkGyChoice #[sorcGy.id]
  let gyBoth : ResolutionChoice := mkGyChoice #[sorcGy.id, artGy.id]
  let defaultSorcDeclines :=
    match gRestrictedPool.defaultChoiceAction p0 gySorcOnly (forAgent := true) with
    | .decline => true
    | _ => false
  let defaultPicksArt :=
    match gRestrictedPool.defaultChoiceAction p0 gyBoth (forAgent := true) with
    | .cast cid => cid == artGy.id
    | _ => false

  let (gHandSorc, _) := gRestrictedPool.allocObject sorcOne p0 (.hand p0)
  let agentSkipsNonartifact :=
    match Agent.choose gHandSorc p0 with
    | some (.cast _) => false
    | _ => true
  let (gHandArt, artHand) := gRestrictedPool.allocObject artOne p0 (.hand p0)
  let agentCastsArtifact :=
    match Agent.choose gHandArt p0 with
    | some (.cast cid) => cid == artHand.id
    | _ => false

  mustHold "4.defaultFraManaRestrictions" (defaultSorcDeclines && defaultPicksArt) &&
  mustHold "4.agentManaRestrictions" (agentSkipsNonartifact && agentCastsArtifact) &&
  mustHold "4.replay" (replayOk #[gRestrictedPool, gHandSorc, gHandArt])

end Phase25Item2EventAlignment

section Phase25Item3EventAlignment

-- 1. Wildcard `consumeReplacementOrder` cleanup, `ZoneEvent.created` creator-vs-controller
--    matching, `.wouldPutCounter` watching on counter-bearing created tokens, and
--    Andúril `triggerIfHolds` failure-arm log cleanup:
namespace Part5G13

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := addPermanent (addPermanent miniAfterDraw bear p0 p0) bear p1 p1

private def p0Bear := (g0.permanentsOf p0).find? (·.name == bear.name) |>.get!

-- 1b. `ZoneEvent.created` creator `ctrl` vs entering battlefield controller `enterCtrl`,
--     `Tokens.logCreatedTokensSummary` creator filter, and `.wouldPutCounter` watching:
private def creatorWatcher : CardDef := {
  name := "P25i3 Creator Watcher", types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.ofPattern (.createTokens .you (.hasType .creature))
    (Instruction.drawFixed 1) (grouping := .oncePerBatch)]
}

private def mrFantasticWatcher : CardDef := {
  name := "P25i3 Tokens Enter Watcher", types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.watchTokensEnterMayDraw]
}

private def plusOneWatcher : CardDef := {
  name := "P25i3 PlusOne Watcher", types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.resourcePlusOneCreateInsectOnce]
}

private def gWatch0__s13 :=
  addPermanent
    (addPermanent
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent g0 creatorWatcher p0 p0)
            creatorWatcher p1 p1)
          mrFantasticWatcher p0 p0)
        mrFantasticWatcher p1 p1)
      plusOneWatcher p0 p0)
    plusOneWatcher p1 p1

private def armyTokDef : CardDef := {
  name := "Orc Army"
  types := #[.creature, .artifact]
  subtypes := #[.orc, .army]
  power := some (.fixed 0)
  toughness := some (.fixed 0)
  isToken := true
}

private def armySnap : EventObject := {
  id := some ⟨gWatch0__s13.nextObjectId⟩
  name := armyTokDef.name
  owner := p1
  controller := some p1
  zone := .battlefield
  types := armyTokDef.types
  subtypes := #[.orc, .army]
  power := some 0
  toughness := some 0
  counters := #[(.plusOnePlusOne, 2)]
  token := true
  printed := some armyTokDef
}

private def _h16 := gWatch0__s13.allocDelayedCause (some p0)
private def gWatch0 := _h16.1
private def createCause := _h16.2

private def createdRaw := GameEvent.created gWatch0.turnNumber p0 armySnap (cause := createCause)

#guard
  -- 1a. Pre-seeded unstamped wildcard `ReplacementId` (`counterKind := none`) is stripped
  --     by `consumeReplacementOrder` when `applied` contains a stamped `cid` with
  --     `{ cid with counterKind := none } == prefId` (CR 616.1 / 616.1g):
  let wildPref : ReplacementId := { kind := .extraCounterOnPermanents, object := some p0Bear.id, counterKind := none }
  let stampedApp : ReplacementId := { kind := .extraCounterOnPermanents, object := some p0Bear.id, counterKind := some .plusOnePlusOne }
  let otherPref : ReplacementId := { kind := .multiplyDamage, object := some p0Bear.id, counterKind := none }
  let gSeeded := g0.change (.replacementOrder #[wildPref, otherPref])
  let gConsumed := gSeeded.consumeReplacementOrder #[stampedApp]
  let wildcardStrippedOk := gConsumed.replacementOrder == #[otherPref]
  let watchesCounterOk := createdRaw.watches .wouldPutCounter
  let matchesDirectOk :=
    eventMatchesViaCore gWatch0 createdRaw p0 none (.createTokens .you (.hasType .creature)) &&
    !eventMatchesViaCore gWatch0 createdRaw p1 none (.createTokens .you (.hasType .creature)) &&
    eventMatchesViaCore gWatch0 createdRaw p1 none .tokenYouControlEnters &&
    !eventMatchesViaCore gWatch0 createdRaw p0 none .tokenYouControlEnters &&
    eventMatchesViaCore gWatch0 createdRaw p1 none .youPutPlusOneOnCreature &&
    !eventMatchesViaCore gWatch0 createdRaw p0 none .youPutPlusOneOnCreature &&
    eventMatchesViaCore gWatch0 createdRaw p1 none .youPutCountersOnGoblinOrcArmy &&
    !eventMatchesViaCore gWatch0 createdRaw p0 none .youPutCountersOnGoblinOrcArmy
  mustHold "1a.wildcardConsume" wildcardStrippedOk &&
  mustHold "1.replay" (replayOk #[gConsumed]) &&
  mustHold "1b.watchesAndDirect" watchesCounterOk &&
  mustHold "1b.watchesAndDirect" matchesDirectOk

#guard
  let preCreateIdx := gWatch0.events.size
  let gWatch1 := gWatch0.record createdRaw
  let putInEv := gWatch1.events[preCreateIdx]!.countersPutInEvent
  let enterTriggerRoutingOk :=
    putInEv.size == 1 && putInEv[0]!.2.2.2 == some p1 &&
    GameEvent.artifactEntered gWatch1.events gWatch1.turnNumber p1 &&
    !GameEvent.artifactEntered gWatch1.events gWatch1.turnNumber p0 &&
    GameEvent.subtypeEntered gWatch1.events gWatch1.turnNumber p1 .orc &&
    !GameEvent.subtypeEntered gWatch1.events gWatch1.turnNumber p0 .orc &&
    gWatch1.waitingTriggers.any (fun wt => wt.controller == p0 && wt.source.name == "P25i3 Creator Watcher") &&
    !gWatch1.waitingTriggers.any (fun wt => wt.controller == p1 && wt.source.name == "P25i3 Creator Watcher") &&
    gWatch1.waitingTriggers.any (fun wt => wt.controller == p1 && wt.source.name == "P25i3 Tokens Enter Watcher") &&
    !gWatch1.waitingTriggers.any (fun wt => wt.controller == p0 && wt.source.name == "P25i3 Tokens Enter Watcher") &&
    gWatch1.waitingTriggers.any (fun wt => wt.controller == p1 && wt.source.name == "P25i3 PlusOne Watcher") &&
    !gWatch1.waitingTriggers.any (fun wt => wt.controller == p0 && wt.source.name == "P25i3 PlusOne Watcher")
  let logStart0 := gWatch1.log.size
  let gLoggedP0 := gWatch1.logCreatedTokensSummary p0 preCreateIdx
  let gLoggedP1 := gWatch1.logCreatedTokensSummary p1 preCreateIdx
  let creatorSummaryOk :=
    gLoggedP0.log.size == logStart0 + 1 &&
    gLoggedP1.log.size == logStart0
  -- 1c. Andúril `triggerIfHolds` failure arm emits no premature Spirit-tokens log:
  let swordDef : CardDef := { name := "P25i3 Sword", types := #[.artifact], subtypes := #[.equipment] }
  let gAnd0 := addPermanent g0 swordDef p0 p0
  let swordObj := (gAnd0.permanentsOf p0).find? (·.name == "P25i3 Sword") |>.get!
  let gAnd1 := gAnd0.attachSourceTo swordObj p0Bear
  let andLogBefore := gAnd1.log.size
  let andEnv : EvalEnv := { controller := p0, sourceId := some swordObj.id }
  let holdsNonLegend :=
    EvalExpr.evalCondition gAnd1 andEnv
      (.exists (.filter .attachedHost (.all #[.hasSupertype .legendary, .hasType .creature, .controlledBy .you])))
  let gAnd2 := gAnd1
  let andurilNoPrematureLog := !holdsNonLegend && gAnd2.log.size == andLogBefore
  mustHold "1b.enterTriggerRouting" enterTriggerRoutingOk &&
  mustHold "1b.enterTriggerRouting" creatorSummaryOk &&
  mustHold "1.replay" (replayOk #[gWatch1]) &&
  mustHold "1.replay" (replayOk #[gLoggedP0]) &&
  mustHold "1c.andurilLog" andurilNoPrematureLog &&
  mustHold "1.replay" (replayOk #[gAnd2])

end Part5G13

-- 2. Unbatched CR 121.2 / 101.4 APNAP `Instruction.draw` & `.checkDrawThenOpponentsDraw`:
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let p3 : PlayerId := ⟨3⟩
  let g4 :=
    match Start.start {
      seats := #[{ name := "P0", deck := testRedDeck },
                 { name := "P1", deck := testRedDeck },
                 { name := "P2", deck := testRedDeck },
                 { name := "P3", deck := testRedDeck }]
      startingPlayer := some 2
      seed := 19 } with
    | .ok g => keepOpeningHands g 24
    | .error e => panic! e
  let g4 := g4.change (.pushContinuationFrame {})
  -- Active player is `p2`, so APNAP order of `p0`'s opponents is `[p2, p3, p1]`!
  let idxFixed := g4.events.size
  let gFixed := g4.applyAbilityEffect p0 { body := Instruction.drawFixed 1 .opponents } #[]
  let fixedDraws := (gFixed.events.extract idxFixed gFixed.events.size).filter fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) _ _ _)) => true
    | _ => false
  let fixedDrawers := fixedDraws.filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) q _ _)) => q
    | _ => none
  let fixedBatches := fixedDraws.filterMap (·.batch)
  let fixedCauses := fixedDraws.filterMap (·.cause?)
  let fixedOk :=
    fixedDrawers == #[p2, p3, p1] &&
    fixedBatches.size == 3 &&
    fixedBatches[0]! != fixedBatches[1]! &&
    fixedBatches[1]! != fixedBatches[2]! &&
    fixedCauses.size == 3 &&
    fixedCauses.all (· == fixedCauses[0]!)

  -- Catch-all `(who, amount)` arm (`perControlled` for `.opponents`) also unbatches & follows APNAP:
  let gWithArt := addPermanent g4 { name := "P25i3 Relic", types := #[.artifact] } p0 p0
  let idxCatch := gWithArt.events.size
  let gCatch := gWithArt.applyAbilityEffect p0
    { body := Instruction.draw (.count (.inZones .battlefield (.all #[.hasType .artifact, .controlledBy .you]))) .opponents } #[]
  let catchDraws := (gCatch.events.extract idxCatch gCatch.events.size).filter fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) _ _ _)) => true
    | _ => false
  let catchDrawers := catchDraws.filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) q _ _)) => q
    | _ => none
  let catchBatches := catchDraws.filterMap (·.batch)
  let catchCauses := catchDraws.filterMap (·.cause?)
  let catchOk :=
    catchDrawers == #[p2, p3, p1] &&
    catchBatches.size == 3 &&
    catchBatches[0]! != catchBatches[1]! &&
    catchBatches[1]! != catchBatches[2]! &&
    catchCauses.size == 3 &&
    catchCauses.all (· == catchCauses[0]!)

  -- Optional "you may draw a card, then each opponent draws a card" also draws in APNAP order `[p2, p3, p1]`:
  let armorEff : Effect := {
    body := .optional .you none (.seq #[Instruction.drawFixed 1, Instruction.drawFixed 1 .opponents]) .noop
  }
  let gBeforeDraw := g4.applyAbilityEffect p0 armorEff #[]
  let idxOppLoop := gBeforeDraw.events.size
  let gOppLoop := mustApply gBeforeDraw p0 .accept
  let loopDraws := (gOppLoop.events.extract idxOppLoop gOppLoop.events.size).filter fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) q _ _)) => q != some p0
    | _ => false
  let loopDrawers := loopDraws.filterMap fun e =>
    match e.change with
    | .rules (.zone (.moved _ _ _ _ (.draw _ _) q _ _)) => q
    | _ => none
  let loopBatches := loopDraws.filterMap (·.batch)
  let loopCauses := loopDraws.filterMap (·.cause?)
  let oppLoopOk :=
    loopDrawers == #[p2, p3, p1] &&
    loopBatches.size == 3 &&
    loopBatches[0]! != loopBatches[1]! &&
    loopBatches[1]! != loopBatches[2]! &&
    loopCauses.size == 3 &&
    loopCauses.all (· == loopCauses[0]!)

  mustHold "2a.fixedEachOppUnbatchedApnap" fixedOk &&
  mustHold "2b.catchAllUnbatchedApnap" catchOk &&
  mustHold "2c.checkDrawThenOpponentsDrawApnap" oppLoopOk &&
  mustHold "2.replay" (replayOk #[gFixed, gCatch, gOppLoop])

-- 3. CR 702.15b lifelink aggregation & `Pending.chooseReplacement` pause-safety across
--    remaining multi-recipient noncombat damage sites + `dealDamageLoseIndestructibleExileTo`:
namespace Part5G15

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def llSourceDef : CardDef := {
  bear with
  name := "P25i3 Lifelink Source"
  keywords := #[Keyword.lifelink]
}

private def toughVictimDef : CardDef := {
  bear with
  name := "P25i3 Tough Victim"
  power := some (.fixed 1)
  toughness := some (.fixed 6)
}

private def g3 :=
  match Start.start {
    seats := #[{ name := "P0", deck := testRedDeck },
               { name := "P1", deck := testRedDeck },
               { name := "P2", deck := testRedDeck }]
    startingPlayer := some 0
    seed := 23 } with
  | .ok g => keepOpeningHands g 16
  | .error e => panic! e

private def gBase :=
  (addPermanent
    (addPermanent
      (addPermanent g3 llSourceDef p0 p0)
      toughVictimDef p1 p1)
    toughVictimDef p2 p2).change (.pushContinuationFrame {})

private def llSrc := (gBase.permanentsOf p0).find? (·.name == "P25i3 Lifelink Source") |>.get!

private def v1 := (gBase.permanentsOf p1).find? (·.name == "P25i3 Tough Victim") |>.get!

-- Helper: install two competing non-commuting damage replacement effects (+1 vs ×2)
-- controlled by `p0` on `llSrc` so every noncombat damage packet opens `Pending.chooseReplacement`!
private def addTwoDmgReps (g : Game) : Game :=
  let add1 : ReplacementSpec := {
    id := { kind := .addNoncombatDamage, object := some llSrc.id }
    source := some llSrc.id, controller := some p0, affectedPlayer := p0
    kind := .addNoncombatDamage (some llSrc.id) 1 }
  let dbl : ReplacementSpec := {
    id := { kind := .multiplyDamage, object := some v1.id }
    source := some v1.id, controller := some p0, affectedPlayer := p0
    kind := .multiplyDamage (some llSrc.id) 2 }
  (g.createEffect (.replacement add1) (cause := some testCause)).createEffect
    (.replacement dbl) (cause := some testCause)

private def resolveAllRepChoices (g : Game) : Game := Id.run do
  let mut cur := g
  let mut fuel := 16
  while fuel > 0 do
    fuel := fuel - 1
    match cur.pending with
    | .chooseReplacement chooser choices =>
      cur := mustApply cur chooser (.chooseReplacement choices[0]!)
    | _ => fuel := 0
  return cur

private def countLifeGainsSince (g : Game) (sIdx : Nat) : Array (PlayerId × Nat × Option BatchId) :=
  (g.events.extract sIdx g.events.size).filterMap fun e =>
    match e.change with
    | .rules (.life (.gained q amt)) => some (q, amt, e.batch)
    | _ => none

#guard
  -- 3a. Unified `Instruction.dealDamageFixed` to each player:
  let gEachPl0 := addTwoDmgReps gBase
  let sEachPl := gEachPl0.events.size
  let gEachPlPaused :=
    gEachPl0.applyAbilityEffect p0 { body := Instruction.dealDamageFixed (.players .eachPlayer) 1 } #[] (some llSrc.id)
  let eachPlPausedOk := match gEachPlPaused.pending with | .chooseReplacement .. => true | _ => false
  let gEachPlDone := resolveAllRepChoices gEachPlPaused
  let eachPlGains := countLifeGainsSince gEachPlDone sEachPl
  -- Selecting `+1` then `×2` deals `(1 + 1) * 2 = 4` to each of the 3 players => single `12` life gain!
  let eachPlOk := eachPlPausedOk && eachPlGains.size == 1 && eachPlGains[0]!.1 == p0 && eachPlGains[0]!.2.1 == 12
  -- 3b. Unified `Instruction.dealDamageFixed` to each creature except your tokens:
  let gTok0 := addTwoDmgReps gBase
  let (gTok1, _) := gTok0.createToken p0 Game.humanSoldierToken (cause := some testCause)
  let sExceptTok := gTok1.events.size
  let gExceptPaused :=
    gTok1.applyAbilityEffect p0
      { body := Instruction.dealDamageFixed
          (.objects (.inZones .battlefield (.all #[.hasType .creature, .not (.all #[.isToken true, .controlledBy .you])]))) 1 }
      #[] (some llSrc.id)
  let exceptPausedOk := match gExceptPaused.pending with | .chooseReplacement .. => true | _ => false
  let gExceptDone := resolveAllRepChoices gExceptPaused
  let exceptGains := countLifeGainsSince gExceptDone sExceptTok
  -- Hits `llSrc`, `v1`, `v2` (3 non-token creatures, skipping `p0`'s Soldier token) for 4 each => single `12` life gain!
  let soldierStillUndamaged :=
    gExceptDone.battlefield.any (fun o => o.printed.isToken && o.status.damage == 0)
  let exceptTokOk :=
    exceptPausedOk && soldierStillUndamaged &&
    exceptGains.size == 1 && exceptGains[0]!.1 == p0 && exceptGains[0]!.2.1 == 12
  -- 3c. Unified `Instruction.dealDamageFixed` to each creature or planeswalker an opponent controls:
  let gOppCp0 := addTwoDmgReps gBase
  let sOppCp := gOppCp0.events.size
  let gOppCpPaused :=
    gOppCp0.applyAbilityEffect p0
      { body := Instruction.dealDamageFixed
          (.objects (.inZones .battlefield (.all #[.any #[.hasType .creature, .hasType .planeswalker], .controlledBy .opponent]))) 1 }
      #[] (some llSrc.id)
  let oppCpPausedOk := match gOppCpPaused.pending with | .chooseReplacement .. => true | _ => false
  let gOppCpDone := resolveAllRepChoices gOppCpPaused
  let oppCpGains := countLifeGainsSince gOppCpDone sOppCp
  -- Hits `v1` and `v2` for 4 each => single `8` life gain!
  let oppCpOk := oppCpPausedOk && oppCpGains.size == 1 && oppCpGains[0]!.1 == p0 && oppCpGains[0]!.2.1 == 8
  -- 3d. Unified `Instruction.dealDamageFixed` to up to one creature/planeswalker and target player:
  let upToOneAndPlEff : Effect := {
    targets := { slots := #[
      { domain := .creatureOrPlaneswalker, count := .upTo 1 },
      .of .anyPlayer
    ] }
    body := Instruction.dealDamageFixed .allTargets 1
  }
  let gUpTo0 := addTwoDmgReps gBase
  let sUpTo := gUpTo0.events.size
  let gUpToPaused :=
    gUpTo0.applyAbilityEffect p0 upToOneAndPlEff
      #[Target.permanent v1.id, Target.player p2] (some llSrc.id)
  let upToPausedOk := match gUpToPaused.pending with | .chooseReplacement .. => true | _ => false
  let gUpToDone := resolveAllRepChoices gUpToPaused
  let upToGains := countLifeGainsSince gUpToDone sUpTo
  let upToOk := upToPausedOk && upToGains.size == 1 && upToGains[0]!.1 == p0 && upToGains[0]!.2.1 == 8
  -- 3e. `dealDamageToPlayers` across `Pending.chooseReplacement`:
  let gCauseOpp0 := addTwoDmgReps gBase
  let sCauseOpp := gCauseOpp0.events.size
  let gCauseOppPaused :=
    gCauseOpp0.dealDamageToPlayers #[p1, p2] 1 (source := some llSrc) (cause := some testCause)
  let causeOppPausedOk := match gCauseOppPaused.pending with | .chooseReplacement .. => true | _ => false
  let gCauseOppDone := resolveAllRepChoices gCauseOppPaused
  let causeOppGains := countLifeGainsSince gCauseOppDone sCauseOpp
  let causeOppOk :=
    causeOppPausedOk && causeOppGains.size == 1 && causeOppGains[0]!.1 == p0 && causeOppGains[0]!.2.1 == 8
  mustHold "3a.damageEachPlayer" eachPlOk &&
  mustHold "3.replay" (replayOk #[gEachPlDone]) &&
  mustHold "3b.damageEachCreatureExceptYourTokens" exceptTokOk &&
  mustHold "3.replay" (replayOk #[gExceptDone]) &&
  mustHold "3c.damageEachOppCreatureAndPw" oppCpOk &&
  mustHold "3.replay" (replayOk #[gOppCpDone]) &&
  mustHold "3d.damageUpToOneAndPlayer" upToOk &&
  mustHold "3.replay" (replayOk #[gUpToDone]) &&
  mustHold "3e.causeDealsDamageToOpponents" causeOppOk &&
  mustHold "3.replay" (replayOk #[gCauseOppDone])

#guard
  -- 3f. Unified divided damage and multi-permanent damage +
  --     `Pumps.dealDamageLoseIndestructibleExileTo` across `Pending.chooseReplacement`:
  let gTrig0 := addTwoDmgReps gBase
  let sDiv := gTrig0.events.size
  let gDivPaused :=
    gTrig0.applyTriggeredAbility p0 (.onEnterDealDividedDamage 2 2) (some llSrc.id)
      #[Target.permanent v1.id, Target.player p2] #[1, 1]
  let divPausedOk := match gDivPaused.pending with | .chooseReplacement .. => true | _ => false
  let gDivDone := resolveAllRepChoices gDivPaused
  let divGains := countLifeGainsSince gDivDone sDiv
  let divOk := divPausedOk && divGains.size == 1 && divGains[0]!.1 == p0 && divGains[0]!.2.1 == 8
  let sObjs := gTrig0.events.size
  let gObjsPaused :=
    gTrig0.applyAbilityEffect p0
      { body := Instruction.dealDamageFixed
          (.objects (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .opponent]))) 1 }
      #[] (some llSrc.id)
  let objsPausedOk := match gObjsPaused.pending with | .chooseReplacement .. => true | _ => false
  let gObjsDone := resolveAllRepChoices gObjsPaused
  let objsGains := countLifeGainsSince gObjsDone sObjs
  let objsOk := objsPausedOk && objsGains.size == 1 && objsGains[0]!.1 == p0 && objsGains[0]!.2.1 == 8
  let sSmite := gTrig0.events.size
  let gSmitePaused := gTrig0.applyEffect p0 (Effect.dealDamageLoseIndestructibleExile 1) #[.permanent v1.id] (sourceId := some llSrc.id)
  let smitePausedOk := match gSmitePaused.pending with | .chooseReplacement .. => true | _ => false
  let gSmiteDone := resolveAllRepChoices gSmitePaused
  let smiteGains := countLifeGainsSince gSmiteDone sSmite
  let smiteOk :=
    smitePausedOk && smiteGains.size == 1 && smiteGains[0]!.1 == p0 && smiteGains[0]!.2.1 == 4 &&
    gSmiteDone.untilEotLosesIndestructible (gSmiteDone.object! v1.id) &&
    gSmiteDone.untilEotExileIfDies (gSmiteDone.object! v1.id)
  mustHold "3f.triggerDividedAndSmite" divOk &&
  mustHold "3.replay" (replayOk #[gDivDone]) &&
  mustHold "3f.triggerDividedAndSmite" objsOk &&
  mustHold "3.replay" (replayOk #[gObjsDone]) &&
  mustHold "3f.triggerDividedAndSmite" smiteOk &&
  mustHold "3.replay" (replayOk #[gSmiteDone])

end Part5G15

end Phase25Item3EventAlignment

section Phase25Item4EventAlignment

def mkSixSeatThreeTeams25i4 (seed : UInt64 := 2540) : Game :=
  let cfg : StartConfig := {
    seats := #[
      { name := "Chandra", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "Nissa", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "Liliana", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "Jace", deck := testGreenDeck, teammate := some ⟨2⟩ },
      { name := "Ajani", deck := testRedDeck, teammate := some ⟨5⟩ },
      { name := "Gideon", deck := testGreenDeck, teammate := some ⟨4⟩ }
    ]
    format := .constructed
    seed
    startingPlayer := some 0
  }
  match Start.start cfg with
  | .ok g => (keepOpeningHands g 40).advanceStep
  | .error e => panic! e

-- 1. CR 726.2 / 726.4 / 113.8 / 800.4a,d / 805.4, 805.4a (Rulings 937, 938, 940):
--    Inherent sourceless monarch end-step draw & combat-damage triggers + 2HG succession.
namespace Part5G16

#guard
  -- 1a. 2HG monarch end-step draw fires once on the shared turn's final seat (`⟨1⟩`),
  --     stays sourceless (`ctxSrc = none`, CR 113.8), and still draws for `⟨0⟩` if `⟨2⟩`
  --     steals the monarchy before resolution (Ruling 938):
  let gMon2hg0 := (mkTwoHeadedGiant24i4 2541).becomeMonarch ⟨0⟩
  let gSeat0End := gMon2hg0.record (GameEvent.stepped gMon2hg0.turnNumber .end ⟨0⟩)
  let gSeat1 := (gSeat0End.startNextTurn).record (GameEvent.stepped gMon2hg0.turnNumber .end ⟨1⟩)
  let seat1TrigQueued :=
    gSeat0End.waitingTriggers.isEmpty &&
    gSeat1.waitingTriggers.size == 1 &&
    gSeat1.waitingTriggers[0]!.controller == ⟨0⟩ &&
    gSeat1.waitingTriggers[0]!.source.id == noSourceSentinelId
  let gSeat1Stacked := gSeat1.receivePriority ⟨1⟩
  let stackObj? := gSeat1Stacked.stack.back?.bind (fun se => gSeat1Stacked.findObject? se.objectId)
  let sourcelessOnStack := stackObj?.any (fun so => so.sourceId == none)
  let hand0Before := (gSeat1Stacked.player ⟨0⟩).hand.size
  let sDraw := gSeat1Stacked.events.size
  let gSeat1StolenRes := (gSeat1Stacked.becomeMonarch ⟨2⟩).resolveTop
  let drawMovedSourceless :=
    (gSeat1StolenRes.events.extract sDraw gSeat1StolenRes.events.size).any fun e =>
      match e.change, e.cause? with
      | .rules (.zone (.moved _ _ (.library ⟨0⟩) (.hand ⟨0⟩) ..)), some (.oneShotEffect _ src _) =>
        src == none
      | _, _ => false
  let endStepDrawOk :=
    seat1TrigQueued &&
    sourcelessOnStack &&
    (gSeat1StolenRes.player ⟨2⟩).isMonarch &&
    (gSeat1StolenRes.player ⟨0⟩).hand.size == hand0Before + 1 &&
    drawMovedSourceless
  -- 1b. Multiple creatures dealing combat damage to the monarch queue one sourceless
  --     monarch trigger per attacking creature (ordered by the monarch, Ruling 940);
  --     lethal combat damage removes the monarch's waiting trigger via CR 800.4a,d (Ruling 937):
  let g3 := (mkThreePlayer24i4 2542).becomeMonarch ⟨0⟩
  let g3Bears := addPermanent (addPermanent g3 bear ⟨1⟩ ⟨1⟩) bear ⟨2⟩ ⟨2⟩
  let b1 := (g3Bears.battlefield.filter (fun o => o.name == bear.name && o.controller == some ⟨1⟩))[0]!.id
  let b2 := (g3Bears.battlefield.filter (fun o => o.name == bear.name && o.controller == some ⟨2⟩))[0]!.id
  let combatCause : EventCause := .turnBased (.dealCombatDamage false)
  let g3Hit := g3Bears.withBatch (some combatCause) fun g =>
    let g := g.record (GameEvent.damagedPlayer g.turnNumber
      (g.snapshotDamageSource (g.object! b1)) ⟨0⟩ 2 true (cause := combatCause))
    g.record (GameEvent.damagedPlayer g.turnNumber
      (g.snapshotDamageSource (g.object! b2)) ⟨0⟩ 2 true (cause := combatCause))
  let g3Prio := g3Hit.receivePriority ⟨0⟩
  let twoPrompted :=
    g3Hit.waitingTriggers.size == 2 &&
    g3Hit.waitingTriggers.all (fun w => w.controller == ⟨0⟩ && w.source.id == noSourceSentinelId) &&
    (match g3Prio.pending with | .chooseTriggerToStack ⟨0⟩ => true | _ => false)
  let g3Stacked := mustApply g3Prio ⟨0⟩ (.stackTriggers #[0, 1])
  let g3ResTop := g3Stacked.resolveTop
  let g3ResBot := g3ResTop.resolveTop
  let monarchCauseSourceless :=
    match g3ResBot.events.findRev? (fun e => match e.change with | .rules (.player (.becameMonarch ..)) => true | _ => false) with
    | some e => match e.cause? with | some (.oneShotEffect _ src _) => src == none | _ => false
    | none => false
  let multiHitOk :=
    twoPrompted &&
    (g3ResTop.player ⟨2⟩).isMonarch &&
    (g3ResBot.player ⟨1⟩).isMonarch &&
    monarchCauseSourceless
  -- Lethal combat damage: `⟨0⟩` is at 2 life on `⟨2⟩`'s turn; `⟨1⟩`'s bear deals 2 combat damage to `⟨0⟩`.
  -- `⟨0⟩`'s monarch trigger is removed when `⟨0⟩` loses/leaves (CR 800.4a,d), so active player `⟨2⟩`
  -- inherits the monarchy via CR 726.4 and `⟨1⟩` never steals it from a dead trigger!
  let g3Lethal0 := ((g3Bears.startNextTurn).startNextTurn).loseLife ⟨0⟩ 18 (cause := some testCause)
  let g3LethalHit := g3Lethal0.withBatch (some combatCause) fun g =>
    let g := g.record (GameEvent.damagedPlayer g.turnNumber
      (g.snapshotDamageSource (g.object! b1)) ⟨0⟩ 2 true (cause := combatCause))
    g.record (GameEvent.life g.turnNumber ⟨0⟩ 2 false true true (cause := combatCause))
  let g3LethalAfter := g3LethalHit.receivePriority ⟨2⟩
  let lethalOk :=
    g3LethalHit.waitingTriggers.size == 1 &&
    (g3LethalAfter.player ⟨0⟩).leftTheGame &&
    g3LethalAfter.waitingTriggers.isEmpty &&
    g3LethalAfter.stack.isEmpty &&
    (g3LethalAfter.player ⟨2⟩).isMonarch &&
    !(g3LethalAfter.player ⟨1⟩).isMonarch
  mustHold "1a.endStepDraw" endStepDrawOk &&
  mustHold "1.replay" (replayOk #[gSeat1StolenRes]) &&
  mustHold "1b.multiHitAndLethal" multiHitOk &&
  mustHold "1.replay" (replayOk #[g3ResBot]) &&
  mustHold "1b.multiHitAndLethal" lethalOk &&
  mustHold "1.replay" (replayOk #[g3LethalAfter])

#guard
  -- 1c. CR 726.4 2HG succession: when active player `⟨0⟩` has already departed on Seat `⟨0⟩`
  --     while teammate `⟨1⟩`'s seat has not yet begun (`!isSharedTurnFinalSeat`), an opponent
  --     monarch `⟨4⟩` leaving passes monarchy to `⟨1⟩` (`nextLiving activePlayer`), whereas on
  --     final Seat `⟨1⟩` (`isSharedTurnFinalSeat`), `⟨1⟩` leaving passes monarchy to `⟨2⟩`:
  let g6 := (mkSixSeatThreeTeams25i4 2543).becomeMonarch ⟨4⟩
  let g6MidLeave := (g6.playerLeavesGame ⟨0⟩).playerLeavesGame ⟨4⟩
  let g6FinalSeat := ((mkSixSeatThreeTeams25i4 2544).startNextTurn).becomeMonarch ⟨1⟩
  let g6FinalLeave := g6FinalSeat.playerLeavesGame ⟨1⟩
  let successionOk :=
    (g6MidLeave.player ⟨1⟩).isMonarch &&
    (g6FinalLeave.player ⟨2⟩).isMonarch
  mustHold "1c.succession2hg" successionOk &&
  mustHold "1.replay" (replayOk #[g6MidLeave]) &&
  mustHold "1.replay" (replayOk #[g6FinalLeave])

end Part5G16

-- 2. CR 302.6 / 101.2 / 800.4k,m / 805.4a / 810.2:
--    2HG shared-turn summoning sickness, active-team `opponentsCantCastOnActiveTurn` / `canCastForSneak`,
--    and `startNextTurnCore` `departed` deduplication.
#guard
  let g0 := mkTwoHeadedGiant24i4 2545
  let gIns := insertObject (insertObject g0 bear ⟨0⟩ (.hand ⟨0⟩)) bear ⟨1⟩ (.hand ⟨1⟩)
  let c0Card := (gIns.player ⟨0⟩).hand.back!
  let c1Card := (gIns.player ⟨1⟩).hand.back!
  let (gPut0, c0Id) := gIns.putOntoBattlefield c0Card ⟨0⟩ (cause := some testCause)
  let (gPut1, c1Id) := gPut0.putOntoBattlefield c1Card ⟨1⟩ (cause := some testCause)
  let gWithOpp := addPermanent gPut1 bear ⟨2⟩ ⟨2⟩
  let stolenId := (gWithOpp.battlefield.filter (fun o => o.name == bear.name && o.controller == some ⟨2⟩))[0]!.id
  let gStolen := gWithOpp.createEffect (.layered (.objects #[stolenId]) (.control ⟨1⟩) .indefinite) (cause := some testCause)
  -- Advance from Seat `⟨0⟩` into Seat `⟨1⟩` of the SAME shared turn (including `⟨1⟩`'s untap step):
  let gMateSeat := gStolen.startNextTurnAndBegin
  let stillSickOnMateSeat :=
    gMateSeat.activePlayer == ⟨1⟩ &&
    (gMateSeat.object! c0Id).status.summoningSick &&
    (gMateSeat.object! c1Id).status.summoningSick &&
    gMateSeat.hasSummoningSickness (gMateSeat.object! c0Id) &&
    gMateSeat.hasSummoningSickness (gMateSeat.object! c1Id) &&
    gMateSeat.hasSummoningSickness (gMateSeat.object! stolenId)
  -- Advance through Team B (`⟨2⟩`, `⟨3⟩`) back to Team A's next shared turn (`⟨0⟩`):
  let gNextTeamA := ((gMateSeat.startNextTurnAndBegin).startNextTurnAndBegin).startNextTurnAndBegin
  let clearedOnNextSharedTurn :=
    gNextTeamA.activePlayer == ⟨0⟩ &&
    !(gNextTeamA.object! c0Id).status.summoningSick &&
    !(gNextTeamA.object! c1Id).status.summoningSick &&
    !gNextTeamA.hasSummoningSickness (gNextTeamA.object! c0Id) &&
    !gNextTeamA.hasSummoningSickness (gNextTeamA.object! c1Id) &&
    !gNextTeamA.hasSummoningSickness (gNextTeamA.object! stolenId)

  -- Active-team `opponentsCantCastOnActiveTurn` & `canCastForSneak`:
  let grandAbolisherDef : CardDef := {
    bear with
    name := "P25i4 Team Abolisher"
    staticAbilities := #[.opponentsCantCastOnYourTurn]
  }
  let gAbol := addPermanent g0 grandAbolisherDef ⟨1⟩ ⟨1⟩
  let gBlk := gAbol.record (GameEvent.stepped gAbol.turnNumber .declareBlockers ⟨0⟩)
  let activeTeamChecksOk :=
    !gBlk.opponentsCantCastOnActiveTurn ⟨0⟩ &&
    !gBlk.opponentsCantCastOnActiveTurn ⟨1⟩ &&
    gBlk.opponentsCantCastOnActiveTurn ⟨2⟩ &&
    gBlk.canCastForSneak ⟨0⟩ &&
    gBlk.canCastForSneak ⟨1⟩ &&
    !gBlk.canCastForSneak ⟨2⟩

  -- `Turns.startNextTurnCore` deduplicates `departed` when a player with multiple queued extra turns leaves:
  let g3Ex0 := addPermanent (mkThreePlayer24i4 2546) bear ⟨0⟩ ⟨0⟩
  let exBearId := (g3Ex0.battlefield.filter (·.name == bear.name))[0]!.id
  let g3Ex1 := (g3Ex0.record (GameEvent.extraTurnAdded g3Ex0.turnNumber ⟨1⟩ (cause := testCause)))
    |>.record (GameEvent.extraTurnAdded g3Ex0.turnNumber ⟨1⟩ (cause := testCause))
  let g3Ex3 := g3Ex1.createEffect
    (.layered (.objects #[exBearId]) (.ptModify 1 1) (.untilEndOfNextTurnOf ⟨1⟩))
    (cause := some testCause)
  let g3ExDeparted := (g3Ex3.concede ⟨1⟩).startNextTurn
  let departedDedupOk :=
    g3ExDeparted.activePlayer == ⟨2⟩ &&
    g3ExDeparted.activeEffects.isEmpty &&
    g3ExDeparted.power (g3ExDeparted.object! exBearId) == 2

  mustHold "2a.sharedTurnSummoningSickness" (stillSickOnMateSeat && clearedOnNextSharedTurn) &&
  mustHold "2b.activeTeamAndDeparted" (activeTeamChecksOk && departedDedupOk) &&
  mustHold "2.replay" (replayOk #[gStolen, gMateSeat, gNextTeamA, gBlk, g3ExDeparted])

-- 3. CR 109.2 / 118.12a / 205.3j / 508.1d / 508.4c / 603.7c / 608.2h:
--    *Jace, Multiverse Architect* `{2}` tax & controller/subtype-scoped `cantAttackJace`,
--    plus `.merfolkAttackPlayer`, `.creatureAttacksYouOrYourPlaneswalker`, and *Garruk, Curse Breaker* scoping.
#guard
  let jaceSubDef : CardDef := { name := "Sculptor of Minds", types := #[.planeswalker], subtypes := #[.jace], loyalty := some 4 }
  let fakeJaceNameDef : CardDef := { name := "Jace Impostor", types := #[.planeswalker], subtypes := #[.bolas], loyalty := some 4 }
  let addPw4 (g : Game) (c : CardDef) (p : PlayerId) : Game :=
    insertObject g c p .battlefield (some p) { summoningSick := false, counters := #[(.loyalty, 4)] }
  let g2hg := mkTwoHeadedGiant24i4 2547
  let gJ0 := addPw4 (addPw4 (addPw4 g2hg jaceSubDef ⟨2⟩) jaceSubDef ⟨3⟩) fakeJaceNameDef ⟨2⟩
  let j2Id := (gJ0.battlefield.filter (fun o => o.name == jaceSubDef.name && o.controller == some ⟨2⟩))[0]!.id
  let j3Id := (gJ0.battlefield.filter (fun o => o.name == jaceSubDef.name && o.controller == some ⟨3⟩))[0]!.id
  let fakeId := (gJ0.battlefield.filter (fun o => o.name == fakeJaceNameDef.name))[0]!.id
  let handBeforePay := (gJ0.player ⟨0⟩).hand.size
  let gJWithMana := gJ0.addMana ⟨0⟩ .colorless 2
  let jaceTaxEff := jaceMultiverseArchitect.triggeredAbilities[0]!.effect
  let gJPromptPay := (gJWithMana.change (.pushContinuationFrame {})).applyAbilityEffect ⟨2⟩ jaceTaxEff #[] (some j2Id)
  let gJPaid := mustApply gJPromptPay ⟨0⟩ .payGeneric
  let paidOk :=
    gJPaid.pending == .none &&
    (gJPaid.player ⟨0⟩).hand.size == handBeforePay &&
    !gJPaid.cantAttackJace ⟨0⟩ (gJPaid.object! j2Id)

  let gJPromptDec := (gJ0.change (.pushContinuationFrame {})).applyAbilityEffect ⟨2⟩ jaceTaxEff #[] (some j2Id)
  let gJDeclined := mustApply gJPromptDec ⟨0⟩ .decline
  let declinedScopedOk :=
    gJDeclined.cantAttackJace ⟨0⟩ (gJDeclined.object! j2Id) &&
    !gJDeclined.cantAttackJace ⟨0⟩ (gJDeclined.object! j3Id) &&
    !gJDeclined.cantAttackJace ⟨0⟩ (gJDeclined.object! fakeId)

  -- Conceding in a 3-player game while `.payOrLetCounter` is pending cleanly flushes `.unlessPays`:
  let g3J0 := addPw4 (mkThreePlayer24i4 2548) jaceSubDef ⟨1⟩
  let j3pId := (g3J0.battlefield.filter (·.name == jaceSubDef.name))[0]!.id
  let g3JPrompt := (g3J0.change (.pushContinuationFrame {})).applyAbilityEffect ⟨1⟩ jaceTaxEff #[] (some j3pId)
  let g3JConcede := g3JPrompt.concede ⟨0⟩
  let concedeFlushOk :=
    (g3JConcede.player ⟨0⟩).leftTheGame &&
    !(match g3JConcede.pending with
      | .resolutionChoice ⟨0⟩ (.chooseBool _ _ _ _ (.interp true none) ..) => true
      | _ => false) &&
    g3JConcede.topInterp?.isNone

  -- `.merfolkAttackPlayer`, `.creatureAttacksYouOrYourPlaneswalker`, and *Garruk, Curse Breaker* locked attackers:
  let merfolkDef : CardDef := creature "P25i4 Merfolk" ManaCost.empty #[.merfolk] 2 2
  let merfolkWatcherDef : CardDef := {
    bear with
    name := "P25i4 Merfolk Watcher"
    triggeredAbilities := #[TriggeredAbility.onWatch Effect.watchMerfolkAttackDraw]
  }
  let revengeWatcherDef : CardDef := {
    bear with
    name := "P25i4 Revenge Watcher"
    triggeredAbilities := #[TriggeredAbility.ofPattern .creatureAttacksYouOrYourPlaneswalker (Instruction.gainLifeFixed 1)]
  }
  let garrukWatcherDef : CardDef := {
    bear with
    name := "P25i4 Garruk Watcher"
    triggeredAbilities := #[TriggeredAbility.ofPattern .creaturesAttackYourOpponent (Instruction.pumpAndTrample .triggerSubject 2 2) (grouping := .perPlayerInBatch)]
  }
  let battleDef : CardDef := {
    name := "P25i4 Siege Battle"
    types := #[.battle]
    subtypes := #[.siege]
    defense := some 4
  }
  let gComb0 :=
    let g := mkThreePlayer24i4 2549
    let g := addPermanent (addPermanent g merfolkDef ⟨0⟩ ⟨0⟩) merfolkWatcherDef ⟨0⟩ ⟨0⟩
    let g := addPermanent (addPermanent (addPw4 g jaceSubDef ⟨1⟩) battleDef ⟨1⟩ ⟨1⟩) revengeWatcherDef ⟨1⟩ ⟨1⟩
    addPermanent g garrukWatcherDef ⟨2⟩ ⟨2⟩
  let mfId := (gComb0.battlefield.filter (·.name == merfolkDef.name))[0]!.id
  let pw1Id := (gComb0.battlefield.filter (·.name == jaceSubDef.name))[0]!.id
  let bat1Id := (gComb0.battlefield.filter (·.name == battleDef.name))[0]!.id
  let declCause := some (EventCause.turnBased .declareAttackers)
  -- Attacking a planeswalker: fires `.creatureAttacksYouOrYourPlaneswalker` for `⟨1⟩`, NOT `.merfolkAttackPlayer` or Garruk!
  let mfSnapPw := { (gComb0.snapshot (gComb0.object! mfId)) with attacking := true, attackingTarget := some (.planeswalker pw1Id) }
  let gAtkPw := gComb0.record (GameEvent.attackersDeclared gComb0.turnNumber ⟨0⟩ #[(mfSnapPw, .planeswalker pw1Id)] (cause := declCause))
  let atkPwOk :=
    gAtkPw.waitingTriggers.size == 1 &&
    gAtkPw.waitingTriggers[0]!.controller == ⟨1⟩ &&
    gAtkPw.waitingTriggers[0]!.pattern == .creatureAttacksYouOrYourPlaneswalker
  -- Attacking a battle: fires NEITHER `.merfolkAttackPlayer` NOR `.creatureAttacksYouOrYourPlaneswalker` NOR Garruk!
  let mfSnapBat := { (gComb0.snapshot (gComb0.object! mfId)) with attacking := true, attackingTarget := some (.battle bat1Id) }
  let gAtkBat := gComb0.record (GameEvent.attackersDeclared gComb0.turnNumber ⟨0⟩ #[(mfSnapBat, .battle bat1Id)] (cause := declCause))
  let atkBatOk := gAtkBat.waitingTriggers.isEmpty
  -- Attacking player `⟨1⟩`: fires `.merfolkAttackPlayer`, `.creatureAttacksYouOrYourPlaneswalker`, AND `⟨2⟩`'s Garruk (locking `#[mfId]`):
  let mfSnapPl := { (gComb0.snapshot (gComb0.object! mfId)) with attacking := true, attackingTarget := some (.player ⟨1⟩) }
  let gAtkPl0 := gComb0.record (GameEvent.attackersDeclared gComb0.turnNumber ⟨0⟩ #[(mfSnapPl, .player ⟨1⟩)] (cause := declCause))
  let gAtkPlStacked := gAtkPl0.receivePriority ⟨0⟩
  -- Put a second creature onto the battlefield tapped & attacking `⟨1⟩` BEFORE Garruk's trigger on top of stack resolves:
  let gAtkWithLate := insertObject gAtkPlStacked bear ⟨0⟩ (.hand ⟨0⟩)
  let lateCard := (gAtkWithLate.player ⟨0⟩).hand.back!
  let (gAtkLateEntered, lateId) := gAtkWithLate.putOntoBattlefield lateCard ⟨0⟩
    (tapped := true) (attacking := true) (attackingTarget := some (.player ⟨1⟩)) (cause := some testCause)
  -- APNAP puts `⟨0⟩` bottom, `⟨1⟩` middle, `⟨2⟩` (Garruk) on top! Resolve top (Garruk):
  let gGarrukRes := gAtkLateEntered.resolveTop
  let garrukLockedOk :=
    gGarrukRes.power (gGarrukRes.object! mfId) == 4 &&
    gGarrukRes.toughness (gGarrukRes.object! mfId) == 4 &&
    gGarrukRes.hasTrample (gGarrukRes.object! mfId) &&
    gGarrukRes.power (gGarrukRes.object! lateId) == 2 &&
    !gGarrukRes.hasTrample (gGarrukRes.object! lateId)

  mustHold "3a.jaceTaxPayDeclineConcede" (paidOk && declinedScopedOk && concedeFlushOk) &&
  mustHold "3b.combatTriggerScoping" (atkPwOk && atkBatOk && garrukLockedOk) &&
  mustHold "3.replay" (replayOk #[gJPaid, gJDeclined, g3JConcede, gAtkPw, gAtkBat, gGarrukRes])

-- 4. CR 122.1c–d / 611.2a / 613.1a,c / 704.5q / 800.4c:
--    Shield, stun, and CR 704.5q counter removals routed through `recordRemoveCounters`
--    (`.whileSourceHasCounter` expiry + CR 800.4c control exile) and layer-resolved `g.name` logs.
#guard
  let gBase := addPermanent miniAfterDraw bear me me
  let bId := (gBase.battlefield.filter (·.name == bear.name))[0]!.id
  -- 4a. Shield counter removals (`destroyPermanent`, prevented `markDamageOn`, unpreventable `markDamageOn`):
  let mkShielded : Game :=
    let g := gBase.recordPutCounters bId .shield 1 (byPlayer := some me) (cause := some testCause)
    g.createEffect (.layered (.objects #[bId]) (.ptModify 3 3) (.whileSourceHasCounter bId .shield))
      (cause := some testCause)
  let gShieldDestroy := mkShielded.destroyPermanent (mkShielded.object! bId) (cause := some testCause)
  let gShieldPrevDmg := mkShielded.markDamageOn (mkShielded.object! bId) 2 "" (cause := some testCause)
  let gShieldUnprevDmg := mkShielded.markDamageOn (mkShielded.object! bId) 1 "" (unpreventable := true) (cause := some testCause)
  let shieldExpiryOk :=
    gShieldDestroy.power (gShieldDestroy.object! bId) == 2 &&
    gShieldPrevDmg.power (gShieldPrevDmg.object! bId) == 2 &&
    gShieldUnprevDmg.power (gShieldUnprevDmg.object! bId) == 2 &&
    (gShieldUnprevDmg.object! bId).status.damage == 1

  -- 4b. Stun counter removals (`untapStepPermanents` and `untapPermanent`):
  let mkStunned : Game :=
    let g := (gBase.becomeTapped (gBase.object! bId) (cause := some testCause))
      |>.recordPutCounters bId .stun 1 (byPlayer := some me) (cause := some testCause)
    g.createEffect (.layered (.objects #[bId]) (.ptModify 2 2) (.whileSourceHasCounter bId .stun))
      (cause := some testCause)
  let gStunStep := mkStunned.untapStepPermanents #[bId]
  let gStunEffect := mkStunned.untapPermanent (mkStunned.object! bId) (cause := some testCause)
  let stunExpiryOk :=
    (gStunStep.object! bId).status.tapped &&
    (gStunStep.object! bId).status.stun == 0 &&
    gStunStep.power (gStunStep.object! bId) == 2 &&
    (gStunEffect.object! bId).status.tapped &&
    (gStunEffect.object! bId).status.stun == 0 &&
    gStunEffect.power (gStunEffect.object! bId) == 2

  -- 4c. CR 704.5q counter annihilation expires `.whileSourceHasCounter` Layer 2 control
  --     via `endControlEffectById` BEFORE `expireMatching`, exiling `victimId` under CR 800.4c
  --     when its default controller `⟨1⟩` has left the game:
  let g3 := mkThreePlayer24i4 2550
  let g3Src := addPermanent g3 bear ⟨0⟩ ⟨0⟩
  let srcId := (g3Src.battlefield.filter (·.name == bear.name))[0]!.id
  let g3Ins := insertObject g3Src bear ⟨0⟩ (.hand ⟨0⟩)
  let vCard := (g3Ins.player ⟨0⟩).hand.back!
  -- `⟨0⟩` owns `vCard`, put onto battlefield under `⟨1⟩`'s control (`defaultController = some ⟨1⟩`):
  let (g3Put, victimId) := g3Ins.putOntoBattlefield vCard ⟨1⟩ (cause := some testCause)
  let g3Plus := g3Put.recordPutCounters srcId .plusOnePlusOne 1 (byPlayer := some ⟨0⟩) (cause := some testCause)
  let g3Ctrl := g3Plus.createEffect
    (.layered (.objects #[victimId]) (.control ⟨2⟩) (.whileSourceHasCounter srcId .plusOnePlusOne))
    (cause := some testCause)
  -- `⟨1⟩` concedes (`victimId` is owned by `⟨0⟩` and controlled by `⟨2⟩`, so it remains on battlefield):
  let g3AfterConcede := g3Ctrl.concede ⟨1⟩
  let stillOnBfBefore7045q := (g3AfterConcede.object! victimId).isOnBattlefield
  -- Put a `-1/-1` counter on `srcId` and run SBAs (CR 704.5q removes `+1/+1` & `-1/-1` pair -> CR 800.4c exiles `victimId`!):
  let g3Annihilated := (g3AfterConcede.recordPutCounters srcId .minusOneMinusOne 1
    (byPlayer := some ⟨0⟩) (cause := some testCause)).checkSBA
  let cr7045q8004cOk :=
    stillOnBfBefore7045q &&
    (g3Annihilated.object! srcId).status.plusOnePlusOne == 0 &&
    (g3Annihilated.object! srcId).status.minusOneMinusOne == 0 &&
    (g3Annihilated.findObject? victimId).isNone &&
    (g3Annihilated.object! (g3Annihilated.followMoved victimId)).zone == .exile &&
    g3Annihilated.log.any (fun s => s.contains "CR 800.4c")

  -- 4d. Layer-resolved `g.name` in pump & lethal-damage SBA logs (CR 613.1a,c):
  let renamedDef : CardDef := creature "Renamed Champion" ManaCost.empty #[.hero] 2 2
  let gCopy := gBase.createEffect
    (.layered (.objects #[bId]) (.copy renamedDef) .untilEndOfTurn)
    (cause := some testCause)
  let gPumped := gCopy.pumpPermanent (gCopy.object! bId) 1 1
  let gLethal := (gPumped.markDamageOn (gPumped.object! bId) 3 "" (cause := some testCause)).checkSBA
  let layerNameLogOk :=
    gPumped.log.any (fun s => s.contains "Renamed Champion gets +1/+1") &&
    gLethal.log.any (fun s => s.contains "Renamed Champion dies from lethal damage")

  mustHold "4a.shieldExpiry" shieldExpiryOk &&
  mustHold "4b.stunExpiry" stunExpiryOk &&
  mustHold "4c.cr7045qAnd8004c" cr7045q8004cOk &&
  mustHold "4d.layerNameLog" layerNameLogOk &&
  mustHold "4.replay" (replayOk #[gShieldDestroy, gShieldPrevDmg, gShieldUnprevDmg, gStunStep, gStunEffect, g3Annihilated, gLethal])

end Phase25Item4EventAlignment

section Phase26Item1EventAlignment

private def mkThreePlayer26i1 (_seed : UInt64 := 0) : Game := miniThreePlayer

def mkSixSeatThreeTeams26i1 (seed : UInt64 := 2611) : Game :=
  let cfg : StartConfig := {
    seats := #[
      { name := "Chandra", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "Nissa", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "Liliana", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "Jace", deck := testGreenDeck, teammate := some ⟨2⟩ },
      { name := "Ajani", deck := testRedDeck, teammate := some ⟨5⟩ },
      { name := "Gideon", deck := testGreenDeck, teammate := some ⟨4⟩ }
    ]
    format := .constructed
    seed
    startingPlayer := some 0
  }
  match Start.start cfg with
  | .ok g => (keepOpeningHands g 40).advanceStep
  | .error e => panic! e

def openProposalActionDepth26i1 (g : Game) : Nat :=
  g.events.foldl (fun d e =>
    match e.change with
    | .engine (.beginProposalAction _) => d + 1
    | .engine .endProposalAction => d - 1
    | _ => d) 0

-- 1. CR 104.3a / 610.3 / 734.1 / 800.4a:
--    Mid-proposal player departure inside a paused `depth > 0` `.action` bracket is partitioned
--    outside the cost action and preserved across `reverseToProposalCheckpointCore?`, remapping
--    `ZoneEvent.ceasedToExist` and CR 800.4a `ZoneEvent.moved` onto `ckpt` object IDs.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let rggSpellDef : CardDef := {
    name := "P26i1 RGG Spell"
    manaCost := ⟨#[.colored .red, .colored .green, .colored .green]⟩
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let painLandDef : CardDef := {
    name := "P26i1 Pain Land"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.sequence #[(.colored .red, .const 1)]) (damageYou := 1)]
  }
  let treasureCardDef : CardDef := {
    name := "P26i1 Lotus Petal"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.manaTapSacrificeAnyColor]
  }
  let gBase := mkThreePlayer26i1 2612
  -- `p1` owns `treasureCardDef` controlled by `p0`; `p2` owns `bear` controlled by `p1`:
  let g0 :=
    insertObject
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent gBase bear p1 p1)
            painLandDef p0 p0)
          treasureCardDef p1 p0)
        bear p2 p1)
      rggSpellDef p0 (.hand p0)
  let p1OwnBearId := (g0.battlefield.filter (fun o => o.name == bear.name && o.owner == p1))[0]!.id
  let p2BearUnderP1Id := (g0.battlefield.filter (fun o => o.name == bear.name && o.owner == p2))[0]!.id
  let painLandId := (g0.battlefield.filter (·.name == painLandDef.name))[0]!.id
  let treasId := (g0.battlefield.filter (·.name == treasureCardDef.name))[0]!.id
  let spellId := (g0.player p0).hand.back!
  let idAdd : ReplacementId := { kind := .addNoncombatDamage, object := some p1OwnBearId }
  let idMul : ReplacementId := { kind := .multiplyDamage, object := some p1OwnBearId }
  let gWithReps :=
    (g0.createEffect (.replacement {
      id := idAdd, source := some p1OwnBearId, controller := some p2,
      affectedPlayer := p0, kind := .addNoncombatDamage (some painLandId) 2
    }) (cause := some testCause)).createEffect (.replacement {
      id := idMul, source := some p1OwnBearId, controller := some p2,
      affectedPlayer := p0, kind := .multiplyDamage (some painLandId) 2
    }) (cause := some testCause)
  -- `p0` proposes `rggSpellDef`, sacrifices `p1`-owned `treasId` for `{R}` (`treasId -> treasGyId`),
  -- then taps `painLandId` (`openProposalActionDepth26i1 == 1`, paused on `Pending.chooseReplacement p0`):
  let gCast := mustApply gWithReps p0 (.cast spellId)
  let gAfterTreas := mustApply gCast p0 (.tapForMana treasId (.colored .red))
  let treasGyId := gAfterTreas.followMoved treasId
  let gPaused := mustApply gAfterTreas p0 (.tapForMana painLandId (.colored .red))
  -- While `openProposalActionDepth26i1 == 1`, `p1` concedes!
  let gAfterConcede := mustApply gPaused p1 .concede
  let gResumed :=
    match gAfterConcede.pending with
    | .chooseReplacement q cs => mustApply gAfterConcede q (.chooseReplacement cs[0]!)
    | _ => gAfterConcede
  -- Insufficient mana (`{R}{R}` vs `{R}{G}{G}`) reverses the proposal via CR 734.1:
  let gRev := mustApply gResumed p0 .pay
  let ckptDepartureOk :=
    openProposalActionDepth26i1 gPaused == 1 &&
    treasGyId != treasId &&
    (gAfterConcede.player p1).leftTheGame &&
    gRev.proposalCheckpoints.isEmpty &&
    gRev.proposedSpell.isNone &&
    gRev.pending == .none &&
    (gRev.player p1).leftTheGame &&
    (gRev.findObject? treasId).isNone &&
    (gRev.findObject? treasGyId).isNone &&
    (gRev.findObject? p1OwnBearId).isNone &&
    (gRev.findObject? p2BearUnderP1Id).isNone &&
    (gRev.object! (gRev.followMoved p2BearUnderP1Id)).zone == .exile &&
    !(gRev.object! painLandId).status.tapped &&
    (gRev.player p0).life == 20 &&
    (gRev.player p0).manaPool.total == 0 &&
    (gRev.player p0).hand.contains spellId
  mustHold "1.ckptDeparturePreserved" ckptDepartureOk &&
  mustHold "1.replay" (replayOk #[gPaused, gAfterConcede, gResumed, gRev])

-- 2. CR 601.2 / 800.4a / 810.8a:
--    Non-owner `proposedSpell` abort, `.mayCastUpToFromExile` pruning, post-cast cleanup,
--    2HG `concedePlayersLoop` proposal abort, and CR 800.4a opponent-owned controlled stack-card exile.
namespace Part5G21

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def gBase := mkThreePlayer26i1 2613

#guard
  let p2 : PlayerId := ⟨2⟩
  let redInstDef : CardDef := {
    name := "P26i1 Red Instant"
    manaCost := ⟨#[.colored .red]⟩
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  -- 2a. Non-owner `proposedSpell` abort (`p0` proposing `p1`'s exiled card) & `.mayCastUpToFromExile` pruning:
  let gEx0 :=
    insertObject (insertObject gBase redInstDef p1 .exile) redInstDef p2 .exile
  let p1ExId := (gEx0.objects.filter (fun o => o.zone == .exile && o.owner == p1))[0]!.id
  let p2ExId := (gEx0.objects.filter (fun o => o.zone == .exile && o.owner == p2))[0]!.id
  let gExPerm :=
    (gEx0.createEffect (.permission p0 (.playFromExile p1ExId { player := p0 }) .untilEndOfTurn) (cause := some testCause)).createEffect
      (.permission p0 (.playFromExile p2ExId { player := p0 }) .untilEndOfTurn) (cause := some testCause)
  let gPrunePrompt := gExPerm.change (.pending (.resolutionChoice p0 (.castDuringResolution (.exileCasts #[p1ExId, p2ExId] 2))))
  let gPruned := mustApply gPrunePrompt p1 .concede
  let prunePromptOk :=
    (gPruned.player p1).leftTheGame &&
    (gPruned.findObject? p1ExId).isNone &&
    (match gPruned.pending with
     | .resolutionChoice q (.castDuringResolution { eligible := ids, cleanup := .multiExile left, .. }) =>
       q == p0 && ids == #[p2ExId] && left == 2
     | _ => false)
  -- `p0` proposes `p1ExId` (paused at `.activateManaAbilities p0`) with `pendingMayCastFromExile` waiting;
  -- `p1` concedes -> `p0`'s proposal of `p1`'s card is aborted and `p2ExId` is re-offered!
  let gNonOwnerProp :=
    (mustApply (gExPerm.change (.pushContinuationFrame {})) p0 (.cast p1ExId)).changes #[
      .clearProposalScope,
      .continuation (.pendingMayCastFromExile (some (p0, #[p1ExId, p2ExId], 1))) ]
  let gNonOwnerAborted := mustApply gNonOwnerProp p1 .concede
  let nonOwnerAbortOk :=
    gNonOwnerProp.proposedSpell.isSome &&
    (gNonOwnerAborted.player p1).leftTheGame &&
    gNonOwnerAborted.proposedSpell.isNone &&
    gNonOwnerAborted.proposalCheckpoints.isEmpty &&
    (gNonOwnerAborted.findObject? p1ExId).isNone &&
    (match gNonOwnerAborted.pending with
     | .resolutionChoice q (.castDuringResolution { eligible := ids, cleanup := .multiExile left, .. }) =>
       q == p0 && ids == #[p2ExId] && left == 1
     | _ => false)
  -- 2b. 6-seat (3-team) 2HG `concedePlayersLoop` proposal abort when teammate `⟨0⟩` concedes
  --     while `⟨1⟩` is `prop.caster` (including when `Pending.chooseReplacement` is on `⟨2⟩ != prop.caster`):
  let g6 := mkSixSeatThreeTeams26i1 2614
  let g6Hand := mustApply (insertObject g6 redInstDef ⟨1⟩ (.hand ⟨1⟩)) ⟨0⟩ .pass
  let s1SpellId := (g6Hand.player ⟨1⟩).hand.back!
  let g6Prop := mustApply g6Hand ⟨1⟩ (.cast s1SpellId)
  let g6OtherChooser :=
    let g := addPermanent (addPermanent g6Prop bear ⟨2⟩ ⟨2⟩) bear ⟨2⟩ ⟨2⟩
    let bA := (g.battlefield.filter (·.controller == some ⟨2⟩))[0]!.id
    let bB := (g.battlefield.filter (·.controller == some ⟨2⟩))[1]!.id
    let rA : ReplacementId := { kind := .addNoncombatDamage, object := some bA }
    let rB : ReplacementId := { kind := .multiplyDamage, object := some bB }
    g.change (.pending (.chooseReplacement ⟨2⟩ #[rA, rB]))
  let g6Conceded := mustApply g6OtherChooser ⟨0⟩ .concede
  let twoHgAbortOk :=
    (g6Conceded.player ⟨0⟩).leftTheGame &&
    (g6Conceded.player ⟨1⟩).leftTheGame &&
    g6Conceded.proposedSpell.isNone &&
    g6Conceded.proposalCheckpoints.isEmpty &&
    g6Conceded.pending == .none &&
    g6Conceded.stillInGame g6Conceded.priority
  mustHold "2a.prunePromptOk" prunePromptOk &&
  mustHold "2.replay" (replayOk #[gPruned]) &&
  mustHold "2a.nonOwnerAbortOk" nonOwnerAbortOk &&
  mustHold "2.replay" (replayOk #[gNonOwnerAborted]) &&
  mustHold "2b.twoHgAbortOk" twoHgAbortOk &&
  mustHold "2.replay" (replayOk #[g6Conceded])

#guard
  let freeInstDef : CardDef := {
    name := "P26i1 Free Instant"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  -- 2c. CR 800.4a opponent-owned card spell on `.stack` controlled by departing `p1` is EXILED
  --     (and `.payWard` / unless-pays `.chooseBool` skip countering it into `p0`'s graveyard):
  let gSt0 := insertObject gBase freeInstDef p0 .exile
  let p0FreeExId := (gSt0.objects.filter (fun o => o.zone == .exile && o.owner == p0))[0]!.id
  let gStPerm :=
    (gSt0.createEffect (.permission p1 (.playFromExile p0FreeExId { player := p1, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause))
  let gP1Prio := mustApply gStPerm p0 .pass
  let gOnStack := mustApply gP1Prio p1 (.cast p0FreeExId)
  let stackCardId := gOnStack.stack.back!.objectId
  let gDirectLeave := mustApply gOnStack p1 .concede
  let gWardLeave := mustApply (gOnStack.change (.pending (.payWard p1 stackCardId (CostSpec.ofGeneric 2)))) p1 .concede
  let gCounterLeave := mustApply
    (gOnStack.change (.pending (.resolutionChoice p1 (.chooseBool "may pay {2}"
      (cost? := some (CostSpec.ofGeneric 2)) (defaultAns := .payManaForAgent)
      (kind := .interp true (some stackCardId)))))) p1 .concede
  let exiledNotGrave (g : Game) : Bool :=
    let finalObj := g.object! (g.followMoved stackCardId)
    g.stack.isEmpty && finalObj.zone == .exile && !(g.player p0).graveyard.contains finalObj.id
  let stackExileOk :=
    (gOnStack.object! stackCardId).owner == p0 &&
    (gOnStack.object! stackCardId).controller == some p1 &&
    exiledNotGrave gDirectLeave &&
    exiledNotGrave gWardLeave &&
    exiledNotGrave gCounterLeave
  mustHold "2c.stackExileOk" stackExileOk &&
  mustHold "2.replay" (replayOk #[gOnStack]) &&
  mustHold "2.replay" (replayOk #[gDirectLeave]) &&
  mustHold "2.replay" (replayOk #[gWardLeave]) &&
  mustHold "2.replay" (replayOk #[gCounterLeave])

end Part5G21

-- 3. CR 608.2b / 701.22 / 701.25 / 800.4a,c,f:
--    `popOuter` single-pop preservation across paused post-leave SBA continuations,
--    stale-ID `.moveAll` counters & `surveilMoveLoop`, Trickster library connive tail,
--    `.scry`/`.surveil` departure `declineMayThenCore` + `finishLibraryLookCore`,
--    `afterCollectDiscardBatch` departed-opponent filter, and `Library.draw` departed-player no-op.
namespace Part5G22

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def gBase := mkThreePlayer26i1 2615

#guard
  -- 3a. `popOuter` preserved once across paused post-leave SBA replacement choice (`saved? == none, popOuter == true`):
  let zeroZeroDef : CardDef := creature "P26i1 Fragile" ManaCost.empty #[] 0 0
  let leyA : CardDef := { name := "P26i1 Leyline A", types := #[.enchantment] }
  let leyB : CardDef := { name := "P26i1 Leyline B", types := #[.enchantment] }
  let anthemDef : CardDef := { name := "P26i1 Anthem", types := #[.enchantment] }
  let gPop0 :=
    addPermanent (addPermanent (addPermanent (addPermanent gBase zeroZeroDef p2 p2) leyA p0 p0) leyB p0 p0) anthemDef p1 p1
  let fragId := (gPop0.battlefield.filter (·.name == zeroZeroDef.name))[0]!.id
  let leyAId := (gPop0.battlefield.filter (·.name == leyA.name))[0]!.id
  let leyBId := (gPop0.battlefield.filter (·.name == leyB.name))[0]!.id
  let anthId := (gPop0.battlefield.filter (·.name == anthemDef.name))[0]!.id
  let ridA : ReplacementId := { kind := .exileOppDeath, object := some leyAId }
  let ridB : ReplacementId := { kind := .exileOppDeath, object := some leyBId }
  let gPopSetup :=
    let g := ((gPop0.createEffect (.layered (.objects #[fragId]) (.ptModify 1 1) (.whileInZone anthId .battlefield))
        (cause := some testCause)).createEffect
      (.replacement { id := ridA, source := some leyAId, controller := some p0, affectedPlayer := p2,
                      kind := .exileInsteadOfGraveyard (some fragId) false })
      (cause := some testCause)).createEffect
      (.replacement { id := ridB, source := some leyBId, controller := some p0, affectedPlayer := p2,
                      kind := .exileInsteadOfGraveyard (some fragId) false })
      (cause := some testCause)
    let p1Item : EnteringAttackItem := .token p1 Game.humanSoldierToken true #[.player p2]
    let p0Item : EnteringAttackItem := .token p0 Game.humanSoldierToken true #[.player p2]
    g.change (.pending (.resolutionChoice p1 (.chooseEnteringAttackTarget #[p1Item] #[(p0Item, some (.player p2))] (some testCause))))
  let gPausedSba := mustApply gPopSetup p1 .concede
  let gAfterSba :=
    match gPausedSba.pending with
    | .chooseReplacement q cs => mustApply gPausedSba q (.chooseReplacement cs[0]!)
    | _ => gPausedSba
  let popOuterOnceOk :=
    (match gPausedSba.pending with | .chooseReplacement q _ => q == p2 | _ => false) &&
    !gPausedSba.tasks.isEmpty &&
    (gPausedSba.battlefield.filter (·.name == "Human Soldier")).size == 0 &&
    gAfterSba.pending == .none &&
    gAfterSba.tasks.isEmpty &&
    (gAfterSba.battlefield.filter (·.name == "Human Soldier")).size == 1
  -- 3b. Optional `.moveAll` counters stale `toId` after `recordRemoveCountersMulti` triggers CR 800.4c exile of `toId`,
  --     and `surveilMoveLoop` stale-ID safety:
  let gMv0 := addPermanent (insertObject gBase bear p0 (.hand p0)) bear p0 p0
  let srcBearId := (gMv0.battlefield.filter (·.name == bear.name))[0]!.id
  let handBearId := (gMv0.player p0).hand.back!
  let (gMvPut, dstBearId) := gMv0.putOntoBattlefield handBearId p1 (cause := some testCause)
  let gMvCnt := gMvPut.recordPutCounters srcBearId .plusOnePlusOne 2 (byPlayer := some p0) (cause := some testCause)
  let gMvCtrl :=
    gMvCnt.createEffect
      (.layered (.objects #[dstBearId]) (.control p0) (.whileSourceHasCounter srcBearId .plusOnePlusOne))
      (cause := some testCause)
  let gMvP1Left := mustApply gMvCtrl p1 .concede
  let moveAllEff : Effect := {
    targets := .creature
    body := .optional .you none (.permanent (.modifyCounters (.moveAll .this none) (.target 0))) .noop
  }
  let gMvAsk := gMvP1Left.applyAbilityEffect p0 moveAllEff #[.permanent dstBearId] (some srcBearId)
  let gMvAccepted := mustApply gMvAsk p0 .accept
  let gSurveilStale := gBase.surveilMoveLoop p0 #[⟨999999⟩] none
  let staleIdSafetyOk :=
    (gMvP1Left.object! dstBearId).isOnBattlefield &&
    gMvAccepted.pending == .none &&
    (gMvAccepted.object! srcBearId).status.plusOnePlusOne == 0 &&
    (gMvAccepted.findObject? dstBearId).isNone &&
    (gMvAccepted.object! (gMvAccepted.followMoved dstBearId)).zone == .exile &&
    gSurveilStale.events.size == gBase.events.size
  mustHold "3a.popOuterOnceOk" popOuterOnceOk &&
  mustHold "3.replay" (replayOk #[gPausedSba]) &&
  mustHold "3.replay" (replayOk #[gAfterSba]) &&
  mustHold "3b.staleIdSafetyOk" staleIdSafetyOk &&
  mustHold "3.replay" (replayOk #[gMvAccepted])

#guard
  -- 3c. Trickster library-placement target departure runs the connive tail,
  --     `.surveil` departure runs `declineMayThenCore` + `finishLibraryLookCore`,
  --     `afterCollectDiscardBatch` ignores departed opponents, and `Library.draw` no-ops on departed player:
  let gTr0 := addPermanent (addPermanent gBase bear p0 p0) bear p1 p1
  let conniveBearId := (gTr0.battlefield.filter (·.controller == some p0))[0]!.id
  let targetBearId := (gTr0.battlefield.filter (·.controller == some p1))[0]!.id
  let p0HandBeforeTr := (gTr0.player p0).hand.size
  let tricksterEff : Effect := {
    targets := TargetSpec.creature.append (TargetSpec.creatureYouControl.asUpTo 1)
    body := .seq #[
      .moveZone (.target 0) (.library .owner (.fromTop (.const 1)) true) .put {},
      .player (.connive (.target 1))
    ]
  }
  let gTrAsk := gTr0.applyEffect p0 tricksterEff #[.permanent targetBearId, .permanent conniveBearId]
  let gTrLeft := mustApply gTrAsk p1 .concede
  -- `p0` drew a card into hand and is now prompted to discard for connive!
  let tricksterConniveTailOk :=
    (gTrLeft.player p1).leftTheGame &&
    (gTrLeft.player p0).hand.size == p0HandBeforeTr + 1 &&
    (match gTrLeft.pending with | .resolutionChoice q (.chooseObjects { action := .discardChain .., .. }) => q == p0 | _ => false)
  let p0HandBeforeSurv := (gBase.player p0).hand.size
  let gSurvAsk :=
    ((gBase.change (.pushContinuationFrame {})).changes #[
      .surveilReturnMvAtMost (some 3),
      .continuation (.pendingDrawAfterScry (some (p0, 1))),
      .pending (.surveil p1 1 1)
    ])
  let gSurvLeft := mustApply gSurvAsk p1 .concede
  let surveilLeaveOk :=
    gSurvLeft.pending == .none &&
    gSurvLeft.surveilReturnMvAtMost.isNone &&
    (gSurvLeft.player p0).hand.size == p0HandBeforeSurv + 1
  let gDiscBase := mustApply (insertObject (insertObject gBase bear p2 (.hand p2)) hero p2 (.hand p2)) p1 .concede
  let p2Nonlands := ((gDiscBase.player p2).hand.filter (fun id => !(gDiscBase.object! id).printed.types.contains .land)).extract 0 2
  let p0HandBeforeFinish := (gDiscBase.player p0).hand.size
  let gDiscAsk := gDiscBase.applyEffect p0 garrukDiscardTwoEffect #[]
  let gDiscFinished := mustApply gDiscAsk p2 (.choosePermanents p2Nonlands)
  let gDeadDraw := gDiscFinished.draw p1 2
  let deadDrawAndShortOk :=
    (gDiscFinished.player p0).hand.size == p0HandBeforeFinish &&
    gDeadDraw.events.size == gDiscFinished.events.size
  mustHold "3c.tricksterConniveTailOk" tricksterConniveTailOk &&
  mustHold "3.replay" (replayOk #[gTrLeft]) &&
  mustHold "3c.surveilLeaveOk" surveilLeaveOk &&
  mustHold "3.replay" (replayOk #[gSurvLeft]) &&
  mustHold "3c.deadDrawAndShortOk" deadDrawAndShortOk &&
  mustHold "3.replay" (replayOk #[gDiscFinished])

end Part5G22

end Phase26Item1EventAlignment

end Mtg.Engine.EventTests
