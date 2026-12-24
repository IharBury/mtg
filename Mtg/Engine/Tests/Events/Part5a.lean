import Mtg.Engine.Agent
import Mtg.Engine.Catalog.RealityFractureCommander
import Mtg.Engine.Tests.Builders
import Mtg.Engine.Tests.Events.Common
import Mtg.Engine.Catalog.Hobbit
import Mtg.Engine.Catalog.HobbitEternal
import Mtg.Engine.Catalog.MarvelSuperHeroes
import Mtg.Engine.Catalog.RealityFracture
import Mtg.Engine.Catalog.StarTrek
import Mtg.Engine.Catalog.StarTrekCommander

-- Consolidated from Part5a.lean
section
-- Merged from Part5a.lean
namespace Mtg.Engine.EventTests.Shard1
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
      | .rules (.permanent (.tapped eo d _)) => if eo.id == some oid then some d else none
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

end Mtg.Engine.EventTests.Shard1

-- Merged from Part5b.lean
namespace Mtg.Engine.EventTests.Shard2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def mkThreePlayer26i1 (_seed : UInt64 := 0) : Game := miniThreePlayer

/-
## Phase 26 Item 2 — Modal `allowsZeroTargets` & Layer-3 `announceMode`, CR 118.9a,d / 118.14 Sneak / `anyMana` / *The Ur-Sphinx* Ruling 942, multi-mode / `eachOpponent` targeting, and `Agent` mana checks
-/
section Phase26Item2EventAlignment

-- 1. CR 115.1c / 612 / 613.1c / 700.2a–b:
--    Modal `allowsZeroTargets` choosability (`spellModeIsChoosable`, `effectHasEnoughTargets`) and
--    Layer-3 `TextChange` evaluation at `announceMode` `.spell` and resolution.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let zeroMode : Effect := {
    targets := TargetSpec.creature.asUpTo 1
    body := Instruction.destroy (.target 0)
  }
  let reqElfMode : Effect := {
    targets := (.ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .elf), .hasType .creature])))
    body := Instruction.putPlusOne (.target 0) 1
  }
  let modalZeroDef : CardDef := {
    name := "P26i2 Modal Zero"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some { effect := { body := .chooseModes { modes := #[zeroMode, reqElfMode] } } }
  }
  let gEmpty := insertObject miniAfterDraw modalZeroDef p0 (.hand p0)
  let zeroSpellId := (gEmpty.player p0).hand.back!
  -- With 0 creatures on the battlefield, mode 0 (`allowsZeroTargets := true`) is choosable, mode 1 is not:
  let gCast0 := mustApply gEmpty p0 (.cast zeroSpellId)
  let zeroChoosableOk :=
    gEmpty.effectHasEnoughTargets p0 zeroMode &&
    !gEmpty.effectHasEnoughTargets p0 reqElfMode &&
    gCast0.pending == .chooseMode p0 &&
    !(gCast0.apply p0 (.chooseMode 1)).isOk
  let gMode0 := mustApply gCast0 p0 (.chooseMode 0)
  let gDecl0 := mustApply gMode0 p0 .decline
  let gRes0 := mustApply (mustApply gDecl0 p0 .pass) p1 .pass
  -- Layer 3 text change (`Elf` -> `Bear`) on the proposed modal spell makes mode 1 choosable against a Bear:
  let gWithBear := insertObject (addPermanent miniAfterDraw bear p1 p1) modalZeroDef p0 (.hand p0)
  let bearId := (gWithBear.battlefield.filter (·.name == bear.name))[0]!.id
  let bearSpellId := (gWithBear.player p0).hand.back!
  let gCastL3 := mustApply gWithBear p0 (.cast bearSpellId)
  let stackSpellId := gCastL3.proposedSpell.get!.spellId
  let gTextChanged :=
    gCastL3.createEffect
      (.layered (.objects #[stackSpellId]) (.text (.replaceCreatureType .elf .bear)) .indefinite)
      (cause := some testCause)
  let gMode1 := mustApply gTextChanged p0 (.chooseMode 1)
  let gTgt1 := mustApply gMode1 p0 (.target (.permanent bearId))
  let gRes1 := mustApply (mustApply gTgt1 p0 .pass) p1 .pass
  let layer3ModalOk :=
    !(gCastL3.apply p0 (.chooseMode 1)).isOk &&
    (gRes1.object! bearId).status.plusOnePlusOne == 1 &&
    gRes0.stack.isEmpty && gRes1.stack.isEmpty
  mustHold "1.zeroChoosableOk" zeroChoosableOk &&
  mustHold "1.layer3ModalOk" layer3ModalOk &&
  mustHold "1.replay" (replayOk #[gRes0, gRes1])

-- 2. CR 107.3 / 107.4e / 109.5 / 118.8 / 118.9 / 118.9a,d / 118.14 / 400.7h / 608.2g / 701.17c; Ruling 942:
--    Sneak + permission / Flashback rejection, `ManaCost.asAnyMana` (`.x` + `.twobrid`), and *The Ur-Sphinx*.
namespace Part5G24

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

#guard
  -- 2a. `ManaCost.asAnyMana` preserves `.x` and converts `.twobrid` to `{1}`:
  let xTwobridCost : ManaCost := ⟨#[.x, .twobrid .white, .colored .blue]⟩
  let twobridCard : CardDef := {
    name := "P26i2 X Twobrid"
    manaCost := xTwobridCost
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let gAny0 := insertObject miniAfterDraw twobridCard p0 .exile
  let exTwobridId := gAny0.objects.back!.id
  let anyPerm : PlayPermission := { player := p0, anyMana := true }
  let computedAnyCost :=
    gAny0.playManaCost { (gAny0.object! exTwobridId) with controller := some p0 } twobridCard
      (origPerm := some anyPerm)
  let nullSummonerDef : CardDef := { bear with name := "P26i2 Null Summoner", staticAbilities := #[.castExiledWithSevenInGraveyard] }
  let gNullBase := (List.range 7).foldl (fun g _ => insertObject g bear p0 (.graveyard p0)) gAny0
  let gNull0 := addPermanent gNullBase nullSummonerDef p0 p0
  let summonerId := (gNull0.battlefield.filter (·.name == nullSummonerDef.name))[0]!.id
  let nullExiledObj : GameObject :=
    { (gNull0.object! exTwobridId) with controller := some p0, exiledBy := some summonerId }
  let computedNullCost := gNull0.playManaCost nullExiledObj twobridCard
  let asAnyManaOk :=
    xTwobridCost.asAnyMana == ⟨#[.x, .generic 2]⟩ &&
    computedAnyCost == xTwobridCost &&
    computedNullCost == xTwobridCost &&
    gAny0.spellCanSpendAnyTypeMana { (gAny0.object! exTwobridId) with controller := some p0 } twobridCard
      (origPerm := some anyPerm) &&
    gNull0.spellCanSpendAnyTypeMana nullExiledObj twobridCard &&
    (ManaPool.empty.add (.colored .red) 2).canPay computedAnyCost { spendAsAnyType := true }
  -- 2b. CR 118.9a: `.castWithSneak` cannot combine with `origPerm` (`withoutManaCost`) or `Flashback`:
  let sneakFlashDef : CardDef := {
    name := "P26i2 Sneak Creature"
    manaCost := ManaCost.ofGeneric 3
    types := #[.creature]
    subtypes := #[.ninja]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    keywords := #[.flashback CostSpec.empty, .sneak CostSpec.empty]
  }
  let gSnkSetup : Game :=
    let g := addPermanent miniAfterDraw { bear with keywords := #[Keyword.haste] } p0 p0
    let atkId := (g.battlefield.filter (·.name == bear.name))[0]!.id
    let g := mustApply (mustApply (g.beginStep .beginningOfCombat) p0 .pass) p1 .pass
    let g := mustApply g p0 (.declareAttackers #[atkId] none #[] #[])
    let g := mustApply (mustApply g p0 .pass) p1 .pass
    mustApply g p1 (.declareBlockers #[])
  let atkBearId := (gSnkSetup.battlefield.filter (·.name == bear.name))[0]!.id
  let gSnkEx := insertObject gSnkSetup sneakFlashDef p0 .exile
  let exSnkId := gSnkEx.objects.back!.id
  let gSnkPerm :=
    gSnkEx.createEffect
      (.permission (some p0) (.playFromExile exSnkId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
  let gSnkGy := insertObject gSnkSetup sneakFlashDef p0 (.graveyard p0)
  let gySnkId := (gSnkGy.player p0).graveyard.back!
  let gSnkHand := insertObject gSnkSetup sneakFlashDef p0 (.hand p0)
  let handSnkId := (gSnkHand.player p0).hand.back!
  let gSnkLegal := mustApply (mustApply gSnkHand p0 (.castWithSneak handSnkId atkBearId)) p0 .pay
  let sneakAltExclusionOk :=
    !(gSnkPerm.apply p0 (.castWithSneak exSnkId atkBearId)).isOk &&
    !(gSnkGy.apply p0 (.castWithSneak gySnkId atkBearId)).isOk &&
    gSnkLegal.stack.size == 1
  mustHold "2a.asAnyManaOk" asAnyManaOk &&
  mustHold "2b.sneakAltExclusionOk" sneakAltExclusionOk &&
  mustHold "2.replay" (replayOk #[gSnkLegal])

#guard
  -- 2c. *The Ur-Sphinx* Ruling 942: simultaneous mill, `controller` casts up to one milled card per player
  --     (`withoutPaying := true`, sorcery timing ignored, `X = 0`) while the trigger is still on the stack,
  --     and no residual graveyard cast permission persists once the trigger finishes resolving:
  let urSphinxDef : CardDef :=
    fromOracle [
      "The Ur-Sphinx",
      "{6}{W}{U}{B}",
      "Legendary Creature — Sphinx Avatar",
      "10/10",
      "Flying",
      "Whenever one or more Sphinxes you control attack, each player mills that many cards. For each player, you may cast a card that player milled this way without paying its mana cost."
    ]
  let sorcGain3Def : CardDef := {
    name := "P26i2 Milled Sorcery"
    manaCost := ManaCost.ofGeneric 4
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 3 } }
  }
  let sorcXDrawDef : CardDef := {
    name := "P26i2 Milled X Sorcery"
    manaCost := ⟨#[.x, .colored .blue]⟩
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 2 } }
  }
  let gUr0 : Game :=
    let g := addPermanent miniAfterDraw { urSphinxDef with keywords := #[Keyword.flying, Keyword.haste] } p0 p0
    let g := insertObject g sorcGain3Def p0 (.library p0)
    let g := insertObject g sorcXDrawDef p1 (.library p1)
    mustApply (mustApply (g.beginStep .beginningOfCombat) p0 .pass) p1 .pass
  let sphinxId := (gUr0.battlefield.filter (·.name == "The Ur-Sphinx"))[0]!.id
  let gUrAtk := mustApply gUr0 p0 (.declareAttackers #[sphinxId] none #[] #[])
  -- Pass priority so *The Ur-Sphinx*'s attack trigger begins resolving:
  let gUrTrigRes := mustApply (mustApply gUrAtk p0 .pass) p1 .pass
  -- Trigger is STILL on the stack while `p0` is prompted to cast from `p0`'s milled bucket:
  let bucket0Id :=
    match gUrTrigRes.pending with
    | .resolutionChoice q (.castDuringResolution { eligible := ids, withoutPaying := true, exileInstantSorceryInstead := false, .. }) =>
      if q == p0 && ids.size == 1 then ids[0]! else ⟨0⟩
    | _ => ⟨0⟩
  let triggerOnStackDuringBucket0 :=
    bucket0Id != ⟨0⟩ && !gUrTrigRes.stack.isEmpty && gUrTrigRes.resolvingAbility.isSome
  -- `p0` casts `sorcGain3Def` (`withoutPaying := true`, sorcery during declareAttackers!), which then advances to `p1`'s bucket:
  let gAfterBucket0 := mustApply gUrTrigRes p0 (.cast bucket0Id)
  let bucket1Id :=
    match gAfterBucket0.pending with
    | .resolutionChoice q (.castDuringResolution { eligible := ids, withoutPaying := true, exileInstantSorceryInstead := false, .. }) =>
      if q == p0 && ids.size == 1 then ids[0]! else ⟨0⟩
    | _ => ⟨0⟩
  let triggerStillOnStackDuringBucket1 :=
    bucket1Id != ⟨0⟩ && gAfterBucket0.stack.size == 2 && gAfterBucket0.resolvingAbility.isSome
  -- `p0` declines `p1`'s bucket (`sorcXDrawDef` stays in `p1`'s graveyard); trigger finishes resolving, leaving only `sorcGain3Def` on the stack, and neither `p0` nor `p1` can cast `sorcXDrawDef` from graveyard afterwards:
  let gAfterBucket1 := mustApply gAfterBucket0 p0 .decline
  let urSphinxOk :=
    triggerOnStackDuringBucket0 &&
    triggerStillOnStackDuringBucket1 &&
    gAfterBucket1.pending == .none &&
    gAfterBucket1.stack.size == 1 &&
    (gAfterBucket1.object! gAfterBucket1.stack[0]!.objectId).name == sorcGain3Def.name &&
    !(gAfterBucket1.apply p0 (.cast bucket1Id)).isOk &&
    !(gAfterBucket1.apply p1 (.cast bucket1Id)).isOk
  mustHold "2c.urSphinxOk" urSphinxOk &&
  mustHold "2.replay" (replayOk #[gUrTrigRes]) &&
  mustHold "2.replay" (replayOk #[gAfterBucket0]) &&
  mustHold "2.replay" (replayOk #[gAfterBucket1])

end Part5G24

-- 3. CR 115.1c / 601.2c / 602.2b / 608.2b / 700.2d:
--    Multi-mode variable target structure (*Atlantis Attacks* Teamwork) and `controller := .eachOpponent`
--    per-opponent expansion (*Bilbo's Burglaring* with CR 608.2b per-slot controller check, plus modal activated ability).
namespace Part5G25

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

#guard
  -- 3a. *Atlantis Attacks* cast with Teamwork chooses both modes (1 player slot + 1-or-2 nonland slots):
  let atlantisDef : CardDef :=
    fromOracle [
      "Atlantis Attacks",
      "{5}{U}{U}",
      "Sorcery",
      "Teamwork 4 (As an additional cost to cast this spell, you may tap any number of creatures you control with total power 4 or more.)",
      "Choose one. If this spell was cast using teamwork, choose both instead.",
      "• Target player creates a 6/5 blue Leviathan creature token with hexproof.",
      "• Return one or two target nonland permanents to their owners' hands."
    ]
  let bigHelper : CardDef := creature "P26i2 Helper 4/4" ManaCost.empty #[.merfolk] 4 4
  let artDef1 : CardDef := { name := "P26i2 Relic One", types := #[.artifact] }
  let artDef2 : CardDef := { name := "P26i2 Relic Two", types := #[.artifact] }
  let gAtl0 : Game :=
    let g := addPermanent (addPermanent (addPermanent miniAfterDraw bigHelper p0 p0) artDef1 p1 p1) artDef2 p1 p1
    insertObject g { atlantisDef with manaCost := ManaCost.empty } p0 (.hand p0)
  let helperId := (gAtl0.battlefield.filter (·.name == bigHelper.name))[0]!.id
  let relic1Id := (gAtl0.battlefield.filter (·.name == artDef1.name))[0]!.id
  let relic2Id := (gAtl0.battlefield.filter (·.name == artDef2.name))[0]!.id
  let atlId := (gAtl0.player p0).hand.back!
  let gAtlCast := mustApply gAtl0 p0 (.cast atlId)
  let gAtlMode := mustApply gAtlCast p0 (.chooseMode 0)
  let gAtlAnnTeam := mustApply gAtlMode p0 (.announceTeamwork true)
  let gAtlTeam := mustApply gAtlAnnTeam p0 (.choosePermanents #[helperId])
  -- Mode 0 takes `Target.player p0`; Mode 1 ("one or two target nonland permanents") accepts either
  -- 1 target via `.target` (auto-skipping optional slot 2) or 2 targets simultaneously via `.targets`:
  let gAtlT0 := mustApply gAtlTeam p0 (.target (.player p0))
  let gAtlT1 := mustApply gAtlT0 p0 (.target (.permanent relic1Id))
  let gAtlRes1 := mustApply (mustApply gAtlT1 p0 .pass) p1 .pass
  let gAtlBoth := mustApply gAtlT0 p0 (.targets #[.permanent relic1Id, .permanent relic2Id])
  let gAtlRes2 := mustApply (mustApply gAtlBoth p0 .pass) p1 .pass
  let atlantisTeamworkOk :=
    gAtlRes1.battlefield.any (fun o => o.controller == some p0 && o.name == "Leviathan") &&
    !(gAtlRes1.battlefield.any (·.id == relic1Id)) &&
    gAtlRes1.battlefield.any (·.id == relic2Id) &&
    (gAtlRes1.player p1).hand.any (fun id => (gAtlRes1.object! id).name == artDef1.name) &&
    gAtlRes2.battlefield.any (fun o => o.controller == some p0 && o.name == "Leviathan") &&
    !(gAtlRes2.battlefield.any (·.id == relic1Id)) &&
    !(gAtlRes2.battlefield.any (·.id == relic2Id))
  -- 3b. *Bilbo's Burglaring* (`controller := .eachOpponent`, `allowsZeroTargets := true`) in 3-player game:
  --     `p0` targets `p1`'s artifact for slot 0 and `p2`'s artifact for slot 1; if `p1`'s artifact changes
  --     control to `p2` before resolution, slot 0 becomes illegal under CR 608.2b while slot 1 still resolves!
  let bilboDef : CardDef :=
    fromOracle [
      "Bilbo's Burglaring",
      "{4}{U}{U}",
      "Sorcery",
      "For each opponent, gain control of up to one target artifact that player controls."
    ]
  let gBilbo0 : Game :=
    let g := (mkThreePlayer26i1 2623).beginStep .precombatMain
    let g := addPermanent (addPermanent g artDef1 p1 p1) artDef2 p2 p2
    insertObject g { bilboDef with manaCost := ManaCost.empty } p0 (.hand p0)
  let bArt1Id := (gBilbo0.battlefield.filter (·.name == artDef1.name))[0]!.id
  let bArt2Id := (gBilbo0.battlefield.filter (·.name == artDef2.name))[0]!.id
  let bilboSpellId := (gBilbo0.player p0).hand.back!
  let gBCast := mustApply gBilbo0 p0 (.cast bilboSpellId)
  -- Slot 0 rejects `bArt2Id` (controlled by `p2`, not `p1`!):
  let slot0RejectsWrongOpp := !(gBCast.apply p0 (.target (.permanent bArt2Id))).isOk
  let gBT0 := mustApply gBCast p0 (.target (.permanent bArt1Id))
  let gBT1 := mustApply gBT0 p0 (.target (.permanent bArt2Id))
  -- Before resolution, `p2` gains control of `bArt1Id` (so `bArt1Id` is still controlled by an opponent,
  -- yet NO LONGER controlled by slot 0's opponent `p1`!):
  let gBShifted :=
    gBT1.createEffect (.layered (.objects #[bArt1Id]) (.control p2) .untilEndOfTurn) (cause := some testCause)
  let gBRes := mustApply (mustApply (mustApply gBShifted p0 .pass) p1 .pass) p2 .pass
  let bilboPerSlotOk :=
    slot0RejectsWrongOpp &&
    gBRes.controlledBy (gBRes.object! bArt1Id) p2 &&
    gBRes.controlledBy (gBRes.object! bArt2Id) p0
  mustHold "3a.atlantisTeamworkOk" atlantisTeamworkOk &&
  mustHold "3.replay" (replayOk #[gAtlRes1]) &&
  mustHold "3.replay" (replayOk #[gAtlRes2]) &&
  mustHold "3b.bilboPerSlotOk" bilboPerSlotOk &&
  mustHold "3.replay" (replayOk #[gBRes])

#guard
  -- 3c. Modal activated ability with `controller := .eachOpponent` expands per-opponent slots at `announceMode` and resolution:
  let modalEachOppActivator : CardDef := {
    name := "P26i2 Modal EachOpp Rod"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.mkModal CostSpec.empty #[
      { targets := (.forEachOpponentControlled (.hasType .creature) (.exact 1))
        body := Instruction.tapAndStun .allTargets },
      { body := Instruction.gainLifeFixed 1 }
    ]]
  }
  let gAct0 : Game :=
    let g := mkThreePlayer26i1 2624
    addPermanent (addPermanent (addPermanent g modalEachOppActivator p0 p0) bear p1 p1) hero p2 p2
  let rodId := (gAct0.battlefield.filter (·.name == modalEachOppActivator.name))[0]!.id
  let p1BearId := (gAct0.battlefield.filter (·.name == bear.name))[0]!.id
  let p2HeroId := (gAct0.battlefield.filter (·.name == hero.name))[0]!.id
  let gAct1 := mustApply gAct0 p0 (.activate rodId 0)
  let gActMode0 := mustApply gAct1 p0 (.chooseMode 0)
  let gActT0 := mustApply gActMode0 p0 (.target (.permanent p1BearId))
  let gActT1 := mustApply gActT0 p0 (.target (.permanent p2HeroId))
  let gActRes := mustApply (mustApply (mustApply gActT1 p0 .pass) p1 .pass) p2 .pass
  let modalActivatedEachOppOk :=
    (gActRes.object! p1BearId).status.tapped &&
    (gActRes.object! p1BearId).status.stun == 1 &&
    (gActRes.object! p2HeroId).status.tapped &&
    (gActRes.object! p2HeroId).status.stun == 1
  mustHold "3c.modalActivatedEachOppOk" modalActivatedEachOppOk &&
  mustHold "3.replay" (replayOk #[gActRes])

end Part5G25

-- 4. `Agent.lean` CR 106.6 / 116.2b / 118.9d mana checks:
--    `chooseActivate` rejects creature-only mana for synthetic `.frc .turnFaceUp`,
--    `chooseCast` checks taxes under `withoutManaCost`, and `payGenericOrTapFirstSource` declines
--    when only restricted or insufficient mana is available.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let emptyHand (g : Game) (pl : PlayerId) : Game :=
    (g.player pl).hand.foldl (fun acc hid =>
      (acc.move hid (.graveyard pl) none (cause := some testCause)).1) g
  -- 4a. Face-down Morph permanent with `{1}` morph cost cannot be turned face up using `.creatureSource` mana,
  --     whereas unrestricted `{C}` mana DOES let `Agent.choose` turn it face up:
  let morphDef : CardDef := {
    name := "P26i2 Morph Spy"
    manaCost := ManaCost.ofGeneric 3
    types := #[.creature]
    subtypes := #[.elf]
    power := some (.fixed 2)
    toughness := some (.fixed 2)
    keywords := #[.morph (CostSpec.ofGeneric 1)]
  }
  let gMorphBase : Game :=
    let g := emptyHand (addPermanent miniAfterDraw morphDef p0 p0) p0
    let mid := (g.battlefield.filter (·.name == morphDef.name))[0]!.id
    setFaceDown g mid true
  let morphPermId := (gMorphBase.battlefield.filter (·.status.faceDown))[0]!.id
  let gMorphRestricted :=
    gMorphBase.record (GameEvent.manaAdded gMorphBase.turnNumber p0
      #[{ mana := .colorless, restriction := some .creatureSource }] (cause := some testCause))
  let gMorphUnrestricted := gMorphBase.addMana p0 .colorless 1
  let agentSkipsTurnFaceUpWithCreatureMana :=
    (match Agent.choose gMorphRestricted p0 with | some .pass => true | _ => false) &&
    (match Agent.choose gMorphUnrestricted p0 with
     | some (.activate id 0) => id == morphPermId
     | _ => false)

  -- 4b. Exiled noncreature draw spell with `withoutManaCost := true`:
  --     castable at 0 mana when untaxed, skipped by `chooseCast` at 0 mana under opponent's `{1}` tax:
  let taxPermDef : CardDef := {
    name := "P26i2 Tax Statue"
    types := #[.artifact]
    staticAbilities := #[.opponentsNoncreatureSpellsCostMore]
  }
  let freeSorcDef : CardDef := {
    name := "P26i2 Taxed Free Sorcery"
    manaCost := ManaCost.ofGeneric 2
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
  }
  let gUntaxedFree : Game :=
    let g := insertObject (emptyHand miniAfterDraw p0) freeSorcDef p0 .exile
    let exId := g.objects.back!.id
    g.createEffect
      (.permission (some p0) (.playFromExile exId { player := p0, withoutManaCost := true }) .untilEndOfTurn)
      (cause := some testCause)
  let untaxedExId := gUntaxedFree.objects.back!.id
  let gTax0 := addPermanent gUntaxedFree taxPermDef p1 p1
  let agentSkipsUnpayableTaxedFreeCast :=
    (match Agent.choose gUntaxedFree p0 with
     | some (.cast id) => id == untaxedExId
     | _ => false) &&
    (match Agent.choose gTax0 p0 with | some .pass => true | _ => false)

  -- 4c. `payGenericOrTapFirstSource` declines without tapping a restricted mana source or single land for `{2}`:
  let instOnlyManaLand : CardDef := {
    name := "P26i2 Spell Haven"
    types := #[.land]
    activatedAbilities := #[ActivatedAbility.manaAbility (.oneOf .anyColor (.const 1)) (restriction := some .instantOrSorcery)]
  }
  let gRestrictedLand := addPermanent miniAfterDraw instOnlyManaLand p0 p0
  let gOneForest := addPermanent miniAfterDraw forest p0 p0
  let payGenericCheckOk :=
    (match Agent.payGenericOrTapFirstSource gRestrictedLand p0 1 with | some .decline => true | _ => false) &&
    (match Agent.payGenericOrTapFirstSource gOneForest p0 2 with | some .decline => true | _ => false) &&
    (match Agent.payGenericOrTapFirstSource gOneForest p0 1 with
     | some (.tapForMana _ _) => true
     | _ => false)

  mustHold "4a.turnFaceUpManaOk" agentSkipsTurnFaceUpWithCreatureMana &&
  mustHold "4b.taxedFreeCastOk" agentSkipsUnpayableTaxedFreeCast &&
  mustHold "4c.payGenericCheckOk" payGenericCheckOk

end Phase26Item2EventAlignment

section Phase26Item3EventAlignment

-- 1. Impending ETB `.time` counter replacements (CR 122.6 / 614.1c / 614.12 / 616.1g / 702.176a)
--    and `GameEvent.enteredBattlefield` matching token `ZoneEvent.created` and rejecting
--    battlefield-to-battlefield `.moved` (CR 111.6 / 614.1c):
#guard
  let p0 : PlayerId := ⟨0⟩
  let impDef : CardDef := {
    bear with
    name := "P26i3 Impending Overlord"
    types := #[.enchantment, .creature]
    keywords := #[.impending 2 CostSpec.empty]
  }
  let samsonDef : CardDef := {
    bear with
    name := "P26i3 Doc Samson"
    staticAbilities := #[.extraCounterOnPermanents]
  }
  -- 1a. Competing `.extraCounterOnPermanents` (+1) and `.modifyCountersPut` (×2) on Impending 2:
  --     pauses on `Pending.chooseReplacement` and enters with `(2 + 1) * 2 = 6` `.time` counters
  --     (single `entersWith`, zero duplicate post-entry `countersPut`, not a creature):
  let g0 := addPermanent (insertObject (emptyHand miniAfterDraw p0) impDef p0 (.hand p0)) samsonDef p0 p0
  let samsonId := (g0.permanentsOf p0).find? (·.name == "P26i3 Doc Samson") |>.get!.id
  let dblSpec : ReplacementSpec := {
    id := { kind := .multiplyCountersPut, object := some samsonId, counterKind := some .time }
    source := some samsonId, controller := some p0, affectedPlayer := p0
    kind := .modifyCountersPut none (some .time) 0 2
  }
  let g1 := g0.createEffect (.replacement dblSpec) (cause := some testCause)
  let impHandId := (g1.player p0).hand[0]!
  let gCast := mustApply (mustApply g1 p0 (.cast impHandId)) p0 (.announceAlternativeCast true)
  let gPaused := passBoth gCast
  let pausedOk :=
    match gPaused.pending with
    | .chooseReplacement chooser choices => chooser == p0 && choices.size == 2
    | _ => false
  -- Choose `+1` first so `(2 + 1) * 2 = 6`:
  let addChoice :=
    match gPaused.pending with
    | .chooseReplacement _ choices =>
      choices.find? (fun rid => rid.kind == .extraCounterOnPermanents) |>.getD choices[0]!
    | _ => default
  let gEntered := mustApply gPaused p0 (.chooseReplacement addChoice)
  let enteredPerm := (gEntered.permanentsOf p0).find? (·.name == "P26i3 Impending Overlord") |>.get!
  let postMoveCountersPut :=
    (gEntered.events.extract gCast.events.size gEntered.events.size).any fun e =>
      match e.change with
      | .rules (.permanent (.counters (.object obj) _ (.put _) _)) => obj.id == some enteredPerm.id
      | _ => false
  let modOk :=
    pausedOk &&
    enteredPerm.status.counterCount .time == 6 &&
    !gEntered.isCreature enteredPerm &&
    gEntered.isEnchantment enteredPerm &&
    !postMoveCountersPut

  -- 1b. Prevention / zeroing (`mult := 0`, e.g. Solemnity or opponent Vorinclex on 1):
  --     `0` placed `.time` counters leaves the permanent a creature immediately (CR 702.176a):
  let gZeroBase := insertObject (emptyHand miniAfterDraw p0) impDef p0 (.hand p0)
  let zeroSpec : ReplacementSpec := {
    id := { kind := .multiplyCountersPut, object := none, counterKind := some .time }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .modifyCountersPut none (some .time) 0 0
  }
  let gZero0 := gZeroBase.createEffect (.replacement zeroSpec) (cause := some testCause)
  let zeroHandId := (gZero0.player p0).hand[0]!
  let gZeroCast := mustApply (mustApply gZero0 p0 (.cast zeroHandId)) p0 (.announceAlternativeCast true)
  let gZeroEntered := passBoth gZeroCast
  let zeroPerm := (gZeroEntered.permanentsOf p0).find? (·.name == "P26i3 Impending Overlord") |>.get!
  let zeroOk :=
    zeroPerm.status.counterCount .time == 0 &&
    gZeroEntered.isCreature zeroPerm &&
    !gZeroEntered.activeEffects.any (fun (_, eff) => eff == .notACreature zeroPerm.id)

  -- 1c. `GameEvent.enteredBattlefield` matches token `ZoneEvent.created` on `.battlefield`,
  --     rejects non-battlefield `ZoneEvent.created`, matches `.stack → .battlefield` `.moved`,
  --     and rejects `.battlefield → .battlefield` `.moved`:
  let (gTok, _) := miniAfterDraw.createToken p0 Game.humanSoldierToken (cause := some testCause)
  let tokEv? :=
    (gTok.events.extract miniAfterDraw.events.size gTok.events.size).find? fun e =>
      match e.change with
      | .rules (.zone (.created ..)) => true
      | _ => false
  let nonBfObj : EventObject := { id := some ⟨999⟩, name := "Copy", zone := .stack }
  let nonBfCreatedEv : GameEvent := GameEvent.created 1 p0 nonBfObj testCause
  let bfToBfMovedEv : GameEvent :=
    GameEvent.moved 1 { nonBfObj with zone := .battlefield } .battlefield .battlefield (cause := testCause)
  let stackToBfEv? :=
    (gZeroEntered.events.extract gZeroCast.events.size gZeroEntered.events.size).find? fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ .stack .battlefield _ _ _ _)) => true
      | _ => false
  let etbEventOk :=
    tokEv?.any (·.enteredBattlefield) &&
    !nonBfCreatedEv.enteredBattlefield &&
    !bfToBfMovedEv.enteredBattlefield &&
    stackToBfEv?.any (·.enteredBattlefield)

  mustHold "1a.impendingModifiedCountersOk" modOk &&
  mustHold "1b.impendingZeroCountersCreatureOk" zeroOk &&
  mustHold "1c.enteredBattlefieldPredicateOk" etbEventOk &&
  mustHold "1.replay" (replayOk #[gEntered, gZeroEntered, gTok])

-- 2. Pause-safe divided damage, tight `startEventIdx` capture across queued
--    steps, and `.opponentsControl` / `!hasSubtype` recipient re-verification (CR 119.9 /
--    120.3f / 608.2c / 616.1 / 702.15b):
namespace Part5G28

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def g3 :=
  match Start.start {
    seats := #[{ name := "P0", deck := testRedDeck },
               { name := "P1", deck := testRedDeck },
               { name := "P2", deck := testRedDeck }]
    startingPlayer := some 0
    seed := 26 } with
  | .ok g => keepOpeningHands g 16
  | .error e => panic! e

private def divLifelinkDef : CardDef := {
  bear with
  name := "P26i3 Lifelink Titan"
  keywords := #[Keyword.lifelink]
  triggeredAbilities := #[.onEnterDealDividedDamage 3 3]
}

private def toughDef : CardDef := {
  bear with
  name := "P26i3 Tough Target"
  power := some (.fixed 1)
  toughness := some (.fixed 8)
}

private def gBase :=
  (addPermanent
    (addPermanent
      (addPermanent g3 divLifelinkDef p0 p0)
      toughDef p1 p1)
    toughDef p2 p2).change (.pushContinuationFrame {})

private def src := (gBase.permanentsOf p0).find? (·.name == "P26i3 Lifelink Titan") |>.get!

private def v1 := (gBase.permanentsOf p1).find? (·.name == "P26i3 Tough Target") |>.get!

private def v2 := (gBase.permanentsOf p2).find? (·.name == "P26i3 Tough Target") |>.get!

private def addTwoDmgReps (g : Game) : Game :=
  let add1 : ReplacementSpec := {
    id := { kind := .addNoncombatDamage, object := some src.id }
    source := some src.id, controller := some p0, affectedPlayer := p0
    kind := .addNoncombatDamage (some src.id) 1 }
  let dbl : ReplacementSpec := {
    id := { kind := .multiplyDamage, object := some v1.id }
    source := some v1.id, controller := some p0, affectedPlayer := p0
    kind := .multiplyDamage (some src.id) 2 }
  (g.createEffect (.replacement add1) (cause := some testCause)).createEffect
    (.replacement dbl) (cause := some testCause)

private def resolveAllRepChoices (g : Game) : Game := Id.run do
  let mut cur := g
  let mut fuel := 16
  while fuel > 0 do
    fuel := fuel - 1
    match cur.pending with
    | .chooseReplacement chooser choices =>
      let pick :=
        choices.find? (fun rid => rid.kind == .addNoncombatDamage) |>.getD choices[0]!
      cur := mustApply cur chooser (.chooseReplacement pick)
    | _ => fuel := 0
  return cur

private def countLifeGainsSince (g : Game) (sIdx : Nat) : Array (PlayerId × Nat) :=
  (g.events.extract sIdx g.events.size).filterMap fun e =>
    match e.change with
    | .rules (.life (.gained q amt)) => some (q, amt)
    | _ => none

-- 2c. `.opponentsControl` (`onlyOpponentsOf`) and `dealDamageToEachNonSubtypeAndOpponents`
--     (`onlyNonSubtype`) re-verify recipient predicates after `Pending.chooseReplacement` pauses:
private def gReverify0 := addTwoDmgReps gBase

#guard
  -- 2a. `applyTriggeredAbility` `.dividedDamage` pauses across `Pending.chooseReplacement`
  --     and aggregates CR 702.15b lifelink into a single `LifeEvent.gained` (`(2+1)*2 + (1+1)*2 = 10`),
  --     and checks target 2's legality ONLY after target 1's replacement choice completes:
  let gDiv0 := addTwoDmgReps gBase
  let sDiv := gDiv0.events.size
  let divAb : TriggeredAbility := .onEnterDealDividedDamage 3 3
  let gDivPaused :=
    gDiv0.applyTriggeredAbility p0 divAb (some src.id)
      #[Target.permanent v1.id, Target.permanent v2.id] #[2, 1] none none "P26i3 Lifelink Titan"
  let divPausedOk :=
    (match gDivPaused.pending with | .chooseReplacement .. => true | _ => false) &&
    (gDivPaused.object! v2.id).status.damage == 0
  let gDivDone := resolveAllRepChoices gDivPaused
  let divGains := countLifeGainsSince gDivDone sDiv
  -- Also verify mid-pause hexproof on target 2 causes target 2 to be skipped when resumed:
  let gDivHexMid :=
    gDivPaused.createEffect (.keywordsUntilEot v2.id #[Keyword.hexproof]) (cause := some testCause)
  let gDivHexDone := resolveAllRepChoices gDivHexMid
  let divHexGains := countLifeGainsSince gDivHexDone sDiv
  let divTrigOk :=
    divPausedOk &&
    (gDivDone.object! v1.id).status.damage == 6 &&
    (gDivDone.object! v2.id).status.damage == 4 &&
    divGains == #[(p0, 10)] &&
    (gDivHexDone.object! v1.id).status.damage == 6 &&
    (gDivHexDone.object! v2.id).status.damage == 0 &&
    divHexGains == #[(p0, 6)]
  -- 2b. Tight `startEventIdx` capture when queued behind an earlier paused step from the SAME
  --     lifelink source `src`: Step 1 deals `(1+1)*2 = 4` damage + 4 lifelink, then queued
  --     `dealDamageLoseIndestructibleExileTo` deals `(1+1)*2 = 4` damage + 4 lifelink (NOT 8!):
  let gTight0 := addTwoDmgReps gBase
  let sTight := gTight0.events.size
  let gStep1Paused :=
    gTight0.dealDamageToPlayer p1 1 (source := some src) (cause := some testCause)
  let gStep2Queued :=
    gStep1Paused.applyEffect p0 (Effect.dealDamageLoseIndestructibleExile 1) #[.permanent v2.id]
      (sourceId := some src.id)
  let gTightDone := resolveAllRepChoices gStep2Queued
  let tightGains := countLifeGainsSince gTightDone sTight
  -- Also test divided damage queued behind `gStep1Paused`:
  let gDiv7Queued :=
    gStep1Paused.applyTriggeredAbility p0
      { word := .when, pattern := .thisEnters, effect := {
          targets := TargetSpec.dividedDamage .anyTarget 1 1
          body := Instruction.dealDamage .allTargets (.const 1) .this { divided := true } } }
      (some src.id) #[Target.player p2] #[1]
  let gDiv7Done := resolveAllRepChoices gDiv7Queued
  let div7Gains := countLifeGainsSince gDiv7Done sTight
  let tightWindowOk :=
    tightGains == #[(p0, 4), (p0, 4)] &&
    div7Gains == #[(p0, 4), (p0, 4)]
  let gOppPaused :=
    gReverify0.applyEffect p0
      { body := Instruction.dealDamageFixed
          (.objects (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .opponent]))) 1 }
      #[] (sourceId := some src.id)
  -- Gain control of `v2` for `p0` while paused after `v1`'s prompt:
  let gOppSteal :=
    gOppPaused.createEffect (.control v2.id p0) (cause := some testCause)
  let gOppDone := resolveAllRepChoices gOppSteal
  let oppReverifyOk :=
    (gOppDone.object! v1.id).status.damage == 4 &&
    (gOppDone.object! v2.id).status.damage == 0
  mustHold "2a.dividedDamageLoopOk" divTrigOk &&
  mustHold "2.replay" (replayOk #[gDivDone]) &&
  mustHold "2.replay" (replayOk #[gDivHexDone]) &&
  mustHold "2b.tightStartEventIdxOk" tightWindowOk &&
  mustHold "2.replay" (replayOk #[gTightDone]) &&
  mustHold "2.replay" (replayOk #[gDiv7Done]) &&
  mustHold "2c.recipientReverifyOk" oppReverifyOk &&
  mustHold "2.replay" (replayOk #[gOppDone])

#guard
  let sNonSub := gReverify0.events.size
  let gNonSubPaused :=
    gReverify0.applyEffect p0
      { body := Instruction.dealDamageFixed
          (.both
            (.inZones .battlefield (.all #[.hasType .creature, .not (.hasSubtype (.literal .dragon))]))
            .opponents) 1 }
      #[] (sourceId := some src.id)
  -- Phase out `v2` while paused on `src`'s prompt so it is skipped:
  let gNonSubLeft :=
    gNonSubPaused.record (GameEvent.phasedOut gNonSubPaused.turnNumber
      (gNonSubPaused.snapshot (gNonSubPaused.object! v2.id)) (cause := testCause))
  let gNonSubDone := resolveAllRepChoices gNonSubLeft
  let nonSubGains := countLifeGainsSince gNonSubDone sNonSub
  -- `src` (4 dmg), `v1` (4 dmg), `v2` skipped (phased out!), `p1` (4 dmg), `p2` (4 dmg) => single 16 life gain!
  let nonSubReverifyOk :=
    (gNonSubDone.object! v1.id).status.damage == 4 &&
    (gNonSubDone.object! v2.id).status.damage == 0 &&
    nonSubGains == #[(p0, 16)]
  mustHold "2c.recipientReverifyOk" nonSubReverifyOk &&
  mustHold "2.replay" (replayOk #[gNonSubDone])

end Part5G28

-- 3. `.equippedBecomesTapped` (*Hawkeye's Bow*), *Balin, Loremaster*, and *Eye of Jace* LKI
--    (CR 101.3 / 113.7a / 301.5d / 603.3a / 608.2h / 609.3 / 702.15b):
namespace Part5G29

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

#guard
  -- 3a. *Hawkeye's Bow* controlled by `p0` attached to `p1`'s creature `c1`:
  --     tapping `c1` queues `.equippedBecomesTapped` for `p0` (`eqCtrl`), and when attached to
  --     `p0`'s lifelink creature `c0` that leaves the battlefield before resolution, `c0`'s LKI
  --     still deals the 1 damage to `p1` and grants `p0` 1 lifelink life!
  let bowDef : CardDef :=
    fromOracle [
      "Hawkeye's Bow",
      "{R}",
      "Artifact — Equipment",
      "Equipped creature gets +1/+0 and has reach.",
      "Whenever equipped creature becomes tapped, it deals 1 damage to each opponent.",
      "Equip {1} ({1}: Attach to target creature you control. Equip only as a sorcery.)"
    ]
  let llBearDef : CardDef := { bear with name := "P26i3 Lifelink Archer", keywords := #[Keyword.lifelink] }
  let gBow0 :=
    addPermanent (addPermanent (emptyHand miniAfterDraw p0) bowDef p0 p0) bear p1 p1
  let bowId0 := (gBow0.permanentsOf p0).find? (·.name == "Hawkeye's Bow") |>.get!.id
  let oppCreatureId := (gBow0.permanentsOf p1).find? (·.name == bear.name) |>.get!.id
  let gBowOnOpp :=
    gBow0.attachSourceTo (gBow0.object! bowId0) (gBow0.object! oppCreatureId) (cause := some testCause)
  let gOppTapped :=
    (gBowOnOpp.becomeTapped (gBowOnOpp.object! oppCreatureId) (cause := some testCause)).receivePriority p0
  let bowQueuedForEqCtrl :=
    gOppTapped.stack.any (fun e =>
      e.controller == p0 && (gOppTapped.object! e.objectId).sourceId == some bowId0)
  let gBowOppResolved := gOppTapped.resolveTop
  let bowOnOppOk :=
    bowQueuedForEqCtrl && (gBowOppResolved.player p1).life == 19
  -- Detached / departed triggering lifelink creature LKI:
  let gBowLki0 :=
    addPermanent (addPermanent (emptyHand miniAfterDraw p0) bowDef p0 p0) llBearDef p0 p0
  let bowId1 := (gBowLki0.permanentsOf p0).find? (·.name == "Hawkeye's Bow") |>.get!.id
  let archerId := (gBowLki0.permanentsOf p0).find? (·.name == "P26i3 Lifelink Archer") |>.get!.id
  let gBowAttached :=
    gBowLki0.attachSourceTo (gBowLki0.object! bowId1) (gBowLki0.object! archerId) (cause := some testCause)
  let gBowTriggered :=
    (gBowAttached.becomeTapped (gBowAttached.object! archerId) (cause := some testCause)).receivePriority p0
  -- Destroy `P26i3 Lifelink Archer` BEFORE Hawkeye's Bow trigger resolves:
  let (gArcherGone, _) := gBowTriggered.move archerId (.graveyard p0) none (cause := some testCause)
  let gBowLkiResolved := gArcherGone.resolveTop
  let bowLkiDmgSrcOk :=
    gBowLkiResolved.events.any fun e =>
      match e.change with
      | .rules (.damage (.dealt pkts)) =>
        pkts.any (fun pkt => pkt.source.id == some archerId && pkt.amount == 1)
      | _ => false
  let bowLkiOk :=
    bowLkiDmgSrcOk &&
    (gBowLkiResolved.player p1).life == 19 &&
    (gBowLkiResolved.player p0).life == 21
  mustHold "3a.hawkeyeBowLkiOk" bowOnOppOk &&
  mustHold "3.replay" (replayOk #[gBowOppResolved]) &&
  mustHold "3a.hawkeyeBowLkiOk" bowLkiOk &&
  mustHold "3.replay" (replayOk #[gBowLkiResolved])

#guard
  -- 3b. *Balin, Loremaster* LKI: `p0` has `.enduringStory`, Balin has lifelink, Balin triggers
  --     and leaves the battlefield BEFORE the trigger resolves -> accepting `.mayDiscardHandBalin`
  --     discards 2 cards, draws 2 cards, deals 2 damage to `p1` from Balin's LKI, and gains 2 life!
  let balinBase : CardDef :=
    fromOracle [
      "Balin, Loremaster",
      "{3}{R}{R}",
      "Legendary Creature — Dwarf Bard",
      "4/4",
      "Storied (If you control three or more artifacts, legendaries, and/or Sagas, you have an enduring story for the rest of the game.)",
      "Whenever Balin or another Dwarf you control enters, you may discard your hand. Draw X cards, where X is the number of cards discarded this way. If you have an enduring story, Balin deals X damage to each opponent."
    ]
  let balinLlDef : CardDef := {
    balinBase with
    keywords := KeywordAbility.add balinBase.keywords Keyword.lifelink
  }
  let gBalin0 :=
    (insertObject (insertObject (emptyHand miniAfterDraw p0) forest p0 (.hand p0)) forest p0 (.hand p0)).record
      (GameEvent.gainedDesignation miniAfterDraw.turnNumber p0 .enduringStory (cause := some testCause))
  let gBalin1 := addPermanent gBalin0 balinLlDef p0 p0
  let balinId := (gBalin1.permanentsOf p0).find? (·.name == "Balin, Loremaster") |>.get!.id
  let (gBalinGone, _) := gBalin1.move balinId (.graveyard p0) none (cause := some testCause)
  let gBalinPrompt :=
    (gBalinGone.change (.pushContinuationFrame
      { resolvingContext := some (some balinId, p0) })).applyTriggeredAbility
      p0 (.onThisOrAnotherSubtypeEntersDiscardHand "Dwarf") (some balinId)
  let gBalinDone := mustApply gBalinPrompt p0 .accept
  let balinOk :=
    (gBalinDone.player p0).hand.size == 2 &&
    (gBalinDone.player p1).life == 18 &&
    (gBalinDone.player p0).life == 22
  -- 3c. *Eye of Jace* LKI: with 7+ cards in `p0`'s graveyard and lifelink on *Eye of Jace*,
  --     both normal sacrifice AND pre-check departure deal 2 LKI damage to `p1` (+2 lifelink)
  --     and gain 2 life (`+4` total for `p0`):
  let eyeBase : CardDef :=
    fromOracle [
      "Eye of Jace",
      "{1}",
      "Artifact",
      "At the beginning of your upkeep, surveil 1. Then if there are seven or more cards in your graveyard, sacrifice this artifact, it deals 2 damage to each opponent, and you gain 2 life. (To surveil 1, look at the top card of your library. You may put it into your graveyard.)"
    ]
  let eyeLlDef : CardDef := {
    eyeBase with
    keywords := #[Keyword.lifelink]
  }
  let gEyeBase : Game := Id.run do
    let mut g := addPermanent (emptyHand miniAfterDraw p0) eyeLlDef p0 p0
    for _ in [0:7] do
      g := insertObject g forest p0 (.graveyard p0)
    return g
  let eyeId := (gEyeBase.permanentsOf p0).find? (·.name == "Eye of Jace") |>.get!.id
  let eyeCheckEff : Effect := {
    body := Instruction.ifThen
      (.cmp .ge (.count (.inZones (.graveyardOf .you) .anyObject)) (.const 7))
      (.seq #[Instruction.sacrifice .this, Instruction.dealDamageFixed (.players .opponents) 2, Instruction.gainLifeFixed 2])
  }
  let withEyeCtx (g : Game) : Game :=
    ((g.change (.pushContinuationFrame
      { resolvingContext := some (some eyeId, p0) })).applyAbilityEffect
      p0 eyeCheckEff #[] (some eyeId)).change .popContinuationFrame
  -- Case i: normal sacrifice during `.eyeOfJaceCheck`:
  let gEyeSac := withEyeCtx gEyeBase
  let eyeSacOk :=
    !(gEyeSac.permanentsOf p0).any (·.name == "Eye of Jace") &&
    (gEyeSac.player p1).life == 18 &&
    (gEyeSac.player p0).life == 24
  -- Case ii: *Eye of Jace* removed BEFORE `.eyeOfJaceCheck` runs (CR 101.3 / 608.2h):
  let (gEyeGone, _) := gEyeBase.move eyeId .exile none (cause := some testCause)
  let gEyeDeparted := withEyeCtx gEyeGone
  let eyeDepartedOk :=
    (gEyeDeparted.player p1).life == 18 &&
    (gEyeDeparted.player p0).life == 24
  mustHold "3b.balinLkiOk" balinOk &&
  mustHold "3.replay" (replayOk #[gBalinDone]) &&
  mustHold "3c.eyeOfJaceLkiOk" eyeSacOk &&
  mustHold "3.replay" (replayOk #[gEyeSac]) &&
  mustHold "3c.eyeOfJaceLkiOk" eyeDepartedOk &&
  mustHold "3.replay" (replayOk #[gEyeDeparted])

end Part5G29

end Phase26Item3EventAlignment

/-! ### Phase 26 Item 4: `recordRemoveCounters` routing (6 sites), CR 726.2–3 per-creature /
resolution-controller / idempotent monarch triggers, CR 805.3–7 2HG APNAP / shared-step /
combat triggers, layer-resolved battlefield `g.name`, and dead-scaffolding retirement -/
section Phase26Item4EventAlignment

private def mkThreePlayer26i4 (_seed : UInt64 := 0) : Game := miniThreePlayer

private def mkTwoHeadedGiant26i4 (seed : UInt64 := 2641) (startingSeat : Nat := 0) : Game :=
  let cfg : StartConfig := {
    seats := #[
      { name := "TeamA1", deck := testRedDeck, teammate := some ⟨1⟩ },
      { name := "TeamA2", deck := testGreenDeck, teammate := some ⟨0⟩ },
      { name := "TeamB1", deck := testRedDeck, teammate := some ⟨3⟩ },
      { name := "TeamB2", deck := testGreenDeck, teammate := some ⟨2⟩ }
    ]
    format := .constructed
    seed
    startingPlayer := some startingSeat
  }
  match Start.start cfg with
  | .ok g => (keepOpeningHands g 40).advanceStep
  | .error e => panic! e

-- 1. CR 118.3 / 120.3c / 122.1 / 606.4 / 611.2a / 800.4c:
--    Remaining 6 counter-removal sites routed through `Leaving.recordRemoveCounters`
--    immediately expire `.whileSourceHasCounter` effects and exile permanents whose
--    resulting controller has left the game.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let gBase3 := mkThreePlayer26i4 2642
  let pwDef : CardDef := {
    name := "Test Walker 26i4"
    types := #[.planeswalker]
    loyalty := some 2
  }
  -- Helper: create a permanent owned by `p2`, put onto the battlefield under `p1`'s
  -- control (`defaultController = some p1`, with `n` counters of `kind`), grant `p0`
  -- control of it via `.whileSourceHasCounter pid kind`, then have `p1` concede so
  -- `p0` only controls `pid` while it retains `kind` counters (CR 611.2a / 800.4c).
  let setupCounterControl (card : CardDef) (kind : CounterKind) (n : Nat) : Game × ObjectId :=
    let gIns := insertObject gBase3 card p2 (.hand p2)
    let vCard := (gIns.player p2).hand.back!
    let (gPut, pid) := gIns.putOntoBattlefield vCard p1 (cause := some testCause)
    let g1 :=
      if (gPut.object! pid).status.counterCount kind == n then gPut
      else gPut.recordPutCounters pid kind n (byPlayer := some p0) (cause := some testCause)
    let g2 := g1.createEffect
      (.layered (.objects #[pid]) (.control p0) (.whileSourceHasCounter pid kind))
      (cause := some testCause)
    let g3 := g2.concede p1
    (g3, pid)
  let exitedAndExpired (gBefore gAfter : Game) (pid : ObjectId) (kind : CounterKind) : Bool :=
    let slice := gAfter.events.extract gBefore.events.size gAfter.events.size
    let hasRemoved := slice.any fun e =>
      match e.change with
      | .rules (.permanent (.counters (.object eo) k (.removed m) _)) =>
        eo.id == some pid && k == kind && m > 0
      | _ => false
    let hasExpired := slice.any fun e =>
      match e.change with
      | .rules (.continuousEffect (.expired ..)) => true
      | _ => false
    let exiledBy800_4c := slice.any fun e =>
      match e.change, e.cause? with
      | .rules (.zone (.moved before _ .battlefield .exile ..)), some (.gameRule .playerLeftGame) =>
        before.id == some pid
      | _, _ => false
    hasRemoved && hasExpired && exiledBy800_4c &&
      (gAfter.findObject? pid).isNone &&
      (gAfter.followMovedToZone? pid (· == .exile)).isSome

  -- 1a & 1b. Both planeswalker loyalty-removal arms in `Damage.markDamageOn` (normal
  --          and `rep.shieldRemoved && unpreventable`):
  let (gPwNoSrc0, pwNoSrcId) := setupCounterControl pwDef .loyalty 2
  let gPwNoSrc1 := gPwNoSrc0.markDamageOn (gPwNoSrc0.object! pwNoSrcId) 2 ""
  let pwNoSrcOk := exitedAndExpired gPwNoSrc0 gPwNoSrc1 pwNoSrcId .loyalty

  let (gPwWithSrc0, pwWithSrcId) := setupCounterControl pwDef .loyalty 2
  let gPwWithSrc0' := gPwWithSrc0.recordPutCounters pwWithSrcId .shield 1 (byPlayer := some p0) (cause := some testCause)
  let gPwWithSrc1 := gPwWithSrc0'.markDamageOn (gPwWithSrc0'.object! pwWithSrcId) 2 "" (unpreventable := true)
  let pwWithSrcOk := exitedAndExpired gPwWithSrc0' gPwWithSrc1 pwWithSrcId .loyalty

  -- 1c. `ActivationCosts.payRemoveIndestructibleCounter`:
  let (gInd0, indId) := setupCounterControl bear .indestructible 1
  let gInd1 :=
    match gInd0.payRemoveIndestructibleCounter (gInd0.object! indId) (some indId) with
    | Except.ok g' => g'
    | Except.error _ => gInd0
  let indOk := exitedAndExpired gInd0 gInd1 indId .indestructible

  -- 1d. `ActivationCosts.payActivationExtraCosts` `removeStoryCounter`:
  let (gStory0, storyId) := setupCounterControl bear .story 1
  let storyAb : ActivatedAbility := {
    cost := CostSpec.ofItems #[.removeCounters (.exact 1) (some .story) .self]
    effect := {}
  }
  let gStory1 :=
    match gStory0.payActivationExtraCosts p0 storyId false false (ab := some storyAb) with
    | Except.ok g' => g'
    | Except.error _ => gStory0
  let storyOk := exitedAndExpired gStory0 gStory1 storyId .story

  -- 1e. `ActivationCosts.payActivationExtraCosts` `removePlusOnes > 0` (and `0` no-op):
  let (gPlus0, plusId) := setupCounterControl bear .plusOnePlusOne 2
  let plusAb : ActivatedAbility := { cost := CostSpec.ofItems #[.removeCounters .anyNumber (some .plusOnePlusOne) .self], effect := {} }
  let gPlusNoop :=
    match gPlus0.payActivationExtraCosts p0 plusId false false (ab := some plusAb) (removePlusOnes := 0) with
    | Except.ok g' => g'
    | Except.error _ => gPlus0
  let plusNoopOk :=
    !(gPlusNoop.events.extract gPlus0.events.size gPlusNoop.events.size).any (fun e =>
      match e.change with | .rules _ => true | _ => false) &&
    (gPlusNoop.object! plusId).isOnBattlefield &&
    (gPlusNoop.object! plusId).status.plusOnePlusOne == 2
  let gPlus1 :=
    match gPlus0.payActivationExtraCosts p0 plusId false false (ab := some plusAb) (removePlusOnes := 2) with
    | Except.ok g' => g'
    | Except.error _ => gPlus0
  let plusOk := plusNoopOk && exitedAndExpired gPlus0 gPlus1 plusId .plusOnePlusOne

  -- 1f. `Casting.payLoyaltyCost` (`k < 0`):
  let (gLoy0, loyId) := setupCounterControl pwDef .loyalty 2
  let gLoy1 := gLoy0.payLoyaltyCost p0 (gLoy0.object! loyId) (.minus 2) (forObject := some loyId)
  let loyOk := exitedAndExpired gLoy0 gLoy1 loyId .loyalty

  mustHold "1a.pwNoSrcOk" pwNoSrcOk &&
  mustHold "1b.pwWithSrcOk" pwWithSrcOk &&
  mustHold "1c.indOk" indOk &&
  mustHold "1d.storyOk" storyOk &&
  mustHold "1e.plusOk" plusOk &&
  mustHold "1f.loyOk" loyOk &&
  mustHold "1.replay"
    (replayOk #[gPwNoSrc1, gPwWithSrc1, gInd1, gStory1, gPlusNoop, gPlus1, gLoy1])

-- 2. CR 603.2c,e / 608.2h / 726.2–3 (Rulings 935, 940):
--    Per-creature monarch combat-damage triggers, resolution-time battlefield controller
--    with LKI fallback, and idempotent `.monarch` resolution when `heir` is already monarch.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let combatCause : EventCause := .turnBased (.dealCombatDamage false)
  let g3 := (mkThreePlayer26i4 2643).becomeMonarch p0
  let g3TwoBears := addPermanent (addPermanent g3 bear p1 p1) bear p1 p1
  let p1Bears := g3TwoBears.permanentsOf p1
  let b1 := p1Bears[0]!.id
  let b2 := p1Bears[1]!.id
  -- Both creatures controlled by `p1` deal combat damage to the monarch (`p0`) in one batch:
  let gHit := g3TwoBears.withBatch (some combatCause) fun g =>
    let g := g.record (GameEvent.damagedPlayer g.turnNumber
      (g.snapshotDamageSource (g.object! b1)) p0 2 true (cause := combatCause))
    g.record (GameEvent.damagedPlayer g.turnNumber
      (g.snapshotDamageSource (g.object! b2)) p0 2 true (cause := combatCause))
  let twoPerCreatureQueued :=
    gHit.waitingTriggers.size == 2 &&
    gHit.waitingTriggers[0]!.causeId == some b1 &&
    gHit.waitingTriggers[1]!.causeId == some b2 &&
    gHit.waitingTriggers.all (fun w => w.causeController == some p1)

  -- 2a. Idempotent resolution when `p1` still controls both creatures (CR 726.3):
  let gPrio := gHit.receivePriority p0
  let gStacked := mustApply gPrio p0 (.stackTriggers #[0, 1])
  let sIdemp := gStacked.events.size
  let gIdemp1 := gStacked.resolveTop
  let gIdemp2 := gIdemp1.resolveTop
  let becameEvents := (gIdemp2.events.extract sIdemp gIdemp2.events.size).filter fun e =>
    match e.change with
    | .rules (.player (.becameMonarch ..)) => true
    | _ => false
  let idempOk :=
    (gIdemp2.player p1).isMonarch &&
    becameEvents.size == 1

  -- 2b. Resolution-time controller change on top trigger (`b2` -> `p2`) + LKI fallback
  --     when `b1` leaves the battlefield before the bottom trigger resolves (Ruling 935):
  let gStolen := gStacked.createEffect (.layered (.objects #[b2]) (.control p2) .untilEndOfTurn)
  let (gStolenAndExiled, _) := gStolen.move b1 .exile none (cause := some testCause)
  let gResTop := gStolenAndExiled.resolveTop
  let topGaveP2Monarch := (gResTop.player p2).isMonarch && !(gResTop.player p1).isMonarch
  let gResBot := gResTop.resolveTop
  let botLkiGaveP1Monarch := (gResBot.player p1).isMonarch && !(gResBot.player p2).isMonarch

  mustHold "2.twoPerCreatureQueued" twoPerCreatureQueued &&
  mustHold "2a.idempOk" idempOk &&
  mustHold "2b.resolutionCtrlAndLkiOk" (topGaveP2Monarch && botLkiGaveP1Monarch) &&
  mustHold "2.replay" (replayOk #[gIdemp2, gResBot])

-- 3. CR 103.1a / 805.3 / 805.4 / 805.4a,b,d / 805.6–7:
--    2HG starting-team seat normalization, `apnapPlayers` active-team ordering,
--    shared-step trigger gating across teammates, and `firstOfTheirDrawStep` / `firstOfYourDrawStep`.
namespace Part5G32

-- 3a. `Start.startWithRng` normalizes `startingPlayer := some 1` to Team A's first seat `⟨0⟩`:
private def gStartNorm := mkTwoHeadedGiant26i4 2644 (startingSeat := 1)

-- 3c. Shared-step triggers fire for both teammates on the first/final seat and not twice:
private def upkeepWatcher (nm : String) : CardDef := {
  name := nm
  types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.mkTrigger .stepYourUpkeep { body := Instruction.gainLifeFixed 1 }]
}

private def mainWatcher (nm : String) : CardDef := {
  name := nm
  types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.mkTrigger .stepYourFirstMain { body := Instruction.gainLifeFixed 1 }]
}

private def combatWatcher (nm : String) : CardDef := {
  name := nm
  types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.mkTrigger .stepYourBeginCombat { body := Instruction.gainLifeFixed 1 }]
}

private def endWatcher (nm : String) : CardDef := {
  name := nm
  types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.mkTrigger .stepYourEndStep { body := Instruction.gainLifeFixed 1 }]
}

private def eachUpkeepWatcher : CardDef := {
  name := "Each Upkeep 26i4"
  types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.mkTrigger .stepEachUpkeep { body := Instruction.gainLifeFixed 1 }]
}

private def eachEndWatcher : CardDef := {
  name := "Each End 26i4"
  types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.mkTrigger .stepEachEndStep { body := Instruction.gainLifeFixed 1 }]
}

private def g2hg :=
  addPermanent (addPermanent (addPermanent (addPermanent
    (addPermanent (addPermanent (addPermanent (addPermanent
      (addPermanent (addPermanent gStartNorm
        (upkeepWatcher "Up0") ⟨0⟩ ⟨0⟩)
        (upkeepWatcher "Up1") ⟨1⟩ ⟨1⟩)
      (mainWatcher "Main0") ⟨0⟩ ⟨0⟩)
      (mainWatcher "Main1") ⟨1⟩ ⟨1⟩)
    (combatWatcher "Comb0") ⟨0⟩ ⟨0⟩)
    (combatWatcher "Comb1") ⟨1⟩ ⟨1⟩)
  (endWatcher "End0") ⟨0⟩ ⟨0⟩)
  (endWatcher "End1") ⟨1⟩ ⟨1⟩)
  eachUpkeepWatcher ⟨2⟩ ⟨2⟩)
  eachEndWatcher ⟨2⟩ ⟨2⟩

#guard
  let startNormOk := gStartNorm.startingPlayer == ⟨0⟩ && gStartNorm.activePlayer == ⟨0⟩
  -- 3b. `apnapPlayers` places all living members of the active team first in seat order:
  let gSeat1Active := gStartNorm.record (GameEvent.turnBegan gStartNorm.turnNumber ⟨1⟩ false)
  let gSeat3Active := gStartNorm.record (GameEvent.turnBegan (gStartNorm.turnNumber + 1) ⟨3⟩ false)
  let apnapOk :=
    gStartNorm.apnapPlayers == #[⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] &&
    gSeat1Active.apnapPlayers == #[⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] &&
    gSeat3Active.apnapPlayers == #[⟨2⟩, ⟨3⟩, ⟨0⟩, ⟨1⟩]
  -- Seat 0 (`isSharedTurnFirstSeat = true`, `isSharedTurnFinalSeat = false`):
  let gUp0 := (g2hg.change (.waitingTriggers #[])).record (GameEvent.stepped g2hg.turnNumber .upkeep ⟨0⟩)
  let gMain0 := (g2hg.change (.waitingTriggers #[])).record (GameEvent.stepped g2hg.turnNumber .precombatMain ⟨0⟩)
  let gComb0 := (g2hg.change (.waitingTriggers #[])).record (GameEvent.stepped g2hg.turnNumber .beginningOfCombat ⟨0⟩)
  let gEnd0 := (g2hg.change (.waitingTriggers #[])).record (GameEvent.stepped g2hg.turnNumber .end ⟨0⟩)
  let seat0StepsOk :=
    gUp0.waitingTriggers.size == 3 &&
    gMain0.waitingTriggers.size == 2 &&
    gComb0.waitingTriggers.size == 2 &&
    gEnd0.waitingTriggers.isEmpty
  mustHold "3a.startNormOk" startNormOk &&
  mustHold "3b.apnapOk" apnapOk &&
  mustHold "3c.sharedStepsOk" seat0StepsOk &&
  mustHold "3.replay" (replayOk #[gUp0]) &&
  mustHold "3.replay" (replayOk #[gMain0]) &&
  mustHold "3.replay" (replayOk #[gComb0])

#guard
  -- Seat 1 (`isSharedTurnFirstSeat = false`, `isSharedTurnFinalSeat = true`):
  let g2hgSeat1 := g2hg.startNextTurn
  let gUp1 := (g2hgSeat1.change (.waitingTriggers #[])).record (GameEvent.stepped g2hgSeat1.turnNumber .upkeep ⟨1⟩)
  let gMain1 := (g2hgSeat1.change (.waitingTriggers #[])).record (GameEvent.stepped g2hgSeat1.turnNumber .precombatMain ⟨1⟩)
  let gComb1 := (g2hgSeat1.change (.waitingTriggers #[])).record (GameEvent.stepped g2hgSeat1.turnNumber .beginningOfCombat ⟨1⟩)
  let gComb1Extra :=
    ((g2hgSeat1.change (.waitingTriggers #[])).record (GameEvent.phaseEnded g2hgSeat1.turnNumber .combat)).record
      (GameEvent.stepped g2hgSeat1.turnNumber .beginningOfCombat ⟨1⟩)
  let gEnd1 := (g2hgSeat1.change (.waitingTriggers #[])).record (GameEvent.stepped g2hgSeat1.turnNumber .end ⟨1⟩)
  let seat1StepsOk :=
    gUp1.waitingTriggers.isEmpty &&
    gMain1.waitingTriggers.isEmpty &&
    gComb1.waitingTriggers.isEmpty &&
    gComb1Extra.waitingTriggers.size == 2 &&
    gEnd1.waitingTriggers.size == 3
  -- 3d. `firstOfTheirDrawStep` is `true` for teammate `⟨1⟩`'s first draw during the shared draw step (CR 805.4b):
  let gDrawStep := gStartNorm.record (GameEvent.stepped gStartNorm.turnNumber .draw ⟨0⟩)
  let sDraw1 := gDrawStep.events.size
  let gDrawn1 := gDrawStep.draw ⟨1⟩ 1
  let firstDrawMarked :=
    (gDrawn1.events.extract sDraw1 gDrawn1.events.size).any fun e =>
      match e.change with
      | .rules (.zone (.moved _ _ (.library ⟨1⟩) (.hand ⟨1⟩) (.draw 1 true) (some ⟨1⟩) ..)) => true
      | _ => false
  mustHold "3c.sharedStepsOk" seat1StepsOk &&
  mustHold "3.replay" (replayOk #[gComb1Extra]) &&
  mustHold "3.replay" (replayOk #[gEnd1]) &&
  mustHold "3d.firstDrawMarked" firstDrawMarked &&
  mustHold "3.replay" (replayOk #[gDrawn1])

end Part5G32

-- 4. CR 301.5d / 506.5–6 / 508.3d / 603.2c / 613.1a,c:
--    Battle-excluded attack triggers, cross-controller `.equippedAttacksAlone`,
--    layer-resolved battlefield `g.name`, and 88-field `ContinuationFrame` witness.
namespace Part5G33

#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let g0 := mkThreePlayer26i4 2645
  let battleDef : CardDef := {
    name := "Test Battle 26i4"
    types := #[.battle]
    defense := some 4
  }
  let aloneWatcher : CardDef := {
    name := "Alone Watcher 26i4"
    types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .creatureYouControlAttacksPlayerAlone { body := Instruction.gainLifeFixed 1 }]
  }
  let twoWatcher : CardDef := {
    name := "Two Watcher 26i4"
    types := #[.enchantment]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .youAttackWithTwoOrMoreToPlayer { body := Instruction.gainLifeFixed 1 } (grouping := .perPlayerInBatch)]
  }
  let eqAloneDef : CardDef := {
    name := "Cross Equipment 26i4"
    types := #[.artifact]
    subtypes := #[.equipment]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .equippedAttacksAlone { body := Instruction.gainLifeFixed 1 }]
  }
  let gBattle0 :=
    addPermanent (addPermanent (addPermanent (addPermanent (addPermanent g0
      battleDef p1 p1) aloneWatcher p0 p0) twoWatcher p0 p0) bear p0 p0) bear p0 p0
  let battleId := (gBattle0.permanentsOf p1).find? (·.name == "Test Battle 26i4") |>.get!.id
  let p0Bears := (gBattle0.permanentsOf p0).filter (·.name == bear.name)
  let a1 := p0Bears[0]!.id
  let a2 := p0Bears[1]!.id
  -- 4a. Two creatures attacking a battle trigger neither `.creatureYouControlAttacksPlayerAlone`
  --     nor `.youAttackWithTwoOrMoreToPlayer` (CR 506.6 / 508.3d):
  let gAtkBattle :=
    ((gBattle0.change (.waitingTriggers #[])).record
      (GameEvent.attackersDeclared gBattle0.turnNumber p0 #[
        (gBattle0.snapshot (gBattle0.object! a1), .battle battleId),
        (gBattle0.snapshot (gBattle0.object! a2), .battle battleId)
      ]))
  let battleExcludedOk := gAtkBattle.waitingTriggers.isEmpty
  -- One creature attacking `p1` and one creature attacking `battleId` triggers
  -- `.creatureYouControlAttacksPlayerAlone` for `a1`, and not `.youAttackWithTwoOrMoreToPlayer`:
  let gAtkSplit :=
    ((gBattle0.change (.waitingTriggers #[])).record
      (GameEvent.attackersDeclared gBattle0.turnNumber p0 #[
        (gBattle0.snapshot (gBattle0.object! a1), .player p1),
        (gBattle0.snapshot (gBattle0.object! a2), .battle battleId)
      ]))
  let splitAloneOk :=
    gAtkSplit.waitingTriggers.size == 1 &&
    gAtkSplit.waitingTriggers[0]!.pattern == .creatureYouControlAttacksPlayerAlone &&
    gAtkSplit.waitingTriggers[0]!.causeId == some a1
  -- Two creatures attacking `p1` and two creatures attacking `p2` queue `.youAttackWithTwoOrMoreToPlayer`
  -- twice (once per attacked player, CR 508.3d / 603.2c):
  let gFourBears := addPermanent (addPermanent gBattle0 bear p0 p0) bear p0 p0
  let fourIds := ((gFourBears.permanentsOf p0).filter (·.name == bear.name)).map (·.id)
  let gAtkTwoPlayers :=
    ((gFourBears.change (.waitingTriggers #[])).record
      (GameEvent.attackersDeclared gFourBears.turnNumber p0 #[
        (gFourBears.snapshot (gFourBears.object! fourIds[0]!), .player p1),
        (gFourBears.snapshot (gFourBears.object! fourIds[1]!), .player p1),
        (gFourBears.snapshot (gFourBears.object! fourIds[2]!), .player p2),
        (gFourBears.snapshot (gFourBears.object! fourIds[3]!), .player p2)
      ]))
  let twoOrMoreCount :=
    (gAtkTwoPlayers.waitingTriggers.filter (·.pattern == .youAttackWithTwoOrMoreToPlayer)).size
  let twoPlayersOk := twoOrMoreCount == 2
  -- 4b. `.equippedAttacksAlone` fires for `p1`'s Equipment attached to `p0`'s sole attacker (CR 301.5d / 506.5):
  let gEq0 := addPermanent gBattle0 eqAloneDef p1 p1
  let eqId := (gEq0.permanentsOf p1).find? (·.name == "Cross Equipment 26i4") |>.get!.id
  let gEqAttached := gEq0.attachSourceTo (gEq0.object! eqId) (gEq0.object! a1)
  let gEqAlone :=
    ((gEqAttached.change (.waitingTriggers #[])).record
      (GameEvent.attackersDeclared gEqAttached.turnNumber p0 #[
        (gEqAttached.snapshot (gEqAttached.object! a1), .player p1)
      ]))
  let eqAloneOk :=
    gEqAlone.waitingTriggers.any (fun w =>
      w.pattern == .equippedAttacksAlone && w.controller == p1 && w.source.id == eqId)
  -- 4c. Layer-resolved `g.name` on battlefield permanents (CR 613.1a,c / 707.2):
  let copyCard : CardDef := { bear with name := "Copied Hero" }
  let gRenamed := gBattle0.createEffect (.layered (.objects #[a1]) (.copy copyCard) .untilEndOfTurn)
  let gExiledRenamed :=
    gRenamed.applyEffect p0 { targets := .creature, body := Instruction.exile (.target 0) } #[.permanent a1]
  let renamedLogOk := gExiledRenamed.log.any (· == "Copied Hero is exiled")
  mustHold "4a.battleAndTwoPlayersOk" battleExcludedOk &&
  mustHold "4.replay" (replayOk #[gAtkBattle]) &&
  mustHold "4a.battleAndTwoPlayersOk" splitAloneOk &&
  mustHold "4.replay" (replayOk #[gAtkSplit]) &&
  mustHold "4a.battleAndTwoPlayersOk" twoPlayersOk &&
  mustHold "4.replay" (replayOk #[gAtkTwoPlayers]) &&
  mustHold "4b.eqAloneOk" eqAloneOk &&
  mustHold "4.replay" (replayOk #[gEqAlone]) &&
  mustHold "4c.renamedLogOk" renamedLogOk &&
  mustHold "4.replay" (replayOk #[gExiledRenamed])

#guard
  -- 4d. Exhaustive `ContinuationFrame` witness (27 unified fields after Phase 12 dead-field retirement):
  let cf27 : ContinuationFrame := {
    pendingDrawAfterScry := none
    recentTokenIds := #[]
    pendingFreeCopies := none
    pendingMayCastFromExile := none
    postCastCleanup := none
    surveilReturnMvAtMost := none
    conniveSource := none
    thirstDiscardsLeft := 0
    thirstDiscardType := .artifact
    pendingDiscardsLeft := 0
    discardCountPerPlayer := 0
    discardBatch := none
    stagedAttackTokenBatches := #[]
    resolvingContext := none
    stashedCause := none
    resolvingSpell := none
    resolvingAbility := none
    resolvingModes := none
    resolvingDivision := #[]
    resolvingSkippedSlots := #[]
    afterRandom := .none
    resolutionFinish := none
    pendingResolvedEvent := none
    stepEnv := #[]
  }
  mustHold "4d.cf27Ok" (cf27 == {})

end Part5G33

end Phase26Item4EventAlignment

end Mtg.Engine.EventTests.Shard2

-- Merged from Part5c.lean
namespace Mtg.Engine.EventTests.Shard3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests


private def mkSixSeatThreeTeams26i1 (seed : UInt64 := 2611) : Game :=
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

/- ### Phase 27 Item 1: Non-replacement `inDepSpan` & `cleanupRemappedLeavingId`,
multi-departure `popOuter` accumulation, stack-ability `representedByCard` ownership,
`!g.stillInGame` CR 800.4 guards, and `ResolutionChoices` accept-cast `outerPendingReplacements` stashing -/
section Phase27Item1EventAlignment

-- 1. CR 104.3a / 610.3 / 704.3 / 734.1 / 800.4a:
--    Non-replacement `inDepSpan` preservation of CR 800.4a control-loss exiles, CR 610.3
--    linked-exile returns, post-departure SBAs, and `depReplacementPending` cost payments
--    across `reverseToProposalCheckpointCore?`, plus `cleanupRemappedLeavingId` continuous-effect
--    and prepared-copy cleanup and `applyKeptEvent` `.unattached` / `.designation` remapping.
namespace Part5G34

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def gBase := mkThreePlayer27i1 2712

private def rggSpellDef : CardDef := {
  name := "P27i1 RGG Spell"
  manaCost := ⟨#[.colored .red, .colored .green, .colored .green]⟩
  types := #[.instant]
  spellAbility := some { effect := { body := Instruction.drawFixed 1 } }
}

private def shockLandDef : CardDef := {
  name := "P27i1 Shock Land"
  types := #[.land]
  subtypes := #[.mountain, .forest]
  staticAbilities := #[.entersTappedUnlessPayLife 2]
}

private def treasureCardDef : CardDef := {
  name := "P27i1 Lotus Petal"
  types := #[.artifact]
  activatedAbilities := #[ActivatedAbility.manaTapSacrificeAnyColor]
  subFaces := #[{
    kind := .prepare
    name := "P27i1 Prepared Bolt"
    manaCost := ManaCost.empty
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 1 } }
  }]
}

private def equipDef : CardDef := {
  name := "P27i1 Sword"
  types := #[.artifact]
  subtypes := #[.equipment]
}

-- `p1` owns `jailer` (holding `p2`'s `shockLandDef` in linked exile), `p2` owns `stolenBear`
-- controlled by `p1` via a Layer-2 control effect, and `p0` controls `p1`-owned `treas` (which
-- also has `.whileSourceOnBattlefield`, `.untilSourceLeaves`, `.whileSourceHasCounter`, `.cantUntap`,
-- and a prepared copy in `.exile`):
private def g0 :=
  insertObject
    (insertObject
      (addPermanent
        (addPermanent
          (addPermanent
            (addPermanent gBase bear p1 p1)
            bear p2 p2)
          treasureCardDef p1 p0)
        equipDef p2 p2)
      shockLandDef p2 .exile)
    rggSpellDef p0 (.hand p0)

private def jailerId := (g0.battlefield.filter (fun o => o.name == bear.name && o.owner == p1))[0]!.id

private def stolenBearId := (g0.battlefield.filter (fun o => o.name == bear.name && o.owner == p2))[0]!.id

private def treasId := (g0.battlefield.filter (·.name == treasureCardDef.name))[0]!.id

private def spellId := (g0.player p0).hand.back!

private def shockExId := (g0.objects.filter (fun o => o.zone == .exile && o.name == shockLandDef.name))[0]!.id

-- Link `shockExId` to `jailerId` (`linkedExile := #[shockExId]`):
private def gLinked := g0.changeObject jailerId (.linkedExile #[shockExId])

-- Prepare `treasId` so it creates a prepared copy in `.exile`, put a `+1/+1` counter on `treasId`,
-- and attach continuous effects keyed to `treasId` plus `p1`'s Layer-2 control of `stolenBearId`:
private def gPrepared :=
  let g1 := gLinked.record (GameEvent.designation gLinked.turnNumber (gLinked.snapshot (gLinked.object! treasId)) .prepared true (cause := testCause))
  let g2 := g1.ensurePreparedCopy (g1.object! treasId)
  let g3 := g2.recordPutCounters treasId .plusOnePlusOne 1 (byPlayer := some p0) (cause := some testCause)
  let g4 := g3.createEffect (.layered (.objects #[stolenBearId]) (.control p1) .indefinite) (cause := some testCause)
  let g5 := g4.createEffect (.layered (.objects #[stolenBearId]) (.ptModify 1 1) (.whileSourceOnBattlefield treasId)) (cause := some testCause)
  let g6 := g5.createEffect (.layered (.objects #[stolenBearId]) (.ptModify 1 1) (.untilSourceLeaves treasId)) (cause := some testCause)
  let g7 := g6.createEffect (.layered (.objects #[stolenBearId]) (.ptModify 1 1) (.whileSourceHasCounter treasId .plusOnePlusOne)) (cause := some testCause)
  g7.createEffect (.gameRule (.cantUntap stolenBearId treasId) .indefinite) (cause := some testCause)

-- `p0` proposes `rggSpellDef` (entering non-replacement `.activateManaAbilities p0`),
-- sacrifices `treasId` for `{R}` (`treasId -> treasGyId`), and then `p1` concedes!
-- During `p1`'s departure:
--  * `jailerId` leaves the game and `shockLinkedId` returns to the battlefield under CR 610.3,
--    opening `.chooseReplacement p2` for `.entersUntappedPayLife 2`, where `p2` pays 2 life
--    (`depReplacementPending == true` `.costPayment .life p2`!).
private def gCast := mustApply gPrepared p0 (.cast spellId)

private def gAfterTreas := mustApply gCast p0 (.tapForMana treasId (.colored .red))

private def gConcedePaused := mustApply gAfterTreas p1 .concede

private def payLifeChoice : ReplacementId :=
  match gConcedePaused.pending with
  | .chooseReplacement _ choices =>
    choices.find? (·.kind == .entersUntappedPayLife 2) |>.get!
  | _ => default

private def gAfterConcede := mustApply gConcedePaused p2 (.chooseReplacement payLifeChoice)

-- Now `gAfterConcede.pending == .activateManaAbilities p0`; `p0` attempts `.pay` with only `{R}`,
-- reversing the proposal via `reverseToProposalCheckpointCore?`:
private def gRev := mustApply gAfterConcede p0 .pay

#guard
  let shockChoicePaused :=
    match gConcedePaused.pending with
    | .chooseReplacement chooser choices =>
      chooser == p2 && choices.any (·.kind == .entersUntappedPayLife 2)
    | _ => false
  let shockBf := (gRev.permanentsOf p2).find? (·.name == shockLandDef.name)
  mustHold "1a.nonRepDepSpanAndCleanupOk" shockChoicePaused &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" (gAfterConcede.pending == .activateManaAbilities p0) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" gRev.proposalCheckpoints.isEmpty &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" gRev.proposedSpell.isNone &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" (gRev.pending == .none) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" ((gRev.player p1).leftTheGame) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" (-- `p2`'s shock land returned untapped and `p2`'s 2-life payment was preserved across reversal:
    shockBf.any (fun o => !o.status.tapped))

#guard
  let equipId := (g0.battlefield.filter (·.name == equipDef.name))[0]!.id
  let prepCopyId := (gPrepared.preparedCopyOf? treasId).get!.id
  -- Also verify `applyKeptEvent` remaps `.unattached` when a permanent `equipId`
  -- became unattached during a kept departure:
  let gAttach0 :=
    gPrepared.attachSourceTo (gPrepared.object! equipId) (gPrepared.object! jailerId) (cause := some testCause)
  let gAttachCast := mustApply gAttach0 p0 (.cast spellId)
  let gAttachConcedeP := mustApply gAttachCast p1 .concede
  let gAttachConcede :=
    match gAttachConcedeP.pending with
    | .chooseReplacement q cs => mustApply gAttachConcedeP q (.chooseReplacement cs[0]!)
    | _ => gAttachConcedeP
  let gAttachRev := mustApply gAttachConcede p0 .pay
  let unattachAndDesigOk :=
    (gAttachRev.object! equipId).attachedTo.isNone
  mustHold "1a.nonRepDepSpanAndCleanupOk" ((gRev.player p2).life == 18) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" (-- `treasId` (moved during the reversed proposal and owned by departing `p1`) and its prepared copy
    -- and `treasId`-scoped continuous effects were all cleaned up by `cleanupRemappedLeavingId`:
    (gRev.findObject? treasId).isNone) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" ((gRev.findObject? prepCopyId).isNone) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" (!gRev.activeEffects.any (fun (_, eff) =>
      eff.duration == .whileSourceOnBattlefield treasId ||
      eff.duration == .untilSourceLeaves treasId ||
      eff.duration == .whileSourceHasCounter treasId .plusOnePlusOne ||
      (match eff with
       | .gameRule (.cantUntap _ s) _ => s == treasId
       | .permission _ (.playFromExile _ perm) _ => perm.prepareSource == some treasId
       | _ => false))) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" ((gRev.player p0).manaPool.total == 0) &&
  mustHold "1a.nonRepDepSpanAndCleanupOk" ((gRev.player p0).hand.contains spellId) &&
  mustHold "1.replay" (replayOk #[gConcedePaused]) &&
  mustHold "1.replay" (replayOk #[gAfterConcede]) &&
  mustHold "1.replay" (replayOk #[gRev]) &&
  mustHold "1b.unattachAndDesigOk" unattachAndDesigOk &&
  mustHold "1.replay" (replayOk #[gAttachConcede]) &&
  mustHold "1.replay" (replayOk #[gAttachRev])

end Part5G34

-- 2. CR 108.3 / 113.8 / 601.2 / 800.4a / 810.8a:
--    Multi-departure `concedePlayersLoop` / `leavePlayersWhoLost` `popOuter` accumulation,
--    and stack-ability `!representedByCard` non-owner survival on owner departure.
namespace Part5G35

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

-- 2a. `leavePlayersWhoLost` with two departing players (`p1` and `p2`) where `p1`'s departure
--     populates `saved?` (`po = false`) and `p2`'s departure sets `po = true` (after pushing
--     an outer continuation): `popOuter := popOuter || po` preserves `popOuter == true`!
private def gBase := mkThreePlayer27i1 2713

-- 2c. When `redirectPendingAfterLeave` preserves a surviving player's prompt in `curPending`
--     (e.g. `.payWard p0 ...`) while `wasAbortedProposal == true` and `postCastCleanup` has 2+
--     exiled cards (`.cascadeBottom`), `orderBottomInCleanup` orders the cards directly via
--     `moveIdsInOrder` instead of opening `.resolveRandom (.orderInto ...)`, preserving `.payWard`:
private def gCasc0 :=
  insertObject
    (insertObject
      (insertObject
        (insertObject (gBase.change (.pushContinuationFrame {})) bear p0 .exile)
        bear p0 .exile)
      hero p0 .stack (some p0))
    bear p1 (.hand p1)

-- 2d. When an aborted proposal (`wasAbortedProposal == true`, including from `.chooseReplacement`)
--     activates `pendingMayCastFromExile`, `.pending (.resolutionChoice ...)` is restored via
--     `savedPreLeavePending?` AFTER `runEndControlExileLoop` so control-loss exiles remain inside
--     `inDepSpan`:
private def nonLandSpellDef : CardDef := {
  name := "P27i1 Exiled Bolt"
  manaCost := ⟨#[.colored .red]⟩
  types := #[.instant]
  spellAbility := some { effect := { body := Instruction.gainLifeFixed 1 } }
}

private def gMayEx0 :=
  insertObject
    (addPermanent gCasc0 bear p2 p1)
    nonLandSpellDef p0 .exile

private def p2PermId := (gMayEx0.permanentsOf p1).find? (fun o => o.name == bear.name && o.owner == p2) |>.get!.id

#guard
  let pingArtDef : CardDef := {
    name := "P27i1 Ping Relic"
    types := #[.artifact]
    activatedAbilities := #[{
      cost := CostSpec.ofItems #[.mana (ManaCost.ofGeneric 2)]
      effect := { body := Instruction.gainLifeFixed 2 }
    }]
  }
  let gLost0 :=
    ((gBase.change (.pushContinuationFrame {})).record
      (GameEvent.playerLost gBase.turnNumber p1 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))).record
      (GameEvent.playerLost gBase.turnNumber p2 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))
  let gLostWithOuter :=
    (gLost0.change (.pushTask (.interp { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }))).change
      (.pending (.scry p0 1))
  let gAfterBothLeft := gLostWithOuter.leavePlayersWhoLost
  let multiLeavePopOuterOk :=
    (gAfterBothLeft.player p1).leftTheGame &&
    (gAfterBothLeft.player p2).leftTheGame &&
    gAfterBothLeft.pending == .scry p0 1 &&
    gAfterBothLeft.tasks == #[.interp { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }]
  -- 2b. Stack ability (`!representedByCard o`) controlled by `p0` from a `p1`-owned permanent
  --     survives when `p1` leaves the game (both when already on `.stack` and when proposed in
  --     `g.proposedSpell` with `prop.kind == .activatedAbility`):
  let gAb0 := addPermanent (gBase.addMana p0 .colorless 2) pingArtDef p1 p0
  let relicId := (gAb0.permanentsOf p0).find? (·.name == pingArtDef.name) |>.get!.id
  let gActivated := mustApply (mustApply gAb0 p0 (.activate relicId 0)) p0 .pay
  let stackAbId := gActivated.stack.back!.objectId
  let gOwnerConceded := mustApply gActivated p1 .concede
  let gAbResolved := mustApply (mustApply gOwnerConceded p0 .pass) p2 .pass
  -- Also test `isProposalAbortedByLeave` when `p0` is proposing the activation of `p1`-owned `relicId2`:
  let gAb2 := addPermanent gBase pingArtDef p1 p0
  let relicId2 := (gAb2.permanentsOf p0).find? (·.name == pingArtDef.name) |>.get!.id
  let gPropAb := mustApply gAb2 p0 (.activate relicId2 0)
  let gPropAfterP2Leaves := mustApply gPropAb p2 .concede
  let gPropAfterP1Leaves := mustApply gPropAb p1 .concede
  let gPropAfterP0Leaves := mustApply gPropAb p0 .concede
  let abNotAbortedByOwnerLeave :=
    gPropAb.proposedSpell.isSome &&
    gPropAfterP2Leaves.proposedSpell.isSome &&
    gPropAfterP1Leaves.proposedSpell.isNone &&
    gPropAfterP0Leaves.proposedSpell.isNone
  let stackAbSurvivesOk :=
    (gActivated.object! stackAbId).owner == p1 &&
    (gActivated.object! stackAbId).controller == some p0 &&
    (gActivated.object! stackAbId).abilityEffect.isSome &&
    gOwnerConceded.stack.any (·.objectId == stackAbId) &&
    (gAbResolved.player p0).life == 22 &&
    abNotAbortedByOwnerLeave
  mustHold "2a.multiLeavePopOuterOk" multiLeavePopOuterOk &&
  mustHold "2.replay" (replayOk #[gAfterBothLeft]) &&
  mustHold "2b.stackAbSurvivesOk" stackAbSurvivesOk &&
  mustHold "2.replay" (replayOk #[gActivated]) &&
  mustHold "2.replay" (replayOk #[gOwnerConceded]) &&
  mustHold "2.replay" (replayOk #[gAbResolved]) &&
  mustHold "2.replay" (replayOk #[gPropAb]) &&
  mustHold "2.replay" (replayOk #[gPropAfterP1Leaves]) &&
  mustHold "2.replay" (replayOk #[gPropAfterP0Leaves])

#guard
  let cascExIds := (gCasc0.objects.filter (fun o => o.zone == .exile && o.owner == p0)).map (·.id)
  let cCard0 := cascExIds[0]!
  let cCard1 := cascExIds[1]!
  let wardSpellId := (gCasc0.objects.filter (fun o => o.zone == .stack && o.owner == p0))[0]!.id
  let p1HandSpellId := (gCasc0.player p1).hand.back!
  let propP1 : ProposedSpell := {
    caster := p1
    cost := default
    spellId := p1HandSpellId
    original := gCasc0.object! p1HandSpellId
  }
  let gCascWard :=
    ((gCasc0.putStackEntry p0 wardSpellId).changes #[
      .pending (.payWard p0 wardSpellId default),
      .proposedSpell (some propP1),
      .postCastCleanup (some (.cascadeBottom p0 cCard0 #[cCard1]))
    ])
  let gAfterCascLeave := gCascWard.playerLeavesGame p1
  let keepArmAndBottomOrderPreservedOk :=
    gAfterCascLeave.pending == .payWard p0 wardSpellId default &&
    gAfterCascLeave.postCastCleanup.isNone &&
    (gAfterCascLeave.followMovedToZone? cCard0 (· == .library p0)).isSome &&
    (gAfterCascLeave.followMovedToZone? cCard1 (· == .library p0)).isSome
  let exBoltId := (gMayEx0.objects.filter (fun o => o.zone == .exile && o.name == nonLandSpellDef.name))[0]!.id
  let gMayEx1 :=
    gMayEx0.changes #[
      .pending (.chooseReplacement p1 #[]),
      .proposedSpell (some propP1),
      .pendingMayCastFromExile (some (p0, #[exBoltId], 1))
    ]
  let gAfterMayExLeave := gMayEx1.playerLeavesGame p1
  let expectedFra := Pending.resolutionChoice p0 (.castDuringResolution (.exileCasts #[exBoltId] 1))
  let exileIdx? := gAfterMayExLeave.events.findIdx? (fun ev =>
    match ev with
    | .rules _ (.zone (.moved _ _ .battlefield .exile ..)) _ _ => true
    | _ => false)
  let fraPendingIdx? := gAfterMayExLeave.events.findIdx? (fun ev =>
    ev == .engine gAfterMayExLeave.turnNumber (.pending expectedFra) none)
  let mayCastFromExileDepSpanOk :=
    gAfterMayExLeave.pending == expectedFra &&
    gAfterMayExLeave.pendingMayCastFromExile.isNone &&
    (gAfterMayExLeave.followMovedToZone? p2PermId (· == .exile)).isSome &&
    match exileIdx?, fraPendingIdx? with
    | some eIdx, some pIdx => eIdx < pIdx
    | _, _ => false
  mustHold "2c.keepArmAndBottomOrderPreservedOk" keepArmAndBottomOrderPreservedOk &&
  mustHold "2.replay" (replayOk #[gAfterCascLeave]) &&
  mustHold "2d.mayCastFromExileDepSpanOk" mayCastFromExileDepSpanOk &&
  mustHold "2.replay" (replayOk #[gAfterMayExLeave])

#guard
  -- 2e. When `redirectPendingAfterLeave` hands off a prompt to the next player
  --     (e.g. `.discardChain #[p2]` on `p1` -> `.discardChain #[]` on `p2`), it returns the
  --     next `Pending` without journaling `.pending` inside `playerLeavesGameCore`'s batch, so
  --     control-loss exiles still precede `restoreSavedPostLeave`'s `.pending` event:
  let gDiscHandoffBase := insertObject gMayEx0 bear p2 (.hand p2)
  let mkDiscSpec (who : PlayerId) (rest : Array PlayerId) : ObjectChoiceSpec := {
    candidates := gDiscHandoffBase.discardableHandIds who
    prompt := "discard a card"
    policy := .range 1 1 false
    defaultPick := .last 1
    action := .discardChain rest
    acceptDiscardAlias := true
  }
  let gDiscHandoff0 :=
    gDiscHandoffBase.change (.pending (.resolutionChoice p1 (.chooseObjects (mkDiscSpec p1 #[p2]))))
  let gAfterDiscHandoffLeave := gDiscHandoff0.playerLeavesGame p1
  let expectedDisc := Pending.resolutionChoice p2 (.chooseObjects (mkDiscSpec p2 #[]))
  let discExileIdx? := gAfterDiscHandoffLeave.events.findIdx? (fun ev =>
    match ev with
    | .rules _ (.zone (.moved _ _ .battlefield .exile ..)) _ _ => true
    | _ => false)
  let discPendingIdx? := gAfterDiscHandoffLeave.events.findIdx? (fun ev =>
    ev == .engine gAfterDiscHandoffLeave.turnNumber (.pending expectedDisc) none)
  let discardHandoffDepSpanOk :=
    gAfterDiscHandoffLeave.pending == expectedDisc &&
    (gAfterDiscHandoffLeave.followMovedToZone? p2PermId (· == .exile)).isSome &&
    match discExileIdx?, discPendingIdx? with
    | some eIdx, some pIdx => eIdx < pIdx
    | _, _ => false
  mustHold "2e.discardHandoffDepSpanOk" discardHandoffDepSpanOk &&
  mustHold "2.replay" (replayOk #[gAfterDiscHandoffLeave])

end Part5G35

-- 3. CR 608.2g / 701.22 / 701.23 / 701.25 / 800.4a,c–d:
--    `beginLibrarySearch` / `beginScry` / `beginSurveil` & `!g.stillInGame` guards on a player
--    with `leftTheGame == true` (even if `lost == false`), plus `ResolutionChoices.answerResolutionChoice`
--    stashing `pendingReplacement` onto `outerPendingReplacements` across accept-cast branches.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let gBase := mkThreePlayer27i1 2714
  -- Record `.leftGame p1` directly so `(g.player p1).leftTheGame == true` while `lost == false`:
  let gLeftOnly :=
    gBase.record (GameEvent.playerLeftGame gBase.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))
  let stillInGameCheck :=
    !gLeftOnly.stillInGame p1 &&
    !gLeftOnly.livingPlayers.any (·.id == p1)
  -- `beginLibrarySearch`, `beginScry`, `beginSurveil`, `offerMaySearchBasics`, `createToken`,
  -- `createOneToken`, `makeFrc` (`.gingerbrute` when monarch), and `resolveDelayedTrigger`
  -- (`.endStepReturn` / `.endStepGraveReturn`) all no-op for `p1`:
  let sIdx := gLeftOnly.events.size
  let gSearch := gLeftOnly.beginLibrarySearch p1 isBasicLandCard "a basic land card" .hand 1
  let gScry := gLeftOnly.beginScry p1 2
  let gSurveil := gLeftOnly.beginSurveil p1 2
  let gOffer := gLeftOnly.offerMaySearchBasics p1 1
  let (gTokObjs, tokObj) := gLeftOnly.createToken p1 bear (count := 2)
  let (gOneTok, oneTokObj) := gLeftOnly.createOneToken p1 bear
  let gMonarchLeft :=
    (gBase.becomeMonarch p1).record
      (GameEvent.playerLeftGame gBase.turnNumber p1 (cause := some (.gameRule .playerLeftGame)))
  let gMakeFrc :=
    gMonarchLeft.applyAbilityEffect p1
      { body := Instruction.ifThen (.playerPred .you .isMonarch) (Instruction.createTokensFixed .gingerbrute 1) } #[] none
  let gExBear := insertObject gLeftOnly bear p1 .exile
  let exBearId := gExBear.objects.back!.id
  let gGyBear := insertObject gExBear bear p1 (.graveyard p1)
  let gyBearId := (gGyBear.player p1).graveyard.back!
  let gEndRet := gGyBear.resolveDelayedTrigger p1 (.endStepReturn exBearId) testCause none none #[]
  let gEndGyRet := gEndRet.resolveDelayedTrigger p1 (.endStepGraveReturn gyBearId p1) testCause none none #[]
  let guardsOk :=
    stillInGameCheck &&
    gSearch.events.size == sIdx && gSearch.pending == .none &&
    gScry.log == gLeftOnly.log && gScry.continuations.isEmpty && gScry.pending == .none &&
    gSurveil.log == gLeftOnly.log && gSurveil.continuations.isEmpty && gSurveil.pending == .none &&
    gOffer.events.size == sIdx && gOffer.pending == .none &&
    tokObj.id == noSourceSentinelId && gTokObjs.battlefield.size == gLeftOnly.battlefield.size &&
    oneTokObj.id == noSourceSentinelId && gOneTok.battlefield.size == gLeftOnly.battlefield.size &&
    gMakeFrc.battlefield.size == gMonarchLeft.battlefield.size &&
    (gEndGyRet.object! exBearId).zone == .exile &&
    (gEndGyRet.object! gyBearId).zone == .graveyard p1

  -- `ResolutionChoices.answerResolutionChoice` preserves outer tasks under the proposal scope
  -- across all `castDuringResolution` cleanup/filter modes:
  let rSpellDef : CardDef := {
    name := "P27i1 Red Inst"
    manaCost := ⟨#[.colored .red]⟩
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 1 }, additionalCosts := #[AdditionalCostSpec.mandatory CostSpec.sacrificeCreature] }
  }
  let stashedTask : TaskFrame := .interp { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }
  let gStash0 :=
    ((insertObject (insertObject (insertObject (addPermanent gBase bear p0 p0) rSpellDef p0 .exile) rSpellDef p0 (.hand p0))
      rSpellDef p0 (.graveyard p0)).change (.pushContinuationFrame {})).change
      (.pushTask stashedTask)
  let exId := (gStash0.objects.filter (fun o => o.zone == .exile && o.name == rSpellDef.name))[0]!.id
  let handId := (gStash0.player p0).hand.back!
  let gyId := (gStash0.player p0).graveyard.back!
  let checkStashed (fc : ResolutionChoice) (act : Action) : Bool :=
    let gAsk := gStash0.change (.pending (.resolutionChoice p0 fc))
    let gAcc := mustApply gAsk p0 act
    gAcc.tasks[0]? == some stashedTask &&
      gAcc.tasks.back?.any TaskFrame.isProposalScope &&
      Game.replayEvents gAcc.events == gAcc
  let stashOk :=
    checkStashed (.castDuringResolution {
      eligible := #[exId], withoutPaying := true, acceptSingle := true,
      cleanup := .bottomExiledRandom p0 #[exId] }) .accept &&
    checkStashed (.castDuringResolution {
      eligible := #[exId], withoutPaying := true, acceptSingle := true,
      cleanup := .bottomExiledRandom p1 #[] }) .accept &&
    checkStashed (.castDuringResolution {
      eligible := #[exId], withoutPaying := true, acceptSingle := true,
      cleanup := .ceaseCopy }) .accept &&
    checkStashed (.castDuringResolution {
      eligible := #[handId], withoutPaying := true,
      filter := .fromHandInstantOrSorcery p0 }) (.choosePermanents #[handId]) &&
    checkStashed (.castDuringResolution (.exileCasts #[exId] 1)) (.choosePermanents #[exId]) &&
    checkStashed (.castDuringResolution {
      eligible := #[gyId], withoutPaying := false, exileInstantSorceryInstead := true,
      filter := .fromGraveyardArtifactInstantOrSorcery }) (.choosePermanents #[gyId])

  mustHold "3a.guardsOk" guardsOk &&
  mustHold "3b.stashOk" stashOk &&
  mustHold "3.replay" (replayOk #[gLeftOnly, gEndGyRet])

end Phase27Item1EventAlignment

/-! ### Phase 27 Item 2: Slot-0 optional target entry, final-optional-slot `Action.decline`
(`GameEvent.targeted` & `prevDone`), modal triggered-ability optional modes & Layer-3 /
`eachOpponent` / `dividedDamage` helpers, CR 115.7d relational-group retargeting exemptions,
`canPayAnnouncedAdditional` `flashback` forwarding, and `enterProposalWindow` non-mana activation -/
section Phase27Item2EventAlignment

-- 1. CR 115.1c–d / 601.2c / 603.2 / 700.2d / 702.21a:
--    Slot-0 optional entry in `beginResolutionCastTargets` & `afterAdditionalCostAnnounced`,
--    and `Action.decline` on final optional slot(s) recording `GameEvent.targeted` (`targetsAnnounced`)
--    and firing deferred `.ward` / `.becomesTarget` / `.youTargetSomething` triggers (`prevDone == false`).
namespace Part5G37

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def optArtMode : Effect := {
  targets := TargetSpec.artifact.asUpTo 1
  body := Instruction.destroy (.target 0)
}

private def reqCreatureMode : Effect := {
  targets := .creature
  body := Instruction.putPlusOne (.target 0) 1
}

private def twoModeSpellDef : CardDef := {
  name := "P27i2 Two Mode Spell"
  manaCost := ManaCost.empty
  types := #[.sorcery]
  keywords := #[.teamwork 2]
  spellAbility := some { effect := {
    body := .chooseModes {
      altCountIf? := some (.castPred (.teamworkPaid .this), .const 2, .const 2)
      modes := #[optArtMode, reqCreatureMode]
    }
  } }
}

private def wardBearDef : CardDef := {
  bear with
  name := "P27i2 Ward Bear"
  keywords := #[.ward (CostSpec.ofGeneric 1)]
  triggeredAbilities := #[TriggeredAbility.mkTrigger .thisBecomesTargetByOpponent { body := Instruction.gainLifeFixed 1 }]
}

private def youTargetWatcherDef : CardDef := {
  name := "P27i2 Target Watcher"
  types := #[.enchantment]
  triggeredAbilities := #[TriggeredAbility.watchYouTargetDrawOnce]
}

private def g0 :=
  insertObject
    (addPermanent
      (addPermanent (emptyHand miniAfterDraw p0) wardBearDef p1 p1)
      youTargetWatcherDef p0 p0)
    twoModeSpellDef p0 (.hand p0)

private def wardBearId := (g0.permanentsOf p1).find? (·.name == wardBearDef.name) |>.get!.id

-- 1a. `afterAdditionalCostAnnounced` (`teamwork` choose-both with 0 artifacts on battlefield):
--     slot 0 (`optArtMode`) is optional with 0 legal targets while slot 1 (`reqCreatureMode`) has
--     `wardBearId`, so entering with both modes enters `.chooseTargets p0` instead of reversing!
private def gWithHelper := addPermanent g0 bear p0 p0

private def helperId := (gWithHelper.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

#guard
  let spellId := (g0.player p0).hand.back!
  let gCastBoth := mustApply (mustApply (mustApply gWithHelper p0 (.cast spellId)) p0 (.chooseMode 0)) p0 (.announceTeamwork true)
  let gAfterTeamwork := mustApply gCastBoth p0 (.choosePermanents #[helperId])
  -- Slot 0 has 0 legal targets (no artifacts on battlefield), yet `gAfterTeamwork.pending == .chooseTargets p0`;
  -- `p0` declines optional slot 0, then targets `wardBearId` for mandatory slot 1!
  let gDeclSlot0 := mustApply gAfterTeamwork p0 .decline
  let gDoneBoth := mustApply gDeclSlot0 p0 (.target (.permanent wardBearId))
  let slot0EntryOk :=
    gAfterTeamwork.pending == .chooseTargets p0 &&
    gDeclSlot0.pending == .chooseTargets p0 &&
    gDoneBoth.stack.size >= 1
  mustHold "1a.slot0EntryOk" slot0EntryOk &&
  mustHold "1.replay" (replayOk #[gDoneBoth])

#guard
  -- 1b. Declining the FINAL optional slot records `GameEvent.targeted` with `targetsAnnounced == true`
  --     and fires `.ward`, `.becomesTarget`, and `.youTargetSomething` for the target chosen in slot 0!
  let reqFirstOptSecondDef : CardDef := {
    name := "P27i2 Req Then Opt"
    manaCost := ManaCost.empty
    types := #[.sorcery]
    keywords := #[.teamwork 2]
    spellAbility := some { effect := {
      body := .chooseModes {
        altCountIf? := some (.castPred (.teamworkPaid .this), .const 2, .const 2)
        modes := #[reqCreatureMode, optArtMode]
      }
    } }
  }
  let g1 := insertObject gWithHelper reqFirstOptSecondDef p0 (.hand p0)
  let reqOptId := (g1.player p0).hand.back!
  let gCastRO := mustApply (mustApply (mustApply g1 p0 (.cast reqOptId)) p0 (.chooseMode 0)) p0 (.announceTeamwork true)
  let gAfterTeamRO := mustApply gCastRO p0 (.choosePermanents #[helperId])
  -- Slot 0: choose `wardBearId` (mandatory); Slot 1 (`optArtMode`) is still unchosen, so triggers wait:
  let gSlot0Chosen := mustApply gAfterTeamRO p0 (.target (.permanent wardBearId))
  let sBeforeDecl := gSlot0Chosen.events.size
  -- Slot 1: decline the final optional slot!
  let gFinalDecl := mustApply gSlot0Chosen p0 .decline
  let targetedRecorded :=
    (gFinalDecl.events.extract sBeforeDecl gFinalDecl.events.size).any fun e =>
      match e.change with
      | .rules (.cast (.targeted _ tgts _ skipped)) =>
        tgts == #[Target.permanent wardBearId] && skipped == #[1]
      | _ => false
  -- Both `.ward`, `.becomesTarget`, and `.youTargetSomething` fired (putting triggers on stack / waiting):
  let finalDeclTriggersOk :=
    targetedRecorded &&
    (gFinalDecl.stack.size + gFinalDecl.waitingTriggers.size >= 3)
  -- Also verify `beginResolutionCastTargets` allows entering `.chooseTargets` when slot 0 is optional
  -- and has 0 legal targets:
  let gExTwo := (insertObject gWithHelper { twoModeSpellDef with keywords := #[], spellAbility := some { effect := { body := .chooseModes { modes := #[optArtMode, reqCreatureMode] } } }} p0 .exile).change (.pushContinuationFrame {})
  let exTwoId := gExTwo.objects.back!.id
  let gAskCasc := gExTwo.change (.pending (.resolutionChoice p0 (.castDuringResolution {
    eligible := #[exTwoId], withoutPaying := true, acceptSingle := true,
    cleanup := .bottomExiledRandom p0 #[] })))
  let gResCast := mustApply (mustApply gAskCasc p0 .accept) p0 (.chooseMode 0)
  let gResDecl := mustApply gResCast p0 .decline
  let resCastZeroOk :=
    gResCast.pending == .chooseTargets p0 &&
    gResDecl.stack.size == 1 &&
    gResDecl.stack[0]!.targetsAnnounced
  mustHold "1b.finalDeclTriggersOk" finalDeclTriggersOk &&
  mustHold "1.replay" (replayOk #[gFinalDecl]) &&
  mustHold "1c.resCastZeroOk" resCastZeroOk &&
  mustHold "1.replay" (replayOk #[gResDecl])

end Part5G37

-- 2. CR 115.1c–d / 115.7d / 118.9a / 602.2b / 603.3c–d / 612 / 700.2 / 702.34a:
--    Modal triggered-ability optional mode `decline` & `Agent`, 2-player `eachOpponent` trigger
--    termination, `triggerModesOf` Layer-3 & `triggerModeChoosable` `eachOpponent` / `dividedDamage`,
--    CR 115.7d relational-group retargeting exemptions, `canPayAnnouncedAdditional` `flashback`
--    forwarding, and `enterProposalWindow` non-mana ability activation.
namespace Part5G38

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def artDef : CardDef := { name := "P27i2 Opp Artifact", types := #[.artifact] }

#guard
  -- 2a. 2-player non-modal `eachOpponent` optional trigger (`1` slot in `spec.slots`) terminates cleanly
  --     when `p0` declines slot 0 (marking `targetsAnnounced == true` instead of re-prompting!),
  --     and modal triggered ability with a single optional-target mode (`obj.triggeredAbility.isSome &&
  --     obj.abilityEffect.any (·.allowsZeroTargets)`) allows `.decline` and `Agent.choose`:
  let eachOppOptAb : TriggeredAbility := TriggeredAbility.mkTrigger .thisEnters {
    targets := (.forEachOpponentControlled (.hasType .artifact) (.upTo 1))
    body := Instruction.gainLifeFixed 1
  }
  let eachOppPermDef : CardDef := {
    bear with
    name := "P27i2 EachOpp Trigger"
    triggeredAbilities := #[eachOppOptAb]
  }
  let gEo0 := addPermanent miniAfterDraw artDef p1 p1
  let gEo1 := insertObject gEo0 eachOppPermDef p0 (.hand p0)
  let eoHandId := (gEo1.player p0).hand.back!
  let (gEoPut, eoPermId) := gEo1.putOntoBattlefield eoHandId p0 (cause := some testCause)
  let gEoTrig := (gEoPut.afterPermanentEnters (gEoPut.object! eoPermId)).receivePriority p0
  let gEoDecl := mustApply gEoTrig p0 .decline
  let eachOppDeclineTerminatesOk :=
    gEoTrig.pending == .chooseTargets p0 &&
    gEoDecl.pending == .none &&
    gEoDecl.stack.size == 1 &&
    gEoDecl.stack[0]!.targetsAnnounced &&
    gEoDecl.stack[0]!.targets.isEmpty
  -- Modal triggered ability with `modes` where mode 0 has `allowsZeroTargets == true`:
  let modalOptMode0 : Effect := {
    targets := (.ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .elf), .hasType .creature])) (.upTo 1))
    body := Instruction.putPlusOne (.target 0) 1
  }
  let modalUntargetedMode1 : Effect := {
    body := Instruction.gainLifeFixed 2
  }
  let modalTrigPermDef : CardDef := {
    bear with
    name := "P27i2 Modal Trigger"
    triggeredAbilities := #[
      TriggeredAbility.mkModal .thisEnters #[modalOptMode0, modalUntargetedMode1]
    ]
  }
  let gMt0 := insertObject miniAfterDraw modalTrigPermDef p0 (.hand p0)
  let mtHandId := (gMt0.player p0).hand.back!
  -- Layer-3 text change active as `mtPermId` enters (`Elf` -> `Bear`) is applied ONCE when
  -- `triggeredAbilities` extracts the ETB trigger, seen by `g.triggerModesOf` AND reflected
  -- in canonical `ToOracle` rendering (Phase 3 retires stale `noun : String`):
  let gMtL3 :=
    gMt0.createEffect
      (.layered (.creaturesControlledBy p0) (.text (.replaceCreatureType .elf .bear)) .indefinite)
      (cause := some testCause)
  let (gMtPut, mtPermId) := gMtL3.putOntoBattlefield mtHandId p0 (cause := some testCause)
  let gMtTrig := gMtPut.receivePriority p0
  let trigStackObj := gMtTrig.object! gMtTrig.stack[0]!.objectId
  let modesL3 := gMtTrig.triggerModesOf trigStackObj
  let triggerModesL3Ok :=
    modesL3[0]!.targetSpec ==
      .ofDomain (.object .battlefield (ObjectPred.andAll #[.hasSubtype (.literal .bear), .hasType .creature])) (.upTo 1) &&
    modesL3[0]!.targetSpec.noun == "up to one target Bear creature"
  -- Choose mode 1 (untargeted): `.triggerModes` marks `targetsAnnounced == true` immediately!
  let gMtMode1 := mustApply gMtTrig p0 (.chooseMode 1)
  let untargetedModeMarksAnnouncedOk :=
    gMtMode1.pending == .none && gMtMode1.stack[0]!.targetsAnnounced
  -- Choose mode 0 (`allowsZeroTargets := true`) when no other Bear is targeted -> `Agent.choose`
  -- or `Action.decline` declines cleanly!
  let gMtNoBearTrig := (gMtTrig.move mtPermId .exile none (cause := some testCause)).1
  let gMtMode0 := mustApply gMtNoBearTrig p0 (.chooseMode 0)
  let agentDeclinesModalOpt :=
    gMtMode0.pending == .chooseTargets p0 &&
    (match Agent.choose gMtMode0 p0 with | some .decline => true | _ => false)
  let gMtMode0Decl := mustApply gMtMode0 p0 .decline
  let modalOptDeclineOk :=
    agentDeclinesModalOpt &&
    gMtMode0Decl.pending == .none &&
    gMtMode0Decl.stack[0]!.targetsAnnounced
  mustHold "2a.eachOppDeclineTerminatesOk" eachOppDeclineTerminatesOk &&
  mustHold "2.replay" (replayOk #[gEoDecl]) &&
  mustHold "2a.triggerModesL3AndModalOptOk" triggerModesL3Ok &&
  mustHold "2a.triggerModesL3AndModalOptOk" untargetedModeMarksAnnouncedOk &&
  mustHold "2.replay" (replayOk #[gMtMode1]) &&
  mustHold "2a.triggerModesL3AndModalOptOk" modalOptDeclineOk &&
  mustHold "2.replay" (replayOk #[gMtMode0Decl])

#guard
  -- 2b. CR 115.7d relational-group retargeting exemption in `validTargetArrayForEntry`:
  --     if group 0 (`#[0, 1]` in `constraintPosGroups`) no longer shares a card type on the board,
  --     keeping slots 0 and 1 unchanged while changing slot 2 (`#[2]`) is STILL legal under
  --     `allowUnchangedIllegal := true`!
  let relSpec : TargetSpec := TargetSpec.twoNonlandsSharingType.append .creature
  let gRel0 := addPermanent (addPermanent (addPermanent (addPermanent miniAfterDraw bear p0 p0) artDef p0 p0) bear p1 p1) bear p1 p1
  let c0 := (gRel0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id
  let a0 := (gRel0.permanentsOf p0).find? (·.name == artDef.name) |>.get!.id
  let p1Bears := (gRel0.permanentsOf p1).filter (·.name == bear.name)
  let c1 := p1Bears[0]!.id
  let c2 := p1Bears[1]!.id
  let relEntry : StackEntry := {
    objectId := c0
    controller := p0
    targets := #[.permanent c0, .permanent a0, .permanent c1]
    targetsAnnounced := true
  }
  let candidateChangedSlot2 : Array Target := #[.permanent c0, .permanent a0, .permanent c2]
  -- `c0` (creature) and `a0` (artifact) do not currently share a card type, yet slots 0 and 1
  -- are unchanged while slot 2 changes from `c1` to `c2`:
  let relRetargetOk :=
    !gRel0.validTargetArrayForEntry relEntry (gRel0.object! c0) relSpec candidateChangedSlot2 (allowUnchangedIllegal := false) &&
    gRel0.validTargetArrayForEntry relEntry (gRel0.object! c0) relSpec candidateChangedSlot2 (allowUnchangedIllegal := true)
  -- 2c. `canPayAnnouncedAdditional` `flashback := some false` forwarding and
  --     `enterProposalWindow` non-mana activated ability skipping `.activateManaAbilities`:
  let beholdFlashCard : CardDef := {
    name := "P27i2 Behold Flashback"
    manaCost := ManaCost.ofGeneric 5
    types := #[.sorcery]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 1 }, additionalCosts := #[AdditionalCostSpec.mandatory (CostSpec.beholdOrPayGeneric .dragon 2)] }
    keywords := #[.flashback CostSpec.empty]
  }
  let gBf0 := insertObject (emptyHand miniAfterDraw p0) beholdFlashCard p0 (.graveyard p0)
  let bfGyId := (gBf0.player p0).graveyard.back!
  -- With 0 mana and no Dragon to behold, `flashback := none` would inspect `flashback := some 0`
  -- in graveyard, whereas `flashback := some false` (`withoutPaying := false` on `.mayCastCards`)
  -- sees `{5} + {2}` and returns `false`, so `defaultChoiceAction` declines!
  let canPayFlashbackFalseOk :=
    !gBf0.canPayAnnouncedAdditional p0 (gBf0.object! bfGyId) (gBf0.availableMana p0) (flashback := some false) &&
    (match gBf0.defaultChoiceAction p0 (.castDuringResolution {
        eligible := #[bfGyId], withoutPaying := false, defaultTryCast := true, agentTryCast := true
      }) with | .decline => true | _ => false)
  -- `enterProposalWindow` for a non-mana activated ability (`tap := true, mana := empty`) after
  -- choosing a mode skips `.activateManaAbilities` and activates directly onto `.stack`:
  let modalTapArtDef : CardDef := {
    name := "P27i2 Modal Tap Relic"
    types := #[.artifact]
    activatedAbilities := #[ActivatedAbility.mkModal (CostSpec.ofItems #[.tapSelf]) #[
      { body := Instruction.gainLifeFixed 1 },
      { body := Instruction.gainLifeFixed 2 }
    ]]
  }
  let gTap0 := addPermanent miniAfterDraw modalTapArtDef p0 p0
  let tapRelicId := (gTap0.permanentsOf p0).find? (·.name == modalTapArtDef.name) |>.get!.id
  let gTapAct := mustApply gTap0 p0 (.activate tapRelicId 0)
  let gTapMode := mustApply gTapAct p0 (.chooseMode 1)
  let nonManaProposalWindowOk :=
    gTapMode.pending == .none &&
    gTapMode.proposedSpell.isNone &&
    gTapMode.stack.size == 1 &&
    (gTapMode.object! tapRelicId).status.tapped
  mustHold "2b.relRetargetOk" relRetargetOk &&
  mustHold "2c.canPayFlashbackAndNonManaWindowOk" canPayFlashbackFalseOk &&
  mustHold "2c.canPayFlashbackAndNonManaWindowOk" nonManaProposalWindowOk &&
  mustHold "2.replay" (replayOk #[gTapMode])

end Part5G38

end Phase27Item2EventAlignment

/-! ### Phase 27 Item 3: CR 616.1 `affectedPlayer` stamping across 5 replacement gatherers,
pause-safe `makeFrc` / `exileTopPlayIfYouControlSubtype` / `.untapPermanent`,
LKI damage-source / power / counter / MV fallbacks, and Saga `applyChapterEffect` `sourceId` -/
section Phase27Item3EventAlignment

-- 1. CR 616.1 / 616.1g:
--    `affectedPlayer` stamping across `replaceCountersPutChoice`, `gainLife`,
--    `drawOneWithReplacements`, `applyConnive`, and `replaceTokenBatchesChoice`
--    routes competing replacement choices to the affected player `p1` (even when `spec.affectedPlayer`
--    was initialized to `p0` at effect creation).
namespace Part5G39

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def gBase := addPermanent miniAfterDraw bear p1 p1

private def p1BearId := (gBase.permanentsOf p1).find? (·.name == bear.name) |>.get!.id

#guard
  -- 1a. `replaceCountersPutChoice` on `p1`'s permanent prompts `p1`:
  let cntAdd : ReplacementSpec := {
    id := { kind := .extraCounterOnPermanents, object := some p1BearId, counterKind := some .plusOnePlusOne }
    source := some p1BearId, controller := some p0, affectedPlayer := p0
    kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1
  }
  let cntMul : ReplacementSpec := {
    id := { kind := .multiplyCountersPut, object := none, counterKind := some .plusOnePlusOne }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .modifyCountersPut none (some .plusOnePlusOne) 0 2
  }
  let gCnt :=
    ((gBase.createEffect (.replacement cntAdd) (cause := some testCause)).createEffect
      (.replacement cntMul) (cause := some testCause)).addCounters
      (gBase.object! p1BearId) .plusOnePlusOne 1 (byPlayer := some p0) (cause := some testCause)
  let cntChooserOk :=
    match gCnt.pending with
    | .chooseReplacement chooser cs => chooser == p1 && cs.size == 2
    | _ => false
  -- 1b. `gainLife` for `p1` prompts `p1`:
  let lifeAdd : ReplacementSpec := {
    id := { kind := .addLifeGain, object := some p1BearId }
    source := some p1BearId, controller := some p0, affectedPlayer := p0
    kind := .modifyLifeGain p1 1 1
  }
  let lifeMul : ReplacementSpec := {
    id := { kind := .multiplyLifeGain, object := none }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .modifyLifeGain p1 0 2
  }
  let gLife :=
    ((gBase.createEffect (.replacement lifeAdd) (cause := some testCause)).createEffect
      (.replacement lifeMul) (cause := some testCause)).gainLife p1 2
  let lifeChooserOk :=
    match gLife.pending with
    | .chooseReplacement chooser cs => chooser == p1 && cs.size == 2
    | _ => false
  -- 1c. `drawOneWithReplacements` for `p1` prompts `p1`:
  let drawR1 : ReplacementSpec := {
    id := { kind := .drawTwoExceptFirstDrawStep, object := some p1BearId }
    source := some p1BearId, controller := some p0, affectedPlayer := p0
    kind := .replaceDraw p1 2 false
  }
  let drawR2 : ReplacementSpec := {
    id := { kind := .drawTwoExceptFirstDrawStep, object := none }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .replaceDraw p1 3 false
  }
  let gDraw :=
    ((gBase.createEffect (.replacement drawR1) (cause := some testCause)).createEffect
      (.replacement drawR2) (cause := some testCause)).draw p1 1
  let drawChooserOk :=
    match gDraw.pending with
    | .chooseReplacement chooser cs => chooser == p1 && cs.size == 2
    | _ => false
  mustHold "1.affectedPlayerStampingOk" cntChooserOk &&
  mustHold "1.replay" (replayOk #[gCnt]) &&
  mustHold "1.affectedPlayerStampingOk" lifeChooserOk &&
  mustHold "1.replay" (replayOk #[gLife]) &&
  mustHold "1.affectedPlayerStampingOk" drawChooserOk &&
  mustHold "1.replay" (replayOk #[gDraw])

#guard
  -- 1d. `applyConnive` on `p1`'s creature prompts `p1`:
  let conAdd : ReplacementSpec := {
    id := { kind := .asEntersChooseCardNamePrompt, object := some p1BearId }
    source := some p1BearId, controller := some p0, affectedPlayer := p0
    kind := .extraDrawOnConnive p1 1
  }
  let conMul : ReplacementSpec := {
    id := { kind := .extraDrawOnConnive, object := none }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .extraDrawOnConnive p1 2
  }
  let gCon :=
    ((gBase.createEffect (.replacement conAdd) (cause := some testCause)).createEffect
      (.replacement conMul) (cause := some testCause)).applyConnive p1 (some p1BearId)
  let conniveChooserOk :=
    match gCon.pending with
    | .chooseReplacement chooser cs => chooser == p1 && cs.size == 2
    | _ => false
  -- 1e. `replaceTokenBatchesChoice` for `p1` prompts `p1`:
  let tokAdd : ReplacementSpec := {
    id := { kind := .foodAlsoCreatesTreasure, object := some p1BearId }
    source := some p1BearId, controller := some p0, affectedPlayer := p0
    kind := .createExtraTokenWithFood p1 Game.treasureToken
  }
  let tokMul : ReplacementSpec := {
    id := { kind := .artifactTokensBecomeDragons, object := none }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .artifactTokensBecome p1 Game.dragon55flyingToken
  }
  let (gTok, _) :=
    ((gBase.createEffect (.replacement tokAdd) (cause := some testCause)).createEffect
      (.replacement tokMul) (cause := some testCause)).createToken p1 Game.foodToken (cause := some testCause)
  let tokChooserOk :=
    match gTok.pending with
    | .chooseReplacement chooser cs => chooser == p1 && cs.size == 2
    | _ => false
  mustHold "1.affectedPlayerStampingOk" conniveChooserOk &&
  mustHold "1.replay" (replayOk #[gCon]) &&
  mustHold "1.affectedPlayerStampingOk" tokChooserOk &&
  mustHold "1.replay" (replayOk #[gTok])

end Part5G39

-- 2. Pause-safe `makeFrc`, `exileTopPlayIfYouControlSubtypeLoop`, `.untapPermanent` resume checks,
--    LKI damage-source / power / counter / MV fallbacks, and Saga `applyChapterEffect` `sourceId`.
namespace Part5G40

private def p0 : PlayerId := ⟨0⟩

private def gBase := addPermanent miniAfterDraw bear p0 p0

private def p0BearId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

-- 2d. LKI fallbacks when source leaves before resolution:
--     * `applyUnifiedAbility` `.addAnyColorEqualToSourcePower` uses `lastKnownPower` (`4` green mana),
--     * `applyCreateTokens` `.alien` reads departed source's `.invasion` counters via `lastKnownCounterStatus?`,
--     * `applyTriggeredAbility` `.cascade` reads departed spell's `manaValue` via `lastKnownBefore?`,
--     * Saga chapter resolution via `Interpreter` forwards `(sourceId := sourceId)` so a
--       lifelink Saga whose chapter deals damage via `Effect` credits lifelink to the Saga's controller!
private def _h22 :=
  (gBase.recordPutCounters p0BearId .invasion 3 (byPlayer := some p0) (cause := some testCause)).move
    p0BearId (.graveyard p0) none (cause := some testCause)
private def gDepartedBear := _h22.1

#guard
  -- 2a. `makeFrc` called while `g.pending` is already `.chooseReplacement` preserves `g.recentTokenIds`:
  let rA : ReplacementId := { kind := .tokenDoubling, object := some p0BearId }
  let rB : ReplacementId := { kind := .tokenDoubling, object := none }
  let gPausedFrc :=
    (((gBase.becomeMonarch p0).change (.pushContinuationFrame {})).change
      (.recentTokenIds #[p0BearId])).change
      (.pending (.chooseReplacement p0 #[rA, rB]))
  let gAfterMakeFrc :=
    gPausedFrc.applyAbilityEffect p0
      { body := Instruction.ifThen (.playerPred .you .isMonarch) (Instruction.createTokensFixed .gingerbrute 1) } #[] none
  let makeFrcPreservesRecentOk :=
    gAfterMakeFrc.recentTokenIds == #[p0BearId] &&
    !gAfterMakeFrc.tasks.isEmpty
  let cntAdd0 : ReplacementSpec := {
    id := { kind := .extraCounterOnPermanents, object := some p0BearId, counterKind := some .plusOnePlusOne }
    source := some p0BearId, controller := some p0, affectedPlayer := p0
    kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1
  }
  let cntMul0 : ReplacementSpec := {
    id := { kind := .multiplyCountersPut, object := none, counterKind := some .plusOnePlusOne }
    source := none, controller := some p0, affectedPlayer := p0
    kind := .modifyCountersPut none (some .plusOnePlusOne) 0 2
  }
  let gExSub0 :=
    (gBase.createEffect (.replacement cntAdd0) (cause := some testCause)).createEffect
      (.replacement cntMul0) (cause := some testCause)
  let seqPauseThenExile : Effect := {
    targets := .creature
    body := .seq #[
      Instruction.putPlusOne (.target 0) 1,
      (Effect.exileTopPlayIfYouControlSubtype 2 "Elf").body
    ]
  }
  let gExSubPaused := gExSub0.applyEffect p0 seqPauseThenExile #[.permanent p0BearId]
  let gExSubDone :=
    match gExSubPaused.pending with
    | .chooseReplacement q cs => mustApply gExSubPaused q (.chooseReplacement cs[0]!)
    | _ => gExSubPaused
  let exPerms := gExSubDone.activeEffects.filter fun (_, eff) =>
    match eff with
    | .permission (some q) (.playFromExile exId perm) _ =>
      q == p0 && perm.whileExiled && perm.requireSubtype == some .elf &&
        (gExSubDone.findObject? exId).any (fun o => o.zone == .exile && o.status.faceDown)
    | _ => false
  let exileTopLoopOk :=
    (match gExSubPaused.pending with | .chooseReplacement .. => true | _ => false) &&
    gExSubDone.pending == .none &&
    exPerms.size == 2
  -- 2c. `stepWorkStep` `.untapPermanent` respects `hostCantBecomeUntapped`:
  let gTappedBear :=
    (gBase.becomeTapped (gBase.object! p0BearId)).createEffect
      (.gameRule (.cantUntap p0BearId p0BearId) (.whileSourceOnBattlefield p0BearId)) (cause := some testCause)
  let gResumeUntap := gTappedBear.stepWorkStep (.untapPermanent p0BearId false true none)
  let untapGuardOk :=
    (gResumeUntap.object! p0BearId).status.tapped &&
    gResumeUntap.log.any (·.contains "can't become untapped")
  let gManaLki :=
    mustApply
      (gDepartedBear.applyUnifiedAbility p0
        Effect.addAnyColorEqualToSourcePower #[] (some p0BearId) (some 4) none)
      p0 (.chooseMode 4)
  let gAlienLki :=
    gDepartedBear.applyTriggeredAbility p0 .onCombatCreateAlienPerInvasion (some p0BearId)
  mustHold "2a.makeFrcPreservesRecentOk" makeFrcPreservesRecentOk &&
  mustHold "2b.exileTopLoopOk" exileTopLoopOk &&
  mustHold "2.replay" (replayOk #[gExSubPaused]) &&
  mustHold "2.replay" (replayOk #[gExSubDone]) &&
  mustHold "2c.untapGuardOk" untapGuardOk &&
  mustHold "2.replay" (replayOk #[gResumeUntap]) &&
  mustHold "2d.manaLkiOk" ((gManaLki.player p0).manaPool.green == 4) &&
  mustHold "2.replay" (replayOk #[gManaLki]) &&
  mustHold "2d.alienLkiOk" ((gAlienLki.permanentsOf p0).any fun o => o.name == "Alien" && o.status.plusOnePlusOne == 3) &&
  mustHold "2.replay" (replayOk #[gAlienLki])

#guard
  let p1 : PlayerId := ⟨1⟩
  let cascadeSpellDef : CardDef := {
    name := "P27i3 Cascade 3"
    manaCost := ManaCost.ofGeneric 3
    types := #[.sorcery]
  }
  let cheapInstDef : CardDef := {
    name := "P27i3 Cheap 1"
    manaCost := ManaCost.ofGeneric 1
    types := #[.instant]
    spellAbility := some { effect := { body := Instruction.gainLifeFixed 2 } }
  }
  let gCasc0 := insertObject (insertObject gBase cheapInstDef p0 (.library p0)) cascadeSpellDef p0 .stack
  let cascSpellId := (gCasc0.objects.filter (·.name == cascadeSpellDef.name))[0]!.id
  let (gCascDeparted, _) := gCasc0.move cascSpellId (.graveyard p0) none (cause := some testCause)
  let gCascResolved :=
    gCascDeparted.applyTriggeredAbility p0 TriggeredAbility.onCastCascade (some cascSpellId)
  let cascadeLkiOk :=
    match gCascResolved.pending with
    | .resolutionChoice q (.castDuringResolution { eligible := #[hitId], cleanup := .bottomExiledRandom .., .. }) =>
      q == p0 && (gCascResolved.object! hitId).name == cheapInstDef.name
    | _ => false
  -- Saga `applyChapterEffect` forwarding `sourceId` on a chapter that deals damage via `Effect`:
  let llSagaDef : CardDef := {
    name := "P27i3 Lifelink Saga"
    types := #[.enchantment]
    subtypes := #[.saga]
    keywords := #[Keyword.lifelink]
  }
  let gSaga0 := addPermanent gBase llSagaDef p0 p0
  let sagaId := (gSaga0.permanentsOf p0).find? (·.name == llSagaDef.name) |>.get!.id
  let chapterEff : Effect := Effect.dealDamage 2
  let gSagaChap := gSaga0.applyAbilityEffect p0 chapterEff #[.player p1] (some sagaId)
  let sagaSourceForwardedOk :=
    (gSagaChap.player p1).life == 18 &&
    (gSagaChap.player p0).life == 22
  -- `resolvingDamageSource?` does not widen to bare `resolvingContext`, while
  -- `resolvingMovedDamageSource?` and `resolvingDamageSourceEvent?` still resolve
  -- a departed `resolvingContext` source via `resolvingDepartedSourceId?`:
  let gLiveCtx := gBase.change (.pushContinuationFrame { resolvingContext := some (some p0BearId, p0) })
  let gDepCtx := gDepartedBear.change (.pushContinuationFrame { resolvingContext := some (some p0BearId, p0) })
  let contextDamageSourceScopeOk :=
    gLiveCtx.resolvingDamageSource?.isNone &&
    gDepCtx.resolvingDamageSource?.isNone &&
    (gDepCtx.resolvingMovedDamageSource?.map (·.id)) == some p0BearId &&
    (gDepCtx.resolvingDamageSourceEvent?.bind (·.id)) == some p0BearId
  mustHold "2d.cascadeLkiOk" cascadeLkiOk &&
  mustHold "2.replay" (replayOk #[gCascResolved]) &&
  mustHold "2d.sagaSourceForwardedOk" sagaSourceForwardedOk &&
  mustHold "2.replay" (replayOk #[gSagaChap]) &&
  mustHold "2d.sagaSourceForwardedOk" contextDamageSourceScopeOk

end Part5G40

end Phase27Item3EventAlignment

/-! ### Phase 27 Item 4: 2HG & multiplayer combat `Event.matchesTrigger` / `Core.matchTriggers`,
`Turns.lean` `.legendRuleOffThisTurn` / `.playFromExile` / `.declareBlockers`,
remaining `g.name` reads, and dead-helper retirement -/
section Phase27Item4EventAlignment

-- 1. CR 506.4c / 508.1 / 800.4i / 805.4a / 805.10:
--    2HG combat `Event.matchesTrigger` & `Core.matchTriggers` per-attacker (`attCtrl`) and
--    controller-scoped (`mAttackers`) triggers across teammates `⟨0⟩` and `⟨1⟩`, single-defender
--    `.creatureAttacksYouOrYourPlaneswalker` (CR 805.10b,e), and `Turns.lean`
--    `.legendRuleOffThisTurn` / `.playFromExile` / `.declareBlockers`.
#guard
  let p0 : PlayerId := ⟨0⟩
  let p1 : PlayerId := ⟨1⟩
  let p2 : PlayerId := ⟨2⟩
  let p3 : PlayerId := ⟨3⟩
  let g2hg := mkTwoHeadedGiant27i4 2741
  let elfAtkWatcherDef : CardDef := {
    name := "P27i4 Elf Watcher"
    types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .youAttack { body := Instruction.gainLifeFixed 1 } (grouping := .oncePerBatch),
      TriggeredAbility.mkTrigger (.youAttackWithSubtype .elf) { body := Instruction.gainLifeFixed 1 } (grouping := .oncePerBatch),
      TriggeredAbility.mkTrigger .creatureYouControlAttacks { body := Instruction.gainLifeFixed 1 }
    ]
  }
  let defWatcherDef (nm : String) : CardDef := {
    name := nm
    types := #[.enchantment]
    triggeredAbilities := #[
      TriggeredAbility.mkTrigger .creatureAttacksYouOrYourPlaneswalker { body := Instruction.gainLifeFixed 1 }
    ]
  }
  let elfCreatureDef : CardDef := {
    bear with
    name := "P27i4 Teammate Elf"
    subtypes := #[.elf]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisAttacks { body := Instruction.gainLifeFixed 1 }]
  }
  -- Teammate `p1` controls `elfAtkWatcherDef` and `elfCreatureDef`; defending team members `p2`
  -- and `p3` each control a `defWatcherDef`:
  let gCombat0 :=
    addPermanent
      (addPermanent
        (addPermanent
          (addPermanent g2hg elfAtkWatcherDef p1 p1)
          elfCreatureDef p1 p1)
        (defWatcherDef "Def2") p2 p2)
      (defWatcherDef "Def3") p3 p3
  let p1ElfId := (gCombat0.permanentsOf p1).find? (·.name == elfCreatureDef.name) |>.get!.id
  -- `activePlayer` is `p0`, and `p1`'s creature `p1ElfId` is declared attacking `p2` in the shared
  -- `attackersDeclared p0` event:
  let gAtk :=
    ((gCombat0.change (.waitingTriggers #[])).record
      (GameEvent.attackersDeclared gCombat0.turnNumber p0 #[
        (gCombat0.snapshot (gCombat0.object! p1ElfId), .player p2)
      ]))
  let p1AttackTriggersFired :=
    gAtk.waitingTriggers.any (fun w => w.controller == p1 && w.pattern == .thisAttacks) &&
    gAtk.waitingTriggers.any (fun w => w.controller == p1 && w.pattern == .youAttack && w.ability.grouping == .oncePerBatch) &&
    gAtk.waitingTriggers.any (fun w => w.controller == p1 && w.pattern == .youAttackWithSubtype .elf) &&
    gAtk.waitingTriggers.any (fun w => w.controller == p1 && w.pattern == .creatureYouControlAttacks && w.ability.grouping == .perOccurrence)
  -- `.creatureAttacksYouOrYourPlaneswalker` queues for the attacked player `p2` ONLY, not `p3` (CR 805.10e):
  let singleDefenderTriggerOk :=
    gAtk.waitingTriggers.any (fun w => w.controller == p2 && w.pattern == .creatureAttacksYouOrYourPlaneswalker) &&
    !gAtk.waitingTriggers.any (fun w => w.controller == p3 && w.pattern == .creatureAttacksYouOrYourPlaneswalker)

  -- `Turns.lean`:
  --  * `.legendRuleOffThisTurn p2` is preserved by `clearTurnActivations` / `clearEOT` when `p2.lost`
  --    (CR 800.4i) and expired by `expireUntilNextTurnEffects p2`,
  --  * `startNextTurnCore` expires non-active living player `p3`'s `.playFromExile _ .untilEndOfTurn`
  --    permission at the end of the turn:
  let gTurns0 :=
    insertObject
      (g2hg.createEffect (.legendRuleOffThisTurn p2) (cause := some testCause))
      bear p2 .exile
  let exCardId := gTurns0.objects.back!.id
  let gTurns1 :=
    (gTurns0.createEffect
      (.permission (some p2) (.playFromExile exCardId { player := p2 }) .untilEndOfTurn)
      (cause := some testCause)).createEffect
      (.permission (some p3) (.playFromExile exCardId { player := p3 }) .untilEndOfTurn)
      (cause := some testCause)
  -- Mark `p2` as lost and advance to `p1` (final seat of Team A's shared turn):
  let gP2Lost :=
    (gTurns1.record (GameEvent.playerLost gTurns1.turnNumber p2 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))).startNextTurn
  -- At the end of `p1`'s seat (`isSharedTurnFinalSeat == true`), `clearEOT` keeps `p2`'s
  -- `.legendRuleOffThisTurn p2` (since `p2.lost == true` per CR 800.4i), while `startNextTurnCore`
  -- expires living non-active `p3`'s `.playFromExile _ .untilEndOfTurn` and then
  -- `expireUntilNextTurnEffects p2` expires `p2`'s `.legendRuleOffThisTurn p2`:
  let gAfterClearEot := gP2Lost.clearEOT
  let legendKeptAcrossClearEot :=
    gAfterClearEot.hasActiveEffect (.legendRuleOffThisTurn p2)
  let gNextTurn := gP2Lost.startNextTurn
  let legendExpiredAndNonActivePermExpired :=
    !gNextTurn.hasActiveEffect (.legendRuleOffThisTurn p2) &&
    !gNextTurn.activeEffects.any (fun (_, eff) =>
      match eff with
      | .permission (some q) (.playFromExile _ _) .untilEndOfTurn => q == p3
      | _ => false)

  mustHold "1a.twoHgCombatTriggersOk" (p1AttackTriggersFired && singleDefenderTriggerOk) &&
  mustHold "1b.turnsLegendAndPlayFromExileOk" (legendKeptAcrossClearEot && legendExpiredAndNonActivePermExpired) &&
  mustHold "1.replay" (replayOk #[gAtk, gAfterClearEot, gNextTurn])

end Phase27Item4EventAlignment

/-! ### Phase 28 Item 1: Multi-departure `pendingIn` forwarding (`concedePlayersLoop` /
`leavePlayersWhoLostCore`), `checkSBACountedWithLeaves` deferred `restoreSavedPostLeave`,
unified `.restorePending` / `replacementChoiceValid`, and `Leaving` / `Movement` / `Core`
batch-cause & `.pending` hygiene -/
section Phase28Item1EventAlignment

-- 1. Multi-departure `pendingIn` forwarding in `leavePlayersWhoLost` and `concedePlayersLoop`,
--    `checkSBACountedWithLeaves` deferred `restoreSavedPostLeave`, and unified `.restorePending` /
--    `replacementChoiceValid` revalidation (CR 608.2c / 616.1 / 704.3–4 / 800.4a / 810.8a).
namespace Part5G42

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g3 := mkThreePlayer27i1 2811

-- 1c. `replacementChoiceValid`, `.restorePending` (`resumePoppedIfNoPrompt`), and
--     `checkSBACountedWithLeaves` deferred `restoreSavedPostLeave`:
private def gBase := addPermanent g3 bear p0 p0

private def p0BearId := (gBase.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

private def missingId : ObjectId := ⟨999999⟩

private def rDrawValid : ReplacementId := { kind := .drawTwoExceptFirstDrawStep, object := some p0BearId }

private def rColorStale : ReplacementId := { kind := .asEntersChooseColor .red, object := some missingId }

private def rDrawSpec : ReplacementSpec := {
  id := rDrawValid
  source := some p0BearId, controller := some p0, affectedPlayer := p0
  kind := .replaceDraw p0 2 false
}

private def gWithDrawSpec := gBase.createEffect (.replacement rDrawSpec) (cause := some testCause)

#guard
  let p2 : PlayerId := ⟨2⟩
  -- 1a. Multi-departure `pendingIn` forwarding in `leavePlayersWhoLost`:
  --     Both `p1` and `p2` have lost (`lost == true, leftTheGame == false`), and `g.pending` is
  --     `.chooseDiscardCard p1 #[p2]` with 1 card in each of `p1`'s and `p2`'s hands.
  --     `p1`'s departure redirects `.chooseDiscardCard p1 #[p2]` to `.chooseDiscardCard p2 #[]`
  --     in `saved?`; `leavePlayersWhoLostCore` forwards `pendingIn := saved?` into `p2`'s
  --     departure, which redirects `.chooseDiscardCard p2 #[]` through `continueAfterDiscard`
  --     so `g.pending == .none` after both depart!
  let gLostBoth0 :=
    ((insertObject (insertObject (g3.change (.pushContinuationFrame { discardCountPerPlayer := 1 })) bear p1 (.hand p1))
      bear p2 (.hand p2)).record
      (GameEvent.playerLost g3.turnNumber p1 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))).record
      (GameEvent.playerLost g3.turnNumber p2 .lifeZeroOrLess (cause := some (.stateBased .lifeZeroOrLess)))
  let gLostBoth1 := gLostBoth0.change (.pending (.resolutionChoice p1 (.chooseObjects {
    candidates := gLostBoth0.discardableHandIds p1
    prompt := "discard a card"
    policy := .range 1 1 false
    defaultPick := .last 1
    action := .discardChain #[p2]
    acceptDiscardAlias := true })))
  let gAfterBothLostLeave := gLostBoth1.leavePlayersWhoLost
  let multiLostPendingInOk :=
    (gAfterBothLostLeave.player p1).leftTheGame &&
    (gAfterBothLostLeave.player p2).leftTheGame &&
    gAfterBothLostLeave.pending == .none
  -- 1b. Multi-departure `pendingIn` forwarding in 6-seat (3-team) 2HG `concedePlayersLoop`:
  --     Teammates `⟨0⟩` and `⟨1⟩` have `.discardChain #[⟨1⟩, ⟨2⟩]` on `⟨0⟩` active when `⟨0⟩`
  --     concedes (`mustApply _ ⟨0⟩ .concede`). `⟨0⟩`'s departure hands the discard chain off
  --     to `⟨1⟩` in `saved?`, and `concedePlayersLoop` forwards `pendingIn := saved?` to `⟨1⟩`'s
  --     departure, which hands it off to surviving opponent `⟨2⟩`!
  let p3 : PlayerId := ⟨3⟩
  let g2hg := mkSixSeatThreeTeams26i1 2812
  let g2hgDiscBase :=
    insertObject (insertObject (insertObject (g2hg.change (.pushContinuationFrame { discardCountPerPlayer := 1 }))
      bear p0 (.hand p0)) bear p1 (.hand p1)) bear p2 (.hand p2)
  let g2hgDisc0 := g2hgDiscBase.change (.pending (.resolutionChoice p0 (.chooseObjects {
    candidates := g2hgDiscBase.discardableHandIds p0
    prompt := "discard a card"
    policy := .range 1 1 false
    defaultPick := .last 1
    action := .discardChain #[p1, p2]
    acceptDiscardAlias := true })))
  let g2hgAfterConcede := mustApply g2hgDisc0 p0 .concede
  let twoHgConcedePendingInOk :=
    (g2hgAfterConcede.player p0).leftTheGame &&
    (g2hgAfterConcede.player p1).leftTheGame &&
    (g2hgAfterConcede.stillInGame p2) &&
    (g2hgAfterConcede.stillInGame p3) &&
    (match g2hgAfterConcede.pending with
     | .resolutionChoice q (.chooseObjects { action := .discardChain #[] _ _ _, .. }) => q == p2
     | _ => false)
  let rConniveValid : ReplacementId := { kind := .extraDrawOnConnive, object := none }
  let rColorValid : ReplacementId := { kind := .asEntersChooseColor .red, object := some p0BearId }
  let rCopyValid : ReplacementId := { kind := .entersAsCopyCreatureUntilEot p0BearId, object := some p0BearId }
  let rCopyStale : ReplacementId := { kind := .entersAsCopyCreatureUntilEot missingId, object := some p0BearId }
  let replacementChoiceValidOk :=
    gWithDrawSpec.replacementChoiceValid p0 #[rDrawValid] &&
    gWithDrawSpec.replacementChoiceValid p0 #[rConniveValid] &&
    gWithDrawSpec.replacementChoiceValid p0 #[rColorValid] &&
    gWithDrawSpec.replacementChoiceValid p0 #[rCopyValid] &&
    !gWithDrawSpec.replacementChoiceValid p0 #[rColorStale] &&
    !gWithDrawSpec.replacementChoiceValid p0 #[rCopyStale]
  mustHold "1a.multiLostPendingInOk" multiLostPendingInOk &&
  mustHold "1.replay" (replayOk #[gAfterBothLostLeave]) &&
  mustHold "1b.twoHgConcedePendingInOk" twoHgConcedePendingInOk &&
  mustHold "1.replay" (replayOk #[g2hgAfterConcede]) &&
  mustHold "1c.replacementChoiceValidOk" replacementChoiceValidOk

#guard
  -- When `.restorePending (.chooseReplacement p0 #[rColorStale]) true` runs and all choices are
  -- filtered out (`valid.isEmpty`), or when `.restorePending (.resolutionChoice p1 (.payProposalCost p0BearId .sacrificeArtifactOrCreature))`
  -- runs with `g.proposedSpell.isNone` and no legal sacrifice candidates, `resumePoppedIfNoPrompt`
  -- pops `outerPendingReplacements` and immediately executes the popped continuation
  -- (`.continueInterpreter { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }`):
  let gRestorePopped0 :=
    (gWithDrawSpec.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }),
      .pushTask (.work (.restorePending (.chooseReplacement p0 #[rColorStale])))
    ]).runUntilIdleOrPrompt 0
  let gRestoreCostNoProp :=
    (gWithDrawSpec.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }),
      .pushTask (.work (.restorePending (.resolutionChoice p1 (.payProposalCost p0BearId .sacrificeArtifactOrCreature))))
    ]).runUntilIdleOrPrompt 0
  let restorePoppedImmediateOk :=
    gRestorePopped0.tasks.isEmpty &&
    gRestorePopped0.pending == .scry p0 1 &&
    gRestoreCostNoProp.tasks.isEmpty &&
    gRestoreCostNoProp.pending == .scry p0 1
  -- When `checkSBACountedWithLeaves` causes `p1` (at 0 life) to lose and leave while `p0` had
  -- `.scry p0 1` saved in `savedIn`, it defers `restoreSavedPostLeave` until the end of the SBA fixpoint:
  let gSbaDefer0 :=
    (gWithDrawSpec.change (.pushContinuationFrame {})).loseLife p1 20 (cause := some testCause)
  let (gSbaDefer1, _, _) := gSbaDefer0.checkSBACountedWithLeaves (savedIn := some (.scry p0 1))
  let sbaDeferredRestoreOk :=
    (gSbaDefer1.player p1).leftTheGame &&
    gSbaDefer1.pending == .scry p0 1
  mustHold "1c.restorePoppedImmediateOk" restorePoppedImmediateOk &&
  mustHold "1.replay" (replayOk #[gRestorePopped0]) &&
  mustHold "1.replay" (replayOk #[gRestoreCostNoProp]) &&
  mustHold "1c.sbaDeferredRestoreOk" sbaDeferredRestoreOk &&
  mustHold "1.replay" (replayOk #[gSbaDefer1])

end Part5G42

-- 2. `Leaving.redirectPendingAfterLeave` (`.discardChain`, `.bottomExiledRandom`),
--    `orderBottomInCleanup`, `Decisions` `.orderInto` (`moveIdsInOrder`), `Movement.finishChosenSacrifices`,
--    and `Core.applyBlackGateUnblockable` batch-cause & `.pending` hygiene.
namespace Part5G43

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

-- 2e. `Movement.finishChosenSacrifices`: when `g.pending == .none` before calling
--     `finishChosenSacrifices`, it does not emit a redundant `.engine _ (.pending .none)` event:
private def gSac0 := addPermanent miniAfterDraw bear p0 p0

private def sacBearId := (gSac0.permanentsOf p0).find? (·.name == bear.name) |>.get!.id

#guard
  let g3 := mkThreePlayer27i1 2815
  -- 2a. `redirectPendingAfterLeave` `.discardChain #[]` on `p1` clears `g.pending` to `.none`
  --     so a follow-up `.interp` task opens `.scry p0 1` without being clobbered:
  let gDiscLast0 :=
    let g := insertObject g3 bear p1 (.hand p1)
    g.changes #[
      .pushContinuationFrame { discardCountPerPlayer := 1 },
      .pushTask (.interp { ctx := { controller := p0 }, queue := #[Instruction.scryFixed 1], stack := #[] }),
      .pending (.resolutionChoice p1 (.chooseObjects {
        candidates := g.discardableHandIds p1
        prompt := "discard a card"
        policy := .range 1 1 false
        defaultPick := .last 1
        action := .discardChain #[]
        acceptDiscardAlias := true }))]
  let gDiscLastAfterLeave := gDiscLast0.playerLeavesGame p1
  let discLastContOk :=
    (gDiscLastAfterLeave.player p1).leftTheGame &&
    gDiscLastAfterLeave.pending == .scry p0 1
  -- 2b. `redirectPendingAfterLeave` Gríma `.bottomExiledRandom`: when `p1` leaves while prompted with
  --     `.castDuringResolution { eligible := #[grimaCardId], cleanup := .bottomExiledRandom p0 #[ex1, ex2], .. }`,
  --     the exiled cards open `.resolveRandom (.orderInto #[ex1, ex2, grimaCardId] (.library p0) (some testCause))`:
  let gGrimaHand :=
    insertObject (insertObject (insertObject g3 bear p0 (.hand p0)) bear p0 (.hand p0)) bear p0 (.hand p0)
  let hIds := (gGrimaHand.player p0).hand
  let (gGrimaM1, grimaCardId) := gGrimaHand.move hIds[0]! .exile none (cause := some testCause)
  let (gGrimaM2, ex1) := gGrimaM1.move hIds[1]! .exile none (cause := some testCause)
  let (gGrima0, ex2) := gGrimaM2.move hIds[2]! .exile none (cause := some testCause)
  let gGrima1 :=
    (gGrima0.change (.pushContinuationFrame {})).change
      (.pending (.resolutionChoice p1 (.castDuringResolution {
        eligible := #[grimaCardId]
        withoutPaying := true
        acceptSingle := true
        cleanup := .bottomExiledRandom p0 #[ex1, ex2] })))
  let gGrimaAfterLeave := gGrima1.playerLeavesGame p1
  let grimaOrderRandomOk :=
    gGrimaAfterLeave.pending ==
      .resolveRandom (.orderInto #[ex1, ex2, grimaCardId] (.library p0) (some testCause))
  -- 2c. `orderBottomInCleanup`:
  --     * When `p1` leaves with `wasAbortedProposal == true`, `postCastCleanup := some (.cascadeBottom p0 ex1 #[ex2])`,
  --       and `g.pending == .activateManaAbilities p1` (`curPending == .none`), `orderBottomInCleanup`
  --       opens `.resolveRandom (.orderInto #[ex2, ex1] (.library p0) (some testCause))`:
  let gOrdClean0 := insertObject gGrima0 bear p1 (.hand p1)
  let p1HandId := (gOrdClean0.player p1).hand.back!
  let propP1 : ProposedSpell := {
    caster := p1, cost := default, spellId := p1HandId, original := gOrdClean0.object! p1HandId
  }
  let gOrdClean1 :=
    (gOrdClean0.change (.pushContinuationFrame {})).changes #[
      .pending (.activateManaAbilities p1),
      .proposedSpell (some propP1),
      .postCastCleanup (some (.cascadeBottom p0 ex1 #[ex2]))
    ]
  let gOrdCleanAfterLeave := gOrdClean1.playerLeavesGame p1
  let orderBottomCleanupOk :=
    gOrdCleanAfterLeave.pending ==
      .resolveRandom (.orderInto #[ex2, ex1] (.library p0) (some testCause))
  -- 2d. `supplyOrder` on `.orderInto #[ex2, ex1] (.library p0) (some testCause)` batches both
  --     `.moved` events under one `BatchId` with `cause == some testCause`:
  let preSupplyEvCount := gOrdCleanAfterLeave.events.size
  let gLookedResolved :=
    match gOrdCleanAfterLeave.supplyOrder #[ex2, ex1] with
    | .ok g' => g'
    | .error e => panic! e
  let movedBottomEvents := (gLookedResolved.events.extract preSupplyEvCount gLookedResolved.events.size).filter fun ev =>
    match ev with
    | .rules _ (.zone (.moved _ _ .exile (.library _) ..)) _ _ => true
    | _ => false
  let lookedBottomBatchOk :=
    movedBottomEvents.size == 2 &&
    match movedBottomEvents[0]!, movedBottomEvents[1]! with
    | .rules _ _ c1 b1, .rules _ _ c2 b2 =>
      b1.isSome && b1 == b2 && c1 == testCause && c2 == testCause
    | _, _ => false
  let preEvCount := gSac0.events.size
  let gSacDone := gSac0.finishChosenSacrifices #[sacBearId]
  let noRedundantPendingNoneOk :=
    gSacDone.pending == .none &&
    !(gSacDone.events.extract preEvCount gSacDone.events.size).any (fun ev =>
      ev == .engine gSacDone.turnNumber (.pending .none) none)
  mustHold "2a.discLastContOk" discLastContOk &&
  mustHold "2.replay" (replayOk #[gDiscLastAfterLeave]) &&
  mustHold "2b.grimaOrderRandomOk" grimaOrderRandomOk &&
  mustHold "2.replay" (replayOk #[gGrimaAfterLeave]) &&
  mustHold "2c.orderBottomCleanupOk" orderBottomCleanupOk &&
  mustHold "2d.lookedBottomBatchOk" lookedBottomBatchOk &&
  mustHold "2.replay" (replayOk #[gOrdCleanAfterLeave]) &&
  mustHold "2.replay" (replayOk #[gLookedResolved]) &&
  mustHold "2e.noRedundantPendingNoneOk" noRedundantPendingNoneOk &&
  mustHold "2.replay" (replayOk #[gSacDone])

#guard
  -- 2f. `Core.applyBlackGateUnblockable` stamps `cause := some effCause` from `allocDelayedCause`:
  let gBg0 :=
    (gSac0.change (.pushContinuationFrame { resolvingContext := some (some sacBearId, p0) })).applyBlackGateUnblockable
      sacBearId p1
  let bgCauseOk :=
    gBg0.events.any fun ev =>
      match ev with
      | .rules _ (.continuousEffect (.created _ (.cantBeBlockedByPlayerUntilEot _ _))) (.oneShotEffect _ src ctrl) _ =>
        src == some sacBearId && ctrl == some p0
      | _ => false
  mustHold "2f.bgCauseOk" bgCauseOk &&
  mustHold "2.replay" (replayOk #[gBg0])

end Part5G43

end Phase28Item1EventAlignment

end Mtg.Engine.EventTests.Shard3
end

-- Consolidated from Part28d.lean
section
-- Merged from Part28j.lean
namespace Mtg.Engine.EventTests.Shard1_1
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/-! ### Phase 17 Regressions: interactive `.addMana` (*Lotus Cobra*, *Qo'noS Quartermaster*,
*Culber and Stamets, Star-Crossed*, multi-player with restriction/riders/`damageYou`),
multi-player `.reveal` (*Alexander, Ship's Fool*, *Ambassador K'Ehleyr*, interactive `count?`),
multi-player `.shuffle` without clobbering, *Captain Kathryn Janeway* LKI/empty-target/pause-safe
multi-creature `.explore`, interactive *Mabel, Bitter Recluse* & *Dathon, His Heart Open*,
`choice?` on non-`.put` counter ops and `sbaPaused` `.double`, *H.M.S. Bounty, Unlikely Timeship*
extra-turn power-up legality vs. forbidden extra turns, interactive `.optional [.behold _]`,
`!cantSacrificeObject` in `.collectPlayersChoice` + cause-preserving inlined sacrifice-each-beast,
cancelled `.chooseBranch` / `.afterChoosePileSplitter` never executing branch 0,
`canDefaultCastCard` / `defaultChoiceAction` / `answerChooseObjects` / `Leaving` parity,
`.putFromHand` pause parity, `resumeTriggerModesAfterLeave` `facedDilemma`, and `replayOk` -/
section Phase17Regressions

-- Block 1: Defect #21 — interactive player/counter/behold/explore/extra-turn/sacrifice-each ops.
namespace Part28cG3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 17 regression guard failed: {label}"

private def g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1

private def g3 : Game := emptyHand (g0.change (.addPlayer { id := p2, name := "Liliana" })) p2

private def crBear : CardDef := creature "P17 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def crOgre : CardDef := creature "P17 Ogre" (ManaCost.ofGeneric 5) #[.ogre] 5 5

private def crElf : CardDef := creature "P17 Elf" (ManaCost.ofGeneric 1) #[.elf] 1 1

private def crDragon : CardDef := creature "P17 Dragon" (ManaCost.ofGeneric 4) #[.dragon] 4 4

private def crWhale : CardDef := creature "P17 Whale" (ManaCost.ofGeneric 4) #[CardSubtype.ofOracleD "Whale"] 4 4

private def enchDef : CardDef := { name := "P17 Ench", manaCost := ManaCost.ofGeneric 2, types := #[.enchantment] }

-- 1. Interactive `.addMana` color prompts:
-- (a) Live *Lotus Cobra*: Landfall prompts for color; choosing Blue (1) adds {U}, Red (3) adds {R}.
private def gCobra0 := addPermanent g0 lotusCobra p0 p0

private def cobraId := (gCobra0.permanentsOf p0).find? (·.name == lotusCobra.name) |>.get!.id

private def gCobraP := gCobra0.applyTriggeredAbility p0 lotusCobra.triggeredAbilities[0]! (some cobraId)

private def gCobraBlue := mustApply gCobraP p0 (.chooseMode 1)

private def gCobraRed := mustApply gCobraP p0 (.chooseMode 3)

-- (b) Live *Qo'noS Quartermaster*: attack trigger prompts for color and preserves `dontLoseUntilEot` across `emptyManaPools`.
private def gQon0 := addPermanent g0 qonosQuartermaster p0 p0

private def qonId := (gQon0.permanentsOf p0).find? (·.name == qonosQuartermaster.name) |>.get!.id

private def gQonP := gQon0.applyTriggeredAbility p0 qonosQuartermaster.triggeredAbilities[0]! (some qonId)

private def gQonGreen := mustApply gQonP p0 (.chooseMode 4)

private def gQonAfterStep := gQonGreen.emptyManaPools

-- (c) Live *Culber and Stamets, Star-Crossed*: mode 1 ("Add two mana of any one color") prompts and adds {B}{B}.
private def gCul0 := addPermanent g0 culberAndStametsStarCrossed p0 p0

private def culObj := (gCul0.permanentsOf p0).find? (·.name == culberAndStametsStarCrossed.name) |>.get!

private def gCulStack := gCul0.putTriggeredAbilityOnStack p0 culObj culberAndStametsStarCrossed.triggeredAbilities[0]! "enters"

private def gCulMode1 := mustApply gCulStack p0 (.chooseMode 1)

private def gCulPrompt := gCulMode1.resolveTop

private def gCulBlack := mustApply gCulPrompt p0 (.chooseMode 2)

-- (d) Multi-player `.addMana` with restriction, riders, and `damageYou`: prompts p0 then p1.
private def multiManaEff : Effect := {
  body := .player (.addMana (.matching .anyPlayer .any) {
    spec := .oneOf .anyColor (.const 1)
    restriction := some .artifactSpell
    damageYou := 1
  })
}

private def gMmP0 := g0.applyEffect p0 multiManaEff #[]

private def gMmP1 := mustApply gMmP0 p0 (.chooseMode 0) -- p0 picks white

private def gMmDone := mustApply gMmP1 p1 (.chooseMode 3) -- p1 picks red

-- 2. Multi-player `.reveal`:
-- (a) Live *Alexander, Ship's Fool*: 3 players reveal top card (MV 1, MV 5, MV 2), draw, and deal 5 damage to a random opponent.
private def gAlex0 :=
  insertObject
    (insertObject
      (insertObject (addPermanent g3 alexanderShipsFool p0 p0) crElf p0 (.library p0))
      crOgre p1 (.library p1))
    crBear p2 (.library p2)

private def alexId := (gAlex0.permanentsOf p0).find? (·.name == alexanderShipsFool.name) |>.get!.id

private def gAlexP := gAlex0.applyAbilityEffect p0 alexanderShipsFool.activatedAbilities[0]!.effect #[] (some alexId)

private def gAlexDone :=
  match gAlexP.pending with
  | .resolveRandom (.chooseIndex _) =>
    match gAlexP.supplyIndex 0 with
    | .ok g => g
    | .error e => panic! e
  | _ => gAlexP

-- (b) Live *Ambassador K'Ehleyr*: 3 players (2 nonlands, 1 land) -> 3 per-player revealed events + 2 +1/+1 counters.
private def gKeh0 :=
  insertObject
    (insertObject
      (insertObject (addPermanent g3 ambassadorKehleyr p0 p0) crBear p0 (.library p0))
      forest p1 (.library p1))
    crElf p2 (.library p2)

private def kehId := (gKeh0.permanentsOf p0).find? (·.name == ambassadorKehleyr.name) |>.get!.id

private def gKehDone := gKeh0.applyTriggeredAbility p0 ambassadorKehleyr.triggeredAbilities[0]! (some kehId)

-- (c) Interactive multi-player `count?` `.reveal` binds both chosen cards into enclosing `.bind`.
private def gRevInt0 :=
  insertObject (insertObject (insertObject (insertObject g0 crBear p0 (.hand p0)) crElf p0 (.hand p0))
    crOgre p1 (.hand p1)) crDragon p1 (.hand p1)

private def p0H0 := (gRevInt0.player p0).hand[0]!

private def p1H0 := (gRevInt0.player p1).hand[0]!

private def multiRevIntEff : Effect := {
  body := .bind ⟨0⟩
    (.player (.reveal (.matching .anyPlayer .any) (.inZones .yourHand .anyObject) (some (.exact (.const 1)))))
    (.life (.gain .you (.count (.stepObjects ⟨0⟩))))
}

private def gRevIntP0 := gRevInt0.applyEffect p0 multiRevIntEff #[]

private def gRevIntP1 := mustApply gRevIntP0 p0 (.choosePermanents #[p0H0])

private def gRevIntDone := mustApply gRevIntP1 p1 (.choosePermanents #[p1H0])

-- 3. Multi-player `.shuffle` without clobbering under `--norandom`:
private def gShuf0 :=
  insertObject (insertObject (insertObject (insertObject (insertObject (insertObject g3
    crBear p0 (.library p0)) crElf p0 (.library p0))
    crBear p1 (.library p1)) crElf p1 (.library p1))
    crBear p2 (.library p2)) crElf p2 (.library p2)

private def gShufP0 := gShuf0.applyEffect p0 { body := .player (.shuffle (.matching .anyPlayer .any)) } #[]

private def gShufP1 := mustApply gShufP0 p0 (.supplyOrder #[])

private def gShufP2 := mustApply gShufP1 p1 (.supplyOrder #[])

private def gShufDone := mustApply gShufP2 p2 (.supplyOrder #[])

-- 4. *Captain Kathryn Janeway* LKI `.triggerSubject` explore, empty non-self target no-op,
--    and pause-safe multi-creature explore preserving `interpCause`:
private def gJan0 := insertObject (insertObject (addPermanent g0 captainKathrynJaneway p0 p0) crBear p0 (.hand p0)) crOgre p0 (.library p0)

private def bearHandId := (gJan0.player p0).hand.back!

private def _sharedTuple69 := gJan0.putOntoBattlefield bearHandId p0 (cause := some testCause)
private def gJanEnt := _sharedTuple69.1
private def entBearId := _sharedTuple69.2

private def gJanStack := gJanEnt.receivePriority p0

private def gJanDead := gJanStack.destroyPermanent (gJanStack.object! entBearId) (cause := some testCause)

private def gJanRes := gJanDead.resolveTop -- crBear dead, LKI explores -> nonland Ogre offers graveyard choice; Janeway gets 0 counters!

private def gJanDecl := mustApply gJanRes p0 .accept -- put revealed Ogre into graveyard

-- Empty non-self target `.explore (.target 0)` does NOT fall back to `ctx.sourceId`:
private def gExpNoop0 := insertObject (addPermanent g0 crBear p0 p0) crOgre p0 (.library p0)

private def expSrcId := (gExpNoop0.permanentsOf p0)[0]!.id

private def gExpNoop := gExpNoop0.applyAbilityEffect p0 { body := .player (.explore (.target 0)) } #[] (some expSrcId)

-- Pause-safe multi-creature explore preserving `interpCause` (`oneShotEffectId` + `sourceId`):
private def gMultiExp0 :=
  insertObject (insertObject (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0)
    crOgre p0 (.library p0)) crDragon p0 (.library p0)

private def multiExpSrcId := (gMultiExp0.permanentsOf p0)[0]!.id

private def gMultiExpOrder := gMultiExp0.applyAbilityEffect p0
  { body := .bind ⟨0⟩
      (.player (.explore (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))))
      .noop }
  #[] (some multiExpSrcId)

private def gMultiExpP1 := mustApply gMultiExpOrder p0 (.choosePermanents #[multiExpSrcId])

private def gMultiExpP2 := mustApply gMultiExpP1 p0 .accept

private def gMultiExpDone := mustApply gMultiExpP2 p0 .accept

-- 5. Interactive counter modification:
-- (a) Live *Mabel, Bitter Recluse*: choose count & distinct counter kinds, simultaneous removal,
--     and rejecting under-`lo` `.decline`.
private def gMab0 := addPermanent (addPermanent g0 mabelBitterRecluse p0 p0) crBear p1 p1

private def mabId := (gMab0.permanentsOf p0).find? (·.name == mabelBitterRecluse.name) |>.get!.id

private def mabTgtId := (gMab0.permanentsOf p1).find? (·.name == crBear.name) |>.get!.id

private def gMabCnt := (gMab0.recordPutCounters mabTgtId .plusOnePlusOne 2 (some p0)).recordPutCounters mabTgtId .charge 2 (some p0)

private def gMabP0 := gMabCnt.applyTriggeredAbility p0 mabelBitterRecluse.triggeredAbilities[0]! (some mabId) #[.permanent mabTgtId]

private def gMabP1 := mustApply gMabP0 p0 (.chooseMode 0) -- pick first kind

private def gMabP2 := mustApply gMabP1 p0 (.chooseMode 1) -- pick second kind

private def gMabDone := mustApply gMabP2 p0 .decline -- stop at 2 removed (of up to 3)

-- (b) Live *Dathon, His Heart Open*: multi-kind `.putAnotherOfChosen` prompt.
private def gDat0 := addPermanent (addPermanent g0 dathonHisHeartOpen p0 p0) enchDef p0 p0

private def datId := (gDat0.permanentsOf p0).find? (·.name == dathonHisHeartOpen.name) |>.get!.id

private def datEnchId := (gDat0.permanentsOf p0).find? (·.name == enchDef.name) |>.get!.id

private def gDatCnt := (gDat0.recordPutCounters datEnchId .lore 1 (some p0)).recordPutCounters datEnchId .charge 1 (some p0)

private def gDatP := gDatCnt.applyAbilityEffect p0 dathonHisHeartOpen.activatedAbilities[0]!.effect #[.permanent datEnchId] (some datId)

private def datChargeIdx :=
  match gDatP.pending with
  | .resolutionChoice _ (.chooseOption (.counterModify _ ks (.putAnother _))) =>
    (ks.findIdx? (· == CounterKind.charge)).getD 0
  | _ => 0

private def gDatDone := mustApply gDatP p0 (.chooseMode datChargeIdx)

-- (c) `choice?` on non-`.put` counter op (`.remove`) and `sbaPaused` pause-safety on multi-kind `.double`.
private def gCntCh0 :=
  let g := addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0
  let bId := (g.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let eId := (g.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id
  (g.recordPutCounters bId .plusOnePlusOne 1 (some p0)).recordPutCounters eId .plusOnePlusOne 1 (some p0)

private def cntChElfId := (gCntCh0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id

private def gCntChP := gCntCh0.applyEffect p0
  { body := .permanent (.modifyCounters (.remove (some .plusOnePlusOne) (.exact (.const 1)))
      (.inZones .battlefield (.all #[.hasType .creature, .controlledBy .you]))
      (choice? := some { count := .exact (.const 1) })) } #[]

private def gCntChDone := mustApply gCntChP p0 (.choosePermanents #[cntChElfId])

-- `sbaPaused` multi-kind `.double`:
private def leyADef : CardDef := { name := "P17 LeyA", types := #[.enchantment] }

private def leyBDef : CardDef := { name := "P17 LeyB", types := #[.enchantment] }

private def gDblBase := addPermanent (addPermanent (addPermanent g0 leyADef p0 p0) leyBDef p0 p0) crBear p0 p0

private def pLeyA := (gDblBase.permanentsOf p0).find? (·.name == leyADef.name) |>.get!.id

private def pLeyB := (gDblBase.permanentsOf p0).find? (·.name == leyBDef.name) |>.get!.id

private def dblId := (gDblBase.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id

private def dblRidA : ReplacementId := { kind := .addNoncombatDamage, object := some pLeyA }

private def dblRidB : ReplacementId := { kind := .multiplyDamage, object := some pLeyB }

private def gDblSetup :=
  (((gDblBase.recordPutCounters dblId .plusOnePlusOne 2 (some p0)).recordPutCounters dblId .charge 3 (some p0)).createEffect
    (.replacement { id := dblRidA, source := some pLeyA, controller := some p0, affectedPlayer := p0,
                    kind := .addNoncombatDamage none 1 }) (cause := some testCause)).createEffect
    (.replacement { id := dblRidB, source := some pLeyB, controller := some p0, affectedPlayer := p0,
                    kind := .multiplyDamage none 2 }) (cause := some testCause)

private def gDblPaused :=
  (gDblSetup.change (.pending (.chooseReplacement p0 #[dblRidA, dblRidB]))).applyEffect p0
    { targets := .creature, body := .permanent (.modifyCounters (.double none) (.target 0)) }
    #[.permanent dblId]

private def gDblResumed := mustApply gDblPaused p0 (.chooseReplacement dblRidA)

-- 6. *H.M.S. Bounty, Unlikely Timeship* extra-turn power-up legality vs. forbidden extra turn:
private def gBounty0 :=
  insertObject (addPermanent (addPermanent g0 hmsBountyUnlikelyTimeship p0 p0) crWhale p0 p0)
    crBear p0 (.library p0)

private def bountyId := (gBounty0.permanentsOf p0).find? (·.name == hmsBountyUnlikelyTimeship.name) |>.get!.id

private def gBounty8 := gBounty0.recordPutCounters bountyId .charge 8 (some p0)

private def bountyTrig := (gBounty8.triggeredAbilities (gBounty8.object! bountyId))[1]!

private def gBountyQueued := gBounty8.applyTriggeredAbility p0 bountyTrig (some bountyId)

private def gBountyExtra := gBountyQueued.startNextTurnAndBegin

private def gKangQueued := g0.applyEffect p0
  { body := .turn (.extraTurn .you (some (.player (.forbidAbilityActivation .any .powerUp)))) } #[]

private def gKangExtra := gKangQueued.startNextTurnAndBegin

-- 7. Interactive `.optional [.behold _]`: choose permanent vs reveal hand card vs decline.
private def gBeh0 := insertObject (addPermanent g0 crDragon p0 p0) crDragon p0 (.hand p0)

private def behPermId := (gBeh0.permanentsOf p0).find? (·.name == crDragon.name) |>.get!.id

private def behHandId := (gBeh0.player p0).hand.back!

private def beholdEff : Effect := {
  body := .optional .you (some (CostSpec.ofItem (.behold .dragon)))
    (Instruction.drawFixed 1) (Instruction.gainLifeFixed 3)
}

private def gBehP := gBeh0.applyEffect p0 beholdEff #[]

private def gBehPerm := mustApply gBehP p0 (.choosePermanents #[behPermId])

private def gBehHand := mustApply gBehP p0 (.choosePermanents #[behHandId])

private def gBehDecl := mustApply gBehP p0 .decline

#guard
  let cobraOk :=
    (match gCobraP.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (gCobraBlue.player p0).manaPool.blue == 1 &&
    (gCobraBlue.player p0).manaPool.total == 1 &&
    (gCobraRed.player p0).manaPool.red == 1 &&
    (gCobraRed.player p0).manaPool.total == 1
  let qonosOk :=
    (match gQonP.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (gQonGreen.player p0).manaPool.green == 1 &&
    (gQonAfterStep.player p0).manaPool.green == 1
  let culberOk :=
    (match gCulPrompt.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (gCulBlack.player p0).manaPool.black == 2 &&
    (gCulBlack.player p0).manaPool.total == 2
  let multiManaOk :=
    (match gMmP0.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p0 | _ => false) &&
    (match gMmP1.pending with | .resolutionChoice q (.chooseOption (.color ..)) => q == p1 | _ => false) &&
    gMmDone.pending == .none &&
    (gMmDone.player p0).manaPool.restrictedEntries == #[(.colored .white, .artifactSpell)] &&
    (gMmDone.player p1).manaPool.restrictedEntries == #[(.colored .red, .artifactSpell)] &&
    (gMmDone.player p0).life == (g0.player p0).life - 1 &&
    (gMmDone.player p1).life == (g0.player p1).life - 1
  mustHold "p17_cobra" cobraOk &&
  mustHold "p17_qonos" qonosOk &&
  mustHold "p17_culber" culberOk &&
  mustHold "p17_multiMana" multiManaOk

#guard
  let alexPreIdx := gAlex0.events.size
  let alexRevPlayers :=
    (gAlexDone.events.extract alexPreIdx gAlexDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.revealed p _)) => some p | _ => none
  let alexOk :=
    alexRevPlayers == #[p0, p1, p2] &&
    (gAlexDone.player p0).hand.size == 1 &&
    (gAlexDone.player p1).hand.size == 1 &&
    (gAlexDone.player p2).hand.size == 1 &&
    ((gAlexDone.player p1).life == (gAlex0.player p1).life - 5 ||
     (gAlexDone.player p2).life == (gAlex0.player p2).life - 5)
  let kehPreIdx := gKeh0.events.size
  let kehRevPlayers :=
    (gKehDone.events.extract kehPreIdx gKehDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.revealed p _)) => some p | _ => none
  let kehleyrOk :=
    kehRevPlayers == #[p0, p1, p2] &&
    (gKehDone.player p0).hand.size == 1 &&
    (gKehDone.player p1).hand.size == 1 &&
    (gKehDone.player p2).hand.size == 1 &&
    (gKehDone.object! kehId).status.plusOnePlusOne == 2
  let multiRevIntOk :=
    (match gRevIntP0.pending with | .resolutionChoice q (.chooseObjects _) => q == p0 | _ => false) &&
    (match gRevIntP1.pending with | .resolutionChoice q (.chooseObjects _) => q == p1 | _ => false) &&
    gRevIntDone.pending == .none &&
    (gRevIntDone.player p0).life == (gRevInt0.player p0).life + 2
  mustHold "p17_alexander" alexOk &&
  mustHold "p17_kehleyr" kehleyrOk &&
  mustHold "p17_multiRevInt" multiRevIntOk

#guard
  let shufPreIdx := gShuf0.events.size
  let shufPlayers :=
    (gShufDone.events.extract shufPreIdx gShufDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.shuffled p _)) => some p | _ => none
  let multiShuffleOk :=
    gShufP0.pending == .resolveRandom (.shuffleLibrary p0) &&
    gShufP1.pending == .resolveRandom (.shuffleLibrary p1) &&
    gShufP2.pending == .resolveRandom (.shuffleLibrary p2) &&
    gShufDone.pending == .none &&
    shufPlayers == #[p0, p1, p2]
  let janId := (gJan0.permanentsOf p0).find? (·.name == captainKathrynJaneway.name) |>.get!.id
  let multiExpPre := gMultiExp0.events.size
  let multiExpRevCauses :=
    (gMultiExpDone.events.extract multiExpPre gMultiExpDone.events.size).filterMap fun e =>
      match e.change with | .rules (.player (.revealed _ _)) => e.cause? | _ => none
  let exploreOk :=
    (match gJanRes.pending with | .resolutionChoice q (.chooseBool _ _ _ _ (.exploreGraveyard _ (some _)) ..) => q == p0 | _ => false) &&
    (gJanDecl.object! janId).status.plusOnePlusOne == 0 &&
    (gJanDecl.player p0).graveyard.any (fun id => (gJanDecl.object! id).name == crOgre.name) &&
    gExpNoop.pending == .none &&
    (gExpNoop.object! expSrcId).status.plusOnePlusOne == 0 &&
    (match gMultiExpP1.pending with | .resolutionChoice q (.chooseBool _ _ _ _ (.exploreGraveyard ..) ..) => q == p0 | _ => false) &&
    (match gMultiExpP2.pending with | .resolutionChoice q (.chooseBool _ _ _ _ (.exploreGraveyard ..) ..) => q == p0 | _ => false) &&
    gMultiExpDone.pending == .none &&
    (gMultiExpDone.permanentsOf p0).all (·.status.plusOnePlusOne == 1) &&
    multiExpRevCauses.size == 2 &&
    multiExpRevCauses[0]! == multiExpRevCauses[1]! &&
    multiExpRevCauses.all (fun c => match c with | .oneShotEffect (some _) (some sid) (some ctrl) => sid == multiExpSrcId && ctrl == p0 | _ => false)
  mustHold "p17_multiShuffle" multiShuffleOk &&
  mustHold "p17_explore" exploreOk

#guard
  let mabTgtObj := gMabDone.object! mabTgtId
  -- Mandatory `lo := 2` rejects `.decline` with fewer than 2 chosen:
  let gMandRem0 := gMabCnt.applyEffect p0
    { targets := .creature
      body := .permanent (.modifyCounters (.remove none (.exact (.const 2))) (.target 0)) }
    #[.permanent mabTgtId]
  let mandDeclineRejected := !(gMandRem0.apply p0 .decline).isOk
  let counterOpsOk :=
    (match gMabP0.pending with | .resolutionChoice q (.chooseOption (.counterModify _ _ (.removeCounters 0 3 #[] _))) => q == p0 | _ => false) &&
    mabTgtObj.status.plusOnePlusOne == 1 &&
    mabTgtObj.status.charge == 1 &&
    mandDeclineRejected &&
    (match gDatP.pending with | .resolutionChoice q (.chooseOption (.counterModify _ _ (.putAnother _))) => q == p0 | _ => false) &&
    (gDatDone.object! datEnchId).status.charge == 2 &&
    (gDatDone.object! datEnchId).status.lore == 1 &&
    (match gCntChP.pending with | .resolutionChoice q (.chooseObjects _) => q == p0 | _ => false) &&
    (gCntChDone.object! cntChElfId).status.plusOnePlusOne == 0 &&
    gDblPaused.pending == .chooseReplacement p0 #[dblRidA, dblRidB] &&
    (gDblResumed.object! dblId).status.plusOnePlusOne == 4 &&
    (gDblResumed.object! dblId).status.charge == 6
  mustHold "p17_counterOps" counterOpsOk

#guard
  let extraTurnPowerUpOk :=
    gBountyExtra.activePlayer == p0 &&
    !gBountyExtra.powerUpsForbidden &&
    gKangExtra.activePlayer == p0 &&
    gKangExtra.powerUpsForbidden
  let behPreIdx := gBehP.events.size
  let behPermRevealed :=
    (gBehPerm.events.extract behPreIdx gBehPerm.events.size).any fun e =>
      match e.change with | .rules (.player (.revealed ..)) => true | _ => false
  let behHandRevealed :=
    (gBehHand.events.extract behPreIdx gBehHand.events.size).any fun e =>
      match e.change with | .rules (.player (.revealed p ids)) => p == p0 && ids == #[behHandId] | _ => false
  let beholdOk :=
    (match gBehP.pending with | .resolutionChoice q (.chooseObjects spec) => q == p0 && spec.candidates == #[behPermId, behHandId] | _ => false) &&
    (gBehPerm.beheldQualities p0).contains .dragon &&
    !behPermRevealed &&
    (gBehPerm.player p0).hand.size == (gBeh0.player p0).hand.size + 1 &&
    (gBehHand.beheldQualities p0).contains .dragon &&
    behHandRevealed &&
    (gBehHand.player p0).hand.size == (gBeh0.player p0).hand.size + 1 &&
    !(gBehDecl.beheldQualities p0).contains .dragon &&
    (gBehDecl.player p0).life == (gBeh0.player p0).life + 3
  mustHold "p17_extraTurnPowerUp" extraTurnPowerUpOk &&
  mustHold "p17_behold" beholdOk

#guard
  let replayOk (gs : Array Game) : Bool :=
    gs.all fun g => Game.replayEvents g.events == g
  -- 8. `!g.cantSacrificeObject` in `.collectPlayersChoice (.sacrificeCreatures ...)` +
  --    cause-preserving inlined `isSacEachBeast` (`ctx.sourceId` & `ctx.oneShotEffectId`):
  let cantSacDef : CardDef := {
    crBear with
    name := "P17 CantSac Bear"
    staticAbilities := #[.ruleModifying none (.player (.cantSacrifice .you (.hasType .creature)))]
  }
  let gNoSac0 := addPermanent (addPermanent g0 cantSacDef p0 p0) crBear p1 p1
  let noSacOppId := (gNoSac0.permanentsOf p1)[0]!.id
  let gNoSacP := gNoSac0.applyEffect p0 Effect.triggerEachPlayerSacrificesCreature #[]
  let gNoSacDone := mustApply gNoSacP p1 (.choosePermanents #[noSacOppId])
  let gSacBeast0 := addPermanent (addPermanent (addPermanent g0 crBear p0 p0) crElf p0 p0) crOgre p1 p1
  let beastSrcId := (gSacBeast0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let beastSacId := (gSacBeast0.permanentsOf p0).find? (·.name == crElf.name) |>.get!.id
  let beastOppId := (gSacBeast0.permanentsOf p1)[0]!.id
  let sacEachBeastEff : Effect := {
    body := .bind ⟨0⟩
      (.bind ⟨1⟩
        (.forEach (.eachPlayer .any) ⟨2⟩
          (.moveZone (.inZones .battlefield (.all #[.hasType .creature, .controlledBy (.ofExpr (.stepPlayers ⟨2⟩))]))
            .graveyard .sacrifice
            { choice? := some { chooser := .player (.stepPlayers ⟨2⟩), count := .exact (.const 1) } }))
        (.ifCond (.exists (.filter (.stepObjects ⟨1⟩) (.controlledBy .you)))
          (.create (.tokens .you (.const 1) .beast44trample))
          .noop))
      .noop
  }
  let sbPreIdx := gSacBeast0.events.size
  let gSbP0 := gSacBeast0.applyAbilityEffect p0 sacEachBeastEff #[] (some beastSrcId)
  let gSbP1 := mustApply gSbP0 p0 (.choosePermanents #[beastSacId])
  let gSbDone := mustApply gSbP1 p1 (.choosePermanents #[beastOppId])
  let sbSacCauses :=
    (gSbDone.events.extract sbPreIdx gSbDone.events.size).filterMap fun e =>
      match e.change with | .rules (.zone (.moved _ _ .battlefield (.graveyard _) .sacrifice ..)) => e.cause? | _ => none
  let sbTokCauses :=
    (gSbDone.events.extract sbPreIdx gSbDone.events.size).filterMap fun e =>
      match e.change with | .rules (.zone (.created _ _)) => e.cause? | _ => none
  let sacCollectOk :=
    (match gNoSacP.pending with | .resolutionChoice q (.chooseObjects sp) => q == p1 && sp.candidates == #[noSacOppId] | _ => false) &&
    gNoSacDone.pending == .none &&
    (gNoSacDone.permanentsOf p0).any (·.name == cantSacDef.name) &&
    (gNoSacDone.permanentsOf p1).isEmpty &&
    (match gSbP0.pending with | .resolutionChoice q (.chooseObjects _) => q == p0 | _ => false) &&
    (match gSbP1.pending with | .resolutionChoice q (.chooseObjects sp) => q == p1 && sp.candidates == #[beastOppId] | _ => false) &&
    gSbDone.pending == .none &&
    sbSacCauses.size == 2 &&
    sbSacCauses.all (fun c => match c with | .oneShotEffect (some _) (some sid) (some ctrl) => sid == beastSrcId && ctrl == p0 | _ => false) &&
    sbTokCauses.size == 1 &&
    sbTokCauses.all (fun c => match c with | .oneShotEffect (some _) (some sid) (some ctrl) => sid == beastSrcId && ctrl == p0 | _ => false)
  mustHold "p17_sacCollect" sacCollectOk &&
  mustHold "p17.block1.replay" (replayOk #[
    gCobraBlue, gCobraRed, gQonAfterStep, gCulBlack, gMmDone,
    gAlexDone, gKehDone, gRevIntDone, gShufDone,
    gJanDecl, gExpNoop, gMultiExpDone,
    gMabDone, gDatDone, gCntChDone, gDblResumed,
    gBountyExtra, gKangExtra, gBehPerm, gBehHand, gBehDecl,
    gNoSacDone, gSbDone
  ])

-- Block 2: Defect #22 — cancelled `.chooseBranch` / `.afterChoosePileSplitter`,
-- `canDefaultCastCard`, `defaultChoiceAction`, `answerChooseObjects`, `Leaving`,
-- `.putFromHand` pause parity, and `resumeTriggerModesAfterLeave` `facedDilemma`.

end Part28cG3

namespace Part28cG4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def p2 : PlayerId := ⟨2⟩

private def mustHold (label : String) (ok : Bool) : Bool :=
  if ok then true else panic! s!"Phase 17 block 2 regression guard failed: {label}"

private def replayOk (gs : Array Game) : Bool :=
  gs.all fun g => Game.replayEvents g.events == g

private def g0 : Game := emptyHand (emptyHand miniAfterDraw p0) p1

private def g3 : Game := emptyHand (g0.change (.addPlayer { id := p2, name := "Liliana" })) p2

private def crBear : CardDef := creature "P17B Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def crZero : CardDef := creature "P17B Zero" ManaCost.empty #[.kobold] 0 1

private def artDef : CardDef := { name := "P17B Relic", manaCost := ManaCost.ofGeneric 2, types := #[.artifact] }

private def eqDef : CardDef := { name := "P17B Sword", manaCost := ManaCost.ofGeneric 1, types := #[.artifact], subtypes := #[.equipment] }

#guard
  -- 9. Cancelled `.chooseBranch` and `.afterChoosePileSplitter` never execute branch 0:
  let gBrEmpty0 :=
    g3.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }, queue := #[]
        stack := #[.chooseBranch #[Instruction.gainLifeFixed 9, Instruction.drawFixed 1] false]
      }),
      .pending (.resolutionChoice p0 (.chooseOption (.mode (.interp false "top" none false 0 none) #[] "choose a mode")))
    ]
  let gBrEmptyDecl := mustApply gBrEmpty0 p0 .decline
  let gBrLeave0 :=
    g3.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }, queue := #[]
        stack := #[.chooseBranch #[Instruction.gainLifeFixed 9, Instruction.drawFixed 1] false]
      }),
      .pending (.resolutionChoice p0 (.chooseOption (.mode (.interp false "top" none false 0 (some p1)) #[0, 1] "choose a mode")))
    ]
  let gBrLeaveDone := gBrLeave0.concede p1
  let gSplitLeave0 :=
    g3.changes #[
      .pushContinuationFrame {},
      .pushTask (.interp {
        ctx := { controller := p0 }, queue := #[Instruction.gainLifeFixed 2]
        stack := #[.afterChoosePileSplitter p0 #[] (.hand .owner) .graveyard testCause none]
      }),
      .pending (.resolutionChoice p0 (.chooseOption (.player #[p1] none "choose an opponent")))
    ]
  let gSplitLeaveDone := gSplitLeave0.concede p1
  let cancelBranchOk :=
    gBrEmptyDecl.pending == .none &&
    (gBrEmptyDecl.player p0).life == (g3.player p0).life &&
    gBrLeaveDone.pending == .none &&
    (gBrLeaveDone.player p0).life == (g3.player p0).life &&
    gSplitLeaveDone.pending == .none &&
    (gSplitLeaveDone.player p0).life == (g3.player p0).life + 2
  -- 10. `canDefaultCastCard` vs `validateResolutionCast` parity (`.multiFreeCopies` `isFree`,
  --     `castsLeft == 0`, negative `maxManaValue?`):
  let gCast0 := insertObject (insertObject g0 crBear p0 .exile) crZero p0 .exile
  let exBearId := (gCast0.objects.filter (fun o => o.zone == .exile && o.name == crBear.name))[0]!.id
  let exZeroId := (gCast0.objects.filter (fun o => o.zone == .exile && o.name == crZero.name))[0]!.id
  let freeCopiesSpec : ResolutionCastSpec := {
    eligible := #[exBearId], withoutPaying := false, cleanup := .multiFreeCopies 5 1
  }
  let zeroCastsLeftSpec : ResolutionCastSpec := {
    eligible := #[exZeroId], withoutPaying := true, cleanup := .multiFreeCopies 5 0
  }
  let negMvSpec : ResolutionCastSpec := {
    eligible := #[exZeroId], withoutPaying := true, maxManaValue? := some (-1)
  }
  let castParityOk :=
    (match gCast0.defaultChoiceAction p0 (.castDuringResolution freeCopiesSpec) with | .cast id => id == exBearId | _ => false) &&
    (match gCast0.defaultChoiceAction p0 (.castDuringResolution zeroCastsLeftSpec) with | .decline => true | _ => false) &&
    (match gCast0.defaultChoiceAction p0 (.castDuringResolution negMvSpec) with | .decline => true | _ => false)
  -- 11. `defaultChoiceAction` & `Leaving` parity:
  -- (a) LKI `.createTokenCopy` candidate:
  let gLkiTok0 := addPermanent g0 crBear p0 p0
  let lkiSrcId := (gLkiTok0.permanentsOf p0)[0]!.id
  let (gLkiTok1, _) := gLkiTok0.move lkiSrcId .exile none (cause := some testCause)
  let lkiCopySpec : ObjectChoiceSpec := {
    candidates := #[lkiSrcId], prompt := "choose a creature to copy",
    policy := .range 1 1 false, defaultPick := .first 1,
    action := .createTokenCopy #[] 1 false false none #[] (some testCause) none #[]
  }
  let lkiTokOk :=
    match gLkiTok1.defaultChoiceAction p0 (.chooseObjects lkiCopySpec) with
    | .choosePermanents ids => ids == #[lkiSrcId]
    | _ => false
  mustHold "p17_cancelBranch" cancelBranchOk &&
  mustHold "p17.block2.replay" (replayOk #[gBrEmptyDecl]) &&
  mustHold "p17.block2.replay" (replayOk #[gBrLeaveDone]) &&
  mustHold "p17.block2.replay" (replayOk #[gSplitLeaveDone]) &&
  mustHold "p17_castParity" castParityOk &&
  mustHold "p17_lkiTok" lkiTokOk

#guard
  -- (b) `.agentArtifactOrLastHand` respects `spec.candidates` and `!cantSacrificeObject`:
  let cantSacArtDef : CardDef := {
    artDef with
    name := "P17B Locked Relic"
    staticAbilities := #[.ruleModifying none (.player (.cantSacrifice .you (.hasType .artifact)))]
  }
  let gArtHand0 := insertObject (insertObject (addPermanent g0 cantSacArtDef p0 p0) crBear p0 (.hand p0)) crZero p0 (.hand p0)
  let lockedArtId := (gArtHand0.permanentsOf p0)[0]!.id
  let handFirstId := (gArtHand0.player p0).hand[0]!
  let handLastId := (gArtHand0.player p0).hand[1]!
  let artHandSpec : ObjectChoiceSpec := {
    candidates := #[lockedArtId, handFirstId] -- excludes `handLastId`, and `lockedArtId` cannot be sacrificed
    prompt := "sacrifice an artifact or discard a card"
    policy := .range 1 1 false, defaultPick := .agentArtifactOrLastHand, action := .resumeInterp
  }
  let artHandOk :=
    (match gArtHand0.defaultChoiceAction p0 (.chooseObjects artHandSpec) (forAgent := true) with
     | .discard id => id == handFirstId
     | _ => false) &&
    handFirstId != handLastId
  -- (c) `.attackTarget` empty-opts fallback + `p != q` leave pruning of `remaining`:
  let gAtk0 := addPermanent (addPermanent g3 crBear p0 p0) crZero p1 p1
  let atk0Id := (gAtk0.permanentsOf p0)[0]!.id
  let atk1Id := (gAtk0.permanentsOf p1)[0]!.id
  let gAtkEmpty := gAtk0.defaultChoiceAction p0 (.chooseOption (.attackTarget #[atk0Id] false testCause))
  let gAtkMarked := (gAtk0.markAttacking atk0Id (some (.player p2))).markAttacking atk1Id (some (.player p2))
  let gAtkLeave :=
    (gAtkMarked.change (.pending (.resolutionChoice p0 (.chooseOption (.attackTarget #[atk1Id, atk0Id] false testCause))))).concede p1
  let atkTargetOk :=
    (match gAtkEmpty with | .decline => true | _ => false) &&
    (match gAtkLeave.pending with
     | .resolutionChoice q (.chooseOption (.attackTarget rem false _)) => q == p0 && rem == #[atk0Id]
     | _ => false)
  -- (d) `.canAttachTo` (`eq.attachedTo != some hostId` + `maxCount`) & `.agentAll` (`maxCount`):
  let gEq0 := addPermanent (addPermanent (addPermanent (addPermanent g0 crBear p0 p0) eqDef p0 p0) eqDef p0 p0) eqDef p0 p0
  let hostId := (gEq0.permanentsOf p0).find? (·.name == crBear.name) |>.get!.id
  let eqs := ((gEq0.permanentsOf p0).filter (·.name == eqDef.name)).map (·.id)
  let gEq1 := gEq0.attachSourceTo (gEq0.object! eqs[0]!) (gEq0.object! hostId)
  let eqAttachSpec : ObjectChoiceSpec := {
    candidates := eqs, prompt := "attach up to 1", policy := .range 0 1 true,
    defaultPick := .canAttachTo hostId, action := .attachEquipment hostId none true, liveZone? := some .battlefield
  }
  let agentAllSpec : ObjectChoiceSpec := {
    candidates := eqs, prompt := "choose up to 2", policy := .range 0 2 true,
    defaultPick := .agentAll, action := .resumeInterp, liveZone? := some .battlefield
  }
  let attachAndAgentAllOk :=
    (match gEq1.defaultChoiceAction p0 (.chooseObjects eqAttachSpec) with
     | .choosePermanents ids => ids == #[eqs[1]!]
     | _ => false) &&
    (match gEq1.defaultChoiceAction p0 (.chooseObjects agentAllSpec) (forAgent := true) with
     | .choosePermanents ids => ids == #[eqs[0]!, eqs[1]!]
     | _ => false)
  mustHold "p17_artHand" artHandOk &&
  mustHold "p17_atkTarget" atkTargetOk &&
  mustHold "p17.block2.replay" (replayOk #[gAtkLeave]) &&
  mustHold "p17_attachAndAgentAll" attachAndAgentAllOk

#guard
  -- (e) `.discardChain` multi-player leave `policy` recomputation + multi-card `.discardOrType`:
  let gDc0 := insertObject (insertObject (insertObject g3 crBear p1 (.hand p1)) crBear p1 (.hand p1)) crZero p2 (.hand p2)
  let p1Hand := (gDc0.player p1).hand
  let gDcP := (gDc0.changes #[.pendingDiscardsLeft 2, .discardCountPerPlayer 2]).change
    (.pending (.resolutionChoice p1 (.chooseObjects {
      candidates := p1Hand, prompt := "discard 2 cards", policy := .range 2 2 false,
      defaultPick := .first 2, action := .discardChain #[p2] false 0 "", liveZone? := some .hand
    })))
  let gDcLeave := gDcP.concede p1
  let gDot0 := insertObject (insertObject (insertObject g0 crBear p0 (.hand p0)) crZero p0 (.hand p0)) crBear p0 (.hand p0)
  let dotH := (gDot0.player p0).hand
  let gDotP := (gDot0.change (.thirstDiscardsLeft 2)).change
    (.pending (.resolutionChoice p0 (.chooseObjects {
      candidates := dotH, prompt := "discard 2 cards unless artifact", policy := .discardOrType 2 .artifact,
      defaultPick := .first 2, action := .discardChain #[] false 0 "", liveZone? := some .hand
    })))
  let gDotDone := mustApply gDotP p0 (.choosePermanents #[dotH[0]!, dotH[1]!])
  let discardChainOk :=
    (match gDcLeave.pending with
     | .resolutionChoice q (.chooseObjects spec) =>
       q == p2 && spec.policy == .range 1 1 false && spec.candidates.size == 1
     | _ => false) &&
    gDotDone.pending == .none &&
    (gDotDone.player p0).hand.size == 1 &&
    (gDotDone.player p0).graveyard.size == 2
  -- (f) `.orderObjects` exiled-card leave filtering (`onTop := false`) & generic `liveZone?`:
  let gOrd0 := insertObject (insertObject (insertObject g3 crBear p0 .exile) crZero p0 .exile) crBear p1 .exile
  let p0Ex := (gOrd0.objects.filter (fun o => o.zone == .exile && o.owner == p0)).map (·.id)
  let p1Ex := (gOrd0.objects.filter (fun o => o.zone == .exile && o.owner == p1)).map (·.id)
  let gOrdLeave :=
    (gOrd0.change (.pending (.resolutionChoice p0 (.orderObjects (p0Ex ++ p1Ex) (.library p0) "order" false)))).concede p1
  let gLz0 :=
    let (g, stObj) := g0.allocObject crBear p0 .stack (some p0)
    let (g, cmdObj) := g.allocObject crZero p0 .command (some p0)
    let (g, outObj) := g.allocObject artDef p0 (.outside p0) none
    let g := insertObject g eqDef p0 (.library p0)
    (g, stObj.id, cmdObj.id, outObj.id, (g.player p0).library.back!)
  let lzCheck (zk : ZoneKind) (id : ObjectId) : Bool :=
    gLz0.1.liveObjectCandidates p0 {
      candidates := #[id], prompt := "", policy := .range 1 1 false, action := .resumeInterp, liveZone? := some zk
    } == #[id]
  let orderAndLiveZoneOk :=
    (match gOrdLeave.pending with
     | .resolutionChoice q (.orderObjects ids _ _ false) => q == p0 && ids == p0Ex
     | _ => false) &&
    lzCheck .stack gLz0.2.1 &&
    lzCheck .command gLz0.2.2.1 &&
    lzCheck .outside gLz0.2.2.2.1 &&
    lzCheck .library gLz0.2.2.2.2
  mustHold "p17_discardChain" discardChainOk &&
  mustHold "p17.block2.replay" (replayOk #[gDcLeave]) &&
  mustHold "p17.block2.replay" (replayOk #[gDotDone]) &&
  mustHold "p17_orderAndLiveZone" orderAndLiveZoneOk &&
  mustHold "p17.block2.replay" (replayOk #[gOrdLeave])

#guard
  -- (g) `.putFromHand` pause parity (`isArtifact` log + ETB triggers after CR 616.1 pause):
  let shockArtEtbDef : CardDef := {
    name := "P17B Shock Relic"
    manaCost := ManaCost.ofGeneric 2
    types := #[.artifact]
    staticAbilities := #[.entersTappedUnlessPayLife 2]
    triggeredAbilities := #[TriggeredAbility.mkTrigger .thisEnters (Effect.gainLife 4)]
  }
  let gPut0 := insertObject g0 shockArtEtbDef p0 (.hand p0)
  let putHandId := (gPut0.player p0).hand.back!
  let gPutP := gPut0.change (.pending (.resolutionChoice p0 (.chooseObjects {
    candidates := #[putHandId], prompt := "may put an artifact from hand",
    policy := .range 0 1 true, action := .putFromHand false true, liveZone? := some .hand
  })))
  let gPutRepl := mustApply gPutP p0 (.choosePermanents #[putHandId])
  let gPutResumed := (mustApply gPutRepl p0 .decline).receivePriority p0
  let gPutResolved := gPutResumed.resolveTop
  let putFromHandPauseOk :=
    (match gPutRepl.pending with | .chooseReplacement q _ => q == p0 | _ => false) &&
    gPutResumed.log.any (fun s => mentions s "puts P17B Shock Relic onto the battlefield") &&
    gPutResumed.stack.size == 1 &&
    (gPutResolved.player p0).life == (gPut0.player p0).life + 4
  -- (h) `PostStep.resumeTriggerModesAfterLeave` emits `GameEvent.facedDilemma`:
  let modalLeaveTrig : TriggeredAbility := {
    word := .when
    pattern := .thisEnters
    effect := {
      body := .chooseModes {
        minModes := .const 1, maxModes := .const 2
        modes := #[
          Effect.gainLife 2,
          { targets := .ofDomain (.object .battlefield (.all #[.hasType .creature, .controlledBy .opponent])) (.exact 1)
            body := .permanent (.setTapped (.target 0) true) }
        ]
      }
    }
  }
  let modalSrcDef : CardDef := { crBear with name := "P17B Modal Src", triggeredAbilities := #[modalLeaveTrig] }
  let gMod0 := addPermanent (addPermanent g3 modalSrcDef p0 p0) crBear p1 p1
  let modSrcObj := (gMod0.permanentsOf p0).find? (·.name == modalSrcDef.name) |>.get!
  let gModStack := gMod0.putTriggeredAbilityOnStack p0 modSrcObj modalLeaveTrig "enters"
  let gModCh0 := mustApply gModStack p0 (.chooseMode 0)
  let modPreIdx := gModCh0.events.size
  let gModAfterLeave := gModCh0.concede p1
  let resumeDilemmaOk :=
    (gModAfterLeave.events.extract modPreIdx gModAfterLeave.events.size).any fun e =>
      match e.change with | .rules (.player (.facedDilemma q)) => q == p0 | _ => false
  mustHold "p17_putFromHandPause" putFromHandPauseOk &&
  mustHold "p17.block2.replay" (replayOk #[gPutResolved]) &&
  mustHold "p17_resumeDilemma" resumeDilemmaOk &&
  mustHold "p17.block2.replay" (replayOk #[gModAfterLeave])

end Part28cG4


end Phase17Regressions

end Mtg.Engine.EventTests.Shard1_1

-- Merged from Part28k.lean
namespace Mtg.Engine.EventTests.Shard1_2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 31 Regressions (Defect #38): APNAP multi-player `.scry`/`.surveil`/`.proliferate`/
`.discover`/`.shuffle` & guarded `fusedScryDraw?`, pause-safe `finishInspectLibraryRest`
`.shuffleIntoLibrary`, `.whileInZone` installation validation in `effectDurationStillValid`,
and CR 616.1 / `tempCopyUntilEot` / `sbaPaused` / APNAP `shuffleThen`-safe MBA conjure -/
section Phase31Regressions

namespace Part31G1

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩

private def g3Base : Game :=
  emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2

private def g2Base : Game :=
  emptyHand (emptyHand miniAfterDraw p0) p1

private def bearA : CardDef := creature "P31 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P31 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def elfA : CardDef := creature "P31 Elf A" (ManaCost.ofGeneric 1) #[.elf] 1 1
private def elfB : CardDef := creature "P31 Elf B" (ManaCost.ofGeneric 1) #[.elf] 1 1
private def bigOgre : CardDef := creature "P31 Ogre" (ManaCost.ofGeneric 6) #[.ogre] 6 6
private def landA : CardDef := { name := "P31 Plains", supertypes := #[.basic], types := #[.land], subtypes := #[.plains] }
private def landB : CardDef := { name := "P31 Island", supertypes := #[.basic], types := #[.land], subtypes := #[.island] }

private def mustApplyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Part31 apply failed: {e}"

private def withTurnOf (g : Game) (p : PlayerId) : Game :=
  g.record (GameEvent.turnBegan (g.turnNumber + 1) p false (cause := some (.gameRule .stepAdvance)))

private def clearLibrary (g : Game) (p : PlayerId) : Game :=
  (g.player p).library.foldl (fun g id => (g.move id .exile none (cause := some testCause)).1) g

private def pushOnTopOfLibrary (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
  cards.foldl (fun g c => insertObject g c p (.library p)) g

private def shuffledPlayersSince (g : Game) (startIdx : Nat) : Array PlayerId :=
  Id.run do
    let mut out : Array PlayerId := #[]
    for i in [startIdx:g.events.size] do
      match g.events[i]! with
      | .rules _ (.player (.shuffled p _)) _ _ => out := out.push p
      | _ => pure ()
    return out

#guard
  -- 1. Multi-player `.scry` + `.drawCards` (`fusedScryDraw?` guard) & departed-first-entry
  --    unfiltered `.ownerOf` in `fusedScryDraw?` + APNAP order on non-seat-0 active player.
  let g0 := withTurnOf g3Base p1 -- APNAP order: p1, p2, p0
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (pushOnTopOfLibrary g0 p0 #[bearA, elfA]) p1 #[bearB, elfB]) p2 #[bearA, elfA]
  let scryDrawEff : Effect := {
    body := .seq #[
      .player (.scry (.matching .anyPlayer .any) (.const 1)),
      .player (.drawCards (.matching .anyPlayer .any) (.const 1))
    ]
  }
  let gP1 := g0.applyEffect p0 scryDrawEff #[]
  let p1PendingOk := match gP1.pending with | .scry q 1 _ => q == p1 | _ => false
  let p1Top := (gP1.player p1).library.back!
  let gP2 := mustApply gP1 p1 (.scry #[] #[p1Top])
  let p2PendingOk := match gP2.pending with | .scry q 1 _ => q == p2 | _ => false
  let p2Top := (gP2.player p2).library.back!
  let gP0 := mustApply gP2 p2 (.scry #[p2Top] #[])
  let p0PendingOk := match gP0.pending with | .scry q 1 _ => q == p0 | _ => false
  let p0Top := (gP0.player p0).library.back!
  let gDone := mustApply gP0 p0 (.scry #[p0Top] #[])
  -- Also check unfiltered `.ownerOf` with departed first object + living second object:
  -- `fusedScryDraw?` must filter `g.stillInGame` so it fuses on the living owner (`p1`) rather than
  -- selecting departed `p2` and dropping `p1`.
  let gDep0 := pushOnTopOfLibrary g3Base p1 #[elfA, elfB]
  let gDep1 := gDep0.concede p2
  let gDep2 := insertObject (insertObject gDep1 bearA p2 .exile) bearB p1 .exile
  let depScryDrawEff : Effect := {
    body := .seq #[
      .player (.scry (.ownerOf (.inZones .exile .anyObject)) (.const 1)),
      .player (.drawCards (.ownerOf (.inZones .exile .anyObject)) (.const 1))
    ]
  }
  let gDepScry := gDep2.applyEffect p0 depScryDrawEff #[]
  let depPendingOk := match gDepScry.pending with | .scry q 1 _ => q == p1 | _ => false
  let depTop := (gDepScry.player p1).library.back!
  let gDepDone := mustApply gDepScry p1 (.scry #[depTop] #[])
  let ok :=
    p1PendingOk && p2PendingOk && p0PendingOk &&
    gDone.pending == .none &&
    (gDone.player p1).hand.size == 1 &&
    (gDone.player p2).hand.size == 1 &&
    (gDone.player p0).hand.size == 1 &&
    (gDone.followMovedToZone? p1Top (· == .hand p1)).isNone &&
    (gDone.followMovedToZone? p2Top (· == .hand p2)).isSome &&
    (gDone.followMovedToZone? p0Top (· == .hand p0)).isSome &&
    depPendingOk &&
    gDepDone.pending == .none &&
    (gDepDone.player p1).hand.size == 1 &&
    (gDepDone.followMovedToZone? depTop (· == .hand p1)).isSome
  mustHold "p31_multiPlayerScryDraw" ok &&
  mustHold "p31_multiPlayerScryDraw.replay" (replayOk #[gP1, gP2, gP0, gDone, gDepScry, gDepDone])

#guard
  -- 2. Multi-player APNAP `.surveil` (non-seat-0 active player `p1` → APNAP order `p1, p2, p0`).
  let g0 := withTurnOf g3Base p1
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (pushOnTopOfLibrary g0 p0 #[bearA]) p1 #[bearB]) p2 #[elfA]
  let surveilEff : Effect := {
    body := .player (.surveil (.matching .anyPlayer .any) (.const 1))
  }
  let gP1 := g0.applyEffect p0 surveilEff #[]
  let p1Ok := match gP1.pending with | .surveil q 1 _ => q == p1 | _ => false
  let c1 := (gP1.player p1).library.back!
  let gP2 := mustApply gP1 p1 (.surveil #[] #[c1])
  let p2Ok := match gP2.pending with | .surveil q 1 _ => q == p2 | _ => false
  let c2 := (gP2.player p2).library.back!
  let gP0 := mustApply gP2 p2 (.surveil #[c2] #[])
  let p0Ok := match gP0.pending with | .surveil q 1 _ => q == p0 | _ => false
  let c0 := (gP0.player p0).library.back!
  let gDone := mustApply gP0 p0 (.surveil #[] #[c0])
  let ok :=
    p1Ok && p2Ok && p0Ok &&
    gDone.pending == .none &&
    (gDone.player p1).graveyard.any (fun id => (gDone.findObject? id).any (·.name == bearB.name)) &&
    (gDone.player p2).graveyard.isEmpty &&
    (gDone.player p2).library.back? == some c2 &&
    (gDone.player p0).graveyard.any (fun id => (gDone.findObject? id).any (·.name == bearA.name))
  mustHold "p31_multiPlayerSurveilApnap" ok &&
  mustHold "p31_multiPlayerSurveilApnap.replay" (replayOk #[gP1, gP2, gP0, gDone])

#guard
  -- 3. Multi-player APNAP `.proliferate` (`tgtOnly? = none`) AND departed-player skipping
  --    (never opening `Pending.chooseProliferate` for a departed player).
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0
  let g0 := addPermanent g0 bearA p0 p0
  let bearId := (g0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let g0 := g0.putCountersCore bearId .plusOnePlusOne 1 (cause := some testCause)
  let prolifAll : Effect := {
    body := .player (.proliferate (.matching .anyPlayer .any) (.const 1) none)
  }
  let gP1 := g0.applyEffect p0 prolifAll #[]
  let p1Ok := match gP1.pending with | .chooseProliferate q 1 => q == p1 | _ => false
  let gP2 := mustApply gP1 p1 (.targets #[.permanent bearId])
  let p2Ok := match gP2.pending with | .chooseProliferate q 1 => q == p2 | _ => false
  let gP0 := mustApply gP2 p2 (.targets #[.permanent bearId])
  let p0Ok := match gP0.pending with | .chooseProliferate q 1 => q == p0 | _ => false
  let gDone := mustApply gP0 p0 (.targets #[.permanent bearId])
  -- Departed player via unfiltered `.ownerOf`: put a card owned by departed `p2` BEFORE a card
  -- owned by living `p1` in exile so `[0]?` would have hit departed `p2`.
  let gDep0 := addPermanent g3Base bearA p0 p0
  let gDep1 := gDep0.concede p2
  let gDep2 := insertObject (insertObject gDep1 bearB p2 .exile) elfA p1 .exile
  let depBearId := (gDep2.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let gDep2 := gDep2.putCountersCore depBearId .plusOnePlusOne 1 (cause := some testCause)
  let prolifExileOwners : Effect := {
    body := .player (.proliferate (.ownerOf (.inZones .exile .anyObject)) (.const 1) none)
  }
  let gDepOnly := (insertObject gDep1 bearB p2 .exile).applyEffect p0 prolifExileOwners #[]
  let depOnlyNoPrompt := gDepOnly.pending == .none
  let gDepPrompt := gDep2.applyEffect p0 prolifExileOwners #[]
  let depOnlyP1Ok := match gDepPrompt.pending with | .chooseProliferate q 1 => q == p1 | _ => false
  let gDepDone := mustApply gDepPrompt p1 (.targets #[.permanent depBearId])
  let ok :=
    p1Ok && p2Ok && p0Ok &&
    gDone.pending == .none &&
    (gDone.object! bearId).status.counterCount .plusOnePlusOne == 4 &&
    depOnlyNoPrompt &&
    depOnlyP1Ok &&
    gDepDone.pending == .none &&
    (gDepDone.object! depBearId).status.counterCount .plusOnePlusOne == 2
  mustHold "p31_multiPlayerAndDepartedProliferate" ok &&
  mustHold "p31_multiPlayerAndDepartedProliferate.replay" (replayOk #[gP1, gP2, gP0, gDone, gDepOnly, gDepPrompt, gDepDone])

#guard
  -- 4. Multi-player APNAP `.discover` with missed-bottom random ordering and hand fallback.
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0
  let g0 := clearLibrary (clearLibrary (clearLibrary g0 p0) p1) p2
  -- Top of library is the LAST inserted card:
  -- p1 library (bottom -> top): [elfA (MV1, hit), landA (miss), bigOgre (miss)]
  -- p2 library (bottom -> top): [elfB (MV1, hit), landB (miss)]
  -- p0 library (bottom -> top): [bearA (MV2, hit)]
  let g0 := pushOnTopOfLibrary g0 p1 #[elfA, landA, bigOgre]
  let g0 := pushOnTopOfLibrary g0 p2 #[elfB, landB]
  let g0 := pushOnTopOfLibrary g0 p0 #[bearA]
  let discEff : Effect := {
    body := .player (.discover (.matching .anyPlayer .any) (.const 2))
  }
  let gP1Cast := g0.applyEffect p0 discEff #[]
  let p1CastOk := match gP1Cast.pending with | .resolutionChoice q (.castDuringResolution _) => q == p1 | _ => false
  -- p1 declines free cast -> elfA goes to p1's hand, then p1 has 2 missed cards needing random order!
  let gP1Rand := mustApplyRaw gP1Cast p1 .decline
  let (p1RandOk, p1Missed) :=
    match gP1Rand.pending with
    | .resolveRandom (.orderInto ids (.library q) _) => (q == p1 && ids.size == 2, ids)
    | _ => (false, #[])
  -- Supply p1's missed-card bottom order -> now p2's discover prompt opens!
  let gP2Cast := mustApplyRaw gP1Rand p1 (.supplyOrder p1Missed)
  let p2CastOk := match gP2Cast.pending with | .resolutionChoice q (.castDuringResolution _) => q == p2 | _ => false
  -- p2 declines free cast -> elfB goes to p2's hand, 1 missed card auto-bottomed -> p0's discover prompt opens!
  let gP0Cast := mustApplyRaw gP2Cast p2 .decline
  let p0CastOk := match gP0Cast.pending with | .resolutionChoice q (.castDuringResolution _) => q == p0 | _ => false
  let gDone := mustApplyRaw gP0Cast p0 .decline
  let ok :=
    p1CastOk && p1RandOk && p2CastOk && p0CastOk &&
    gDone.pending == .none &&
    (gDone.player p1).hand.any (fun id => (gDone.findObject? id).any (·.name == elfA.name)) &&
    (gDone.player p1).library.size == 2 &&
    (gDone.player p2).hand.any (fun id => (gDone.findObject? id).any (·.name == elfB.name)) &&
    (gDone.player p2).library.size == 1 &&
    (gDone.player p0).hand.any (fun id => (gDone.findObject? id).any (·.name == bearA.name))
  mustHold "p31_multiPlayerDiscoverApnap" ok &&
  mustHold "p31_multiPlayerDiscoverApnap.replay" (replayOk #[gP1Cast, gP1Rand, gP2Cast, gP0Cast, gDone])

#guard
  -- 5. Multi-player APNAP `.shuffle` when non-seat-0 player `p1` is active:
  --    prompts in APNAP order `[p1, p2, p0]` and emits `GameEvent.shuffled` for every living player.
  let g0 := withTurnOf g3Base p1
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (pushOnTopOfLibrary g0 p0 #[bearA, elfA]) p1 #[bearB, elfB]) p2 #[landA, landB]
  let startIdx := g0.events.size
  let shufEff : Effect := {
    body := .player (.shuffle (.matching .anyPlayer .any))
  }
  let gS1 := g0.applyEffect p0 shufEff #[]
  let s1Ok := match gS1.pending with | .resolveRandom (.shuffleLibrary q) => q == p1 | _ => false
  let gS2 := mustApply gS1 p1 (.supplyOrder (gS1.player p1).library)
  let s2Ok := match gS2.pending with | .resolveRandom (.shuffleLibrary q) => q == p2 | _ => false
  let gS3 := mustApply gS2 p2 (.supplyOrder (gS2.player p2).library)
  let s3Ok := match gS3.pending with | .resolveRandom (.shuffleLibrary q) => q == p0 | _ => false
  let gDone := mustApply gS3 p0 (.supplyOrder (gS3.player p0).library)
  let shuffledOrder := shuffledPlayersSince gDone startIdx
  let ok :=
    s1Ok && s2Ok && s3Ok &&
    gDone.pending == .none &&
    shuffledOrder == #[p1, p2, p0]
  mustHold "p31_multiPlayerShuffleApnap" ok &&
  mustHold "p31_multiPlayerShuffleApnap.replay" (replayOk #[gS1, gS2, gS3, gDone])

#guard
  -- 6. `finishInspectLibraryRest` `.shuffleIntoLibrary` under CR 616.1 replacement pause:
  --    moving card 1 pauses on `Pending.chooseReplacement` BEFORE card 2 moves to library or
  --    shuffle runs; after resolving the choice, card 2 moves into library and shuffle completes.
  let g0 := pushOnTopOfLibrary g2Base p0 #[landA, landB]
  let g0 := insertObject (insertObject g0 bearA p0 .stack (some p0)) bearB p0 .exile
  let id1 := (g0.objects.find? (·.name == bearA.name)).get!.id
  let id2 := (g0.objects.find? (·.name == bearB.name)).get!.id
  let ridA : ReplacementId := { kind := .flashbackExile, object := some id1 }
  let ridB : ReplacementId := { kind := .beamMeUpExile, object := some id1 }
  let g1 :=
    (g0.createEffect (.replacement {
        id := ridA, source := some id1, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfStackLeave (some id1) }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridB, source := some id1, controller := some p0, affectedPlayer := p0,
        kind := .exileInsteadOfStackLeave (some id1) }) (cause := some testCause)
  let startIdx := g1.events.size
  let gPaused := g1.finishInspectLibraryRest p0 .shuffleIntoLibrary #[id1, id2] testCause
  -- While paused on card 1's CR 616.1 replacement choice, card 2 is STILL in exile and no shuffle occurred!
  let pausedOk :=
    (match gPaused.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridA && cs.contains ridB
     | _ => false) &&
    (gPaused.findObject? id2).any (·.zone == .exile) &&
    (shuffledPlayersSince gPaused startIdx).isEmpty
  let gAfterRepl := mustApplyRaw gPaused p0 (.chooseReplacement ridA)
  -- Card 1 was exiled by replacement, card 2 moved into p0's library, and now shuffleLibrary prompt is open!
  let shufOpenOk :=
    (match gAfterRepl.pending with | .resolveRandom (.shuffleLibrary q) => q == p0 | _ => false) &&
    (gAfterRepl.followMovedToZone? id1 (· == .exile)).isSome &&
    (gAfterRepl.followMovedToZone? id2 (· == .library p0)).isSome
  let gDone := mustApplyRaw gAfterRepl p0 (.supplyOrder (gAfterRepl.player p0).library)
  let ok :=
    pausedOk && shufOpenOk &&
    gDone.pending == .none &&
    shuffledPlayersSince gDone startIdx == #[p0]
  mustHold "p31_finishInspectLibraryRestShufflePause" ok &&
  mustHold "p31_finishInspectLibraryRestShufflePause.replay" (replayOk #[gPaused, gAfterRepl, gDone])

#guard
  -- 7. `.whileInZone oid z` installation validation in `effectDurationStillValid`:
  --    installing a `.whileInZone` continuous effect OR rule effect after `oid` is not in `z`
  --    installs neither effect and emits no resolution log; when `oid` IS in `z`, both install.
  let g0 := addPermanent (insertObject g2Base elfA p0 (.graveyard p0)) bearA p0 p0
  let srcGyId := (g0.objects.find? (·.name == elfA.name)).get!.id
  let tgtBearId := (g0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let contEff : Effect := {
    targets := TargetSpec.ofDomain (.object .battlefield (.hasType .creature))
    body := .installEffect (.applyContinuous (.whileInZone .this .exile) (.target 0) (.modifyPT (.const 2) (.const 2)))
  }
  let ruleEff : Effect := {
    targets := TargetSpec.ofDomain (.object .battlefield (.hasType .creature))
    body := .installEffect (.applyRule (.whileInZone .this .exile) (.player (.lifeTotalCantChange .you)))
  }
  -- (a) Source is in graveyard (NOT in exile): neither installs, zero new active effects or logs.
  let effCount0 := g0.activeEffects.size
  let logCount0 := g0.log.size
  let gSkip1 := g0.applyAbilityEffect p0 contEff #[.permanent tgtBearId] (some srcGyId)
  let gSkip2 := gSkip1.applyAbilityEffect p0 ruleEff #[.permanent tgtBearId] (some srcGyId)
  let skippedOk :=
    gSkip2.activeEffects.size == effCount0 &&
    gSkip2.log.size == logCount0 &&
    gSkip2.snapshotPT (gSkip2.object! tgtBearId) == (2, 2)
  -- (b) Source IS in exile: both install and take effect immediately.
  let (gEx0, srcExId) := g0.move srcGyId .exile none (cause := some testCause)
  let gInst1 := gEx0.applyAbilityEffect p0 contEff #[.permanent tgtBearId] (some srcExId)
  let gInst2 := gInst1.applyAbilityEffect p0 ruleEff #[.permanent tgtBearId] (some srcExId)
  let installedOk :=
    gInst2.activeEffects.size == gEx0.activeEffects.size + 2 &&
    gInst2.snapshotPT (gInst2.object! tgtBearId) == (4, 4) &&
    gInst2.activeEffects.any (fun (_, e) =>
      match e with
      | .playerRule _ .lifeCantChange (.whileInZone oid .exile) => oid == srcExId
      | _ => false)
  mustHold "p31_whileInZoneInstallValidation" (skippedOk && installedOk) &&
  mustHold "p31_whileInZoneInstallValidation.replay" (replayOk #[gSkip2, gInst2])

#guard
  -- 8. Conjured battlefield permanents under:
  --    (a) non-commuting CR 616.1 ETB replacement choices (`+1` vs `×2` counters) across 2 conjured cards,
  --        pausing card 2 cleanly while card 1's `Pending.chooseReplacement` is open;
  --    (b) `tempCopyUntilEot` (enters as a copy of a creature with haste until EOT with `isToken == false`,
  --        and reverts to the conjured printed card at EOT).
  let counterBearA : CardDef := {
    bearA with
    name := "P31 Counter Bear A"
    staticAbilities := #[.replacement none (.entersWithCounters .self .plusOnePlusOne (.const 1))]
  }
  let counterBearB : CardDef := {
    bearB with
    name := "P31 Counter Bear B"
    staticAbilities := #[.replacement none (.entersWithCounters .self .plusOnePlusOne (.const 1))]
  }
  let ridAdd : ReplacementId := { kind := .extraPlusOneCounter, object := some ⟨9001⟩, counterKind := some .plusOnePlusOne }
  let ridMult : ReplacementId := { kind := .multiplyCountersPut, object := some ⟨9002⟩, counterKind := some .plusOnePlusOne }
  let gC0 :=
    (g2Base.createEffect (.replacement {
        id := ridAdd, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridMult, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 0 2 }) (cause := some testCause)
  let (gCPause1, _) := gC0.conjureCards p0 #[counterBearA, counterBearB] .battlefield (cause := some testCause)
  -- Paused on card 1 BEFORE either card entered the battlefield:
  let cPause1Ok :=
    (match gCPause1.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridAdd && cs.contains ridMult
     | _ => false) &&
    !(gCPause1.permanentsOf p0).any (·.name == counterBearA.name) &&
    !(gCPause1.permanentsOf p0).any (·.name == counterBearB.name)
  -- Choose `+1` first on card 1 -> (1 + 1) * 2 = 4 counters, then card 2 pauses on its own choice!
  let gCPause2 := mustApply gCPause1 p0 (.chooseReplacement ridAdd)
  let cPause2Ok :=
    (match gCPause2.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridAdd && cs.contains ridMult
     | _ => false) &&
    (gCPause2.permanentsOf p0).any (fun o =>
      o.name == counterBearA.name && !o.printed.isToken && o.status.counterCount .plusOnePlusOne == 4) &&
    !(gCPause2.permanentsOf p0).any (·.name == counterBearB.name)
  -- Choose `×2` first on card 2 -> (1 * 2) + 1 = 3 counters!
  let gCDone := mustApply gCPause2 p0 (.chooseReplacement ridMult)
  let cDoneOk :=
    gCDone.pending == .none &&
    (gCDone.permanentsOf p0).any (fun o =>
      o.name == counterBearB.name && !o.printed.isToken && o.status.counterCount .plusOnePlusOne == 3)
  -- (b) `tempCopyUntilEot`: conjure a Cursed-Mirror-like artifact onto battlefield while `bigOgre` is present.
  let mirrorCard : CardDef := {
    name := "P31 Conjured Mirror"
    manaCost := ManaCost.ofGeneric 3
    types := #[.artifact]
    staticAbilities := #[
      .replacement none (.asEntersMayCopy { zones := .battlefield, pred := .hasType .creature }
        .untilEndOfTurn #[.addKeywords #[Keyword.haste]])
    ]
  }
  let gM0 := addPermanent g2Base bigOgre p0 p0
  let ogreId := (gM0.permanentsOf p0).find? (·.name == bigOgre.name) |>.get!.id
  let (gMPause, _) := gM0.conjureCards p0 #[mirrorCard] .battlefield (cause := some testCause)
  let copyChoice? : Option ReplacementId :=
    match gMPause.pending with
    | .chooseReplacement q cs =>
      if q == p0 then
        cs.find? (fun (rid : ReplacementId) =>
          match rid.kind with
          | .entersAsCopyCreatureUntilEot cid => cid == ogreId
          | _ => false)
      else none
    | _ => none
  let (mCopyOk, gMCopy, gMEot) :=
    match copyChoice? with
    | some rid =>
      let gCopied := mustApply gMPause p0 (.chooseReplacement rid)
      let conjured? := (gCopied.permanentsOf p0).find? (fun o => o.id != ogreId && o.printed.name == mirrorCard.name)
      let copiedOk :=
        match conjured? with
        | some obj =>
          gCopied.pending == .none &&
          !obj.printed.isToken &&
          gCopied.name obj == bigOgre.name &&
          gCopied.hasKeyword obj (· == Keyword.haste) &&
          gCopied.snapshotPT obj == (6, 6)
        | none => false
      let gCleared := gCopied.clearEOT
      let revertedOk :=
        match conjured?.bind (fun o => gCleared.findObject? o.id) with
        | some obj =>
          !obj.printed.isToken &&
          gCleared.name obj == mirrorCard.name &&
          !gCleared.hasKeyword obj (· == Keyword.haste) &&
          !gCleared.isCreature obj
        | none => false
      (copiedOk && revertedOk, gCopied, gCleared)
    | none => (false, gMPause, gMPause)
  mustHold "p31_conjureCr616AndTempCopy" (cPause1Ok && cPause2Ok && cDoneOk && mCopyOk) &&
  mustHold "p31_conjureCr616AndTempCopy.replay" (replayOk #[gCPause1, gCPause2, gCDone, gMPause, gMCopy, gMEot])

#guard
  -- 9. Multi-player `.conjure` with `shuffleAfter := true`:
  --    executes in APNAP order `[p1, p2, p0]` on `p1`'s turn, conjures into every living
  --    player's library, and emits `GameEvent.shuffled` for every living player without clobbering.
  let g0 := withTurnOf g3Base p1
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (pushOnTopOfLibrary g0 p0 #[landA, landB]) p1 #[landA, landB]) p2 #[landA, landB]
  let startIdx := g0.events.size
  let conjureShufEff : Effect := {
    body := .create (.conjure (.matching .anyPlayer .any) (.const 1) (.namedCard .moxRuby)
      (.library .owner .top) {} true)
  }
  let gP1 := g0.applyEffect p0 conjureShufEff #[]
  let p1ShufOk := match gP1.pending with | .resolveRandom (.shuffleLibrary q) => q == p1 | _ => false
  let gP2 := mustApply gP1 p1 (.supplyOrder (gP1.player p1).library)
  let p2ShufOk := match gP2.pending with | .resolveRandom (.shuffleLibrary q) => q == p2 | _ => false
  let gP0 := mustApply gP2 p2 (.supplyOrder (gP2.player p2).library)
  let p0ShufOk := match gP0.pending with | .resolveRandom (.shuffleLibrary q) => q == p0 | _ => false
  let gDone := mustApply gP0 p0 (.supplyOrder (gP0.player p0).library)
  let hasMoxRuby (g : Game) (p : PlayerId) : Bool :=
    (g.player p).library.any fun id =>
      (g.findObject? id).any (fun o => o.name == "Mox Ruby" && !o.printed.isToken && o.owner == p)
  let ok :=
    p1ShufOk && p2ShufOk && p0ShufOk &&
    gDone.pending == .none &&
    shuffledPlayersSince gDone startIdx == #[p1, p2, p0] &&
    hasMoxRuby gDone p1 && hasMoxRuby gDone p2 && hasMoxRuby gDone p0
  mustHold "p31_multiPlayerConjureShuffleApnap" ok &&
  mustHold "p31_multiPlayerConjureShuffleApnap.replay" (replayOk #[gP1, gP2, gP0, gDone])

#guard
  -- 10. Effect controller (`p1`) conceding during their own multi-player `.scry`, `.surveil`,
  --     and `.proliferate` as the last instruction (`isQueueEmpty == true`, `stack.size == 1`):
  --     `deliverInterpDecline` must preserve the loop frame so remaining living players (`p2`, `p0`)
  --     still take the action.
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0; p1 is ALSO effect controller!
  let g0 := pushOnTopOfLibrary (pushOnTopOfLibrary (pushOnTopOfLibrary g0 p0 #[bearA, elfA]) p1 #[bearB, elfB]) p2 #[landA, landB]
  -- (a) Scry: p1 controls and concedes while prompted -> p2 and p0 still scry.
  let scryEff : Effect := { body := .player (.scry (.matching .anyPlayer .any) (.const 1)) }
  let gScryP1 := g0.applyEffect p1 scryEff #[]
  let scryP1Ok := match gScryP1.pending with | .scry q 1 _ => q == p1 | _ => false
  let gScryP2 := mustApply gScryP1 p1 .concede
  let scryP2Ok := match gScryP2.pending with | .scry q 1 _ => q == p2 | _ => false
  let scryTop2 := (gScryP2.player p2).library.back!
  let gScryP0 := mustApply gScryP2 p2 (.scry #[] #[scryTop2])
  let scryP0Ok := match gScryP0.pending with | .scry q 1 _ => q == p0 | _ => false
  let scryTop0 := (gScryP0.player p0).library.back!
  let gScryDone := mustApply gScryP0 p0 (.scry #[] #[scryTop0])
  let scryOk :=
    scryP1Ok && scryP2Ok && scryP0Ok &&
    gScryDone.pending == .none &&
    (gScryDone.player p2).library[0]? == some scryTop2 &&
    (gScryDone.player p0).library[0]? == some scryTop0
  -- (b) Surveil: p1 controls and concedes while prompted -> p2 and p0 still surveil.
  let surveilEff : Effect := { body := .player (.surveil (.matching .anyPlayer .any) (.const 1)) }
  let gSurvP1 := g0.applyEffect p1 surveilEff #[]
  let survP1Ok := match gSurvP1.pending with | .surveil q 1 _ => q == p1 | _ => false
  let gSurvP2 := mustApply gSurvP1 p1 .concede
  let survP2Ok := match gSurvP2.pending with | .surveil q 1 _ => q == p2 | _ => false
  let survTop2 := (gSurvP2.player p2).library.back!
  let gSurvP0 := mustApply gSurvP2 p2 (.surveil #[] #[survTop2])
  let survP0Ok := match gSurvP0.pending with | .surveil q 1 _ => q == p0 | _ => false
  let survTop0 := (gSurvP0.player p0).library.back!
  let gSurvDone := mustApply gSurvP0 p0 (.surveil #[] #[survTop0])
  let survOk :=
    survP1Ok && survP2Ok && survP0Ok &&
    gSurvDone.pending == .none &&
    (gSurvDone.player p2).graveyard.any (fun id => (gSurvDone.findObject? id).any (·.name == landB.name)) &&
    (gSurvDone.player p0).graveyard.any (fun id => (gSurvDone.findObject? id).any (·.name == elfA.name))
  -- (c) Proliferate: p1 controls and concedes while prompted -> p2 and p0 still proliferate.
  let gPr0 := addPermanent g0 bearA p0 p0
  let prBearId := (gPr0.permanentsOf p0).find? (·.name == bearA.name) |>.get!.id
  let gPr0 := gPr0.putCountersCore prBearId .plusOnePlusOne 1 (cause := some testCause)
  let prolifEff : Effect := { body := .player (.proliferate (.matching .anyPlayer .any) (.const 1) none) }
  let gPrP1 := gPr0.applyEffect p1 prolifEff #[]
  let prP1Ok := match gPrP1.pending with | .chooseProliferate q 1 => q == p1 | _ => false
  let gPrP2 := mustApply gPrP1 p1 .concede
  let prP2Ok := match gPrP2.pending with | .chooseProliferate q 1 => q == p2 | _ => false
  let gPrP0 := mustApply gPrP2 p2 (.targets #[.permanent prBearId])
  let prP0Ok := match gPrP0.pending with | .chooseProliferate q 1 => q == p0 | _ => false
  let gPrDone := mustApply gPrP0 p0 (.targets #[.permanent prBearId])
  let prolifOk :=
    prP1Ok && prP2Ok && prP0Ok &&
    gPrDone.pending == .none &&
    (gPrDone.object! prBearId).status.counterCount .plusOnePlusOne == 3
  mustHold "p31_controllerConcedeDuringMultiPlayerLoops" (scryOk && survOk && prolifOk) &&
  mustHold "p31_controllerConcedeDuringMultiPlayerLoops.replay"
    (replayOk #[gScryP1, gScryP2, gScryP0, gScryDone, gSurvP1, gSurvP2, gSurvP0, gSurvDone, gPrP1, gPrP2, gPrP0, gPrDone])

#guard
  -- 11. Multi-player `.discover` inside `.bind` unions per-player discovered hit IDs
  --     (excluding missed exiles) across all players instead of keeping only the last player's hit.
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0
  let g0 := clearLibrary (clearLibrary (clearLibrary g0 p0) p1) p2
  -- p1 discovers elfA (MV 1) after 2 misses (bigOgre MV 6, landA MV 0);
  -- p2 discovers bearB (MV 2) after 1 miss (landB MV 0);
  -- p0 discovers elfB (MV 1) with 0 misses.
  -- Bound step objects must be all 3 hits (count = 3, sum MV = 1 + 2 + 1 = 4, excluding bigOgre MV 6).
  let g0 := pushOnTopOfLibrary g0 p1 #[elfA, landA, bigOgre]
  let g0 := pushOnTopOfLibrary g0 p2 #[bearB, landB]
  let g0 := pushOnTopOfLibrary g0 p0 #[elfB]
  let p0Life0 := (g0.player p0).life
  let p2Life0 := (g0.player p2).life
  let boundDiscEff : Effect := {
    body := .bind ⟨0⟩ (.player (.discover (.matching .anyPlayer .any) (.const 2)))
      (.seq #[
        .life (.gain .you (.count (.stepObjects ⟨0⟩))),
        .life (.gain (.ownerOf (.inZones { zones := #[.hand], owner := .any } (.named (.literal bearB.name))))
          (.aggregate .sum (.stat .manaValue) (.stepObjects ⟨0⟩)))
      ])
  }
  let gP1Cast := g0.applyEffect p0 boundDiscEff #[]
  let gP1Rand := mustApplyRaw gP1Cast p1 .decline
  let p1Missed :=
    match gP1Rand.pending with
    | .resolveRandom (.orderInto ids (.library _) _) => ids
    | _ => #[]
  let gP2Cast := mustApplyRaw gP1Rand p1 (.supplyOrder p1Missed)
  let gP0Cast := mustApplyRaw gP2Cast p2 .decline
  let gDone := mustApplyRaw gP0Cast p0 .decline
  let ok :=
    gDone.pending == .none &&
    (gDone.player p0).life == p0Life0 + 3 &&
    (gDone.player p2).life == p2Life0 + 4
  mustHold "p31_multiPlayerDiscoverBindUnionHits" ok &&
  mustHold "p31_multiPlayerDiscoverBindUnionHits.replay"
    (replayOk #[gP1Cast, gP1Rand, gP2Cast, gP0Cast, gDone])

end Part31G1

end Phase31Regressions

end Mtg.Engine.EventTests.Shard1_2

-- Merged from Part28l.lean
namespace Mtg.Engine.EventTests.Shard1_3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests

/- ### Phase 32 Regressions (Defect #39): APNAP pause-safe `.flipCoin`/`.rollDie`,
departed-chooser `[.payAnyLife]`, `InspectAction.sequentialPicks` chooser/rest preservation,
CR 616.1 pause-safe multi-spell `.counterStack`, departure-safe `RandomRequest.chooseIndex`
leave redirects, and non-stranding aborted-proposal / `.chooseAdditionalSacrifice` /
`.assistPlayer` leave-redirect & `isProposalPromptFor` cleanup -/
section Phase32Regressions

namespace Part32G1

private def p0 : PlayerId := ⟨0⟩
private def p1 : PlayerId := ⟨1⟩
private def p2 : PlayerId := ⟨2⟩

private def g3Base : Game :=
  ((emptyHand (emptyHand (emptyHand miniThreePlayer p0) p1) p2).beginStep .precombatMain).change (.priority p0)

private def g2Base : Game :=
  ((emptyHand (emptyHand miniAfterDraw p0) p1).beginStep .precombatMain).change (.priority p0)

private def bearA : CardDef := creature "P32 Bear A" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def bearB : CardDef := creature "P32 Bear B" (ManaCost.ofGeneric 2) #[.bear] 2 2
private def elfA : CardDef := creature "P32 Elf A" (ManaCost.ofGeneric 1) #[.elf] 1 1
private def landA : CardDef := { name := "P32 Plains", supertypes := #[.basic], types := #[.land], subtypes := #[.plains] }
private def landB : CardDef := { name := "P32 Island", supertypes := #[.basic], types := #[.land], subtypes := #[.island] }

private def mustApplyRaw (g : Game) (p : PlayerId) (a : Action) : Game :=
  match g.apply p a with
  | .ok g' => g'
  | .error e => panic! s!"Part32 apply failed: {e}"

private def withTurnOf (g : Game) (p : PlayerId) : Game :=
  g.record (GameEvent.turnBegan (g.turnNumber + 1) p false (cause := some (.gameRule .stepAdvance)))

private def clearLibrary (g : Game) (p : PlayerId) : Game :=
  (g.player p).library.foldl (fun g id => (g.move id .exile none (cause := some testCause)).1) g

private def pushOnTopOfLibrary (g : Game) (p : PlayerId) (cards : Array CardDef) : Game :=
  cards.foldl (fun g c => insertObject g c p (.library p)) g

private def mustSupplyIndex (g : Game) (i : Nat) : Game :=
  match g.supplyIndex i with
  | .ok g' => g'
  | .error e => panic! s!"Part32 supplyIndex {i} failed: {e}"

private def curseAuraDef (name : String) : CardDef := {
  name
  manaCost := ManaCost.ofGeneric 2
  types := #[.enchantment]
  subtypes := #[.aura]
  staticAbilities := #[.enchantRestriction { domain := .player .any }]
}

private def twoPlayerTargets : TargetSpec := {
  slots := #[{ domain := .player .any }, { domain := .player .any }]
}

#guard
  -- 1. `.flipCoin` and `.rollDie`:
  --    (a) Empty `whoExpr` returns `{ succeeded := false }` without defaulting to `ctx.controller`
  --        or opening `Pending.resolveRandom (.chooseIndex _)`.
  --    (b) 3-player APNAP order on non-seat-0 active player (`p1 -> p2 -> p0`) for both
  --        `.flipCoin` and `.rollDie`.
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0
  let noPlayer : PlayerExpr := .matching .anyPlayer .isMonarch
  let emptyFlipEff : Effect := {
    body := .bind ⟨0⟩ (.player (.flipCoin noPlayer))
      (.ifCond (.stepSucceeded ⟨0⟩) (.life (.gain .you (.const 5))) (.life (.gain .you (.const 1))))
  }
  let emptyRollEff : Effect := {
    body := .bind ⟨0⟩ (.player (.rollDie noPlayer 6))
      (.ifCond (.stepSucceeded ⟨0⟩) (.life (.gain .you (.const 5))) (.life (.gain .you (.const 1))))
  }
  let gEmptyFlip := g0.applyEffect p0 emptyFlipEff #[]
  let gEmptyRoll := g0.applyEffect p0 emptyRollEff #[]
  let emptyOk :=
    gEmptyFlip.pending == .none &&
    (gEmptyFlip.player p0).life == (g0.player p0).life + 1 &&
    gEmptyRoll.pending == .none &&
    (gEmptyRoll.player p0).life == (g0.player p0).life + 1
  -- (b1) Multi-player `.flipCoin` in APNAP order (p1 wins, p2 loses, p0 wins):
  let multiFlipEff : Effect := {
    body := .player (.flipCoin (.matching .anyPlayer .any))
  }
  let gFlip1 := g0.applyEffect p0 multiFlipEff #[]
  let flip1Ok :=
    gFlip1.pending == .resolveRandom (.chooseIndex 2) &&
    gFlip1.afterRandom == .continueInterpreter p1
  let gFlip2 := mustSupplyIndex gFlip1 0 -- p1 wins
  let flip2Ok :=
    gFlip2.pending == .resolveRandom (.chooseIndex 2) &&
    gFlip2.afterRandom == .continueInterpreter p2
  let gFlip3 := mustSupplyIndex gFlip2 1 -- p2 loses
  let flip3Ok :=
    gFlip3.pending == .resolveRandom (.chooseIndex 2) &&
    gFlip3.afterRandom == .continueInterpreter p0
  let gFlipDone := mustSupplyIndex gFlip3 0 -- p0 wins
  let flipLogs := gFlipDone.log.extract g0.log.size gFlipDone.log.size
  let flipApnapOk :=
    flip1Ok && flip2Ok && flip3Ok &&
    gFlipDone.pending == .none &&
    flipLogs.size == 3 &&
    mentions flipLogs[0]! s!"{(g0.player p1).name} flips a coin and wins" &&
    mentions flipLogs[1]! s!"{(g0.player p2).name} flips a coin and loses" &&
    mentions flipLogs[2]! s!"{(g0.player p0).name} flips a coin and wins"
  -- (b2) Multi-player `.rollDie` in APNAP order (p1 rolls 4, p2 rolls 1, p0 rolls 6):
  let multiRollEff : Effect := {
    body := .player (.rollDie (.matching .anyPlayer .any) 6)
  }
  let gRoll1 := g0.applyEffect p0 multiRollEff #[]
  let roll1Ok :=
    gRoll1.pending == .resolveRandom (.chooseIndex 6) &&
    gRoll1.afterRandom == .continueInterpreter p1
  let gRoll2 := mustSupplyIndex gRoll1 3 -- p1 rolls 4
  let roll2Ok :=
    gRoll2.pending == .resolveRandom (.chooseIndex 6) &&
    gRoll2.afterRandom == .continueInterpreter p2
  let gRoll3 := mustSupplyIndex gRoll2 0 -- p2 rolls 1
  let roll3Ok :=
    gRoll3.pending == .resolveRandom (.chooseIndex 6) &&
    gRoll3.afterRandom == .continueInterpreter p0
  let gRollDone := mustSupplyIndex gRoll3 5 -- p0 rolls 6
  let rollLogs := gRollDone.log.extract g0.log.size gRollDone.log.size
  let rollApnapOk :=
    roll1Ok && roll2Ok && roll3Ok &&
    gRollDone.pending == .none &&
    rollLogs.size == 3 &&
    mentions rollLogs[0]! s!"{(g0.player p1).name} rolls a 6-sided die and gets 4" &&
    mentions rollLogs[1]! s!"{(g0.player p2).name} rolls a 6-sided die and gets 1" &&
    mentions rollLogs[2]! s!"{(g0.player p0).name} rolls a 6-sided die and gets 6"
  mustHold "p32_flipRollEmptyAndApnap" (emptyOk && flipApnapOk && rollApnapOk) &&
  mustHold "p32_flipRollEmptyAndApnap.replay"
    (replayOk #[gEmptyFlip, gEmptyRoll, gFlip1, gFlip2, gFlip3, gFlipDone, gRoll1, gRoll2, gRoll3, gRollDone])

#guard
  -- 2. Departed active flipper/roller during `.flipCoin` and `.rollDie`:
  --    (a) Controller `p1` is ALSO the active flipper/roller and concedes mid-flip/mid-roll:
  --        `p1`'s `.afterRandomIndex` is dropped without resolving/logging `p1`, and remaining
  --        living players (`p2`, `p0`) still flip/roll in APNAP order.
  --    (b) Single-player `.flipCoin` / `.rollDie` for non-controller `p2` (controlled by `p0`):
  --        when `p2` concedes, `.chooseIndex`/`.afterRandom` clear and `.afterRandomIndex` is
  --        dropped without resolving/logging `p2`.
  let g0 := withTurnOf g3Base p1 -- APNAP: p1, p2, p0
  let multiFlipEff : Effect := { body := .player (.flipCoin (.matching .anyPlayer .any)) }
  let gF1 := g0.applyEffect p1 multiFlipEff #[]
  let gF2 := mustApplyRaw gF1 p1 .concede
  let f2Ok :=
    gF2.pending == .resolveRandom (.chooseIndex 2) &&
    gF2.afterRandom == .continueInterpreter p2 &&
    !(gF2.log.extract g0.log.size gF2.log.size).any (fun s => mentions s "flips a coin")
  let gF3 := mustSupplyIndex gF2 0
  let f3Ok :=
    gF3.pending == .resolveRandom (.chooseIndex 2) &&
    gF3.afterRandom == .continueInterpreter p0
  let gFDone := mustSupplyIndex gF3 1
  let fLogs := (gFDone.log.extract g0.log.size gFDone.log.size).filter (fun s => mentions s "flips a coin")
  let flipConcedeOk :=
    f2Ok && f3Ok && gFDone.pending == .none &&
    fLogs.size == 2 &&
    mentions fLogs[0]! (g0.player p2).name &&
    mentions fLogs[1]! (g0.player p0).name
  -- Same for `.rollDie`:
  let multiRollEff : Effect := { body := .player (.rollDie (.matching .anyPlayer .any) 6) }
  let gR1 := g0.applyEffect p1 multiRollEff #[]
  let gR2 := mustApplyRaw gR1 p1 .concede
  let r2Ok :=
    gR2.pending == .resolveRandom (.chooseIndex 6) &&
    gR2.afterRandom == .continueInterpreter p2 &&
    !(gR2.log.extract g0.log.size gR2.log.size).any (fun s => mentions s "rolls a 6-sided die")
  let gR3 := mustSupplyIndex gR2 2
  let gRDone := mustSupplyIndex gR3 4
  let rLogs := (gRDone.log.extract g0.log.size gRDone.log.size).filter (fun s => mentions s "rolls a 6-sided die")
  let rollConcedeOk :=
    r2Ok && gRDone.pending == .none &&
    rLogs.size == 2 &&
    mentions rLogs[0]! (g0.player p2).name &&
    mentions rLogs[1]! (g0.player p0).name
  -- (b) Non-controller `p2` concedes during single-player `.flipCoin` / `.rollDie`:
  let p2OnlyFlip : Effect := {
    targets := .player
    body := .player (.flipCoin (.target 0))
  }
  let p2OnlyRoll : Effect := {
    targets := .player
    body := .player (.rollDie (.target 0) 6)
  }
  let gSingleF1 := g0.applyEffect p0 p2OnlyFlip #[.player p2]
  let gSingleFDone := mustApplyRaw gSingleF1 p2 .concede
  let gSingleR1 := g0.applyEffect p0 p2OnlyRoll #[.player p2]
  let gSingleRDone := mustApplyRaw gSingleR1 p2 .concede
  let singleConcedeOk :=
    gSingleFDone.pending == .none &&
    gSingleFDone.afterRandom == .none &&
    !(gSingleFDone.log.extract g0.log.size gSingleFDone.log.size).any (fun s => mentions s "flips a coin") &&
    gSingleRDone.pending == .none &&
    gSingleRDone.afterRandom == .none &&
    !(gSingleRDone.log.extract g0.log.size gSingleRDone.log.size).any (fun s => mentions s "rolls a 6-sided die")
  mustHold "p32_departedFlipperRoller" (flipConcedeOk && rollConcedeOk && singleConcedeOk) &&
  mustHold "p32_departedFlipperRoller.replay"
    (replayOk #[gF1, gF2, gF3, gFDone, gR1, gR2, gR3, gRDone, gSingleF1, gSingleFDone, gSingleR1, gSingleRDone])

#guard
  -- 3. Departed-chooser `[.payAnyLife]` in `stepInterpOptionalWithCost`:
  --    must NOT open `.resolutionChoice chooser (.chooseOption (.payLifeAmount ..))`;
  --    instead runs `onNo` (preserving trailing `.seq` instructions) or skips cleanly when `onNo == .noop`.
  --    (Two-player target spec keeps the effect resolving under CR 608.2b because target 1 `p0` is still legal.)
  let gGone := mustApplyRaw g3Base p2 .concede
  let p0Life0 := (gGone.player p0).life
  let payAnyWithOnNo : Effect := {
    targets := twoPlayerTargets
    body := .seq #[
      .optional (.target 0) (some (CostSpec.ofItems #[.payAnyLife]))
        (.life (.gain .you (.const 10))) (.life (.gain .you (.const 2))),
      .life (.gain .you (.const 3))
    ]
  }
  let payAnyNoop : Effect := {
    targets := twoPlayerTargets
    body := .seq #[
      .optional (.target 0) (some (CostSpec.ofItems #[.payAnyLife]))
        (.life (.gain .you (.const 10))) .noop,
      .life (.gain .you (.const 4))
    ]
  }
  let gRes1 := gGone.applyEffect p0 payAnyWithOnNo #[.player p2, .player p0]
  let gRes2 := gGone.applyEffect p0 payAnyNoop #[.player p2, .player p0]
  let ok :=
    gRes1.pending == .none &&
    (gRes1.player p0).life == p0Life0 + 5 &&
    gRes2.pending == .none &&
    (gRes2.player p0).life == p0Life0 + 4
  mustHold "p32_departedChooserPayAnyLife" ok &&
  mustHold "p32_departedChooserPayAnyLife.replay" (replayOk #[gGone, gRes1, gRes2])

#guard
  -- 4. `InspectAction.sequentialPicks`:
  --    (a) Distinct `chooser != ctx.controller` is preserved across `sequentialPickStep`
  --        (pick 0 AND pick 1 both prompt `p1`, not `p0`).
  --    (b) Departed chooser (`liveRem.size > 1`) does not prompt departed `p2` and places
  --        remaining inspected cards via `rest`.
  --    (c) `revealUntil` with `.sequentialPicks` and `liveRem.size > 1` places non-hit revealed
  --        cards via `restContsFor liveRem` instead of silently dropping them.
  let g0 := clearLibrary g3Base p0
  let g0 := pushOnTopOfLibrary g0 p0 #[bearA, bearB, elfA]
  let picksSpec : InspectAction :=
    .sequentialPicks #[(.hand .owner, {}), (.graveyard, {})]
  -- (a) Distinct chooser `p1` while `p0` controls the effect:
  let distinctEff : Effect := {
    targets := twoPlayerTargets
    body := .player (.inspectLibrary {
      source := .topCards .you (.const 3) false
      action := picksSpec
      rest := .exile
      chooser := .target 0
    })
  }
  let gPick0 := g0.applyEffect p0 distinctEff #[.player p1, .player p0]
  let (pick0Ok, pick0Card) :=
    match gPick0.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      (q == p1 && spec.candidates.size == 3, spec.candidates[0]!)
    | _ => (false, ⟨0⟩)
  let gPick1 := mustApply gPick0 p1 (.choosePermanents #[pick0Card])
  let (pick1Ok, pick1Card) :=
    match gPick1.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      (q == p1 && spec.candidates.size == 2, spec.candidates[0]!)
    | _ => (false, ⟨0⟩)
  let gPickDone := mustApply gPick1 p1 (.choosePermanents #[pick1Card])
  let distinctOk :=
    pick0Ok && pick1Ok &&
    gPickDone.pending == .none &&
    (gPickDone.player p0).hand.contains (gPickDone.followMoved pick0Card) &&
    (gPickDone.player p0).graveyard.contains (gPickDone.followMoved pick1Card) &&
    (gPickDone.objects.filter (fun o => o.zone == .exile && o.owner == p0)).size >= 1
  -- (b) Already-departed chooser `p2` with `liveRem.size == 3 > 1` (target 1 keeps effect legal):
  let gGone := mustApplyRaw g0 p2 .concede
  let gDepPick := gGone.applyEffect p0 distinctEff #[.player p2, .player p0]
  let departedChooserOk :=
    gDepPick.pending == .none &&
    (gDepPick.player p0).library.isEmpty &&
    (gDepPick.objects.filter (fun o => o.zone == .exile &&
      (o.name == bearA.name || o.name == bearB.name || o.name == elfA.name))).size == 3
  -- (c) `revealUntil` 2 creatures with 2 non-hit lands (`landA`, `landB`) interleaved:
  --     top-to-bottom library order: `landA`, `bearA`, `landB`, `bearB` (pushed bottom-up).
  let gRev0 := clearLibrary g2Base p0
  let gRev0 := pushOnTopOfLibrary gRev0 p0 #[bearB, landB, bearA, landA]
  let revUntilEff : Effect := {
    body := .player (.inspectLibrary {
      source := .revealUntil .you (.hasType .creature) (.const 2)
      action := .sequentialPicks #[(.hand .owner, {}), (.exile, {})]
      rest := .graveyard
      chooser := .you
    })
  }
  let gRevP0 := gRev0.applyEffect p0 revUntilEff #[]
  let (revP0Ok, revHit0) :=
    match gRevP0.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      (q == p0 && spec.candidates.size == 2, spec.candidates[0]!)
    | _ => (false, ⟨0⟩)
  let gRevDone := mustApply gRevP0 p0 (.choosePermanents #[revHit0])
  let gyNames := (gRevDone.player p0).graveyard.filterMap (fun id => (gRevDone.findObject? id).map (·.name))
  let revUntilOk :=
    revP0Ok &&
    gRevDone.pending == .none &&
    (gRevDone.player p0).hand.contains (gRevDone.followMoved revHit0) &&
    gyNames.contains landA.name &&
    gyNames.contains landB.name
  mustHold "p32_sequentialPicksChooserAndRest" (distinctOk && departedChooserOk && revUntilOk) &&
  mustHold "p32_sequentialPicksChooserAndRest.replay"
    (replayOk #[gPick0, gPick1, gPickDone, gDepPick, gRevP0, gRevDone])

#guard
  -- 5. Multi-spell `.counterStack` (`ifMatchingToBattlefield? = some (.hasType .creature)`)
  --    under CR 616.1 ETB replacement pause:
  --    when spell 1 triggers `Pending.chooseReplacement`, spell 2 stays on the stack until
  --    spell 1's replacement resolves, then spell 2 pauses for its own replacement and enters cleanly.
  let counterBearA : CardDef := {
    bearA with
    name := "P32 Counter Bear A"
    staticAbilities := #[.replacement none (.entersWithCounters .self .plusOnePlusOne (.const 1))]
  }
  let counterBearB : CardDef := {
    bearB with
    name := "P32 Counter Bear B"
    staticAbilities := #[.replacement none (.entersWithCounters .self .plusOnePlusOne (.const 1))]
  }
  let ridAdd : ReplacementId := { kind := .extraPlusOneCounter, object := some ⟨9101⟩, counterKind := some .plusOnePlusOne }
  let ridMult : ReplacementId := { kind := .multiplyCountersPut, object := some ⟨9102⟩, counterKind := some .plusOnePlusOne }
  let g0 :=
    (g2Base.createEffect (.replacement {
        id := ridAdd, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 1 1 }) (cause := some testCause)).createEffect
      (.replacement {
        id := ridMult, controller := some p0, affectedPlayer := p0,
        kind := .modifyCountersPut none (some .plusOnePlusOne) 0 2 }) (cause := some testCause)
  let g0 := insertObject (insertObject g0 counterBearA p1 .stack) counterBearB p1 .stack
  let spellA := (g0.objects.find? (·.name == counterBearA.name)).get!.id
  let spellB := (g0.objects.find? (·.name == counterBearB.name)).get!.id
  let g0 := g0.changes #[
    .pushStack { objectId := spellA, controller := p1, targets := #[] },
    .pushStack { objectId := spellB, controller := p1, targets := #[] }
  ]
  let counterToBfEff : Effect := {
    body := .stack (.counterStack
      (.inZones { zones := #[.stack], owner := .any } .anyObject)
      (ifMatchingToBattlefield? := some (.hasType .creature)))
  }
  let gPause1 := g0.applyEffect p0 counterToBfEff #[]
  -- Spell 1 paused on CR 616.1; spell 2 must STILL be on the stack (not moved onto battlefield)!
  let pause1Ok :=
    (match gPause1.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridAdd && cs.contains ridMult
     | _ => false) &&
    (gPause1.permanentsOf p0).isEmpty &&
    gPause1.stack.any (·.objectId == spellB)
  -- Resolve spell 1 with `+1` first -> `(1 + 1) * 2 = 4` counters; spell 2 now pauses!
  let gPause2 := mustApply gPause1 p0 (.chooseReplacement ridAdd)
  let pause2Ok :=
    (match gPause2.pending with
     | .chooseReplacement q cs => q == p0 && cs.contains ridAdd && cs.contains ridMult
     | _ => false) &&
    (gPause2.permanentsOf p0).any (fun o =>
      o.name == counterBearA.name && o.status.counterCount .plusOnePlusOne == 4) &&
    !(gPause2.permanentsOf p0).any (·.name == counterBearB.name)
  -- Resolve spell 2 with `×2` first -> `(1 * 2) + 1 = 3` counters!
  let gDone := mustApply gPause2 p0 (.chooseReplacement ridMult)
  let doneOk :=
    gDone.pending == .none &&
    gDone.stack.isEmpty &&
    (gDone.permanentsOf p0).any (fun o =>
      o.name == counterBearA.name && o.status.counterCount .plusOnePlusOne == 4) &&
    (gDone.permanentsOf p0).any (fun o =>
      o.name == counterBearB.name && o.status.counterCount .plusOnePlusOne == 3)
  mustHold "p32_multiSpellCounterStackPauseSafe" (pause1Ok && pause2Ok && doneOk) &&
  mustHold "p32_multiSpellCounterStackPauseSafe.replay" (replayOk #[gPause1, gPause2, gDone])

#guard
  -- 6. `RandomRequest.chooseIndex` departure during `RandomIndexAction.attachAuraToRandomPlayer`:
  --    (a) 3 -> 2 living legal players rewrites `.afterRandomIndex` `legalPlayers` & `.chooseIndex 2`
  --        (and restores it cleanly across `runTrampolineLoop` even while `afterRandom != .none`);
  --    (b) 2 -> 1 living legal player auto-attaches to sole remaining player without leaving `.chooseIndex` open;
  --    (c) Departing Aura owner skips `attId` and continues to `restAtts`.
  let aura1Def := curseAuraDef "P32 Curse One"
  let aura2Def := curseAuraDef "P32 Curse Two"
  let attachAllEff : Effect := {
    body := .permanent (.attachToPlayer
      (.inZones .battlefield (.all #[.hasType .enchantment, .hasSubtype (.literal .aura)]))
      (.matching .anyPlayer .any) (atRandom := true))
  }
  -- (a) 3 -> 2 living legal players: `aura1` starts attached to `p0` so post-departure SBA does not remove it
  let gA0 := addPermanent g3Base aura1Def p0 p0
  let aura1Id := (gA0.permanentsOf p0).find? (·.name == aura1Def.name) |>.get!.id
  let gA0 := gA0.attachAuraToPlayer (gA0.object! aura1Id) p0 (cause := some testCause)
  let gA3 := gA0.applyEffect p0 attachAllEff #[]
  let a3Ok := gA3.pending == .resolveRandom (.chooseIndex 3)
  let gA2 := mustApplyRaw gA3 p1 .concede
  let a2Ok := gA2.pending == .resolveRandom (.chooseIndex 2)
  let gA2Pick1 := mustSupplyIndex gA2 1
  let a2Pick1Ok :=
    gA2Pick1.pending == .none &&
    (gA2Pick1.findObject? aura1Id).any (·.attachedToPlayer == some p2)
  -- (b) 2 -> 1 living legal player (`opponents` = `[p1, p2]`): `p1` concedes -> auto-attaches to `p2`!
  let attachOppEff : Effect := {
    body := .permanent (.attachToPlayer
      (.inZones .battlefield (.all #[.hasType .enchantment, .hasSubtype (.literal .aura)]))
      .opponents (atRandom := true))
  }
  let gB2 := gA0.applyEffect p0 attachOppEff #[]
  let b2Ok := gB2.pending == .resolveRandom (.chooseIndex 2)
  let gB1 := mustApplyRaw gB2 p1 .concede
  let b1Ok :=
    !gB1.over &&
    gB1.pending == .none &&
    (gB1.findObject? aura1Id).any (·.attachedToPlayer == some p2)
  -- (c) `aura1` owned by `p1` + `aura2` owned by `p0` (attached to `p0`) in `restAtts`:
  --     when `p1` concedes during `aura1`'s `.chooseIndex`, `aura1` leaves and `restAtts`
  --     continues to `aura2` (opening `.chooseIndex 2` for `[p0, p2]`, and `supplyIndex 1`
  --     attaches `aura2` to `p2`)!
  let gC0 := addPermanent (addPermanent g3Base aura1Def p1 p1) aura2Def p0 p0
  let aura1CId := (gC0.permanentsOf p1).find? (·.name == aura1Def.name) |>.get!.id
  let aura2Id := (gC0.permanentsOf p0).find? (·.name == aura2Def.name) |>.get!.id
  let gC0 := gC0.attachAuraToPlayer (gC0.object! aura1CId) p0 (cause := some testCause)
  let gC0 := gC0.attachAuraToPlayer (gC0.object! aura2Id) p0 (cause := some testCause)
  let gC1 := gC0.applyEffect p0 attachAllEff #[]
  let gC2 := mustApplyRaw gC1 p1 .concede
  let c2Ok := gC2.pending == .resolveRandom (.chooseIndex 2)
  let gCDone := mustSupplyIndex gC2 1
  let cDoneOk :=
    gCDone.pending == .none &&
    (gCDone.findObject? aura2Id).any (·.attachedToPlayer == some p2)
  -- (d) Resolving controller `p0` concedes while `p0`'s `aura1` is current and `p1`'s `aura2`
  --     is in `restAtts`: `aura1` leaves, `skipAttachAura` walks `restAtts` to `aura2`, opening
  --     `.chooseIndex 2` for `[p1, p2]`, and `supplyIndex 1` attaches `aura2` to `p2`.
  let gD0 := addPermanent (addPermanent g3Base aura1Def p0 p0) aura2Def p1 p1
  let aura1DId := (gD0.permanentsOf p0).find? (·.name == aura1Def.name) |>.get!.id
  let aura2DId := (gD0.permanentsOf p1).find? (·.name == aura2Def.name) |>.get!.id
  let gD0 := gD0.attachAuraToPlayer (gD0.object! aura1DId) p1 (cause := some testCause)
  let gD0 := gD0.attachAuraToPlayer (gD0.object! aura2DId) p1 (cause := some testCause)
  let gD1 := gD0.applyEffect p0 attachAllEff #[]
  let gD2 := mustApplyRaw gD1 p0 .concede
  let d2Ok := gD2.pending == .resolveRandom (.chooseIndex 2)
  let gDDone := mustSupplyIndex gD2 1
  let dDoneOk :=
    gDDone.pending == .none &&
    (gDDone.findObject? aura2DId).any (·.attachedToPlayer == some p2)
  -- (e) Resolving controller `p0` concedes while `p1`'s `aura1` is STILL on the battlefield
  --     and `p2`'s `aura2` is in `restAtts`: `aura1`'s `legalPlayers` is re-filtered to `[p1, p2]`
  --     (`.chooseIndex 2`), `supplyIndex 1` attaches `aura1` to `p2` and opens `.chooseIndex 2`
  --     for `aura2`, and `supplyIndex 0` attaches `aura2` to `p1`.
  let gE0 := addPermanent (addPermanent g3Base aura1Def p1 p1) aura2Def p2 p2
  let aura1EId := (gE0.permanentsOf p1).find? (·.name == aura1Def.name) |>.get!.id
  let aura2EId := (gE0.permanentsOf p2).find? (·.name == aura2Def.name) |>.get!.id
  let gE0 := gE0.attachAuraToPlayer (gE0.object! aura1EId) p1 (cause := some testCause)
  let gE0 := gE0.attachAuraToPlayer (gE0.object! aura2EId) p2 (cause := some testCause)
  let gE1 := gE0.applyEffect p0 attachAllEff #[]
  let gE2 := mustApplyRaw gE1 p0 .concede
  let e2Ok := gE2.pending == .resolveRandom (.chooseIndex 2)
  let gE3 := mustSupplyIndex gE2 1
  let e3Ok :=
    gE3.pending == .resolveRandom (.chooseIndex 2) &&
    (gE3.findObject? aura1EId).any (·.attachedToPlayer == some p2)
  let gEDone := mustSupplyIndex gE3 0
  let eDoneOk :=
    gEDone.pending == .none &&
    (gEDone.findObject? aura1EId).any (·.attachedToPlayer == some p2) &&
    (gEDone.findObject? aura2EId).any (·.attachedToPlayer == some p1)
  mustHold "p32_chooseIndexAttachAuraRedirect"
    (a3Ok && a2Ok && a2Pick1Ok && b2Ok && b1Ok && c2Ok && cDoneOk &&
      d2Ok && dDoneOk && e2Ok && e3Ok && eDoneOk) &&
  mustHold "p32_chooseIndexAttachAuraRedirect.replay"
    (replayOk #[gA3, gA2, gA2Pick1, gB2, gB1, gC1, gC2, gCDone, gD1, gD2, gDDone, gE1, gE2, gE3, gEDone])

#guard
  -- 7. `.chooseAdditionalSacrifice` when a departing opponent owns caster's sole candidate permanent:
  --    must set `additionalSacrificeAnnounced := true` / `additionalSacrificeIds := #[]` and
  --    continue the CR 601.2b–g ladder past `.afterAdditionalCost` (into `.chooseKicker p0`)
  --    instead of stranding `g.proposedSpell` with `g.pending == .none`.
  let dargoKickerDef : CardDef := {
    name := "P32 Dargo Kicker"
    manaCost := ManaCost.ofGeneric 2
    types := #[.sorcery]
    keywords := #[.kicker (CostSpec.ofMana (ManaCost.ofGeneric 1))]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[{
        cost := CostSpec.ofItems #[.sacrifice .anyNumber (.filter (.hasType .creature))]
        optional := true
      }]
    }
  }
  -- `p0` controls a creature OWNED by `p1` (stolen via Layer 2 control effect):
  let g0 := addPermanent (insertObject g3Base dargoKickerDef p0 (.hand p0)) bearA p1 p1
  let stolenBearId := (g0.permanentsOf p1)[0]!.id
  let g0 := g0.createEffect (.layered (.objects #[stolenBearId]) (.control p0) .indefinite) (cause := some testCause)
  let spellHandId := (g0.player p0).hand.back!
  let gPrompt := mustApply g0 p0 (.cast spellHandId)
  let promptOk :=
    match gPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 &&
      spec.candidates == #[stolenBearId] &&
      (match spec.action with | .chooseAdditionalSacrifice _ => true | _ => false)
    | _ => false
  -- `p1` concedes: `stolenBearId` leaves the game -> candidates become empty ->
  -- proposal advances past `.afterAdditionalCost` to `.chooseKicker p0`!
  let gAfterLeave := mustApplyRaw gPrompt p1 .concede
  let afterLeaveOk :=
    gAfterLeave.pending == .chooseKicker p0 &&
    gAfterLeave.proposedSpell.any fun prop =>
      prop.additionalSacrificeAnnounced && prop.additionalSacrificeIds.isEmpty
  mustHold "p32_chooseAdditionalSacrificeSoleCandidateLeaves" (promptOk && afterLeaveOk) &&
  mustHold "p32_chooseAdditionalSacrificeSoleCandidateLeaves.replay" (replayOk #[gPrompt, gAfterLeave])

#guard
  -- 8. Non-rewind aborted-proposal cleanup: caster `p0` leaves while Assist helper `p1`
  --    is in `.assistManaWindow` OR `.assistPay _` -> clears `g.pending` and `g.proposedSpell`
  --    without stranding helper `p1`'s prompt!
  let assistSpellDef : CardDef := {
    name := "P32 Assist Spell"
    manaCost := ManaCost.ofGenericAndColor 2 .red
    types := #[.sorcery]
    keywords := #[.assist]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let g0 := insertObject g3Base assistSpellDef p0 (.hand p0)
  let spellId := (g0.player p0).hand.back!
  let gChooseHelper := mustApply g0 p0 (.cast spellId)
  let gHelperMW := mustApply gChooseHelper p0 (.chooseMode 0) -- choose p1
  let mwOpen := gHelperMW.pending == .resolutionChoice p1 (.chooseOption .assistManaWindow)
  -- Case A: caster `p0` concedes during helper `p1`'s `.assistManaWindow`
  let gAbortMW := mustApplyRaw gHelperMW p0 .concede
  let abortMwOk := gAbortMW.pending == .none && gAbortMW.proposedSpell.isNone
  -- Case B: helper finishes mana window, caster finishes 601.2g -> `.assistPay 2`, then caster `p0` concedes
  let gCasterMW := mustApply gHelperMW p1 .decline
  let gHelperPay := mustApply gCasterMW p0 .pay
  let payOpen :=
    match gHelperPay.pending with
    | .resolutionChoice q (.chooseOption (.assistPay _)) => q == p1
    | _ => false
  let gAbortPay := mustApplyRaw gHelperPay p0 .concede
  let abortPayOk := gAbortPay.pending == .none && gAbortPay.proposedSpell.isNone
  mustHold "p32_nonRewindAbortAssistHelperPrompts" (mwOpen && abortMwOk && payOpen && abortPayOk) &&
  mustHold "p32_nonRewindAbortAssistHelperPrompts.replay"
    (replayOk #[gChooseHelper, gHelperMW, gAbortMW, gCasterMW, gHelperPay, gAbortPay])

#guard
  -- 9. Rewind aborted-proposal cleanup: card owner `p1` leaves while living caster `p0` is in
  --    (a) `.flashbackCost`, (b) `.graveyardCastPermission`, (c) `.assistPlayer`,
  --    (d) `.chooseAdditionalSacrifice`, or (e) `.phyrexian` ->
  --    rewinds cleanly (`proposedSpell == none`, `pending == none`) without restoring the stale prompt!
  let grantPlay (g : Game) (cid : ObjectId) : Game :=
    g.createEffect (.playPermission cid { player := p0 }) (cause := some testCause)
  -- Helper: start a real `proposalScope` for a card owned by `p1` cast from exile by `p0`
  let assistDef : CardDef := {
    name := "P32 Stolen Assist"
    manaCost := ManaCost.ofGenericAndColor 2 .red
    types := #[.sorcery]
    keywords := #[.assist]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gAs0 := insertObject g3Base assistDef p1 .exile
  let asCid := (gAs0.objects.find? (·.name == assistDef.name)).get!.id
  let gAs0 := grantPlay gAs0 asCid
  let gAsPrompt := mustApply gAs0 p0 (.cast asCid)
  let asPromptOk :=
    match gAsPrompt.pending with
    | .resolutionChoice q (.chooseOption (.assistPlayer _)) => q == p0
    | _ => false
  -- (a) `.flashbackCost` on a `proposalScope` for `p1`-owned card
  let fbOpts := #[CostSpec.ofMana (ManaCost.ofGeneric 1), CostSpec.ofMana (ManaCost.ofGeneric 2)]
  let gFbPrompt := gAsPrompt.change (.pending (.resolutionChoice p0 (.chooseOption (.flashbackCost fbOpts))))
  let gFbRewind := mustApplyRaw gFbPrompt p1 .concede
  let fbRewindOk := gFbRewind.pending == .none && gFbRewind.proposedSpell.isNone
  -- (b) `.graveyardCastPermission` on a `proposalScope` for `p1`-owned card
  let gyOpts : Array GyCastOption := #[.flashback (CostSpec.ofMana (ManaCost.ofGeneric 1)), .escape (CostSpec.ofMana (ManaCost.ofGeneric 2))]
  let gGyPrompt := gAsPrompt.change (.pending (.resolutionChoice p0 (.chooseOption (.graveyardCastPermission gyOpts))))
  let gGyRewind := mustApplyRaw gGyPrompt p1 .concede
  let gyRewindOk := gGyRewind.pending == .none && gGyRewind.proposedSpell.isNone
  -- (c) `.assistPlayer`
  let gAsRewind := mustApplyRaw gAsPrompt p1 .concede
  let asRewindOk := asPromptOk && gAsRewind.pending == .none && gAsRewind.proposedSpell.isNone
  -- (d) `.chooseAdditionalSacrifice`: Dargo-style card owned by `p1` in exile with play permission for `p0`
  let dargoDef : CardDef := {
    name := "P32 Stolen Dargo"
    manaCost := ManaCost.ofGeneric 2
    types := #[.sorcery]
    spellAbility := some {
      effect := Effect.gainLife 1
      additionalCosts := #[{
        cost := CostSpec.ofItems #[.sacrifice .anyNumber (.filter (.hasType .creature))]
        optional := true
      }]
    }
  }
  let gSac0 := addPermanent (insertObject g3Base dargoDef p1 .exile) bearA p0 p0
  let sacCid := (gSac0.objects.find? (·.name == dargoDef.name)).get!.id
  let gSac0 := grantPlay gSac0 sacCid
  let gSacPrompt := mustApply gSac0 p0 (.cast sacCid)
  let sacPromptOk :=
    match gSacPrompt.pending with
    | .resolutionChoice q (.chooseObjects spec) =>
      q == p0 && (match spec.action with | .chooseAdditionalSacrifice _ => true | _ => false)
    | _ => false
  let gSacRewind := mustApplyRaw gSacPrompt p1 .concede
  let sacRewindOk := sacPromptOk && gSacRewind.pending == .none && gSacRewind.proposedSpell.isNone
  -- (e) `.phyrexian`: Phyrexian-cost card owned by `p1` in exile with play permission for `p0`
  let phyrDef : CardDef := {
    name := "P32 Stolen Phyrexian"
    manaCost := { symbols := #[.phyrexian .red] }
    types := #[.sorcery]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  let gPh0 := insertObject g3Base phyrDef p1 .exile
  let phCid := (gPh0.objects.find? (·.name == phyrDef.name)).get!.id
  let gPh0 := grantPlay gPh0 phCid
  let gPhPrompt := mustApply gPh0 p0 (.cast phCid)
  let phPromptOk :=
    match gPhPrompt.pending with
    | .resolutionChoice q (.chooseBool _ _ _ _ (.phyrexian _) _ _) => q == p0
    | _ => false
  let gPhRewind := mustApplyRaw gPhPrompt p1 .concede
  let phRewindOk := phPromptOk && gPhRewind.pending == .none && gPhRewind.proposedSpell.isNone
  mustHold "p32_rewindAbortedProposalPrompts"
    (fbRewindOk && gyRewindOk && asRewindOk && sacRewindOk && phRewindOk) &&
  mustHold "p32_rewindAbortedProposalPrompts.replay"
    (replayOk #[gFbPrompt, gFbRewind, gGyPrompt, gGyRewind, gAsPrompt, gAsRewind,
      gSacPrompt, gSacRewind, gPhPrompt, gPhRewind])

#guard
  -- 10. `.assistPlayer` empty candidates (`live` vs `abortedProp`) + `isProposalPromptFor`:
  --     (a) Live proposal where sole remaining Assist candidate `p1` leaves: sets assist flags
  --         and advances past `.afterPhyrexian` to `.activateManaAbilities p0` instead of stranding `proposedSpell`.
  --     (b) Aborted proposal + empty `.assistPlayer` candidates (`p1` is BOTH card owner AND sole
  --         candidate): `abortedProp` is tested FIRST -> stops cleanly (`proposedSpell == none`,
  --         `pending == none`) without continuing into payment!
  --     (c) `isProposalPromptFor` matches caster-owned prompts iff `q == caster` and matches
  --         helper-owned `.assistManaWindow` / `.assistPay _` even when `q != caster`.
  let assistDef : CardDef := {
    name := "P32 Assist Empty Cands"
    manaCost := ManaCost.ofGenericAndColor 2 .red
    types := #[.sorcery]
    keywords := #[.assist]
    spellAbility := some { effect := Effect.gainLife 1 }
  }
  -- (a) Live proposal with `cands == #[p1]` while `p2` keeps the game alive:
  let gLive0 := insertObject g3Base assistDef p0 (.hand p0)
  let liveCid := (gLive0.player p0).hand.back!
  let gLiveP := mustApply gLive0 p0 (.cast liveCid)
  let gLiveSole := gLiveP.change (.pending (.resolutionChoice p0 (.chooseOption (.assistPlayer #[p1]))))
  let gLiveAfter := mustApplyRaw gLiveSole p1 .concede
  let liveEmptyOk :=
    !gLiveAfter.over &&
    gLiveAfter.pending == .activateManaAbilities p0 &&
    gLiveAfter.proposedSpell.any fun prop =>
      prop.assistAnnounced && prop.assistedBy?.isNone && prop.assistPaymentDone
  -- (b) Aborted proposal + empty `cands'` (`p1` owns the card AND is sole candidate in `#[p1]`):
  let gAb0 := insertObject g3Base assistDef p1 .exile
  let abCid := (gAb0.objects.find? (·.name == assistDef.name)).get!.id
  let gAb0 := gAb0.createEffect (.playPermission abCid { player := p0 }) (cause := some testCause)
  let gAbP := mustApply gAb0 p0 (.cast abCid)
  let gAbSole := gAbP.change (.pending (.resolutionChoice p0 (.chooseOption (.assistPlayer #[p1]))))
  let gAbAfter := mustApplyRaw gAbSole p1 .concede
  let abortEmptyOk :=
    !gAbAfter.over &&
    gAbAfter.pending == .none &&
    gAbAfter.proposedSpell.isNone
  -- (c) `isProposalPromptFor` unit check:
  let dummySpec : ObjectChoiceSpec := {
    candidates := #[⟨1⟩]
    prompt := "sac"
    policy := .range 0 1 true
    defaultPick := .decline
    action := .chooseAdditionalSacrifice ⟨1⟩
  }
  let phyrChoice : ResolutionChoice := .chooseBool "p" none 1 .accept (.phyrexian .red) none {}
  let isPropOk :=
    isProposalPromptFor p0 (.resolutionChoice p0 (.chooseObjects dummySpec)) &&
    !isProposalPromptFor p0 (.resolutionChoice p1 (.chooseObjects dummySpec)) &&
    isProposalPromptFor p0 (.resolutionChoice p0 phyrChoice) &&
    !isProposalPromptFor p0 (.resolutionChoice p1 phyrChoice) &&
    isProposalPromptFor p0 (.resolutionChoice p0 (.chooseOption (.flashbackCost #[]))) &&
    !isProposalPromptFor p0 (.resolutionChoice p1 (.chooseOption (.flashbackCost #[]))) &&
    isProposalPromptFor p0 (.resolutionChoice p0 (.chooseOption (.graveyardCastPermission #[]))) &&
    !isProposalPromptFor p0 (.resolutionChoice p1 (.chooseOption (.graveyardCastPermission #[]))) &&
    isProposalPromptFor p0 (.resolutionChoice p0 (.chooseOption (.assistPlayer #[p1]))) &&
    !isProposalPromptFor p0 (.resolutionChoice p1 (.chooseOption (.assistPlayer #[p1]))) &&
    isProposalPromptFor p0 (.resolutionChoice p1 (.chooseOption .assistManaWindow)) &&
    isProposalPromptFor p0 (.resolutionChoice p1 (.chooseOption (.assistPay 2)))
  mustHold "p32_assistEmptyAndIsProposalPromptFor" (liveEmptyOk && abortEmptyOk && isPropOk) &&
  mustHold "p32_assistEmptyAndIsProposalPromptFor.replay" (replayOk #[gLiveSole, gLiveAfter, gAbSole, gAbAfter])

end Part32G1

end Phase32Regressions

end Mtg.Engine.EventTests.Shard1_3

-- Merged from Part28m.lean
namespace Mtg.Engine.EventTests.Shard1_4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Engine.Tests


/- ### Phase 21: Live-Catalog Silent Parser Drops, `Effect.beneficialHint` Inversion & `CombatQueries` Delegation -/
section Phase21Regressions

-- Block 1: Live Hawkeye, Night Nurse, Commander Spock, Rules of Acquisition (Modes 1 & 2),
-- Jace Multiverse Architect, and Winter Tormented Loner.
namespace Part28dG3

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def bear22 : CardDef := creature "P21 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def bearB : CardDef := creature "P21 BearB" (ManaCost.ofGeneric 2) #[.bear] 2 2

#guard
  -- 1. Live `Catalog.hawkeyeMasterMarksman`:
  --    (a) Declining `{1}` queues NO reflexive trigger.
  --    (b) Paying `{1}` twice queues the CR 603.12 reflexive modal trigger with `maxModes = 2`;
  --        choosing Net (mode 0) + Explosive (mode 1) stops oppBear blocking & deals 2 to p1.
  let gHawk0 :=
    (addPermanent (addPermanent g0 Catalog.hawkeyeMasterMarksman p0 p0) bear22 p1 p1).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colored .red }, { mana := .colored .red }])
  let hawkId := (gHawk0.permanentsOf p0).find? (·.name == Catalog.hawkeyeMasterMarksman.name) |>.get!.id
  let hawkOppBearId := (gHawk0.permanentsOf p1).find? (·.name == "P21 Bear") |>.get!.id
  let hawkAb := Catalog.hawkeyeMasterMarksman.triggeredAbilities[0]!
  let gHawkPrompt := gHawk0.applyTriggeredAbility p0 hawkAb (some hawkId)
  let gHawkDeclined := mustApply gHawkPrompt p0 .decline
  let gHawkPaid2 := mustApply gHawkPrompt p0 (.chooseMode 2)
  let gHawkModes := mustApply (mustApply gHawkPaid2 p0 (.chooseMode 0)) p0 (.chooseMode 1)
  let gHawkTgts := mustApply (mustApply gHawkModes p0 (.target (.permanent hawkOppBearId))) p0 (.target (.player p1))
  let gHawkDone := mustApply (mustApply gHawkTgts p0 .pass) p1 .pass
  let hawkeyeOk :=
    gHawkDeclined.pending == .none &&
    gHawkDeclined.stack.isEmpty &&
    (gHawkDeclined.player p0).manaPool.red == 2 &&
    (gHawkDone.player p0).manaPool.red == 0 &&
    gHawkDone.cantBlockUntilEot (gHawkDone.object! hawkOppBearId) &&
    (gHawkDone.player p1).life == (gHawk0.player p1).life - 2
  -- 2. Live `Catalog.nightNurseHealerOfHeroes`:
  --    Only permanent cards put into your graveyard from anywhere THIS turn are legal targets
  --    (card discarded/moved from hand this turn is legal; card put into graveyard on a prior turn is rejected).
  let gNnTurn1 := insertObject g0 bear22 p0 (.graveyard p0)
  let nnOldId := (gNnTurn1.player p0).graveyard.back!
  let gNnTurn2 := insertObject gNnTurn1.startNextTurnAndBegin.startNextTurnAndBegin bearB p0 (.hand p0)
  let nnHandId := (gNnTurn2.player p0).hand.back!
  let (gNnMoved, nnFreshId) := gNnTurn2.move nnHandId (.graveyard p0) none (cause := some testCause)
  let gNnEnter0 := insertObject gNnMoved Catalog.nightNurseHealerOfHeroes p0 (.hand p0)
  let nnHandCardId := (gNnEnter0.player p0).hand.back!
  let (gNnEntered, _) := gNnEnter0.move nnHandCardId .battlefield (some p0) (cause := some testCause)
  let gNnPrompt := gNnEntered.receivePriority p0
  let nnOldRejected :=
    match gNnPrompt.apply p0 (.target (.card nnOldId)) with
    | .error _ => true
    | .ok _ => false
  let gNnChosen := mustApply gNnPrompt p0 (.target (.card nnFreshId))
  let gNnDone := mustApply (mustApply gNnChosen p0 .pass) p1 .pass
  let nightNurseOk :=
    gNnPrompt.pending == .chooseTargets p0 &&
    nnOldRejected &&
    gNnDone.pending == .none &&
    (gNnDone.player p0).hand.any (fun id => (gNnDone.object! id).name == "P21 BearB") &&
    (gNnDone.player p0).graveyard.any (fun id => (gNnDone.object! id).name == "P21 Bear")
  -- 3. Live `Catalog.commanderSpock`:
  --    (a) Nonland revealed (MV 2, 0 lands controlled) stays on top -> final `ifCond` sees it on top -> draws it!
  --    (b) Land revealed and put onto battlefield tapped -> no longer on top -> does NOT draw a card!
  let spockAb := Catalog.commanderSpock.triggeredAbilities[0]!
  let gSpNon0 := insertObject (addPermanent g0 Catalog.commanderSpock p0 p0) bear22 p0 (.library p0)
  let spNonId := (gSpNon0.permanentsOf p0).find? (·.name == Catalog.commanderSpock.name) |>.get!.id
  let gSpNonDone := gSpNon0.applyTriggeredAbility p0 spockAb (some spNonId)
  let gSpLand0 := insertObject (addPermanent g0 Catalog.commanderSpock p0 p0) forest p0 (.library p0)
  let spLandId := (gSpLand0.permanentsOf p0).find? (·.name == Catalog.commanderSpock.name) |>.get!.id
  let gSpLandPrompt := gSpLand0.applyTriggeredAbility p0 spockAb (some spLandId)
  let gSpLandDone := mustApply gSpLandPrompt p0 .accept
  let spockOk :=
    gSpNonDone.pending == .none &&
    (gSpNonDone.player p0).hand.size == (gSpNon0.player p0).hand.size + 1 &&
    (gSpNonDone.player p0).hand.any (fun id => (gSpNonDone.object! id).name == "P21 Bear") &&
    gSpLandDone.pending == .none &&
    (gSpLandDone.permanentsOf p0).any (fun o => o.name == forest.name && o.status.tapped) &&
    (gSpLandDone.player p0).hand.size == (gSpLand0.player p0).hand.size
  mustHold "p21_hawkeye" hawkeyeOk &&
  mustHold "p21.block1.replay" (replayOk #[gHawkDeclined]) &&
  mustHold "p21.block1.replay" (replayOk #[gHawkDone]) &&
  mustHold "p21_nightNurse" nightNurseOk &&
  mustHold "p21.block1.replay" (replayOk #[gNnDone]) &&
  mustHold "p21_spock" spockOk &&
  mustHold "p21.block1.replay" (replayOk #[gSpNonDone]) &&
  mustHold "p21.block1.replay" (replayOk #[gSpLandDone])

#guard
  -- 4. Live `Catalog.rulesOfAcquisition`:
  --    (a) Mode 1: p0 steals p1's nonland permanent AND p1 (the prior controller) draws 3 cards, p0 draws 0!
  --    (b) Mode 2 (both legal): p1 steals p0's nonland permanent AND p0 draws 3 cards!
  --    (c) Mode 2 (permanent leaves before resolution -> illegal): p1 gains no control AND p0 draws 0 (Ruling 1171)!
  let gRoaBase :=
    (insertObject (addPermanent (addPermanent g0 bear22 p0 p0) bearB p1 p1)
      Catalog.rulesOfAcquisition p0 (.hand p0)).record
      (GameEvent.manaAdded g0.turnNumber p0 #[
        { mana := .colored .blue }, { mana := .colored .blue },
        { mana := .colorless }, { mana := .colorless }, { mana := .colorless }])
  let roaMyBearId := (gRoaBase.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let roaOppBearId := (gRoaBase.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let roaCardId := (gRoaBase.player p0).hand.back!
  let roaP0Hand0 := (gRoaBase.player p0).hand.size - 1
  let roaP1Hand0 := (gRoaBase.player p1).hand.size
  -- Mode 1
  let gRoaM1Cast :=
    mustApply (mustApply (mustApply (mustApply gRoaBase p0 (.cast roaCardId))
      p0 (.chooseMode 0)) p0 (.target (.permanent roaOppBearId))) p0 .pay
  let gRoaM1Done := mustApply (mustApply gRoaM1Cast p0 .pass) p1 .pass
  -- Mode 2 (legal)
  let gRoaM2Cast :=
    mustApply (mustApply (mustApply (mustApply (mustApply gRoaBase p0 (.cast roaCardId))
      p0 (.chooseMode 1)) p0 (.target (.player p1))) p0 (.target (.permanent roaMyBearId))) p0 .pay
  let gRoaM2Done := mustApply (mustApply gRoaM2Cast p0 .pass) p1 .pass
  -- Mode 2 (permanent removed before resolution)
  let (gRoaM2Gone, _) := gRoaM2Cast.move roaMyBearId (.exile) none (cause := some testCause)
  let gRoaM2Fail := mustApply (mustApply gRoaM2Gone p0 .pass) p1 .pass
  let rulesOfAcqOk :=
    gRoaM1Done.controlledBy (gRoaM1Done.object! roaOppBearId) p0 &&
    (gRoaM1Done.player p1).hand.size == roaP1Hand0 + 3 &&
    (gRoaM1Done.player p0).hand.size == roaP0Hand0 &&
    gRoaM2Done.controlledBy (gRoaM2Done.object! roaMyBearId) p1 &&
    (gRoaM2Done.player p0).hand.size == roaP0Hand0 + 3 &&
    (gRoaM2Fail.player p0).hand.size == roaP0Hand0
  mustHold "p21_rulesOfAcq" rulesOfAcqOk &&
  mustHold "p21.block1.replay" (replayOk #[gRoaM1Done]) &&
  mustHold "p21.block1.replay" (replayOk #[gRoaM2Done]) &&
  mustHold "p21.block1.replay" (replayOk #[gRoaM2Fail])

#guard
  -- 5. Live `Catalog.jaceMultiverseArchitect`:
  --    Declining `{2}` stops p1's creatures from attacking Jaces p0 controls ONLY—NOT p0
  --    and NOT a non-Jace planeswalker p0 controls! Also verified for static & one-shot `.cantAttackPlayer ... false`.
  let nonJacePwDef : CardDef := {
    name := "P21 NonJace Walker", types := #[.planeswalker], subtypes := #[.chandra], loyalty := some 4
  }
  let gJace0 :=
    addPermanent
      (insertObject
        (insertObject g0.startNextTurnAndBegin Catalog.jaceMultiverseArchitect p0 .battlefield (some p0)
          { counters := #[(.loyalty, 4)] })
        nonJacePwDef p0 .battlefield (some p0) { counters := #[(.loyalty, 4)] })
      bear22 p1 p1
  let jaceId := (gJace0.permanentsOf p0).find? (·.name == Catalog.jaceMultiverseArchitect.name) |>.get!.id
  let otherPwId := (gJace0.permanentsOf p0).find? (·.name == "P21 NonJace Walker") |>.get!.id
  let jaceOppBearId := (gJace0.permanentsOf p1).find? (·.name == "P21 Bear") |>.get!.id
  let gJacePrompt := gJace0.applyTriggeredAbility p0 Catalog.jaceMultiverseArchitect.triggeredAbilities[0]! (some jaceId)
  let gJaceDecl := mustApply gJacePrompt p1 .decline
  let staticJaceGuardDef : CardDef := {
    name := "P21 Jace Ward", types := #[.enchantment]
    staticAbilities := #[
      .ruleModifying none (.combat (.cantAttackPlayer .anyObject .you
        (some (.all #[.hasSubtype (.literal .jace), .controlledBy .you])) false))
    ]
  }
  let gStaticJace := addPermanent gJace0 staticJaceGuardDef p0 p0
  let chandraOnlyEff : Effect := {
    body := .installEffect (.applyRule .untilEndOfTurn
      (.combat (.cantAttackPlayer .anyObject .you
        (some (.all #[.hasSubtype (.literal .chandra), .hasType .planeswalker])) false)))
  }
  let jaceNounPhraseEff : Effect := {
    body := .installEffect (.applyRule .untilEndOfTurn
      (.combat (.cantAttackPlayer
        (.all #[.hasType .creature, .controlledBy { relation := .anyPlayer, pred := .matchesExpr .activePlayer }])
        .you (some (.all #[.hasSubtype (.literal .jace), .controlledBy .you])) false)))
  }
  let youOrChandraEff : Effect := {
    body := .installEffect (.applyRule .untilEndOfTurn
      (.combat (.cantAttackPlayer (.hasType .creature) .you
        (some (.all #[.hasSubtype (.literal .chandra), .controlledBy .you])) true)))
  }
  let gChandraRule0 := gJace0.applyUnified p0 chandraOnlyEff #[]
  let gChandraRule := addPermanent gChandraRule0 bearB p1 p1
  let chandraLateBearId := (gChandraRule.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let gJaceNpRule := gJace0.applyUnified p0 jaceNounPhraseEff #[]
  let gYouOrChandra0 := gJace0.applyUnified p0 youOrChandraEff #[]
  let gYouOrChandra := addPermanent gYouOrChandra0 bearB p1 p1
  let yocLateBearId := (gYouOrChandra.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let jaceOk :=
    !gJaceDecl.creatureCantAttackDest (gJaceDecl.object! jaceOppBearId) p0 false none &&
    !gJaceDecl.cantAttackJace p1 (gJaceDecl.object! otherPwId) &&
    gJaceDecl.cantAttackJace p1 (gJaceDecl.object! jaceId) &&
    gJaceNpRule.cantAttackJace p1 (gJaceNpRule.object! jaceId) &&
    !gJaceNpRule.cantAttackJace p1 (gJaceNpRule.object! otherPwId) &&
    !gStaticJace.creatureCantAttackDest (gStaticJace.object! jaceOppBearId) p0 false none &&
    !gStaticJace.creatureCantAttackDest (gStaticJace.object! jaceOppBearId) p0 true (some (gStaticJace.object! otherPwId)) &&
    gStaticJace.creatureCantAttackDest (gStaticJace.object! jaceOppBearId) p0 true (some (gStaticJace.object! jaceId)) &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! jaceOppBearId) p0 false none &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! jaceOppBearId) p0 true (some (gChandraRule.object! jaceId)) &&
    gChandraRule.creatureCantAttackDest (gChandraRule.object! jaceOppBearId) p0 true (some (gChandraRule.object! otherPwId)) &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! chandraLateBearId) p0 false none &&
    !gChandraRule.creatureCantAttackDest (gChandraRule.object! chandraLateBearId) p0 true (some (gChandraRule.object! jaceId)) &&
    gChandraRule.creatureCantAttackDest (gChandraRule.object! chandraLateBearId) p0 true (some (gChandraRule.object! otherPwId)) &&
    gYouOrChandra.creatureCantAttackDest (gYouOrChandra.object! yocLateBearId) p0 false none &&
    !gYouOrChandra.creatureCantAttackDest (gYouOrChandra.object! yocLateBearId) p0 true (some (gYouOrChandra.object! jaceId)) &&
    gYouOrChandra.creatureCantAttackDest (gYouOrChandra.object! yocLateBearId) p0 true (some (gYouOrChandra.object! otherPwId))
  mustHold "p21_jace" jaceOk &&
  mustHold "p21.block1.replay" (replayOk #[gJaceDecl]) &&
  mustHold "p21.block1.replay" (replayOk #[gJaceNpRule]) &&
  mustHold "p21.block1.replay" (replayOk #[gChandraRule]) &&
  mustHold "p21.block1.replay" (replayOk #[gYouOrChandra])

#guard
  -- 6. Live `Catalog.winterTormentedLoner`:
  --    Sacrificing a creature on ETB queues a CR 603.12 reflexive trigger onto the stack (leaving
  --    opponent's creature alive during the priority window) before resolving to force opponent sacrifice!
  let gWin0 := insertObject (addPermanent (addPermanent g0 bear22 p0 p0) bearB p1 p1)
    Catalog.winterTormentedLoner p0 (.hand p0)
  let winHandId := (gWin0.player p0).hand.back!
  let winSacId := (gWin0.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let winOppSacId := (gWin0.permanentsOf p1).find? (·.name == "P21 BearB") |>.get!.id
  let (gWinEntered, _) := gWin0.move winHandId .battlefield (some p0) (cause := some testCause)
  let gWinStack := gWinEntered.receivePriority p0
  let gWinPrompt := mustApply (mustApply gWinStack p0 .pass) p1 .pass
  let gWinAfterSac := mustApply gWinPrompt p0 (.choosePermanents #[winSacId])
  let gWinReflRes := mustApply (mustApply gWinAfterSac p0 .pass) p1 .pass
  let gWinDone := mustApply gWinReflRes p1 (.choosePermanents #[winOppSacId])
  let winterOk :=
    gWinAfterSac.pending == .none &&
    gWinAfterSac.stack.size == 1 &&
    (gWinAfterSac.permanentsOf p1).any (·.name == "P21 BearB") &&
    gWinDone.pending == .none &&
    gWinDone.stack.isEmpty &&
    !(gWinDone.permanentsOf p1).any (·.name == "P21 BearB")
  mustHold "p21_winter" winterOk &&
  mustHold "p21.block1.replay" (replayOk #[gWinAfterSac]) &&
  mustHold "p21.block1.replay" (replayOk #[gWinDone])

end Part28dG3

-- Block 2: Live Ant-Man's Army, Super Hero Civil War Ch. III, Windcrag Siege stacking,
-- Extrapolate the Impossible (2p + 3p interactive opponent choice), `Effect.beneficialHint` / Agent
-- own-creature targeting on 4 live cards, and `isLandwalkUnblockable` via `EvalExpr`.
namespace Part28dG4

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand miniAfterDraw p0

private def bear22 : CardDef := creature "P21 Bear" (ManaCost.ofGeneric 2) #[.bear] 2 2

private def bearB : CardDef := creature "P21 BearB" (ManaCost.ofGeneric 2) #[.bear] 2 2

#guard
  -- 7. Live `Catalog.antManSArmy`:
  --    ETB trigger stacks WITHOUT prompting at trigger announcement (CR 603.3c);
  --    mode choice happens ON RESOLUTION (CR 608.2d), creating the chosen Treasure token.
  let gAnt0 := insertObject g0 Catalog.antManSArmy p0 (.hand p0)
  let antHandId := (gAnt0.player p0).hand.back!
  let (gAntEntered, _) := gAnt0.move antHandId .battlefield (some p0) (cause := some testCause)
  let gAntStacked := gAntEntered.receivePriority p0
  let gAntResPrompt := mustApply (mustApply gAntStacked p0 .pass) p1 .pass
  let gAntDone := mustApply gAntResPrompt p0 (.chooseMode 1)
  let antManOk :=
    gAntStacked.pending == .none &&
    gAntStacked.stack.size == 1 &&
    (match gAntResPrompt.pending with
     | .resolutionChoice q (.chooseOption (.mode ..)) => q == p0
     | _ => false) &&
    gAntDone.pending == .none &&
    (gAntDone.permanentsOf p0).any (fun o => o.printed.isToken && gAntDone.hasSubtype o .treasure) &&
    !(gAntDone.permanentsOf p0).any (fun o => o.printed.isToken && gAntDone.hasSubtype o .food)
  -- 8. Live `Catalog.theSuperHeroCivilWar` Chapter III:
  --    `.distinct` cross-slot constraint rejects targeting the same creature twice and accepts two distinct creatures.
  let gCw0 :=
    addPermanent
      (addPermanent
        (insertObject g0 Catalog.theSuperHeroCivilWar p0 .battlefield (some p0) { counters := #[(.lore, 2)] })
        bear22 p0 p0)
      bearB p0 p0
  let cwSagaId := (gCw0.permanentsOf p0).find? (·.name == Catalog.theSuperHeroCivilWar.name) |>.get!.id
  let cwBear1Id := (gCw0.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let cwBear2Id := (gCw0.permanentsOf p0).find? (·.name == "P21 BearB") |>.get!.id
  let gCwLore3 := gCw0.withBatch (some testCause) fun g =>
    g.recordPutCounters cwSagaId .lore 1 (some p0) (cause := some testCause)
  let gCwTrigger := gCwLore3.receivePriority p0
  let gCwSlot0 := mustApply gCwTrigger p0 (.target (.permanent cwBear1Id))
  let cwSelfFightRejected :=
    match gCwSlot0.apply p0 (.target (.permanent cwBear1Id)) with
    | .error _ => true
    | .ok _ => false
  let gCwSlot1 := mustApply gCwSlot0 p0 (.target (.permanent cwBear2Id))
  let civilWarOk :=
    gCwTrigger.pending == .chooseTargets p0 &&
    cwSelfFightRejected &&
    gCwSlot1.pending == .none &&
    gCwSlot1.stack.size == 1
  -- 9. Live `Catalog.windcragSiege`:
  --    0 copies -> 1 attack trigger; 1 copy on Mardu -> 2 triggers;
  --    2 copies on Mardu -> 3 triggers (proving additive stacking rather than `.any` cap).
  let atkTrigDef : CardDef := {
    creature "P21 AttackHealer" ManaCost.empty #[.soldier] 2 2 with
    triggeredAbilities := #[TriggeredAbility.ofPattern .thisAttacks (Instruction.gainLifeFixed 1)]
  }
  let addMarduSiege (g : Game) : Game :=
    let g1 := insertObject g Catalog.windcragSiege p0 (.hand p0)
    let cid := (g1.player p0).hand.back!
    let (g2, _) := g1.putOntoBattlefield cid p0 (cause := some testCause)
    mustApply g2 p0 (.chooseMode 0)
  let runAttack (g : Game) : Nat :=
    let gComb := g.beginStep .declareAttackers
    let atkId := (gComb.permanentsOf p0).find? (·.name == "P21 AttackHealer") |>.get!.id
    let gAtk := mustApply gComb p0 (.declareAttackers #[atkId] (some p1))
    gAtk.stack.size
  let gWsBase := addPermanent g0 atkTrigDef p0 p0
  let gWsOne := addMarduSiege gWsBase
  let gWsTwo := addMarduSiege gWsOne
  let windcragOk :=
    runAttack gWsBase == 1 &&
    runAttack gWsOne == 2 &&
    runAttack gWsTwo == 3
  mustHold "p21_antMan" antManOk &&
  mustHold "p21.block2.replay" (replayOk #[gAntDone]) &&
  mustHold "p21_civilWar" civilWarOk &&
  mustHold "p21.block2.replay" (replayOk #[gCwSlot1]) &&
  mustHold "p21_windcrag" windcragOk &&
  mustHold "p21.block2.replay" (replayOk #[gWsTwo])

#guard
  let p2 : PlayerId := ⟨2⟩
  let g3 := (g0.change (.addPlayer { id := p2, name := "Liliana" }))
  -- 10. Live `Catalog.extrapolateTheImpossible`:
  --     (a) 2-player: prompts sole opponent `p1` directly.
  --     (b) 3-player: prompts `p0` to choose an opponent (`#[p1, p2]`), and picking `p2` prompts `p2`!
  let castExtrap (gBase : Game) : Game :=
    let g1 :=
      (insertObject (insertObject (insertObject gBase hillGiant p0 (.outside p0))
        crawWurm p0 (.outside p0)) Catalog.extrapolateTheImpossible p0 (.hand p0)).record
        (GameEvent.manaAdded gBase.turnNumber p0 #[{ mana := .colored .black }, { mana := .colorless }])
    let cid := (g1.player p0).hand.back!
    let gCast := mustApply (mustApply g1 p0 (.cast cid)) p0 .pay
    let gRes := mustApply (mustApply gCast p0 .pass) p1 .pass
    let gRes := if gRes.pending == .none && gRes.priority == p2 then mustApply gRes p2 .pass else gRes
    let outIds := (gRes.objects.filter (·.zone == .outside p0)).map (·.id)
    mustApply gRes p0 (.choosePermanents outIds)
  let gEx2OppPrompt := castExtrap g0
  let ex2Ids := match gEx2OppPrompt.pending with
    | .resolutionChoice q (.chooseObjects { candidates := ids, action := .extrapolatePick _, .. }) =>
      if q == p1 then ids else #[]
    | _ => #[]
  let gEx2Done := mustApply gEx2OppPrompt p1 (.choosePermanents (ex2Ids.extract 0 1))
  let gEx3PickOpp := castExtrap g3
  let gEx3P2Prompt := mustApply gEx3PickOpp p0 (.chooseMode 1)
  let ex3P2Ids := match gEx3P2Prompt.pending with
    | .resolutionChoice q (.chooseObjects { candidates := ids, action := .extrapolatePick _, .. }) =>
      if q == p2 then ids else #[]
    | _ => #[]
  let gEx3Done := mustApply gEx3P2Prompt p2 (.choosePermanents (ex3P2Ids.extract 1 2))
  let extrapolateOk :=
    ex2Ids.size == 2 &&
    (gEx2Done.player p0).hand.any (fun id => (gEx2Done.object! id).name == hillGiant.name) &&
    (match gEx3PickOpp.pending with
     | .resolutionChoice q (.chooseOption (.player ps ..)) => q == p0 && ps == #[p1, p2]
     | _ => false) &&
    ex3P2Ids.size == 2 &&
    (gEx3Done.player p0).hand.any (fun id => (gEx3Done.object! id).name == crawWurm.name)
  -- 11. Live `Effect.beneficialHint` & `Agent.choose` own-creature targeting on live
  --     `academicAscent`, `rampartHunter`, `tethermagesAdvantage`, and `smaugsFury`.
  let gAgentBoard := addPermanent (addPermanent g0 bear22 p0 p0) bearB p1 p1
  let agMyBearId := (gAgentBoard.permanentsOf p0).find? (·.name == "P21 Bear") |>.get!.id
  let agentTargetsOwn (card : CardDef) (mana : Array ManaUnit) : Bool :=
    let g1 := (insertObject gAgentBoard card p0 (.hand p0)).record (GameEvent.manaAdded g0.turnNumber p0 mana)
    let cid := (g1.player p0).hand.back!
    let gCast := mustApply g1 p0 (.cast cid)
    match Agent.choose gCast p0 with
    | some (.target (.permanent oid)) => oid == agMyBearId
    | _ => false
  let gRhBoard := insertObject gAgentBoard Catalog.rampartHunter p0 (.hand p0)
  let rhHandId := (gRhBoard.player p0).hand.back!
  let (gRhEntered, _) := gRhBoard.move rhHandId .battlefield (some p0) (cause := some testCause)
  let gRhPrompt := gRhEntered.receivePriority p0
  let rhChoice := Agent.choose gRhPrompt p0
  let rhPicksOwn :=
    match rhChoice with
    | some (.target (.permanent oid)) => (gRhPrompt.findObject? oid).any (fun o => gRhPrompt.controlledBy o p0)
    | _ => false
  let beneficialAgentOk :=
    Catalog.academicAscent.spellEffect.any (·.targetPreference == .own) &&
    Catalog.rampartHunter.triggeredAbilities[0]!.effect.targetPreference == .own &&
    Catalog.tethermagesAdvantage.spellEffect.any (·.targetPreference == .own) &&
    Catalog.smaugsFury.spellEffect.any (·.targetPreference == .own) &&
    agentTargetsOwn Catalog.academicAscent #[{ mana := .colored .white }, { mana := .colorless }] &&
    agentTargetsOwn Catalog.tethermagesAdvantage #[{ mana := .colored .green }] &&
    agentTargetsOwn Catalog.smaugsFury #[{ mana := .colored .red }, { mana := .colorless }] &&
    rhPicksOwn
  mustHold "p21_extrapolate" extrapolateOk &&
  mustHold "p21.block2.replay" (replayOk #[gEx2Done]) &&
  mustHold "p21.block2.replay" (replayOk #[gEx3Done]) &&
  mustHold "p21_beneficialAgent" beneficialAgentOk

#guard
  -- 12. `Game.isLandwalkUnblockable` delegated to `EvalExpr`:
  --     evaluates arbitrary land predicates (nonbasic landwalk & tapped landwalk).
  let nonbasicWalkDef : CardDef := {
    creature "P21 NonbasicWalker" ManaCost.empty #[.scout] 2 2 with
    keywords := #[.landwalk (.all #[.hasType .land, .not (.hasSupertype .basic)])]
  }
  let tappedWalkDef : CardDef := {
    creature "P21 TappedWalker" ManaCost.empty #[.scout] 2 2 with
    keywords := #[.landwalk (.all #[.hasType .land, .tapped true])]
  }
  let nonbasicLandDef : CardDef := { name := "P21 NonbasicLand", types := #[.land] }
  let gLwBasic := addPermanent (addPermanent (addPermanent g0 nonbasicWalkDef p0 p0) tappedWalkDef p0 p0) forest p1 p1
  let lwNbId := (gLwBasic.permanentsOf p0).find? (·.name == "P21 NonbasicWalker") |>.get!.id
  let lwTapId := (gLwBasic.permanentsOf p0).find? (·.name == "P21 TappedWalker") |>.get!.id
  let lwForId := (gLwBasic.permanentsOf p1).find? (·.name == forest.name) |>.get!.id
  let gLwNonbasic := addPermanent gLwBasic nonbasicLandDef p1 p1
  let gLwTapped := gLwBasic.record (GameEvent.tapped gLwBasic.turnNumber (gLwBasic.snapshot (gLwBasic.object! lwForId)) (cause := testCause))
  let landwalkOk :=
    !gLwBasic.isLandwalkUnblockable (gLwBasic.object! lwNbId) p1 &&
    gLwNonbasic.isLandwalkUnblockable (gLwNonbasic.object! lwNbId) p1 &&
    !gLwBasic.isLandwalkUnblockable (gLwBasic.object! lwTapId) p1 &&
    gLwTapped.isLandwalkUnblockable (gLwTapped.object! lwTapId) p1
  mustHold "p21_landwalk" landwalkOk &&
  mustHold "p21.block2.replay" (replayOk #[gLwTapped])

end Part28dG4

end Phase21Regressions

/-! ### Phase 22: Live-catalog interpreter, resolution, retargeting, `ManaSolver`, and reversal fixes
(Mister Hyde Mode 2 untargeted + multi-kind counter removal, Sylvia Tilly compound `.optional` cost,
Khan Noonien Singh non-mana `.unlessPays`, A.I.M. Scientists self-connive LKI controller,
Cloak and Dagger cross-slot retargeting legality, Forsaken Monument reachability,
`ProposalReversal` `linkedObjects` remapping, Countersculpt interactive behold,
non-indestructible `.loseKeywords`, and `orderObjects` `onTop` library owner) -/
section Phase22Regressions

-- Block 1 (Tests 1–5): Mister Hyde Mode 2, Sylvia Tilly compound cost, Khan Noonien Singh
-- non-mana `.unlessPays`, A.I.M. Scientists self-connive LKI, and Cloak & Dagger cross-slot retargeting.
namespace Part28dG5

private def p0 : PlayerId := ⟨0⟩

private def p1 : PlayerId := ⟨1⟩

private def g0 := emptyHand (emptyHand miniAfterDraw p0) p1

private def bearA : CardDef := creature "P22 BearA" ManaCost.empty #[.bear] 2 2

private def bearB : CardDef := creature "P22 BearB" ManaCost.empty #[.bear] 2 2

#guard
  -- 1. Live `Catalog.misterHydeMonsterWithin` Mode 2:
  --    (a) 1 creature with 1 counter kind -> auto-removes counter and draws a card;
  --    (b) 1 creature with 2 counter kinds (`+1/+1` + `shield`) -> opens `.counterModify`,
  --        rejects `.decline`, and choosing `.shield` removes only shield and draws;
  --    (c) 2 creatures -> opens `.chooseObjects`, rejects `.decline`, picking multi-kind creature
  --        opens `.counterModify`, choosing `.shield` removes only shield and draws.
  let runHydeMode2 (gBase : Game) : Game :=
    let gWithLib := insertObject gBase forest p0 (.library p0)
    let gUpk := gWithLib.beginStep .upkeep
    let gMode := mustApply gUpk p0 (.chooseMode 1)
    mustApply (mustApply gMode p0 .pass) p1 .pass
  let gHyde1Base :=
    addPermanent
      (addPermanent g0 Catalog.misterHydeMonsterWithin p0 p0)
      bearA p0 p0
  let hBear1Id := (gHyde1Base.permanentsOf p0).find? (·.name == "P22 BearA") |>.get!.id
  let gHyde1 := gHyde1Base.recordPutCounters hBear1Id .plusOnePlusOne 1 (byPlayer := some p0) (cause := some testCause)
  let gHyde1Done := runHydeMode2 gHyde1
  let gHydeMulti :=
    gHyde1.recordPutCounters hBear1Id .shield 1 (byPlayer := some p0) (cause := some testCause)
  let gHydeMultiPrompt := runHydeMode2 gHydeMulti
  let hydeMultiKinds :=
    match gHydeMultiPrompt.pending with
    | .resolutionChoice q (.chooseOption (.counterModify tid ks (.removeCounters 1 1 #[] _))) =>
      if q == p0 && tid == hBear1Id then ks else #[]
    | _ => #[]
  let hydeMultiDeclineErr :=
    match gHydeMultiPrompt.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let shieldIdx1 := (hydeMultiKinds.findIdx? (· == .shield)).getD 99
  let gHydeMultiDone := mustApply gHydeMultiPrompt p0 (.chooseMode shieldIdx1)
  let gHyde2Base := addPermanent gHydeMulti bearB p0 p0
  let hBear2Id := (gHyde2Base.permanentsOf p0).find? (·.name == "P22 BearB") |>.get!.id
  let gHyde2 := gHyde2Base.recordPutCounters hBear2Id .plusOnePlusOne 1 (byPlayer := some p0) (cause := some testCause)
  let gHyde2PickObj := runHydeMode2 gHyde2
  let hyde2DeclineErr :=
    match gHyde2PickObj.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let gHyde2PickKind := mustApply gHyde2PickObj p0 (.choosePermanents #[hBear1Id])
  let hyde2Kinds :=
    match gHyde2PickKind.pending with
    | .resolutionChoice q (.chooseOption (.counterModify tid ks (.removeCounters 1 1 #[] _))) =>
      if q == p0 && tid == hBear1Id then ks else #[]
    | _ => #[]
  let shieldIdx2 := (hyde2Kinds.findIdx? (· == .shield)).getD 99
  let gHyde2Done := mustApply gHyde2PickKind p0 (.chooseMode shieldIdx2)
  let hydeOk :=
    gHyde1Done.pending == .none &&
    (gHyde1Done.object! hBear1Id).status.plusOnePlusOne == 0 &&
    (gHyde1Done.player p0).hand.size == 1 &&
    hydeMultiKinds.size == 2 &&
    hydeMultiDeclineErr &&
    gHydeMultiDone.pending == .none &&
    (gHydeMultiDone.object! hBear1Id).status.counterCount .shield == 0 &&
    (gHydeMultiDone.object! hBear1Id).status.plusOnePlusOne == 1 &&
    (gHydeMultiDone.player p0).hand.size == 1 &&
    (match gHyde2PickObj.pending with
     | .resolutionChoice q (.chooseObjects { candidates := cs, .. }) =>
       q == p0 && cs.contains hBear1Id && cs.contains hBear2Id
     | _ => false) &&
    hyde2DeclineErr &&
    hyde2Kinds.size == 2 &&
    gHyde2Done.pending == .none &&
    (gHyde2Done.object! hBear1Id).status.counterCount .shield == 0 &&
    (gHyde2Done.object! hBear1Id).status.plusOnePlusOne == 1 &&
    (gHyde2Done.object! hBear2Id).status.plusOnePlusOne == 1 &&
    (gHyde2Done.player p0).hand.size == 1
  mustHold "p22_hyde" hydeOk &&
  mustHold "p22.block1.replay" (replayOk #[gHyde1Done]) &&
  mustHold "p22.block1.replay" (replayOk #[gHydeMultiDone]) &&
  mustHold "p22.block1.replay" (replayOk #[gHyde2Done])

#guard
  -- 2. Live `Catalog.sylviaTillyJoyOfDiscovery` compound `.optional` (`{1}` + exile card from GY):
  --    (a) With `{1}` in pool and 0 GY cards: `.accept` errors and leaves `{1}` unspent; `.decline` resolves cleanly.
  --    (b) With `{1}` in pool and a GY card: `.accept` pays `{1}` and opens non-declinable `.chooseObjects`
  --        (rejects `.decline`), choosing the GY card exiles it and triggers reflexive `+1/+1` counter ability.
  let gSylBase :=
    (addPermanent (addPermanent g0 Catalog.sylviaTillyJoyOfDiscovery p0 p0) bearA p0 p0).record
      (GameEvent.manaAdded g0.turnNumber p0 #[{ mana := .colorless }])
  let sylBearId := (gSylBase.permanentsOf p0).find? (·.name == "P22 BearA") |>.get!.id
  let gSylEmptyPrompt :=
    let gComb := gSylBase.beginStep .beginningOfCombat
    mustApply (mustApply gComb p0 .pass) p1 .pass
  let sylEmptyAcceptErr :=
    match gSylEmptyPrompt.apply p0 .accept with
    | .error _ => true
    | .ok _ => false
  let gSylEmptyDeclined := mustApply gSylEmptyPrompt p0 .decline
  let gSylWithGy := insertObject gSylBase forest p0 (.graveyard p0)
  let sylGyId := (gSylWithGy.player p0).graveyard.back!
  let gSylGyPrompt :=
    let gComb := gSylWithGy.beginStep .beginningOfCombat
    mustApply (mustApply gComb p0 .pass) p1 .pass
  let gSylAfterMana := mustApply gSylGyPrompt p0 .accept
  let sylExileDeclineErr :=
    match gSylAfterMana.apply p0 .decline with
    | .error _ => true
    | .ok _ => false
  let gSylExiled := mustApply gSylAfterMana p0 (.choosePermanents #[sylGyId])
  let gSylTargeted := mustApply gSylExiled p0 (.target (.permanent sylBearId))
  let gSylDone := mustApply (mustApply gSylTargeted p0 .pass) p1 .pass
  let sylviaOk :=
    (match gSylEmptyPrompt.pending with | .resolutionChoice q (.chooseBool ..) => q == p0 | _ => false) &&
    sylEmptyAcceptErr &&
    (gSylEmptyPrompt.player p0).manaPool.total == 1 &&
    gSylEmptyDeclined.pending == .none &&
    (gSylEmptyDeclined.player p0).manaPool.total == 1 &&
    (match gSylAfterMana.pending with
     | .resolutionChoice q (.chooseObjects { candidates := cs, action := .payPickThen .., .. }) =>
       q == p0 && cs == #[sylGyId]
     | _ => false) &&
    (gSylAfterMana.player p0).manaPool.total == 0 &&
    sylExileDeclineErr &&
    (gSylExiled.player p0).graveyard.isEmpty &&
    gSylExiled.objects.any (fun o => o.zone == .exile && o.name == forest.name) &&
    gSylExiled.pending == .chooseTargets p0 &&
    gSylDone.pending == .none &&
    (gSylDone.object! sylBearId).status.plusOnePlusOne == 1
  mustHold "p22_sylvia" sylviaOk &&
  mustHold "p22.block1.replay" (replayOk #[gSylEmptyDeclined]) &&
  mustHold "p22.block1.replay" (replayOk #[gSylDone])

#guard
  -- 3. Live `Catalog.khanNoonienSingh` non-mana `.unlessPays` (`.or` sacrifice nonland or discard):
  --    (a) With a nonland permanent and hand card: opens `.chooseObjects` (not `.chooseBool`),
  --        sacrificing nonland prevents 3 life loss, discarding prevents 3 life loss, declining loses 3 life,
  --        and `Agent.choose` pays rather than declining.
  --    (b) With only a land and empty hand: resolves immediately and `p1` loses 3 life without prompting.
  let triggerKhan (gBase : Game) : Game :=
    let gH := insertObject gBase Catalog.khanNoonienSingh p0 (.hand p0)
    let kId := (gH.player p0).hand.back!
    let (gEnt, _) := gH.putOntoBattlefield kId p0 (cause := some testCause)
    let gTrig := gEnt.receivePriority p0
    mustApply (mustApply gTrig p0 .pass) p1 .pass
  let gKhanFullBase := insertObject (addPermanent g0 bearB p1 p1) forest p1 (.hand p1)
  let kBearId := (gKhanFullBase.permanentsOf p1).find? (·.name == "P22 BearB") |>.get!.id
  let kHandId := (gKhanFullBase.player p1).hand.back!
  let gKhanPrompt := triggerKhan gKhanFullBase
  let gKhanSac := mustApply gKhanPrompt p1 (.choosePermanents #[kBearId])
  let gKhanDisc := mustApply gKhanPrompt p1 (.choosePermanents #[kHandId])
  let gKhanDecl := mustApply gKhanPrompt p1 .decline
  let khanAgentPays :=
    match Agent.choose gKhanPrompt p1 with
    | some (.choosePermanents ids) => ids.size == 1 && (ids[0]! == kBearId || ids[0]! == kHandId)
    | _ => false
  let gKhanUnpayableBase := addPermanent g0 forest p1 p1
  let gKhanUnpayableDone := triggerKhan gKhanUnpayableBase
  let khanOk :=
    (match gKhanPrompt.pending with
     | .resolutionChoice q (.chooseObjects { candidates := cs, action := .payPickThen .., .. }) =>
       q == p1 && cs.contains kBearId && cs.contains kHandId
     | _ => false) &&
    gKhanSac.pending == .none &&
    (gKhanSac.player p1).life == 20 &&
    (gKhanSac.permanentsOf p1).isEmpty &&
    gKhanDisc.pending == .none &&
    (gKhanDisc.player p1).life == 20 &&
    (gKhanDisc.player p1).hand.isEmpty &&
    gKhanDecl.pending == .none &&
    (gKhanDecl.player p1).life == 17 &&
    khanAgentPays &&
    gKhanUnpayableDone.pending == .none &&
    (gKhanUnpayableDone.player p1).life == 17
  -- 4. Live `Catalog.aIMScientists` self-connive LKI (CR 701.50a):
  --    `p0` enters `aIMScientists` (ETB trigger controlled by `p0`), `p1` gains control of it,
  --    then it dies before resolution -> `p1` (the LKI controller, not `p0`) draws 1 and discards 1.
  let gConn0 :=
    insertObject (insertObject (insertObject g0 forest p0 (.library p0)) forest p1 (.library p1))
      Catalog.aIMScientists p0 (.hand p0)
  let aimHandId := (gConn0.player p0).hand.back!
  let (gConnEnt, _) := gConn0.putOntoBattlefield aimHandId p0 (cause := some testCause)
  let aimBfId := (gConnEnt.permanentsOf p0).find? (·.name == Catalog.aIMScientists.name) |>.get!.id
  let gConnTrig := gConnEnt.receivePriority p0
  let gConnStolen := gConnTrig.createEffect
    (.layered (.objects #[aimBfId]) (.control p1) .indefinite) (cause := some testCause)
  let (gConnDied, _) := gConnStolen.move aimBfId (.graveyard p0) (cause := some testCause)
  let gConnRes := mustApply (mustApply gConnDied p0 .pass) p1 .pass
  let conniveLkiOk :=
    (gConnRes.player p0).hand.isEmpty &&
    (gConnRes.player p1).hand.size == 1 &&
    gConnRes.conniveSource.isSome &&
    (match gConnRes.pending with
     | .resolutionChoice q (.chooseObjects { action := .discardChain .., .. }) => q == p1
     | _ => false)
  mustHold "p22_khan" khanOk &&
  mustHold "p22.block1.replay" (replayOk #[gKhanSac]) &&
  mustHold "p22.block1.replay" (replayOk #[gKhanDisc]) &&
  mustHold "p22.block1.replay" (replayOk #[gKhanDecl]) &&
  mustHold "p22.block1.replay" (replayOk #[gKhanUnpayableDone]) &&
  mustHold "p22_conniveLki" conniveLkiOk &&
  mustHold "p22.block1.replay" (replayOk #[gConnRes])

#guard
  let p2 : PlayerId := ⟨2⟩
  let g3 := g0.change (.addPlayer { id := p2, name := "Liliana" })
  -- 5. Live `Catalog.cloakAndDaggerEntwined` cross-slot retargeting legality (CR 115.7d / 707.10c):
  --    3-player game: ETB trigger targets `(p1, p1Bear)`.
  --    `validTargetArrayForEntry (allowUnchangedIllegal := true)` rejects `(p2, p1Bear)` and accepts `(p2, p2Bear)`;
  --    interactive `offerSpellRetarget` changing slot 0 to `p2` rejects `p1Bear`, reverts to `(p1, p1Bear)` on
  --    declining slot 1, and updates to `(p2, p2Bear)` on choosing `p2Bear`.
  let gCd0 :=
    insertObject
      (addPermanent (addPermanent g3 bearA p1 p1) bearB p2 p2)
      Catalog.cloakAndDaggerEntwined p0 (.hand p0)
  let cdP1BearId := (gCd0.permanentsOf p1).find? (·.name == "P22 BearA") |>.get!.id
  let cdP2BearId := (gCd0.permanentsOf p2).find? (·.name == "P22 BearB") |>.get!.id
  let cdHandId := (gCd0.player p0).hand.back!
  let (gCdEnt, _) := gCd0.putOntoBattlefield cdHandId p0 (cause := some testCause)
  let gCdT0 := gCdEnt.receivePriority p0
  let gCdT1 := mustApply gCdT0 p0 (.target (.player p1))
  let gCdStacked := mustApply gCdT1 p0 (.target (.permanent cdP1BearId))
  let cdEntry := gCdStacked.stack[0]!
  let cdObj := gCdStacked.object! cdEntry.objectId
  let cdSpec := gCdStacked.targetSpecOf cdObj
  let cdOrigValid := gCdStacked.validTargetArrayForEntry cdEntry cdObj cdSpec
    #[Target.player p1, Target.permanent cdP1BearId] (allowUnchangedIllegal := true)
  let cdCrossSlotInvalid := !gCdStacked.validTargetArrayForEntry cdEntry cdObj cdSpec
    #[Target.player p2, Target.permanent cdP1BearId] (allowUnchangedIllegal := true)
  let cdNewPairValid := gCdStacked.validTargetArrayForEntry cdEntry cdObj cdSpec
    #[Target.player p2, Target.permanent cdP2BearId] (allowUnchangedIllegal := true)
  let gCdRetStrict0 := gCdStacked.beginResolutionChoice p0
    (.retargetStackObjects #[cdEntry.objectId] 0 cdEntry.targets (strictErrors := true))
    "Choose new targets for the copy"
  let gCdRetSlot1 := mustApply gCdRetStrict0 p0 (.chooseMode p2.idx)
  let cdRetRejectsP1Bear :=
    match gCdRetSlot1.apply p0 (.choosePermanents #[cdP1BearId]) with
    | .error _ => true
    | .ok _ => false
  let gCdRetDeclined := mustApply gCdRetSlot1 p0 .decline
  let gCdRetUpdated := mustApply gCdRetSlot1 p0 (.choosePermanents #[cdP2BearId])
  let gCdOffer0 := gCdStacked.offerSpellRetarget p0 cdEntry.objectId 0
  let gCdOfferUpdated := mustApply (mustApply gCdOffer0 p0 (.chooseMode p2.idx)) p0 (.choosePermanents #[cdP2BearId])
  let cloakRetargetOk :=
    cdOrigValid &&
    cdCrossSlotInvalid &&
    cdNewPairValid &&
    cdRetRejectsP1Bear &&
    gCdRetDeclined.pending == .none &&
    gCdRetDeclined.stack[0]!.targets == #[Target.player p1, Target.permanent cdP1BearId] &&
    gCdRetUpdated.pending == .none &&
    gCdRetUpdated.stack[0]!.targets == #[Target.player p2, Target.permanent cdP2BearId] &&
    gCdOfferUpdated.pending == .none &&
    gCdOfferUpdated.stack[0]!.targets == #[Target.player p2, Target.permanent cdP2BearId]
  mustHold "p22_cloakRetarget" cloakRetargetOk &&
  mustHold "p22.block1.replay" (replayOk #[gCdRetDeclined]) &&
  mustHold "p22.block1.replay" (replayOk #[gCdRetUpdated])

end Part28dG5

end Phase22Regressions

end Mtg.Engine.EventTests.Shard1_4
end
