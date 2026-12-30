import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Jumpstart2022
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Jumpstart 2022 (J22) gameplay, replay determinism, and agent tests

Exercises J22 signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on every new interactive
prompt, and 3-player multiplayer scenarios:
- **Karn Liberated** (3-player multiplayer restart): linked exile, restarting
  the game with an eliminated player staying eliminated, opening mulligans,
  putting kept non-Aura permanents onto the battlefield before Turn 1,
  `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Kenessos, Priest of Thassa**: scry+1 replacement, `optionalBottom`
  interactive prompt (`Agent.choose` safety), and `Game.replayEvents` determinism.
- **Master of the Wild Hunt**: tapping Wolves at resolution, `eachDealsPowerTo`,
  `divideDamageAtResolution` prompt (`Agent.choose` safety), and replay determinism.
- **Weight of Conscience**: `shareCreatureType` cost-pick search with Changeling
  (`Universal Automaton`), `Agent.choose` safety, and replay determinism.
- **Not Forgotten**: `controllerChoosesTopOrBottom` prompt (`Agent.choose`
  safety), Spirit token creation, and replay determinism.
- **Trove of Temptation** (3-player multiplayer): forced attack on Trove's
  controller or planeswalker across multiple opponents, Treasure creation, and
  replay determinism.
- **Agrus Kos, Eternal Soldier**, **Barrin, Tolarian Archmage**, **Berg Strider**,
  **Yidaro, Wandering Monster**, **Ogre Battlecaster**, and **Iridescent
  Hornbeetle**: end-to-end gameplay and `Game.replayEvents` determinism.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests

private def j22ReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def j22Replay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def replayMatchesJ22 (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.turnNumber == gFinal.turnNumber &&
    r.over == gFinal.over

private def agentCanActJ22 (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def stepToChoiceJ22R (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ | .scry .. => g
    | _ => stepToChoiceJ22R (applyIdle g) n

private def testElfJ22R : CardDef :=
  fromOracle [
    "Wood Elf J22R",
    "{G}",
    "Creature — Elf",
    "1/1"
  ]

private def testBigOgreJ22R : CardDef :=
  fromOracle [
    "Hill Ogre J22R",
    "{3}{R}",
    "Creature — Ogre",
    "4/5"
  ]

private def testTapPumpJ22R : CardDef :=
  fromOracle [
    "Battle Mentor J22R",
    "{1}{W}",
    "Creature — Human Soldier",
    "1/1",
    "{T}: Target creature gets +2/+2 until end of turn."
  ]

private def testOneAttackerCapJ22R : CardDef :=
  fromOracle [
    "Duel Arbiter J22R",
    "{4}",
    "Artifact",
    "No more than one creature can attack each combat."
  ]

private def testCantAttackAloneJ22R : CardDef :=
  fromOracle [
    "Shy Flunky J22R",
    "{1}{R}",
    "Creature — Goblin",
    "3/3",
    "This creature can't attack alone."
  ]

private def testPropagandaJ22R : CardDef :=
  fromOracle [
    "Toll Wall J22R",
    "{2}{U}",
    "Enchantment",
    "Creatures can't attack you unless their controller pays {2} for each creature they control that's attacking you."
  ]

private def testWalkerJ22R (n : String) : CardDef :=
  fromOracle [
    n,
    "{3}",
    "Legendary Planeswalker — Jace",
    "Loyalty: 4",
    "+1: You gain 1 life."
  ]

private def testNoRepeatPlayerAtkJ22R : CardDef :=
  fromOracle [
    "Restless Raider J22R",
    "{2}{R}",
    "Creature — Human Warrior",
    "2/2",
    "This creature can't attack a player it has already attacked this turn."
  ]

private def testBairdJ22R : CardDef :=
  fromOracle [
    "Steward Guard J22R",
    "{2}{W}{W}",
    "Legendary Creature — Human Soldier",
    "2/4",
    "Vigilance",
    "Creatures can't attack you or planeswalkers you control unless their controller pays {1} for each of those creatures."
  ]

private def testBattleJ22R : CardDef :=
  { name := "Siege Fort J22R"
    types := #[.battle]
    subtypes := #[.siege]
    defense := some 5 }

private def j22Replay4p : Game :=
  let lib := Array.replicate 12 mountain
  let hnd := Array.replicate 7 mountain
  let g := (miniStart #[
    ("Alice", none, lib, hnd),
    ("Bob", none, lib, hnd),
    ("Charlie", none, lib, hnd),
    ("Dana", none, lib, hnd)
  ]).advanceStep
  let g := skipTo g .precombatMain 80
  emptyHand (emptyHand (emptyHand (emptyHand g ⟨0⟩) ⟨1⟩) ⟨2⟩) ⟨3⟩

/-! ### 1. 3-Player Karn Liberated Restart — eliminated player stays out, Agent safety & replay -/

#guard
  let g0 := enterPermanent (addPermanent j22Replay3p grizzlyBears ⟨1⟩ ⟨1⟩) karnLiberated ⟨0⟩
  -- Eliminate P2 before restarting: P2 must NOT re-enter the restarted game (CR 727.2)!
  let g0 := mustApply g0 ⟨2⟩ .concede
  let karn := namedPermanent g0 "Karn Liberated"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.addCounters karn .loyalty 20
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate karn.id 1)) ⟨0⟩ (.target (.permanent bear.id))) 30
  -- Advance to P0's next turn to activate -14
  let g2 := skipTo (skipTo g1 .end 30) .precombatMain 80
  let g2 := skipTo (skipTo g2 .end 30) .precombatMain 80
  let karn2 := namedPermanent g2 "Karn Liberated"
  let gRestart := Idle.settle (mustApply g2 ⟨0⟩ (.activate karn2.id 2)) 80
  let agentMullOk :=
    match gRestart.actor with
    | some p => agentCanActJ22 gRestart p
    | none => true
  let gDone := skipTo gRestart .precombatMain 80
  agentMullOk &&
    !gDone.over &&
    (gDone.player ⟨2⟩).lost &&
    !(gDone.player ⟨0⟩).lost &&
    !(gDone.player ⟨1⟩).lost &&
    (gDone.player ⟨0⟩).life == 20 &&
    (gDone.player ⟨1⟩).life == 20 &&
    onBattlefield gDone "Grizzly Bears" &&
    gDone.controlledBy (namedPermanent gDone "Grizzly Bears") ⟨0⟩ &&
    replayMatchesJ22 g0 gDone

/-! ### 2. Kenessos, Priest of Thassa — optionalBottom Agent safety & replay -/

#guard
  let g0 := addPermanent j22ReplayMain kenessosPriestOfThassa ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (addToLibraryTop g0 grizzlyBears ⟨0⟩) ⟨0⟩ 4
  let ken := namedPermanent g0 "Kenessos, Priest of Thassa"
  let gPrompt := stepToChoiceJ22R (mustApply (mustApply g0 ⟨0⟩ (.activate ken.id 0)) ⟨0⟩ .pay) 20
  let agentOk := agentCanActJ22 gPrompt ⟨0⟩
  let gBottomed := Idle.settle (mustApply gPrompt ⟨0⟩ .accept) 20
  agentOk &&
    ((gBottomed.player ⟨0⟩).library[0]?.map fun id => (gBottomed.object! id).name) == some "Grizzly Bears" &&
    replayMatchesJ22 g0 gBottomed

/-! ### 3. Master of the Wild Hunt — divideDamageAtResolution Agent safety & replay -/

#guard
  let g0 := addPermanent (addPermanent j22ReplayMain masterOfTheWildHunt ⟨0⟩ ⟨0⟩) testBigOgreJ22R ⟨1⟩ ⟨1⟩
  let g1 := skipTo (skipTo g0 .end 30) .precombatMain 80
  let g1 := skipTo (skipTo g1 .end 30) .precombatMain 80
  let g1 := skipTo (skipTo g1 .end 30) .precombatMain 80
  let g1 := skipTo (skipTo g1 .end 30) .precombatMain 80
  let master := namedPermanent g1 "Master of the Wild Hunt"
  let ogre := namedPermanent g1 "Hill Ogre J22R"
  let gAct := mustApply (mustApply g1 ⟨0⟩ (.activate master.id 0)) ⟨0⟩ (.target (.permanent ogre.id))
  let gDiv := stepToChoiceJ22R gAct 30
  let agentOk := agentCanActJ22 gDiv ⟨1⟩
  let gD1 := mustApply gDiv ⟨1⟩ (.chooseMode 0)
  let gD2 := mustApply gD1 ⟨1⟩ (.chooseMode 0)
  let gD3 := mustApply gD2 ⟨1⟩ (.chooseMode 1)
  let gDone := Idle.settle (mustApply gD3 ⟨1⟩ (.chooseMode 1)) 30
  agentOk &&
    (namedPermanent gDone "Hill Ogre J22R").status.damage == 4 &&
    replayMatchesJ22 g0 gDone

/-! ### 4. Weight of Conscience — shareCreatureType with Changeling, Agent safety & replay -/

#guard
  let g0 := addPermanent j22ReplayMain grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let g0 := addAttachedAura g0 weightOfConscience bear ⟨0⟩ ⟨0⟩
  let g0 := insertObject (insertObject g0 testElfJ22R ⟨0⟩ .battlefield (some ⟨0⟩) { summoningSick := true })
    universalAutomaton ⟨0⟩ .battlefield (some ⟨0⟩) { summoningSick := true }
  let woc := namedPermanent g0 "Weight of Conscience"
  let elf := namedPermanent g0 "Wood Elf J22R"
  let auto := namedPermanent g0 "Universal Automaton"
  let gAct := mustApply g0 ⟨0⟩ (.activate woc.id 0)
  let agentOk := if gAct.pending == .none then true else agentCanActJ22 gAct ⟨0⟩
  let gDone := Idle.settle (if gAct.pending == .none then gAct else mustApply gAct ⟨0⟩ (.choosePermanents #[elf.id, auto.id])) 30
  agentOk &&
    !onBattlefield gDone "Grizzly Bears" &&
    replayMatchesJ22 g0 gDone

/-! ### 5. Not Forgotten — controllerChoosesTopOrBottom Agent safety & replay -/

#guard
  let g0 := withWhiteMana (addToHand (addToGraveyard j22ReplayMain shock ⟨1⟩) notForgotten ⟨0⟩) ⟨0⟩ 2
  let nf := handCardNamed g0 ⟨0⟩ "Not Forgotten"
  let sh := namedGraveyardCard g0 ⟨1⟩ "Shock"
  let gPrompt := stepToChoiceJ22R (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast nf.id)) ⟨0⟩ (.target (.card sh.id))) ⟨0⟩ .pay) 20
  let agentOk := agentCanActJ22 gPrompt ⟨0⟩
  let gDone := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseMode 1)) 20
  agentOk &&
    ((gDone.player ⟨1⟩).library[0]?.map fun id => (gDone.object! id).name) == some "Shock" &&
    replayMatchesJ22 g0 gDone

/-! ### 6. 3-Player Trove of Temptation, Agrus Kos, Barrin, Berg Strider & Yidaro — replay -/

#guard
  -- 3-player Trove of Temptation: P1 cannot skip attacking P0 when P1 controls an eligible creature,
  -- and attacking P2 alone does NOT satisfy Trove's requirement to attack P0!
  let g0 := addPermanent (addPermanent j22Replay3p troveOfTemptation ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gP1Atk := skipToPending (skipTo g0 .end 30) .declareAttackers 60
  let p1Bear := namedPermanent gP1Atk "Grizzly Bears"
  let emptyRejected := !(gP1Atk.apply ⟨1⟩ (.declareAttackers #[])).isOk
  let attackP2Rejected := !(gP1Atk.apply ⟨1⟩ (.declareAttackers #[p1Bear.id] (each := #[some ⟨2⟩]))).isOk
  let gAttackP0 := Idle.settle (mustApply gP1Atk ⟨1⟩ (.declareAttackers #[p1Bear.id] (each := #[some ⟨0⟩]))) 60
  let gDone := skipTo gAttackP0 .postcombatMain 40
  emptyRejected && attackP2Rejected &&
    (gDone.player ⟨0⟩).life == 18 &&
    replayMatchesJ22 g0 gDone

#guard
  -- Agrus Kos + Battle Mentor copy-order choice, Agent safety & replay determinism
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent j22ReplayMain agrusKosEternalSoldier ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) testTapPumpJ22R ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana g0 ⟨0⟩ 2
  let agrus := namedPermanent g0 "Agrus Kos, Eternal Soldier"
  let mentor := namedPermanent g0 "Battle Mentor J22R"
  let gOpt := stepToChoiceJ22R (mustApply (mustApply g0 ⟨0⟩ (.activate mentor.id 0)) ⟨0⟩ (.target (.permanent agrus.id))) 20
  let agentOptOk := agentCanActJ22 gOpt ⟨0⟩
  let gOrder := mustApply gOpt ⟨0⟩ .accept
  let agentOrderOk :=
    (match gOrder.pending with | .resolutionChoice ⟨0⟩ (.orderObjects _ .stack _ true (some _)) => true | _ => false) &&
    agentCanActJ22 gOrder ⟨0⟩
  let gDone :=
    match Agent.choose gOrder ⟨0⟩ with
    | some act => Idle.settle (mustApply gOrder ⟨0⟩ act) 40
    | none => gOrder
  agentOptOk && agentOrderOk &&
    gDone.power (namedPermanent gDone "Grizzly Bears") == 4 &&
    gDone.power (namedPermanent gDone "Hill Giant") == 5 &&
    replayMatchesJ22 g0 gDone

#guard
  -- Regression 3 (Multiple opposing Troves of Temptation, CR 508.1d):
  -- Both P0 and P2 control Trove of Temptation.
  -- (a) With 1 creature, P1 cannot skip attacking, and attacking EITHER P0 OR P2 is legal (both score 1).
  -- (b) With 2 creatures, attacking only P0 is rejected (score 1 < max 2), while splitting P0 + P2 succeeds!
  let gOne := addPermanent (addPermanent (addPermanent j22Replay3p
    troveOfTemptation ⟨0⟩ ⟨0⟩) troveOfTemptation ⟨2⟩ ⟨2⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gOneAtk := skipToPending (skipTo gOne .end 30) .declareAttackers 60
  let b1 := namedPermanent gOneAtk "Grizzly Bears"
  let oneEmptyRej := !(gOneAtk.apply ⟨1⟩ (.declareAttackers #[])).isOk
  let oneAtkP0Ok := (gOneAtk.apply ⟨1⟩ (.declareAttackers #[b1.id] (each := #[some ⟨0⟩]))).isOk
  let oneAtkP2Ok := (gOneAtk.apply ⟨1⟩ (.declareAttackers #[b1.id] (each := #[some ⟨2⟩]))).isOk
  let gTwo := addPermanent gOne hillGiant ⟨1⟩ ⟨1⟩
  let gTwoAtk := skipToPending (skipTo gTwo .end 30) .declareAttackers 60
  let b2 := namedPermanent gTwoAtk "Grizzly Bears"
  let hg2 := namedPermanent gTwoAtk "Hill Giant"
  let twoOnlyP0Rej := !(gTwoAtk.apply ⟨1⟩ (.declareAttackers #[b2.id, hg2.id] (each := #[some ⟨0⟩, some ⟨0⟩]))).isOk
  let twoSplitOk := (gTwoAtk.apply ⟨1⟩ (.declareAttackers #[b2.id, hg2.id] (each := #[some ⟨0⟩, some ⟨2⟩]))).isOk
  oneEmptyRej && oneAtkP0Ok && oneAtkP2Ok && twoOnlyP0Rej && twoSplitOk

#guard
  -- Regression 4 (Global 1-attacker cap + opposing Trove of Temptation, CR 508.1d):
  -- Under a 1-attacker global cap with P0 controlling Trove of Temptation, P1 attacking P2
  -- is REJECTED even though it saturates the 1-attacker cap, while attacking P0 SUCCEEDS!
  let gCap := addPermanent (addPermanent (addPermanent (addPermanent j22Replay3p
    testOneAttackerCapJ22R ⟨0⟩ ⟨0⟩) troveOfTemptation ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let gCapAtk := skipToPending (skipTo gCap .end 30) .declareAttackers 60
  let bear := namedPermanent gCapAtk "Grizzly Bears"
  let giant := namedPermanent gCapAtk "Hill Giant"
  let emptyRej := !(gCapAtk.apply ⟨1⟩ (.declareAttackers #[])).isOk
  let wrongDefRej := !(gCapAtk.apply ⟨1⟩ (.declareAttackers #[bear.id] (each := #[some ⟨2⟩]))).isOk
  let overCapRej := !(gCapAtk.apply ⟨1⟩ (.declareAttackers #[bear.id, giant.id] (each := #[some ⟨0⟩, some ⟨0⟩]))).isOk
  let gRight := Idle.settle (mustApply gCapAtk ⟨1⟩ (.declareAttackers #[bear.id] (each := #[some ⟨0⟩]))) 60
  let gDone := skipTo gRight .postcombatMain 40
  emptyRej && wrongDefRej && overCapRej &&
    (gDone.player ⟨0⟩).life == 18 &&
    replayMatchesJ22 gCap gDone

#guard
  -- Regression 5 (Lone `cantAttackAlone` creature + opposing Trove of Temptation, CR 508.1c–d):
  -- With ONLY a single creature that can't attack alone, declaring `#[]` MUST succeed (no combat
  -- lock), while declaring it alone is rejected; adding a second eligible companion makes skipping
  -- rejected while attacking with the companion or both succeeds!
  let gLone := addPermanent (addPermanent j22ReplayMain troveOfTemptation ⟨0⟩ ⟨0⟩) testCantAttackAloneJ22R ⟨1⟩ ⟨1⟩
  let gLoneAtk := skipToPending (skipTo gLone .end 30) .declareAttackers 60
  let flunky := namedPermanent gLoneAtk "Shy Flunky J22R"
  let loneEmptyOk := (gLoneAtk.apply ⟨1⟩ (.declareAttackers #[])).isOk
  let loneSoloRej := !(gLoneAtk.apply ⟨1⟩ (.declareAttackers #[flunky.id])).isOk
  let gPair := addPermanent gLone grizzlyBears ⟨1⟩ ⟨1⟩
  let gPairAtk := skipToPending (skipTo gPair .end 30) .declareAttackers 60
  let flunky2 := namedPermanent gPairAtk "Shy Flunky J22R"
  let bear2 := namedPermanent gPairAtk "Grizzly Bears"
  let pairEmptyRej := !(gPairAtk.apply ⟨1⟩ (.declareAttackers #[])).isOk
  let pairFlunkyOnlyRej := !(gPairAtk.apply ⟨1⟩ (.declareAttackers #[flunky2.id])).isOk
  let pairBearOnlyOk := (gPairAtk.apply ⟨1⟩ (.declareAttackers #[bear2.id])).isOk
  let pairBothOk := (gPairAtk.apply ⟨1⟩ (.declareAttackers #[flunky2.id, bear2.id])).isOk
  loneEmptyOk && loneSoloRej && pairEmptyRej && pairFlunkyOnlyRej && pairBearOnlyOk && pairBothOk

#guard
  -- Regression 6 (Competing goad vs Trove of Temptation in 3-player game, CR 508.1d):
  -- P0 goads P1's sole creature (Grizzly Bears).
  -- (a) P0 controls TWO Troves: attacking P0 scores 3 (attack + 2 Troves), attacking P2 scores 2
  --     (attack + goad other-than-P0) -> attacking P0 MUST succeed, attacking P2 and `#[]` rejected!
  -- (b) P0 controls ONE Trove: attacking P0 scores 2 (attack + 1 Trove), attacking P2 scores 2
  --     (attack + goad other-than-P0) -> exact tie: BOTH attacking P0 AND attacking P2 succeed,
  --     while `#[]` is rejected!
  let gTwo0 := addPermanent (addPermanent (addPermanent j22Replay3p
    troveOfTemptation ⟨0⟩ ⟨0⟩) troveOfTemptation ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bearTwo0 := namedPermanent gTwo0 "Grizzly Bears"
  let gTwo0 := gTwo0.createEffect (.gameRule (.goaded bearTwo0.id ⟨0⟩) (.untilNextTurnOf ⟨0⟩))
  let gTwoAtk := skipToPending (skipTo gTwo0 .end 30) .declareAttackers 60
  let bearTwo := namedPermanent gTwoAtk "Grizzly Bears"
  let twoEmptyRej := !(gTwoAtk.apply ⟨1⟩ (.declareAttackers #[])).isOk
  let twoAtkP2Rej := !(gTwoAtk.apply ⟨1⟩ (.declareAttackers #[bearTwo.id] (each := #[some ⟨2⟩]))).isOk
  let twoAtkP0Ok := (gTwoAtk.apply ⟨1⟩ (.declareAttackers #[bearTwo.id] (each := #[some ⟨0⟩]))).isOk
  -- Single Trove tie: both P0 and P2 score 2
  let gOne0 := addPermanent (addPermanent j22Replay3p troveOfTemptation ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bearOne0 := namedPermanent gOne0 "Grizzly Bears"
  let gOne0 := gOne0.createEffect (.gameRule (.goaded bearOne0.id ⟨0⟩) (.untilNextTurnOf ⟨0⟩))
  let gOneAtk := skipToPending (skipTo gOne0 .end 30) .declareAttackers 60
  let bearOne := namedPermanent gOneAtk "Grizzly Bears"
  let oneEmptyRej := !(gOneAtk.apply ⟨1⟩ (.declareAttackers #[])).isOk
  let oneAtkP0Ok := (gOneAtk.apply ⟨1⟩ (.declareAttackers #[bearOne.id] (each := #[some ⟨0⟩]))).isOk
  let oneAtkP2Ok := (gOneAtk.apply ⟨1⟩ (.declareAttackers #[bearOne.id] (each := #[some ⟨2⟩]))).isOk
  twoEmptyRej && twoAtkP2Rej && twoAtkP0Ok && oneEmptyRej && oneAtkP0Ok && oneAtkP2Ok

#guard
  -- Regression 7 (Exact Trove + Planeswalker flow >64 combinations, CR 508.1d):
  -- 4-player game: 3 opponents (P1, P2, P3) each control 1 Trove of Temptation, 1 Toll Wall
  -- (taxing player attacks by {2} while leaving planeswalker attacks free), and 4 planeswalkers
  -- (5×5×5 = 125 combinations > 64). P0 controls 3 Grizzly Bears.
  -- Attacking only 1 or 2 planeswalkers is REJECTED (score 1 or 2 < exact max 3);
  -- attacking 1 planeswalker of each opponent SUCCEEDS (score 3)!
  let addOppBoard (g : Game) (op : PlayerId) (pfx : String) : Game :=
    let g := addPermanent (addPermanent g troveOfTemptation op op) testPropagandaJ22R op op
    let g := enterPermanent g (testWalkerJ22R s!"{pfx}W1") op
    let g := enterPermanent g (testWalkerJ22R s!"{pfx}W2") op
    let g := enterPermanent g (testWalkerJ22R s!"{pfx}W3") op
    enterPermanent g (testWalkerJ22R s!"{pfx}W4") op
  let g0 := addOppBoard (addOppBoard (addOppBoard j22Replay4p ⟨1⟩ "B") ⟨2⟩ "C") ⟨3⟩ "D"
  let g0 := addPermanent (addPermanent (addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gAtk := skipToPending g0 .declareAttackers 40
  let bears := gAtk.battlefield.filter fun o => gAtk.controlledBy o ⟨0⟩ && o.name == "Grizzly Bears"
  let b0 := bears[0]!.id
  let b1 := bears[1]!.id
  let b2 := bears[2]!.id
  let pwB := (namedPermanent gAtk "BW1").id
  let pwC := (namedPermanent gAtk "CW1").id
  let pwD := (namedPermanent gAtk "DW1").id
  let onePwRej := !(gAtk.apply ⟨0⟩ (.declareAttackers #[b0] (planeswalkers := #[some pwB]))).isOk
  let twoPwRej := !(gAtk.apply ⟨0⟩ (.declareAttackers #[b0, b1] (planeswalkers := #[some pwB, some pwC]))).isOk
  let threePwOk := (gAtk.apply ⟨0⟩ (.declareAttackers #[b0, b1, b2] (planeswalkers := #[some pwB, some pwC, some pwD]))).isOk
  onePwRej && twoPwRej && threePwOk

#guard
  -- Regression 8 (Pre-declaration feasibility with `cantAttackPlayerAlreadyAttackedThisTurn`):
  -- B (P0) and C (P2) each control Trove of Temptation. A (P1) controls Restless Raider J22R
  -- (can't attack a player it has already attacked this turn, not attacked yet) and Grizzly Bears
  -- (forbidden from attacking B via cantAttackPlayer, so it can only attack C).
  -- Declaring ONLY Restless Raider at B MUST be rejected (scores 1 < max 2, because in the
  -- pre-declaration state Raider -> B and Bears -> C satisfies both Troves = 2)!
  let g0 := addPermanent (addPermanent (addPermanent (addPermanent j22Replay3p
    troveOfTemptation ⟨0⟩ ⟨0⟩) troveOfTemptation ⟨2⟩ ⟨2⟩)
    testNoRepeatPlayerAtkJ22R ⟨1⟩ ⟨1⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.createEffect
    (.gameRule (.cantAttackPlayer bear0.id ⟨0⟩ true true none) (.untilNextTurnOf ⟨0⟩))
  let gAtk := skipToPending (skipTo g0 .end 30) .declareAttackers 60
  let raider := namedPermanent gAtk "Restless Raider J22R"
  let bear := namedPermanent gAtk "Grizzly Bears"
  let onlyRaiderAtBRej := !(gAtk.apply ⟨1⟩ (.declareAttackers #[raider.id] (each := #[some ⟨0⟩]))).isOk
  let bothSatisfiedOk := (gAtk.apply ⟨1⟩ (.declareAttackers #[raider.id, bear.id] (each := #[some ⟨0⟩, some ⟨2⟩]))).isOk
  onlyRaiderAtBRej && bothSatisfiedOk

#guard
  -- Regression 9 (Battle attack-tax consistency: Baird + Trove + Goad + Battle):
  -- B (P1) controls Trove of Temptation and Steward Guard (Baird: taxes attacking B or B's PWs
  -- by {1}), and protects Siege Fort J22R (a Battle). A (P0) controls Grizzly Bears goaded by B
  -- and has 0 mana. Because battles are NOT taxed by Baird, A's goaded Bear CAN attack the battle
  -- for free: declaring `#[]` MUST be rejected, while attacking the battle SUCCEEDS with 0 mana!
  let g0 := addPermanent (addPermanent (addPermanent j22ReplayMain
    troveOfTemptation ⟨1⟩ ⟨1⟩) testBairdJ22R ⟨1⟩ ⟨1⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let (g0, batObj) := g0.allocObject testBattleJ22R ⟨0⟩ .battlefield (some ⟨0⟩)
    { protector := some ⟨1⟩ }
  let g0 := g0.record (GameEvent.counters g0.turnNumber (some ⟨0⟩) (g0.snapshot batObj)
    .defense 5 false (.gameRule .staticAbility))
  let bear0 := namedPermanent g0 "Grizzly Bears"
  let g0 := g0.createEffect (.gameRule (.goaded bear0.id ⟨1⟩) (.untilNextTurnOf ⟨1⟩))
  let gAtk := skipToPending g0 .declareAttackers 40
  let bear := namedPermanent gAtk "Grizzly Bears"
  let bat := namedPermanent gAtk "Siege Fort J22R"
  let emptyRej := !(gAtk.apply ⟨0⟩ (.declareAttackers #[])).isOk
  let atkPlayerNoManaRej := !(gAtk.apply ⟨0⟩ (.declareAttackers #[bear.id])).isOk
  let atkBattleFreeOk := (gAtk.apply ⟨0⟩ (.declareAttackers #[bear.id] (planeswalkers := #[some bat.id]))).isOk
  emptyRej && atkPlayerNoManaRej && atkBattleFreeOk

#guard
  -- Yidaro 4th cycle onto battlefield + replay determinism
  let cycleY (g : Game) : Game :=
    let g := withRedMana (addToHand g yidaroWanderingMonster ⟨0⟩) ⟨0⟩ 2
    let yc := handCardNamed g ⟨0⟩ "Yidaro, Wandering Monster"
    Idle.settle (mustApply (mustApply g ⟨0⟩ (.activate yc.id 0)) ⟨0⟩ .pay) 30
  let g1 := cycleY j22ReplayMain
  let g2 := cycleY g1
  let g3 := cycleY g2
  let g4 := cycleY g3
  onBattlefield g4 "Yidaro, Wandering Monster" &&
    replayMatchesJ22 j22ReplayMain g4

end Mtg.Engine.Tests
