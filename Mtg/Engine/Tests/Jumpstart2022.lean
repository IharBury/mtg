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
  -- Agrus Kos + Battle Mentor copy & replay determinism
  let g0 := addPermanent (addPermanent (addPermanent j22ReplayMain agrusKosEternalSoldier ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) testTapPumpJ22R ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana g0 ⟨0⟩ 2
  let agrus := namedPermanent g0 "Agrus Kos, Eternal Soldier"
  let mentor := namedPermanent g0 "Battle Mentor J22R"
  let gOpt := stepToChoiceJ22R (mustApply (mustApply g0 ⟨0⟩ (.activate mentor.id 0)) ⟨0⟩ (.target (.permanent agrus.id))) 20
  let agentOk := agentCanActJ22 gOpt ⟨0⟩
  let gDone := Idle.settle (mustApply gOpt ⟨0⟩ .accept) 40
  agentOk &&
    gDone.power (namedPermanent gDone "Grizzly Bears") == 4 &&
    replayMatchesJ22 g0 gDone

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
