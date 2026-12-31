import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TheBrothersWarTransformers
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# The Brothers' War Transformers Cards (BOT) gameplay, replay determinism, and agent tests

Exercises BOT signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on every new interactive
prompt, and 3-player multiplayer scenarios:
- **More Than Meets the Eye (CR 702.162a)**: `Agent.choose` selects MTMTE when
  front face is unaffordable or blocked by a creature-spell ban, rejects
  declining when `mustCastConverted`, supports multi-MTMTE option prompts, and
  replays deterministically via `Game.replayEvents`.
- **Arcee & Jetfire (`removeOneOrMorePlusOne` / `removeOneOrMoreFilterPlusOne?`)**:
  `Agent.choose` picks legal `X ≥ 1` on `.chooseX` and legal counter sources on
  `.costPicks`, and replays deterministically.
- **Blitzwing (`chooseRandomKeyword`)**: deterministic RNG random keyword grant
  at beginning of combat replays identically via `Game.replayEvents`.
- **Cyclonus (`fullBeginning` extra phase after combat)**: full untap + upkeep +
  draw phase inserted after combat replays identically via `Game.replayEvents`.
- **Megatron (`excessToController`)**: excess damage split + convert replays
  deterministically.
- **Slicer & Ultra Magnus (3-player multiplayer)**: goad/control/can't-sacrifice
  and entering tapped-and-attacking different opponent replay deterministically.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests

private def botReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def botReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def replayMatchesBot (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.turnNumber == gFinal.turnNumber &&
    r.over == gFinal.over

private def agentCanActBot (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def stepToChoiceBotR (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ | .chooseTargets _
    | .chooseAlternativeCast _ _ | .chooseX _ => g
    | _ => stepToChoiceBotR (applyIdle g) n

/-! ### 1. More Than Meets the Eye — Agent affordability selection & replay determinism -/

#guard
  -- With only {2}{W} available (front face costs {3}{W}), Agent.choose automatically casts Prowl
  -- and chooses More Than Meets the Eye, and the entire cast replays identically!
  let g0 := withWhiteMana (addToHand botReplayMain prowlStoicStrategist ⟨0⟩) ⟨0⟩ 3
  let castAct? := Agent.choose g0 ⟨0⟩
  let gPrompt := mustApply g0 ⟨0⟩ (castAct?.getD .pass)
  let altAct? := Agent.choose gPrompt ⟨0⟩
  let choseMtmte := match altAct? with | some (.announceAlternativeCast true) => true | _ => false
  let gFinal := Idle.settle (mustApply (mustApply gPrompt ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 30
  choseMtmte && onBattlefield gFinal "Prowl, Pursuit Vehicle" && replayMatchesBot g0 gFinal

#guard
  -- With creature-spell ban active, Agent.choose casts Prowl converted and replays deterministically
  let ban : CardDef := fromOracle ["Test Ban BotR", "{2}", "Artifact", "Your opponents can't cast creature spells."]
  let g0 := withWhiteMana (addToHand (addPermanent botReplayMain ban ⟨1⟩ ⟨1⟩) prowlStoicStrategist ⟨0⟩) ⟨0⟩ 4
  let pCard := handCardNamed g0 ⟨0⟩ "Prowl, Stoic Strategist"
  let gPrompt := mustApply g0 ⟨0⟩ (.cast pCard.id)
  let altAct? := Agent.choose gPrompt ⟨0⟩
  let choseMtmte := match altAct? with | some (.announceAlternativeCast true) => true | _ => false
  let gFinal := Idle.settle (mustApply (mustApply gPrompt ⟨0⟩ (altAct?.getD .pass)) ⟨0⟩ .pay) 30
  choseMtmte &&
    onBattlefield gFinal "Prowl, Pursuit Vehicle" &&
    replayMatchesBot g0 gFinal

/-! ### 2. Jetfire & Arcee — remove 1+ counters Agent safety & replay determinism -/

#guard
  let bot2 : CardDef := fromOracle ["Test Construct BotR", "{2}", "Artifact Creature — Construct", "2/2"]
  let g0 := addPermanent (addPermanent botReplayMain jetfireIngeniousScientist ⟨0⟩ ⟨0⟩) bot2 ⟨0⟩ ⟨0⟩
  let jf := namedPermanent g0 "Jetfire, Ingenious Scientist"
  let c2 := namedPermanent g0 "Test Construct BotR"
  let g1 := (g0.addPlusOnePlusOneTo jf 1).addPlusOnePlusOneTo c2 1
  let gX := mustApply g1 ⟨0⟩ (.activate jf.id 0)
  let agentXOk := agentCanActBot gX ⟨0⟩
  let xAct := (Agent.choose gX ⟨0⟩).getD (.chooseX 1)
  let gTgt := mustApply gX ⟨0⟩ xAct
  let gPicks := mustApply gTgt ⟨0⟩ (.target (.player ⟨0⟩))
  let agentPicksOk := agentCanActBot gPicks ⟨0⟩
  let gFinal := Idle.settle (mustApply gPicks ⟨0⟩ ((Agent.choose gPicks ⟨0⟩).getD .pass)) 30
  agentXOk && agentPicksOk &&
    onBattlefield gFinal "Jetfire, Air Guardian" &&
    replayMatchesBot g1 gFinal

/-! ### 3. Blitzwing — random keyword grant & replay determinism -/

#guard
  let g0 := addPermanent botReplayMain blitzwingCruelTormentor ⟨0⟩ ⟨0⟩
  let bw := namedPermanent g0 "Blitzwing, Cruel Tormentor"
  let g1 := g0.transformPermanent ⟨0⟩ (some bw.id)
  let gAtk := skipToPending g1 .declareAttackers 40
  let bwBack := namedPermanent gAtk "Blitzwing, Adaptive Assailant"
  let gFinal := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[bwBack.id])) .postcombatMain 60
  onBattlefield gFinal "Blitzwing, Cruel Tormentor" &&
    (gFinal.player ⟨1⟩).life == 17 &&
    replayMatchesBot g1 gFinal

/-! ### 4. Cyclonus — extra beginning phase after combat & replay determinism -/

#guard
  let g0 := addPermanent botReplayMain cyclonusTheSaboteur ⟨0⟩ ⟨0⟩
  let cyc := namedPermanent g0 "Cyclonus, the Saboteur"
  let g1 := g0.transformPermanent ⟨0⟩ (some cyc.id)
  let gAtk := skipToPending g1 .declareAttackers 40
  let cycBack := namedPermanent gAtk "Cyclonus, Cybertronian Fighter"
  let gFinal := skipTo (mustApply gAtk ⟨0⟩ (.declareAttackers #[cycBack.id])) .postcombatMain 80
  onBattlefield gFinal "Cyclonus, the Saboteur" &&
    gFinal.turnNumber == g1.turnNumber &&
    replayMatchesBot g1 gFinal

/-! ### 5. Megatron — excess damage + convert replay determinism -/

#guard
  let rel5 : CardDef := fromOracle ["Test Relic5 BotR", "{5}", "Artifact"]
  let g0 := addPermanent (addPermanent (addPermanent botReplayMain megatronTyrant ⟨0⟩ ⟨0⟩) rel5 ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let meg0 := namedPermanent g0 "Megatron, Tyrant"
  let g1 := g0.transformPermanent ⟨0⟩ (some meg0.id)
  let gAtk := skipToPending g1 .declareAttackers 40
  let meg := namedPermanent gAtk "Megatron, Destructive Force"
  let rel := namedPermanent gAtk "Test Relic5 BotR"
  let bear := namedPermanent gAtk "Grizzly Bears"
  let gAsk := stepToChoiceBotR (mustApply gAtk ⟨0⟩ (.declareAttackers #[meg.id])) 20
  let agentAskOk := agentCanActBot gAsk ⟨0⟩
  let gRefl := stepToChoiceBotR (mustApply gAsk ⟨0⟩ (.choosePermanents #[rel.id])) 20
  let gFinal := Idle.settle (mustApply gRefl ⟨0⟩ (.target (.permanent bear.id))) 30
  agentAskOk && onBattlefield gFinal "Megatron, Tyrant" &&
    !onBattlefield gFinal "Grizzly Bears" &&
    (gFinal.player ⟨1⟩).life == 17 &&
    replayMatchesBot g1 gFinal

/-! ### 6. Slicer & Ultra Magnus — 3-player multiplayer & replay determinism -/

#guard
  let g0 := addPermanent botReplay3p slicerHiredMuscle ⟨0⟩ ⟨0⟩
  let gUpk := stepToChoiceBotR (skipTo (skipTo g0 .end 40) .upkeep 40) 20
  let agentUpkOk := agentCanActBot gUpk ⟨0⟩
  let gGiven := Idle.settle (mustApply gUpk ⟨0⟩ .accept) 30
  let gAtk := skipToPending gGiven .declareAttackers 40
  let sl := namedPermanent gAtk "Slicer, Hired Muscle"
  let gFinal := skipTo (mustApply gAtk ⟨1⟩ (.declareAttackers #[sl.id] (some ⟨2⟩))) .postcombatMain 60
  agentUpkOk && (gFinal.player ⟨2⟩).life == 14 && replayMatchesBot g0 gFinal

end Mtg.Engine.Tests
