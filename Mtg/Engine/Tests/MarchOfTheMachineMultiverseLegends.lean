import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarchOfTheMachineMultiverseLegends
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# March of the Machine Multiverse Legends (MUL) gameplay, replay determinism, and agent tests

Exercises MUL signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on interactive prompts,
and 3-player multiplayer scenarios:
- **Atris, Oracle of Half-Truths**: face-up/face-down pile split & pile choice
  with `Agent.choose` safety and `Game.replayEvents` determinism.
- **Kroxa, Titan of Death's Hunger**: 3-player CR 101.4 simultaneous hidden
  discard + per-opponent life loss with `Agent.choose` safety and replay determinism.
- **Gyruda, Doom of Depths**: multi-player mill-4 and battlefield reanimation
  (including under graveyard-exile replacement) with `Agent.choose` safety and
  `Game.replayEvents` determinism.
- **Lathiel, the Bounteous Dawn**: up-to-N counter distribution and 0-target
  decline with `Agent.choose` safety and `Game.replayEvents` determinism.
- **Firesong and Sunspeaker & Baral, Chief of Compliance**: stack-spell lifelink,
  dual life-gain triggers, counter-spell loot trigger, `Agent.choose` safety,
  and `Game.replayEvents` determinism.
- **Umori, the Collector & Squee, the Immortal**: as-enters card-type choice
  with `Agent.choose` safety, exile casting, and `Game.replayEvents` determinism.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def mulReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def mulReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def replayMatchesMul (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def agentCanActMul (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def passAll3MulR (g : Game) : Game :=
  let g1 := mustApply g g.priority .pass
  let g2 := mustApply g1 g1.priority .pass
  mustApply g2 g2.priority .pass

private def testHelixMulR : CardDef :=
  fromOracle [
    "Helix MULR",
    "{R}{W}",
    "Instant",
    "Helix MULR deals 3 damage to any target and you gain 3 life."
  ]

private def testCancelMulR : CardDef :=
  fromOracle [
    "Cancel MULR",
    "{1}{U}",
    "Instant",
    "Counter target spell."
  ]

private def testRipMulR : CardDef :=
  fromOracle [
    "Grave Exile MULR",
    "{1}{W}",
    "Enchantment",
    "If a card or token would be put into a graveyard from anywhere, exile it instead."
  ]

/-! ### 1. Atris, Oracle of Half-Truths — agent safety & replay determinism -/

#guard
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToHand mulReplayMain atrisOracleOfHalfTruths ⟨0⟩) grizzlyBears ⟨0⟩) lightningBolt ⟨0⟩) shock ⟨0⟩
  let g0 := withBlueMana (withBlackMana g0 ⟨0⟩ 3) ⟨0⟩ 1
  let atris := handCardNamed g0 ⟨0⟩ "Atris, Oracle of Half-Truths"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast atris.id)) ⟨0⟩ .pay
  let g2 := mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass
  let g3 := mustApply g2 ⟨0⟩ (.target (.player ⟨1⟩))
  let g4 := mustApply (mustApply g3 ⟨0⟩ .pass) ⟨1⟩ .pass
  let oppAgentOk := agentCanActMul g4 ⟨1⟩
  let g5 := match Agent.choose g4 ⟨1⟩ with
    | some act => mustApply g4 ⟨1⟩ act
    | none => g4
  let ctrlAgentOk := agentCanActMul g5 ⟨0⟩
  let g6 := match Agent.choose g5 ⟨0⟩ with
    | some act => Idle.settle (mustApply g5 ⟨0⟩ act) 25
    | none => g5
  oppAgentOk && ctrlAgentOk &&
    ((g6.player ⟨0⟩).hand.size + (g6.player ⟨0⟩).graveyard.size == 3) &&
    replayMatchesMul g0 g6

/-! ### 2. Kroxa, Titan of Death's Hunger — 3-player simultaneous discard, agent safety & replay -/

#guard
  let g0 := addToHand (addToHand (addToHand (addToHand (addToHand mulReplay3p kroxaTitanOfDeathsHunger ⟨0⟩) mountain ⟨1⟩) shock ⟨1⟩) grizzlyBears ⟨2⟩) hillGiant ⟨2⟩
  let g0 := withBlackMana (withRedMana g0 ⟨0⟩ 1) ⟨0⟩ 1
  let kr := handCardNamed g0 ⟨0⟩ "Kroxa, Titan of Death's Hunger"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast kr.id)) ⟨0⟩ .pay
  let g2 := passAll3MulR g1
  -- Resolve with Agent.choose on every interactive trigger-order and discard prompt across all 3 players
  let rec drainAgent (cur : Game) : Nat → Bool × Game
    | 0 => (false, cur)
    | n + 1 =>
      if cur.stack.isEmpty && cur.pending == .none then (true, cur)
      else
        let p := cur.pending.promptPlayer?.getD cur.priority
        match Agent.choose cur p with
        | some act =>
          match cur.apply p act with
          | .ok nxt => drainAgent nxt n
          | .error _ => (false, cur)
        | none => (false, cur)
  let (ok, gFinal) := drainAgent g2 60
  ok && !onBattlefield gFinal "Kroxa, Titan of Death's Hunger" &&
    (gFinal.player ⟨1⟩).hand.size == 1 && (gFinal.player ⟨2⟩).hand.size == 1 &&
    replayMatchesMul g0 gFinal

/-! ### 3. Gyruda, Doom of Depths + Rest in Peace — agent safety & replay determinism -/

#guard
  let g0 := addPermanent mulReplayMain testRipMulR ⟨1⟩ ⟨1⟩
  let g0 := addToHand g0 gyrudaDoomOfDepths ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 mountain ⟨0⟩) grizzlyBears ⟨0⟩) shock ⟨0⟩) mountain ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 mountain ⟨1⟩) hillGiant ⟨1⟩) ragingGoblin ⟨1⟩) mountain ⟨1⟩
  let g0 := withBlueMana (withBlackMana g0 ⟨0⟩ 5) ⟨0⟩ 1
  let gyr := handCardNamed g0 ⟨0⟩ "Gyruda, Doom of Depths"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast gyr.id)) ⟨0⟩ .pay))
  let agentOk := agentCanActMul g1 ⟨0⟩
  let g2 := match Agent.choose g1 ⟨0⟩ with
    | some act => Idle.settle (mustApply g1 ⟨0⟩ act) 30
    | none => g1
  agentOk && (onBattlefield g2 "Grizzly Bears" || onBattlefield g2 "Hill Giant") &&
    replayMatchesMul g0 g2

/-! ### 4. Lathiel, the Bounteous Dawn — agent safety (with and without other creatures) & replay -/

#guard
  -- Case A: no other creatures -> Agent safely declines Lathiel's 0-target trigger.
  let gSolo := (addPermanent mulReplayMain lathielTheBounteousDawn ⟨0⟩ ⟨0⟩).gainLife ⟨0⟩ 3
  let gSoloEnd := skipToPending gSolo (.chooseTargets ⟨0⟩) 40
  let soloAgentOk := agentCanActMul gSoloEnd ⟨0⟩
  let gSoloDone := match Agent.choose gSoloEnd ⟨0⟩ with
    | some act => Idle.settle (mustApply gSoloEnd ⟨0⟩ act) 20
    | none => gSoloEnd
  -- Case B: with another creature -> Agent assigns counters and replay matches.
  let gPair := (addPermanent (addPermanent mulReplayMain lathielTheBounteousDawn ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩).gainLife ⟨0⟩ 3
  let gPairEnd := skipToPending gPair (.chooseTargets ⟨0⟩) 40
  let pairAgentOk := agentCanActMul gPairEnd ⟨0⟩
  let gPairDone := match Agent.choose gPairEnd ⟨0⟩ with
    | some act => Idle.settle (mustApply gPairEnd ⟨0⟩ act) 20
    | none => gPairEnd
  soloAgentOk && pairAgentOk &&
    (namedPermanent gPairDone "Grizzly Bears").status.counterCount .plusOnePlusOne == 3 &&
    replayMatchesMul gSolo gSoloDone && replayMatchesMul gPair gPairDone

/-! ### 5. Firesong and Sunspeaker, Baral, Umori, Squee — replay determinism & agent safety -/

#guard
  -- Firesong & Sunspeaker + Helix replay
  let gF0 := withRedMana (withWhiteMana (addToHand (addPermanent mulReplayMain firesongAndSunspeaker ⟨0⟩ ⟨0⟩) testHelixMulR ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let hx := handCardNamed gF0 ⟨0⟩ "Helix MULR"
  let gF1 := mustApply (mustApply (mustApply gF0 ⟨0⟩ (.cast hx.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gF2 := mustApply (mustApply gF1 ⟨0⟩ .pass) ⟨1⟩ .pass
  let gF3 := mustApply (mustApply gF2 ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ (.target (.player ⟨1⟩))
  let gF4 := Idle.settle gF3 30
  -- Baral counter loot replay
  let gB0 := withBlueMana (withRedMana (addToLibraryTop (addToHand (addToHand (addPermanent mulReplayMain baralChiefOfCompliance ⟨0⟩ ⟨0⟩) testCancelMulR ⟨0⟩) lightningBolt ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let bBolt := handCardNamed gB0 ⟨0⟩ "Lightning Bolt"
  let bCanc := handCardNamed gB0 ⟨0⟩ "Cancel MULR"
  let gB1 := mustApply (mustApply (mustApply gB0 ⟨0⟩ (.cast bBolt.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay
  let gB2 := mustApply (mustApply (mustApply gB1 ⟨0⟩ (.cast bCanc.id)) ⟨0⟩ (.target (.card (gB1.stack[0]!).objectId))) ⟨0⟩ .pay
  let gB3 := mustApply (mustApply gB2 ⟨0⟩ .pass) ⟨1⟩ .pass
  let gB4 := mustApply (mustApply gB3 ⟨0⟩ .pass) ⟨1⟩ .pass
  let baralAgentOk := agentCanActMul gB4 ⟨0⟩
  let gB5 := Idle.settle (mustApply gB4 ⟨0⟩ .decline) 20
  -- Umori as-enters agent safety + replay
  let gU0 := withGreenMana (addToHand mulReplayMain umoriTheCollector ⟨0⟩) ⟨0⟩ 4
  let uCard := handCardNamed gU0 ⟨0⟩ "Umori, the Collector"
  let gU1 := mustApply (mustApply (mustApply (mustApply gU0 ⟨0⟩ (.cast uCard.id)) ⟨0⟩ .pay) ⟨0⟩ .pass) ⟨1⟩ .pass
  let umoriAgentOk := agentCanActMul gU1 ⟨0⟩
  let gU2 := match Agent.choose gU1 ⟨0⟩ with
    | some act => Idle.settle (mustApply gU1 ⟨0⟩ act) 20
    | none => gU1
  -- Squee exile cast replay
  let gS0 := withRedMana (insertObject mulReplayMain squeeTheImmortal ⟨0⟩ .exile none {}) ⟨0⟩ 3
  let sq := (gS0.objects.find? fun o => o.zone == .exile && gS0.name o == "Squee, the Immortal").get!
  let gS1 := Idle.settle (mustApply (mustApply gS0 ⟨0⟩ (.cast sq.id)) ⟨0⟩ .pay) 25
  (gF4.player ⟨0⟩).life == 26 && (gF4.player ⟨1⟩).life == 11 &&
    baralAgentOk && umoriAgentOk &&
    onBattlefield gU2 "Umori, the Collector" && onBattlefield gS1 "Squee, the Immortal" &&
    replayMatchesMul gF0 gF4 && replayMatchesMul gB0 gB5 &&
    replayMatchesMul gU0 gU2 && replayMatchesMul gS0 gS1

end Mtg.Engine.Tests
