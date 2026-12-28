import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.PhyrexiaAllWillBeOne
import Mtg.Engine.Catalog.Fallout
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Catalog.SecretsOfStrixhavenCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Phyrexia: All Will Be One (ONE) gameplay, replay determinism, and agent tests

Exercises ONE signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on interactive prompts,
and 3-player multiplayer scenarios:
- **Compleated + Hybrid Phyrexian Mana (`Lukka, Bound to Ruin` & `Nahiri, the Unforgiving`)**:
  paying `{R/G/P}` / `{R/W/P}` with mana vs 2 life (full 5 loyalty vs 3 loyalty),
  `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Elesh Norn, Mother of Machines**: 3-player ETB doubling for controller and
  suppression for both opponents, and `Game.replayEvents` determinism.
- **Melira, the Living Cure**: CR 616.1 interactive replacement ordering with a
  counter-doubling effect, same-turn poison lockout persisting after Melira leaves
  the battlefield, `Agent.choose` safety, and `Game.replayEvents` determinism.
- **Phyrexian Vindicator** & **Ria Ivor, Bane of Bladehold**: reflexive damage
  prevention trigger and combat-damage prevention into Mite token creation with
  `Game.replayEvents` determinism.
- **Kaito, Dancing Shadow**: combat-damage bounce unlocking two loyalty activations
  of Kaito that turn (and non-additivity), plus `Game.replayEvents` determinism.
- **The Eternal Wanderer**: 3-player `-4` non-targeted creature choice per player
  (preserving hexproof creatures) + `+1` delayed end-step return and replay determinism.
- **Green Sun's Twilight** (`X ≥ 5` single choice for both cards to battlefield or
  both to hand) & **Expand the Sphere** (land placement + proliferate difference) with
  `Agent.choose` safety and `Game.replayEvents` determinism.
- **Skrelv, Defector Mite**: color choice granting toxic 1, hexproof from chosen
  color, and unblockable by creatures of chosen color, with `Agent.choose` and replay.
- **Capricious Hellraiser**: random 3-card graveyard exile and free copy-cast with
  `Agent.choose` safety and `Game.replayEvents` determinism.
- **Vraska's Fall**: 3-player edict + poison counter even when an opponent controls
  no creatures or planeswalkers, with `Game.replayEvents` determinism.
- **Goliath Hatchery**: ETB Phyrexian Beast tokens + Corrupted upkeep draw equal to
  total toxic value (summing stacked toxic instances) and replay determinism.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests

private def oneReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def oneReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def replayMatchesOne (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.poison)) == (gFinal.players.map (·.poison)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def agentCanActOne (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def stepToChoiceOne (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .resolutionChoice _ _ | .chooseReplacement _ _ | .chooseProliferate _ _ => g
    | _ => stepToChoiceOne (applyIdle g) n

private def stepToTargetOne (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    match g.pending with
    | .chooseTargets _ => g
    | _ => stepToTargetOne (applyIdle g) n

private def nextUpkeepOne (g : Game) : Game :=
  let g1 := if g.step == .upkeep then skipTo g .draw 40 else g
  skipTo g1 .upkeep 100

private def drainAgentOne (cur : Game) : Nat → Bool × Game
  | 0 => (false, cur)
  | n + 1 =>
    if cur.stack.isEmpty && cur.pending == .none && !cur.hasWaitingTriggers then (true, cur)
    else
      match cur.pending with
      | .resolveRandom _ => drainAgentOne (applyIdle cur) n
      | _ =>
        let p := cur.pending.promptPlayer?.getD cur.priority
        match Agent.choose cur p with
        | some act =>
          match cur.apply p act with
          | .ok nxt => drainAgentOne nxt n
          | .error _ => (false, cur)
        | none => (false, cur)

private def testPoisonDoublerOneR : CardDef :=
  fromOracle [
    "Poison Doubler ONER",
    "{4}{G}{G}",
    "Creature — Phyrexian Praetor",
    "6/6",
    "If you would put one or more counters on a permanent or player, put twice that many of each of those kinds of counters on that permanent or player instead."
  ]

private def testGive2PoisonOneR : CardDef :=
  fromOracle [
    "Infectious Bolt ONER",
    "{B}",
    "Instant",
    "Target player gets two poison counters."
  ]

private def testEtbGainLifeOneR : CardDef :=
  fromOracle [
    "Soul Watcher ONER",
    "{W}",
    "Creature — Cleric",
    "1/1",
    "Whenever another creature enters, you gain 1 life."
  ]

private def testHexproofBearOneR : CardDef :=
  fromOracle [
    "Hexproof Bear ONER",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Hexproof"
  ]

private def testMurderOneR : CardDef :=
  fromOracle [
    "Murder ONER",
    "{1}{B}{B}",
    "Instant",
    "Destroy target creature."
  ]

/-! ### 1. Compleated + Hybrid Phyrexian mana (Lukka & Nahiri) — mana vs life, Agent safety & replay -/

#guard
  -- Cast Lukka, Bound to Ruin ({2}{R}{R/G/P}{G}):
  -- (a) Decline paying life -> pay {2}{R}{R/G}{G} mana -> enters with full 5 loyalty and 20 life.
  -- (b) Accept paying 2 life -> pay {2}{R}{G} + 2 life -> Compleated enters with 3 loyalty and 18 life.
  let g0 := withGreenMana (withRedMana (addToHand oneReplayMain lukkaBoundToRuin ⟨0⟩) ⟨0⟩ 3) ⟨0⟩ 2
  let lukId := (handCardNamed g0 ⟨0⟩ "Lukka, Bound to Ruin").id
  let gPrompt := mustApply g0 ⟨0⟩ (.cast lukId)
  let agentOk := agentCanActOne gPrompt ⟨0⟩
  let gMana := Idle.settle (mustApply (mustApply gPrompt ⟨0⟩ .decline) ⟨0⟩ .pay) 40
  let gLife := Idle.settle (mustApply (mustApply gPrompt ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  agentOk &&
    (namedPermanent gMana "Lukka, Bound to Ruin").status.counterCount .loyalty == 5 &&
    (gMana.player ⟨0⟩).life == 20 &&
    (namedPermanent gLife "Lukka, Bound to Ruin").status.counterCount .loyalty == 3 &&
    (gLife.player ⟨0⟩).life == 18 &&
    replayMatchesOne g0 gMana && replayMatchesOne g0 gLife

#guard
  -- Cast Nahiri, the Unforgiving ({1}{R}{R/W/P}{W}) paying 2 life -> enters with 3 loyalty & 18 life;
  -- Agent.choose handles the hybrid Phyrexian prompt cleanly.
  let g0 := withWhiteMana (withRedMana (addToHand oneReplayMain nahiriTheUnforgiving ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 1
  let nahId := (handCardNamed g0 ⟨0⟩ "Nahiri, the Unforgiving").id
  let g1 := mustApply g0 ⟨0⟩ (.cast nahId)
  let agentOk := agentCanActOne g1 ⟨0⟩
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ .accept) ⟨0⟩ .pay) 40
  agentOk &&
    (namedPermanent g2 "Nahiri, the Unforgiving").status.counterCount .loyalty == 3 &&
    (g2.player ⟨0⟩).life == 18 &&
    replayMatchesOne g0 g2

/-! ### 2. Elesh Norn, Mother of Machines — 3-player ETB doubling & opponent suppression + replay -/

#guard
  -- P0 controls Elesh Norn + Soul Watcher; P1 and P2 each control Soul Watcher.
  -- P0 casts Grizzly Bears -> P0 gains 2 life (doubled), P1 and P2 gain 0 life (suppressed).
  let g0 := addPermanent oneReplay3p eleshNornMotherOfMachines ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 testEtbGainLifeOneR ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 testEtbGainLifeOneR ⟨1⟩ ⟨1⟩
  let g0 := addPermanent g0 testEtbGainLifeOneR ⟨2⟩ ⟨2⟩
  let g0 := withGreenMana (addToHand g0 grizzlyBears ⟨0⟩) ⟨0⟩ 2
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) 60
  (g1.player ⟨0⟩).life == 22 &&
    (g1.player ⟨1⟩).life == 20 &&
    (g1.player ⟨2⟩).life == 20 &&
    replayMatchesOne g0 g1

/-! ### 3. Melira, the Living Cure — CR 616.1 ordering with doubler, Agent safety & replay -/

#guard
  -- P0 controls Melira; P1 controls Poison Doubler and casts Infectious Bolt targeting P0.
  -- Both Melira (cap to 1) and Doubler (2x) apply -> P0 chooses order (CR 616.1):
  -- Agent.choose responds cleanly, and applying Melira first -> 2 poison; Doubler first -> 1 poison.
  let g0 := addPermanent (addPermanent oneReplayMain meliraTheLivingCure ⟨0⟩ ⟨0⟩) testPoisonDoublerOneR ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand g0 testGive2PoisonOneR ⟨1⟩) ⟨1⟩ 1
  let g1 := mustApply g0 ⟨0⟩ .pass
  let spell := handCardNamed g1 ⟨1⟩ "Infectious Bolt ONER"
  let g2 := mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast spell.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let gChoice := stepToChoiceOne g2 30
  let p0Prompted := gChoice.pending.promptPlayer? == some ⟨0⟩
  let agentOk := agentCanActOne gChoice ⟨0⟩
  let (ok, gAgent) := drainAgentOne gChoice 40
  p0Prompted && agentOk && ok &&
    ((gAgent.player ⟨0⟩).poison == 1 || (gAgent.player ⟨0⟩).poison == 2) &&
    replayMatchesOne g0 gAgent

/-! ### 4. Phyrexian Vindicator & Ria Ivor, Bane of Bladehold — prevention + replay -/

#guard
  -- Opponent Shocks Phyrexian Vindicator -> 2 damage prevented -> reflexive trigger deals 2 to P1.
  let g0 := addPermanent oneReplayMain phyrexianVindicator ⟨0⟩ ⟨0⟩
  let g0 := withRedMana (addToHand g0 shock ⟨1⟩) ⟨1⟩ 1
  let pvId := (namedPermanent g0 "Phyrexian Vindicator").id
  let g1 := mustApply g0 ⟨0⟩ .pass
  let sh := handCardNamed g1 ⟨1⟩ "Shock"
  let g2 := mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.permanent pvId))) ⟨1⟩ .pay
  let g3 := stepToTargetOne g2 20
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  (namedPermanent g4 "Phyrexian Vindicator").status.damage == 0 &&
    (g4.player ⟨1⟩).life == 18 &&
    replayMatchesOne g0 g4

#guard
  -- Ria Ivor targets Grizzly Bears at beginning of combat; Grizzly Bears deals unblocked combat
  -- damage to P1 -> prevented, P1 stays at 20 life, P0 gets 2 Phyrexian Mite tokens!
  let g0 := addPermanent (addPermanent oneReplayMain riaIvorBaneOfBladehold ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g1 := stepToTargetOne g0 30
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bearId))) 30
  let g3 := skipToPending g2 .declareAttackers 20
  let g4 := Idle.settle (skipTo (mustApply g3 ⟨0⟩ (.declareAttackers #[bearId])) .postcombatMain 40) 20
  let mites := g4.battlefield.filter fun o => g4.controlledBy o ⟨0⟩ && g4.hasSubtype o .mite
  (g4.player ⟨1⟩).life == 20 && mites.size == 2 && replayMatchesOne g0 g4

/-! ### 5. Kaito, Dancing Shadow — combat bounce + double loyalty activation & replay -/

#guard
  let g0 := insertObject oneReplayMain kaitoDancingShadow ⟨0⟩ .battlefield (some ⟨0⟩) { counters := #[(.loyalty, 3)] }
  let g0 := addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let kaitoId := (namedPermanent g0 "Kaito, Dancing Shadow").id
  let g1 := skipToPending g0 .declareAttackers 30
  let g2 := stepToChoiceOne (mustApply g1 ⟨0⟩ (.declareAttackers #[bearId])) 40
  let agentOk := agentCanActOne g2 ⟨0⟩
  -- Accept returning Grizzly Bears to hand.
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  let g4 := skipTo g3 .postcombatMain 30
  -- Activate Kaito's 0 ability ("Draw a card") TWICE in the same turn!
  let handBefore := (g4.player ⟨0⟩).hand.size
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.activate kaitoId 1)) 30
  let g6 := Idle.settle (mustApply g5 ⟨0⟩ (.activate kaitoId 1)) 30
  let thirdRejected := !(g6.apply ⟨0⟩ (.activate kaitoId 1)).isOk
  agentOk &&
    (g6.handObjects ⟨0⟩).any (fun o => o.name == "Grizzly Bears") &&
    (g6.player ⟨0⟩).hand.size == handBefore + 2 &&
    thirdRejected &&
    replayMatchesOne g0 g6

/-! ### 6. The Eternal Wanderer — 3-player -4 non-targeted choice + replay -/

#guard
  let g0 := insertObject oneReplay3p theEternalWanderer ⟨0⟩ .battlefield (some ⟨0⟩) { counters := #[(.loyalty, 5)] }
  let g0 := addPermanent (addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 testHexproofBearOneR ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩
  let g0 := addPermanent (addPermanent g0 grizzlyBears ⟨2⟩ ⟨2⟩) hillGiant ⟨2⟩ ⟨2⟩
  let ewId := (namedPermanent g0 "The Eternal Wanderer").id
  let p0Keep := (namedPermanent g0 "Hill Giant").id
  let p1Keep := (namedPermanent g0 "Hexproof Bear ONER").id
  let p2Keep := (g0.creaturesControlledBy ⟨2⟩).find? (fun o => o.name == "Grizzly Bears") |>.map (·.id) |>.getD ⟨0⟩
  let g1 := stepToChoiceOne (mustApply g0 ⟨0⟩ (.activate ewId 2)) 30
  let agentOk := agentCanActOne g1 ⟨0⟩
  let g2 := stepToChoiceOne (mustApply g1 ⟨0⟩ (.choosePermanents #[p0Keep])) 20
  let g3 := stepToChoiceOne (mustApply g2 ⟨0⟩ (.choosePermanents #[p1Keep])) 20
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[p2Keep])) 40
  agentOk &&
    (g4.creaturesControlledBy ⟨0⟩).map (·.id) == #[p0Keep] &&
    (g4.creaturesControlledBy ⟨1⟩).map (·.id) == #[p1Keep] &&
    (g4.creaturesControlledBy ⟨2⟩).map (·.id) == #[p2Keep] &&
    replayMatchesOne g0 g4

/-! ### 7. Green Sun's Twilight (X = 5) — single choice for both cards & replay -/

#guard
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop
    oneReplayMain shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩) forest ⟨0⟩) grizzlyBears ⟨0⟩
  let g0 := withGreenMana (addToHand g0 greenSunsTwilight ⟨0⟩) ⟨0⟩ 6
  let gst := handCardNamed g0 ⟨0⟩ "Green Sun's Twilight"
  let g1 := stepToChoiceOne (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gst.id)) ⟨0⟩ (.chooseX 5)) ⟨0⟩ .pay) 30
  let agentOk := agentCanActOne g1 ⟨0⟩
  -- Prompt 1 (Ruling 15338): single choice whether to put BOTH chosen cards onto the battlefield or into hand.
  let pickBoth (gStart : Game) : Game :=
    let gA := stepToChoiceOne gStart 20
    let c1 := match gA.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates | _ => #[]
    let gB := stepToChoiceOne (mustApply gA ⟨0⟩ (.choosePermanents c1)) 20
    let c2 := match gB.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates | _ => #[]
    Idle.settle (mustApply gB ⟨0⟩ (.choosePermanents c2)) 30
  let gBf := pickBoth (mustApply g1 ⟨0⟩ .accept)
  let gHand := pickBoth (mustApply g1 ⟨0⟩ .decline)
  agentOk &&
    onBattlefield gBf "Grizzly Bears" && onBattlefield gBf "Forest" &&
    !onBattlefield gHand "Grizzly Bears" && !onBattlefield gHand "Forest" &&
    (gHand.handObjects ⟨0⟩).any (fun o => o.name == "Grizzly Bears") &&
    (gHand.handObjects ⟨0⟩).any (fun o => o.name == "Forest") &&
    replayMatchesOne g0 gBf && replayMatchesOne g0 gHand

/-! ### 8. Expand the Sphere — 1 land placed -> proliferate 1 time & replay -/

#guard
  let g0 := addPermanent oneReplayMain grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := insertObject g0 evolvingAdaptive ⟨0⟩ .battlefield (some ⟨0⟩) { counters := #[(.oil, 1)] }
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop
    g0 shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩) forest ⟨0⟩
  let g0 := withGreenMana (addToHand g0 expandTheSphere ⟨0⟩) ⟨0⟩ 4
  let exp := handCardNamed g0 ⟨0⟩ "Expand the Sphere"
  let g1 := stepToChoiceOne (mustApply (mustApply g0 ⟨0⟩ (.cast exp.id)) ⟨0⟩ .pay) 30
  let agentOk := agentCanActOne g1 ⟨0⟩
  let forestIds := match g1.pending with
    | .resolutionChoice _ (.chooseObjects spec) => spec.candidates
    | _ => #[]
  let g2 := stepToChoiceOne (mustApply g1 ⟨0⟩ (.choosePermanents forestIds)) 20
  -- Proliferate 1 time: add an oil counter to Evolving Adaptive (1 -> 2).
  let eaId := (namedPermanent g2 "Evolving Adaptive").id
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.targets #[.permanent eaId])) 30
  agentOk && forestIds.size == 1 &&
    onBattlefield g3 "Forest" &&
    (namedPermanent g3 "Evolving Adaptive").status.counterCount .oil == 2 &&
    replayMatchesOne g0 g3

/-! ### 9. Skrelv, Defector Mite — color choice, Agent safety & replay -/

#guard
  let g0 := addPermanent (addPermanent oneReplayMain skrelvDefectorMite ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana g0 ⟨0⟩ 1
  let skId := (namedPermanent g0 "Skrelv, Defector Mite").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.activate skId 0)) ⟨0⟩ (.target (.permanent bearId))
  let g2 := mustApply (mustApply g1 ⟨0⟩ .decline) ⟨0⟩ .pay
  let gChoice := stepToChoiceOne g2 30
  let agentOk := agentCanActOne gChoice ⟨0⟩
  let g3 := Idle.settle (mustApply gChoice ⟨0⟩ (.chooseName "red")) 30
  let bear := namedPermanent g3 "Grizzly Bears"
  agentOk &&
    g3.hasKeyword bear (fun | .toxic 1 => true | _ => false) &&
    g3.hasKeyword bear (fun | .hexproof (some (.color (.literal .red))) => true | _ => false) &&
    replayMatchesOne g0 g3

/-! ### 10. Capricious Hellraiser — random graveyard exile, free copy-cast, Agent safety & replay -/

#guard
  let g0 := addToGraveyard (addToGraveyard (addToGraveyard oneReplayMain shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩
  let g0 := withRedMana (addToHand g0 capriciousHellraiser ⟨0⟩) ⟨0⟩ 6
  let ch := handCardNamed g0 ⟨0⟩ "Capricious Hellraiser"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast ch.id)) ⟨0⟩ .pay
  let (ok, g2) := drainAgentOne g1 60
  ok && onBattlefield g2 "Capricious Hellraiser" &&
    (g2.player ⟨0⟩).graveyard.isEmpty &&
    (g2.player ⟨1⟩).life == 18 &&
    replayMatchesOne g0 g2

/-! ### 11. Vraska's Fall — 3-player edict + poison even with empty board & replay -/

#guard
  -- P1 has Grizzly Bears; P2 has NO creatures or planeswalkers.
  -- P1 sacrifices Grizzly Bears and gets 1 poison; P2 still gets 1 poison (Ruling 15312).
  let g0 := addPermanent oneReplay3p grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand g0 vraskasFall ⟨0⟩) ⟨0⟩ 3
  let vf := handCardNamed g0 ⟨0⟩ "Vraska's Fall"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast vf.id)) ⟨0⟩ .pay) 40
  (g1.creaturesControlledBy ⟨1⟩).isEmpty &&
    (g1.player ⟨1⟩).poison == 1 &&
    (g1.player ⟨2⟩).poison == 1 &&
    (g1.player ⟨0⟩).poison == 0 &&
    replayMatchesOne g0 g1

/-! ### 12. Goliath Hatchery — ETB Beasts + Corrupted total toxic draw & replay -/

#guard
  -- P0 casts Goliath Hatchery -> gets two 3/3 Beasts with toxic 1.
  -- Give P1 3 poison counters, give one Beast an extra toxic 1 via Skrelv (total toxic = 2).
  -- At P0's upkeep, Corrupted triggers -> choosing that Beast draws 2 cards!
  let g0 := withGreenMana (addToHand oneReplayMain goliathHatchery ⟨0⟩) ⟨0⟩ 6
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩
  let gh := handCardNamed g0 ⟨0⟩ "Goliath Hatchery"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gh.id)) ⟨0⟩ .pay) 40
  let beasts := g1.battlefield.filter fun o => g1.controlledBy o ⟨0⟩ && g1.hasSubtype o .beast
  let b0Id := beasts[0]!.id
  -- Give P1 3 poison counters and grant b0 toxic 1 indefinitely for upkeep test.
  let g2 := g1.record (GameEvent.playerCounters g1.turnNumber ⟨1⟩ .poison (.put 3) (cause := .gameRule .staticAbility))
  let g2 := g2.createEffect (.layered (.objects #[b0Id]) (.abilities { keywords := #[.toxic 1] } .none) .indefinite)
  let handBefore := (g2.player ⟨0⟩).hand.size
  let gOppTurn := nextUpkeepOne g2
  let g3 := stepToChoiceOne (skipTo gOppTurn .end 40) 40
  let agentOk := agentCanActOne g3 ⟨0⟩
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents #[b0Id])) 40
  beasts.size == 2 && agentOk &&
    (g4.player ⟨0⟩).hand.size == handBefore + 2 &&
    replayMatchesOne g0 g4

/-! ### 13. Green Sun's Twilight (X = 5) simultaneous CR 614.12 entry (Dryad Arbor + Hinterland Harbor) & replay -/

#guard
  -- CR 614.12: Dryad Arbor and Hinterland Harbor enter the battlefield simultaneously from
  -- Green Sun's Twilight (X = 5). Because Dryad Arbor is NOT already on the battlefield when
  -- Hinterland Harbor's replacement effect checks, Hinterland Harbor MUST enter tapped!
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop
    oneReplayMain shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩) hinterlandHarbor ⟨0⟩) dryadArbor ⟨0⟩
  let g0 := withGreenMana (addToHand g0 greenSunsTwilight ⟨0⟩) ⟨0⟩ 6
  let gst := handCardNamed g0 ⟨0⟩ "Green Sun's Twilight"
  let g1 := stepToChoiceOne (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast gst.id)) ⟨0⟩ (.chooseX 5)) ⟨0⟩ .pay) 30
  let gA := stepToChoiceOne (mustApply g1 ⟨0⟩ .accept) 20
  let c1 := match gA.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates | _ => #[]
  let gB := stepToChoiceOne (mustApply gA ⟨0⟩ (.choosePermanents c1)) 20
  let c2 := match gB.pending with | .resolutionChoice _ (.chooseObjects spec) => spec.candidates | _ => #[]
  let gEnd := Idle.settle (mustApply gB ⟨0⟩ (.choosePermanents c2)) 40
  let harbor := namedPermanent gEnd "Hinterland Harbor"
  let arbor := namedPermanent gEnd "Dryad Arbor"
  onBattlefield gEnd "Dryad Arbor" &&
    onBattlefield gEnd "Hinterland Harbor" &&
    !arbor.status.tapped &&
    harbor.status.tapped &&
    replayMatchesOne g0 gEnd

/-! ### 14. The Eternal Wanderer (-4) & Vraska's Fall simultaneous sacrifice timing (Blood Artist) & replay -/

#guard
  -- The Eternal Wanderer -4: all players' kept creatures are chosen first, then all unchosen
  -- creatures are sacrificed simultaneously in ONE batch so Blood Artist sees BOTH its own
  -- death and the other player's sacrificed creature's death (2 triggers -> P0 gains 2 life).
  let g0 := insertObject oneReplayMain theEternalWanderer ⟨0⟩ .battlefield (some ⟨0⟩) { counters := #[(.loyalty, 5)] }
  let g0 := addPermanent (addPermanent g0 bloodArtist ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 grizzlyBears ⟨1⟩ ⟨1⟩) crawWurm ⟨1⟩ ⟨1⟩
  let ewId := (namedPermanent g0 "The Eternal Wanderer").id
  let hgId := (namedPermanent g0 "Hill Giant").id
  let wurmId := (namedPermanent g0 "Craw Wurm").id
  let g1 := stepToChoiceOne (mustApply g0 ⟨0⟩ (.activate ewId 2)) 30
  let g2 := stepToChoiceOne (mustApply g1 ⟨0⟩ (.choosePermanents #[hgId])) 20
  let g3 := stepToTargetOne (mustApply g2 ⟨0⟩ (.choosePermanents #[wurmId])) 30
  -- Blood Artist triggered TWICE -> resolve both targeted triggers targeting P1!
  let g4 := stepToTargetOne (mustApply g3 ⟨0⟩ (.target (.player ⟨1⟩))) 20
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  !onBattlefield g5 "Blood Artist" && !onBattlefield g5 "Grizzly Bears" &&
    onBattlefield g5 "Hill Giant" && onBattlefield g5 "Craw Wurm" &&
    (g5.player ⟨0⟩).life == 22 && (g5.player ⟨1⟩).life == 18 &&
    replayMatchesOne g0 g5

#guard
  -- Vraska's Fall (3-player): opponents choose sacrifices in APNAP order on the unchanged
  -- battlefield, then sacrifice simultaneously in ONE batch so P1's Blood Artist sees BOTH
  -- its own death and P2's Grizzly Bears dying (2 triggers -> P1 gains 2 life, P0 loses 2 life).
  let g0 := addPermanent (addPermanent oneReplay3p bloodArtist ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := addPermanent (addPermanent g0 grizzlyBears ⟨2⟩ ⟨2⟩) crawWurm ⟨2⟩ ⟨2⟩
  let g0 := withBlackMana (addToHand g0 vraskasFall ⟨0⟩) ⟨0⟩ 3
  let baId := (namedPermanent g0 "Blood Artist").id
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  let vf := handCardNamed g0 ⟨0⟩ "Vraska's Fall"
  let g1 := stepToChoiceOne (mustApply (mustApply g0 ⟨0⟩ (.cast vf.id)) ⟨0⟩ .pay) 30
  let p1Prompted := g1.pending.promptPlayer? == some ⟨1⟩
  let g2 := stepToChoiceOne (mustApply g1 ⟨1⟩ (.choosePermanents #[baId])) 20
  -- Blood Artist is STILL on the battlefield while P2 makes their choice!
  let p2PromptedWhileAlive := g2.pending.promptPlayer? == some ⟨2⟩ && onBattlefield g2 "Blood Artist"
  let g3 := stepToTargetOne (mustApply g2 ⟨2⟩ (.choosePermanents #[bearId])) 30
  let g4 := stepToTargetOne (mustApply g3 ⟨1⟩ (.target (.player ⟨0⟩))) 20
  let g5 := Idle.settle (mustApply g4 ⟨1⟩ (.target (.player ⟨0⟩))) 50
  p1Prompted && p2PromptedWhileAlive &&
    !onBattlefield g5 "Blood Artist" && !onBattlefield g5 "Grizzly Bears" &&
    onBattlefield g5 "Hill Giant" && onBattlefield g5 "Craw Wurm" &&
    (g5.player ⟨1⟩).life == 22 && (g5.player ⟨0⟩).life == 18 &&
    (g5.player ⟨1⟩).poison == 1 && (g5.player ⟨2⟩).poison == 1 &&
    replayMatchesOne g0 g5

/-! ### 15. Melira + Vorinclex combat toxic CR 616.1 ordering & replay determinism -/

#guard
  let g0 := addPermanent (addPermanent (addPermanent oneReplayMain testPoisonDoublerOneR ⟨0⟩ ⟨0⟩) crawlingChorus ⟨0⟩ ⟨0⟩) meliraTheLivingCure ⟨1⟩ ⟨1⟩
  let ccId := (namedPermanent g0 "Crawling Chorus").id
  let gAtk := skipToPending g0 .declareAttackers 30
  let gCh := stepToChoiceOne (mustApply gAtk ⟨0⟩ (.declareAttackers #[ccId])) 60
  let agentOk := agentCanActOne gCh ⟨1⟩
  let gA := Idle.settle (mustApply gCh ⟨1⟩ (.chooseMode 0)) 40
  let gB := Idle.settle (mustApply gCh ⟨1⟩ (.chooseMode 1)) 40
  let pA := (gA.player ⟨1⟩).poison
  let pB := (gB.player ⟨1⟩).poison
  agentOk &&
    ((pA == 1 && pB == 2) || (pA == 2 && pB == 1)) &&
    replayMatchesOne g0 gA && replayMatchesOne g0 gB

/-! ### 16. 3-player Prologue to Phyresis — independent per-opponent CR 616.1 ordering & lockouts -/

private def testVorinclexMonstrousRaiderOneR : CardDef :=
  fromOracle [
    "Vorinclex, Monstrous Raider",
    "{4}{G}{G}",
    "Legendary Creature — Phyrexian Praetor",
    "6/6",
    "Trample, haste",
    "If you would put one or more counters on a permanent or player, put twice that many of each of those kinds of counters on that permanent or player instead.",
    "If an opponent would put one or more counters on a permanent or player, they put half that many of each of those kinds of counters on that permanent or player instead, rounded down."
  ]

private def testDoublePoisonTargetOneR : CardDef :=
  fromOracle [
    "Double Poison Target ONER",
    "{B}",
    "Sorcery",
    "Double the number of poison counters target player has."
  ]

private def testDoublePoisonEachOppOneR : CardDef :=
  fromOracle [
    "Double Poison Opponents ONER",
    "{1}{B}",
    "Sorcery",
    "Double the number of poison counters each opponent has."
  ]

#guard
  testVorinclexMonstrousRaiderOneR.modellingError?.isNone &&
    testDoublePoisonTargetOneR.modellingError?.isNone &&
    testDoublePoisonEachOppOneR.modellingError?.isNone

#guard
  -- 3-player Prologue to Phyresis with Vorinclex, Monstrous Raider under P0 and a
  -- Melira, the Living Cure under EACH opponent (P1 and P2):
  -- Each opponent must receive an independent recipient-scoped CR 616.1 choice.
  -- (a) P1 chooses Vorinclex first (1 poison + lockout) and P2 chooses Melira first
  --     (2 poison + lockout); after removing both Meliras, a second Prologue to Phyresis
  --     on the same turn gives neither opponent additional poison.
  -- (b) Both opponents independently choose Vorinclex first -> both get 1 poison + lockout.
  -- (c) Reverse order: P1 picks Melira first (2) and P2 picks Vorinclex first (1).
  let g0 := addPermanent oneReplay3p testVorinclexMonstrousRaiderOneR ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 meliraTheLivingCure ⟨1⟩ ⟨1⟩
  let g0 := addPermanent g0 meliraTheLivingCure ⟨2⟩ ⟨2⟩
  let g0 := withBlueMana (addToHand (addToHand g0 prologueToPhyresis ⟨0⟩) prologueToPhyresis ⟨0⟩) ⟨0⟩ 4
  let melIds := g0.battlefield.filter (·.printed.name == "Melira, the Living Cure") |>.map (·.id)
  let p1MelId := (g0.battlefield.find? (fun o => o.printed.name == "Melira, the Living Cure" && o.owner == ⟨1⟩)).map (·.id)
  let p2MelId := (g0.battlefield.find? (fun o => o.printed.name == "Melira, the Living Cure" && o.owner == ⟨2⟩)).map (·.id)
  let findIndices (g : Game) : Nat × Nat :=
    match g.pending with
    | .chooseReplacement _ choices =>
      if choices[0]?.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.capPlayerCountersOncePerTurn) then
        (1, 0) -- (vorIdx, melIdx)
      else (0, 1)
    | _ => (0, 1)
  let choicesScopedTo (g : Game) (p : PlayerId) : Bool :=
    match g.pending with
    | .chooseReplacement q choices =>
      q == p && choices.size == 2 && choices.all (fun c => c.player == some p)
    | _ => false
  let sp1 := handCardNamed g0 ⟨0⟩ "Prologue to Phyresis"
  let gCh1 := stepToChoiceOne (mustApply (mustApply g0 ⟨0⟩ (.cast sp1.id)) ⟨0⟩ .pay) 40
  let p1PromptOk := choicesScopedTo gCh1 ⟨1⟩ && agentCanActOne gCh1 ⟨1⟩
  let (vor1Idx, mel1Idx) := findIndices gCh1
  -- (a) P1 chooses Vorinclex first -> P2 must STILL be prompted with P2-scoped choices!
  let gCh2A := stepToChoiceOne (mustApply gCh1 ⟨1⟩ (.chooseMode vor1Idx)) 30
  let p2PromptAOk := choicesScopedTo gCh2A ⟨2⟩ && agentCanActOne gCh2A ⟨2⟩
  let (vor2IdxA, mel2IdxA) := findIndices gCh2A
  -- P2 chooses Melira first -> P1 gets 1 poison, P2 gets 2 poison, both get lockouts!
  let gEndA := Idle.settle (mustApply gCh2A ⟨2⟩ (.chooseMode mel2IdxA)) 50
  let followUpBothLocked (gAfter : Game) : Nat × Nat :=
    let gRem := melIds.foldl (fun acc mid =>
      let owner := (acc.findObject? mid).map (·.owner) |>.getD ⟨0⟩
      (acc.move mid (.graveyard owner) none).1) gAfter
    let sp2 := handCardNamed gRem ⟨0⟩ "Prologue to Phyresis"
    let gAfter2 := Idle.settle (mustApply (mustApply gRem ⟨0⟩ (.cast sp2.id)) ⟨0⟩ .pay) 50
    ((gAfter2.player ⟨1⟩).poison, (gAfter2.player ⟨2⟩).poison)
  let (lockA1, lockA2) := followUpBothLocked gEndA
  -- (b) Both P1 and P2 choose Vorinclex first -> both get 1 poison AND both get lockouts!
  let gEndB := Idle.settle (mustApply gCh2A ⟨2⟩ (.chooseMode vor2IdxA)) 50
  let (lockB1, lockB2) := followUpBothLocked gEndB
  -- (c) Reverse order: P1 chooses Melira first (2), P2 chooses Vorinclex first (1)!
  let gCh2C := stepToChoiceOne (mustApply gCh1 ⟨1⟩ (.chooseMode mel1Idx)) 30
  let p2PromptCOk := choicesScopedTo gCh2C ⟨2⟩
  let (vor2IdxC, _) := findIndices gCh2C
  let gEndC := Idle.settle (mustApply gCh2C ⟨2⟩ (.chooseMode vor2IdxC)) 50
  p1MelId.isSome && p2MelId.isSome &&
    p1PromptOk && p2PromptAOk && p2PromptCOk &&
    (gEndA.player ⟨1⟩).poison == 1 && (gEndA.player ⟨2⟩).poison == 2 &&
    gEndA.replacementOrder.isEmpty &&
    lockA1 == 1 && lockA2 == 2 &&
    (gEndB.player ⟨1⟩).poison == 1 && (gEndB.player ⟨2⟩).poison == 1 &&
    lockB1 == 1 && lockB2 == 1 &&
    (gEndC.player ⟨1⟩).poison == 2 && (gEndC.player ⟨2⟩).poison == 1 &&
    replayMatchesOne g0 gEndA && replayMatchesOne g0 gEndB && replayMatchesOne g0 gEndC

/-! ### 17. Vorinclex vs Vorinclex (NO Melira) CR 616.1 ordering for giveCounters & doubleCounters -/

#guard
  -- One Vorinclex, Monstrous Raider on each side and NO Melira:
  -- Prologue to Phyresis must prompt P1 under CR 616.1.
  -- Doubler first: 1 * 2 = 2, then 2 / 2 = 1 poison.
  -- Halver first: 1 / 2 = 0 (doubler no longer applies) -> 0 poison.
  let g0 := addPermanent oneReplayMain testVorinclexMonstrousRaiderOneR ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 testVorinclexMonstrousRaiderOneR ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (addToHand g0 prologueToPhyresis ⟨0⟩) ⟨0⟩ 2
  let vor0Id := (g0.battlefield.find? (fun o => o.owner == ⟨0⟩ && o.printed.name == "Vorinclex, Monstrous Raider")).map (·.id)
  let vor1Id := (g0.battlefield.find? (fun o => o.owner == ⟨1⟩ && o.printed.name == "Vorinclex, Monstrous Raider")).map (·.id)
  let sp := handCardNamed g0 ⟨0⟩ "Prologue to Phyresis"
  let gCh := stepToChoiceOne (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay) 40
  let (dblIdx, halvIdx, choicesOk) :=
    match gCh.pending with
    | .chooseReplacement q choices =>
      let ok := q == ⟨1⟩ && choices.size == 2 && choices.all (fun c => c.player == some ⟨1⟩)
      if choices[0]?.any (fun c => c.object == vor0Id) then (0, 1, ok) else (1, 0, ok)
    | _ => (0, 1, false)
  let agentOk := agentCanActOne gCh ⟨1⟩
  let gDbl := Idle.settle (mustApply gCh ⟨1⟩ (.chooseMode dblIdx)) 40
  let gHalv := Idle.settle (mustApply gCh ⟨1⟩ (.chooseMode halvIdx)) 40
  vor0Id.isSome && vor1Id.isSome && choicesOk && agentOk &&
    (gDbl.player ⟨1⟩).poison == 1 && gDbl.replacementOrder.isEmpty &&
    (gHalv.player ⟨1⟩).poison == 0 && gHalv.replacementOrder.isEmpty &&
    replayMatchesOne g0 gDbl && replayMatchesOne g0 gHalv

#guard
  -- One Vorinclex, Monstrous Raider on each side and NO Melira with `.doubleCounters`:
  -- P1 starts with 1 poison counter; P0 doubles P1's poison counters.
  -- Doubler first: adds 1 * 2 / 2 = 1 poison -> P1 ends at 2 poison.
  -- Halver first: adds 1 / 2 = 0 poison -> P1 ends at 1 poison.
  let g0 := addPermanent oneReplayMain testVorinclexMonstrousRaiderOneR ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 testVorinclexMonstrousRaiderOneR ⟨1⟩ ⟨1⟩
  let g0 := g0.record (GameEvent.poisoned g0.turnNumber ⟨1⟩ 1 (cause := .oneShotEffect none none none))
  let g0 := withBlackMana (addToHand g0 testDoublePoisonTargetOneR ⟨0⟩) ⟨0⟩ 1
  let vor0Id := (g0.battlefield.find? (fun o => o.owner == ⟨0⟩ && o.printed.name == "Vorinclex, Monstrous Raider")).map (·.id)
  let sp := handCardNamed g0 ⟨0⟩ "Double Poison Target ONER"
  let gCh := stepToChoiceOne (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let (dblIdx, halvIdx, choicesOk) :=
    match gCh.pending with
    | .chooseReplacement q choices =>
      let ok := q == ⟨1⟩ && choices.size == 2 && choices.all (fun c => c.player == some ⟨1⟩)
      if choices[0]?.any (fun c => c.object == vor0Id) then (0, 1, ok) else (1, 0, ok)
    | _ => (0, 1, false)
  let agentOk := agentCanActOne gCh ⟨1⟩
  let gDbl := Idle.settle (mustApply gCh ⟨1⟩ (.chooseMode dblIdx)) 40
  let gHalv := Idle.settle (mustApply gCh ⟨1⟩ (.chooseMode halvIdx)) 40
  choicesOk && agentOk &&
    (gDbl.player ⟨1⟩).poison == 2 && gDbl.replacementOrder.isEmpty &&
    (gHalv.player ⟨1⟩).poison == 1 && gHalv.replacementOrder.isEmpty &&
    replayMatchesOne g0 gDbl && replayMatchesOne g0 gHalv

#guard
  -- 3-player `.doubleCounters` with Vorinclex under P0 and Melira under EACH opponent (P1, P2):
  -- Each opponent starts with 1 poison counter; P1 chooses Vorinclex first (+1 -> 2 + lockout),
  -- P2 is independently prompted and chooses Melira first (+2 -> 3 + lockout).
  let g0 := addPermanent oneReplay3p testVorinclexMonstrousRaiderOneR ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 meliraTheLivingCure ⟨1⟩ ⟨1⟩
  let g0 := addPermanent g0 meliraTheLivingCure ⟨2⟩ ⟨2⟩
  let g0 := g0.record (GameEvent.poisoned g0.turnNumber ⟨1⟩ 1 (cause := .oneShotEffect none none none))
  let g0 := g0.record (GameEvent.poisoned g0.turnNumber ⟨2⟩ 1 (cause := .oneShotEffect none none none))
  let g0 := withBlueMana (withBlackMana (addToHand (addToHand g0 testDoublePoisonEachOppOneR ⟨0⟩) prologueToPhyresis ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let melIds := g0.battlefield.filter (·.printed.name == "Melira, the Living Cure") |>.map (·.id)
  let findIndices (g : Game) : Nat × Nat :=
    match g.pending with
    | .chooseReplacement _ choices =>
      if choices[0]?.any (fun (c : ReplacementId) => c.kind == ReplacementEffectKind.capPlayerCountersOncePerTurn) then
        (1, 0)
      else (0, 1)
    | _ => (0, 1)
  let sp := handCardNamed g0 ⟨0⟩ "Double Poison Opponents ONER"
  let gCh1 := stepToChoiceOne (mustApply (mustApply g0 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay) 40
  let (vor1Idx, _) := findIndices gCh1
  let gCh2 := stepToChoiceOne (mustApply gCh1 ⟨1⟩ (.chooseMode vor1Idx)) 30
  let p2PromptOk := gCh2.pending.promptPlayer? == some ⟨2⟩
  let (_, mel2Idx) := findIndices gCh2
  let gEnd := Idle.settle (mustApply gCh2 ⟨2⟩ (.chooseMode mel2Idx)) 50
  -- Remove both Meliras and cast Prologue to Phyresis same turn -> both lockouts hold!
  let gRem := melIds.foldl (fun acc mid =>
    let owner := (acc.findObject? mid).map (·.owner) |>.getD ⟨0⟩
    (acc.move mid (.graveyard owner) none).1) gEnd
  let sp2 := handCardNamed gRem ⟨0⟩ "Prologue to Phyresis"
  let gAfter2 := Idle.settle (mustApply (mustApply gRem ⟨0⟩ (.cast sp2.id)) ⟨0⟩ .pay) 50
  gCh1.pending.promptPlayer? == some ⟨1⟩ && p2PromptOk &&
    (gEnd.player ⟨1⟩).poison == 2 && (gEnd.player ⟨2⟩).poison == 3 &&
    gEnd.replacementOrder.isEmpty &&
    (gAfter2.player ⟨1⟩).poison == 2 && (gAfter2.player ⟨2⟩).poison == 3 &&
    replayMatchesOne g0 gEnd

/-! ### 18. Phyrexian Vindicator + Solphim damage doubler CR 616.1 ordering (ruling 15347) -/

#guard
  -- P1 controls Solphim, Mayhem Dominus (doubles noncombat damage from P1's sources) and casts
  -- Shock (2 damage) targeting P0's Phyrexian Vindicator. P0 chooses under CR 616.1 whether to
  -- prevent 2 (Vindicator first -> reflexive trigger deals 2 to P1) or 4 (Solphim first ->
  -- reflexive trigger deals 4 to P1), without P1's Solphim modifying P0's Vindicator trigger.
  let g0 := addPermanent oneReplayMain phyrexianVindicator ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 solphimMayhemDominus ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand g0 shock ⟨1⟩) ⟨1⟩ 1
  let pvId := (namedPermanent g0 "Phyrexian Vindicator").id
  let g1 := mustApply g0 ⟨0⟩ .pass
  let sh := handCardNamed g1 ⟨1⟩ "Shock"
  let gCh := stepToChoiceOne (mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.permanent pvId))) ⟨1⟩ .pay) 40
  let (vindIdx, solphIdx, promptOk) :=
    match gCh.pending with
    | .chooseReplacement q choices =>
      let ok := q == ⟨0⟩ && choices.size == 2 &&
        choices.any (·.kind == .preventDamageToPermanentReflexive) &&
        choices.any (·.kind == .multiplyDamage)
      if choices[0]?.any (·.kind == .preventDamageToPermanentReflexive) then (0, 1, ok) else (1, 0, ok)
    | _ => (0, 1, false)
  let agentOk := agentCanActOne gCh ⟨0⟩
  let gVindTgt := stepToTargetOne (mustApply gCh ⟨0⟩ (.chooseMode vindIdx)) 30
  let gVindEnd := Idle.settle (mustApply gVindTgt ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let gSolphTgt := stepToTargetOne (mustApply gCh ⟨0⟩ (.chooseMode solphIdx)) 30
  let gSolphEnd := Idle.settle (mustApply gSolphTgt ⟨0⟩ (.target (.player ⟨1⟩))) 40
  promptOk && agentOk &&
    (namedPermanent gVindEnd "Phyrexian Vindicator").status.damage == 0 &&
    (gVindEnd.player ⟨1⟩).life == 18 &&
    (namedPermanent gSolphEnd "Phyrexian Vindicator").status.damage == 0 &&
    (gSolphEnd.player ⟨1⟩).life == 16 &&
    replayMatchesOne g0 gVindEnd && replayMatchesOne g0 gSolphEnd

/-! ### 19. Ria Ivor + damage doubler / Fog CR 616.1 ordering & one-shot consumption (ruling 15348) -/

private def testDamageDoublerOneR : CardDef :=
  fromOracle [
    "Damage Doubler ONER",
    "{2}{R}{R}",
    "Enchantment",
    "If a source you control would deal damage to a permanent or player, it deals double that damage instead."
  ]

private def testDoubleStrikeBearOneR : CardDef :=
  fromOracle [
    "Double Strike Bear ONER",
    "{1}{W}",
    "Creature — Bear",
    "2/2",
    "Double strike"
  ]

private def testFogOneR : CardDef :=
  fromOracle [
    "Fog ONER",
    "{G}",
    "Instant",
    "Prevent all combat damage that would be dealt this turn."
  ]

#guard
  testDamageDoublerOneR.modellingError?.isNone &&
    testDoubleStrikeBearOneR.modellingError?.isNone &&
    testFogOneR.modellingError?.isNone

#guard
  -- Ria Ivor + 2/2 Double Strike + damage doubler (ruling 15348):
  -- On first-strike combat damage to P1, P1 chooses under CR 616.1:
  -- (a) Ria Ivor first -> prevents 2 -> 2 Mites, consumes one-shot -> regular combat damage deals 4 (P1 at 16 life).
  -- (b) Doubler first -> doubles to 4 -> Ria Ivor prevents 4 -> 4 Mites, consumes one-shot -> regular combat deals 4 (P1 at 16 life).
  let g0 := addPermanent (addPermanent (addPermanent oneReplayMain riaIvorBaneOfBladehold ⟨0⟩ ⟨0⟩) testDoubleStrikeBearOneR ⟨0⟩ ⟨0⟩) testDamageDoublerOneR ⟨0⟩ ⟨0⟩
  let bearId := (namedPermanent g0 "Double Strike Bear ONER").id
  let g1 := stepToTargetOne g0 30
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bearId))) 30
  let gAtk := skipToPending g2 .declareAttackers 20
  let gCh := stepToChoiceOne (mustApply gAtk ⟨0⟩ (.declareAttackers #[bearId])) 50
  let (riaIdx, dblIdx, promptOk) :=
    match gCh.pending with
    | .chooseReplacement q choices =>
      let ok := q == ⟨1⟩ && choices.size == 2 &&
        choices.any (·.kind == .preventDamageCreateTokens) &&
        choices.any (·.kind == .multiplyDamage)
      if choices[0]?.any (·.kind == .preventDamageCreateTokens) then (0, 1, ok) else (1, 0, ok)
    | _ => (0, 1, false)
  let agentOk := agentCanActOne gCh ⟨1⟩
  let gRiaEnd := Idle.settle (skipTo (mustApply gCh ⟨1⟩ (.chooseMode riaIdx)) .postcombatMain 60) 30
  let gDblEnd := Idle.settle (skipTo (mustApply gCh ⟨1⟩ (.chooseMode dblIdx)) .postcombatMain 60) 30
  let mitesOf (g : Game) : Nat :=
    (g.battlefield.filter fun o => g.controlledBy o ⟨0⟩ && g.hasSubtype o .mite).size
  let hasActiveRiaShield (g : Game) : Bool :=
    g.activeEffects.any fun (_, eff) =>
      match eff with
      | .prevention spec d =>
        g.durationActive d &&
          match spec.kind with | .preventDamageToPlayerCreateTokens .. => true | _ => false
      | _ => false
  promptOk && agentOk &&
    mitesOf gRiaEnd == 2 && (gRiaEnd.player ⟨1⟩).life == 16 && !hasActiveRiaShield gRiaEnd &&
    mitesOf gDblEnd == 4 && (gDblEnd.player ⟨1⟩).life == 16 && !hasActiveRiaShield gDblEnd &&
    replayMatchesOne g0 gRiaEnd && replayMatchesOne g0 gDblEnd

#guard
  -- Ria Ivor vs Fog (competing full combat prevention):
  -- Defending player chooses between Fog and Ria Ivor:
  -- (a) Fog first -> 0 Mites AND Ria Ivor's one-shot effect is NOT consumed (still active!).
  -- (b) Ria Ivor first -> 2 Mites AND Ria Ivor's one-shot effect IS consumed!
  let g0 := addPermanent (addPermanent oneReplayMain riaIvorBaneOfBladehold ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withGreenMana (addToHand g0 testFogOneR ⟨1⟩) ⟨1⟩ 1
  let bearId := (namedPermanent g0 "Grizzly Bears").id
  -- P1 casts Fog in precombat main ("Prevent all combat damage that would be dealt this turn.")
  let gP1Cast := mustApply g0 ⟨0⟩ .pass
  let fog := handCardNamed gP1Cast ⟨1⟩ "Fog ONER"
  let gFogged := Idle.settle (mustApply (mustApply gP1Cast ⟨1⟩ (.cast fog.id)) ⟨1⟩ .pay) 40
  let g1 := stepToTargetOne gFogged 30
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bearId))) 30
  let gAtk := skipToPending g2 .declareAttackers 20
  let gCh := stepToChoiceOne (mustApply gAtk ⟨0⟩ (.declareAttackers #[bearId])) 50
  let (riaIdx, fogIdx, promptOk) :=
    match gCh.pending with
    | .chooseReplacement q choices =>
      let ok := q == (⟨1⟩ : PlayerId) && choices.size == 2 &&
        choices.any (fun (c : ReplacementId) => c.kind == .preventDamageCreateTokens) &&
        choices.any (fun (c : ReplacementId) => c.kind == .preventAllCombatDamage)
      if choices[0]?.any (fun (c : ReplacementId) => c.kind == .preventDamageCreateTokens) then (0, 1, ok) else (1, 0, ok)
    | _ => (0, 1, false)
  -- Inspect right after combat damage (still in `.combatDamage`, before `.untilEndOfCombat` expires)
  -- so we directly verify whether Ria Ivor's one-shot shield was consumed or preserved!
  let gFogFirst := mustApply gCh ⟨1⟩ (.chooseMode fogIdx)
  let gRiaFirst := mustApply gCh ⟨1⟩ (.chooseMode riaIdx)
  let mitesOf (g : Game) : Nat :=
    (g.battlefield.filter fun o => g.controlledBy o ⟨0⟩ && g.hasSubtype o .mite).size
  let hasActiveRiaShield (g : Game) : Bool :=
    g.activeEffects.any fun (_, eff) =>
      match eff with
      | .prevention spec d =>
        g.durationActive d &&
          match spec.kind with | .preventDamageToPlayerCreateTokens .. => true | _ => false
      | _ => false
  promptOk &&
    gFogFirst.step == Step.combatDamage &&
    mitesOf gFogFirst == 0 && (gFogFirst.player ⟨1⟩).life == 20 && hasActiveRiaShield gFogFirst &&
    gRiaFirst.step == Step.combatDamage &&
    mitesOf gRiaFirst == 2 && (gRiaFirst.player ⟨1⟩).life == 20 && !hasActiveRiaShield gRiaFirst &&
    replayMatchesOne g0 gFogFirst && replayMatchesOne g0 gRiaFirst

/-! ### 20. Bloatfly Swarm `removeCounterCounts` CR 616.1 per-player ordering (prevented & partial) -/

private def testPing1OneR : CardDef :=
  fromOracle [
    "Ping One ONER",
    "{R}",
    "Instant",
    "Ping One ONER deals 1 damage to target creature."
  ]

#guard
  testPing1OneR.modellingError?.isNone

#guard
  -- Bloatfly Swarm with 2 +1/+1 counters and one Vorinclex, Monstrous Raider on each side:
  -- Taking 1 damage removes 1 +1/+1 counter and prompts P0 then P1 independently for 0 or 1 rad
  -- counter without double-removing counters on resume.
  let g0 := insertObject oneReplayMain bloatflySwarm ⟨0⟩ .battlefield (some ⟨0⟩)
    { counters := #[(.plusOnePlusOne, 2)] }
  let g0 := addPermanent g0 testVorinclexMonstrousRaiderOneR ⟨0⟩ ⟨0⟩
  let g0 := addPermanent g0 testVorinclexMonstrousRaiderOneR ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand g0 testPing1OneR ⟨0⟩) ⟨0⟩ 1
  let swarmId := (namedPermanent g0 "Bloatfly Swarm").id
  let vor0Id := (g0.battlefield.find? (fun o => o.owner == ⟨0⟩ && o.printed.name == "Vorinclex, Monstrous Raider")).map (·.id)
  let ping := handCardNamed g0 ⟨0⟩ "Ping One ONER"
  let gCh0 := stepToChoiceOne (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ping.id)) ⟨0⟩ (.target (.permanent swarmId))) ⟨0⟩ .pay) 40
  let findVorIdx (g : Game) (p : PlayerId) : Nat × Nat × Bool :=
    match g.pending with
    | .chooseReplacement q choices =>
      let ok := q == p && choices.size == 2 && choices.all (fun c => c.player == some p)
      if choices[0]?.any (fun c => c.object == vor0Id) then (0, 1, ok) else (1, 0, ok)
    | _ => (0, 1, false)
  let (dbl0, halv0, p0Ok) := findVorIdx gCh0 ⟨0⟩
  -- Branch A: P0 picks doubler (1 rad), P1 picks halver (0 rad)
  let gCh1A := stepToChoiceOne (mustApply gCh0 ⟨0⟩ (.chooseMode dbl0)) 30
  let (_, halv1A, p1AOk) := findVorIdx gCh1A ⟨1⟩
  let gEndA := Idle.settle (mustApply gCh1A ⟨1⟩ (.chooseMode halv1A)) 40
  -- Branch B: P0 picks halver (0 rad), P1 picks doubler (1 rad)
  let gCh1B := stepToChoiceOne (mustApply gCh0 ⟨0⟩ (.chooseMode halv0)) 30
  let (dbl1B, _, p1BOk) := findVorIdx gCh1B ⟨1⟩
  let gEndB := Idle.settle (mustApply gCh1B ⟨1⟩ (.chooseMode dbl1B)) 40
  -- Also test non-prevented partial branch: Bloatfly Swarm has 1 +1/+1 counter, takes 2 damage from Shock
  let gP0 := insertObject oneReplayMain bloatflySwarm ⟨0⟩ .battlefield (some ⟨0⟩)
    { counters := #[(.plusOnePlusOne, 1)] }
  let gP0 := addPermanent gP0 testVorinclexMonstrousRaiderOneR ⟨0⟩ ⟨0⟩
  let gP0 := addPermanent gP0 testVorinclexMonstrousRaiderOneR ⟨1⟩ ⟨1⟩
  let gP0 := withRedMana (addToHand gP0 shock ⟨0⟩) ⟨0⟩ 1
  let swarmPId := (namedPermanent gP0 "Bloatfly Swarm").id
  let vorP0Id := (gP0.battlefield.find? (fun o => o.owner == ⟨0⟩ && o.printed.name == "Vorinclex, Monstrous Raider")).map (·.id)
  let shP := handCardNamed gP0 ⟨0⟩ "Shock"
  let gPCh0 := stepToChoiceOne (mustApply (mustApply (mustApply gP0 ⟨0⟩ (.cast shP.id)) ⟨0⟩ (.target (.permanent swarmPId))) ⟨0⟩ .pay) 40
  let (pDbl0, pHalv0) :=
    match gPCh0.pending with
    | .chooseReplacement _ choices => if choices[0]?.any (fun (c : ReplacementId) => c.object == vorP0Id) then (0, 1) else (1, 0)
    | _ => (0, 1)
  let gPCh1 := stepToChoiceOne (mustApply gPCh0 ⟨0⟩ (.chooseMode pHalv0)) 30
  let pDbl1 :=
    match gPCh1.pending with
    | .chooseReplacement _ choices => if choices[0]?.any (fun (c : ReplacementId) => c.object == vorP0Id) then 0 else 1
    | _ => 0
  let gPEnd := Idle.settle (mustApply gPCh1 ⟨1⟩ (.chooseMode pDbl1)) 40
  let _ := pDbl0
  p0Ok && p1AOk && p1BOk &&
    (gEndA.player ⟨0⟩).counterCount .rad == 1 && (gEndA.player ⟨1⟩).counterCount .rad == 0 &&
    (namedPermanent gEndA "Bloatfly Swarm").status.plusOnePlusOne == 1 &&
    gEndA.replacementOrder.isEmpty &&
    (gEndB.player ⟨0⟩).counterCount .rad == 0 && (gEndB.player ⟨1⟩).counterCount .rad == 1 &&
    (namedPermanent gEndB "Bloatfly Swarm").status.plusOnePlusOne == 1 &&
    gEndB.replacementOrder.isEmpty &&
    (gPEnd.player ⟨0⟩).counterCount .rad == 0 && (gPEnd.player ⟨1⟩).counterCount .rad == 1 &&
    !onBattlefield gPEnd "Bloatfly Swarm" &&
    replayMatchesOne g0 gEndA && replayMatchesOne g0 gEndB && replayMatchesOne gP0 gPEnd

/-! ### 21. Mariposa Military Base `playerCountersOnEnter` — commuting halvers & non-commuting prompt -/

private def testCounterAdderOneR : CardDef :=
  fromOracle [
    "Counter Adder ONER",
    "{2}{G}",
    "Enchantment",
    "If you would put one or more counters on a permanent or player, put that many plus one of each of those kinds of counters on that permanent or player instead."
  ]

#guard
  -- (a) 3-player Mariposa Military Base entering tapped for 2 rad counters while BOTH opponents
  -- control Vorinclex, Monstrous Raider: the two halvers commute ((2 / 2) / 2 = 0) with no tie,
  -- landing tapped with 0 rad counters.
  let g0 := addPermanent (addPermanent oneReplay3p testVorinclexMonstrousRaiderOneR ⟨1⟩ ⟨1⟩) testVorinclexMonstrousRaiderOneR ⟨2⟩ ⟨2⟩
  let g0 := addToHand g0 mariposaMilitaryBase ⟨0⟩
  let baseId := (handCardNamed g0 ⟨0⟩ "Mariposa Military Base").id
  let gOpt := stepToChoiceOne (mustApply g0 ⟨0⟩ (.playLand baseId)) 20
  let tapIdx :=
    match gOpt.pending with
    | .chooseReplacement _ choices =>
      if choices[0]?.any (·.kind == .mayEnterTappedGetCounters) then 0 else 1
    | _ => 0
  let gEnd := Idle.settle (mustApply gOpt ⟨0⟩ (.chooseMode tapIdx)) 40
  let entered := namedPermanent gEnd "Mariposa Military Base"
  -- (b) Non-commuting order matters: P0 controls a +1 player-counter adder and P1 controls
  -- Vorinclex, Monstrous Raider (halver). Accepting tapped entry for 2 rad counters preserves the
  -- tapped battlefield entry and prompts P0:
  -- Adder first: (2 + 1) / 2 = 1 rad counter; Halver first: (2 / 2) + 1 = 2 rad counters.
  let gN0 := addPermanent (addPermanent oneReplayMain testCounterAdderOneR ⟨0⟩ ⟨0⟩) testVorinclexMonstrousRaiderOneR ⟨1⟩ ⟨1⟩
  let gN0 := addToHand gN0 mariposaMilitaryBase ⟨0⟩
  let baseNId := (handCardNamed gN0 ⟨0⟩ "Mariposa Military Base").id
  let gNOpt := stepToChoiceOne (mustApply gN0 ⟨0⟩ (.playLand baseNId)) 20
  let tapNIdx :=
    match gNOpt.pending with
    | .chooseReplacement _ choices =>
      if choices[0]?.any (·.kind == .mayEnterTappedGetCounters) then 0 else 1
    | _ => 0
  let gNCh := stepToChoiceOne (mustApply gNOpt ⟨0⟩ (.chooseMode tapNIdx)) 30
  let (addIdx, halvIdx, nPromptOk) :=
    match gNCh.pending with
    | .chooseReplacement q choices =>
      let ok := q == ⟨0⟩ && choices.size == 2 &&
        choices.any (·.kind == .extraCounterOnPermanents) &&
        choices.any (·.kind == .multiplyCountersPut)
      if choices[0]?.any (·.kind == .extraCounterOnPermanents) then (0, 1, ok) else (1, 0, ok)
    | _ => (0, 1, false)
  let gAddFirst := Idle.settle (mustApply gNCh ⟨0⟩ (.chooseMode addIdx)) 40
  let gHalvFirst := Idle.settle (mustApply gNCh ⟨0⟩ (.chooseMode halvIdx)) 40
  testCounterAdderOneR.modellingError?.isNone &&
    onBattlefield gEnd "Mariposa Military Base" && entered.status.tapped &&
    (gEnd.player ⟨0⟩).counterCount .rad == 0 &&
    nPromptOk &&
    onBattlefield gAddFirst "Mariposa Military Base" &&
    (namedPermanent gAddFirst "Mariposa Military Base").status.tapped &&
    (gAddFirst.player ⟨0⟩).counterCount .rad == 1 &&
    onBattlefield gHalvFirst "Mariposa Military Base" &&
    (namedPermanent gHalvFirst "Mariposa Military Base").status.tapped &&
    (gHalvFirst.player ⟨0⟩).counterCount .rad == 2 &&
    replayMatchesOne g0 gEnd && replayMatchesOne gN0 gAddFirst && replayMatchesOne gN0 gHalvFirst

/-! ### 22. Combined Infect + Toxic 3 attacker against defending Melira + Vorinclex -/

private def testInfectToxic3OneR : CardDef :=
  fromOracle [
    "Blighted Mite ONER",
    "{1}{G}",
    "Creature — Phyrexian Mite",
    "1/1",
    "Infect",
    "Toxic 3"
  ]

#guard
  -- A 1/1 creature with BOTH Infect and Toxic 3 attacks P1, who controls Melira + Vorinclex:
  -- (a) P1 chooses Vorinclex halver first on Infect (1 / 2 = 0, Melira does not apply yet).
  --     Then Toxic 3 MUST prompt P1 again (cannot bypass Melira and give 3 poison!):
  --     - Halver first again: 3 / 2 = 1 -> Melira caps 1 -> 1 + lockout -> 1 poison + lockout.
  --     - Melira first: Melira caps 3 -> 1 + lockout -> halver 1 / 2 = 0 -> 0 poison + lockout.
  -- (b) P1 chooses Melira first on Infect (caps 1 -> 1 + lockout, halver -> 0):
  --     Toxic 3 is immediately blocked with no second prompt -> 0 poison + lockout.
  let g0 := addPermanent oneReplayMain testInfectToxic3OneR ⟨0⟩ ⟨0⟩
  let g0 := addPermanent (addPermanent g0 meliraTheLivingCure ⟨1⟩ ⟨1⟩) testVorinclexMonstrousRaiderOneR ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand g0 testGive2PoisonOneR ⟨0⟩) ⟨0⟩ 1
  let atkId := (namedPermanent g0 "Blighted Mite ONER").id
  let melId := (namedPermanent g0 "Melira, the Living Cure").id
  let vorId := (namedPermanent g0 "Vorinclex, Monstrous Raider").id
  let findMelHalv (g : Game) : Nat × Nat × Bool :=
    match g.pending with
    | .chooseReplacement q choices =>
      let ok := q == ⟨1⟩ && choices.size == 2 &&
        choices.any (·.kind == .capPlayerCountersOncePerTurn) &&
        choices.any (·.kind == .multiplyCountersPut)
      if choices[0]?.any (·.kind == .capPlayerCountersOncePerTurn) then (0, 1, ok) else (1, 0, ok)
    | _ => (0, 1, false)
  let followUpAfterRemoval (gAfterCombat : Game) : Nat :=
    let gMain := skipTo gAfterCombat .postcombatMain 30
    let (gR1, _) := gMain.move melId (.graveyard ⟨1⟩) none
    let (gR2, _) := gR1.move vorId (.graveyard ⟨1⟩) none
    let sp := handCardNamed gR2 ⟨0⟩ "Infectious Bolt ONER"
    let gDone := Idle.settle (mustApply (mustApply (mustApply gR2 ⟨0⟩ (.cast sp.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
    (gDone.player ⟨1⟩).poison
  let gAtk := skipToPending g0 .declareAttackers 30
  let gChInf := stepToChoiceOne (mustApply gAtk ⟨0⟩ (.declareAttackers #[atkId])) 60
  let (melInfIdx, halvInfIdx, infPromptOk) := findMelHalv gChInf
  -- (a) Halver first on Infect -> MUST open a second CR 616.1 prompt for Toxic 3!
  let gChTox := stepToChoiceOne (mustApply gChInf ⟨1⟩ (.chooseMode halvInfIdx)) 40
  let (melToxIdx, halvToxIdx, toxPromptOk) := findMelHalv gChTox
  let gHalvThenHalv := Idle.settle (mustApply gChTox ⟨1⟩ (.chooseMode halvToxIdx)) 50
  let gHalvThenMel := Idle.settle (mustApply gChTox ⟨1⟩ (.chooseMode melToxIdx)) 50
  -- (b) Melira first on Infect -> locks out Toxic 3 immediately with no second prompt!
  let gMelFirst := Idle.settle (mustApply gChInf ⟨1⟩ (.chooseMode melInfIdx)) 50
  testInfectToxic3OneR.modellingError?.isNone &&
    infPromptOk && toxPromptOk &&
    (gHalvThenHalv.player ⟨1⟩).poison == 1 && followUpAfterRemoval gHalvThenHalv == 1 &&
    (gHalvThenMel.player ⟨1⟩).poison == 0 && followUpAfterRemoval gHalvThenMel == 0 &&
    (gMelFirst.player ⟨1⟩).poison == 0 && followUpAfterRemoval gMelFirst == 0 &&
    replayMatchesOne g0 gHalvThenHalv && replayMatchesOne g0 gHalvThenMel && replayMatchesOne g0 gMelFirst

/-! ### 23. Suppressed proliferate / infect / toxic still install Melira's rest-of-turn lockout -/

#guard
  -- With Melira under P1 and Vorinclex (doubler) under P0, running proliferate (both single-target
  -- `ResolutionHelpers.proliferateTarget` and multi-target `ProposalResume.finishProliferatePlayerKinds`),
  -- noncombat infect (`Damage.dealDamageToPlayer`), or combat toxic (`Combat.dealCombatStepToPlayerDealt`)
  -- inside a suppressed batch MUST still apply Melira and install the rest-of-turn lockout!
  let gBase := addPermanent (addPermanent oneReplayMain testVorinclexMonstrousRaiderOneR ⟨0⟩ ⟨0⟩) meliraTheLivingCure ⟨1⟩ ⟨1⟩
  let gBase := withBlackMana (addToHand gBase testGive2PoisonOneR ⟨0⟩) ⟨0⟩ 1
  let melId := (namedPermanent gBase "Melira, the Living Cure").id
  let vorId := (namedPermanent gBase "Vorinclex, Monstrous Raider").id
  let checkLockedAfterRemoval (gAfter : Game) : Bool :=
    let beforeP := (gAfter.player ⟨1⟩).poison
    let (gR1, _) := gAfter.move melId (.graveyard ⟨1⟩) none
    let (gR2, _) := gR1.move vorId (.graveyard ⟨1⟩) none
    let sp := handCardNamed gR2 ⟨0⟩ "Infectious Bolt ONER"
    let gDone := Idle.settle (mustApply (mustApply (mustApply gR2 ⟨0⟩ (.cast sp.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
    gAfter.playerCantGetCounters ⟨1⟩ .poison && (gDone.player ⟨1⟩).poison == beforeP
  -- (a) Suppressed single-target `proliferateTarget` (ResolutionHelpers.lean)
  let gP0 := gBase.record (GameEvent.poisoned gBase.turnNumber ⟨1⟩ 1 (cause := .oneShotEffect none none none))
  let gSupProlifSingle := gP0.withBatchCore none (suppressInteractive := true) fun g =>
    g.proliferateTarget ⟨0⟩ #[.player ⟨1⟩]
  -- (b) Suppressed `finishProliferatePlayerKinds` (ProposalResume.lean)
  let gSupProlifMulti := gP0.withBatchCore none (suppressInteractive := true) fun g =>
    g.finishProliferatePlayerKinds ⟨0⟩ ⟨1⟩ #[.poison] #[] #[] #[] false 0 none false
  -- (c) Suppressed noncombat infect (`Damage.dealDamageToPlayer`)
  let gInf0 := addPermanent gBase testInfectToxic3OneR ⟨0⟩ ⟨0⟩
  let infSrc := namedPermanent gInf0 "Blighted Mite ONER"
  let gSupNoncombatInf := gInf0.withBatchCore none (suppressInteractive := true) fun g =>
    g.dealDamageToPlayer ⟨1⟩ 2 (source := some infSrc) (sourceSnap := some (g.snapshot infSrc))
  -- (d) Suppressed combat toxic (`Combat.dealCombatStepToPlayerDealt`)
  let gTox0 := addPermanent gBase crawlingChorus ⟨0⟩ ⟨0⟩
  let ccSrc := namedPermanent gTox0 "Crawling Chorus"
  let gSupCombatTox := gTox0.withBatchCore none (suppressInteractive := true) fun g =>
    (g.dealCombatStepToPlayerDealt {} false g.events.size ccSrc (g.snapshot ccSrc) ⟨1⟩
      (g.playerName ⟨1⟩) { amount := 1 }).1
  checkLockedAfterRemoval gSupProlifSingle &&
    checkLockedAfterRemoval gSupProlifMulti &&
    checkLockedAfterRemoval gSupNoncombatInf &&
    checkLockedAfterRemoval gSupCombatTox

end Mtg.Engine.Tests
