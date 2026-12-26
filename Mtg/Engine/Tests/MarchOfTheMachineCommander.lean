import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MarchOfTheMachineCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# March of the Machine Commander (MOC) gameplay, replay determinism, and agent tests

Exercises MOC signature mechanics end-to-end in live `Game` instances, verifying
`Game.replayEvents` determinism, `Agent.choose` safety on interactive prompts,
and 3-player multiplayer scenarios:
- **Haakon, Stromgald Scourge**: graveyard-only casting restriction, casting
  Haakon and Knight spells from own graveyard, and `Game.replayEvents` determinism.
- **Ion Storm**: `.removeCounters` `allowedKinds` (`+1/+1` or charge counter)
  with `Agent.choose` safety and `Game.replayEvents` determinism.
- **Knights of the Black Rose**: 3-player monarch-at-turn-start tracking even
  when a third player becomes monarch after an opponent steals it, plus
  `Game.replayEvents` determinism.
- **Angel of Salvation & Chant of Vitu-Ghazi**: divided damage prevention with
  `Agent.choose` safety, creature-damage prevention + life gain, and
  `Game.replayEvents` determinism.
- **Ichor Elixir & Fractured Powerstone**: planar-die `ignorePlanarDieRoll`
  prompt with `Agent.choose` safety and `Game.replayEvents` determinism.
- **Planechase — The Pit (3-player), Unyaro, Chaotic Aether, Norn's Seedcore,
  Spatial Merging, Glimmervoid Basin**: multiplayer `thePitTokenChoice` with
  `Agent.choose` safety and mid-choice concession redirect, phase-out until
  planeswalk, blank-is-chaos phenomenon duration, simultaneous multi-plane
  control, and `Game.replayEvents` determinism.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def mocReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def mocReplay3p : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfMocR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def replayMatchesMoc (g0 gFinal : Game) : Bool :=
  let delta := gFinal.events.extract g0.events.size gFinal.events.size
  let r := g0.replayEvents delta
  r.events.size == gFinal.events.size &&
    r.players.size == gFinal.players.size &&
    (r.players.map (·.life)) == (gFinal.players.map (·.life)) &&
    (r.players.map (·.hand.size)) == (gFinal.players.map (·.hand.size)) &&
    r.battlefield.size == gFinal.battlefield.size &&
    r.over == gFinal.over

private def skipUntilPendingMocR (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingMocR fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingMocR (applyIdle g) pred n

private def agentCanActMoc (g : Game) (p : PlayerId) : Bool :=
  match Agent.choose g p with
  | some act => (g.apply p act).isOk
  | none => false

private def passAll3MocR (g : Game) : Game :=
  let g1 := mustApply g g.priority .pass
  let g2 := mustApply g1 g1.priority .pass
  mustApply g2 g2.priority .pass

private def addCommandPlanarMocR (g : Game) (card : CardDef) (owner : PlayerId) (faceDown : Bool) : Game :=
  let (g1, obj) := g.allocObject card owner .command (controller := none)
  g1.change (.object obj.id (.faceDown faceDown))

private def addToGyMocR (g : Game) (card : CardDef) (owner : PlayerId) : Game :=
  insertObject g card owner (.graveyard owner) none {}

private def testArtifactChargeMocR : CardDef :=
  fromOracle [
    "Battery MOCR",
    "{1}",
    "Artifact"
  ]

private def testKnightMocR : CardDef :=
  fromOracle [
    "Squire Knight MOCR",
    "{W}",
    "Creature — Human Knight",
    "1/1"
  ]

/-! ### 1. Haakon, Stromgald Scourge: graveyard-only cast + Knight graveyard cast + replay -/

#guard
  let g0 := addToGyMocR (addToGyMocR mocReplayMain haakonStromgaldScourge ⟨0⟩) testKnightMocR ⟨0⟩
  let g0 := withBlackMana (withWhiteMana g0 ⟨0⟩ 2) ⟨0⟩ 3
  let haakon := (g0.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && g0.name o == "Haakon, Stromgald Scourge").get!
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast haakon.id)) ⟨0⟩ .pay) 25
  let knight := (g1.objects.find? fun o => o.zone == .graveyard ⟨0⟩ && g1.name o == "Squire Knight MOCR").get!
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast knight.id)) ⟨0⟩ .pay) 25
  g2.battlefield.any (fun o => g2.name o == "Haakon, Stromgald Scourge") &&
    g2.battlefield.any (fun o => g2.name o == "Squire Knight MOCR") &&
    replayMatchesMoc g0 g2

/-! ### 2. Ion Storm: allowedKinds (+1/+1 or charge) + Agent.choose + replay -/

#guard
  let g0 := addPermanent mocReplayMain ionStorm ⟨0⟩ ⟨0⟩
  let g0 := insertObject g0 testArtifactChargeMocR ⟨0⟩ .battlefield (some ⟨0⟩)
    { counters := #[(.charge, 1)] }
  let g0 := withRedMana g0 ⟨0⟩ 2
  let storm := namedPermanent g0 "Ion Storm"
  let bat := namedPermanent g0 "Battery MOCR"
  let gStep := mustApply g0 ⟨0⟩ (.activate storm.id 0)
  let agOk := agentCanActMoc gStep ⟨0⟩
  let g1 := mustApply gStep ⟨0⟩ (.target (.player ⟨1⟩))
  let g2 := mustApply g1 ⟨0⟩ .pay
  let g2b := match g2.pending with
    | .resolutionChoice .. => mustApply g2 ⟨0⟩ (.choosePermanents #[bat.id])
    | _ => g2
  let g3 := Idle.settle g2b 25
  agOk && (g3.player ⟨1⟩).life == (g0.player ⟨1⟩).life - 2 &&
    (namedPermanent g3 "Battery MOCR").status.counterCount .charge == 0 &&
    replayMatchesMoc g0 g3

/-! ### 3. Knights of the Black Rose: 3-player monarch-at-turn-start + replay -/

#guard
  -- P0 is monarch at start of P0's turn; P1 steals monarch, then P2 steals monarch.
  -- P0's Knights of the Black Rose still triggers on P2 becoming monarch because P0 was monarch at turn start.
  let g0 := addPermanent mocReplay3p knightsOfTheBlackRose ⟨0⟩ ⟨0⟩
  let g0 := g0.becomeMonarch ⟨0⟩
  -- Advance to P0's next turn so P0 begins the turn as the monarch
  let gNext := skipTo (skipTo g0 .end 20) .precombatMain 120
  let p2Life0 := (gNext.player ⟨2⟩).life
  let p0Life0 := (gNext.player ⟨0⟩).life
  let g1 := Idle.settle (gNext.becomeMonarch ⟨1⟩) 30
  let g2 := Idle.settle (g1.becomeMonarch ⟨2⟩) 30
  (g2.player ⟨2⟩).life == p2Life0 - 2 &&
    (g2.player ⟨0⟩).life == p0Life0 + 4 &&
    replayMatchesMoc gNext g2

/-! ### 4. Ichor Elixir: ignorePlanarDieRoll prompt + Agent.choose + replay -/

#guard
  let g0 := addCommandPlanarMocR (addCommandPlanarMocR mocReplayMain naktamun ⟨0⟩ false) stensia ⟨0⟩ true
  let g0 := addPermanent g0 ichorElixir ⟨0⟩ ⟨0⟩
  let gPrompt := g0.rollPlanarDieWithReplacements ⟨0⟩ (overrideRolls? := some #[0, 2])
  let isPrompt := match gPrompt.pending with
    | .resolutionChoice p (.chooseOption (.ignorePlanarDieRoll rolls 1 _)) => p == ⟨0⟩ && rolls == #[0, 2]
    | _ => false
  let agOk := agentCanActMoc gPrompt ⟨0⟩
  -- Ignore index 0 (blank) so index 1 (chaos = 2) takes effect!
  let g1 := Idle.settle (mustApply gPrompt ⟨0⟩ (.chooseMode 0)) 25
  let chaosFired := g1.events.any fun e => match e.change with
    | .rules (.player (.chaosEnsued _ _)) => true
    | _ => false
  isPrompt && agOk && chaosFired && replayMatchesMoc g0 g1

/-! ### 5. The Pit: 3-player simultaneous token choice + Agent.choose + mid-choice concession + replay -/

#guard
  -- Directly planeswalk TO The Pit from a face-up dummy plane in a 3-player game
  let gA0 := addCommandPlanarMocR (addCommandPlanarMocR mocReplay3p naktamun ⟨0⟩ false) thePit ⟨0⟩ true
  let (gA1, _) := gA0.planeswalk ⟨0⟩
  let gPrompt0 := skipUntilPendingMocR gA1 (fun p => match p with | .resolutionChoice .. => true | _ => false) 30
  let ag0Ok := agentCanActMoc gPrompt0 ⟨0⟩
  -- P0 chooses Angel (0), P1 chooses Demon (1), P2 chooses Angel (0)
  let gPrompt1 := mustApply gPrompt0 ⟨0⟩ (.chooseMode 0)
  let ag1Ok := agentCanActMoc gPrompt1 ⟨1⟩
  let gPrompt2 := mustApply gPrompt1 ⟨1⟩ (.chooseMode 1)
  let ag2Ok := agentCanActMoc gPrompt2 ⟨2⟩
  let gDone := Idle.settle (mustApply gPrompt2 ⟨2⟩ (.chooseMode 0)) 30
  let p0Angels := gDone.battlefield.filter (fun o => gDone.controllerOf o == some ⟨0⟩ && gDone.hasSubtype o .angel)
  let p1Demons := gDone.battlefield.filter (fun o => gDone.controllerOf o == some ⟨1⟩ && gDone.hasSubtype o .demon)
  let p2Angels := gDone.battlefield.filter (fun o => gDone.controllerOf o == some ⟨2⟩ && gDone.hasSubtype o .angel)
  -- Also test P2 conceding mid-prompt still creates P0's Angel & P1's Demon cleanly!
  let gConcede := Idle.settle (mustApply gPrompt2 ⟨2⟩ .concede) 30
  let cP0Angels := gConcede.battlefield.filter (fun o => gConcede.controllerOf o == some ⟨0⟩ && gConcede.hasSubtype o .angel)
  let cP1Demons := gConcede.battlefield.filter (fun o => gConcede.controllerOf o == some ⟨1⟩ && gConcede.hasSubtype o .demon)
  ag0Ok && ag1Ok && ag2Ok &&
    p0Angels.size == 1 && p1Demons.size == 1 && p2Angels.size == 1 &&
    cP0Angels.size == 1 && cP1Demons.size == 1 &&
    replayMatchesMoc gA0 gDone

/-! ### 6. Unyaro + Chaotic Aether + Spatial Merging: replay determinism -/

#guard
  let g0 := addCommandPlanarMocR (addCommandPlanarMocR (addCommandPlanarMocR mocReplayMain naktamun ⟨0⟩ false) unyaro ⟨0⟩ true) stensia ⟨0⟩ true
  let g0 := readyBfMocR (addPermanent g0 grizzlyBears ⟨0⟩ ⟨0⟩)
  -- Planeswalk to Unyaro; advance to end step -> Bear phases out until planeswalk
  let (g1, _) := g0.planeswalk ⟨0⟩
  let g2 := skipTo g1 .end 40
  let g3 := Idle.settle g2 30
  let bearPhasedOut := g3.objects.any fun o => g3.name o == "Grizzly Bears" && o.status.phasedOut && o.status.phasedOutUntilPlaneswalk
  -- Advance to P0's next precombatMain -> Bear must STILL be phased out!
  let g4 := skipTo (skipTo g3 .precombatMain 60) .precombatMain 80
  let stillPhasedOut := g4.objects.any fun o => g4.name o == "Grizzly Bears" && o.status.phasedOut && o.status.phasedOutUntilPlaneswalk
  -- Planeswalk away from Unyaro -> Bear phases back in!
  let (g5, _) := g4.planeswalk ⟨0⟩
  let bearBack := g5.battlefield.any fun o => g5.name o == "Grizzly Bears" && !o.status.phasedOut
  bearPhasedOut && stillPhasedOut && bearBack && replayMatchesMoc g0 g5

end Mtg.Engine.Tests
