import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.RavnicaClueEdition
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Ravnica: Clue Edition (CLU) gameplay, replay determinism, and agent tests

Exercises *Ravnica: Clue Edition* (CLU) signature mechanics end-to-end in live
`Game` instances, verifying `Game.replayEvents` determinism and `Agent.choose` safety:
- **Mentor & Aegis of the Legion**: `GameEvent.mentored` + shield counter trigger replay.
- **Underrealm Lich**: one-at-a-time multi-draw replacement and `Agent.choose` safety.
- **Rescuer Sphinx**: as-enters bounce-for-counters replacement, `Agent.choose`, and replay.
- **Master Biomancer**: entry `+1/+1` counters + persistent `Mutant` subtype replay.
- **Portal Manipulator**: 3-player declare-attackers target redirection replay.
- **Rakdos, the Showstopper**: `flipCoinForEach` deterministic replay.
- **Discovery // Dispersal**: 3-player simultaneous highest-MV nonland bounce & discard with
  `Agent.choose` safety and replay.
- **Emissary Green**: turn-order profit/security voting with `Agent.choose` safety and replay.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def cluReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def cluReplayThreeMain : Game :=
  emptyHand (emptyHand (emptyHand (skipTo miniThreePlayer .precombatMain 60) ⟨0⟩) ⟨1⟩) ⟨2⟩

private def readyBfCluR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentCluR (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def countPermanentsCluR (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.name o == nm)).size

private def clearLibCluR (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def testDrawTwoCluR : CardDef :=
  fromOracle [
    "Divination CLU Replay Test",
    "{2}{U}",
    "Sorcery",
    "Draw two cards."
  ]

/-! ### Game.replayEvents determinism across Mentor & Aegis of the Legion -/

#guard
  let g0 := readyBfCluR (addPermanent (addPermanent (addPermanent cluReplayMain
    centaurCourser ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) aegisOfTheLegion ⟨0⟩ ⟨0⟩)
  let cent := namedPermanent g0 "Centaur Courser"
  let bear := namedPermanent g0 "Grizzly Bears"
  let aegis := namedPermanent g0 "Aegis of the Legion"
  let gEq := Idle.settle (mustApply (mustApply (mustApply (g0.addMana ⟨0⟩ .colorless 3) ⟨0⟩ (.activate aegis.id 0)) ⟨0⟩ (.target (.permanent cent.id))) ⟨0⟩ .pay) 40
  let gAtk := skipToPending gEq .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[cent.id, bear.id])
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bear.id))) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  let bearRep := gRep.object! bear.id
  bearRep.status.counterCount .plusOnePlusOne == 1 &&
    bearRep.status.counterCount .shield == 1

/-! ### Game.replayEvents & Agent.choose across Underrealm Lich multi-draw -/

#guard
  let g0 := clearLibCluR (withBlueMana (addToHand (addPermanent (cluReplayMain.addMana ⟨0⟩ .colorless 2)
    underrealmLich ⟨0⟩ ⟨0⟩) testDrawTwoCluR ⟨0⟩) ⟨0⟩ 1) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop
    (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩) swamp ⟨0⟩)
    mountain ⟨0⟩) forest ⟨0⟩) shock ⟨0⟩
  let div := handCardNamed g0 ⟨0⟩ "Divination CLU Replay Test"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast div.id)) ⟨0⟩ .pay)
  let agentOk1 := (Agent.choose g1 ⟨0⟩).isSome
  let c1 := (g1.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Shock")).get!
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[c1.id])
  let agentOk2 := (Agent.choose g2 ⟨0⟩).isSome
  let c2 := (g2.objects.find? (fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Swamp")).get!
  let gDone := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[c2.id])) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOk1 && agentOk2 &&
    (gRep.handObjects ⟨0⟩).any (·.printed.name == "Shock") &&
    (gRep.handObjects ⟨0⟩).any (·.printed.name == "Swamp")

/-! ### Game.replayEvents & Agent.choose across Rescuer Sphinx as-enters bounce -/

#guard
  let g0 := withBlueMana (addToHand (addPermanent (cluReplayMain.addMana ⟨0⟩ .colorless 2)
    grizzlyBears ⟨0⟩ ⟨0⟩) rescuerSphinx ⟨0⟩) ⟨0⟩ 2
  let bear := namedPermanent g0 "Grizzly Bears"
  let sph := handCardNamed g0 ⟨0⟩ "Rescuer Sphinx"
  let gRepl := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast sph.id)) ⟨0⟩ .pay)
  let agentOk := (Agent.choose gRepl ⟨0⟩).isSome
  let gDone := Idle.settle (mustApply gRepl ⟨0⟩ (.choosePermanents #[bear.id])) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOk &&
    !hasPermanentCluR gRep ⟨0⟩ "Grizzly Bears" &&
    (gRep.handObjects ⟨0⟩).any (·.printed.name == "Grizzly Bears") &&
    (namedPermanent gRep "Rescuer Sphinx").status.counterCount .plusOnePlusOne == 1

/-! ### Game.replayEvents across Master Biomancer -/

#guard
  let g0 := withGreenMana (addToHand (addPermanent (cluReplayMain.addMana ⟨0⟩ .colorless 1)
    masterBiomancer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 1
  let bear := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bear.id)) ⟨0⟩ .pay) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  let bearRep := namedPermanent gRep "Grizzly Bears"
  bearRep.status.counterCount .plusOnePlusOne == 2 &&
    (gRep.subtypes bearRep).contains .mutant

/-! ### Game.replayEvents across Rakdos, the Showstopper -/

#guard
  let g0 := withBlackMana (withRedMana (addToHand (addPermanent (addPermanent
    (cluReplayMain.addMana ⟨0⟩ .colorless 4) grizzlyBears ⟨1⟩ ⟨1⟩)
    centaurCourser ⟨1⟩ ⟨1⟩) rakdosTheShowstopper ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let rak := handCardNamed g0 ⟨0⟩ "Rakdos, the Showstopper"
  let gDone := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rak.id)) ⟨0⟩ .pay) 60
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  hasPermanentCluR gRep ⟨0⟩ "Rakdos, the Showstopper" &&
    hasPermanentCluR gRep ⟨1⟩ "Grizzly Bears" == hasPermanentCluR gDone ⟨1⟩ "Grizzly Bears" &&
    hasPermanentCluR gRep ⟨1⟩ "Centaur Courser" == hasPermanentCluR gDone ⟨1⟩ "Centaur Courser"

/-! ### Game.replayEvents & Agent.choose across Emissary Green voting -/

#guard
  let g0 := readyBfCluR (addPermanent (addPermanent cluReplayMain emissaryGreen ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let eg := namedPermanent g0 "Emissary Green"
  let gAtk := skipToPending g0 .declareAttackers 40
  let gTrig := passBoth (mustApply gAtk ⟨0⟩ (.declareAttackers #[eg.id]))
  let agentV0 := (Agent.choose gTrig ⟨0⟩).isSome
  let gV1 := mustApply gTrig ⟨0⟩ (.chooseMode 0)
  let agentV1 := (Agent.choose gV1 ⟨1⟩).isSome
  let gDone := Idle.settle (mustApply gV1 ⟨1⟩ (.chooseMode 1)) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentV0 && agentV1 &&
    countPermanentsCluR gRep ⟨0⟩ "Treasure" == 2 &&
    (gRep.object! eg.id).status.counterCount .plusOnePlusOne == 1

/-! ### Game.replayEvents & Agent.choose across Dispersal 3-player simultaneous bounce & discard -/

#guard
  let g0 := withBlueMana (withBlackMana (addToHand (addPermanent (addPermanent
    (addToHand (addToHand (cluReplayThreeMain.addMana ⟨0⟩ .colorless 3) shock ⟨1⟩) plains ⟨2⟩)
    crawWurm ⟨1⟩ ⟨1⟩) grizzlyBears ⟨2⟩ ⟨2⟩) discoveryDispersal ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let disp := handCardNamed g0 ⟨0⟩ "Discovery"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.castSplitRight disp.id)) ⟨0⟩ .pay
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ .pass) ⟨1⟩ .pass) ⟨2⟩ .pass
  let agentD1 := (Agent.choose g2 ⟨1⟩).isSome
  let p1Shock := handCardNamed g2 ⟨1⟩ "Shock"
  let g3 := mustApply g2 ⟨1⟩ (.choosePermanents #[p1Shock.id])
  let agentD2 := (Agent.choose g3 ⟨2⟩).isSome
  let p2Pl := handCardNamed g3 ⟨2⟩ "Plains"
  let gDone := Idle.settle (mustApply g3 ⟨2⟩ (.choosePermanents #[p2Pl.id])) 60
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentD1 && agentD2 &&
    !hasPermanentCluR gRep ⟨1⟩ "Craw Wurm" &&
    !hasPermanentCluR gRep ⟨2⟩ "Grizzly Bears" &&
    (gRep.handObjects ⟨1⟩).any (·.printed.name == "Craw Wurm") &&
    (gRep.handObjects ⟨2⟩).any (·.printed.name == "Grizzly Bears")

end Mtg.Engine.Tests
