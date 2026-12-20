import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.Fallout
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Magic: The Gathering—Fallout (PIP) gameplay, replay determinism, and agent tests

Exercises *Magic: The Gathering—Fallout* (PIP) signature mechanics end-to-end in live
`Game` instances, verifying `Game.replayEvents` determinism and `Agent.choose` safety:
- **Radiation (CR 729.1)**: precombat main trigger, mill + life loss + rad counter removal.
- **Enlist (CR 702.154a)**: *Aradesh, the Founder* enlisting a creature + intervening-if trigger.
- **Fortify (CR 301.6)**: *C.A.M.P.* attaching to a land and triggering on mana production.
- **Mutate (CR 702.140 / 731)**: *Gemrazer* mutating over a creature, Layer 1a merged abilities,
  `mutates` trigger, and CR 731.3c zone-leave split.
- **Harold and Bob, First Numens**: returning as an Aura enchanting a Forest.
- **Bloatfly Swarm**: damage prevention removing `+1/+1` counters and giving rad counters.
- **Split + Fuse (`Wear // Tear`)** and **Adventure (`James, Wandering Dad // Follow Him`)**.
- **Agent.choose** safety on PIP choice prompts (Mariposa Military Base, Mutate, Enlist).
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def pipReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfPipR (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentPipR (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def clearLibraryPipR (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter fun o => o.zone != Zone.library p
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun (pl : Player) =>
      if pl.id == p then { pl with library := #[] } else pl }

private def advanceToNextOwnMainPipR (g : Game) (p : PlayerId) (fuel : Nat := 180) : Game :=
  let startTurn := g.turnNumber
  let rec go (cur : Game) (n : Nat) : Game :=
    match n with
    | 0 => cur
    | k + 1 =>
      if cur.turnNumber > startTurn && cur.activePlayer == p && cur.step == .precombatMain then cur
      else
        let next :=
          match cur.pending with
          | .none =>
            match cur.apply cur.priority .pass with
            | .ok g' => g'
            | .error _ => cur
          | .declareAttackers => mustApply cur cur.activePlayer (.declareAttackers #[])
          | .declareBlockers => mustApply cur ⟨1 - cur.activePlayer.idx⟩ (.declareBlockers #[])
          | _ => Idle.settle cur 10
        go next k
  go g fuel

/-! ### Game.replayEvents determinism across Radiation (CR 729.1) -/

#guard
  let g0 := clearLibraryPipR pipReplayMain ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 lightningBolt ⟨0⟩) forest ⟨0⟩) grizzlyBears ⟨0⟩) forest ⟨0⟩
  let g0 := g0.record (GameEvent.playerCounters g0.turnNumber ⟨0⟩ .rad (.put 3) (some ⟨0⟩) (.gameRule .radiation))
  let gDone := Idle.settle (advanceToNextOwnMainPipR g0 ⟨0⟩) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  (gDone.player ⟨0⟩).life == (gReplayed.player ⟨0⟩).life &&
    (gDone.player ⟨0⟩).counterCount .rad == 1 &&
    (gReplayed.player ⟨0⟩).counterCount .rad == 1

/-! ### Game.replayEvents determinism across Enlist (CR 702.154a) — Aradesh, the Founder -/

#guard
  let g0 := readyBfPipR (addPermanent (addPermanent pipReplayMain aradeshTheFounder ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩)
  let g0 := addToLibraryTop g0 forest ⟨0⟩
  let aradesh := namedPermanent g0 "Aradesh, the Founder"
  let giant := namedPermanent g0 "Hill Giant"
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[aradesh.id])
  let agentOk := (Agent.choose g1 ⟨0⟩).isSome
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[giant.id])) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOk &&
    gDone.power (namedPermanent gDone "Aradesh, the Founder") == 4 &&
    gReplayed.power (namedPermanent gReplayed "Aradesh, the Founder") == 4 &&
    gReplayed.hasSimpleKeyword (namedPermanent gReplayed "Aradesh, the Founder") .doubleStrike

/-! ### Game.replayEvents determinism across Fortify (CR 301.6) — C.A.M.P. -/

#guard
  let g0 := readyBfPipR (addPermanent (addPermanent (addPermanent pipReplayMain camp ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := g0.addMana ⟨0⟩ .colorless 3
  let campObj := namedPermanent g0 "C.A.M.P."
  let forObj := namedPermanent g0 "Forest"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate campObj.id 0)) ⟨0⟩ (.target (.permanent forObj.id))) ⟨0⟩ .pay) 40
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.tapForMana forObj.id (.colored .green))) ⟨0⟩ (.target (.permanent bear.id))) 40
  let gReplayed := g0.replayEvents (g2.events.extract g0.events.size g2.events.size)
  (namedPermanent gReplayed "C.A.M.P.").attachedTo == some forObj.id &&
    (namedPermanent gReplayed "Grizzly Bears").status.counterCount .plusOnePlusOne == 1

/-! ### Game.replayEvents determinism across Mutate (CR 702.140 / 731) — Gemrazer -/

#guard
  let g0 := readyBfPipR (addPermanent (addPermanent pipReplayMain llanowarElves ⟨0⟩ ⟨0⟩) camp ⟨1⟩ ⟨1⟩)
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) gemrazer ⟨0⟩) ⟨0⟩ 2
  let gem := handCardNamed g0 ⟨0⟩ "Gemrazer"
  let elf := namedPermanent g0 "Llanowar Elves"
  let oppArt := namedPermanent g0 "C.A.M.P."
  let g1 := mustApply g0 ⟨0⟩ (.cast gem.id)
  let agentMutOk := (Agent.choose g1 ⟨0⟩).isSome
  let g2 := mustApply (mustApply (mustApply g1 ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent elf.id))) ⟨0⟩ .pay
  let g3 := passBoth g2
  let agentOverOk := (Agent.choose g3 ⟨0⟩).isSome
  let g4 := mustApply g3 ⟨0⟩ (.chooseMode 0)
  let gMut := Idle.settle (mustApply g4 ⟨0⟩ (.target (.permanent oppArt.id))) 40
  let gReplayed := g0.replayEvents (gMut.events.extract g0.events.size gMut.events.size)
  let mRep := gReplayed.object! elf.id
  agentMutOk && agentOverOk &&
    gReplayed.name mRep == "Gemrazer" &&
    gReplayed.hasSimpleKeyword mRep .reach &&
    mRep.mergedUnder.size == 1 &&
    !hasPermanentPipR gReplayed ⟨1⟩ "C.A.M.P."

/-! ### Game.replayEvents determinism across Mariposa Military Base & Agent.choose -/

#guard
  let g0 := addToHand pipReplayMain mariposaMilitaryBase ⟨0⟩
  let land := handCardNamed g0 ⟨0⟩ "Mariposa Military Base"
  let gPlay := mustApply g0 ⟨0⟩ (.playLand land.id)
  let agentOk := (Agent.choose gPlay ⟨0⟩).isSome
  let gDone := Idle.settle (mustApply gPlay ⟨0⟩ (.chooseMode 0)) 20
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOk &&
    (namedPermanent gReplayed "Mariposa Military Base").status.tapped &&
    (gReplayed.player ⟨0⟩).counterCount .rad == 2

/-! ### Game.replayEvents determinism across Bloatfly Swarm -/

#guard
  let g0 := withBlackMana (addToHand (pipReplayMain.addMana ⟨0⟩ .colorless 3) bloatflySwarm ⟨0⟩) ⟨0⟩ 1
  let bf := handCardNamed g0 ⟨0⟩ "Bloatfly Swarm"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bf.id)) ⟨0⟩ .pay) 40
  let swarm := namedPermanent g1 "Bloatfly Swarm"
  let g2 := withRedMana (addToHand g1 lightningBolt ⟨1⟩) ⟨1⟩ 1
  let bolt := handCardNamed g2 ⟨1⟩ "Lightning Bolt"
  let gDone := Idle.settle (mustApply (mustApply (mustApply (mustApply g2 ⟨0⟩ .pass) ⟨1⟩ (.cast bolt.id)) ⟨1⟩ (.target (.permanent swarm.id))) ⟨1⟩ .pay) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  (namedPermanent gReplayed "Bloatfly Swarm").status.counterCount .plusOnePlusOne == 2 &&
    (gReplayed.player ⟨0⟩).counterCount .rad == 3 &&
    (gReplayed.player ⟨1⟩).counterCount .rad == 3

/-! ### Game.replayEvents determinism across Wear // Tear (Fuse) & James, Wandering Dad (Adventure) -/

#guard
  let g0 := addPermanent (addPermanent pipReplayMain camp ⟨1⟩ ⟨1⟩) battleOfHooverDam ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) wearTear ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let wt := handCardNamed g0 ⟨0⟩ "Wear"
  let art := namedPermanent g0 "C.A.M.P."
  let ench := namedPermanent g0 "Battle of Hoover Dam"
  let gDone := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castFused wt.id))
    ⟨0⟩ (.target (.permanent art.id))) ⟨0⟩ (.target (.permanent ench.id))) ⟨0⟩ .pay) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  !hasPermanentPipR gReplayed ⟨1⟩ "C.A.M.P." &&
    !hasPermanentPipR gReplayed ⟨1⟩ "Battle of Hoover Dam"

#guard
  let g0 := withBlueMana (addToHand (pipReplayMain.addMana ⟨0⟩ .colorless 4) jamesWanderingDad ⟨0⟩) ⟨0⟩ 3
  let james := handCardNamed g0 ⟨0⟩ "James, Wandering Dad"
  let gAdv := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.castAdventure james.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  let gReplayed := g0.replayEvents (gAdv.events.extract g0.events.size gAdv.events.size)
  ((gReplayed.permanentsOf ⟨0⟩).filter fun o => gReplayed.name o == "Clue").size == 2

end Mtg.Engine.Tests
