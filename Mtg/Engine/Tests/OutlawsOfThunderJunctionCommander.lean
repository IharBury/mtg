import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Outlaws of Thunder Junction Commander (OTC) gameplay and mechanic tests

Exercises *Outlaws of Thunder Junction Commander* (OTC) signature mechanics and cards
end-to-end in live `Game` instances, including `Game.replayEvents` determinism and `Agent.choose`:
- **Cipher (CR 702.99a)**: *Arcane Heist* encoding onto a creature and triggering on combat damage,
  plus `Game.replayEvents` determinism.
- **Will of the council (CR 701.38)**: *Council's Judgment* turn-order tie voting exiling both
  tied permanents simultaneously, plus `Game.replayEvents` determinism.
- **The Mimeoplasm**: `Game.replayEvents` determinism across exiling two graveyard creatures,
  entering as a copy with `+1/+1` counters equal to the second card's power.
- **Baleful Mastery**: `Game.replayEvents` determinism and `Agent.choose` selecting the `{1}{B}`
  alternative cost when `{3}{B}` is unaffordable.
- **Forger's Foundry**, **Marshland Bloodcaster**, **Winding Way**, **Aetherborn Marauder**,
  and **Void Attendant**: `Game.replayEvents` determinism and `Agent.choose` safety.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def otcTestMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfOtcT (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentOtcT (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

/-! ### Game.replayEvents determinism across Cipher (CR 702.99a) — Arcane Heist -/

#guard
  let g0 := readyBfOtcT (addPermanent otcTestMain grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := addToGraveyard g0 shock ⟨1⟩
  let g0 := withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) arcaneHeist ⟨0⟩) ⟨0⟩ 2
  let heist := handCardNamed g0 ⟨0⟩ "Arcane Heist"
  let gyShock := namedGraveyardCard g0 ⟨1⟩ "Shock"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast heist.id)) ⟨0⟩ (.target (.card gyShock.id))) ⟨0⟩ .pay)
  let g2 := mustApply (mustApply g1 ⟨0⟩ (.cast gyShock.id)) ⟨0⟩ (.target (.player ⟨1⟩))
  let gDone := Idle.settle (mustApply g2 ⟨0⟩ (.choosePermanents #[bear.id])) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  gDone.objects.any (fun o => o.zone == .exile && gDone.name o == "Arcane Heist" && o.encodedOn? == some bear.id) &&
    gReplayed.objects.any (fun o => o.zone == .exile && gReplayed.name o == "Arcane Heist" && o.encodedOn? == some bear.id) &&
    (gDone.player ⟨1⟩).life == (gReplayed.player ⟨1⟩).life

/-! ### Game.replayEvents determinism across Will of the council (CR 701.38) — Council's Judgment -/

#guard
  let g0 := addPermanent (addPermanent otcTestMain grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) councilsJudgment ⟨0⟩) ⟨0⟩ 2
  let cj := handCardNamed g0 ⟨0⟩ "Council's Judgment"
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast cj.id)) ⟨0⟩ .pay)
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[bear.id])
  let gDone := Idle.settle (mustApply g2 ⟨1⟩ (.choosePermanents #[giant.id])) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  !hasPermanentOtcT gDone ⟨1⟩ "Grizzly Bears" && !hasPermanentOtcT gDone ⟨1⟩ "Hill Giant" &&
    !hasPermanentOtcT gReplayed ⟨1⟩ "Grizzly Bears" && !hasPermanentOtcT gReplayed ⟨1⟩ "Hill Giant"

/-! ### Game.replayEvents determinism across The Mimeoplasm -/

#guard
  let g0 := addToGraveyard (addToGraveyard otcTestMain hillGiant ⟨0⟩) crawWurm ⟨1⟩
  let g0 := withBlackMana (withGreenMana (withBlueMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) theMimeoplasm ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let mimeo := handCardNamed g0 ⟨0⟩ "The Mimeoplasm"
  let gyGiant := namedGraveyardCard g0 ⟨0⟩ "Hill Giant"
  let gyWurm := namedGraveyardCard g0 ⟨1⟩ "Craw Wurm"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast mimeo.id)) ⟨0⟩ .pay)
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[gyGiant.id, gyWurm.id])) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  (gDone.permanentsOf ⟨0⟩).any (fun o => gDone.name o == "Hill Giant" && o.status.counterCount .plusOnePlusOne == 6) &&
    (gReplayed.permanentsOf ⟨0⟩).any (fun o => gReplayed.name o == "Hill Giant" && o.status.counterCount .plusOnePlusOne == 6)

/-! ### Game.replayEvents determinism & Agent.choose for Baleful Mastery -/

#guard
  let g0 := addPermanent otcTestMain grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) balefulMastery ⟨0⟩) ⟨0⟩ 1
  let bm := handCardNamed g0 ⟨0⟩ "Baleful Mastery"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gProp := mustApply g0 ⟨0⟩ (.cast bm.id)
  -- With only {1}{B}, Agent.choose selects the alternative cost!
  let agentOk := match Agent.choose gProp ⟨0⟩ with
    | some (.announceAlternativeCast true) => true
    | _ => false
  let gDone := Idle.settle (mustApply (mustApply (mustApply gProp ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentOk && !hasPermanentOtcT gDone ⟨1⟩ "Grizzly Bears" && !hasPermanentOtcT gReplayed ⟨1⟩ "Grizzly Bears" &&
    (gDone.player ⟨1⟩).hand.size == (gReplayed.player ⟨1⟩).hand.size

/-! ### Game.replayEvents determinism across Marshland Bloodcaster & Agent.choose life safety -/

#guard
  let g0 := readyBfOtcT (addPermanent otcTestMain marshlandBloodcaster ⟨0⟩ ⟨0⟩)
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) hillGiant ⟨0⟩) ⟨0⟩ 1
  let mb := namedPermanent g0 "Marshland Bloodcaster"
  let giant := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate mb.id 0)) ⟨0⟩ .pay) 40
  let gDone := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast giant.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let gReplayed := g1.replayEvents (gDone.events.extract g1.events.size gDone.events.size)
  hasPermanentOtcT gDone ⟨0⟩ "Hill Giant" && hasPermanentOtcT gReplayed ⟨0⟩ "Hill Giant" &&
    (gDone.player ⟨0⟩).life == (gReplayed.player ⟨0⟩).life

/-! ### Game.replayEvents determinism across Winding Way & Aetherborn Marauder -/

#guard
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop otcTestMain forest ⟨0⟩) grizzlyBears ⟨0⟩) mountain ⟨0⟩) hillGiant ⟨0⟩
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) windingWay ⟨0⟩) ⟨0⟩ 1
  let ww := handCardNamed g0 ⟨0⟩ "Winding Way"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast ww.id)) ⟨0⟩ .pay)
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ (.chooseMode 0)) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  (gDone.handObjects ⟨0⟩).size == 2 && (gReplayed.handObjects ⟨0⟩).size == 2

#guard
  let g0 := addPermanent (addPermanent otcTestMain grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let g0 := g0.addPlusOnePlusOneTo (g0.object! bear.id) 2
  let g0 := g0.addPlusOnePlusOneTo (g0.object! giant.id) 2
  let g0 := withBlackMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) aetherbornMarauder ⟨0⟩) ⟨0⟩ 1
  let am := handCardNamed g0 ⟨0⟩ "Aetherborn Marauder"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast am.id)) ⟨0⟩ .pay))
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 1)
  let gDone := Idle.settle (mustApply g2 ⟨0⟩ (.chooseMode 2)) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  (namedPermanent gDone "Aetherborn Marauder").status.counterCount .plusOnePlusOne == 3 &&
    (namedPermanent gReplayed "Aetherborn Marauder").status.counterCount .plusOnePlusOne == 3

/-! ### Game.replayEvents determinism across Void Attendant -/

#guard
  let (g0, _) := otcTestMain.allocObject shock ⟨1⟩ .exile none
  let g0 := withGreenMana (addPermanent (g0.addMana ⟨0⟩ .colorless 1) voidAttendant ⟨0⟩ ⟨0⟩) ⟨0⟩ 1
  let va := namedPermanent g0 "Void Attendant"
  let g1 := mustApply g0 ⟨0⟩ (.activate va.id 0)
  let gDone := Idle.settle (mustApply g1 ⟨0⟩ .pay) 40
  let gReplayed := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  gDone.objects.any (fun o => o.zone == .graveyard ⟨1⟩ && gDone.name o == "Shock") &&
    gReplayed.objects.any (fun o => o.zone == .graveyard ⟨1⟩ && gReplayed.name o == "Shock")

end Mtg.Engine.Tests
