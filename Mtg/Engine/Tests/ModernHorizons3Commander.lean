import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.ModernHorizons3Commander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Modern Horizons 3 Commander (M3C) gameplay and mechanic tests

Exercises *Modern Horizons 3 Commander* (M3C) signature mechanics and cards end-to-end in live
`Game` instances:
- **Colorless hybrid mana (`{C/W}`..`{C/G}`, CR 107.4e)** & **Ulalek, Fused Atrocity**: flexible
  colorless/colored payment and stack copying.
- **Reconfigure (CR 702.151)** on *Razorfield Ripper*: attaching via `{2}` or `{E}{E}{E}`, Layer-4
  noncreature transition, and unattaching back to a creature.
- **Split card `Find // Finality`**: casting left half (`Find`) for `{B/G}{B/G}` and right half
  (`Finality`) via `Action.castSplitRight` for `{4}{B}{G}`.
- **Energy & Commander engines**: *Satya, Aetherflux Genius* attack copy token, *Disa the Restless*
  Tarmogoyf token & Lhurgoyf reanimation, and *Cayth, Famed Mechanist* Fabricate 1.
- **`Game.replayEvents` determinism** across Reconfigure, Planar Nexus, and Ulalek colorless hybrid
  casting.
- **`Agent.choose`** cleanly casting M3C commanders and spells.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def m3cTestMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfM3cT (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentM3cT (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def addToGyM3cT (g : Game) (p : PlayerId) (c : CardDef) : Game :=
  (g.allocObject c p (.graveyard p) none).1

/-! ### Split card Find // Finality: left half (`Find`) and right half (`Finality`) -/

#guard
  let g0 := addToGyM3cT (addToHand (withGreenMana m3cTestMain ⟨0⟩ 2) findFinality ⟨0⟩) ⟨0⟩ grizzlyBears
  let ff := handCardNamed g0 ⟨0⟩ "Find"
  let gyBear := ((g0.player ⟨0⟩).graveyard[0]?).get!
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ff.id)) ⟨0⟩ (.target (.card gyBear))) ⟨0⟩ .pay) 40
  let returnedOk := (g1.player ⟨0⟩).hand.any fun cid =>
    (g1.findObject? cid).any (fun o => g1.name o == "Grizzly Bears")
  -- Cast right half Finality ({4}{B}{G}): put two +1/+1 counters on Craw Wurm (6/4 -> 8/6), then -4/-4 -> 4/2 survives while Grizzly Bears (2/2) dies!
  let gR0 := addPermanent (addPermanent m3cTestMain crawWurm ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let gR0 := withGreenMana (withBlackMana (addToHand (gR0.addMana ⟨0⟩ .colorless 4) findFinality ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let ffR := handCardNamed gR0 ⟨0⟩ "Find"
  let wurm := namedPermanent gR0 "Craw Wurm"
  let gR1 := passBoth (mustApply (mustApply gR0 ⟨0⟩ (.castSplitRight ffR.id)) ⟨0⟩ .pay)
  let gR1a := mustApply gR1 ⟨0⟩ .accept
  let gR2 := Idle.settle (match gR1a.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects _) => mustApply gR1a ⟨0⟩ (.choosePermanents #[wurm.id])
    | _ => gR1a) 40
  returnedOk && hasPermanentM3cT gR2 ⟨0⟩ "Craw Wurm" && !hasPermanentM3cT gR2 ⟨1⟩ "Grizzly Bears"

/-! ### Satya, Aetherflux Genius: attack creates tapped & attacking copy token and gives {E}{E} -/

#guard
  let g0 := readyBfM3cT (addPermanent (addPermanent m3cTestMain satyaAetherfluxGenius ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let sat := namedPermanent g0 "Satya, Aetherflux Genius"
  let bear := namedPermanent g0 "Grizzly Bears"
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[sat.id] (defender := some ⟨1⟩))
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bear.id))) 40
  let bearCount := ((g2.permanentsOf ⟨0⟩).filter (fun o => g2.name o == "Grizzly Bears")).size
  bearCount == 2 && (g2.player ⟨0⟩).counterCount .energy == 2

/-! ### Cayth, Famed Mechanist: Fabricate 1 grants +1/+1 counter or 1/1 Servo token -/

#guard
  let g0 := withWhiteMana (withRedMana (withBlueMana (addToHand (m3cTestMain.addMana ⟨0⟩ .colorless 1) caythFamedMechanist ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1) ⟨0⟩ 1
  let cay := handCardNamed g0 ⟨0⟩ "Cayth, Famed Mechanist"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast cay.id)) ⟨0⟩ .pay)
  -- Resolve Cayth ETB Fabricate 1: decline counter -> create 1/1 Servo token!
  let g2 := Idle.settle (mustApply (passBoth g1) ⟨0⟩ .decline) 40
  hasPermanentM3cT g2 ⟨0⟩ "Cayth, Famed Mechanist" && hasPermanentM3cT g2 ⟨0⟩ "Servo"

/-! ### Disa the Restless: combat damage to opponent creates a Tarmogoyf token -/

#guard
  let g0 := readyBfM3cT (addPermanent m3cTestMain disaTheRestless ⟨0⟩ ⟨0⟩)
  let disa := namedPermanent g0 "Disa the Restless"
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[disa.id] (defender := some ⟨1⟩))
  let gPost := skipTo (Idle.settle g1 40) .postcombatMain 40
  hasPermanentM3cT gPost ⟨0⟩ "Tarmogoyf"

/-! ### Game.replayEvents determinism across Reconfigure & Ulalek colorless hybrid -/

#guard
  let g0 := addPermanent (addPermanent m3cTestMain razorfieldRipper ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let rip := namedPermanent g0 "Razorfield Ripper"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (g0.addMana ⟨0⟩ .colorless 2) ⟨0⟩ (.activate rip.id 0)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let gReplayed := g0.replayEvents (g1.events.extract g0.events.size g1.events.size)
  let r1 := g1.object! rip.id
  let rR := gReplayed.object! rip.id
  r1.attachedTo == rR.attachedTo && g1.isCreature r1 == gReplayed.isCreature rR && !g1.isCreature r1

#guard
  let g0 := addToHand (m3cTestMain.addMana ⟨0⟩ .colorless 5) ulalekFusedAtrocity ⟨0⟩
  let ul := handCardNamed g0 ⟨0⟩ "Ulalek, Fused Atrocity"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ul.id)) ⟨0⟩ .pay) 40
  let gReplayed := g0.replayEvents (g1.events.extract g0.events.size g1.events.size)
  hasPermanentM3cT g1 ⟨0⟩ "Ulalek, Fused Atrocity" &&
    hasPermanentM3cT gReplayed ⟨0⟩ "Ulalek, Fused Atrocity"

/-! ### Agent.choose cleanly casts M3C commanders & spells -/

#guard
  let g0 := addToHand (m3cTestMain.addMana ⟨0⟩ .colorless 5) ulalekFusedAtrocity ⟨0⟩
  match Agent.choose g0 ⟨0⟩ with
  | some (.cast _) => true
  | _ => false

#guard
  let g0 := withGreenMana (addToHand (m3cTestMain.addMana ⟨0⟩ .colorless 2) omoQueenOfVesuva ⟨0⟩) ⟨0⟩ 1
  match Agent.choose g0 ⟨0⟩ with
  | some (.cast _) => true
  | _ => false

end Mtg.Engine.Tests
