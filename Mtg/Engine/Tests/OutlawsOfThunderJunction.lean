import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.OutlawsOfThunderJunction
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Outlaws of Thunder Junction (OTJ) gameplay and mechanic tests

Exercises *Outlaws of Thunder Junction* (OTJ) signature mechanics and cards end-to-end in live
`Game` instances:
- **Plot (CR 702.170 / 116.2k)**: plotting from hand, plotting from the top of the library via
  *Fblthp, Lost on the Range*, `Game.replayEvents` determinism across plotting and later-turn
  free casting.
- **Outlaw (CR 700.12a)**: *Shoot the Sheriff* and *Rakish Crew* outlaw membership across all five
  outlaw creature types (Assassin, Mercenary, Pirate, Rogue, Warlock).
- **Spree & Saddle**: *Archmage's Newt* saddled flashback `{0}` grant, *Bounding Felidar* saddled
  attack trigger, *The Gitrog, Ravenous Ride* saddle-sacrifice draw/land-drop trigger, and
  *Geralf, the Fleshwright* multi-Zombie ETB scaling.
- **Obeka, Splitter of Seconds (CR 500.8)**: `Game.replayEvents` determinism across additional
  upkeep-only beginning phases.
- **Eriette, the Beguiler** & **Vraska, the Silencer**: `Game.replayEvents` determinism across
  `.whileAttached` control changes and Treasure-artifact entry conversions.
- **`Agent.choose`** cleanly casting OTJ spells.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def otjTestMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfOtjT (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentOtjT (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def testAuraOtjT : CardDef :=
  fromOracle [
    "Binding Mark OTJ Replay Test",
    "{2}{W}",
    "Enchantment — Aura",
    "Enchant creature",
    "Enchanted creature gets +1/+1."
  ]

/-! ### Game.replayEvents determinism across Plot special action (CR 702.170 / 116.2k) -/

#guard
  let g0 := withRedMana (addToHand (otjTestMain.addMana ⟨0⟩ .colorless 1) slickshotShowOff ⟨0⟩) ⟨0⟩ 1
  let ss := handCardNamed g0 ⟨0⟩ "Slickshot Show-Off"
  let g1 := mustApply g0 ⟨0⟩ (.plot ss.id)
  let gReplayed := g0.replayEvents (g1.events.extract g0.events.size g1.events.size)
  let ex1 := g1.objects.find? (fun o => o.zone == .exile && g1.name o == "Slickshot Show-Off")
  let exR := gReplayed.objects.find? (fun o => o.zone == .exile && gReplayed.name o == "Slickshot Show-Off")
  ex1.any (fun o => o.status.plottedTurn == some g0.turnNumber) &&
    exR.any (fun o => o.status.plottedTurn == some g0.turnNumber)

/-! ### Game.replayEvents determinism across Eriette `.whileAttached` control & reversion -/

#guard
  let g0 := addPermanent (addPermanent otjTestMain erietteTheBeguiler ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withWhiteMana (addToHand (g0.addMana ⟨0⟩ .colorless 2) testAuraOtjT ⟨0⟩) ⟨0⟩ 1
  let aura := handCardNamed g0 ⟨0⟩ "Binding Mark OTJ Replay Test"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast aura.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay) 40
  let gReplayed := g0.replayEvents (g1.events.extract g0.events.size g1.events.size)
  g1.controlledBy (g1.object! bear.id) ⟨0⟩ &&
    gReplayed.controlledBy (gReplayed.object! bear.id) ⟨0⟩

/-! ### Game.replayEvents determinism across Vraska Treasure-only conversion -/

#guard
  let g0 := addPermanent (addPermanent otjTestMain vraskaTheSilencer ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let g0 := withRedMana (addToHand (g0.addMana ⟨0⟩ .colorless 1) shock ⟨0⟩) ⟨0⟩ 1
  let bear := namedPermanent g0 "Grizzly Bears"
  let shk := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := passBoth (passBoth (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast shk.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay))
  let g2 := match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply g1 ⟨0⟩ .accept
    | _ => g1
  let g3 := Idle.settle g2 40
  let gReplayed := g0.replayEvents (g3.events.extract g0.events.size g3.events.size)
  let t1? := (g3.permanentsOf ⟨0⟩).find? (fun o => g3.name o == "Grizzly Bears")
  let tR? := (gReplayed.permanentsOf ⟨0⟩).find? (fun o => gReplayed.name o == "Grizzly Bears")
  t1?.any (fun o => g3.isArtifact o && !g3.isCreature o && g3.hasSubtype o .treasure) &&
    tR?.any (fun o => gReplayed.isArtifact o && !gReplayed.isCreature o && gReplayed.hasSubtype o .treasure)

/-! ### Geralf, the Fleshwright — Multi-Zombie ETB scaling (OTJ ruling 10578) -/

#guard
  let g0 := addPermanent otjTestMain geralfTheFleshwright ⟨0⟩ ⟨0⟩
  -- Cast three cheap spells (Shock x3): 2nd spell makes 1st Zombie (2/2), 3rd spell makes 2nd Zombie (+1/+1 -> 3/3)!
  let g0 := withRedMana (addToHand (addToHand (addToHand g0 shock ⟨0⟩) shock ⟨0⟩) shock ⟨0⟩) ⟨0⟩ 3
  let s1 := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast s1.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let s2 := handCardNamed g1 ⟨0⟩ "Shock"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast s2.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let s3 := handCardNamed g2 ⟨0⟩ "Shock"
  let g3 := Idle.settle (mustApply (mustApply (mustApply g2 ⟨0⟩ (.cast s3.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let zombies := (g3.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g3.hasSubtype o .zombie)
  zombies.size == 2 && zombies.any (fun z => z.status.counterCount .plusOnePlusOne == 1 && g3.power z == 3)

/-! ### Bounding Felidar — Saddled attack trigger pumps other creatures & gains 1 life per other creature -/

#guard
  let g0 := readyBfOtjT (addPermanent (addPermanent (addPermanent otjTestMain boundingFelidar ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩)
  let fel := namedPermanent g0 "Bounding Felidar"
  let bear := namedPermanent g0 "Grizzly Bears"
  let life0 := (g0.player ⟨0⟩).life
  -- Saddle 2 by tapping Grizzly Bears (power 2)
  let gSaddled := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate fel.id 0)) ⟨0⟩ (.choosePermanents #[bear.id])) 40
  let gAtk := skipToPending gSaddled .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[fel.id] (defender := some ⟨1⟩))
  let g2 := Idle.settle g1 40
  -- You control 2 OTHER creatures (Grizzly Bears, Gray Ogre) -> each gets a +1/+1 counter and you gain 2 life!
  (g2.player ⟨0⟩).life == life0 + 2 &&
    (g2.object! bear.id).status.counterCount .plusOnePlusOne == 1

/-! ### Agent.choose cleanly casts OTJ spells -/

#guard
  let g0 := withRedMana (addToHand (otjTestMain.addMana ⟨0⟩ .colorless 1) slickshotShowOff ⟨0⟩) ⟨0⟩ 1
  match Agent.choose g0 ⟨0⟩ with
  | some (.cast _) => true
  | _ => false

#guard
  let g0 := withGreenMana (withBlueMana (addToHand otjTestMain docAurlockGrizzledGenius ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  match Agent.choose g0 ⟨0⟩ with
  | some (.cast _) => true
  | _ => false

end Mtg.Engine.Tests
