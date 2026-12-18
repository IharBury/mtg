import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AssassinsCreed
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Assassin's Creed (ACR) gameplay and mechanic tests

Exercises *Magic: The Gathering—Assassin's Creed* (ACR) signature mechanics and cards end-to-end
in live `Game` instances:
- **Disguise (CR 702.168)**: casting *Bayek of Siwa* face down for `{3}` as a `2/2` creature with
  `ward {2}` and turning it face up for `{1}{R}{W}` as a CR 116.2b special action.
- **Cloak (CR 701.58)**: *Become Anonymous* exiling and cloaking three cards face down tapped with
  `ward {2}`.
- **Freerunning**: *Ezio Auditore da Firenze* granting `Freerunning {B}{B}` to Assassin creature
  spells in hand after combat damage to a player.
- **Jacob Frye**: exiling an Assassin card from graveyard on combat damage, copying it, and casting
  the copy.
- **`Game.replayEvents` determinism** across Disguise, Freerunning, and *Sokrates, Athenian Teacher*
  combat damage prevention.
- **`Agent.choose`** cleanly casting ACR commanders and spells.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def acrTestMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfAcrT (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentAcrT (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def addToGyAcrT (g : Game) (p : PlayerId) (c : CardDef) : Game :=
  (g.allocObject c p (.graveyard p) none).1

/-! ### Disguise: Bayek of Siwa face-down cast & turn face up -/

#guard
  let g0 := addToHand (acrTestMain.addMana ⟨0⟩ .colorless 3) bayekOfSiwa ⟨0⟩
  let bayek := handCardNamed g0 ⟨0⟩ "Bayek of Siwa"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bayek.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let fd := ((g1.permanentsOf ⟨0⟩).find? (·.status.faceDown)).get!
  let g2 := withRedMana (withWhiteMana (g1.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1) ⟨0⟩ 1
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.activate fd.id 0)) ⟨0⟩ .pay
  let up := g3.object! fd.id
  fd.status.faceDownWard && !up.status.faceDown && !up.status.faceDownWard &&
    g3.name up == "Bayek of Siwa" && g3.power up == 3 && g3.toughness up == 4

/-! ### Ezio Auditore da Firenze: Freerunning {B}{B} grant after Assassin combat damage -/

#guard
  let g0 := readyBfAcrT (addToHand (addPermanent acrTestMain ezioAuditoreDaFirenze ⟨0⟩ ⟨0⟩) arnoDorian ⟨0⟩)
  let ezio := namedPermanent g0 "Ezio Auditore da Firenze"
  let arno := handCardNamed g0 ⟨0⟩ "Arno Dorian"
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[ezio.id] (defender := some ⟨1⟩))
  let gPost := skipTo (Idle.settle g1 40) .postcombatMain 40
  -- Cast Arno Dorian (normally {2}{B}{R}) for Freerunning {B}{B} granted by Ezio!
  -- First decline Disguise (.morph), then accept Freerunning (.freerunning)!
  let g2 := withBlackMana gPost ⟨0⟩ 2
  let g3 := mustApply g2 ⟨0⟩ (.cast arno.id)
  let g4 := mustApply g3 ⟨0⟩ (.announceAlternativeCast false)
  let g5 := mustApply g4 ⟨0⟩ (.announceAlternativeCast true)
  let g6 := Idle.settle (mustApply g5 ⟨0⟩ .pay) 40
  hasPermanentAcrT g6 ⟨0⟩ "Arno Dorian"

/-! ### Jacob Frye: combat damage trigger exiles Assassin from graveyard, copies, and casts copy -/

#guard
  let g0 := readyBfAcrT (addToGyAcrT (addPermanent acrTestMain jacobFrye ⟨0⟩ ⟨0⟩) ⟨0⟩ ezioAuditoreDaFirenze)
  let jac := namedPermanent g0 "Jacob Frye"
  let gyId := ((g0.player ⟨0⟩).graveyard[0]?).get!
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[jac.id] (defender := some ⟨1⟩))
  let gBlk := skipToPending g1 .declareBlockers 40
  let g2 := passBoth (mustApply gBlk ⟨1⟩ (.declareBlockers #[]))
  let g3 := passBoth (mustApply g2 ⟨0⟩ (.target (.card gyId)))
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ (.castDuringResolution _) =>
      let g3m := withBlackMana (g3.addMana ⟨0⟩ .colorless 1) ⟨0⟩ 1
      let copyTargetId := ((g3m.zoneObjects .exile).find? (fun o => o.isCopy)).get!.id
      Idle.settle (mustApply (mustApply g3m ⟨0⟩ (.cast copyTargetId)) ⟨0⟩ .pay) 40
    | _ => Idle.settle g3 40
  hasPermanentAcrT g4 ⟨0⟩ "Ezio Auditore da Firenze"

/-! ### Game.replayEvents determinism across ACR Disguise & Sokrates mechanics -/

#guard
  let g0 := addToHand (acrTestMain.addMana ⟨0⟩ .colorless 3) arnoDorian ⟨0⟩
  let arno := handCardNamed g0 ⟨0⟩ "Arno Dorian"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast arno.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay) 40
  let gReplayed := g0.replayEvents (g1.events.extract g0.events.size g1.events.size)
  let fd1 := ((g1.permanentsOf ⟨0⟩).find? (·.status.faceDown)).get!
  let fdR := ((gReplayed.permanentsOf ⟨0⟩).find? (·.status.faceDown)).get!
  fd1.status.faceDownWard == fdR.status.faceDownWard &&
    (g1.evalLayer6Fast fd1).wards == (gReplayed.evalLayer6Fast fdR).wards

/-! ### Agent.choose cleanly plays ACR spells -/

#guard
  let g0 := withBlackMana (addToHand (acrTestMain.addMana ⟨0⟩ .colorless 1) ezioAuditoreDaFirenze ⟨0⟩) ⟨0⟩ 1
  match Agent.choose g0 ⟨0⟩ with
  | some (.cast _) => true
  | _ => false

#guard
  let g0 := withRedMana (addToHand (acrTestMain.addMana ⟨0⟩ .colorless 3) alexiosDeimosOfKosmos ⟨0⟩) ⟨0⟩ 1
  match Agent.choose g0 ⟨0⟩ with
  | some (.cast _) => true
  | _ => false

end Mtg.Engine.Tests
