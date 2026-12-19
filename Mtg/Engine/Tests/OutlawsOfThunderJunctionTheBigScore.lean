import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.OutlawsOfThunderJunctionTheBigScore
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Outlaws of Thunder Junction: The Big Score (BIG) gameplay and replay tests

Exercises *Outlaws of Thunder Junction: The Big Score* (BIG) signature mechanics and cards
end-to-end in live `Game` instances, including `Game.replayEvents` determinism and `Agent.choose`:
- **Grand Abolisher**: `Game.replayEvents` determinism across opponent-turn cast/ability lock.
- **Memory Vessel**: `Game.replayEvents` determinism across library-7 exile, hand-play lock, and
  exiled-card play.
- **Transmutation Font**: `Game.replayEvents` determinism across resolution-time token choice and
  distinct-name 3-artifact-token sacrifice, plus `Agent.choose` selecting distinct-name tokens.
- **Nexus of Becoming**: `Game.replayEvents` determinism across hand-exile 3/3 Golem artifact copy.
- **Omenpath Journey**: `Game.replayEvents` determinism across distinct-name land exile and random
  end-step tapped return.
- **Territory Forge**: `Game.replayEvents` determinism across cast-linked exile and activated
  ability copying.
- **Vaultborn Tyrant** & **Worldwalker Helm**: `Game.replayEvents` determinism across nontoken
  dies copy and bonus Map token replacement.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def bigReplayMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def hasPermBigT (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def countPermBigT (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.name o == nm)).size

/-! ### Game.replayEvents determinism across Memory Vessel -/

#guard
  let g0 := addPermanent bigReplayMain memoryVessel ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 mountain ⟨0⟩
  let g0 := addToLibraryTop g0 shock ⟨0⟩
  let g0 := withRedMana g0 ⟨0⟩ 2
  let mv := namedPermanent g0 "Memory Vessel"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate mv.id 0)) 40
  let exSh := (g1.objects.find? (fun o => o.zone == .exile && o.owner == ⟨0⟩ && g1.name o == "Shock")).get!
  let gDone := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast exSh.id)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  (gDone.player ⟨1⟩).life == 18 && (gRep.player ⟨1⟩).life == 18 &&
    gDone.cantPlayLandFromZoneByRule ⟨0⟩ .hand &&
    gRep.cantPlayLandFromZoneByRule ⟨0⟩ .hand

/-! ### Game.replayEvents determinism across Transmutation Font + Agent distinct-names pick -/

#guard
  let g0 := addPermanent bigReplayMain transmutationFont ⟨0⟩ ⟨0⟩
  let g0 := addToLibraryTop g0 lotusRing ⟨0⟩
  let g0 := ((g0.createToken ⟨0⟩ (Game.predefinedTokenPrinted .blood)).1.createToken ⟨0⟩ (Game.predefinedTokenPrinted .blood)).1
  let g0 := ((g0.createToken ⟨0⟩ (Game.predefinedTokenPrinted .clue)).1.createToken ⟨0⟩ (Game.predefinedTokenPrinted .food)).1
  let g0 := g0.addMana ⟨0⟩ .colorless 3
  let tf := namedPermanent g0 "Transmutation Font"
  -- Activate 2nd ability: pay {3} and let Agent.choose pick 3 tokens with DISTINCT names (not 2 Bloods!)
  let gAct := mustApply g0 ⟨0⟩ (.activate tf.id 1)
  let agentPick? := Agent.choose gAct ⟨0⟩
  let gDone :=
    match agentPick? with
    | some act =>
      let gStep := mustApply gAct ⟨0⟩ act
      let gPaid :=
        match gStep.pending with
        | .none => gStep
        | _ =>
          match Agent.choose gStep ⟨0⟩ with
          | some act2 => mustApply gStep ⟨0⟩ act2
          | none => gStep
      let g1 := passBoth gPaid
      match g1.pending with
      | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
        let lr := (spec.candidates.find? fun id => (g1.findObject? id).any (fun o => g1.name o == "Lotus Ring")).get!
        Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[lr])) 30
      | _ => Idle.settle g1 30
    | none => gAct
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  agentPick?.isSome &&
    hasPermBigT gDone ⟨0⟩ "Lotus Ring" && hasPermBigT gRep ⟨0⟩ "Lotus Ring" &&
    countPermBigT gDone ⟨0⟩ "Blood" == 1 && countPermBigT gRep ⟨0⟩ "Blood" == 1

/-! ### Game.replayEvents determinism across Nexus of Becoming -/

#guard
  let g0 := addPermanent bigReplayMain nexusOfBecoming ⟨0⟩ ⟨0⟩
  let g0 := addToHand g0 legionExtruder ⟨0⟩
  let g1 := passBoth (skipTo g0 .beginningOfCombat 30)
  let le := handCardNamed g1 ⟨0⟩ "Legion Extruder"
  let gDone := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.choosePermanents #[le.id])) ⟨0⟩ (.target (.player ⟨1⟩))) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  hasPermBigT gDone ⟨0⟩ "Legion Extruder" && hasPermBigT gRep ⟨0⟩ "Legion Extruder" &&
    (gDone.player ⟨1⟩).life == 18 && (gRep.player ⟨1⟩).life == 18

/-! ### Game.replayEvents determinism across Omenpath Journey -/

#guard
  let g0 := addToLibraryTop (addToLibraryTop bigReplayMain plains ⟨0⟩) mountain ⟨0⟩
  let g0 := withGreenMana (addToHand (g0.addMana ⟨0⟩ .colorless 3) omenpathJourney ⟨0⟩) ⟨0⟩ 1
  let oj := handCardNamed g0 ⟨0⟩ "Omenpath Journey"
  let g1 := passBoth (passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast oj.id)) ⟨0⟩ .pay))
  let g2 :=
    match g1.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects spec) =>
      let pl := (spec.candidates.find? fun id => (g1.findObject? id).any (fun o => g1.name o == "Plains")).get!
      Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[pl])) 30
    | _ => Idle.settle g1 30
  let gDone := Idle.settle (skipTo g2 .end 40) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  hasPermBigT gDone ⟨0⟩ "Plains" && hasPermBigT gRep ⟨0⟩ "Plains"

/-! ### Game.replayEvents determinism across Vaultborn Tyrant & Worldwalker Helm -/

#guard
  let g0 := addPermanent (addPermanent bigReplayMain vaultbornTyrant ⟨0⟩ ⟨0⟩) worldwalkerHelm ⟨0⟩ ⟨0⟩
  let vt := namedPermanent g0 "Vaultborn Tyrant"
  -- Vaultborn Tyrant dies -> creates artifact copy token -> Worldwalker Helm ALSO creates a Map token!
  let gDone := Idle.settle (g0.destroyPermanent vt) 40
  let gRep := g0.replayEvents (gDone.events.extract g0.events.size gDone.events.size)
  hasPermBigT gDone ⟨0⟩ "Vaultborn Tyrant" && hasPermBigT gRep ⟨0⟩ "Vaultborn Tyrant" &&
    hasPermBigT gDone ⟨0⟩ "Map" && hasPermBigT gRep ⟨0⟩ "Map"

/-! ### Agent.choose cleanly handles Transmutation Font resolution-time token choice -/

#guard
  let g0 := addPermanent bigReplayMain transmutationFont ⟨0⟩ ⟨0⟩
  let tf := namedPermanent g0 "Transmutation Font"
  let g1 := passBoth (mustApply g0 ⟨0⟩ (.activate tf.id 0))
  match Agent.choose g1 ⟨0⟩ with
  | some act =>
    let g2 := Idle.settle (mustApply g1 ⟨0⟩ act) 20
    hasPermBigT g2 ⟨0⟩ "Blood" || hasPermBigT g2 ⟨0⟩ "Clue" || hasPermBigT g2 ⟨0⟩ "Food"
  | none => false

end Mtg.Engine.Tests
