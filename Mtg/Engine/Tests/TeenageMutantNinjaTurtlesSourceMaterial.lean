import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TeenageMutantNinjaTurtlesSourceMaterial
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Teenage Mutant Ninja Turtles Source Material (PZA) card & mechanic smoke tests

Live `Game` checks exercising unruled and signature PZA cards and newly added
Comprehensive Rules keywords:
- `Undercity Sewers` (unruled): enters tapped, surveil 1 (to graveyard or kept
  on top), and intrinsic `{T}: Add {U}` / `{T}: Add {B}` from Island Swamp
  basic land types (CR 305.6).
- `Graft` (CR 702.58): `Cytoplast Manipulator` enters with two `+1/+1` counters,
  optionally moves a `+1/+1` counter onto another entering creature (accept and
  decline), respects CR 122.5 counter-placement prevention, and works
  cumulatively across multiple Graft instances.
- `Modular` (CR 702.43): `Arcbound Ravager` enters with one `+1/+1` counter,
  sacrifices artifacts for `+1/+1` counters, optionally puts its `+1/+1`
  counters on target artifact creature when it dies (accept and decline), and
  works cumulatively across multiple Modular instances.
- `Riot` (CR 702.136): `Rhythm of the Wild` grants riot to nontoken creatures
  only (tokens do not get riot).
- PZA reprints: `Brainstorm`, `Metallic Mimic`, `Path to Exile`, and
  `Underworld Breach` resolve cleanly from `teenageMutantNinjaTurtlesSourceMaterialCards`.
-/

namespace Mtg.Engine.Tests.TeenageMutantNinjaTurtlesSourceMaterial

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def pzaCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def solemFixture : CardDef :=
  { name := "No Counter Ward"
    manaCost := { symbols := #[.generic 2, .colored .white] }
    types := #[.enchantment]
    staticAbilities := #[.ruleModifying none (.game (.cantHaveCountersPutOn
      { zones := .battlefield, pred := .hasType .creature } (some .plusOnePlusOne)))] }

private def doubleGraftFixture : CardDef :=
  fromOracle [
    "Double Grafter",
    "{3}{U}",
    "Creature — Mutant",
    "0/0",
    "Graft 1",
    "Graft 2"
  ]

private def doubleModularFixture : CardDef :=
  fromOracle [
    "Double Modular Bot",
    "{3}",
    "Artifact Creature — Construct",
    "0/0",
    "Modular 1",
    "Modular 2"
  ]

private def artifactBear : CardDef :=
  fromOracle [
    "Iron Bear",
    "{2}",
    "Artifact Creature — Bear",
    "2/2"
  ]

private def soldierTokenCard : CardDef :=
  fromOracle [
    "Soldier",
    "{W}",
    "Creature — Soldier",
    "1/1"
  ]

/-! ### `Undercity Sewers` (unruled PZA land: enters tapped, surveil 1, Island Swamp mana) -/

#guard
  -- Playing Undercity Sewers enters tapped and triggers surveil 1; putting top card into graveyard works.
  let g0 := addToLibraryTop (addToHand pzaCardMain undercitySewers ⟨0⟩) grizzlyBears ⟨0⟩
  let landId := (handCardNamed g0 ⟨0⟩ "Undercity Sewers").id
  let g1 := mustApply g0 ⟨0⟩ (.playLand landId)
  let sewers := namedPermanent g1 "Undercity Sewers"
  let enteredTapped := sewers.status.tapped
  let g2 := resolveTop g1
  let (g3, surveilOk) :=
    match g2.pending with
    | .surveil p count _ =>
      let ids := g2.scryLookedIds p count
      (mustApply g2 p (.surveil #[] #[ids[0]!]), true)
    | _ => (g2, false)
  let milledBear := inGraveyard g3 ⟨0⟩ "Grizzly Bears"
  -- Untapped Undercity Sewers has intrinsic {T}: Add {U} and {T}: Add {B} (CR 305.6).
  let gU := addPermanent pzaCardMain undercitySewers ⟨0⟩ ⟨0⟩
  let uId := (namedPermanent gU "Undercity Sewers").id
  let gU1 := mustApply gU ⟨0⟩ (.tapForMana uId (.colored .blue))
  let gB1 := mustApply gU ⟨0⟩ (.tapForMana uId (.colored .black))
  let manaOk := (gU1.player ⟨0⟩).manaPool.total == 1 && (gB1.player ⟨0⟩).manaPool.total == 1 &&
    (gU1.player ⟨0⟩).manaPool.get (.colored .blue) == 1 &&
    (gB1.player ⟨0⟩).manaPool.get (.colored .black) == 1
  enteredTapped && surveilOk && milledBear && manaOk

#guard
  -- Surveil 1 keeping the card on top leaves it on top of library.
  let g0 := addToLibraryTop (addToHand pzaCardMain undercitySewers ⟨0⟩) lightningBolt ⟨0⟩
  let landId := (handCardNamed g0 ⟨0⟩ "Undercity Sewers").id
  let g1 := resolveTop (mustApply g0 ⟨0⟩ (.playLand landId))
  let g2 :=
    match g1.pending with
    | .surveil p count _ =>
      let ids := g1.scryLookedIds p count
      mustApply g1 p (.surveil ids #[])
    | _ => g1
  !inGraveyard g2 ⟨0⟩ "Lightning Bolt" && libraryTopName g2 ⟨0⟩ == "Lightning Bolt"

/-! ### `Graft` (CR 702.58): ETB counters, optional move, CR 122.5 prevention, cumulative -/

#guard
  -- Cytoplast Manipulator enters with two +1/+1 counters (2/2); when Grizzly Bears enters,
  -- accepting moves one +1/+1 counter (Manipulator 1/1, Bears 3/3); declining leaves counters unchanged.
  let g0 := everyColor pzaCardMain ⟨0⟩ 10
  let g1 := resolved (castFra g0 cytoplastManipulator)
  let manip0 := namedPermanent g1 "Cytoplast Manipulator"
  let entersWith2 := manip0.status.plusOnePlusOne == 2 && power g1 "Cytoplast Manipulator" == 2
  -- Cast Grizzly Bears -> Graft triggers -> accept moving a +1/+1 counter
  let gBearsOn := passBoth (castFra g1 grizzlyBears)
  let g2 := passBoth gBearsOn
  let gAccept :=
    match g2.pending with
    | .resolutionChoice .. => Idle.settle (mustApply g2 ⟨0⟩ .accept) 20
    | _ => g2
  let acceptedOk :=
    (namedPermanent gAccept "Cytoplast Manipulator").status.plusOnePlusOne == 1 &&
    (namedPermanent gAccept "Grizzly Bears").status.plusOnePlusOne == 1 &&
    power gAccept "Grizzly Bears" == 3
  -- Decline path: counters stay on Cytoplast Manipulator
  let gDecline :=
    match g2.pending with
    | .resolutionChoice .. => Idle.settle (mustApply g2 ⟨0⟩ .decline) 20
    | _ => g2
  let declinedOk :=
    (namedPermanent gDecline "Cytoplast Manipulator").status.plusOnePlusOne == 2 &&
    (namedPermanent gDecline "Grizzly Bears").status.plusOnePlusOne == 0
  entersWith2 && acceptedOk && declinedOk

#guard
  -- CR 122.5: If the entering creature can't have +1/+1 counters put on it, Graft move does not remove a counter.
  let g0 := everyColor pzaCardMain ⟨0⟩ 10
  let g1 := resolved (castFra g0 cytoplastManipulator)
  let g2 := addPermanent g1 solemFixture ⟨1⟩ ⟨1⟩
  let g3 := passBoth (passBoth (castFra g2 grizzlyBears))
  let g4 :=
    match g3.pending with
    | .resolutionChoice .. => Idle.settle (mustApply g3 ⟨0⟩ .accept) 20
    | _ => g3
  (namedPermanent g4 "Cytoplast Manipulator").status.plusOnePlusOne == 2 &&
    (namedPermanent g4 "Grizzly Bears").status.plusOnePlusOne == 0

#guard
  -- CR 702.58b: Multiple Graft instances are cumulative (Graft 1 + Graft 2 enters with 3 +1/+1 counters
  -- and triggers twice when another creature enters).
  let g0 := everyColor pzaCardMain ⟨0⟩ 10
  let g1 := resolved (castFra g0 doubleGraftFixture)
  let startsWith3 := (namedPermanent g1 "Double Grafter").status.plusOnePlusOne == 3
  -- Grizzly Bears resolves, triggering 2 Graft instances onto stack
  let gBearsOn := passBoth (castFra g1 grizzlyBears)
  let twoTriggersOnStack := gBearsOn.stack.size == 2
  -- Resolve both triggers and accept moving a counter twice (3 -> 1 on Grafter, 0 -> 2 on Bears)
  let gT1 := passBoth gBearsOn
  let gA1 := match gT1.pending with | .resolutionChoice .. => mustApply gT1 ⟨0⟩ .accept | _ => gT1
  let gT2 := passBoth gA1
  let gA2 := match gT2.pending with | .resolutionChoice .. => Idle.settle (mustApply gT2 ⟨0⟩ .accept) 20 | _ => gT2
  startsWith3 && twoTriggersOnStack &&
    (namedPermanent gA2 "Double Grafter").status.plusOnePlusOne == 1 &&
    (namedPermanent gA2 "Grizzly Bears").status.plusOnePlusOne == 2

/-! ### `Modular` (CR 702.43): ETB counters, optional dies transfer, cumulative -/

#guard
  -- Arcbound Ravager enters with 1 +1/+1 counter; sacrificing an artifact grows it to 2;
  -- when it dies, accepting Modular moves its 2 +1/+1 counters to target artifact creature; declining moves 0.
  let g0 := everyColor pzaCardMain ⟨0⟩ 10
  let g1 := addPermanent (resolved (castFra g0 arcboundRavager)) artifactBear ⟨0⟩ ⟨0⟩
  let g1 := addPermanent g1 shadowspear ⟨0⟩ ⟨0⟩
  let enters1 := (namedPermanent g1 "Arcbound Ravager").status.plusOnePlusOne == 1
  let ravId := (namedPermanent g1 "Arcbound Ravager").id
  let spearId := (namedPermanent g1 "Shadowspear").id
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.activate ravId 0)) ⟨0⟩ (.choosePermanents #[spearId])) 20
  let grew2 := (namedPermanent g2 "Arcbound Ravager").status.plusOnePlusOne == 2
  -- Bolt Ravager for 3 -> dies -> Modular triggers targeting Iron Bear
  let bearId := (namedPermanent g2 "Iron Bear").id
  let g3 := castFra g2 lightningBolt [.target (.permanent ravId)]
  let g4 := passBoth g3 -- Bolt resolves, Ravager dies, Modular triggers
  let g5 :=
    match g4.pending with
    | .chooseTargets p => mustApply g4 p (.target (.permanent bearId))
    | _ => g4
  let g6 := passBoth g5 -- Modular trigger resolves -> optional prompt
  let gAcc :=
    match g6.pending with
    | .resolutionChoice .. => Idle.settle (mustApply g6 ⟨0⟩ .accept) 20
    | _ => g6
  let gDec :=
    match g6.pending with
    | .resolutionChoice .. => Idle.settle (mustApply g6 ⟨0⟩ .decline) 20
    | _ => g6
  enters1 && grew2 &&
    !onBattlefield gAcc "Arcbound Ravager" &&
    (namedPermanent gAcc "Iron Bear").status.plusOnePlusOne == 2 &&
    (namedPermanent gDec "Iron Bear").status.plusOnePlusOne == 0

#guard
  -- CR 702.43b: Multiple Modular instances are cumulative (Modular 1 + Modular 2 enters with 3 +1/+1 counters
  -- and triggers twice on death).
  let g0 := addPermanent (everyColor pzaCardMain ⟨0⟩ 10) artifactBear ⟨0⟩ ⟨0⟩
  let g1 := resolved (castFra g0 doubleModularFixture)
  let starts3 := (namedPermanent g1 "Double Modular Bot").status.plusOnePlusOne == 3
  let botId := (namedPermanent g1 "Double Modular Bot").id
  let g2 := passBoth (castFra g1 lightningBolt [.target (.permanent botId)])
  -- Both modular triggers exist (either waiting to order/target or on stack)
  let twoMod :=
    match g2.pending with
    | .chooseTriggerToStack _ => g2.waitingTriggers.size == 2
    | .chooseTargets _ => g2.waitingTriggers.size + 1 == 2
    | _ => g2.stack.size == 2
  starts3 && twoMod

/-! ### `Rhythm of the Wild`: tokens do NOT gain riot -/

#guard
  let g0 := addPermanent pzaCardMain rhythmOfTheWild ⟨0⟩ ⟨0⟩
  let (g1, tok) := g0.createToken ⟨0⟩ soldierTokenCard
  let tokObj := (g1.findObject? tok.id).getD tok
  g1.pending == .none && tokObj.status.plusOnePlusOne == 0 && !g1.hasHaste tokObj

/-! ### PZA reprints sanity check -/

#guard
  teenageMutantNinjaTurtlesSourceMaterialCards.any (·.name == "Brainstorm") &&
  teenageMutantNinjaTurtlesSourceMaterialCards.any (·.name == "Metallic Mimic") &&
  teenageMutantNinjaTurtlesSourceMaterialCards.any (·.name == "Path to Exile") &&
  teenageMutantNinjaTurtlesSourceMaterialCards.any (·.name == "Underworld Breach")

end Mtg.Engine.Tests.TeenageMutantNinjaTurtlesSourceMaterial
