import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.OmenpathsBonusSheet
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Omenpaths Bonus Sheet (OMB) card smoke tests

Live `Game` checks exercising cards in *Omenpaths Bonus Sheet* (OMB), with
focused coverage of all nine unruled official Gatherer OMB cards:
- **`Counterspell`**: counters a spell on the stack and moves it to its
  owner's graveyard.
- **`Goblin Bombardment`**: sacrifices a creature at zero mana to deal 1
  damage to any target.
- **`Hunter's Insight`**: draws cards equal to the combat damage dealt by
  the targeted creature to a player this turn.
- **`Infernal Grasp`**: destroys target creature and causes its controller
  to lose 2 life.
- **`Shock`**: deals 2 damage to any target.
- **`Terminate`**: destroys target creature and prevents regeneration.
- **`Unexpected Windfall`**: requires discarding a card as an additional
  cost, draws two cards, and creates two Treasure tokens.
- **`Arachnogenesis`** & **`Traumatize`**: Spider token creation with
  non-Spider combat damage prevention, and milling half of target player's
  library rounded down.
- **`Ponder`**: looks at the top three cards, optionally shuffles, and draws
  a card.
-/

namespace Mtg.Engine.Tests.OmenpathsBonusSheet

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def ombCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyCreaturesOmbCard (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def passUntilPendingOmbCard (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingOmbCard (mustApply g g.priority .pass) n

/-! ### `Counterspell` & `Shock` -/

#guard
  let g0 := withRedMana (withBlueMana
    (addToHand (addToHand ombCardMain shock ⟨0⟩) counterspell ⟨1⟩) ⟨1⟩ 2) ⟨0⟩ 1
  let sh0 := handCardNamed g0 ⟨0⟩ "Shock"
  let g1 := mustApply (proposeTargeted g0 ⟨0⟩ sh0.id (.player ⟨1⟩)) ⟨0⟩ .pay
  let shStackId := g1.stack.back!.objectId
  let g1 := mustApply g1 ⟨0⟩ .pass
  let cs := handCardNamed g1 ⟨1⟩ "Counterspell"
  let g2 := Idle.settle (mustApply (proposeTargeted g1 ⟨1⟩ cs.id (.card shStackId)) ⟨1⟩ .pay) 40
  let counteredOk := (g2.player ⟨1⟩).life == 20 && inGraveyard g2 ⟨0⟩ "Shock"
  -- Uncountered Shock deals 2 damage
  let gS0 := withRedMana (addToHand ombCardMain shock ⟨0⟩) ⟨0⟩ 1
  let shS := handCardNamed gS0 ⟨0⟩ "Shock"
  let gS1 := Idle.settle (mustApply (proposeTargeted gS0 ⟨0⟩ shS.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  counteredOk && (gS1.player ⟨1⟩).life == 18

/-! ### `Goblin Bombardment` -/

#guard
  let g0 := addPermanent (addPermanent ombCardMain goblinBombardment ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gb := namedPermanent g0 "Goblin Bombardment"
  let bear := namedPermanent g0 "Grizzly Bears"
  let g1 := mustApply g0 ⟨0⟩ (.activate gb.id 0)
  let g2 := mustApply g1 ⟨0⟩ (.target (.player ⟨1⟩))
  let g3 := Idle.settle (match g2.pending with
    | .resolutionChoice p _ => mustApply g2 p (.sacrifice bear.id)
    | _ => g2) 40
  !onBattlefield g3 "Grizzly Bears" && inGraveyard g3 ⟨0⟩ "Grizzly Bears" &&
    (g3.player ⟨1⟩).life == 19

/-! ### `Hunter's Insight` -/

#guard
  let g0 := readyCreaturesOmbCard (addPermanent
    (withGreenMana (addToHand ombCardMain huntersInsight ⟨0⟩) ⟨0⟩ 3)
    hillGiant ⟨0⟩ ⟨0⟩)
  let g0 := (List.range 6).foldl (fun acc _ => addToLibraryTop acc forest ⟨0⟩) g0
  let giant := namedPermanent g0 "Hill Giant"
  let hi := handCardNamed g0 ⟨0⟩ "Hunter's Insight"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ hi.id (.permanent giant.id)) ⟨0⟩ .pay) 40
  let g2 := skipToPending g1 .declareAttackers 40
  let g3 := passBoth (mustApply g2 ⟨0⟩ (.declareAttackers #[giant.id]))
  let g4 := Idle.settle (passBoth (mustApply g3 ⟨1⟩ (.declareBlockers #[]))) 60
  (g4.player ⟨1⟩).life == 17 && (g4.player ⟨0⟩).hand.size == 3

/-! ### `Infernal Grasp` & `Terminate` (can't be regenerated) -/

#guard
  -- Infernal Grasp destroys target creature and costs caster 2 life
  let g0 := addPermanent (withBlackMana (addToHand ombCardMain infernalGrasp ⟨0⟩) ⟨0⟩ 2)
    grizzlyBears ⟨1⟩ ⟨1⟩
  let bear := namedPermanent g0 "Grizzly Bears"
  let ig := handCardNamed g0 ⟨0⟩ "Infernal Grasp"
  let g1 := Idle.settle (mustApply (proposeTargeted g0 ⟨0⟩ ig.id (.permanent bear.id)) ⟨0⟩ .pay) 40
  let igOk := !onBattlefield g1 "Grizzly Bears" && (g1.player ⟨0⟩).life == 18
  -- Terminate destroys Skithiryx even through an active regeneration shield
  let gT0 := addPermanent (withBlackMana (withRedMana (withBlackMana
    (addToHand ombCardMain terminate ⟨0⟩) ⟨1⟩ 2) ⟨0⟩ 1) ⟨0⟩ 1)
    skithiryxTheBlightDragon ⟨1⟩ ⟨1⟩
  let skith := namedPermanent gT0 "Skithiryx, the Blight Dragon"
  let gT1 := mustApply gT0 ⟨0⟩ .pass
  let gT2 := Idle.settle (mustApply (mustApply gT1 ⟨1⟩ (.activate skith.id 1)) ⟨1⟩ .pay) 40
  let term := handCardNamed gT2 ⟨0⟩ "Terminate"
  let gT3 := Idle.settle (mustApply (proposeTargeted gT2 ⟨0⟩ term.id (.permanent skith.id)) ⟨0⟩ .pay) 40
  igOk && !onBattlefield gT3 "Skithiryx, the Blight Dragon" &&
    inGraveyard gT3 ⟨1⟩ "Skithiryx, the Blight Dragon"

/-! ### `Unexpected Windfall` -/

#guard
  let g0 := (List.range 4).foldl (fun acc _ => addToLibraryTop acc mountain ⟨0⟩)
    (withRedMana (addToHand (addToHand ombCardMain unexpectedWindfall ⟨0⟩) forest ⟨0⟩) ⟨0⟩ 4)
  let uw := handCardNamed g0 ⟨0⟩ "Unexpected Windfall"
  let forCard := handCardNamed g0 ⟨0⟩ "Forest"
  let g1 := mustApply (mustApply g0 ⟨0⟩ (.cast uw.id)) ⟨0⟩ .pay
  let g1 := Idle.settle (match g1.pending with
    | .resolutionChoice p _ => mustApply g1 p (.discard forCard.id)
    | _ => g1) 40
  let treasures := ((g1.permanentsOf ⟨0⟩).filter (fun o => g1.hasSubtype o .treasure)).size
  inGraveyard g1 ⟨0⟩ "Forest" && (g1.player ⟨0⟩).hand.size == 2 && treasures == 2

/-! ### `Arachnogenesis` & `Traumatize` -/

#guard
  -- Arachnogenesis creates Spider tokens equal to attackers and prevents non-Spider combat damage
  let g0 := addPermanent ombCardMain hillGiant ⟨1⟩ ⟨1⟩
  let gOpp := skipTo g0 .beginningOfCombat 120
  let gOpp := if gOpp.activePlayer == ⟨0⟩ then skipTo (passBoth gOpp) .beginningOfCombat 120 else gOpp
  let g1 := passBoth gOpp
  let giant := namedPermanent g1 "Hill Giant"
  let g2 := mustApply (withGreenMana (addToHand (mustApply g1 ⟨1⟩ (.declareAttackers #[giant.id]))
    arachnogenesis ⟨0⟩) ⟨0⟩ 3) ⟨1⟩ .pass
  let arach := handCardNamed g2 ⟨0⟩ "Arachnogenesis"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast arach.id)) ⟨0⟩ .pay) 40
  let spiders := ((g3.permanentsOf ⟨0⟩).filter (fun o => o.printed.isToken && g3.hasSubtype o .spider)).size
  let g4 := Idle.settle (passBoth (mustApply (passBoth g3) ⟨0⟩ (.declareBlockers #[]))) 40
  let arachOk := spiders == 1 && (g4.player ⟨0⟩).life == 20
  -- Traumatize mills half of opponent's library rounded down
  let gTr0 := withBlueMana (addToHand ombCardMain traumatize ⟨0⟩) ⟨0⟩ 5
  let libBefore := (gTr0.player ⟨1⟩).library.size
  let tr := handCardNamed gTr0 ⟨0⟩ "Traumatize"
  let gTr1 := Idle.settle (mustApply (proposeTargeted gTr0 ⟨0⟩ tr.id (.player ⟨1⟩)) ⟨0⟩ .pay) 40
  arachOk && (gTr1.player ⟨1⟩).library.size == libBefore - (libBefore / 2)

/-! ### `Ponder` -/

#guard
  let g0 := withBlueMana (addToHand ombCardMain ponder ⟨0⟩) ⟨0⟩ 1
  let pond := handCardNamed g0 ⟨0⟩ "Ponder"
  let g1 := passUntilPendingOmbCard (mustApply (mustApply g0 ⟨0⟩ (.cast pond.id)) ⟨0⟩ .pay) 40
  let g2 := match g1.pending with
    | .resolutionChoice p (.orderObjects ids ..) =>
      passUntilPendingOmbCard (mustApply g1 p (.choosePermanents ids)) 40
    | _ => g1
  let g3 := match g2.pending with
    | .resolutionChoice p (.chooseBool ..) =>
      Idle.settle (mustApply g2 p .accept) 40
    | _ => g2
  (g3.player ⟨0⟩).hand.size == 1 && inGraveyard g3 ⟨0⟩ "Ponder"

end Mtg.Engine.Tests.OmenpathsBonusSheet
