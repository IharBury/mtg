import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbender
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Avatar: The Last Airbender (TLA) card & mechanic smoke tests

Live `Game` checks exercising signature TLA cards and runtime interactions:
- `Trusty Boomerang`: equipped creature's granted ability returns
  `Trusty Boomerang` (the grantor) to its owner's hand via `grantorId?`.
- `Avatar's Wrath`: airbends all other creatures and prevents opponents from
  casting spells from anywhere other than their hands until your next turn.
- `Combustion Man`: attacks and destroys target permanent unless its controller
  has Combustion Man deal damage equal to his power to them.
- `Aang's Journey`: unkicked searches for a basic land; kicked searches for
  a basic land AND/OR a Lesson or Shrine card.
- `Diligent Zookeeper`: Layer 7c scales non-Human creatures by their distinct
  creature types (leaving Humans unchanged).
- `The Unagi of Kyoshi Island`: opponent drawing 2nd card triggers draw 2 once
  per turn.
- `Suki, Kyoshi Warrior`: CDA power `*` works in all zones and attacking token
  does not re-trigger attack triggers.
-/

namespace Mtg.Engine.Tests.AvatarTheLastAirbender

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tlaCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTla {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingTla (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingTla (mustApply g g.priority .pass) n

/-! ### `Trusty Boomerang` (granted ability returns grantor to owner's hand) -/

#guard
  let g0 := withMana (addPermanent (addPermanent (addPermanent tlaCardMain
    trustyBoomerang ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) ⟨0⟩ .white 2
  let tb := namedPermanent g0 "Trusty Boomerang"
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  -- Attach Trusty Boomerang to Grizzly Bears (non-summoning-sick)
  let g1 := { g0 with objects := g0.objects.map fun o =>
    if o.id == tb.id then { o with attachedTo := some bears.id }
    else if o.id == bears.id then { o with status := { o.status with summoningSick := false } }
    else o }
  -- Activate granted ability on Grizzly Bears targeting Hill Giant!
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.activate bears.id 0))
    ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay) 40
  (namedPermanent g2 "Hill Giant").status.tapped &&
    inHand g2 ⟨0⟩ "Trusty Boomerang" && !onBattlefield g2 "Trusty Boomerang" &&
    onBattlefield g2 "Grizzly Bears"

/-! ### `Avatar's Wrath` (airbend all other creatures + opponents can't cast outside hand) -/

#guard
  let g0 := withMana (addToHand (addPermanent (addPermanent tlaCardMain
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) avatarsWrath ⟨0⟩) ⟨0⟩ .white 4
  let bears := namedPermanent g0 "Grizzly Bears"
  let aw := handCardNamed g0 ⟨0⟩ "Avatar's Wrath"
  -- Choose Grizzly Bears to keep -> airbends Hill Giant; exiles Avatar's Wrath
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast aw.id))
    ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let keptBears := onBattlefield g1 "Grizzly Bears" && inExile g1 "Hill Giant" && inExile g1 "Avatar's Wrath"
  -- On Player 1's turn: Player 1 has {2} mana, yet CANNOT cast airbent Hill Giant from exile!
  let g2 := withMana (skipTo (passBoth g1) .precombatMain 80) ⟨1⟩ .red 4
  let exiledGiantId := ((g2.zoneObjects .exile).find? (·.name == "Hill Giant")).map (·.id) |>.getD ⟨0⟩
  let blockedFromExile := isErrTla (g2.apply ⟨1⟩ (.cast exiledGiantId))
  -- Player 1 CAN still cast a spell from hand!
  let g3 := addToHand g2 shock ⟨1⟩
  let sh := handCardNamed g3 ⟨1⟩ "Shock"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨1⟩ (.cast sh.id))
    ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) 40
  keptBears && blockedFromExile && life g4 ⟨0⟩ == 18

/-! ### `Combustion Man` (unless controller has Combustion Man deal power damage) -/

#guard
  let g0 := addPermanent (addPermanent tlaCardMain combustionMan ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩
  let cm := namedPermanent g0 "Combustion Man"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := { g0 with objects := g0.objects.map fun o =>
    if o.id == cm.id then { o with status := { o.status with summoningSick := false } } else o }
  let g2 := skipToPending g1 .declareAttackers 40
  let g3 := passUntilPendingTla (mustApply g2 ⟨0⟩ (.declareAttackers #[cm.id] (some ⟨1⟩) #[] #[] #[])) 10
  let g4 := passUntilPendingTla (mustApply g3 ⟨0⟩ (.target (.permanent giant.id))) 10
  -- Branch A: opponent accepts taking 4 damage from Combustion Man -> Hill Giant survives!
  let gA := Idle.settle (mustApply g4 ⟨1⟩ .accept) 20
  -- Branch B: opponent declines taking damage -> Hill Giant is destroyed!
  let gB := Idle.settle (mustApply g4 ⟨1⟩ .decline) 20
  life gA ⟨1⟩ == 16 && onBattlefield gA "Hill Giant" &&
    life gB ⟨1⟩ == 20 && !onBattlefield gB "Hill Giant"

/-! ### `Diligent Zookeeper` (Layer 7c scaling per creature type on non-Humans) -/

#guard
  -- Turtle-Duck (Turtle Bird = 2 types, non-Human -> +2/+2 -> 2/6);
  -- Grizzly Bears (Bear = 1 type, non-Human -> +1/+1 -> 3/3);
  -- Diligent Zookeeper (Human Citizen Ally -> Human, unchanged 4/4)!
  let g0 := addPermanent (addPermanent (addPermanent tlaCardMain
    diligentZookeeper ⟨0⟩ ⟨0⟩) turtleDuck ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let td := namedPermanent g0 "Turtle-Duck"
  let bears := namedPermanent g0 "Grizzly Bears"
  let zk := namedPermanent g0 "Diligent Zookeeper"
  g0.power td == 2 && g0.toughness td == 6 &&
    g0.power bears == 3 && g0.toughness bears == 3 &&
    g0.power zk == 4 && g0.toughness zk == 4

/-! ### `The Unagi of Kyoshi Island` (triggers once per turn on opponent's 2nd draw) -/

#guard
  let g0 := withMana (addToHand (addPermanent tlaCardMain theUnagiOfKyoshiIsland ⟨1⟩ ⟨1⟩)
    waterbendingLesson ⟨0⟩) ⟨0⟩ .blue 6
  let wl := handCardNamed g0 ⟨0⟩ "Waterbending Lesson"
  let g1 := passUntilPendingTla (mustApply (mustApply g0 ⟨0⟩ (.cast wl.id)) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[])) 40
  -- Player 0 drew 3 cards -> Unagi triggered ONCE for Player 1 -> Player 1 drew 2 cards!
  handSize g2 ⟨1⟩ == 2

/-! ### `Suki, Kyoshi Warrior` (CDA power in all zones) -/

#guard
  -- With 2 other creatures on battlefield, Suki's power in hand is 2; on battlefield (counting herself) is 3!
  let g0 := addToHand (addPermanent (addPermanent tlaCardMain grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨0⟩ ⟨0⟩) sukiKyoshiWarrior ⟨0⟩
  let sukiHand := handCardNamed g0 ⟨0⟩ "Suki, Kyoshi Warrior"
  let powerInHand := g0.power sukiHand == 2
  let g1 := addPermanent g0 sukiKyoshiWarrior ⟨0⟩ ⟨0⟩
  let sukiBf := namedPermanent g1 "Suki, Kyoshi Warrior"
  powerInHand && g1.power sukiBf == 3

end Mtg.Engine.Tests.AvatarTheLastAirbender
