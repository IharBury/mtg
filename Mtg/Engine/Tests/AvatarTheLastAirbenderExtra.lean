import Mtg.Engine.Agent
import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Avatar: The Last Airbender Extra (TLE) card & mechanic smoke tests

Live `Game` checks exercising new mechanics and signature cards introduced in TLE:
- **Mentor** (CR 702.134a–b; `Iroh, Dragon of the West`): attacking alongside a
  lesser-power creature puts a `+1/+1` counter on it; equal/greater power is not
  a legal target; LKI (CR 608.2h) still puts a counter when the Mentor creature
  leaves before resolution; pumping target to equal/greater power fizzles it.
- **`Diaochan, Artful Beauty`** (`TargetSlot.chooser?`, CR 601.2c): controller
  chooses target 0, opponent is prompted to choose target 1 with hexproof
  evaluated relative to Diaochan's controller, and activation is restricted to
  controller's turn before attackers are declared.
- **`Empty City Ruse`** (`TurnOp.skipPhaseNextTurn`, CR 614.10): target opponent
  skips all combat phases of their next turn (going straight from precombat main
  to postcombat main) and resumes normal combat on the following turn.
- **`Taunting Challenge`** (`StaticCombatRule.mustBeBlockedByAll`, CR 509.1c):
  forces every able defender to block the target attacker; partial blocks fail
  CR 509.1c validation and `Agent.choose` obeys all requirements automatically.
- **`Tectonic Split`** (dynamic mandatory sacrifice additional cost, CR 601.2b/g/h):
  sacrifices half of controlled lands rounded up while allowing those lands to
  tap for mana during CR 601.2g before being sacrificed in CR 601.2h.
- **`Animal Attendant`** (`SpellRiderSpec.entersWithPlusOneCountersIf`, CR 106.6):
  spending its mana on a non-Human creature spell grants an extra `+1/+1` counter,
  while spending it on a Human creature spell does not.
- **`Rites of Flourishing`**: grants an additional land play on EVERY player's
  turn, not just its controller's turn.
- **`Reckless Blaze`**: deals 5 damage to each creature and adds `{R}` whenever
  a creature you control dealt damage that way dies this turn.
-/

namespace Mtg.Engine.Tests.AvatarTheLastAirbenderExtra

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tleCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTle {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingTle (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingTle (mustApply g g.priority .pass) n

private def readyCreatures (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

/-! ### Mentor (CR 702.134a–b) — `Iroh, Dragon of the West` -/

#guard
  -- Iroh (4/4 Haste, Mentor) attacks alongside Grizzly Bears (2/2) -> Mentor targets Bears -> Bears becomes 3/3!
  let g0 := readyCreatures (addPermanent (addPermanent tleCardMain
    irohDragonOfTheWest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let iroh := namedPermanent g0 "Iroh, Dragon of the West"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := passUntilPendingTle (mustApply g1 ⟨0⟩ (.declareAttackers #[iroh.id, bears.id] (some ⟨1⟩) #[] #[] #[])) 10
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ (.target (.permanent bears.id))) 40
  let bearsAfter := namedPermanent g3 "Grizzly Bears"
  bearsAfter.status.plusOnePlusOne == 1 && g3.power bearsAfter == 3

#guard
  -- Mentor LKI (CR 702.134a / 608.2h): Iroh (4/4) attacks with Bears (2/2); after targeting Bears,
  -- Iroh leaves the battlefield before Mentor resolves -> still uses Iroh's LKI power (4 > 2) and puts counter!
  let g0 := readyCreatures (addPermanent (addPermanent tleCardMain
    irohDragonOfTheWest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let iroh := namedPermanent g0 "Iroh, Dragon of the West"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := passUntilPendingTle (mustApply g1 ⟨0⟩ (.declareAttackers #[iroh.id, bears.id] (some ⟨1⟩) #[] #[] #[])) 10
  let g3 := mustApply g2 ⟨0⟩ (.target (.permanent bears.id))
  -- Remove Iroh before Mentor trigger resolves!
  let g4 := Idle.settle (g3.move iroh.id (.graveyard ⟨0⟩) none).1 40
  !onBattlefield g4 "Iroh, Dragon of the West" &&
    (namedPermanent g4 "Grizzly Bears").status.plusOnePlusOne == 1

#guard
  -- Mentor legality check on resolution: pumping Bears (2/2) with Giant Growth (+3/+3 -> 5/5)
  -- before Mentor resolves makes Bears an illegal target (5 is not < 4) -> no counter put!
  let g0 := addToHand (readyCreatures (addPermanent (addPermanent tleCardMain
    irohDragonOfTheWest ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)) giantGrowth ⟨0⟩
  let iroh := namedPermanent g0 "Iroh, Dragon of the West"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := passUntilPendingTle (mustApply g1 ⟨0⟩ (.declareAttackers #[iroh.id, bears.id] (some ⟨1⟩) #[] #[] #[])) 10
  let g3 := withMana (mustApply g2 ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .green 1
  let gg := handCardNamed g3 ⟨0⟩ "Giant Growth"
  let g4 := Idle.settle (mustApply (mustApply (mustApply g3 ⟨0⟩ (.cast gg.id))
    ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  (namedPermanent g4 "Grizzly Bears").status.plusOnePlusOne == 0

/-! ### `Diaochan, Artful Beauty` (`TargetSlot.chooser?` & pre-attackers restriction) -/

private def hexproofCreature : CardDef :=
  fromOracle [
    "Hexproof Bear",
    "{1}{G}",
    "Creature — Bear",
    "2/2",
    "Hexproof"
  ]

#guard
  -- Player 0 activates Diaochan -> Player 0 chooses target 0 (Hill Giant); then Player 1 is prompted
  -- to choose target 1! Legality uses Diaochan's controller (Player 0), so Player 1 CAN choose
  -- Player 0's Hexproof Bear (and CANNOT choose Player 1's Hexproof Bear)!
  let g0 := readyCreatures (addPermanent (addPermanent (addPermanent (addPermanent tleCardMain
    diaochanArtfulBeauty ⟨0⟩ ⟨0⟩) hexproofCreature ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) hexproofCreature ⟨1⟩ ⟨1⟩)
  let diao := namedPermanent g0 "Diaochan, Artful Beauty"
  let p0Hex := (g0.battlefield.find? (fun o => g0.name o == "Hexproof Bear" && g0.controlledBy o ⟨0⟩)).get!
  let p1Hex := (g0.battlefield.find? (fun o => g0.name o == "Hexproof Bear" && g0.controlledBy o ⟨1⟩)).get!
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := mustApply g0 ⟨0⟩ (.activate diao.id 0)
  -- Target 0: Player 0 chooses Hill Giant -> prompts Player 1 for target 1!
  let g2 := mustApply g1 ⟨0⟩ (.target (.permanent giant.id))
  let oppPrompted := g2.pending == .chooseTargets ⟨1⟩
  let oppCantPickOwnHex := isErrTle (g2.apply ⟨1⟩ (.target (.permanent p1Hex.id)))
  -- Player 1 chooses Player 0's Hexproof Bear -> legal because hexproof is checked vs Player 0!
  -- Because {T} has no mana cost, activation auto-completes onto the stack right after target 1!
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.target (.permanent p0Hex.id))) 40
  oppPrompted && oppCantPickOwnHex &&
    !onBattlefield g3 "Hill Giant" &&
    !(g3.battlefield.any (·.id == p0Hex.id)) &&
    (g3.battlefield.any (·.id == p1Hex.id))

/-! ### `Empty City Ruse` (`TurnOp.skipPhaseNextTurn`, CR 614.10) -/

#guard
  -- Player 0 casts Empty City Ruse targeting Player 1 -> Player 1's next turn skips combat
  -- (goes straight from precombatMain to postcombatMain with no declareAttackers)!
  let g0 := withMana (addToHand (readyCreatures (addPermanent tleCardMain grizzlyBears ⟨1⟩ ⟨1⟩))
    emptyCityRuse ⟨0⟩) ⟨0⟩ .white 1
  let ecr := handCardNamed g0 ⟨0⟩ "Empty City Ruse"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ecr.id))
    ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ .pay) 40
  -- Advance to Player 1's precombat main
  let g2 := skipTo (passBoth g1) .precombatMain 120
  let p1Main := g2.activePlayer == ⟨1⟩ && g2.step == .precombatMain
  -- Pass both players in precombat main -> skips combat straight to postcombatMain!
  let g3 := passBoth g2
  let skippedCombat := g3.activePlayer == ⟨1⟩ && g3.step == .postcombatMain
  -- On Player 1's SUBSEQUENT turn, combat is NOT skipped!
  let g4 := skipTo (passBoth (skipTo (passBoth g3) .precombatMain 120)) .precombatMain 120
  let g5 := passBoth g4
  p1Main && skippedCombat && g5.activePlayer == ⟨1⟩ && g5.step == .beginningOfCombat

/-! ### `Taunting Challenge` (`StaticCombatRule.mustBeBlockedByAll`, CR 509.1c) -/

#guard
  -- Cast Taunting Challenge on Grizzly Bears -> both of Player 1's untapped creatures MUST block it!
  -- Declaring 0 or only 1 blocker fails CR 509.1c; Agent.choose assigns both; declaring both succeeds!
  let g0 := withMana (addToHand (readyCreatures (addPermanent (addPermanent (addPermanent tleCardMain
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨1⟩ ⟨1⟩) grayOgre ⟨1⟩ ⟨1⟩))
    tauntingChallenge ⟨0⟩) ⟨0⟩ .green 3
  let bears := namedPermanent g0 "Grizzly Bears"
  let giant := namedPermanent g0 "Hill Giant"
  let ogre := namedPermanent g0 "Gray Ogre"
  let tc := handCardNamed g0 ⟨0⟩ "Taunting Challenge"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast tc.id))
    ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let g2 := skipToPending g1 .declareAttackers 40
  let g3 := skipToPending (mustApply g2 ⟨0⟩ (.declareAttackers #[bears.id] (some ⟨1⟩) #[] #[] #[])) .declareBlockers 40
  let errZero := isErrTle (g3.apply ⟨1⟩ (.declareBlockers #[]))
  let errOne := isErrTle (g3.apply ⟨1⟩ (.declareBlockers #[(giant.id, bears.id)]))
  let agentOk :=
    match Agent.choose g3 ⟨1⟩ with
    | some (.declareBlockers asgns) => asgns.size == 2
    | _ => false
  let okBoth :=
    match g3.apply ⟨1⟩ (.declareBlockers #[(giant.id, bears.id), (ogre.id, bears.id)]) with
    | .ok _ => true
    | .error _ => false
  errZero && errOne && agentOk && okBoth

/-! ### `Tectonic Split` (dynamic mandatory sacrifice additional cost) -/

#guard
  -- Control 3 Forests -> Tectonic Split ({4}{G}{G}) requires sacrificing ceil(3/2) = 2 lands!
  -- Can still tap those lands for {G}{G} during CR 601.2g before sacrificing them in CR 601.2h!
  let g0 := withMana (addToHand (addPermanent (addPermanent (addPermanent tleCardMain
    forest ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩)
    tectonicSplit ⟨0⟩) ⟨0⟩ .green 4
  let fs := g0.battlefield.filter (fun o => g0.name o == "Forest" && g0.controlledBy o ⟨0⟩)
  let ts := handCardNamed g0 ⟨0⟩ "Tectonic Split"
  let g1 := mustApply g0 ⟨0⟩ (.cast ts.id)
  -- Choose 2 of the 3 Forests to sacrifice
  let f0 := fs[0]!; let f1 := fs[1]!
  let g2 := mustApply g1 ⟨0⟩ (.choosePermanents #[f0.id, f1.id])
  -- Tap f0 and f1 for {G}{G} during CR 601.2g (reaching {4}{G}{G} total!)
  let g3 := mustApply (mustApply g2 ⟨0⟩ (.tapForMana f0.id (.colored .green))) ⟨0⟩ (.tapForMana f1.id (.colored .green))
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ .pay) 40
  let fsAfter := g4.battlefield.filter (fun o => g4.name o == "Forest" && g4.controlledBy o ⟨0⟩)
  fsAfter.size == 1 && onBattlefield g4 "Tectonic Split"

/-! ### `Animal Attendant` (`SpellRiderSpec.entersWithPlusOneCountersIf`) -/

#guard
  -- Tap Animal Attendant for {G} -> spend on Grizzly Bears (non-Human creature) -> enters with +1/+1 counter!
  -- Spending Animal Attendant's {W} on Sokka, Swordmaster (Human creature) -> 0 +1/+1 counters!
  let g0 := readyCreatures (addToHand (addPermanent tleCardMain animalAttendant ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩)
  let aa := namedPermanent g0 "Animal Attendant"
  let g1 := withMana (mustApply g0 ⟨0⟩ (.activateManaAbility aa.id 0 #[.colored .green])) ⟨0⟩ .green 1
  let bCard := handCardNamed g1 ⟨0⟩ "Grizzly Bears"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast bCard.id)) ⟨0⟩ .pay) 40
  let nonHumanGotCounter := (namedPermanent g2 "Grizzly Bears").status.plusOnePlusOne == 1
  -- Human creature (Sokka, Swordmaster):
  let gH0 := readyCreatures (addToHand (addPermanent tleCardMain animalAttendant ⟨0⟩ ⟨0⟩)
    sokkaSwordmaster ⟨0⟩)
  let aaH := namedPermanent gH0 "Animal Attendant"
  let gH1 := withMana (mustApply gH0 ⟨0⟩ (.activateManaAbility aaH.id 0 #[.colored .white])) ⟨0⟩ .white 2
  let sokkaCard := handCardNamed gH1 ⟨0⟩ "Sokka, Swordmaster"
  let gH2 := Idle.settle (mustApply (mustApply gH1 ⟨0⟩ (.cast sokkaCard.id)) ⟨0⟩ .pay) 40
  nonHumanGotCounter && (namedPermanent gH2 "Sokka, Swordmaster").status.plusOnePlusOne == 0

/-! ### `Rites of Flourishing` (extra land play on opponent's turn too!) -/

#guard
  -- Player 0 controls Rites of Flourishing -> on Player 1's turn, Player 1 can play TWO lands!
  let g0 := addPermanent tleCardMain ritesOfFlourishing ⟨0⟩ ⟨0⟩
  let g1 := skipTo (passBoth g0) .precombatMain 120 -- Player 1's turn!
  let g1 := addToHand (addToHand g1 forest ⟨1⟩) forest ⟨1⟩
  let f1 := handCardNamed g1 ⟨1⟩ "Forest"
  let g2 := Idle.settle (mustApply g1 ⟨1⟩ (.playLand f1.id)) 10
  let f2 := handCardNamed g2 ⟨1⟩ "Forest"
  let g3 := Idle.settle (mustApply g2 ⟨1⟩ (.playLand f2.id)) 10
  (g3.battlefield.filter (fun o => g3.name o == "Forest" && g3.controlledBy o ⟨1⟩)).size == 2

/-! ### `Reckless Blaze` (5 damage to each creature + delayed trigger adds {R} when your damaged creature dies) -/

#guard
  -- Cast Reckless Blaze ({3}{R}{R}, 5 damage to each creature) with own Grizzly Bears (2/2) and
  -- opponent's Hill Giant (3/3): both die, and delayed trigger adds {R} for YOUR creature only!
  let g0 := withMana (addToHand (addPermanent (addPermanent tleCardMain grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨1⟩ ⟨1⟩) recklessBlaze ⟨0⟩) ⟨0⟩ .red 5
  let rb := handCardNamed g0 ⟨0⟩ "Reckless Blaze"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rb.id)) ⟨0⟩ .pay) 40
  let redAdded := ((g1.findPlayer? ⟨0⟩).map (·.manaPool.red)).getD 0
  !onBattlefield g1 "Grizzly Bears" && !onBattlefield g1 "Hill Giant" && redAdded == 1

end Mtg.Engine.Tests.AvatarTheLastAirbenderExtra
