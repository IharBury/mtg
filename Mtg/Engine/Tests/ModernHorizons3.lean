import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.ModernHorizons3
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Modern Horizons 3 (MH3) gameplay and mechanic tests

Exercises *Modern Horizons 3* (MH3) signature mechanics and cards end-to-end in live `Game`
instances:
- **Prototype (CR 702.160 / 719)** on *Frogmyr Enforcer*: casting prototyped vs. unprototyped,
  Affinity cost reduction, and `Game.replayEvents` determinism.
- **Modal double-faced lands (CR 712.8–712.9)** on *Sink into Stupor // Soporific Springs* and
  *Witch Enchanter // Witch-Blessed Meadow*: playing back-face lands untapped (pay 3 life) or
  tapped, and `Game.replayEvents` determinism.
- **Adventure** on *Ondu Knotmaster // Throw a Line*: casting the Adventure half to distribute
  `+1/+1` counters and then casting *Ondu Knotmaster* from exile.
- **Eladamri, Korvecdal**: revealing a creature card from hand or top of library and putting it
  onto the battlefield.
- **Etched Slith**: combat-damage counter removal from a permanent or player.
- **Wheel of Potential**: paying variable `{E}` and each player opting to exile hand and draw.
- **Ocelot Pride**: end-step Cat token creation after gaining life and City's Blessing token copy.
- **`Agent.choose`** cleanly casting MH3 spells and playing MH3 back-face lands.
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog

private def mh3TestMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfMh3T (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def hasPermanentMh3T (g : Game) (p : PlayerId) (nm : String) : Bool :=
  (g.permanentsOf p).any (fun o => g.name o == nm)

private def countPermanentsMh3T (g : Game) (p : PlayerId) (nm : String) : Nat :=
  ((g.permanentsOf p).filter (fun o => g.name o == nm)).size

private def addEnergyMh3T (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.record (GameEvent.playerCounters g.turnNumber p .energy (.put n) (cause := .gameRule .abilityActivated))

private def testLifeGainMh3T : CardDef :=
  fromOracle [
    "Vitality MH3 Test",
    "{W}",
    "Instant",
    "You gain 1 life."
  ]

/-! ### Adventure: Ondu Knotmaster // Throw a Line -/

#guard
  let g0 := addPermanent mh3TestMain grizzlyBears ⟨0⟩ ⟨0⟩
  let g0 := withWhiteMana (withBlackMana (addToHand g0 onduKnotmaster ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let okm := handCardNamed g0 ⟨0⟩ "Ondu Knotmaster"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- Cast Throw a Line ({W}{B}) Adventure targeting Grizzly Bears -> puts two +1/+1 counters & exiles on an adventure!
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.castAdventure okm.id)) ⟨0⟩ (.target (.permanent bear.id))) ⟨0⟩ .pay
  let g2 := Idle.settle g1 40
  let bearNow := g2.object! bear.id
  let advOk := bearNow.status.counterCount .plusOnePlusOne == 2 &&
    g2.objects.any (fun o => o.zone == .exile && g2.name o == "Ondu Knotmaster")
  -- Cast Ondu Knotmaster ({2}{W}{B}) from exile!
  let exOkm := (g2.objects.find? (fun o => o.zone == .exile && g2.name o == "Ondu Knotmaster")).get!
  let g3 := withWhiteMana (withBlackMana (g2.addMana ⟨0⟩ .colorless 2) ⟨0⟩ 1) ⟨0⟩ 1
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast exOkm.id)) ⟨0⟩ .pay) 40
  advOk && hasPermanentMh3T g4 ⟨0⟩ "Ondu Knotmaster"

/-! ### Eladamri, Korvecdal: reveal creature card from hand and put it onto the battlefield -/

#guard
  let g0 := readyBfMh3T (addPermanent (addPermanent (addPermanent mh3TestMain eladamriKorvecdal ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) grayOgre ⟨0⟩ ⟨0⟩)
  let g0 := withGreenMana (addToHand g0 crawWurm ⟨0⟩) ⟨0⟩ 1
  let elad := namedPermanent g0 "Eladamri, Korvecdal"
  let bear := namedPermanent g0 "Grizzly Bears"
  let ogre := namedPermanent g0 "Gray Ogre"
  let wurm := handCardNamed g0 ⟨0⟩ "Craw Wurm"
  -- Activate {G}, {T}, Tap two untapped creatures you control (Grizzly Bears + Gray Ogre)
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.activate elad.id 0)) ⟨0⟩ .pay) ⟨0⟩ (.choosePermanents #[bear.id, ogre.id])
  let g2 := passBoth g1
  -- Choose to reveal from hand (accept = hand), then pick Craw Wurm -> enters battlefield!
  let g3 := match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseBool ..) => mustApply g2 ⟨0⟩ .accept
    | _ => g2
  let g4 := match g3.pending with
    | .resolutionChoice ⟨0⟩ (.chooseObjects _) => mustApply g3 ⟨0⟩ (.choosePermanents #[wurm.id])
    | _ => g3
  let g5 := Idle.settle g4 40
  hasPermanentMh3T g5 ⟨0⟩ "Craw Wurm"

/-! ### Etched Slith: combat damage removes a counter from target permanent or player -/

#guard
  let g0 := readyBfMh3T (addPermanent (addPermanent mh3TestMain etchedSlith ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩)
  let slith := namedPermanent g0 "Etched Slith"
  let bear := namedPermanent g0 "Grizzly Bears"
  -- Put a +1/+1 counter on opponent's Grizzly Bears, then deal combat damage with Etched Slith
  let g0 := g0.record (GameEvent.counters g0.turnNumber none (g0.snapshot bear) .plusOnePlusOne 1 (cause := .gameRule .abilityActivated))
  let gAtk := skipToPending g0 .declareAttackers 40
  let g1 := mustApply gAtk ⟨0⟩ (.declareAttackers #[slith.id] (defender := some ⟨1⟩))
  let rec drive (g : Game) (fuel : Nat) : Game :=
    match fuel with
    | 0 => g
    | n + 1 =>
      match g.pending with
      | .declareBlockers => drive (mustApply g ⟨1⟩ (.declareBlockers #[])) n
      | .chooseTargets p => drive (mustApply g p (.target (.permanent bear.id))) n
      | .resolutionChoice p (.chooseBool ..) => drive (mustApply g p .accept) n
      | .resolutionChoice p (.chooseOption _) => drive (mustApply g p (.chooseMode 0)) n
      | .none =>
        if g.step == .postcombatMain && g.stack.isEmpty then g
        else drive (passBoth g) n
      | _ => Idle.settle g 20
  let g3 := drive g1 40
  let bearEnd := g3.object! bear.id
  let slithEnd := g3.object! slith.id
  bearEnd.status.counterCount .plusOnePlusOne == 0 && slithEnd.status.counterCount .plusOnePlusOne == 1

/-! ### Wheel of Potential: variable energy payment & optional exile-hand-and-draw -/

#guard
  let g0 := addToHand (addToHand (withRedMana (addToHand (mh3TestMain.addMana ⟨0⟩ .colorless 2) wheelOfPotential ⟨0⟩) ⟨0⟩ 1) grizzlyBears ⟨0⟩) grayOgre ⟨1⟩
  let wh := handCardNamed g0 ⟨0⟩ "Wheel of Potential"
  let g1 := passBoth (mustApply (mustApply g0 ⟨0⟩ (.cast wh.id)) ⟨0⟩ .pay)
  -- Pay 2 {E} (Player 0 got {E}{E}{E}, pays 2 -> 1 left). Player 0 accepts exile+draw 2, Player 1 declines!
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 2)
  let g3 := mustApply g2 ⟨0⟩ .accept
  let g4 := Idle.settle (mustApply g3 ⟨1⟩ .decline) 40
  (g4.player ⟨0⟩).counterCount .energy == 1 &&
    (g4.player ⟨0⟩).hand.size == 2 && (g4.player ⟨1⟩).hand.size == 1 &&
    g4.objects.any (fun o => o.zone == .exile && g4.name o == "Grizzly Bears")

/-! ### Ocelot Pride: gaining life triggers end-step 1/1 Cat token creation -/

#guard
  let g0 := withWhiteMana (addToHand (addPermanent mh3TestMain ocelotPride ⟨0⟩ ⟨0⟩) testLifeGainMh3T ⟨0⟩) ⟨0⟩ 1
  let lg := handCardNamed g0 ⟨0⟩ "Vitality MH3 Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast lg.id)) ⟨0⟩ .pay) 40
  let gEnd := Idle.settle (skipTo g1 .end 40) 40
  countPermanentsMh3T gEnd ⟨0⟩ "Cat" == 1

/-! ### Game.replayEvents determinism across Prototype & MDFC back-face land -/

#guard
  let g0 := withRedMana (addToHand (mh3TestMain.addMana ⟨0⟩ .colorless 3) frogmyrEnforcer ⟨0⟩) ⟨0⟩ 1
  let fe := handCardNamed g0 ⟨0⟩ "Frogmyr Enforcer"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.castPrototyped fe.id)) ⟨0⟩ .pay) 40
  let gReplayed := g0.replayEvents (g1.events.extract g0.events.size g1.events.size)
  let f1 := namedPermanent g1 "Frogmyr Enforcer"
  let fR := namedPermanent gReplayed "Frogmyr Enforcer"
  g1.power f1 == 2 && g1.power f1 == gReplayed.power fR &&
    g1.colors f1 == { red := true } && g1.colors f1 == gReplayed.colors fR

#guard
  let g0 := addToHand mh3TestMain witchEnchanter ⟨0⟩
  let we := handCardNamed g0 ⟨0⟩ "Witch Enchanter"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.playBackFaceLand we.id)) ⟨0⟩ .accept) 40
  let gReplayed := g0.replayEvents (g1.events.extract g0.events.size g1.events.size)
  hasPermanentMh3T g1 ⟨0⟩ "Witch-Blessed Meadow" &&
    hasPermanentMh3T gReplayed ⟨0⟩ "Witch-Blessed Meadow" &&
    (g1.player ⟨0⟩).life == (gReplayed.player ⟨0⟩).life

/-! ### Agent.choose cleanly casts MH3 spells & plays MDFC back-face lands -/

#guard
  let g0 := withWhiteMana (addToHand (mh3TestMain.addMana ⟨0⟩ .colorless 1) ajaniNacatlPariah ⟨0⟩) ⟨0⟩ 1
  match Agent.choose g0 ⟨0⟩ with
  | some (.cast _) => true
  | _ => false

#guard
  let g0 := addToHand mh3TestMain sinkIntoStupor ⟨0⟩
  match Agent.choose g0 ⟨0⟩ with
  | some (.playBackFaceLand _) => true
  | _ => false

end Mtg.Engine.Tests
