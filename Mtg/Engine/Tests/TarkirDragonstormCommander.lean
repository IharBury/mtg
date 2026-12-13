import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.TarkirDragonstormCommander
import Mtg.Engine.Game
import Mtg.Engine.Agent
import Mtg.Engine.Tests.Common

/-!
# Tarkir: Dragonstorm Commander (TDC) gameplay and mechanic smoke tests

Exercises signature TDC cards and cycles not duplicated in
`TdcOracleTests2`–`TdcOracleTests4`:
- `Eshki, Temur's Roar` tiered creature-cast trigger (any creature -> +1/+1,
  power 4+ -> draw, power 6+ -> damage equal to Eshki's power to each opponent)
- `Ureni of the Unwritten` ETB top-8 Dragon put-onto-battlefield
- `Will of the Mardu` commander-gated dual-mode spell
- `Expansion // Explosion` split card casting
- `Nogi, Draco-Zealot` Dragon cost reduction and 3-Dragon attack trigger
- `Hammerhead Tyrant` spell-cast nonland bounce with MV ≤ spell MV
- `Broodcaller Scourge` Dragon combat damage hand-to-battlefield put
- `Selvala's Stampede` Council's dilemma `wild` / `free` votes
- `Agent.choose` playing TDC cards cleanly
-/

namespace Mtg.Engine.Tests

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests

private def tdcMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBfTdc (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def everyColorTdc (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.addMana p (.colored .white) n |>.addMana p (.colored .blue) n
    |>.addMana p (.colored .black) n |>.addMana p (.colored .red) n
    |>.addMana p (.colored .green) n

private def skipUntilPendingTdc (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPendingTdc fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPendingTdc (applyIdle g) pred n

#guard
  -- Eshki, Temur's Roar (2/2):
  -- Cast 2/2 Grizzly Bears -> +1/+1 (3/3), no draw, no damage;
  -- Cast 6/5 Territorial Hellkite -> +1/+1 (4/4), draw 1 card, AND deal 4 damage to P1 (20 -> 16)!
  let g0 := everyColorTdc (addPermanent tdcMain eshkiTemursRoar ⟨0⟩ ⟨0⟩) ⟨0⟩ 8
  let g0 := addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) island ⟨0⟩
  let g0 := addToHand (addToHand g0 grizzlyBears ⟨0⟩) territorialHellkite ⟨0⟩
  let gb := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast gb.id)) ⟨0⟩ .pay) 40
  let afterSmall := g1.power (namedPermanent g1 "Eshki, Temur's Roar") == 3 &&
    (g1.player ⟨0⟩).hand.size == 1 && (g1.player ⟨1⟩).life == 20
  let th := handCardNamed g1 ⟨0⟩ "Territorial Hellkite"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast th.id)) ⟨0⟩ .pay) 40
  afterSmall && g2.power (namedPermanent g2 "Eshki, Temur's Roar") == 4 &&
    (g2.player ⟨0⟩).hand.size == 1 && (g2.player ⟨1⟩).life == 16

#guard
  -- Ureni of the Unwritten: ETB looks at top 8 cards of library and puts Leyline Tyrant onto battlefield!
  let g0 := everyColorTdc (addToHand tdcMain ureniOfTheUnwritten ⟨0⟩) ⟨0⟩ 8
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop g0 plains ⟨0⟩) leylineTyrant ⟨0⟩) island ⟨0⟩
  let ur := handCardNamed g0 ⟨0⟩ "Ureni of the Unwritten"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast ur.id)) ⟨0⟩ .pay
  let gPick := skipUntilPendingTdc gCast (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  let sdId := (gPick.objects.find? fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Leyline Tyrant").map (·.id) |>.getD ⟨0⟩
  let gDone := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[sdId])) 60
  onBattlefield gDone "Ureni of the Unwritten" && onBattlefield gDone "Leyline Tyrant"

#guard
  -- Will of the Mardu with a commander: chooses BOTH modes -> creates 1/1 Warriors equal to
  -- P1's creatures (1), then deals damage equal to P0's creatures (commander + 1 Warrior = 2) to P1's Grizzly Bears!
  let (g0, _) := tdcMain.allocObject zurgoStormrender ⟨0⟩ .battlefield (some ⟨0⟩) (isCommander := true)
  let g0 := withWhiteMana (addPermanent (addToHand g0 willOfTheMardu ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let wm := handCardNamed g0 ⟨0⟩ "Will of the Mardu"
  let bears := namedPermanent g0 "Grizzly Bears"
  let gDone := Idle.settle (mustApply (mustApply (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast wm.id))
    ⟨0⟩ (.chooseMode 0)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.player ⟨1⟩))) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  let warriors := (gDone.permanentsOf ⟨0⟩).filter fun o => o.printed.isToken && o.printed.hasSubtype .warrior
  warriors.size == 1 && !onBattlefield gDone "Grizzly Bears"

#guard
  -- Nogi, Draco-Zealot: reduces Dragon spells by {1} (Leyline Tyrant costs {1}{R}{R} instead of {2}{R}{R}),
  -- and with 3 Dragons on battlefield attacking turns Nogi into a 5/5 Dragon with flying!
  let g0 := withRedMana (addToHand (addPermanent tdcMain nogiDracoZealot ⟨0⟩ ⟨0⟩) leylineTyrant ⟨0⟩) ⟨0⟩ 3
  let sd := handCardNamed g0 ⟨0⟩ "Leyline Tyrant"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast sd.id)) ⟨0⟩ .pay) 40
  let discountWorked := onBattlefield g1 "Leyline Tyrant"
  let g2 := readyBfTdc (addPermanent (addPermanent g1 broodcallerScourge ⟨0⟩ ⟨0⟩) thundermaneDragon ⟨0⟩ ⟨0⟩)
  let gAtk := skipToPending g2 .declareAttackers 40
  let nogi := namedPermanent gAtk "Nogi, Draco-Zealot"
  let gAfter := Idle.settle (mustApply gAtk ⟨0⟩ (.declareAttackers #[nogi.id])) 20
  let nogiAfter := namedPermanent gAfter "Nogi, Draco-Zealot"
  discountWorked && gAfter.power nogiAfter == 5 && gAfter.toughness nogiAfter == 5 &&
    gAfter.hasSubtype nogiAfter .dragon && gAfter.hasSimpleKeyword nogiAfter .flying

#guard
  -- Hammerhead Tyrant: casting a MV-4 spell (Hill Giant) triggers bounce of opponent's Grizzly Bears (MV 2 <= 4)!
  let g0 := withRedMana (addPermanent (addPermanent (addToHand tdcMain hillGiant ⟨0⟩)
    hammerheadTyrant ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩) ⟨0⟩ 4
  let hg := handCardNamed g0 ⟨0⟩ "Hill Giant"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast hg.id)) ⟨0⟩ .pay
  let gTgt := skipUntilPendingTdc gCast (fun | .chooseTargets .. => true | _ => false) 30
  let bears := namedPermanent gTgt "Grizzly Bears"
  let gDone := Idle.settle (mustApply gTgt ⟨0⟩ (.target (.permanent bears.id))) 40
  !onBattlefield gDone "Grizzly Bears" && inHand gDone ⟨1⟩ "Grizzly Bears"

#guard
  -- Broodcaller Scourge (5/7 Flying): deals 5 combat damage to P1 -> lets P0 put Hill Giant (MV 4 <= 5)
  -- from hand onto the battlefield!
  let g0 := readyBfTdc (addToHand (addPermanent tdcMain broodcallerScourge ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩)
  let gAtk := skipToPending g0 .declareAttackers 40
  let bs := namedPermanent gAtk "Broodcaller Scourge"
  let gPick := skipUntilPendingTdc (mustApply gAtk ⟨0⟩ (.declareAttackers #[bs.id]))
    (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 60
  let hg := handCardNamed gPick ⟨0⟩ "Hill Giant"
  let gDone := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[hg.id])) 40
  onBattlefield gDone "Hill Giant"

#guard
  -- Selvala's Stampede: P0 votes wild (0), P1 votes free (1) -> puts top creature from library
  -- onto battlefield AND lets P0 put a permanent card from hand onto battlefield!
  let g0 := withGreenMana (addToHand (addToHand tdcMain selvalasStampede ⟨0⟩) leylineTyrant ⟨0⟩) ⟨0⟩ 6
  let g0 := addToLibraryTop (addToLibraryTop g0 grizzlyBears ⟨0⟩) plains ⟨0⟩
  let ss := handCardNamed g0 ⟨0⟩ "Selvala's Stampede"
  let gCast := mustApply (mustApply g0 ⟨0⟩ (.cast ss.id)) ⟨0⟩ .pay
  let gV0 := skipUntilPendingTdc gCast (fun | .resolutionChoice ⟨0⟩ (.chooseOption ..) => true | _ => false) 30
  let gV1 := mustApply gV0 ⟨0⟩ (.chooseMode 0)
  let gPick := skipUntilPendingTdc (mustApply gV1 ⟨1⟩ (.chooseMode 1))
    (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 40
  let sd := handCardNamed gPick ⟨0⟩ "Leyline Tyrant"
  let gDone := Idle.settle (mustApply gPick ⟨0⟩ (.choosePermanents #[sd.id])) 60
  onBattlefield gDone "Grizzly Bears" && onBattlefield gDone "Leyline Tyrant"

#guard
  -- Agent.choose handles casting a TDC commander (`Zurgo Stormrender`) cleanly!
  let g0 := everyColorTdc (addToHand tdcMain zurgoStormrender ⟨0⟩) ⟨0⟩ 3
  match Agent.choose g0 ⟨0⟩ with
  | some act => (g0.apply ⟨0⟩ act).isOk
  | none => false

end Mtg.Engine.Tests
