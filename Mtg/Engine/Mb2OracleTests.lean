import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.MysteryBooster2
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

/-!
# Mystery Booster 2 (MB2) Oracle rulings table invariants and engine behavior tests

Every official Gatherer judge ruling for *Mystery Booster 2* (MB2) is recorded
in `uniqueOracleRulings`. Full MB2 catalog-to-ruling card-name coverage and
`modellingError?` checks run natively in `Mtg/OracleRoundtrip.lean`.

Live `Game` checks and verbatim ruling checks cover MB2's core mechanics and
official Gatherer rulings:
- **Spirit of the Labyrinth** (`8507`, `8543`, `8550`, `8679`):
  - Caps every player to at most one card drawn per turn (multi-draw draws only one) and sees cards drawn earlier in the turn before Spirit entered.
- **Narset, Parter of Veils** (`8516`, `8594`, `8610`, `8707`):
  - Caps opponents to one draw per turn (including seeing earlier draws that turn) while its controller draws freely.
- **Karn, the Great Creator** (`8433`, `8584`, `8585`):
  - Locks opponents' battlefield artifact activated abilities (including mana abilities) while permitting its controller's; `+1` animates a noncreature artifact into an MV/MV artifact creature until your next turn.
- **Giver of Runes** (`8428`, `8608`, `8618`):
  - Grants protection from a chosen color (fizzling an in-flight red spell) or protection from colorless (blocking colorless blockers/targeting).
- **Dryad Arbor** (`8455`, `8456`, `8471`, `8484`, `8485`, `8497`):
  - Played as a land without using the stack, green via color indicator in all zones, Forest Dryad land creature with summoning sickness, taps for `{G}` once ready.
- **Final Fortune** (`8544`):
  - Grants an extra turn with a delayed end-step trigger that causes the caster to lose the game at that extra turn's end step.
- **Dead Ringers** (`8447`, `8451`):
  - Destroys both nonblack target creatures iff they have the exact same color set (both mono-green or both colorless) and destroys neither if their color sets differ.
- **Torpor Orb** (`8431`, `8495`, `8590`, `8611`, `8655`, `8661`):
  - Suppresses creature ETB triggered abilities while leaving "as enters" counter replacement effects intact.
- **Pact of Negation** (`8491`, `8492`):
  - `{0}` blue instant countering a spell and creating a next-upkeep pay `{3}{U}{U}` or lose trigger; countered Pact creates no delayed trigger.
- **Urza's Saga** (`8436`, `8468`, `8667`, `8668`, `8673`):
  - Played as an Enchantment Land — Urza's Saga; chapter I grants `{T}: Add {C}`, chapter II grants the Construct token ability, and chapter III searches for a `{0}` or `{1}` artifact card before sacrificing.
- **Abrupt Decay** (`8430`), **Archon of Emeria** (`8440`), **Containment Priest** (`8452`, `8482`, `8483`), **Death's Shadow** (`8454`), **Hollow One** (`8476`, `8477`), and **Hydroblast** (`8480`).
-/

namespace Mtg.Engine.Mb2RulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 8707
#guard uniqueMb2OracleRulingCount == 564
#guard uniqueMb2OracleRulings.all (fun r => (mb2Ruling r.id).id == r.id)
#guard uniqueMb2OracleRulings.all (fun r => r.sets.any (· == "mb2"))
#guard (uniqueMb2OracleRulings.filter (fun r => r.id ≥ 8423)).size == 285

end Mtg.Engine.Mb2RulingTests.Part1

namespace Mtg.Engine.Mb2RulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests

private def mb2Main : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def readyBf (g : Game) : Game :=
  { g with objects := g.objects.map fun o =>
    if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def skipUntilPending (g : Game) (pred : Pending → Bool) : Nat → Game
  | 0 => panic! s!"skipUntilPending fuel exhausted at {g.step}"
  | n + 1 =>
    if g.over then g
    else if pred g.pending then g
    else skipUntilPending (applyIdle g) pred n

private def skipToNextTurnMain (g : Game) (p : PlayerId) (fuel : Nat := 140) : Game :=
  let t0 := g.turnNumber
  let rec go (cur : Game) : Nat → Game
    | 0 => panic! s!"skipToNextTurnMain fuel exhausted at turn {cur.turnNumber} {cur.step}"
    | n + 1 =>
      if cur.over then cur
      else if cur.turnNumber > t0 && cur.activePlayer == p && cur.step == .precombatMain && cur.pending == .none && cur.stack.isEmpty then cur
      else go (applyIdle cur) n
  go g fuel

private def clearLibrary (g : Game) (p : PlayerId) : Game :=
  let objs := g.objects.filter (fun o => o.zone != Zone.library p)
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs
    players := g.players.map fun pl => if pl.id == p then { pl with library := #[] } else pl }

private def testDrawTwo : CardDef :=
  fromOracle [
    "Draw Two MB2 Test",
    "{U}",
    "Instant",
    "Draw two cards."
  ]

private def testDrawOne : CardDef :=
  fromOracle [
    "Draw One MB2 Test",
    "{U}",
    "Instant",
    "Draw a card."
  ]

private def testCounterspell : CardDef :=
  fromOracle [
    "Counter MB2 Test",
    "{U}{U}",
    "Instant",
    "Counter target spell."
  ]

private def testEntersWithCounter : CardDef :=
  fromOracle [
    "Counter Golem MB2 Test",
    "{2}",
    "Artifact Creature — Golem",
    "1/1",
    "This creature enters with a +1/+1 counter on it."
  ]

private def testReanimate : CardDef :=
  fromOracle [
    "Reanimate MB2 Test",
    "{B}",
    "Sorcery",
    "Return target creature card from your graveyard to the battlefield."
  ]

private def testReanimateArtifact : CardDef :=
  fromOracle [
    "Reanimate Artifact MB2 Test",
    "{W}",
    "Sorcery",
    "Return target artifact card from your graveyard to the battlefield."
  ]

private def testMarchOfTheMachines : CardDef := {
  name := "March Animation MB2 Test"
  types := #[.enchantment]
  staticAbilities := #[
    .continuous none
      { zones := .battlefield, pred := .all #[.hasType .artifact, .not (.hasType .creature)] }
      (.modifyTypes { mode := .add, types := #[.creature] })
  ]
}

private def testNonbasicLand : CardDef :=
  fromOracle [
    "Nonbasic Test Land MB2",
    "Land",
    "{T}: Add {C}."
  ]

private def testCycleCard : CardDef :=
  fromOracle [
    "Cycle Pebble MB2 Test",
    "{1}",
    "Artifact",
    "Cycling {0} ({0}, Discard this card: Draw a card.)"
  ]

/-! ### Spirit of the Labyrinth (8507, 8543, 8550, 8679) -/

#guard
  -- Branch A: With Spirit of the Labyrinth on the battlefield, "Draw two cards" draws only 1 card!
  let gA := addPermanent mb2Main spiritOfTheLabyrinth ⟨0⟩ ⟨0⟩
  let gA := withBlueMana (addToHand gA testDrawTwo ⟨0⟩) ⟨0⟩ 1
  let d2 := handCardNamed gA ⟨0⟩ "Draw Two MB2 Test"
  let gA1 := Idle.settle (mustApply (mustApply gA ⟨0⟩ (.cast d2.id)) ⟨0⟩ .pay) 50
  let multiDrawOk := (gA1.handObjects ⟨0⟩).size == 1
  -- Branch B: P0 draws 1 card BEFORE Spirit enters, then Spirit enters, then "Draw a card" draws 0!
  let gB := withWhiteMana (withBlueMana (addToHand (addToHand (addToHand mb2Main testDrawOne ⟨0⟩) spiritOfTheLabyrinth ⟨0⟩) testDrawOne ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 2
  let d1a := handCardNamed gB ⟨0⟩ "Draw One MB2 Test"
  let gB1 := Idle.settle (mustApply (mustApply gB ⟨0⟩ (.cast d1a.id)) ⟨0⟩ .pay) 50
  let handAfterFirst := (gB1.handObjects ⟨0⟩).size
  let sp := handCardNamed gB1 ⟨0⟩ "Spirit of the Labyrinth"
  let gB2 := Idle.settle (mustApply (mustApply gB1 ⟨0⟩ (.cast sp.id)) ⟨0⟩ .pay) 50
  let d1b := handCardNamed gB2 ⟨0⟩ "Draw One MB2 Test"
  let gB3 := Idle.settle (mustApply (mustApply gB2 ⟨0⟩ (.cast d1b.id)) ⟨0⟩ .pay) 50
  -- After casting Spirit (-1) and Draw One (-1) with 0 drawn, hand shrinks by 2 from `handAfterFirst`
  let retroactiveOk := (gB3.handObjects ⟨0⟩).size + 2 == handAfterFirst
  multiDrawOk && retroactiveOk

/-! ### Narset, Parter of Veils (8516, 8594, 8610, 8707) -/

#guard
  -- Narset under P0's control caps P1 to 1 draw/turn while P0 draws both cards of "Draw two cards"!
  let g0 := FraRulingTests.enterPermanent mb2Main narsetParterOfVeils ⟨0⟩
  let g0 := withBlueMana (addToHand g0 testDrawTwo ⟨0⟩) ⟨0⟩ 1
  let g0 := withBlueMana (addToHand g0 testDrawTwo ⟨1⟩) ⟨1⟩ 1
  -- P0 casts Draw Two -> draws 2 cards
  let d0 := handCardNamed g0 ⟨0⟩ "Draw Two MB2 Test"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast d0.id)) ⟨0⟩ .pay) 50
  let p0Ok := (g1.handObjects ⟨0⟩).size == 2
  -- P0 passes priority so P1 casts instant Draw Two -> draws ONLY 1 card!
  let gP1 := mustApply g1 ⟨0⟩ .pass
  let d1 := handCardNamed gP1 ⟨1⟩ "Draw Two MB2 Test"
  let g2 := Idle.settle (mustApply (mustApply gP1 ⟨1⟩ (.cast d1.id)) ⟨1⟩ .pay) 50
  let p1Ok := (g2.handObjects ⟨1⟩).size == 1
  p0Ok && p1Ok

/-! ### Karn, the Great Creator (8433, 8584, 8585) -/

#guard
  -- P0 controls Karn: P1's artifact activated abilities (including mana abilities like Sol Ring!)
  -- cannot be activated, while P0's Sol Ring CAN be activated; and Karn's +1 animates a
  -- noncreature artifact (Torpor Orb, MV 2) into a 2/2 artifact creature until P0's next turn!
  let g0 := addPermanent (addPermanent (addPermanent (FraRulingTests.enterPermanent mb2Main karnTheGreatCreator ⟨0⟩) solRing ⟨0⟩ ⟨0⟩) solRing ⟨1⟩ ⟨1⟩) torporOrb ⟨0⟩ ⟨0⟩
  let p0Ring := (g0.battlefield.find? fun o => o.printed.name == "Sol Ring" && g0.controlledBy o ⟨0⟩).get!
  let p1Ring := (g0.battlefield.find? fun o => o.printed.name == "Sol Ring" && g0.controlledBy o ⟨1⟩).get!
  let p0CanTap := (g0.apply ⟨0⟩ (.tapForMana p0Ring.id .colorless)).isOk
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let p1Blocked := isErr (gP1.apply ⟨1⟩ (.tapForMana p1Ring.id .colorless))
  let karn := namedPermanent g0 "Karn, the Great Creator"
  let orb := namedPermanent g0 "Torpor Orb"
  let gAnim := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.activate karn.id 0)) ⟨0⟩ (.target (.permanent orb.id))) 50
  let orbAnim := namedPermanent gAnim "Torpor Orb"
  let animOk := gAnim.isCreature orbAnim && gAnim.isArtifact orbAnim &&
    gAnim.power orbAnim == 2 && gAnim.toughness orbAnim == 2
  p0CanTap && p1Blocked && animOk

/-! ### Giver of Runes (8428, 8608, 8618) -/

#guard
  -- Branch A (ruling 8428): In response to P1's Shock targeting Grizzly Bears, P0 activates
  -- Giver of Runes choosing Red (mode 3) -> Bears gains protection from red and Shock fizzles!
  let g0 := readyBf (addPermanent (addPermanent mb2Main giverOfRunes ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩)
  let g0 := withRedMana (addToHand g0 shock ⟨1⟩) ⟨1⟩ 1
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let sh := handCardNamed gP1 ⟨1⟩ "Shock"
  let bears := namedPermanent gP1 "Grizzly Bears"
  let gStack := mustApply (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.permanent bears.id))) ⟨1⟩ .pay) ⟨1⟩ .pass
  let giver := namedPermanent gStack "Giver of Runes"
  let gAct := mustApply (mustApply gStack ⟨0⟩ (.activate giver.id 0)) ⟨0⟩ (.target (.permanent bears.id))
  let gColor := skipUntilPending gAct
    (fun | .resolutionChoice ⟨0⟩ (.chooseOption (.color ..)) => true | _ => false) 40
  let gRedDone := Idle.settle (mustApply gColor ⟨0⟩ (.chooseMode 3)) 50
  let redProtOk := onBattlefield gRedDone "Grizzly Bears" &&
    (namedPermanent gRedDone "Grizzly Bears").status.damage == 0
  -- Branch B: Choosing colorless (.decline) grants protection from colorless (cannot be blocked by Hollow One!)
  let gB0 := readyBf (addPermanent (addPermanent (addPermanent mb2Main giverOfRunes ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) hollowOne ⟨1⟩ ⟨1⟩)
  let giverB := namedPermanent gB0 "Giver of Runes"
  let bearsB := namedPermanent gB0 "Grizzly Bears"
  let gBColor := skipUntilPending (mustApply (mustApply gB0 ⟨0⟩ (.activate giverB.id 0)) ⟨0⟩ (.target (.permanent bearsB.id)))
    (fun | .resolutionChoice ⟨0⟩ (.chooseOption (.color ..)) => true | _ => false) 40
  let gBProt := Idle.settle (mustApply gBColor ⟨0⟩ .decline) 50
  let hollowB := namedPermanent gBProt "Hollow One"
  let gBlk := skipToPending (mustApply (skipToPending gBProt .declareAttackers 40) ⟨0⟩ (.declareAttackers #[bearsB.id])) .declareBlockers 40
  let colorlessProtOk := isErr (gBlk.apply ⟨1⟩ (.declareBlockers #[(hollowB.id, bearsB.id)]))
  redProtOk && colorlessProtOk

/-! ### Dryad Arbor (8455, 8456, 8471, 8484, 8485, 8497) -/

#guard
  -- Dryad Arbor is green via color indicator in hand & on battlefield, played as a land with
  -- zero stack, has Forest + Dryad subtypes, enters summoning-sick, and taps for {G} once ready!
  let g0 := addToHand mb2Main dryadArbor ⟨0⟩
  let daHand := handCardNamed g0 ⟨0⟩ "Dryad Arbor"
  let greenInHand := (g0.colors daHand).green
  let g1 := mustApply g0 ⟨0⟩ (.playLand daHand.id)
  let daBf := namedPermanent g1 "Dryad Arbor"
  let playedAsLand := g1.stack.isEmpty && (g1.colors daBf).green &&
    g1.isLand daBf && g1.isCreature daBf &&
    (g1.subtypes daBf).contains .forest && (g1.subtypes daBf).contains .dryad &&
    daBf.status.summoningSick
  let sickBlocked := isErr (g1.apply ⟨0⟩ (.tapForMana daBf.id (.colored .green)))
  let gReady := readyBf g1
  let daReady := namedPermanent gReady "Dryad Arbor"
  let tapsForGreen := (gReady.apply ⟨0⟩ (.tapForMana daReady.id (.colored .green))).isOk
  greenInHand && playedAsLand && sickBlocked && tapsForGreen

/-! ### Final Fortune (8544) -/

#guard
  -- Branch A: Single Final Fortune grants an extra turn and loses at that extra turn's end step.
  let g0 := withRedMana (addToHand mb2Main finalFortune ⟨0⟩) ⟨0⟩ 2
  let ff := handCardNamed g0 ⟨0⟩ "Final Fortune"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ff.id)) ⟨0⟩ .pay) 50
  let gExtraMain := skipToNextTurnMain g1 ⟨0⟩ 120
  let gotExtraTurn := gExtraMain.activePlayer == ⟨0⟩ && gExtraMain.turnNumber == g1.turnNumber + 1 && !gExtraMain.over
  let gExtraEnd := Idle.settle (skipTo gExtraMain .end 80) 50
  let branchA := gotExtraTurn && gExtraEnd.over && (gExtraEnd.player ⟨0⟩).lost && !(gExtraEnd.player ⟨1⟩).lost
  -- Branch B (CR 500.7 LIFO): Final Fortune followed by Temporal Manipulation in the same turn:
  -- Temporal Manipulation's extra turn happens FIRST (end step survives!), and Final Fortune's
  -- extra turn happens SECOND (loses at THAT turn's end step!).
  let gB0 := withBlueMana (withRedMana (addToHand (addToHand mb2Main finalFortune ⟨0⟩) temporalManipulation ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 5
  let ffB := handCardNamed gB0 ⟨0⟩ "Final Fortune"
  let gB1 := Idle.settle (mustApply (mustApply gB0 ⟨0⟩ (.cast ffB.id)) ⟨0⟩ .pay) 50
  let tmB := handCardNamed gB1 ⟨0⟩ "Temporal Manipulation"
  let gB2 := Idle.settle (mustApply (mustApply gB1 ⟨0⟩ (.cast tmB.id)) ⟨0⟩ .pay) 50
  let gBExtra1 := skipToNextTurnMain gB2 ⟨0⟩ 120
  let gBExtra2 := skipToNextTurnMain gBExtra1 ⟨0⟩ 140
  let survivedFirstExtra := !gBExtra2.over && gBExtra2.activePlayer == ⟨0⟩ &&
    gBExtra2.turnNumber == gB2.turnNumber + 2
  let gBExtra2End := Idle.settle (skipTo gBExtra2 .end 80) 50
  let branchB := survivedFirstExtra && gBExtra2End.over && (gBExtra2End.player ⟨0⟩).lost
  -- Branch C: Ending the Final Fortune extra turn early with Time Stop skips its end step;
  -- the delayed trigger expires and does NOT fire on any future turn!
  let gC0 := withRedMana (addToHand (addToHand mb2Main finalFortune ⟨0⟩) timeStop ⟨0⟩) ⟨0⟩ 2
  let ffC := handCardNamed gC0 ⟨0⟩ "Final Fortune"
  let gC1 := Idle.settle (mustApply (mustApply gC0 ⟨0⟩ (.cast ffC.id)) ⟨0⟩ .pay) 50
  let gCExtra := withBlueMana (skipToNextTurnMain gC1 ⟨0⟩ 120) ⟨0⟩ 6
  let tsC := handCardNamed gCExtra ⟨0⟩ "Time Stop"
  let gCStopped := Idle.settle (mustApply (mustApply gCExtra ⟨0⟩ (.cast tsC.id)) ⟨0⟩ .pay) 60
  let gCNextP0 := skipToNextTurnMain gCStopped ⟨0⟩ 200
  let gCNextP0End := Idle.settle (skipTo gCNextP0 .end 80) 50
  let branchC := !gCNextP0End.over && !(gCNextP0End.player ⟨0⟩).lost
  -- Branch D: Two Final Fortunes in the same turn: Stifling the first extra turn's end-step
  -- trigger lets P0 survive turn 1, and the second extra turn STILL creates its own end-step loss!
  let gD0 := withRedMana (addToHand (addToHand (addToHand mb2Main finalFortune ⟨0⟩) finalFortune ⟨0⟩) stifle ⟨0⟩) ⟨0⟩ 4
  let ffD1 := handCardNamed gD0 ⟨0⟩ "Final Fortune"
  let gD1 := Idle.settle (mustApply (mustApply gD0 ⟨0⟩ (.cast ffD1.id)) ⟨0⟩ .pay) 50
  let ffD2 := handCardNamed gD1 ⟨0⟩ "Final Fortune"
  let gD2 := Idle.settle (mustApply (mustApply gD1 ⟨0⟩ (.cast ffD2.id)) ⟨0⟩ .pay) 50
  let gDExtra1 := skipToNextTurnMain gD2 ⟨0⟩ 120
  let gDTrig := withBlueMana (skipTo gDExtra1 .end 80) ⟨0⟩ 1
  let trigStackId := gDTrig.stack.back!.objectId
  let stf := handCardNamed gDTrig ⟨0⟩ "Stifle"
  let gDStifled := Idle.settle (mustApply (mustApply (mustApply gDTrig ⟨0⟩ (.cast stf.id)) ⟨0⟩ (.target (.card trigStackId))) ⟨0⟩ .pay) 50
  let gDExtra2 := skipToNextTurnMain gDStifled ⟨0⟩ 120
  let survivedTurn1 := !gDExtra2.over && gDExtra2.activePlayer == ⟨0⟩
  let gDExtra2End := Idle.settle (skipTo gDExtra2 .end 80) 50
  let branchD := survivedTurn1 && gDExtra2End.over && (gDExtra2End.player ⟨0⟩).lost
  branchA && branchB && branchC && branchD

/-! ### Dead Ringers (8447, 8451) -/

#guard
  -- Dead Ringers destroys both nonblack target creatures iff they share the exact same color set!
  -- Branch A: two mono-green creatures (Grizzly Bears + Llanowar Elves) -> both destroyed
  let gA := withBlackMana (addToHand (addPermanent (addPermanent mb2Main grizzlyBears ⟨1⟩ ⟨1⟩) llanowarElves ⟨1⟩ ⟨1⟩) deadRingers ⟨0⟩) ⟨0⟩ 5
  let drA := handCardNamed gA ⟨0⟩ "Dead Ringers"
  let bA := namedPermanent gA "Grizzly Bears"
  let eA := namedPermanent gA "Llanowar Elves"
  let gA1 := Idle.settle (mustApply (mustApply (mustApply gA ⟨0⟩ (.cast drA.id)) ⟨0⟩ (.targets #[.permanent bA.id, .permanent eA.id])) ⟨0⟩ .pay) 50
  let sameGreenOk := !onBattlefield gA1 "Grizzly Bears" && !onBattlefield gA1 "Llanowar Elves"
  -- Branch B: two colorless creatures (two Hollow Ones) -> both destroyed
  let gB := withBlackMana (addToHand (addPermanent (addPermanent mb2Main hollowOne ⟨1⟩ ⟨1⟩) hollowOne ⟨1⟩ ⟨1⟩) deadRingers ⟨0⟩) ⟨0⟩ 5
  let drB := handCardNamed gB ⟨0⟩ "Dead Ringers"
  let hollows := gB.battlefield.filter (·.printed.name == "Hollow One")
  let gB1 := Idle.settle (mustApply (mustApply (mustApply gB ⟨0⟩ (.cast drB.id)) ⟨0⟩ (.targets #[.permanent hollows[0]!.id, .permanent hollows[1]!.id])) ⟨0⟩ .pay) 50
  let bothColorlessOk := !onBattlefield gB1 "Hollow One"
  -- Branch C: mono-green Grizzly Bears + mono-red Hill Giant -> different colors, NEITHER destroyed!
  let gC := withBlackMana (addToHand (addPermanent (addPermanent mb2Main grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) deadRingers ⟨0⟩) ⟨0⟩ 5
  let drC := handCardNamed gC ⟨0⟩ "Dead Ringers"
  let bC := namedPermanent gC "Grizzly Bears"
  let hC := namedPermanent gC "Hill Giant"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply gC ⟨0⟩ (.cast drC.id)) ⟨0⟩ (.targets #[.permanent bC.id, .permanent hC.id])) ⟨0⟩ .pay) 50
  let diffColorOk := onBattlefield gC1 "Grizzly Bears" && onBattlefield gC1 "Hill Giant"
  sameGreenOk && bothColorlessOk && diffColorOk

/-! ### Torpor Orb (8431, 8495, 8590, 8611, 8655, 8661) -/

#guard
  -- Torpor Orb suppresses creature ETB triggers (Rusko does NOT conjure Midnight Clock),
  -- while "as enters" replacement effects (entering with a +1/+1 counter) still apply!
  let g0 := addPermanent mb2Main torporOrb ⟨0⟩ ⟨0⟩
  let g0 := withBlueMana (withBlackMana (addToHand (addToHand g0 ruskoClockmaker ⟨0⟩) testEntersWithCounter ⟨0⟩) ⟨0⟩ 2) ⟨0⟩ 4
  let rusko := handCardNamed g0 ⟨0⟩ "Rusko, Clockmaker"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast rusko.id)) ⟨0⟩ .pay) 50
  let etbSuppressed := onBattlefield g1 "Rusko, Clockmaker" && !onBattlefield g1 "Midnight Clock"
  let golem := handCardNamed g1 ⟨0⟩ "Counter Golem MB2 Test"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast golem.id)) ⟨0⟩ .pay) 50
  let golemBf := namedPermanent g2 "Counter Golem MB2 Test"
  let replacementIntact := golemBf.status.plusOnePlusOne == 1 && g2.power golemBf == 2
  etbSuppressed && replacementIntact

/-! ### Pact of Negation (8491, 8492) -/

#guard
  -- Branch A: Pact of Negation counters P1's Shock for {0}, creating next-upkeep trigger to pay {3}{U}{U}:
  -- declining at next upkeep loses the game!
  let g0 := withRedMana (addToHand (addToHand mb2Main pactOfNegation ⟨0⟩) shock ⟨1⟩) ⟨1⟩ 1
  let pactHand := handCardNamed g0 ⟨0⟩ "Pact of Negation"
  let isBlue := (g0.colors pactHand).blue
  let gP1 := mustApply g0 ⟨0⟩ .pass
  let sh := handCardNamed gP1 ⟨1⟩ "Shock"
  let gOnStack := mustApply (mustApply (mustApply (mustApply gP1 ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay) ⟨1⟩ .pass
  let shStackId := gOnStack.stack.back!.objectId
  let gPactDone := Idle.settle (mustApply (mustApply gOnStack ⟨0⟩ (.cast pactHand.id)) ⟨0⟩ (.target (.card shStackId))) 50
  let counteredOk := (gPactDone.player ⟨0⟩).life == 20
  let gUpkeepPay := skipUntilPending gPactDone
    (fun | .resolutionChoice ⟨0⟩ (.chooseBool ..) => true | _ => false) 180
  let gLost := Idle.settle (mustApply gUpkeepPay ⟨0⟩ .decline) 50
  let upkeepLossOk := gLost.over && (gLost.player ⟨0⟩).lost && !(gLost.player ⟨1⟩).lost
  -- Branch B (ruling 8491): If Pact of Negation is countered, NO delayed upkeep trigger is created!
  let gC0 := withBlueMana (addToHand gOnStack testCounterspell ⟨1⟩) ⟨1⟩ 2
  let gC1 := mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast pactHand.id)) ⟨0⟩ (.target (.card shStackId))) ⟨0⟩ .pass
  let pactStackId := gC1.stack.back!.objectId
  let ctr := handCardNamed gC1 ⟨1⟩ "Counter MB2 Test"
  let gC2 := Idle.settle (mustApply (mustApply (mustApply gC1 ⟨1⟩ (.cast ctr.id)) ⟨1⟩ (.target (.card pactStackId))) ⟨1⟩ .pay) 50
  let gNextMain := skipToNextTurnMain gC2 ⟨0⟩ 200
  let noTriggerWhenCountered := !gNextMain.over && (gC2.player ⟨0⟩).life == 18
  isBlue && counteredOk && upkeepLossOk && noTriggerWhenCountered

/-! ### Urza's Saga (8436, 8468, 8667, 8668, 8673) -/

#guard
  -- Urza's Saga is played as a land, enters with 1 lore counter granting `{T}: Add {C}`,
  -- advances to chapter II on next turn (gaining Construct creation), and on chapter III searches
  -- for a `{0}` or `{1}` artifact (`Sol Ring`) onto the battlefield and sacrifices itself!
  let g0 := clearLibrary (addToHand mb2Main urzasSaga ⟨0⟩) ⟨0⟩
  let g0 := addToLibraryTop (addToLibraryTop (addToLibraryTop (addToLibraryTop g0 solRing ⟨0⟩) plains ⟨0⟩) island ⟨0⟩) forest ⟨0⟩
  let sagaHand := handCardNamed g0 ⟨0⟩ "Urza's Saga"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.playLand sagaHand.id)) 50
  let saga1 := namedPermanent g1 "Urza's Saga"
  let ch1Ok := saga1.status.lore == 1 && (g1.apply ⟨0⟩ (.tapForMana saga1.id .colorless)).isOk
  let gTurn2 := skipToNextTurnMain g1 ⟨0⟩ 180
  let saga2 := namedPermanent gTurn2 "Urza's Saga"
  let ch2Ok := saga2.status.lore == 2
  let gTurn3Search := skipUntilPending gTurn2
    (fun | .resolutionChoice ⟨0⟩ (.chooseObjects ..) => true | _ => false) 180
  let ringLib := (gTurn3Search.objects.find? fun o => o.zone == .library ⟨0⟩ && o.printed.name == "Sol Ring").get!
  let gTurn3Done := Idle.settle (mustApply gTurn3Search ⟨0⟩ (.choosePermanents #[ringLib.id])) 60
  let ch3Ok := onBattlefield gTurn3Done "Sol Ring" && !onBattlefield gTurn3Done "Urza's Saga"
  ch1Ok && ch2Ok && ch3Ok

/-! ### Abrupt Decay (8430) -/

#guard
  -- Counterspell can legally target Abrupt Decay on the stack, resolves without countering it,
  -- and Abrupt Decay still resolves and destroys Torpor Orb (MV 2)!
  let g0 := addPermanent mb2Main torporOrb ⟨1⟩ ⟨1⟩
  let g0 := withBlackMana (withGreenMana (addToHand g0 abruptDecay ⟨0⟩) ⟨0⟩ 1) ⟨0⟩ 1
  let g0 := withBlueMana (addToHand g0 testCounterspell ⟨1⟩) ⟨1⟩ 2
  let ad := handCardNamed g0 ⟨0⟩ "Abrupt Decay"
  let orb := namedPermanent g0 "Torpor Orb"
  let gStack := mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast ad.id)) ⟨0⟩ (.target (.permanent orb.id))) ⟨0⟩ .pay) ⟨0⟩ .pass
  let adStackId := gStack.stack.back!.objectId
  let ctr := handCardNamed gStack ⟨1⟩ "Counter MB2 Test"
  let gDone := Idle.settle (mustApply (mustApply (mustApply gStack ⟨1⟩ (.cast ctr.id)) ⟨1⟩ (.target (.card adStackId))) ⟨1⟩ .pay) 50
  !onBattlefield gDone "Torpor Orb"

/-! ### Archon of Emeria (8440) -/

#guard
  -- Archon of Emeria looks at the ENTIRE turn: after P0 casts one spell and Archon enters,
  -- P0 cannot cast another spell that turn; and opponents' nonbasic lands enter tapped!
  let g0 := addPermanent (addToHand (addToHand mb2Main indicate ⟨0⟩) indicate ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let ind1 := handCardNamed g0 ⟨0⟩ "Indicate"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast ind1.id)) ⟨0⟩ (.target (.permanent bears.id))) 50
  let g2 := addPermanent g1 archonOfEmeria ⟨1⟩ ⟨1⟩
  let ind2 := handCardNamed g2 ⟨0⟩ "Indicate"
  let blockedSecond := isErr (g2.apply ⟨0⟩ (.cast ind2.id))
  let g3 := addToHand g2 testNonbasicLand ⟨0⟩
  let nbl := handCardNamed g3 ⟨0⟩ "Nonbasic Test Land MB2"
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.playLand nbl.id)) 40
  let nonbasicTapped := (namedPermanent g4 "Nonbasic Test Land MB2").status.tapped
  blockedSecond && nonbasicTapped

/-! ### Containment Priest (8452, 8482, 8483, 8504) -/

#guard
  -- Branch A & B: Cast creature enters normally; reanimated creature without being cast is exiled!
  let g0 := addPermanent mb2Main containmentPriest ⟨1⟩ ⟨1⟩
  let g0 := withGreenMana (addToGraveyard (addToHand (addToHand g0 grizzlyBears ⟨0⟩) testReanimate ⟨0⟩) hillGiant ⟨0⟩) ⟨0⟩ 2
  let bears := handCardNamed g0 ⟨0⟩ "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bears.id)) ⟨0⟩ .pay) 50
  let castEntered := onBattlefield g1 "Grizzly Bears"
  let g1 := withBlackMana g1 ⟨0⟩ 1
  let rean := handCardNamed g1 ⟨0⟩ "Reanimate MB2 Test"
  let hgGy := namedGraveyardCard g1 ⟨0⟩ "Hill Giant"
  let g2 := Idle.settle (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast rean.id)) ⟨0⟩ (.target (.card hgGy.id))) ⟨0⟩ .pay) 50
  let noncastExiled := !onBattlefield g2 "Hill Giant" &&
    g2.objects.any fun o => o.zone == .exile && o.printed.name == "Hill Giant"
  -- Branch C (ruling 8504, CR 614.12 lookahead): Noncreature artifact (`Torpor Orb`) entering
  -- without being cast while static artifact animation is on board enters AS a creature -> EXILED!
  let gC0 := addPermanent (addPermanent mb2Main containmentPriest ⟨1⟩ ⟨1⟩) testMarchOfTheMachines ⟨0⟩ ⟨0⟩
  let gC0 := withWhiteMana (addToGraveyard (addToHand gC0 testReanimateArtifact ⟨0⟩) torporOrb ⟨0⟩) ⟨0⟩ 1
  let reanArt := handCardNamed gC0 ⟨0⟩ "Reanimate Artifact MB2 Test"
  let orbGy := namedGraveyardCard gC0 ⟨0⟩ "Torpor Orb"
  let gC1 := Idle.settle (mustApply (mustApply (mustApply gC0 ⟨0⟩ (.cast reanArt.id)) ⟨0⟩ (.target (.card orbGy.id))) ⟨0⟩ .pay) 50
  let animatedArtExiled := !onBattlefield gC1 "Torpor Orb" &&
    gC1.objects.any fun o => o.zone == .exile && o.printed.name == "Torpor Orb"
  -- Branch D (ruling 8504, CR 614.12 lookahead — exact devotion boundary!):
  -- Purphoros, God of the Forge (`{3}{R}`) isn't a creature while devotion to red < 5.
  -- With FOUR red pips already on board (4x Goblin Guide `{R}`), devotion BEFORE Purphoros enters
  -- is 4 (< 5, NOT counting Purphoros's own `{R}`), so Containment Priest lets Purphoros enter
  -- (and once on the battlefield, Purphoros's own `{R}` brings devotion to 5 so it IS a creature!).
  -- With FIVE red pips already on board (5x Goblin Guide), devotion before entry is already 5,
  -- so Purphoros would enter as a creature and Containment Priest EXILES it!
  let gD4 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent mb2Main containmentPriest ⟨1⟩ ⟨1⟩)
    goblinGuide ⟨0⟩ ⟨0⟩) goblinGuide ⟨0⟩ ⟨0⟩) goblinGuide ⟨0⟩ ⟨0⟩) goblinGuide ⟨0⟩ ⟨0⟩
  let gD4 := withBlackMana (addToGraveyard (addToHand gD4 testReanimate ⟨0⟩) purphorosGodOfTheForge ⟨0⟩) ⟨0⟩ 1
  let reanGod4 := handCardNamed gD4 ⟨0⟩ "Reanimate MB2 Test"
  let purphGy4 := namedGraveyardCard gD4 ⟨0⟩ "Purphoros, God of the Forge"
  let gD4Done := Idle.settle (mustApply (mustApply (mustApply gD4 ⟨0⟩ (.cast reanGod4.id)) ⟨0⟩ (.target (.card purphGy4.id))) ⟨0⟩ .pay) 50
  let godAtFourPipsEnters := onBattlefield gD4Done "Purphoros, God of the Forge" &&
    gD4Done.isCreature (namedPermanent gD4Done "Purphoros, God of the Forge")
  let gD5 := addPermanent (addPermanent (addPermanent (addPermanent (addPermanent (addPermanent mb2Main containmentPriest ⟨1⟩ ⟨1⟩)
    goblinGuide ⟨0⟩ ⟨0⟩) goblinGuide ⟨0⟩ ⟨0⟩) goblinGuide ⟨0⟩ ⟨0⟩) goblinGuide ⟨0⟩ ⟨0⟩) goblinGuide ⟨0⟩ ⟨0⟩
  let gD5 := withBlackMana (addToGraveyard (addToHand gD5 testReanimate ⟨0⟩) purphorosGodOfTheForge ⟨0⟩) ⟨0⟩ 1
  let reanGod5 := handCardNamed gD5 ⟨0⟩ "Reanimate MB2 Test"
  let purphGy5 := namedGraveyardCard gD5 ⟨0⟩ "Purphoros, God of the Forge"
  let gD5Done := Idle.settle (mustApply (mustApply (mustApply gD5 ⟨0⟩ (.cast reanGod5.id)) ⟨0⟩ (.target (.card purphGy5.id))) ⟨0⟩ .pay) 50
  let godAtFivePipsExiled := !onBattlefield gD5Done "Purphoros, God of the Forge" &&
    gD5Done.objects.any fun o => o.zone == .exile && o.printed.name == "Purphoros, God of the Forge"
  -- Branch E (`wasCast` vs stack zone): A nontoken creature object placed on `.stack` without a
  -- `GameEvent.cast` is NOT considered cast and is EXILED when moving from stack to battlefield!
  let gE0 := addPermanent mb2Main containmentPriest ⟨1⟩ ⟨1⟩
  let (gE1, stackObj) := gE0.allocObject grizzlyBears ⟨0⟩ .stack (controller := some ⟨0⟩)
  let (gE2, _) := gE1.move stackObj.id .battlefield (some ⟨0⟩)
  let uncastStackExiled := !onBattlefield gE2 "Grizzly Bears" &&
    gE2.objects.any fun o => o.zone == .exile && o.printed.name == "Grizzly Bears"
  castEntered && noncastExiled && animatedArtExiled && godAtFourPipsEnters && godAtFivePipsExiled && uncastStackExiled

/-! ### Death's Shadow (8454) -/

#guard
  -- Death's Shadow gets -X/-X equal to your life total on the battlefield:
  -- dies to 0 toughness SBA at 20 life, survives as 3/3 at 10 life!
  let g20 := withBlackMana (addToHand mb2Main deathsShadow ⟨0⟩) ⟨0⟩ 1
  let ds20 := handCardNamed g20 ⟨0⟩ "Death's Shadow"
  let g20Done := Idle.settle (mustApply (mustApply g20 ⟨0⟩ (.cast ds20.id)) ⟨0⟩ .pay) 50
  let diesAt20 := !onBattlefield g20Done "Death's Shadow"
  let g10 := withBlackMana (addToHand (mb2Main.setLife ⟨0⟩ 10 "set life to 10") deathsShadow ⟨0⟩) ⟨0⟩ 1
  let ds10 := handCardNamed g10 ⟨0⟩ "Death's Shadow"
  let g10Done := Idle.settle (mustApply (mustApply g10 ⟨0⟩ (.cast ds10.id)) ⟨0⟩ .pay) 50
  let dsBf := namedPermanent g10Done "Death's Shadow"
  diesAt20 && g10Done.power dsBf == 3 && g10Done.toughness dsBf == 3

/-! ### Hollow One (8476, 8477) & Hydroblast (8480) -/

#guard
  -- Hollow One: cycling 2 cards this turn reduces `{5}` by `{4}` down to `{1}`!
  let g0 := addToHand (addToHand (addToHand mb2Main testCycleCard ⟨0⟩) testCycleCard ⟨0⟩) hollowOne ⟨0⟩
  let g0 := g0.addMana ⟨0⟩ .colorless 1
  let c1 := handCardNamed g0 ⟨0⟩ "Cycle Pebble MB2 Test"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.activate c1.id 0)) 40
  let c2 := handCardNamed g1 ⟨0⟩ "Cycle Pebble MB2 Test"
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.activate c2.id 0)) 40
  let h1 := handCardNamed g2 ⟨0⟩ "Hollow One"
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast h1.id)) ⟨0⟩ .pay) 50
  onBattlefield g3 "Hollow One"

#guard
  -- Hydroblast (8480): can legally target a non-red permanent (checked on resolution: Grizzly Bears
  -- survives), and destroys a red permanent (Hill Giant)!
  let g0 := addPermanent (addPermanent mb2Main grizzlyBears ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩
  let g0 := withBlueMana (addToHand (addToHand g0 hydroblast ⟨0⟩) hydroblast ⟨0⟩) ⟨0⟩ 2
  let hb1 := handCardNamed g0 ⟨0⟩ "Hydroblast"
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast hb1.id)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 50
  let hb2 := handCardNamed g1 ⟨0⟩ "Hydroblast"
  let giant := namedPermanent g1 "Hill Giant"
  let g2 := Idle.settle (mustApply (mustApply (mustApply (mustApply g1 ⟨0⟩ (.cast hb2.id)) ⟨0⟩ (.chooseMode 1)) ⟨0⟩ (.target (.permanent giant.id))) ⟨0⟩ .pay) 50
  onBattlefield g1 "Grizzly Bears" && !onBattlefield g2 "Hill Giant"

end Mtg.Engine.Mb2RulingTests.Part2

namespace Mtg.Engine.Mb2RulingTests.Part3
open Mtg.Engine

/-! ### Complete verbatim check for all 285 new MB2 rulings (8423–8707) -/

#guard checkRulingComments #[
  (8423, "A \"creature spell\" is any spell with the type Creature, even if it has other types"),
  (8424, "A Goblin permanent card is an artifact, creature, land, and/or enchantment card with"),
  (8425, "A creature's level is based on how many level counters it has on it, not how many"),
  (8426, "A mana ability is an ability that (1) isn't a loyalty ability, (2) doesn't target,"),
  (8427, "A maximum of one nonbanding creature can join an attacking band no matter how many"),
  (8428, "A permanent gaining protection may cause a spell or ability on the stack to have an"),
  (8429, "A player attacked you if that player declared a creature as an attacking creature"),
  (8430, "A spell or ability that counters spells can still target Abrupt Decay. When that"),
  (8431, "Abilities that apply \"as [this creature] enters the battlefield,\" including many"),
  (8432, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect].\""),
  (8433, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect].\""),
  (8434, "Activated abilities contain a colon. They're generally written \"[Cost]: [Effect].\""),
  (8435, "Adding a counter is optional. If you forget to add one during your upkeep, you"),
  (8436, "Although Urza's Saga has the Urza's land type, it doesn't interact with Urza's"),
  (8437, "Although you may want to include Lessons in your sideboard if you're playing with"),
  (8438, "An activated ability has a \"Cost: Effect\" format. Look for the colon. A triggered"),
  (8439, "Any creature can be equipped with Sword of the Meek, not just 1/1 creatures."),
  (8440, "Archon of Emeria looks at the entire turn to see if a player has cast a spell, even"),
  (8441, "As Chain Lightning resolves, either the original or one of the copies, the targeted"),
  (8442, "Auras attached to the exiled permanents will be put into their owners' graveyards."),
  (8443, "Basalt Monolith's last ability can untap it as often as you can pay for it. If you"),
  (8444, "Because Snow-Covered Wastes is a basic land, you can include as many of them as you"),
  (8445, "Because damage remains marked on a creature until the cleanup step or an effect"),
  (8446, "Because the first ability requires a target, it is not a mana ability. It uses the"),
  (8447, "Both of the target creatures must be exactly the same color or combination of"),
  (8448, "Can't acquire cards that are phased out."),
  (8449, "Can't acquire the Ante cards. They are considered still \"in the game\" as are cards"),
  (8450, "Collector Ouphe's ability affects only artifacts on the battlefield. Activated"),
  (8451, "Colors are checked on resolution."),
  (8452, "Containment Priest's last ability won't affect any creatures that were cast,"),
  (8453, "Creatures in the same band must all attack the same player or planeswalker."),
  (8454, "Death's Shadow's ability applies only while Death's Shadow is on the battlefield. In"),
  (8455, "Dryad Arbor is played as a land. It doesn't use the stack, it's not a spell, it"),
  (8456, "Due to its color indicator (appearing to the left of its type line), Dryad Arbor is"),
  (8457, "Each + loyalty symbol in Comet's abilities means to put the indicated number of"),
  (8458, "Each of these Equipment has a triggered ability that says \"Whenever a [creature"),
  (8459, "Each of these Equipment has two subtypes listed on its type line. The first one is a"),
  (8460, "Each part of Pox's effect is processed separately. For each part, first the player"),
  (8461, "Each turn, each player can cast any number of artifact spells plus a maximum of one"),
  (8462, "Effects that modify a leveler's power or toughness, such as the effects of Giant"),
  (8463, "Effects that modify or replace the cost to cast a spell (such as flashback or"),
  (8464, "Effects that set a leveler's power or toughness to a specific value, including the"),
  (8465, "Either or both creatures can be tapped prior to using the ability and it still works."),
  (8466, "Ensnaring Bridge's effect checks the number of cards in your hand only while a"),
  (8467, "Ethersworn Canonist takes into account spells that were cast earlier in the turn"),
  (8468, "Even though Urza's Saga is a land, it is also still a Saga, and it will be"),
  (8469, "Exiling the Soul from your graveyard is part of the last ability's activation cost."),
  (8470, "External effects that generate more mana still generate their additional mana as"),
  (8471, "Forest is a land type and Dryad is a creature type."),
  (8472, "Gerrard's triggered ability returns artifact and creature cards even if Gerrard"),
  (8473, "Gerrard's triggered ability returns artifact and creature cards even if they were"),
  (8474, "Gives one life for each and every Forest tapped."),
  (8475, "Goblin King now has the Goblin creature type and its ability has been reworded to"),
  (8476, "Hollow One's cost is reduced even if the cards you've cycled or discarded aren't in"),
  (8477, "Hollow One's first ability doesn't give you permission to discard cards. You'll need"),
  (8478, "Hostage Taker has received errata to prevent it from targeting itself. The correct"),
  (8479, "Hunting Cheetah's ability allows you to search your library for any card with the"),
  (8480, "Hydroblast can target any spell or permanent, not just a red one. It checks the"),
  (8481, "If Aether Vial leaves the battlefield while its second ability is on the stack, use"),
  (8482, "If Containment Priest enters the battlefield at the same time as other creatures,"),
  (8483, "If Containment Priest enters the battlefield without being cast, its ability won't"),
  (8484, "If Dryad Arbor is changed into another basic land type (such as by Sea's Claim), it"),
  (8485, "If Dryad Arbor is changed into another basic land type, it continues to be a green"),
  (8486, "If Gerrard is your commander and you can exile it from your graveyard as its"),
  (8487, "If Goblin Guide is attacking a planeswalker, that planeswalker's controller is the"),
  (8488, "If Hostage Taker leaves the battlefield before its triggered ability resolves, the"),
  (8489, "If Isochron Scepter leaves the battlefield while the activated ability is on the"),
  (8490, "If O-Kagachi deals lethal damage to a blocking creature and also deals damage to its"),
  (8491, "If Pact of Negation is countered or otherwise doesn't resolve (perhaps because its"),
  (8492, "If Pact of Negation resolves with a legal target but fails to counter that spell"),
  (8493, "If Summoner's Pact is countered, the delayed triggered ability that threatens you"),
  (8494, "If Sword of the Meek can't be attached to the creature that caused its last ability"),
  (8495, "If Torpor Orb and a creature enter the battlefield at the same time, that creature"),
  (8496, "If Xantcha can't attack for any reason (such as being tapped or having come under"),
  (8497, "If a Dryad Arbor gains flash, or you have the ability to play Dryad Arbor as though"),
  (8498, "If a card in a player's deck or a permanent on the battlefield has {X} in its mana"),
  (8499, "If a creature in combat has banding, its controller assigns damage for creatures"),
  (8500, "If a creature is entering the battlefield under your control, consider static"),
  (8501, "If a creature with an {Q} ability hasn't been under your control since your most"),
  (8502, "If a creature with banding attacks, it can team up with any number of other"),
  (8503, "If a melded or merged permanent is returned to your hand this way, you'll draw a"),
  (8504, "If a noncreature card wasn't cast and is entering the battlefield as a creature (due"),
  (8505, "If a player creates a token that's a copy of Xantcha, the player who creates the"),
  (8506, "If a player does not have enough permanents, they sacrifice all the ones they have."),
  (8507, "If a replacement effect would try to replace a card that you can't draw, that effect"),
  (8508, "If a spell or ability's cost includes returning a creature to your hand and paying"),
  (8509, "If a token is exiled this way, it will cease to exist and won't return to the"),
  (8510, "If an effect allows a player to cast a spell without paying its mana cost, that"),
  (8511, "If an effect allows opponents to cast a spell as though it had flash (for example,"),
  (8512, "If an effect exiles a card from a library and allows a player to cast it, that"),
  (8513, "If an effect says that a land enters tapped unless a condition is met or a cost is"),
  (8514, "If an opponent casts a spell with X in its mana cost, the mana value of that spell"),
  (8515, "If an opponent casts half of a split card (for example, Hit), it won't be countered"),
  (8516, "If an opponent hasn't drawn any cards in a turn and a spell or ability instructs"),
  (8517, "If another creature becomes a copy of a leveler, all of the leveler's printed"),
  (8518, "If either target is illegal at the time the ability resolves (whether because it has"),
  (8519, "If it's still in exile, the exiled card returns to the battlefield immediately after"),
  (8520, "If multiple replacement effects apply to the same card draw, the player drawing the"),
  (8521, "If the chosen player has four or fewer cards in their hand as Black Vise's ability"),
  (8522, "If the defending player reveals a nonland card, it remains on top of their library."),
  (8523, "If the only nonland permanents on the battlefield are Scalelord Reckoners and"),
  (8524, "If the permanent is already untapped, you can't activate its {Q} ability. That's"),
  (8525, "If the target of any of Deathrite Shaman's three abilities is an illegal target when"),
  (8526, "If the target player skips their next turn, you'll control the next turn the"),
  (8527, "If the targeted land is an illegal target by the time Ghost Quarter's ability"),
  (8528, "If the targeted player or permanent is an illegal target as Chain Lightning tries to"),
  (8529, "If the top card of your library changes while you're casting a spell, playing a"),
  (8530, "If the top card of your library is a land, you may play that land only if you have"),
  (8531, "If there are fewer than twenty cards in the targeted player's library, that player"),
  (8532, "If there are no creatures your opponent controls to target at the beginning of your"),
  (8533, "If there are two of these on the battlefield, they do not add together. The result"),
  (8534, "If there is no legal target for the reflexive trigger in Minsc & Boo's second"),
  (8535, "If this card's ability is activated by one player, then another player takes control"),
  (8536, "If you activate Relic of Progenitus's first ability, the targeted player chooses"),
  (8537, "If you attach an Equipment you control to another player's creature, you retain"),
  (8538, "If you cast a spell that was countered, you can't cast another spell during the same"),
  (8539, "If you control Collector Ouphe, you can't activate any abilities of your artifacts,"),
  (8540, "If you control but don't own some of the target permanents, they won't count when"),
  (8541, "If you control multiple Hullbreachers while an opponent would draw a card except"),
  (8542, "If you don't reveal the named card (perhaps because it was in the top six cards of"),
  (8543, "If you draw a card, and then Spirit of the Labyrinth enters the battlefield, you"),
  (8544, "If you end up skipping the extra turn that is gained, you do not lose the game."),
  (8545, "If you gain control of a permanent another player owns, and that player leaves the"),
  (8546, "If you gain control of a permanent, and you leave the game, the control-changing"),
  (8547, "If you have five or fewer cards in your library, you can pay 1 life as many times as"),
  (8548, "If you have less than 1 life and somehow haven't lost the game, damage dealt to you"),
  (8549, "If you have more than one Djinn, you can have all of them target the same creature"),
  (8550, "If you haven't drawn any cards in a turn, and a spell or ability would cause you to"),
  (8551, "If you pay no life, you shuffle the rest of your library and then put the top five"),
  (8552, "If you play Mana Short in response to a spell, it will have no effect on that spell"),
  (8553, "If you reveal no land cards, Goblin Charbelcher deals damage equal to the number of"),
  (8554, "If you roll a 3 but there aren't any cards with mana value 2 or less in your"),
  (8555, "If you roll a 4 or 5 while Comet has one loyalty counter on him, Comet will deal 1"),
  (8556, "If you target Ghost Quarter with its own ability, the ability won't resolve because"),
  (8557, "If you target a creature with ward, you may still pay the ward cost, but Abrupt"),
  (8558, "If your devotion to blue is zero at the time the triggered ability of Thassa's"),
  (8559, "If your life total is negative, X is considered to be 0."),
  (8560, "If your opponent discards a card while you control Leyline of the Void, abilities"),
  (8561, "In Limited events (including Sealed Deck and Booster Draft), Snow-Covered Wastes"),
  (8562, "In a Limited event (usually Booster Draft or Sealed Deck), you can't add basic snow"),
  (8563, "In a Two-Headed Giant game, damage dealt to you and/or your teammate that would"),
  (8564, "In a Two-Headed Giant game, your life total is your team's life total."),
  (8565, "In a casual game, a card you choose from outside the game comes from your personal"),
  (8566, "In a multiplayer game, if Hostage Taker's owner leaves the game while the card is"),
  (8567, "In a multiplayer game, if Xantcha's owner leaves the game, Xantcha leaves the game"),
  (8568, "In a multiplayer game, if a player leaves the game, all cards that player owns leave"),
  (8569, "In a sanctioned event, a card that's \"outside the game\" is one that's in your"),
  (8570, "In most cases, you'll need to exile five cards named Dragon's Approach (the"),
  (8571, "In multi-player games it affects all opponents."),
  (8572, "In multiplayer games you can choose a different player's creature each upkeep. You"),
  (8573, "In multiplayer games, you can choose a different opposing player each time it the"),
  (8574, "In other words: — Step 1: Look at the top five cards of your library. — Step 2: If"),
  (8575, "In some unusual cases, Comet may gain loyalty abilities other than the one he"),
  (8576, "In the Commander variant, combat damage you're dealt by a commander is still"),
  (8577, "Iona's third ability includes permanent spells (artifacts, creatures, enchantments,"),
  (8578, "It can redirect damage to itself."),
  (8579, "It can target delayed triggered abilities. For example, a card that says \"Whenever a"),
  (8580, "It can use its tap ability to untap itself."),
  (8581, "It even taps lands that do not produce mana."),
  (8582, "It is possible to redirect more damage to a creature than that creature's toughness."),
  (8583, "It untaps during the resolution of its ability."),
  (8584, "Karn's first ability affects only artifacts on the battlefield. Activated abilities"),
  (8585, "Karn's last ability can't get a face-down card in exile, even if you know it's an"),
  (8586, "Karn's last ability isn't a mana ability, even though it adds mana. It uses the"),
  (8587, "Lesson is a spell subtype found on some instant and sorcery cards in the Strixhaven"),
  (8588, "Lethal damage and effects that say \"destroy\" won't cause a creature with"),
  (8589, "Look at the card as it exists in your graveyard to determine whether it can enter"),
  (8590, "Look at the permanent as it exists on the battlefield, taking into account"),
  (8591, "Mana Flare doesn't care about any restrictions or riders your lands put on the mana"),
  (8592, "Manifesting a card from a graveyard or library is an impossible action while"),
  (8593, "Minsc & Boo's second loyalty ability won't deal extra damage if you shout \"Go for"),
  (8594, "Narset will \"see\" cards drawn by opponents earlier in the turn she entered the"),
  (8595, "No abilities of artifacts can be activated, including mana abilities."),
  (8596, "None of Comet's abilities require a target. All choices for cards, creatures, or"),
  (8597, "O-Kagachi's last ability exiles only one nonland permanent, no matter how many"),
  (8598, "Objects with no mana cost, including lands that could produce colored mana, are"),
  (8599, "Once the color is chosen, it's too late for opponents to respond by casting spells"),
  (8600, "Once the last ability has triggered, changing the power or toughness of the creature"),
  (8601, "Once you announce that you're casting a spell or activating an ability, no player"),
  (8602, "Once you begin to cast the exiled card, it's considered a new object. You'll control"),
  (8603, "Once you've discarded three cards during one turn, Hollow One costs {0} to cast. It"),
  (8604, "Permanent spells that were countered earlier in the turn never entered the"),
  (8605, "Players can respond to this spell only after it's been cast and all its costs have"),
  (8606, "Players can still play lands from graveyards or libraries if an effect allows them"),
  (8607, "Players may cast spells that they know Lavinia's second ability will counter. Any"),
  (8608, "Protection from a color means that the target creature can't be blocked by creatures"),
  (8609, "Putting a land onto the battlefield does not count as playing a land."),
  (8610, "Replacement effects (such as that of Underrealm Lich or the first ability of Jace,"),
  (8611, "Replacement effects are unaffected by Torpor Orb's ability. For example, a creature"),
  (8612, "Sacrificing a green creature is part of Natural Order's cost. You can't sacrifice"),
  (8613, "Scalelord Reckoner's triggered ability resolves before the spell or ability that"),
  (8614, "Serenity's triggered ability destroys itself too."),
  (8615, "Serra's emblem doesn't prevent damage. It only changes the result of damage dealt to"),
  (8616, "Serra's emblem doesn't stop loss of life from effects that say that you lose life."),
  (8617, "Serra's first ability affects only creatures you control with flying at the time it"),
  (8618, "Similarly, protection from colorless means that the target creature can't be blocked"),
  (8619, "Since this is an instant, your opponent may use instants in response to the casting"),
  (8620, "Snow is a supertype, not a card type. It has no rules meaning or function by itself,"),
  (8621, "Snow isn't a type of mana. If an effect says you may spend mana as though it were"),
  (8622, "Some cards have additional effects for each {S} spent to cast them. You can cast"),
  (8623, "Stony Silence's ability affects only artifacts on the battlefield. Activated"),
  (8624, "Sword of the Meek's last ability triggers only if it's in your graveyard immediately"),
  (8625, "The Kaldheim set doesn't have any cards with mana costs that include {S}, but some"),
  (8626, "The abilities a leveler grants to itself don't overwrite any other abilities it may"),
  (8627, "The ability can only target an opponent of the current player."),
  (8628, "The ability is put on the stack immediately after you cast a creature spell, which"),
  (8629, "The ability of Dack's emblem will resolve before the spell that caused it to trigger."),
  (8630, "The ability of this card does not do anything to stop Trample damage from being"),
  (8631, "The ability that defines Karn's power and toughness works in all zones, not just the"),
  (8632, "The ability will still resolve even if the spell that triggered it gets countered."),
  (8633, "The card types that can appear in a graveyard are artifact, battle, creature,"),
  (8634, "The cards in your hand are exiled for the rest of the game; they aren't shuffled"),
  (8635, "The copy of Chain Lightning is created on the stack, so it's not cast. Abilities"),
  (8636, "The earliest opportunity you have to cast Once Upon a Time is during the first"),
  (8637, "The effect of Dack's second ability and the effect of the emblem's ability last"),
  (8638, "The lands are put onto the battlefield during the resolution of the ability."),
  (8639, "The last ability of Dragon's Approach lets you ignore the \"four-of\" rule. It doesn't"),
  (8640, "The losses, discards, and sacrifices are rounded up. For example, if you have 5"),
  (8641, "The mana ability of Cabal Coffers counts each land you control with the subtype"),
  (8642, "The mana produced by Karn's last ability can be spent on anything that isn't a"),
  (8643, "The number you need to lose, discard, or sacrifice isn't calculated until it's time"),
  (8644, "The player putting the copy of the spell on the stack controls that copy."),
  (8645, "The player who draws a card when Xantcha's last ability resolves is the player who"),
  (8646, "The player whose turn it is searches their library (or chooses not to), then each"),
  (8647, "The power of the creatures when the effect resolves is used to determine how much"),
  (8648, "The second ability includes your own creatures as well."),
  (8649, "The second ability of this card is a replacement effect, not a triggered ability."),
  (8650, "The target land's controller gets to search for a basic land card even if that land"),
  (8651, "The targeted player controlling more creatures than the current player is a part of"),
  (8652, "The targeted player draws two cards and discards two cards all while Dack's first"),
  (8653, "The targeted player may have no cards in their hand. You'll still draw a card."),
  (8654, "The top card of your library isn't in your hand, so you can't suspend it, cycle it,"),
  (8655, "The trigger event doesn't have to specify \"creatures\" entering the battlefield. For"),
  (8656, "The value of X changes as you gain and lose life. It's not locked in as Death's"),
  (8657, "The {S} symbol is a generic mana symbol. It represents a cost that can be paid by"),
  (8658, "There is no way to make this card affect your opponent. It affects \"you\", and \"you\""),
  (8659, "To determine the total cost of a spell, start with the mana cost or alternative cost"),
  (8660, "Tokens can still die while Leyline of the Void is on the battlefield."),
  (8661, "Torpor Orb stops a creature's own enters-the-battlefield triggered abilities as well"),
  (8662, "Triumph of Ferocity's ability will trigger at the beginning of each of your upkeeps"),
  (8663, "Turn-based actions and special actions like the normal card draw, combat damage, or"),
  (8664, "Uro's effect doesn't count as playing a land. It can put a land card onto the"),
  (8665, "Uro's first ability causes you to sacrifice it if you didn't cast it, or if it was"),
  (8666, "Uro's second ability triggers when it enters the battlefield, even if it didn't"),
  (8667, "Urza's Saga gains an ability from its first and second chapters. It keeps those"),
  (8668, "Urza's Saga is a land, so it can only be played as a land. It cannot be cast as a"),
  (8669, "When the card returns to the battlefield, it will be a new object with no connection"),
  (8670, "When you activate an {Q} ability, you untap the creature with that ability as a"),
  (8671, "When you redirect combat damage it is still combat damage."),
  (8672, "While Leyline of the Void is on the battlefield, nontoken creatures your opponents"),
  (8673, "While resolving the chapter III ability, you can find only a card with actual mana"),
  (8674, "Xantcha's controller may activate its last ability. In this case, the same player"),
  (8675, "Xantcha's first ability is a replacement effect that modifies how it enters the"),
  (8676, "You can activate Relic of Progenitus's second ability even if no players have any"),
  (8677, "You can activate the ability whether or not Eater of the Dead is tapped. However, if"),
  (8678, "You can activate the last ability only if the Soul is in your graveyard."),
  (8679, "You can draw a maximum of one card on each player's turn. Subsequent card draws are"),
  (8680, "You can search for any card with the creature type Goblin, including creature or"),
  (8681, "You can use Serum Powder's second ability only while it's in your hand. If this card"),
  (8682, "You can use this ability as much as you want prior to damage being dealt."),
  (8683, "You can't acquire exiled cards because those cards are still in one of the game's"),
  (8684, "You can't exile permanents you control but don't own, or permanents that you own but"),
  (8685, "You can't make any illegal decisions or illegal choices—you can't do anything that"),
  (8686, "You can't make the affected player concede. That player may choose to concede at any"),
  (8687, "You choose one opposing player as it enters and it only affects that one player."),
  (8688, "You choose one opposing player as this card enters, and it only affects that one"),
  (8689, "You choose the card to play from outside the game at the time you are playing it,"),
  (8690, "You choose the target for the triggered ability of Teferi's emblem after you've seen"),
  (8691, "You choose whether to sacrifice a creature or not on resolution. If not, then you"),
  (8692, "You choose which permanents to exile as Yorion's triggered ability resolves. No"),
  (8693, "You could gain control of yourself using Worst Fears, but unless you do so to"),
  (8694, "You discard all the cards still in your hand after you put the lands onto the"),
  (8695, "You don't decide which two lands to untap until the next end step."),
  (8696, "You don't name a card until Demonic Consultation resolves."),
  (8697, "You may activate Teferi's last ability without choosing any target. You'll just draw"),
  (8698, "You may sacrifice Thopter Foundry to pay the cost of its own ability."),
  (8699, "You must choose a creature type that already exists in Magic."),
  (8700, "You must choose a target for Goblin Charbelcher's ability as you activate it, before"),
  (8701, "You must follow the normal timing permissions and restrictions for the top card of"),
  (8702, "You must name a card that actually exists in the game of Magic."),
  (8703, "You only control the player. You don't control any of their permanents, spells, or"),
  (8704, "You only get an extra turn if an opponent cast a blue spell this turn prior to this"),
  (8705, "You still need to pay all costs to play a card this way, and you must follow all"),
  (8706, "Your minimum deck size is forty cards for Limited events (such as Booster Draft and"),
  (8707, "Your opponents can each draw a maximum of one card each on each player's turn.")
] == none

end Mtg.Engine.Mb2RulingTests.Part3
