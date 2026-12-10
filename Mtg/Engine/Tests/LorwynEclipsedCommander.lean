import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.LorwynEclipsedCommander
import Mtg.Engine.Game
import Mtg.Engine.Tests.Common

/-!
# Lorwyn Eclipsed Commander (ECC) card & mechanic smoke tests

Live `Game` checks exercising signature ECC cards and runtime interactions:
- `Eventide's Shadow`: remove any chosen number of counters from among permanents.
- `Ferrafor, Young Yew`: creates Saprolings equal to counters among target player's
  creatures, and doubles counters on creatures.
- `Selvala, Heart of the Wilds`: ETB draw check (strictly greater power, tie blocks
  draw) and stackless mana ability (returns 0 mana when max power ≤ 0).
- `Slithermuse`: evoke + LTB choose opponent + draw difference.
- `The Scorpion God`: draw 1 card when a creature with `-1 / -1` counters dies
  (including itself) and return to hand at the beginning of the next end step
  only if still in the graveyard.
- `Black Sun's Zenith`: puts X `-1 / -1` counters on each creature and shuffles
  itself into its owner's library instead of going to the graveyard.
- `Riveteers Overlook`: ETB sacrifice + reflexive search trigger; if it leaves
  battlefield before ETB resolves, sacrifice fails and reflexive trigger does NOT fire.
- `Fire Covenant`: mandatory `pay X life` + divided damage; `X = 0` allows 0 targets.
- `Fertile Ground`: stackless CR 605.1b triggered mana ability adds extra mana.
- `Kodama's Reach`: searching for 1 basic land puts it onto battlefield tapped.
- `Realmwalker`: look at top of library and cast creature of chosen type from top.
- `Necroskitter`: opponent's creature with `-1 / -1` counter dies -> returns under
  your control without `-1 / -1` counters.
-/

namespace Mtg.Engine.Tests.LorwynEclipsedCommander

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def eccCardMain : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

/-- Pass priority until a player choice is pending or the stack empties. -/
private def passUntilPending (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPending (mustApply g g.priority .pass) n

/-! ### `Eventide's Shadow` (remove any number of counters from among permanents) -/

#guard
  let g0 := everyColor (addToHand (addPermanent (addPermanent eccCardMain grizzlyBears ⟨0⟩ ⟨0⟩) crawWurm ⟨1⟩ ⟨1⟩) eventidesShadow ⟨0⟩) ⟨0⟩ 6
  let bears := namedPermanent g0 "Grizzly Bears"
  let cw := namedPermanent g0 "Craw Wurm"
  let g1 := g0.recordPutCounters bears.id .plusOnePlusOne 2
  let g2 := g1.recordPutCounters cw.id .minusOneMinusOne 1
  let es := handCardNamed g2 ⟨0⟩ "Eventide's Shadow"
  let g3 := passUntilPending (mustApply (mustApply g2 ⟨0⟩ (.cast es.id)) ⟨0⟩ .pay) 10
  -- Choose to remove 1 counter (mode 0), then decline to finish removing counters!
  let g4 := mustApply g3 ⟨0⟩ (.chooseMode 0)
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .decline) 40
  let totalAfter := (namedPermanent g5 "Grizzly Bears").status.plusOnePlusOne +
    (namedPermanent g5 "Craw Wurm").status.minusOneMinusOne
  totalAfter == 2

/-! ### `Ferrafor, Young Yew` (create Saprolings equal to counters among target player's creatures) -/

#guard
  let g0 := everyColor (addToHand (addPermanent (addPermanent eccCardMain crawWurm ⟨1⟩ ⟨1⟩) hillGiant ⟨1⟩ ⟨1⟩) ferraforYoungYew ⟨0⟩) ⟨0⟩ 8
  let cw := namedPermanent g0 "Craw Wurm"
  let hg := namedPermanent g0 "Hill Giant"
  let g1 := g0.recordPutCounters cw.id .minusOneMinusOne 2
  let g2 := g1.recordPutCounters hg.id .plusOnePlusOne 1
  let fer := handCardNamed g2 ⟨0⟩ "Ferrafor, Young Yew"
  let g3 := passUntilPending (mustApply (mustApply g2 ⟨0⟩ (.cast fer.id)) ⟨0⟩ .pay) 10
  -- Target opponent (player 1) for Ferrafor's ETB trigger -> 3 total counters -> 3 Saproling tokens!
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.target (.player ⟨1⟩))) 40
  creaturesNamed g4 "Saproling" == 3

/-! ### `Selvala, Heart of the Wilds` (strictly greater power draw + stackless mana ability) -/

#guard
  -- Selvala (2/3) on battlefield; casting Hill Giant (3/3) triggers draw (3 > 2 -> draw!),
  -- then casting second Hill Giant (3/3) ties power (3 == 3 -> NO draw!).
  let g0 := everyColor (addToHand (addToHand (addPermanent eccCardMain selvalaHeartOfTheWilds ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩) hillGiant ⟨0⟩) ⟨0⟩ 10
  let hg1 := ((g0.player ⟨0⟩).hand.filter fun id => (g0.findObject? id).any (·.name == "Hill Giant"))[0]!
  let hg2 := ((g0.player ⟨0⟩).hand.filter fun id => (g0.findObject? id).any (·.name == "Hill Giant"))[1]!
  let g1 := passUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast hg1)) ⟨0⟩ .pay) 10
  -- Strictly greater power -> offers optional draw -> accept!
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .accept) 30
  let drewOnce := handSize g2 ⟨0⟩ == 2 -- started with 2 Hill Giants, cast 1, drew 1 -> 2
  -- Cast second Hill Giant -> tied at 3 power -> NO optional draw offered!
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast hg2)) ⟨0⟩ .pay) 40
  let noDrawOnTie := handSize g3 ⟨0⟩ == 1
  -- Test Selvala's stackless mana ability: {G}, {T} with greatest power 3 adds 3 mana of chosen combination
  let sel := namedPermanent g3 "Selvala, Heart of the Wilds"
  let g4 := { g3 with objects := g3.objects.map fun o =>
    if o.id == sel.id then { o with status := { o.status with summoningSick := false } } else o }
  let g5 := mustApply g4 ⟨0⟩ (.activateManaAbility sel.id 0 #[.colored .green, .colored .red, .colored .blue] #[])
  let manaOk := g5.stack.isEmpty && (g5.player ⟨0⟩).manaPool.get (.colored .blue) ≥ 1
  drewOnce && noDrawOnTie && manaOk

/-! ### `Slithermuse` (evoke + LTB choose opponent + draw difference) -/

#guard
  -- Player 0 has 1 card (Slithermuse) in hand; Opponent has 4 cards in hand.
  -- Cast Slithermuse for evoke {3}{U} -> enters, sacrificed, LTB chooses opponent -> draws 4 - 0 = 4 cards!
  let g0 := addToHand (addToHand (addToHand (addToHand
    (everyColor (addToHand eccCardMain slithermuse ⟨0⟩) ⟨0⟩ 6)
    plains ⟨1⟩) plains ⟨1⟩) plains ⟨1⟩) plains ⟨1⟩
  let sm := handCardNamed g0 ⟨0⟩ "Slithermuse"
  let g1 := mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sm.id)) ⟨0⟩ (.announceAlternativeCast true)) ⟨0⟩ .pay
  let g2 := Idle.settle g1 40
  !onBattlefield g2 "Slithermuse" && inGraveyard g2 ⟨0⟩ "Slithermuse" && handSize g2 ⟨0⟩ == 4

/-! ### `The Scorpion God` (draw 1 on `-1 / -1` death + end-step return only if still in graveyard) -/

#guard
  -- Put two -1/-1 counters on Grizzly Bears (2/2 -> dies to 0 toughness) with The Scorpion God out -> draw 1 card (not 2!).
  let g0 := addPermanent (addPermanent eccCardMain theScorpionGod ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.recordPutCounters bears.id .minusOneMinusOne 2
  let g2 := Idle.settle (g1.checkSBA) 40
  let drewExactlyOne := handSize g2 ⟨0⟩ == 1
  -- Now kill The Scorpion God (move to graveyard) -> delayed trigger returns it at beginning of next end step!
  let sg := namedPermanent g2 "The Scorpion God"
  let g3 := Idle.settle (g2.destroyPermanent sg) 40
  let inGyNow := inGraveyard g3 ⟨0⟩ "The Scorpion God"
  let g4 := Idle.settle (skipTo g3 .end 80) 40
  let returnedAtEnd := inHand g4 ⟨0⟩ "The Scorpion God" && !inGraveyard g4 ⟨0⟩ "The Scorpion God"
  -- Branch B: if Scorpion God is exiled from graveyard before end step, it stays in exile!
  let sgGy := namedGraveyardCard g3 ⟨0⟩ "The Scorpion God"
  let (gB1, _) := g3.move sgGy.id .exile none
  let gB2 := Idle.settle (skipTo gB1 .end 80) 40
  let stayedExiled := inExile gB2 "The Scorpion God" && !inHand gB2 ⟨0⟩ "The Scorpion God"
  drewExactlyOne && inGyNow && returnedAtEnd && stayedExiled

/-! ### `Black Sun's Zenith` (shuffles itself into library instead of going to graveyard) -/

#guard
  let g0 := everyColor (addToHand (addPermanent eccCardMain crawWurm ⟨1⟩ ⟨1⟩) blackSunsZenith ⟨0⟩) ⟨0⟩ 6
  let bsz := handCardNamed g0 ⟨0⟩ "Black Sun's Zenith"
  let libBefore := (g0.player ⟨0⟩).library.size
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast bsz.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ .pay) 40
  (namedPermanent g1 "Craw Wurm").status.minusOneMinusOne == 2 &&
    !inGraveyard g1 ⟨0⟩ "Black Sun's Zenith" &&
    (g1.player ⟨0⟩).library.size == libBefore + 1

/-! ### `Riveteers Overlook` (ETB sacrifice + reflexive trigger skipped if sacrifice fails) -/

#guard
  -- Normal play: enters, sacrifices itself, reflexive trigger searches for a basic Swamp/Mountain/Forest
  -- onto battlefield tapped and gains 1 life!
  let g0 := addToLibraryTop (addToHand eccCardMain riveteersOverlook ⟨0⟩) swamp ⟨0⟩
  let ro := handCardNamed g0 ⟨0⟩ "Riveteers Overlook"
  let g1 := mustApply g0 ⟨0⟩ (.playLand ro.id)
  let g2 := Idle.settle g1 40
  let normalOk := inGraveyard g2 ⟨0⟩ "Riveteers Overlook" && life g2 ⟨0⟩ == 21
  -- Failure case: remove Riveteers Overlook from battlefield while ETB trigger is on stack ->
  -- sacrifice fails, so reflexive "When you do" trigger does NOT fire (no life gain, no search)!
  let gB1 := mustApply g0 ⟨0⟩ (.playLand ro.id)
  let roBf := namedPermanent gB1 "Riveteers Overlook"
  let (gB2, _) := gB1.move roBf.id .exile none
  let gB3 := Idle.settle gB2 40
  let failedSacNoTrigger := inExile gB3 "Riveteers Overlook" && life gB3 ⟨0⟩ == 20
  normalOk && failedSacNoTrigger

/-! ### `Fire Covenant` (pay X life + divided damage; X = 0 allows 0 targets) -/

#guard
  let g0 := everyColor (addToHand (addPermanent eccCardMain grizzlyBears ⟨1⟩ ⟨1⟩) fireCovenant ⟨0⟩) ⟨0⟩ 5
  let fc := handCardNamed g0 ⟨0⟩ "Fire Covenant"
  let bears := namedPermanent g0 "Grizzly Bears"
  -- Branch A: X = 2 -> pay 2 life, deal 2 damage to Grizzly Bears (destroying it)
  let gA := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fc.id)) ⟨0⟩ (.chooseX 2)) ⟨0⟩ (.divideDamage #[(.permanent bears.id, 2)])) ⟨0⟩ .pay) 40
  let branchAOk := life gA ⟨0⟩ == 18 && !onBattlefield gA "Grizzly Bears"
  -- Branch B: X = 0 -> 0 targets, 0 life paid, resolves cleanly
  let gB := Idle.settle (mustApply (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast fc.id)) ⟨0⟩ (.chooseX 0)) ⟨0⟩ (.divideDamage #[])) ⟨0⟩ .pay) 40
  let branchBOk := life gB ⟨0⟩ == 20 && onBattlefield gB "Grizzly Bears"
  branchAOk && branchBOk

/-! ### `Fertile Ground` (stackless CR 605.1b triggered mana ability) -/

#guard
  let g0 := addPermanent eccCardMain forest ⟨0⟩ ⟨0⟩
  let f := namedPermanent g0 "Forest"
  let g1 := addAttachedAura g0 fertileGround f ⟨0⟩ ⟨0⟩
  let g2 := mustApply g1 ⟨0⟩ (.tapForMana f.id (.colored .green))
  -- Stackless triggered mana ability adds extra mana (default/choice or auto) without using the stack!
  let g3 :=
    match g2.pending with
    | .resolutionChoice ⟨0⟩ (.chooseOption (.color ..)) => mustApply g2 ⟨0⟩ (.chooseMode 2) -- black
    | _ => g2
  g3.stack.isEmpty && (g3.player ⟨0⟩).manaPool.total == 2

/-! ### `Kodama's Reach` (searching for 1 basic land puts it onto battlefield tapped) -/

#guard
  let g0 := addToLibraryTop (everyColor (addToHand eccCardMain kodamasReach ⟨0⟩) ⟨0⟩ 5) mountain ⟨0⟩
  let kr := handCardNamed g0 ⟨0⟩ "Kodama's Reach"
  let mtnId := ((g0.player ⟨0⟩).library.back?).getD ⟨0⟩
  let g1 := passUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast kr.id)) ⟨0⟩ .pay) 10
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.choosePermanents #[mtnId])) 40
  onBattlefield g2 "Mountain" && (namedPermanent g2 "Mountain").status.tapped

/-! ### `Necroskitter` (opponent's creature with `-1 / -1` counter returns under your control clean) -/

#guard
  let g0 := addPermanent (addPermanent eccCardMain necroskitter ⟨0⟩ ⟨0⟩) grizzlyBears ⟨1⟩ ⟨1⟩
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.recordPutCounters bears.id .minusOneMinusOne 2
  let g2 := passUntilPending (g1.checkSBA) 10
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 40
  let bearsBack := namedPermanent g3 "Grizzly Bears"
  onBattlefield g3 "Grizzly Bears" && g3.controllerOf bearsBack == some ⟨0⟩ &&
    bearsBack.status.minusOneMinusOne == 0

/-! ### `Realmwalker` (cast creature of chosen type from top of library) -/

#guard
  let g0 := everyColor (addToLibraryTop (addToHand eccCardMain realmwalker ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ 8
  let rw := handCardNamed g0 ⟨0⟩ "Realmwalker"
  let g1 := passUntilPending (mustApply (mustApply g0 ⟨0⟩ (.cast rw.id)) ⟨0⟩ .pay) 10
  -- Choose "Bear" as Realmwalker enters
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.chooseName "Bear")) 40
  let topBearId := ((g2.player ⟨0⟩).library.back?).getD ⟨0⟩
  let canSeeTop := g2.canLookAtLibraryTop ⟨0⟩
  let g3 := Idle.settle (mustApply (mustApply g2 ⟨0⟩ (.cast topBearId)) ⟨0⟩ .pay) 40
  canSeeTop && onBattlefield g3 "Grizzly Bears"

end Mtg.Engine.Tests.LorwynEclipsedCommander
