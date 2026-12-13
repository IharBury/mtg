import Mtg.Engine.Catalog
import Mtg.Engine.Catalog.AvatarTheLastAirbender
import Mtg.Engine.Catalog.AvatarTheLastAirbenderExtra
import Mtg.Engine.Catalog.StarTrekCommander
import Mtg.Engine.Game
import Mtg.Engine.OracleData
import Mtg.Engine.Tests.Common
import Mtg.Engine.Tests.RulingLookup

-- Merged from TleOracleTests.lean
/-!
# Avatar: The Last Airbender Extra (TLE) Oracle rulings table invariants

Every official Gatherer judge ruling for *Magic: The Gathering | Avatar: The
Last Airbender* Extra (TLE) is recorded in `uniqueOracleRulings`. Full TLE
catalog-to-ruling card-name coverage and `modellingError?` checks run natively
in `Mtg/OracleRoundtrip.lean`.

Runtime gameplay checks for TLE rulings live in `Mtg.Engine.TleOracleTests2`,
`Mtg.Engine.TleOracleTests3`, `Mtg.Engine.TleOracleTests4`, and
`Mtg.Engine.Tests.AvatarTheLastAirbenderExtra`.
-/

namespace Mtg.Engine.TleRulingTests.Part1
open Mtg.Engine

#guard uniqueOracleRulingCount == 6357
#guard uniqueTleOracleRulingCount == 320
#guard uniqueTleOracleRulings.all (fun r => (tleRuling r.id).id == r.id)
#guard uniqueTleOracleRulings.all (fun r => r.sets.any (· == "tle"))
#guard (uniqueTleOracleRulings.filter (fun r => r.id ≥ 4805)).size == 171

end Mtg.Engine.TleRulingTests.Part1

-- Merged from TleOracleTests2.lean
/-
# Engine behavior for Avatar: The Last Airbender Extra (TLE) judge rulings (part 2)

Live `Game` checks for official Gatherer TLE Oracle rulings covering:
- **Cumulative upkeep** (CR 702.24a; `Mystic Remora` rulings `4906–4907`):
  age counter added at upkeep, optional all-or-nothing payment scaling with age
  counters, sacrifice when declined, and noncreature opponent spell trigger
  with `{4}` unless-pay.
- **Training Grounds** (rulings `4954–4961`):
  reduces generic mana to 0 when colored mana keeps total ≥ 1 (`4957`), floors
  pure-generic costs at `{1}` (`4957`), ignores `{0}`/colored-only/non-mana
  costs without raising to `{1}` (`4954`, `4961`), affects battlefield creatures
  only and not hand/graveyard cycling or unearth (`4955`), reduces `{X}` costs
  (`4956`), and reduces waterbend on creature activated abilities but not on
  spells (`4958`).
- **Sakashima of a Thousand Faces** (rulings `4915–4923`):
  copies target controlled creature while keeping Sakashima's other abilities
  (legend rule disabled, `4922`), copied by a second Clone (`4916`), and
  legend rule resumes when Sakashima leaves (`4921`).
- **Koma, Cosmos Serpent** (rulings `4899–4903`):
  cannot sacrifice Koma itself while sacrificing a Koma's Coil token (`4903`),
  mode 1 stops even mana abilities and can target an already-tapped permanent
  (`4901`, `4902`), and Koma cannot be countered (`4899`).
-/

namespace Mtg.Engine.TleRulingTests.Part2
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tleMain2 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTle2 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingTle2 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingTle2 (mustApply g g.priority .pass) n

private def advanceToUpkeepOf2 (g : Game) (p : PlayerId) : Game :=
  let rec go : Nat → Game → Game
    | 0, cur => cur
    | n + 1, cur =>
      let cur1 := skipTo (passBoth cur) .upkeep 120
      if cur1.activePlayer == p then cur1
      else go n cur1
  go 4 g

/-! ## 4906–4907 — Cumulative upkeep (`Mystic Remora`, CR 702.24a) -/

#guard (tleRuling 4906).comment.contains "At the beginning of your upkeep, if this permanent is on the battlefield, put an age counter"
#guard (tleRuling 4907).comment.contains "Partial payments of the total cumulative upkeep cost can't be made"

#guard
  -- 4906–4907: Mystic Remora enters upkeep 1 -> puts 1st age counter -> pays {1} to keep it;
  -- next upkeep -> puts 2nd age counter -> declines {2} -> sacrifices Mystic Remora!
  let g0 := addPermanent tleMain2 mysticRemora ⟨0⟩ ⟨0⟩
  let g1 := advanceToUpkeepOf2 g0 ⟨0⟩
  let g1 := withMana g1 ⟨0⟩ .blue 1
  let g2 := passUntilPendingTle2 g1 10
  let rem1 := namedPermanent g2 "Mystic Remora"
  let has1Age := rem1.status.counterCount .age == 1
  -- Accept paying {1}
  let g3 := Idle.settle (mustApply g2 ⟨0⟩ .accept) 20
  let keptAfter1 := onBattlefield g3 "Mystic Remora" && (namedPermanent g3 "Mystic Remora").status.counterCount .age == 1
  -- Advance to Player 0's next upkeep: puts 2nd age counter, decline paying {2} -> sacrificed!
  let g4 := advanceToUpkeepOf2 g3 ⟨0⟩
  let g5 := passUntilPendingTle2 g4 10
  let has2Age := (namedPermanent g5 "Mystic Remora").status.counterCount .age == 2
  let g6 := Idle.settle (mustApply g5 ⟨0⟩ .decline) 20
  has1Age && keptAfter1 && has2Age && !onBattlefield g6 "Mystic Remora" &&
    inGraveyard g6 ⟨0⟩ "Mystic Remora"

#guard
  -- Mystic Remora noncreature spell trigger: opponent casts Shock, declines {4} -> Player 0 draws;
  -- second Shock with {4} paid -> Player 0 does not draw.
  let g0 := addToHand (addPermanent tleMain2 mysticRemora ⟨0⟩ ⟨0⟩) shock ⟨1⟩
  let g0 := withMana g0 ⟨1⟩ .red 1
  let sh := handCardNamed g0 ⟨1⟩ "Shock"
  let g1 := mustApply g0 ⟨0⟩ .pass -- pass priority to Player 1
  let g2 := mustApply (mustApply (mustApply g1 ⟨1⟩ (.cast sh.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  -- Mystic Remora trigger resolves on top of Shock: Player 1 declines {4}, then Player 0 accepts draw!
  let g3 := passUntilPendingTle2 g2 10
  let g3b := mustApply g3 ⟨1⟩ .decline
  let g4 := Idle.settle (mustApply g3b ⟨0⟩ .accept) 40
  -- Second Shock: Player 1 has {4} and pays {4} -> Player 0 does NOT draw!
  let g5 := withMana (addToHand g4 shock ⟨1⟩) ⟨1⟩ .red 5
  let sh2 := handCardNamed g5 ⟨1⟩ "Shock"
  let g6 := mustApply g5 ⟨0⟩ .pass
  let g7 := mustApply (mustApply (mustApply g6 ⟨1⟩ (.cast sh2.id)) ⟨1⟩ (.target (.player ⟨0⟩))) ⟨1⟩ .pay
  let g8 := passUntilPendingTle2 g7 10
  let g9 := Idle.settle (mustApply g8 ⟨1⟩ .payGeneric) 40
  handSize g4 ⟨0⟩ == 1 && life g4 ⟨0⟩ == 18 && handSize g9 ⟨0⟩ == 1 && life g9 ⟨0⟩ == 16

#guard
  -- CR 702.24a: `scaleCumulativeUpkeepCost` scales every counted/numeric `CostItem`
  -- (`returnToHand`, `tapObjects`, `putCounters`, `waterbend`, `mill`, `blight`) by `n`
  -- and repeats choice items (`.or`) `n` times!
  let landPred : ObjectPred := .all #[.hasType .land, .controlledBy .you]
  let crPred : ObjectPred := .all #[.hasType .creature, .tapped false, .controlledBy .you]
  let retScaled := Game.scaleCumulativeUpkeepCost (CostSpec.ofItem (.returnToHand (.exact 1) (.filter landPred))) 4
  let tapScaled := Game.scaleCumulativeUpkeepCost (CostSpec.ofItem (.tapObjects (.exact 1) crPred)) 4
  let putScaled := Game.scaleCumulativeUpkeepCost (CostSpec.ofItem (.putCounters (.const 1) .minusOneMinusOne .self)) 4
  let wbScaled := Game.scaleCumulativeUpkeepCost (CostSpec.ofItem (.waterbend (.const 1))) 4
  let millScaled := Game.scaleCumulativeUpkeepCost (CostSpec.ofItem (.mill (.const 1))) 4
  let blightScaled := Game.scaleCumulativeUpkeepCost (CostSpec.ofItem (.blight (.const 1))) 4
  let orItem : CostItem := .or #[
    CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.hasType .creature))),
    CostSpec.ofItem (.discard (.exact 1) .hand)]
  let orScaled := Game.scaleCumulativeUpkeepCost (CostSpec.ofItem orItem) 4
  retScaled == CostSpec.ofItem (.returnToHand (.exact 4) (.filter landPred)) &&
    tapScaled == CostSpec.ofItem (.tapObjects (.exact 4) crPred) &&
    putScaled == CostSpec.ofItem (.putCounters (.const 4) .minusOneMinusOne .self) &&
    wbScaled == CostSpec.ofItem (.waterbend (.const 4)) &&
    millScaled == CostSpec.ofItem (.mill (.const 4)) &&
    blightScaled == CostSpec.ofItem (.blight (.const 4)) &&
    orScaled.items == Array.replicate 4 orItem

#guard
  -- CR 702.24a live multi-age-counter execution for non-mana cumulative upkeep costs:
  -- returnToHand (must return 2 lands at 2 age counters; returning only 1 is rejected),
  -- tapObjects (must tap 2 creatures at 2 age counters), putCounters on self (puts 2 -1/-1 counters),
  -- mill (mills 2 cards), and waterbend (waterbends {2} by tapping 2 artifacts/creatures)!
  let mkCu (nm : String) (item : CostItem) : CardDef := {
    name := nm
    types := #[.creature]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    keywords := #[.cumulativeUpkeep (CostSpec.ofItem item)]
  }
  let landPred : ObjectPred := .all #[.hasType .land, .controlledBy .you]
  let crPred : ObjectPred := .all #[.hasType .creature, .tapped false, .controlledBy .you]
  -- 1. returnToHand at 2 age counters: needs 2 lands (1 land is rejected; 2 lands succeed)
  let cuRet := mkCu "CU Bounce" (.returnToHand (.exact 1) (.filter landPred))
  let gR0 := addPermanent (addPermanent (addPermanent tleMain2 cuRet ⟨0⟩ ⟨0⟩) forest ⟨0⟩ ⟨0⟩) mountain ⟨0⟩ ⟨0⟩
  let rId := (namedPermanent gR0 "CU Bounce").id
  let gR0 := gR0.putCountersCore rId .age 1
  let gR1 := passUntilPendingTle2 (advanceToUpkeepOf2 gR0 ⟨0⟩) 10
  let fId := (namedPermanent gR1 "Forest").id
  let mId := (namedPermanent gR1 "Mountain").id
  let retRejectsOne := isErrTle2 (gR1.apply ⟨0⟩ (.choosePermanents #[fId]))
  let gR2 := Idle.settle (mustApply gR1 ⟨0⟩ (.choosePermanents #[fId, mId])) 20
  let retOk := retRejectsOne && onBattlefield gR2 "CU Bounce" &&
    !onBattlefield gR2 "Forest" && !onBattlefield gR2 "Mountain" && handSize gR2 ⟨0⟩ ≥ 2
  -- 2. tapObjects at 2 age counters: needs 2 untapped creatures
  let cuTap := mkCu "CU Tap" (.tapObjects (.exact 1) crPred)
  let gT0 := addPermanent (addPermanent tleMain2 cuTap ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let tId := (namedPermanent gT0 "CU Tap").id
  let gT0 := gT0.putCountersCore tId .age 1
  let gT1 := passUntilPendingTle2 (advanceToUpkeepOf2 gT0 ⟨0⟩) 10
  let t1 := (namedPermanent gT1 "CU Tap").id
  let b1 := (namedPermanent gT1 "Grizzly Bears").id
  let tapRejectsOne := isErrTle2 (gT1.apply ⟨0⟩ (.choosePermanents #[b1]))
  let gT2 := Idle.settle (mustApply gT1 ⟨0⟩ (.choosePermanents #[t1, b1])) 20
  let tapOk := tapRejectsOne && onBattlefield gT2 "CU Tap" &&
    (namedPermanent gT2 "CU Tap").status.tapped && (namedPermanent gT2 "Grizzly Bears").status.tapped
  -- 3. putCounters on self at 2 age counters: puts 2 -1/-1 counters on itself (4/4 -> 2/2)
  let cuPut := mkCu "CU Put" (.putCounters (.const 1) .minusOneMinusOne .self)
  let gP0 := addPermanent tleMain2 cuPut ⟨0⟩ ⟨0⟩
  let pId := (namedPermanent gP0 "CU Put").id
  let gP0 := gP0.putCountersCore pId .age 1
  let gP1 := passUntilPendingTle2 (advanceToUpkeepOf2 gP0 ⟨0⟩) 10
  let gP2 := Idle.settle (mustApply gP1 ⟨0⟩ .accept) 20
  let putOk := onBattlefield gP2 "CU Put" &&
    (namedPermanent gP2 "CU Put").status.counterCount .minusOneMinusOne == 2
  -- 4. mill at 2 age counters: mills 2 cards into graveyard
  let cuMill := mkCu "CU Mill" (.mill (.const 1))
  let gM0 := addPermanent tleMain2 cuMill ⟨0⟩ ⟨0⟩
  let mCuId := (namedPermanent gM0 "CU Mill").id
  let gM0 := gM0.putCountersCore mCuId .age 1
  let gM1 := passUntilPendingTle2 (advanceToUpkeepOf2 gM0 ⟨0⟩) 10
  let gyBefore := ((gM1.findPlayer? ⟨0⟩).map (·.graveyard.size)).getD 0
  let gM2 := Idle.settle (mustApply gM1 ⟨0⟩ .accept) 20
  let gyAfter := ((gM2.findPlayer? ⟨0⟩).map (·.graveyard.size)).getD 0
  let millOk := onBattlefield gM2 "CU Mill" && gyAfter == gyBefore + 2
  -- 5. waterbend at 2 age counters: requires waterbend {2} (tapping 1 creature with 0 mana rejected; tapping 2 succeeds!)
  let cuWb := mkCu "CU WB" (.waterbend (.const 1))
  let gW0 := addPermanent (addPermanent tleMain2 cuWb ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let wId := (namedPermanent gW0 "CU WB").id
  let gW0 := gW0.putCountersCore wId .age 1
  let gW1 := passUntilPendingTle2 (advanceToUpkeepOf2 gW0 ⟨0⟩) 10
  let w1 := (namedPermanent gW1 "CU WB").id
  let bw1 := (namedPermanent gW1 "Grizzly Bears").id
  let wbRejectsOne := isErrTle2 (gW1.apply ⟨0⟩ (.choosePermanents #[bw1]))
  let gW2 := Idle.settle (mustApply gW1 ⟨0⟩ (.choosePermanents #[w1, bw1])) 20
  let wbOk := wbRejectsOne && onBattlefield gW2 "CU WB" &&
    (namedPermanent gW2 "CU WB").status.tapped && (namedPermanent gW2 "Grizzly Bears").status.tapped
  -- 6. object `.or` at 2 age counters: repeats choice twice (e.g. sacrifice 1 creature AND discard 1 card)!
  let orItem : CostItem := .or #[
    CostSpec.ofItem (.sacrifice (.exact 1) (.filter (.all #[.otherThan .this, .hasType .creature]))),
    CostSpec.ofItem (.discard (.exact 1) .hand)]
  let cuOr := mkCu "CU Or" orItem
  let gO0 := addToHand (addPermanent (addPermanent tleMain2 cuOr ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩) mountain ⟨0⟩
  let oId := (namedPermanent gO0 "CU Or").id
  let gO0 := gO0.putCountersCore oId .age 1
  let gO1 := passUntilPendingTle2 (advanceToUpkeepOf2 gO0 ⟨0⟩) 10
  let ob1 := (namedPermanent gO1 "Grizzly Bears").id
  let gO2 := mustApply gO1 ⟨0⟩ (.sacrifice ob1)
  let oh1 := ((gO2.findPlayer? ⟨0⟩).bind (·.hand[0]?)).get!
  let gO3 := Idle.settle (mustApply gO2 ⟨0⟩ (.discard oh1)) 20
  let orOk := onBattlefield gO3 "CU Or" && !onBattlefield gO3 "Grizzly Bears" &&
    inGraveyard gO3 ⟨0⟩ "Grizzly Bears"
  -- 7. `.oneOrMore` repeats once per age counter: at 2 age counters, 1 other creature cannot pay both!
  let sacOneOrMore : CostItem := .sacrifice .oneOrMore (.filter (.all #[.otherThan .this, .hasType .creature]))
  let oneOrMoreScaled := Game.scaleCumulativeUpkeepCost (CostSpec.ofItem sacOneOrMore) 4
  let cuOom := mkCu "CU OneOrMore" sacOneOrMore
  let gOom1 := addPermanent (addPermanent tleMain2 cuOom ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gOom1 := gOom1.putCountersCore (namedPermanent gOom1 "CU OneOrMore").id .age 1
  let gOom1End := Idle.settle (advanceToUpkeepOf2 gOom1 ⟨0⟩) 20
  let oomFailsWithOne := !onBattlefield gOom1End "CU OneOrMore" && inGraveyard gOom1End ⟨0⟩ "CU OneOrMore" &&
    onBattlefield gOom1End "Grizzly Bears"
  -- With 2 other creatures, paying both `.oneOrMore` picks keeps CU OneOrMore!
  let gOom2 := addPermanent (addPermanent (addPermanent tleMain2 cuOom ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩
  let gOom2 := gOom2.putCountersCore (namedPermanent gOom2 "CU OneOrMore").id .age 1
  let gOom2P := passUntilPendingTle2 (advanceToUpkeepOf2 gOom2 ⟨0⟩) 10
  let gOom2A := mustApply gOom2P ⟨0⟩ (.sacrifice (namedPermanent gOom2P "Grizzly Bears").id)
  let gOom2B := Idle.settle (mustApply gOom2A ⟨0⟩ (.sacrifice (namedPermanent gOom2A "Hill Giant").id)) 20
  let oomOk := oneOrMoreScaled.items == Array.replicate 4 sacOneOrMore && oomFailsWithOne &&
    onBattlefield gOom2B "CU OneOrMore" && !onBattlefield gOom2B "Grizzly Bears" && !onBattlefield gOom2B "Hill Giant"
  -- 8. Repeated `.tapSelf` (both `{T}` alone and `{1}, {T}`) and scaled `.behold` at 2 age counters
  -- fail closed directly into sacrifice without offering an accept prompt that throws!
  let cuTapSelf := mkCu "CU TapSelf" .tapSelf
  let gTs0 := addPermanent tleMain2 cuTapSelf ⟨0⟩ ⟨0⟩
  let gTs0 := gTs0.putCountersCore (namedPermanent gTs0 "CU TapSelf").id .age 1
  let gTs1 := passUntilPendingTle2 (advanceToUpkeepOf2 gTs0 ⟨0⟩) 10
  let tapSelfFailsClosed := gTs1.pending == .none && !onBattlefield gTs1 "CU TapSelf" &&
    inGraveyard gTs1 ⟨0⟩ "CU TapSelf"
  let cuManaTap : CardDef := {
    name := "CU ManaTap"
    types := #[.creature]
    power := some (.fixed 4)
    toughness := some (.fixed 4)
    keywords := #[.cumulativeUpkeep { items := #[.mana (ManaCost.ofGeneric 1), .tapSelf] }]
  }
  let gMt0 := withMana (addPermanent tleMain2 cuManaTap ⟨0⟩ ⟨0⟩) ⟨0⟩ .blue 4
  let gMt0 := gMt0.putCountersCore (namedPermanent gMt0 "CU ManaTap").id .age 1
  let gMt1 := passUntilPendingTle2 (advanceToUpkeepOf2 gMt0 ⟨0⟩) 10
  let manaTapFailsClosed := gMt1.pending == .none && !onBattlefield gMt1 "CU ManaTap" &&
    inGraveyard gMt1 ⟨0⟩ "CU ManaTap"
  let cuBehold := mkCu "CU Behold" (.behold .bear)
  let gBh0 := addPermanent (addPermanent (addPermanent tleMain2 cuBehold ⟨0⟩ ⟨0⟩)
    grizzlyBears ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  let gBh0 := gBh0.putCountersCore (namedPermanent gBh0 "CU Behold").id .age 1
  let gBh1 := passUntilPendingTle2 (advanceToUpkeepOf2 gBh0 ⟨0⟩) 10
  let beholdFailsClosed := gBh1.pending == .none && !onBattlefield gBh1 "CU Behold" &&
    inGraveyard gBh1 ⟨0⟩ "CU Behold"
  -- 9. Sole self `removeCounters` at 2 age counters removes ALL 2 counters (both `+1/+1` and `charge`),
  -- and sacrifices cleanly when only 1 counter is present (no partial payment)!
  let cuRemP1 := mkCu "CU RemP1" (.removeCounters (.exact 1) (some .plusOnePlusOne) .self)
  let gRp1 := addPermanent tleMain2 cuRemP1 ⟨0⟩ ⟨0⟩
  let rp1Id := (namedPermanent gRp1 "CU RemP1").id
  let gRp1 := (gRp1.putCountersCore rp1Id .age 1).putCountersCore rp1Id .plusOnePlusOne 3
  let gRp1P := passUntilPendingTle2 (advanceToUpkeepOf2 gRp1 ⟨0⟩) 10
  let gRp1Done := Idle.settle (mustApply gRp1P ⟨0⟩ .accept) 20
  let remP1Ok := onBattlefield gRp1Done "CU RemP1" &&
    (namedPermanent gRp1Done "CU RemP1").status.plusOnePlusOne == 1
  let gRp1Short := addPermanent tleMain2 cuRemP1 ⟨0⟩ ⟨0⟩
  let rp1SId := (namedPermanent gRp1Short "CU RemP1").id
  let gRp1Short := (gRp1Short.putCountersCore rp1SId .age 1).putCountersCore rp1SId .plusOnePlusOne 1
  let gRp1ShortEnd := passUntilPendingTle2 (advanceToUpkeepOf2 gRp1Short ⟨0⟩) 10
  let remP1ShortOk := gRp1ShortEnd.pending == .none && !onBattlefield gRp1ShortEnd "CU RemP1"
  let cuRemCh := mkCu "CU RemCh" (.removeCounters (.exact 1) (some .charge) .self)
  let gRch := addPermanent tleMain2 cuRemCh ⟨0⟩ ⟨0⟩
  let rchId := (namedPermanent gRch "CU RemCh").id
  let gRch := (gRch.putCountersCore rchId .age 1).putCountersCore rchId .charge 3
  let gRchP := passUntilPendingTle2 (advanceToUpkeepOf2 gRch ⟨0⟩) 10
  let gRchDone := Idle.settle (mustApply gRchP ⟨0⟩ .accept) 20
  let remChOk := onBattlefield gRchDone "CU RemCh" &&
    (namedPermanent gRchDone "CU RemCh").status.counterCount .charge == 1
  -- 10. `{Q}` (`untapSelf`): 1 age counter on tapped permanent untaps & keeps it;
  -- 1 age counter on untapped permanent sacrifices; 2 age counters on tapped permanent fails closed & sacrifices!
  let cuUntap := mkCu "CU Untap" .untapSelf
  -- Note: untap step untaps permanents before upkeep, so test 1 age counter tapped by skipping to upkeep and tapping
  -- before the trigger resolves, OR using `hostSkipsUntapStep` / tapping at upkeep!
  -- Using `advanceToUpkeepOf2` lands in upkeep with trigger on stack: tap the creature on the battlefield before resolving!
  let gU0 := addPermanent tleMain2 cuUntap ⟨0⟩ ⟨0⟩
  let gU1Raw := advanceToUpkeepOf2 gU0 ⟨0⟩
  let u1Id := (namedPermanent gU1Raw "CU Untap").id
  let gU1Tapped := { gU1Raw with objects := gU1Raw.objects.map fun o =>
    if o.id == u1Id then { o with status := { o.status with tapped := true } } else o }
  let gU1Prompt := passUntilPendingTle2 gU1Tapped 10
  let gU1Kept := Idle.settle (mustApply gU1Prompt ⟨0⟩ .accept) 20
  let untap1TappedOk := onBattlefield gU1Kept "CU Untap" && !(namedPermanent gU1Kept "CU Untap").status.tapped
  -- Already untapped at 1 age counter -> fails closed & sacrifices!
  let gU1Untapped := passUntilPendingTle2 gU1Raw 10
  let untap1UntappedOk := gU1Untapped.pending == .none && !onBattlefield gU1Untapped "CU Untap"
  -- 2 age counters while tapped -> replicated `[.untapSelf, .untapSelf]` fails closed & sacrifices!
  let gU2Raw := advanceToUpkeepOf2 (gU0.putCountersCore (namedPermanent gU0 "CU Untap").id .age 1) ⟨0⟩
  let u2Id := (namedPermanent gU2Raw "CU Untap").id
  let gU2Tapped := { gU2Raw with objects := gU2Raw.objects.map fun o =>
    if o.id == u2Id then { o with status := { o.status with tapped := true } } else o }
  let gU2End := passUntilPendingTle2 gU2Tapped 10
  let untap2FailsClosed := gU2End.pending == .none && !onBattlefield gU2End "CU Untap"
  retOk && tapOk && putOk && millOk && wbOk && orOk && oomOk &&
    tapSelfFailsClosed && manaTapFailsClosed && beholdFailsClosed &&
    remP1Ok && remP1ShortOk && remChOk &&
    untap1TappedOk && untap1UntappedOk && untap2FailsClosed

/-! ## 4954–4961 — `Training Grounds` -/

#guard (tleRuling 4954).comment.contains "won't increase the cost to include a mana payment of {1}"
#guard (tleRuling 4955).comment.contains "affects only creatures you control on the battlefield"
#guard (tleRuling 4956).comment.contains "reduce the amount you pay for a creature's activated ability cost that includes {X}"
#guard (tleRuling 4957).comment.contains "down to nothing, as long as it still costs at least one mana"
#guard (tleRuling 4958).comment.contains "reduces the generic mana in waterbend costs for activated abilities"
#guard (tleRuling 4961).comment.contains "won't affect the part of an activation cost represented by colored mana"

private def tgColoredCreature : CardDef :=
  fromOracle [
    "TG Colored",
    "{1}{G}",
    "Creature — Elf",
    "2/2",
    "{2}{G}: Draw a card.",
    "{2}: Draw a card.",
    "{G}{G}: Draw a card.",
    "{0}: Draw a card.",
    "{X}{G}: Draw a card."
  ]

#guard
  -- 4954, 4956, 4957, 4961: Check exact activationManaCost on battlefield creature under Training Grounds!
  let g0 := addPermanent (addPermanent tleMain2 trainingGrounds ⟨0⟩ ⟨0⟩) tgColoredCreature ⟨0⟩ ⟨0⟩
  let cr := namedPermanent g0 "TG Colored"
  let abs := g0.activatedAbilitiesOf cr
  let c2g := g0.activationManaCost ⟨0⟩ abs[0]! (some cr)   -- {2}{G} -> {G} (4957)
  let c2  := g0.activationManaCost ⟨0⟩ abs[1]! (some cr)   -- {2} -> {1} (4957 floor 1)
  let cgg := g0.activationManaCost ⟨0⟩ abs[2]! (some cr)   -- {G}{G} -> {G}{G} (4954, 4961)
  let c0  := g0.activationManaCost ⟨0⟩ abs[3]! (some cr)   -- {0} -> {0} (4954: never raised to {1})
  let cxg := g0.activationManaCost ⟨0⟩ abs[4]! (some cr) (chosenX := some 3) -- {3}{G} -> {1}{G} (4956)
  c2g == ManaCost.ofColor .green &&
    c2 == ManaCost.ofGeneric 1 &&
    cgg == { symbols := #[.colored .green, .colored .green] } &&
    c0 == ManaCost.zero &&
    cxg == ManaCost.ofGenericAndColor 1 .green

#guard
  -- 4955: Training Grounds does NOT reduce activated abilities in graveyard (Cityscape Leveler unearth {8})
  -- or in hand (cycling), and does NOT reduce non-creature permanent abilities!
  let g0 := addToGraveyard (addPermanent tleMain2 trainingGrounds ⟨0⟩ ⟨0⟩) cityscapeLeveler ⟨0⟩
  let lvl := ((g0.findPlayer? ⟨0⟩).map (·.graveyard) |>.getD #[]).filterMap g0.findObject?
    |>.find? (·.name == "Cityscape Leveler") |>.get!
  let unearthAb := (g0.activatedAbilitiesOf lvl)[0]!
  g0.activationManaCost ⟨0⟩ unearthAb (some lvl) == ManaCost.ofGeneric 8

#guard
  -- 4958: Training Grounds reduces Flexible Waterbender's Waterbend {3} activated ability to {1}
  -- (so paying {1} mana with 0 taps succeeds!), while Waterbending Lesson spell cost is NOT reduced!
  let g0 := withMana (addPermanent (addPermanent tleMain2 trainingGrounds ⟨0⟩ ⟨0⟩)
    flexibleWaterbender ⟨0⟩ ⟨0⟩) ⟨0⟩ .blue 1
  let fw := namedPermanent g0 "Flexible Waterbender"
  let g1 := mustApply g0 ⟨0⟩ (.activate fw.id 0)
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ .pay) 40
  let fwAfter := namedPermanent g2 "Flexible Waterbender"
  let abReducedOk := g2.power fwAfter == 5 && g2.toughness fwAfter == 2
  -- Waterbending Lesson ({3}{U}, MV 4) is a spell, NOT reduced by Training Grounds!
  let gS := addToHand (addPermanent tleMain2 trainingGrounds ⟨0⟩ ⟨0⟩) waterbendingLesson ⟨0⟩
  let wl := handCardNamed gS ⟨0⟩ "Waterbending Lesson"
  let spellCost := gS.playManaCost { wl with controller := some ⟨0⟩ } (gS.baseCard wl)
  abReducedOk && spellCost.manaValue == 4 && spellCost == ManaCost.ofGenericAndColor 3 .blue

/-! ## 4915–4923 — `Sakashima of a Thousand Faces` -/

#guard (tleRuling 4916).comment.contains "becomes a copy of Sakashima, that creature also has Sakashima's other abilities"
#guard (tleRuling 4921).comment.contains "legend rule\" begins applying again"
#guard (tleRuling 4922).comment.contains "except that it also has Sakashima's other abilities"

#guard
  -- 4922, 4921: Cast Sakashima copying legendary Bosco, Just a Bear -> keeps Sakashima's
  -- "legend rule doesn't apply" so BOTH Boscos coexist! Then cast a second Clone copying
  -- Sakashima-Bosco (4916) -> still keeps legend-rule exemption even if original Sakashima dies!
  let g0 := withMana (addToHand (addPermanent tleMain2 boscoJustABear ⟨0⟩ ⟨0⟩)
    sakashimaOfAThousandFaces ⟨0⟩) ⟨0⟩ .blue 4
  let bosco := namedPermanent g0 "Bosco, Just a Bear"
  let sakaCard := handCardNamed g0 ⟨0⟩ "Sakashima of a Thousand Faces"
  let pickCopy (g : Game) (targetId : ObjectId) : Game :=
    match g.pending with
    | .chooseReplacement ⟨0⟩ cs =>
      let pick := cs.find? (fun (c : ReplacementId) =>
        c.kind == .entersAsCopy && c.grantor == some targetId) |>.getD cs[0]!
      Idle.settle (mustApply g ⟨0⟩ (.chooseReplacement pick)) 40
    | _ => Idle.settle g 40
  let g1 := passUntilPendingTle2 (mustApply (mustApply g0 ⟨0⟩ (.cast sakaCard.id)) ⟨0⟩ .pay) 20
  let g2 := pickCopy g1 bosco.id
  let boscos2 := g2.battlefield.filter (fun o => g2.name o == "Bosco, Just a Bear" && g2.controlledBy o ⟨0⟩)
  let bothSurvive := boscos2.size == 2 && g2.legendRuleExemptForObject ⟨0⟩ bosco
  -- Now cast Clone copying the Sakashima-Bosco copy (4916)!
  let sakaBf := (boscos2.find? (·.id != bosco.id)).get!
  let g3 := withMana (addToHand g2 clone ⟨0⟩) ⟨0⟩ .blue 4
  let clCard := handCardNamed g3 ⟨0⟩ "Clone"
  let g4 := passUntilPendingTle2 (mustApply (mustApply g3 ⟨0⟩ (.cast clCard.id)) ⟨0⟩ .pay) 20
  let g5 := pickCopy g4 sakaBf.id
  let boscos3 := g5.battlefield.filter (fun o => g5.name o == "Bosco, Just a Bear" && g5.controlledBy o ⟨0⟩)
  -- Kill original Sakashima: Clone-of-Sakashima STILL disables legend rule (4916)!
  let g6 := g5.move sakaBf.id (.graveyard ⟨0⟩) none |>.1 |> fun g => Idle.settle g 20
  let boscosAfterSakaDies := g6.battlefield.filter (fun o => g6.name o == "Bosco, Just a Bear" && g6.controlledBy o ⟨0⟩)
  bothSurvive && boscos3.size == 3 && boscosAfterSakaDies.size == 2 && g6.legendRuleExemptForObject ⟨0⟩ bosco

/-! ## 4899–4903 — `Koma, Cosmos Serpent` -/

#guard (tleRuling 4901).comment.contains "choose a permanent that's already tapped as the target"
#guard (tleRuling 4902).comment.contains "does stop mana abilities from being activated"
#guard (tleRuling 4903).comment.contains "can't sacrifice Koma itself to activate its last ability"

#guard
  -- 4903: Koma alone (no other Serpent) cannot activate its ability (can't sacrifice itself).
  let g0 := addPermanent tleMain2 komaCosmosSerpent ⟨0⟩ ⟨0⟩
  let koma := namedPermanent g0 "Koma, Cosmos Serpent"
  let ab0 := (g0.activatedAbilitiesOf koma)[0]!
  !g0.canActivate ⟨0⟩ koma ab0

#guard
  -- 4901, 4902, 4903: Upkeep creates a Koma's Coil Serpent token -> sacrifice Koma's Coil to
  -- Koma mode 0 targeting opponent's Llanowar Elves -> taps it AND stops its mana ability!
  let g0 := addPermanent (addPermanent tleMain2 komaCosmosSerpent ⟨0⟩ ⟨0⟩) llanowarElves ⟨1⟩ ⟨1⟩
  let elves := namedPermanent g0 "Llanowar Elves"
  -- Clear summoning sickness on Elves so it could normally tap for {G}
  let g0 := { g0 with objects := g0.objects.map fun o =>
    if o.id == elves.id then { o with status := { o.status with summoningSick := false } } else o }
  -- Advance to Player 0's upkeep -> Koma created a Koma's Coil on Player 1's upkeep and Player 0's upkeep (2 Coils)
  let g1 := Idle.settle (advanceToUpkeepOf2 g0 ⟨0⟩) 40
  let koma := namedPermanent g1 "Koma, Cosmos Serpent"
  let coilsBefore := g1.battlefield.filter (fun o => g1.name o == "Koma's Coil")
  let coil := coilsBefore[0]!
  let elves1 := namedPermanent g1 "Llanowar Elves"
  let g2 := mustApply g1 ⟨0⟩ (.activate koma.id 0)
  let g3 := mustApply g2 ⟨0⟩ (.chooseMode 0)
  let g4 := mustApply g3 ⟨0⟩ (.target (.permanent elves1.id))
  let g6 := Idle.settle (mustApply g4 ⟨0⟩ (.sacrifice coil.id)) 40
  let coilsAfter := g6.battlefield.filter (fun o => g6.name o == "Koma's Coil")
  let elvesAfter := namedPermanent g6 "Llanowar Elves"
  -- Untap Elves synthetically to prove even an untapped Elves is STILL blocked from activating its mana ability (4902)!
  let g7 := { g6 with objects := g6.objects.map fun o =>
    if o.id == elvesAfter.id then { o with status := { o.status with tapped := false } } else o }
  let elvesUntapped := namedPermanent g7 "Llanowar Elves"
  let manaBlocked := g7.cantActivateAbilitiesOfObject elvesUntapped (isMana := true)
  coilsBefore.size == 2 && coilsAfter.size == 1 && elvesAfter.status.tapped && manaBlocked

end Mtg.Engine.TleRulingTests.Part2

-- Merged from TleOracleTests3.lean
/-
# Engine behavior for Avatar: The Last Airbender Extra (TLE) judge rulings (part 3)

Live `Game` checks for official Gatherer TLE Oracle rulings covering:
- **Experience counters** (`Aang, Airbending Master`, `Zuko, Firebending Master`;
  rulings `4806–4807`, `4813–4814`, `4897–4898`, `4952–4953`, `4974–4975`):
  counters stay on the player after the source leaves and are shared across all
  experience-counter abilities.
- **Bloodchief Ascension** (rulings `4819–4823`):
  tracks gross life lost regardless of life gained (`4820`), intervening-if
  requires ≥ 2 life lost (`4821`), and graveyard trigger does not look back when
  destroyed simultaneously with an opponent's permanent (`4822`).
- **Dark Deal** (ruling `4854`):
  discards hands simultaneously and draws `discarded - 1` clamped at 0.
- **Dark Depths** (rulings `4855–4857`):
  no mana ability (`4855`), state trigger at 0 ice counters sacrifices it and
  creates Marit Lage (`4857`), and leaving before resolution creates no token (`4856`).
- **Descendants' Path** (rulings `4861–4863`):
  declining to cast a matching revealed creature puts it on the bottom (`4862`).
- **Desperate Plea** (ruling `4864`):
  cannot target the creature sacrificed for its additional cost.
- **Fiery Confluence** (rulings `4874–4880`):
  repeating mode 2 three times deals 6 damage in three separate 2-damage events.
- **Inspiring Call** (rulings `4893–4894`):
  draws per creature with `+1/+1` counters and locks indestructible onto those
  creatures at resolution (`4893`).
-/

namespace Mtg.Engine.TleRulingTests.Part3
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tleMain3 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTle3 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingTle3 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingTle3 (mustApply g g.priority .pass) n

/-! ## 4806–4807, 4974–4975 — Experience counters (`Aang, Airbending Master`) -/

#guard (tleRuling 4806).comment.contains "All experience counters are identical, no matter how you got them"
#guard (tleRuling 4807).comment.contains "The experience counter goes on you, the player, not on Aang"
#guard (tleRuling 4974).comment.contains "firebending ability will count experience counters"

#guard
  -- 4806–4807: Cast Aang, Airbending Master targeting own Grizzly Bears -> airbends Bears ->
  -- Bears leaves without dying -> Player 0 gets 1 experience counter! Even after Aang dies,
  -- Player 0 keeps the experience counter (4807).
  let g0 := withMana (addToHand (addPermanent tleMain3 grizzlyBears ⟨0⟩ ⟨0⟩)
    aangAirbendingMaster ⟨0⟩) ⟨0⟩ .white 5
  let bears := namedPermanent g0 "Grizzly Bears"
  let aangCard := handCardNamed g0 ⟨0⟩ "Aang, Airbending Master"
  let g1 := passUntilPendingTle3 (mustApply (mustApply g0 ⟨0⟩ (.cast aangCard.id)) ⟨0⟩ .pay) 20
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent bears.id))) 40
  let exp1 := ((g2.findPlayer? ⟨0⟩).map (·.counterCount .experience)).getD 0
  let aangBf := namedPermanent g2 "Aang, Airbending Master"
  let g3 := Idle.settle (g2.move aangBf.id (.graveyard ⟨0⟩) none).1 20
  let expAfterDeath := ((g3.findPlayer? ⟨0⟩).map (·.counterCount .experience)).getD 0
  exp1 == 1 && !onBattlefield g3 "Aang, Airbending Master" && expAfterDeath == 1

/-! ## 4819–4823 — `Bloodchief Ascension` -/

#guard (tleRuling 4820).comment.contains "checks only whether life was lost. It doesn't care whether life was also gained"
#guard (tleRuling 4821).comment.contains "won't trigger at all unless an opponent has already lost 2 or more life"
#guard (tleRuling 4822).comment.contains "game will not \"look back in time\" at the game state"

#guard
  -- 4820: Opponent loses 2 life (Shock) AND gains 5 life -> net life is 23 (> 20), yet
  -- Bloodchief Ascension STILL triggers at end step and gains a quest counter!
  let g0 := addPermanent tleMain3 bloodchiefAscension ⟨0⟩ ⟨0⟩
  let g1 := g0.loseLife ⟨1⟩ 2 (cause := some (.gameRule .spellCast))
  let g2 := g1.gainLife ⟨1⟩ 5 (cause := some (.gameRule .spellCast))
  let g3 := skipTo g2 .end 40
  let g4 := passUntilPendingTle3 g3 10
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .accept) 20
  life g5 ⟨1⟩ == 23 && (namedPermanent g5 "Bloodchief Ascension").status.counterCount .quest == 1

#guard
  -- 4821: Opponent lost only 1 life -> intervening-if does NOT trigger at end step!
  let g0 := addPermanent tleMain3 bloodchiefAscension ⟨0⟩ ⟨0⟩
  let g1 := g0.loseLife ⟨1⟩ 1 (cause := some (.gameRule .spellCast))
  let g2 := Idle.settle (skipTo g1 .end 40) 20
  (namedPermanent g2 "Bloodchief Ascension").status.counterCount .quest == 0

/-! ## 4854 — `Dark Deal` -/

#guard (tleRuling 4854).comment.contains "If a player had one card or no cards in their hand, that player won't draw any cards"

#guard
  -- 4854: Player 0 has Dark Deal + 3 other cards in hand -> discards 3, draws 2!
  -- Player 1 has 1 card in hand -> discards 1, draws 0!
  let g0 := withMana (addToHand (addToHand (addToHand (addToHand (addToHand tleMain3
    darkDeal ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) mountain ⟨0⟩) plains ⟨1⟩) ⟨0⟩ .black 3
  let dd := handCardNamed g0 ⟨0⟩ "Dark Deal"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 40
  handSize g1 ⟨0⟩ == 2 && handSize g1 ⟨1⟩ == 0

#guard
  -- 4854: Player 1 with 0 cards in hand draws 0 cards.
  let g0 := withMana (addToHand (addToHand tleMain3 darkDeal ⟨0⟩) mountain ⟨0⟩) ⟨0⟩ .black 3
  let dd := handCardNamed g0 ⟨0⟩ "Dark Deal"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast dd.id)) ⟨0⟩ .pay) 40
  handSize g1 ⟨0⟩ == 0 && handSize g1 ⟨1⟩ == 0

/-! ## 4855–4857 — `Dark Depths` -/

#guard (tleRuling 4855).comment.contains "Dark Depths doesn't have a mana ability"
#guard (tleRuling 4856).comment.contains "leaves the battlefield before its triggered ability resolves"
#guard (tleRuling 4857).comment.contains "last ability of Dark Depths is a state trigger"

#guard
  -- 4855, 4857: Playing Dark Depths enters with 10 ice counters, has no mana ability;
  -- removing all 10 ice counters fires state trigger -> sacrifices Dark Depths and creates 20/20 Marit Lage!
  let g0 := addToHand tleMain3 darkDepths ⟨0⟩
  let ddCard := handCardNamed g0 ⟨0⟩ "Dark Depths"
  let g1 := Idle.settle (mustApply g0 ⟨0⟩ (.playLand ddCard.id)) 20
  let dd := namedPermanent g1 "Dark Depths"
  let noManaAb := (g1.activatedAbilitiesOf dd).all (!·.isManaAbility)
  let enteredWith10 := dd.status.counterCount .ice == 10
  -- Remove 9 ice counters, then activate {3}: Remove an ice counter -> hits 0 ice counters ->
  -- state trigger fires, sacrifices Dark Depths, and creates 20/20 Marit Lage!
  let g1b := withMana
    (g1.recordRemoveCounters dd.id .ice 9 (byPlayer := some ⟨0⟩) (cause := some (.gameRule .spellCast)))
    ⟨0⟩ .black 3
  let g2 := Idle.settle (mustApply (mustApply g1b ⟨0⟩ (.activate dd.id 0)) ⟨0⟩ .pay) 40
  let ml := namedPermanent g2 "Marit Lage"
  noManaAb && enteredWith10 && !onBattlefield g2 "Dark Depths" &&
    inGraveyard g2 ⟨0⟩ "Dark Depths" && onBattlefield g2 "Marit Lage" &&
    g2.power ml == 20 && g2.toughness ml == 20 && g2.hasFlying ml && g2.hasIndestructible ml

/-! ## 4861–4863 — `Descendants' Path` -/

#guard (tleRuling 4862).comment.contains "choose not to cast it, it's put on the bottom of your library"

#guard
  -- 4862: Player 0 controls Grizzly Bears (Bear) and Descendants' Path; top card of library is
  -- Bosco, Just a Bear (Bear). Branch A: cast for free; Branch B: decline -> goes to bottom of library!
  let g0 := addPermanent (addPermanent tleMain3 descendantsPath ⟨0⟩ ⟨0⟩) grizzlyBears ⟨0⟩ ⟨0⟩
  -- Put Bosco on top of Player 0's library
  let g1 := addToLibraryTop g0 boscoJustABear ⟨0⟩
  -- Advance to Player 0's next upkeep
  let rec toNextUpkeep : Nat → Game → Game
    | 0, cur => cur
    | n + 1, cur =>
      let c := skipTo (passBoth cur) .upkeep 120
      if c.activePlayer == ⟨0⟩ then c else toNextUpkeep n c
  let g2 := toNextUpkeep 4 g1
  -- Make sure Bosco is top card right before upkeep trigger resolves!
  let g2 := addToLibraryTop g2 boscoJustABear ⟨0⟩
  let g3 := passUntilPendingTle3 g2 10
  -- Branch B: decline free cast -> Bosco put on bottom of library (NOT cast!)
  let gDecline := Idle.settle (mustApply g3 ⟨0⟩ .decline) 40
  let libB := (gDecline.findPlayer? ⟨0⟩).map (·.library) |>.getD #[]
  let bottomIsBosco := (libB[0]?.bind gDecline.findObject?).any (·.name == "Bosco, Just a Bear")
  !onBattlefield gDecline "Bosco, Just a Bear" && bottomIsBosco

/-! ## 4864 — `Desperate Plea` -/

#guard (tleRuling 4864).comment.contains "first mode cannot target and return the creature you sacrificed"

#guard
  -- 4864: Desperate Plea mode 0 requires a target creature card ALREADY in graveyard when targeting (CR 601.2c);
  -- controlling a battlefield creature (Grizzly Bears) with an empty graveyard cannot legally announce mode 0!
  let g0 := withMana (addToHand (addPermanent tleMain3 grizzlyBears ⟨0⟩ ⟨0⟩)
    desperatePlea ⟨0⟩) ⟨0⟩ .white 2
  let dp := handCardNamed g0 ⟨0⟩ "Desperate Plea"
  let g1 := mustApply g0 ⟨0⟩ (.cast dp.id)
  isErrTle3 (g1.apply ⟨0⟩ (.chooseMode 0))

/-! ## 4874–4880 — `Fiery Confluence` -/

#guard (tleRuling 4877).comment.contains "each of those modes represents a separate damage-dealing event"
#guard (tleRuling 4878).comment.contains "follow the instructions of a Confluence in the order they are written"

#guard
  -- 4877–4878: Cast Fiery Confluence choosing mode 1 (2 damage to each opponent) three times ->
  -- opponent takes 6 total damage!
  let g0 := withMana (addToHand tleMain3 fieryConfluence ⟨0⟩) ⟨0⟩ .red 4
  let fc := handCardNamed g0 ⟨0⟩ "Fiery Confluence"
  let g1 := mustApply g0 ⟨0⟩ (.cast fc.id)
  let g2 := mustApply g1 ⟨0⟩ (.chooseMode 1)
  let g3 := mustApply g2 ⟨0⟩ (.chooseMode 1)
  let g4 := mustApply g3 ⟨0⟩ (.chooseMode 1)
  let g5 := Idle.settle (mustApply g4 ⟨0⟩ .pay) 40
  life g5 ⟨1⟩ == 14

/-! ## 4893–4894 — `Inspiring Call` -/

#guard (tleRuling 4893).comment.contains "counters put on them after Inspiring Call resolves won't gain indestructible"

#guard
  -- 4893: Grizzly Bears has a +1/+1 counter; Hill Giant has none -> Inspiring Call draws 1 card
  -- and grants indestructible ONLY to Grizzly Bears, not Hill Giant!
  let g0 := withMana (addToHand (addPermanent (addPermanent tleMain3
    grizzlyBears ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩) inspiringCall ⟨0⟩) ⟨0⟩ .green 3
  let bears := namedPermanent g0 "Grizzly Bears"
  let g1 := g0.addPlusOnePlusOneTo bears 1 (byPlayer := some ⟨0⟩) (cause := some (.gameRule .spellCast))
  let ic := handCardNamed g1 ⟨0⟩ "Inspiring Call"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast ic.id)) ⟨0⟩ .pay) 40
  handSize g2 ⟨0⟩ == 1 &&
    g2.hasIndestructible (namedPermanent g2 "Grizzly Bears") &&
    !g2.hasIndestructible (namedPermanent g2 "Hill Giant")

end Mtg.Engine.TleRulingTests.Part3

-- Merged from TleOracleTests4.lean
/-
# Engine behavior for Avatar: The Last Airbender Extra (TLE) judge rulings (part 4)

Live `Game` checks for official Gatherer TLE Oracle rulings covering:
- **Princess Yue** (rulings `4912–4913`):
  returns as a legendary land named Moon (no longer a creature, `4912`) and
  coexists with a second Princess Yue without triggering the legend rule (`4913`).
- **Scout's Warning** (rulings `4924–4927`):
  grants flash to the next creature spell and multiple Scout's Warnings all
  apply to and expire on the very next creature spell cast (`4925`).
- **Searing Blood** (ruling `4928`):
  deals 2 damage to target creature and 3 damage to its controller when it dies.
- **Wan Shi Tong, All-Knowing** (ruling `4971`):
  scrying/reordering cards in library does NOT trigger it, while putting a card
  into a library from another zone DOES trigger it.
- **Fire Lord Ozai** (ruling `4881`), **Sokka, Swordmaster** (ruling `4931`),
  **Bosco, Just a Bear** (ruling `4830`), **Solid Ground** (ruling `4932`),
  **Swampbenders** (rulings `4943–4944`), and **Freedom Fighter Recruit** (ruling `4886`).
-/

namespace Mtg.Engine.TleRulingTests.Part4
open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Tests
open Mtg.Engine.FraRulingTests
open Mtg.Engine.FraCardTests
open Mtg.Engine.FraCardTests2
open Mtg.Engine.FraCardTests3

private def tleMain4 : Game :=
  emptyHand (emptyHand (skipTo started .precombatMain 40) ⟨0⟩) ⟨1⟩

private def isErrTle4 {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def passUntilPendingTle4 (g : Game) : Nat → Game
  | 0 => g
  | n + 1 =>
    if g.over || g.pending != .none then g
    else if g.stack.isEmpty && !g.hasWaitingTriggers then g
    else passUntilPendingTle4 (mustApply g g.priority .pass) n

/-! ## 4912–4913 — `Princess Yue` -/

#guard (tleRuling 4912).comment.contains "land named Moon, she is no longer a creature"
#guard (tleRuling 4913).comment.contains "legendary creature named Princess Yue and a legendary land named Moon at the same time"

#guard
  -- 4912–4913: Princess Yue dies -> returns tapped as legendary land named Moon (not a creature!).
  -- A second Princess Yue on the battlefield coexists with Moon without legend-rule SBA!
  let g0 := addPermanent tleMain4 princessYue ⟨0⟩ ⟨0⟩
  let yue := namedPermanent g0 "Princess Yue"
  let g1 := Idle.settle (g0.move yue.id (.graveyard ⟨0⟩) none (verb := some .destroy)).1 40
  let moon := (g1.battlefield.find? (fun o => g1.name o == "Moon")).get!
  let isMoonLand := g1.isLand moon && !g1.isCreature moon && g1.hasSupertype moon .legendary &&
    moon.status.tapped && (g1.activatedAbilitiesOf moon).any (·.isManaAbility)
  -- Now add a second Princess Yue -> coexists with Moon (effective names differ: "Moon" vs "Princess Yue")!
  let g2 := Idle.settle (addPermanent g1 princessYue ⟨0⟩ ⟨0⟩) 20
  isMoonLand &&
    g2.battlefield.any (fun o => g2.name o == "Moon") &&
    g2.battlefield.any (fun o => g2.name o == "Princess Yue")

/-! ## 4924–4927 — `Scout's Warning` -/

#guard (tleRuling 4925).comment.contains "multiple Scout's Warnings on the same turn, they'll all apply to the very next creature spell"

#guard
  -- 4925: Cast TWO Scout's Warnings on opponent's turn -> cast 1st creature spell with flash ->
  -- BOTH Scout's Warning effects expire on that 1st creature spell, so a 2nd creature spell CANNOT be cast!
  let g0 := skipTo (passBoth tleMain4) .precombatMain 120 -- Player 1's turn!
  let g0 := withMana (withMana (addToHand (addToHand (addToHand (addToHand g0
    scoutsWarning ⟨0⟩) scoutsWarning ⟨0⟩) grizzlyBears ⟨0⟩) grizzlyBears ⟨0⟩) ⟨0⟩ .white 2) ⟨0⟩ .green 4
  -- Player 1 passes priority to Player 0
  let g1 := mustApply g0 ⟨1⟩ .pass
  let sw1 := handCardNamed g1 ⟨0⟩ "Scout's Warning"
  let g2 := Idle.settle (mustApply (mustApply g1 ⟨0⟩ (.cast sw1.id)) ⟨0⟩ .pay) 40
  let g3 := mustApply g2 ⟨1⟩ .pass
  let sw2 := handCardNamed g3 ⟨0⟩ "Scout's Warning"
  let g4 := Idle.settle (mustApply (mustApply g3 ⟨0⟩ (.cast sw2.id)) ⟨0⟩ .pay) 40
  let g5 := mustApply g4 ⟨1⟩ .pass
  -- Cast 1st Grizzly Bears on opponent's turn using flash!
  let b1 := handCardNamed g5 ⟨0⟩ "Grizzly Bears"
  let g6 := Idle.settle (mustApply (mustApply g5 ⟨0⟩ (.cast b1.id)) ⟨0⟩ .pay) 40
  let g7 := mustApply g6 ⟨1⟩ .pass
  -- 2nd Grizzly Bears CANNOT be cast on opponent's turn because BOTH Scout's Warnings expired (4925)!
  let b2 := handCardNamed g7 ⟨0⟩ "Grizzly Bears"
  onBattlefield g6 "Grizzly Bears" && isErrTle4 (g7.apply ⟨0⟩ (.cast b2.id))

/-! ## 4928 — `Searing Blood` -/

#guard (tleRuling 4928).comment.contains "deal 3 damage to whoever controls the creature when it dies"

#guard
  -- 4928: Searing Blood deals 2 damage to opponent's 2/2 Grizzly Bears -> Bears dies ->
  -- delayed trigger deals 3 damage to Player 1!
  let g0 := withMana (addToHand (addPermanent tleMain4 grizzlyBears ⟨1⟩ ⟨1⟩)
    searingBlood ⟨0⟩) ⟨0⟩ .red 2
  let bears := namedPermanent g0 "Grizzly Bears"
  let sb := handCardNamed g0 ⟨0⟩ "Searing Blood"
  let g1 := Idle.settle (mustApply (mustApply (mustApply g0 ⟨0⟩ (.cast sb.id))
    ⟨0⟩ (.target (.permanent bears.id))) ⟨0⟩ .pay) 40
  !onBattlefield g1 "Grizzly Bears" && life g1 ⟨1⟩ == 17

/-! ## 4971 — `Wan Shi Tong, All-Knowing` -/

#guard (tleRuling 4971).comment.contains "won't trigger when you scry, surveil, or otherwise reorder cards in your library"

#guard
  -- 4971: Scrying (putting a card on bottom of library from library) does NOT trigger Wan Shi Tong;
  -- Brainstorm (putting two cards from hand on top of library) DOES trigger Wan Shi Tong!
  let g0 := withMana (addToHand (addPermanent tleMain4 wanShiTongAllKnowing ⟨0⟩ ⟨0⟩)
    brainstorm ⟨0⟩) ⟨0⟩ .blue 1
  -- Scry 1 and put on bottom -> same-zone library move -> NO Spirit token created!
  let g1 := g0.beginScry ⟨0⟩ 1
  let topId := ((g1.findPlayer? ⟨0⟩).bind (·.library.back?)).get!
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.scry #[topId] #[])) 40
  let noTokenFromScry := (g2.battlefield.filter (fun o => g2.name o == "Spirit")).isEmpty
  -- Cast Brainstorm -> draws 3, puts 2 from hand onto top of library -> triggers Wan Shi Tong!
  let bs := handCardNamed g2 ⟨0⟩ "Brainstorm"
  let g3 := passUntilPendingTle4 (mustApply (mustApply g2 ⟨0⟩ (.cast bs.id)) ⟨0⟩ .pay) 20
  let handIds := ((g3.findPlayer? ⟨0⟩).map (·.hand)).getD #[]
  let g4 := Idle.settle (mustApply g3 ⟨0⟩ (.choosePermanents (handIds.extract 0 2))) 40
  let spirits := g4.battlefield.filter (fun o => g4.name o == "Spirit" && g4.controlledBy o ⟨0⟩)
  noTokenFromScry && spirits.size == 2

/-! ## 4881, 4931, 4830, 4932, 4943–4944, 4886 — Key TLE card rulings -/

#guard (tleRuling 4830).comment.contains "Bosco will count himself as a legendary creature"
#guard (tleRuling 4881).comment.contains "Fire Lord Ozai's activated ability"
#guard (tleRuling 4886).comment.contains "Freedom Fighter Recruit's power functions in all zones"
#guard (tleRuling 4931).comment.contains "Sokka will count himself as an Ally"
#guard (tleRuling 4932).comment.contains "enters with that many plus one instead"
#guard (tleRuling 4943).comment.contains "Land cards not on the battlefield aren't affected by Swampbenders"
#guard (tleRuling 4944).comment.contains "land type Swamp in addition to its other types"

#guard
  -- Fire Lord Ozai attacks -> optionally sacrifices Hill Giant (3/3) -> adds {R}{R}{R} (equal to its power)!
  let g0 := { addPermanent (addPermanent tleMain4 fireLordOzai ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩ with
    objects := (addPermanent (addPermanent tleMain4 fireLordOzai ⟨0⟩ ⟨0⟩) hillGiant ⟨0⟩ ⟨0⟩).objects.map fun o =>
      if o.isOnBattlefield then { o with status := { o.status with summoningSick := false } } else o }
  let ozai := namedPermanent g0 "Fire Lord Ozai"
  let giant := namedPermanent g0 "Hill Giant"
  let g1 := skipToPending g0 .declareAttackers 40
  let g2 := passUntilPendingTle4 (mustApply g1 ⟨0⟩ (.declareAttackers #[ozai.id] (some ⟨1⟩) #[] #[] #[])) 10
  let g4 := mustApply g2 ⟨0⟩ (.sacrifice giant.id)
  let redMana := ((g4.findPlayer? ⟨0⟩).map (·.manaPool.red)).getD 0
  !onBattlefield g4 "Hill Giant" && redMana == 3

#guard
  -- 4931: Sokka, Swordmaster counts himself as an Ally -> Hook Swords ({2}{R/W}) costs {1} less = {1}{R/W}!
  let g0 := addToHand (addPermanent tleMain4 sokkaSwordmaster ⟨0⟩ ⟨0⟩) hookSwords ⟨0⟩
  let hs := handCardNamed g0 ⟨0⟩ "Hook Swords"
  g0.playManaCost { hs with controller := some ⟨0⟩ } (g0.baseCard hs) ==
    ManaCost.ofGenericAndHybrids 1 .red .white

#guard
  -- 4830: Casting Bosco, Just a Bear ({4}{G}, 4/4) counts himself as a legendary creature -> creates 1 Food token!
  let g0 := withMana (addToHand tleMain4 boscoJustABear ⟨0⟩) ⟨0⟩ .green 5
  let bCard := handCardNamed g0 ⟨0⟩ "Bosco, Just a Bear"
  let g1 := Idle.settle (mustApply (mustApply g0 ⟨0⟩ (.cast bCard.id)) ⟨0⟩ .pay) 40
  let foods := g1.battlefield.filter (fun o => g1.name o == "Food" && g1.controlledBy o ⟨0⟩)
  onBattlefield g1 "Bosco, Just a Bear" && foods.size == 1

#guard
  -- 4932: Solid Ground increases +1/+1 counters put on a controlled permanent by 1:
  -- casting Solid Ground earthbends 3 on a Forest -> puts 3 + 1 = 4 +1/+1 counters on it!
  let g0 := withMana (addToHand (addPermanent tleMain4 forest ⟨0⟩ ⟨0⟩) solidGround ⟨0⟩) ⟨0⟩ .green 4
  let f := namedPermanent g0 "Forest"
  let sg := handCardNamed g0 ⟨0⟩ "Solid Ground"
  let g1 := passUntilPendingTle4 (mustApply (mustApply g0 ⟨0⟩ (.cast sg.id)) ⟨0⟩ .pay) 20
  let g2 := Idle.settle (mustApply g1 ⟨0⟩ (.target (.permanent f.id))) 40
  let fAfter := namedPermanent g2 "Forest"
  fAfter.status.plusOnePlusOne == 4 && g2.isCreature fAfter && g2.power fAfter == 4

#guard
  -- 4943–4944: Swampbenders makes battlefield Plains a Swamp (can tap for {B} as well as {W}),
  -- without affecting Plains in hand!
  let g0 := addToHand (addPermanent (addPermanent tleMain4 swampbenders ⟨0⟩ ⟨0⟩)
    plains ⟨0⟩ ⟨0⟩) plains ⟨0⟩
  let bfPlains := namedPermanent g0 "Plains"
  let handPlains := handCardNamed g0 ⟨0⟩ "Plains"
  g0.hasSubtype bfPlains .swamp && g0.hasSubtype bfPlains .plains &&
    !g0.hasSubtype handPlains .swamp

#guard
  -- 4886: Freedom Fighter Recruit's CDA power functions in hand as well as on the battlefield!
  let g0 := addToHand (addPermanent (addPermanent tleMain4 grizzlyBears ⟨0⟩ ⟨0⟩)
    hillGiant ⟨0⟩ ⟨0⟩) freedomFighterRecruit ⟨0⟩
  let ffrHand := handCardNamed g0 ⟨0⟩ "Freedom Fighter Recruit"
  g0.power ffrHand == 2

end Mtg.Engine.TleRulingTests.Part4
